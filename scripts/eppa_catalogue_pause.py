"""Install a fail-closed catalogue lifecycle overlay on the validated site.

The original app and all data files are retained unchanged. The new, hashed
entrypoint uses an archive worker and suspends the pre-existing compute workers.
The small surgical edits below are deliberately checked against the exact
application structure, so an incompatible future snapshot fails deployment
rather than silently reverting to simultaneous catalogue processing.
"""
import hashlib
import re


def install_catalogue_pause(site, html, dependencies):
    def write(stem, data):
        data = data.encode() if isinstance(data, str) else data
        name = f"{stem}-{hashlib.sha256(data).hexdigest()[:12]}.mjs"
        (site / name).write_bytes(data)
        return name

    # Keep the immutable original app available for existing URLs. All
    # mathematical code is supplied by the already validated site snapshot.
    app = (site / "app.mjs").read_text(encoding="utf-8")
    client = dependencies["eppa-catalogue-client"][0]
    activity = dependencies["eppa-catalogue-activity"][0]

    def replace(old, new):
        nonlocal app
        if app.count(old) != 1:
            raise ValueError(f"Catalogue lifecycle overlay: expected one {old[:100]!r}")
        app = app.replace(old, new, 1)

    # Only the small canBrowseCompact eligibility decision needs to remain in
    # the main realm; all loading, indexing and lookup execute in the worker.
    replace("import {loadShardIndex,exactRecord,loadStorage,readDataJSON} from './catalogue-io.mjs';",
            f"import {{loadShardIndex,exactRecord,loadStorage,readDataJSON,readJSON,loadCompactRegistry,compactBrowse,lookupCompactRecord,loadOrdinaryExtension,catalogueWorker}} from './{client}';")
    pattern = r"import \{loadCompactRegistry,canBrowseCompact,compactBrowse,lookupCompactRecord,loadOrdinaryExtension\} from '(\./compact-browse\.mjs(?:\?[^']*)?)';"
    app, count = re.subn(pattern, "", app)
    if count != 1:
        raise ValueError("Catalogue lifecycle overlay: incompatible compact imports")
    # Preserve the snapshot's exact eligibility logic (pure, synchronous and
    # limited to order metadata). Do not import its archive reader on the UI.
    browse = (site / "compact-browse.mjs").read_text(encoding="utf-8")
    eligible = re.search(r"export function canBrowseCompact\(reg,d\)\{[\s\S]*?^\}", browse, re.M)
    if not eligible:
        raise ValueError("Catalogue lifecycle overlay: incompatible eligibility function")
    app = app.replace("const $=id=>", eligible.group().replace("export ", "", 1) + "\nconst $=id=>", 1)
    # Top-level gate handles a replay even if the app module was being fetched.
    replace("const $=id=>", f"import {{catalogueActivity}} from './{activity}';\nawait catalogueActivity.whenRunning();\nconst $=id=>")
    app, count = re.subn(r"const worker=\(\)=>new Worker\(new URL\(('\./worker\.mjs(?:\?[^']*)?'),import\.meta\.url\),\{type:'module'\}\);",
                         r"const worker=()=>catalogueWorker(new URL(\1,import.meta.url));", app)
    if count != 1:
        raise ValueError("Catalogue lifecycle overlay: incompatible compute worker factory")
    replace("async function readJSON(url,options){const r=await fetch(url,options);if(!r.ok)throw Error(r.status+' '+url);return r.json();}\n", "")
    # Restart interrupted legacy streaming searches from their exact request,
    # never append a replayed prefix to the existing results. Completed searches
    # and user selections are left alone.
    replace("const w=searchWorker=worker();\n  w.onmessage=",
            """const w=searchWorker=worker();
  w.onRestart=()=>{
    if(w!==searchWorker)return;
    state.results=[];state.page=0;renderedPage=-1;
    searchMeter={...searchMeter,checked:0,n:null,exact:false};
    renderResults();showSearchMeter('running');msg('Resuming catalogue search…');
  };
  w.onmessage=""")
    # No expensive thumbnails may be produced by IntersectionObserver during
    # the show. Waiters are kept in a set and flushed once after close.
    replace("const previewObserver=new IntersectionObserver(entries=>{",
            """const pendingPreviews=new Set();
function paintPreview(target){
  if(!target.isConnected)return;
  if(catalogueActivity.paused){pendingPreviews.add(target);return;}
  const r=miniRecords.get(target);if(r)drawMini(target,r);
}
catalogueActivity.subscribe(paused=>{
  if(!paused){
    for(const target of pendingPreviews){pendingPreviews.delete(target);paintPreview(target);}
  }
});
const previewObserver=new IntersectionObserver(entries=>{""")
    replace("if(!e.target.isConnected)continue;\n    const r=miniRecords.get(e.target);\n    if(r)drawMini(e.target,r);",
            "paintPreview(e.target);")
    # Gate late async callbacks and delayed selection operations, too.
    replace("e?.preventDefault();\n  if(!catalogueReady)",
            "e?.preventDefault();\n  if(catalogueActivity.paused){catalogueActivity.whenRunning().then(()=>runSearch(null,historyMode));return;}\n  if(!catalogueReady)")
    replace("function rankVariants(reset=false){\n  if(!state.active",
            "function rankVariants(reset=false){\n  if(catalogueActivity.paused){const token=loadGeneration;catalogueActivity.whenRunning().then(()=>{if(token===loadGeneration)rankVariants(reset);});return;}\n  if(!state.active")
    replace("function check(long=false){\n  if(!state.active",
            "function check(long=false){\n  if(catalogueActivity.paused){const token=loadGeneration;catalogueActivity.whenRunning().then(()=>{if(token===loadGeneration)check(long);});return;}\n  if(!state.active")
    # Browser history navigation can happen while the modal is open.
    replace("function restoreSearchURL(){\n  let s;",
            "function restoreSearchURL(){\n  if(catalogueActivity.paused){catalogueActivity.whenRunning().then(restoreSearchURL);return;}\n  let s;")
    patched = write("eppa-paused-app", app)
    launch = dependencies["eppa-launch"][0]
    # The launch module's synchronous auto-open happens BEFORE the catalogue
    # entrypoint is imported or any archive worker can be created.
    bootstrap = write("eppa-catalogue-bootstrap",
        f'import "./{launch}";\nimport {{catalogueActivity}} from "./{activity}";\n'
        f'await catalogueActivity.whenRunning();\nawait import("./{patched}");\n')
    pattern = r'<script type="module" src="(?:app\.mjs(?:\?[^"]*)?|eppa-catalogue-bootstrap-[0-9a-f]{12}\.mjs)"></script>\n?'
    html, count = re.subn(pattern, '', html)
    if count != 1 or html.count("</body>") != 1:
        raise ValueError("Catalogue lifecycle overlay: expected one catalogue entrypoint")
    return html.replace("</body>", f'<script type="module" src="{bootstrap}"></script>\n</body>', 1)
