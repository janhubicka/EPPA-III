# Website presentation assets

The colorful robot illustration was generated with ChatGPT for the EPPA witness database. The original is scaled to 800 × 800 and encoded as WebP. The default-branch Pages deployment applies these static presentation assets to a verified catalogue site without rerunning the numerical searches. The image links to the full web-size illustration; its content is playful decoration, not a mathematical certificate.

`rehorek-search.png` is a transparent 144 × 144 PNG sprite sheet containing nine 48 × 48 frames of the generated graph-search animation (row-major, 220 ms per frame, 1.98 s per loop). It is 5,685 bytes and its SHA-256 is checked before publication.

The Catalogue search heading always displays a 64px mascot, animated during initial catalogue loading, active search and visible witness inspection (property/obstacle loading, orbit expansion, layout ranking and ordinary/coherent EPPA checks), then resting at its first frame. The existing progress meter also displays a 48px animated sprite only while `aria-busy="true"`. The lightweight `mascot-loader.mjs` observes existing status elements; it does not alter graph data, workers or application code. Reduced-motion users see a still frame. Content-addressed CSS/module filenames prevent stale browser caches from hiding presentation changes.
