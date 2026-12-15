"""Small deterministic tests of interrupted transfers, identity and fail-closed resume."""
import tempfile, hashlib, subprocess, unittest
from pathlib import Path
from unittest.mock import patch
import order46_source as S

class TransferTest(unittest.TestCase):
    def setUp(self):
        self.data=b'0123456789'*100
        self.tmp=tempfile.TemporaryDirectory()
        self.path=Path(self.tmp.name)/'archive.tar'
        self.patch=patch.multiple(S,EXPECTED_BYTES=len(self.data),MD5=hashlib.md5(self.data).hexdigest(),SHA256=hashlib.sha256(self.data).hexdigest())
        self.patch.start()
    def tearDown(self):
        self.patch.stop();self.tmp.cleanup()
    def test_resume(self):
        calls=[]
        def transfer(cmd,**kw):
            p=Path(cmd[cmd.index('--output')+1]);off=p.stat().st_size if p.exists() else 0
            self.assertIn('--continue-at',cmd);calls.append(off)
            with p.open('ab') as f:f.write(self.data[off:off+400])
            return subprocess.CompletedProcess(cmd,28 if off+400<len(self.data) else 0)
        with patch.object(S.subprocess,'run',transfer),patch.object(S.time,'sleep'):
            self.assertEqual(S.ensure(self.path)['archive_bytes'],len(self.data))
        self.assertEqual(calls,[0,400,800]);self.assertEqual(self.path.read_bytes(),self.data)
    def test_bad_content(self):
        def transfer(cmd,**kw):
            Path(cmd[cmd.index('--output')+1]).write_bytes(b'x'*len(self.data))
            return subprocess.CompletedProcess(cmd,0)
        with patch.object(S.subprocess,'run',transfer):
            with self.assertRaises(ValueError):S.ensure(self.path)
        self.assertFalse(self.path.exists())
    def test_range_rejected(self):
        self.path.with_suffix('.tmp').write_bytes(self.data[:400])
        with patch.object(S.subprocess,'run',return_value=subprocess.CompletedProcess([],33)):
            with self.assertRaises(RuntimeError):S.ensure(self.path)
        self.assertFalse(self.path.exists())
        self.assertEqual(self.path.with_suffix('.tmp').read_bytes(),self.data[:400])
if __name__=='__main__':unittest.main()
