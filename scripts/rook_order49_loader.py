"""Install the adjacency-verified rook family shortcut for this isolated run."""
import importlib.util
from pathlib import Path
spec=importlib.util.spec_from_file_location("rook49",Path(__file__).with_name("rook-order49-exact.py"))
rook=importlib.util.module_from_spec(spec);spec.loader.exec_module(rook)
def install(catalogue):
    old=catalogue.exact_triangular.solve
    if getattr(old,"rook49_installed",False):return
    def structural(H,index):
        result=rook.solve(catalogue.g6(H))
        return result if result is not None else old(H,index)
    structural.rook49_installed=True
    catalogue.exact_triangular.solve=structural
