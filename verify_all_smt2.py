"""Independently replay every standalone .smt2 formal proof file in smt2/ using Z3's native parser (parallel)."""
from concurrent.futures import ProcessPoolExecutor
import glob
import os
import time
import z3


def _check_one(p: str) -> str:
    s = z3.Solver()
    s.set("timeout", 180000)
    s.from_file(p)
    res = s.check()
    if res != z3.unsat:
        raise AssertionError(f"FAILED on {p}: got {res}")
    return os.path.basename(p)


def main():
    files = sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), "smt2", "*.smt2")))
    assert files, "No .smt2 files found!"
    t0 = time.perf_counter()
    with ProcessPoolExecutor(max_workers=min(8, os.cpu_count() or 4)) as ex:
        for name in ex.map(_check_one, files):
            print(f"  [UNSAT] {name}", flush=True)
    print(f"\nALL {len(files)}/{len(files)} STANDALONE SMT-LIB2 PROOFS INDEPENDENTLY REPLAYED UNSAT ({time.perf_counter()-t0:.2f}s).")


if __name__ == "__main__":
    main()
