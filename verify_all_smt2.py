"""Independently replay every standalone .smt2 formal proof file in smt2/ using Z3's native parser."""
import glob
import os
import time
import z3


def main():
    files = sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), "smt2", "*.smt2")))
    assert files, "No .smt2 files found!"
    t0 = time.perf_counter()
    for p in files:
        s = z3.Solver()
        s.set("timeout", 15000)
        s.from_file(p)
        res = s.check()
        assert res == z3.unsat, f"FAILED on {p}: got {res}"
        print(f"  [UNSAT] {os.path.basename(p)}")
    print(f"\nALL {len(files)}/{len(files)} STANDALONE SMT-LIB2 PROOFS INDEPENDENTLY REPLAYED UNSAT ({time.perf_counter()-t0:.2f}s).")


if __name__ == "__main__":
    main()
