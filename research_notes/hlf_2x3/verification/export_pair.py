import support_proof as sp
import sys, contextlib
from sketch import sketch

with contextlib.redirect_stdout(sys.stderr):
    y, H = sp.quotient(6)
sketch(y, H)
