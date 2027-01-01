#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$PWD/solvers"
root=$PWD
cd certificates
python3 -c 'import sys; sys.exit(int(not __debug__ or sys.byteorder != "little"))'
python3 "$root/verification/verify_frontier.py"
g++ -std=c++20 -O3 "$root/solvers/pair7.cpp" -o "$tmp/pair7"
python3 "$root/verification/export_pair.py" > "$tmp/projection"
"$tmp/pair7" < "$tmp/projection" > "$tmp/hits"
python3 "$root/verification/paircert.py" "$tmp/hits"
