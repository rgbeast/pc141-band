#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
export TMPDIR="$PWD/.build" TMP="$PWD/.build" TEMP="$PWD/.build"
export XDG_CACHE_HOME="$PWD/.build/cache"
unset PYTHONOPTIMIZE
lean --version
python3 -B verification/check_band.py
python3 -B verification/check_walls.py
python3 -B verification/check_flux_example.py
lake build BandTrace >.build/lake.log 2>&1 || { tail -45 .build/lake.log; exit 1; }
tail -1 .build/lake.log
modules=()
for file in *.lean; do modules+=("${file%.lean}"); done
lake env lean -j2 -s65536 -DwarningAsError=true --run verification/Replay.lean "${modules[@]}"
