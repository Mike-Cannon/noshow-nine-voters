#!/bin/sh
# Run after sh run_lean.sh. Recheck the upstream proof in a common model.
set -eu
cd "$(dirname "$0")/lean"
mkdir -p ../build
python3 -I - <<'PY'
from pathlib import Path
src=Path('../third_party/NoShow9.lean').read_text(encoding='utf8')
fragment=src[src.index('abbrev Table :='):src.index('end NoShow')]
text=Path('Threshold.lean.in').read_text(encoding='utf8')
Path('../build/Threshold.lean').write_text(text.replace('-- INSERT_CERTIFICATE',fragment),encoding='utf8')
PY
lake env lean ../build/Threshold.lean
