#!/bin/sh
set -eu
cd "$(dirname "$0")/lean"
lake build controls
.lake/build/bin/controls
