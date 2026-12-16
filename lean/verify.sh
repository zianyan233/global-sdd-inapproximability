#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lake env lean -j1 -DwarningAsError=true GlobalSDD.lean | diff -u axioms.log -
echo "PASS: nine declarations, standard axioms only"
