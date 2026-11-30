#!/bin/sh
# The checker: builds the library and checks the rules of the comparison graph.
# This is the same check locally and in CI.
set -e
cd "$(dirname "$0")/.."
lake build
lake env lean scripts/Check.lean
