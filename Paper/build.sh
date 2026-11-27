#!/usr/bin/env bash
# Reproducible build of Paper/main.pdf from the committed Paper/main.tex.
#
# Uses the Docker image texlive/texlive:latest-medium, three pdflatex passes,
# SOURCE_DATE_EPOCH = commit time of the last commit touching Paper/main.tex,
# and FORCE_SOURCE_DATE=1. Output is written to Paper/main.pdf.
# Check: run it on a clean checkout, then `git diff --exit-code Paper/main.pdf`.
# The result is byte-identical only for the same TeX Live image version.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
epoch=$(git log -1 --format=%ct -- Paper/main.tex)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git show HEAD:Paper/main.tex > "$work/main.tex"
mount="$work"
command -v cygpath >/dev/null && mount=$(cygpath -w "$work")
MSYS_NO_PATHCONV=1 docker run --rm -e SOURCE_DATE_EPOCH="$epoch" -e FORCE_SOURCE_DATE=1 \
  -v "$mount:/work" -w /work texlive/texlive:latest-medium \
  sh -c 'for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null || { tail -40 main.log; exit 1; }; done
         if grep -qE "^!|Overfull|Underfull|undefined|LaTeX Warning" main.log; then
           grep -E "^!|Overfull|Underfull|undefined|LaTeX Warning" main.log; exit 1; fi'
cp "$work/main.pdf" Paper/main.pdf
echo "Built Paper/main.pdf (SOURCE_DATE_EPOCH=$epoch)"
