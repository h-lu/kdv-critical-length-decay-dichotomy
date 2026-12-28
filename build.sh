#!/bin/sh
set -eu
cd "$(dirname "$0")/manuscript"
export SOURCE_DATE_EPOCH=1798416000 FORCE_SOURCE_DATE=1 TZ=UTC
latexmk -norc -pdf -interaction=nonstopmode -halt-on-error kdv-mainline.tex
