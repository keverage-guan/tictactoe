#!/bin/bash
# Regenerates certificate.txt from positions.txt, one process per position; finished positions in parts/ are kept. Usage: bash generate.sh [parallel jobs]
set -e
g++ -O3 -march=native -o prove prove.cpp
mkdir -p parts
export LC_ALL=C
seq 1 "$(wc -l < positions.txt)" | xargs -P "${1:-2}" -I{} sh -c '[ -s parts/{}.txt ] || { sed -n "{}p" positions.txt | ./prove 2> parts/{}.log | grep -v "^END$" > parts/{}.tmp && mv parts/{}.tmp parts/{}.txt; }'
[ "$(cat parts/*.log | grep -c " fail 0 ")" = "$(wc -l < positions.txt)" ] || { echo "some position was not solved"; exit 1; }
{ for i in $(seq 1 "$(wc -l < positions.txt)"); do cat parts/$i.txt; done; echo END; } > certificate.txt
