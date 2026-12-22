#!/bin/sh
# Reproduces the classification of proper 2-colourings of AG(3,5). About 15 minutes on one core.
set -e
gcc -O3 -o plane_orbits plane_orbits.c && ./plane_orbits plane_masks.txt
g++ -O3 -march=native -o extend_plane extend_plane.cpp
rm -f solutions.txt; for m in $(cat plane_masks.txt); do ./extend_plane $m solutions.txt; done
python3 norm_colourings.py
gcc -O3 -march=native -o match_norm match_norm.c -lm && ./match_norm < solutions.txt > match.txt
echo "solutions: $(wc -l < solutions.txt); distinct match lines:"; sed 's/centre [0-9]* //' match.txt | sort | uniq -c
python3 check_ag35_win.py
