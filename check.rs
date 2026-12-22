// check.rs -- independent checker for the certificate that the first player wins 4^d for every d >= 4.
// Build: rustc -O check.rs       Run: ./check < certificate.txt     (add "full" to test every cell, not only critical ones, when m = 4)
// It shares no code with the search program. Cells of 4^m are words over {0,1,2,3}, stored as base-4 integers.
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::io::{self, BufRead};

fn digits(mut c: usize, m: usize) -> [u8; 16] { let mut w = [0u8; 16]; for i in (0..m).rev() { w[i] = (c % 4) as u8; c /= 4; } w }
fn number(w: &[u8]) -> usize { w.iter().fold(0, |a, &x| 4 * a + x as usize) }
fn word(s: &str) -> Vec<u8> { s.bytes().map(|b| { assert!((b'0'..=b'3').contains(&b), "bad cell {}", s); b - b'0' }).collect() }

/// The other two cells of the winning line through a and b, or None if no winning line contains both.
fn line(a: usize, b: usize, m: usize) -> Option<(usize, usize)> {
    if a == b { return None; }
    let (x, y) = (digits(a, m), digits(b, m));
    let mut st: Option<(u8, u8)> = None;
    let mut sign = [0i8; 16];
    for i in 0..m {
        if x[i] == y[i] { continue; }
        match st {
            None => { st = Some((x[i], y[i])); sign[i] = 1; }
            Some((s, t)) => if (x[i], y[i]) == (s, t) { sign[i] = 1 } else if (x[i], y[i]) == (3 - s, 3 - t) { sign[i] = -1 } else { return None },
        }
    }
    let (s, t) = st.unwrap();
    let mut out = [0usize; 2]; let mut n = 0;
    for u in 0..4u8 { if u != s && u != t {
        let mut w = [0u8; 16];
        for i in 0..m { w[i] = match sign[i] { 0 => x[i], 1 => u, _ => 3 - u }; }
        out[n] = number(&w[..m]); n += 1;
    } }
    Some((out[0], out[1]))
}

struct Pos { m: usize, occ: Vec<u8>, stones: [Vec<usize>; 3] } // occ: 0 empty, 1 X, 2 O
impl Pos {
    fn new(m: usize) -> Pos { Pos { m, occ: vec![0; 1 << (2 * m)], stones: [vec![], vec![], vec![]] } }
    fn put(&mut self, c: usize, p: u8) { assert!(self.occ[c] == 0, "cell already occupied"); self.occ[c] = p; self.stones[p as usize].push(c); }
    fn undo(&mut self, p: u8) { let c = self.stones[p as usize].pop().unwrap(); self.occ[c] = 0; }
    /// cells with which player p would complete a line at once
    fn wins(&self, p: u8) -> BTreeSet<usize> {
        let s = &self.stones[p as usize]; let mut r = BTreeSet::new();
        for i in 0..s.len() { for j in 0..i { if let Some((c, d)) = line(s[i], s[j], self.m) {
            assert!(!(self.occ[c] == p && self.occ[d] == p), "a line is already complete");
            if self.occ[c] == p && self.occ[d] == 0 { r.insert(d); }
            if self.occ[d] == p && self.occ[c] == 0 { r.insert(c); }
        } } }
        r
    }
}

struct Checker<'a> { tok: Vec<&'a str>, i: usize, full: bool, nodes: u64, seqs: u64, longest: usize }
impl<'a> Checker<'a> {
    fn next(&mut self) -> &'a str { self.i += 1; self.tok[self.i - 1] }
    fn cell(&mut self, m: usize) -> usize { let w = word(self.next()); assert!(w.len() == m); number(&w) }
    fn seq(&mut self, m: usize) -> Vec<usize> { let mut v = vec![]; while self.tok[self.i] != ";" { v.push(self.cell(m)); } self.i += 1; v }

    /// seq = x1 o1 x2 o2 ... xt a b. X to move. True iff every xi leaves O without a winning cell and threatens oi, and xt threatens both a and b.
    fn forced(&mut self, p: &mut Pos, seq: &[usize]) -> bool {
        self.seqs += 1;
        assert!(seq.len() >= 3 && seq.len() % 2 == 1);
        let t = (seq.len() - 1) / 2; let mut done = 0; let mut ok = true;
        for k in 0..t {
            let x = seq[2 * k];
            if p.occ[x] != 0 { ok = false; break; }
            p.put(x, 1); done += 1;
            if !p.wins(2).is_empty() { ok = false; break; }
            let w = p.wins(1);
            if k == t - 1 { ok = seq[2 * k + 1] != seq[2 * k + 2] && w.contains(&seq[2 * k + 1]) && w.contains(&seq[2 * k + 2]); break; }
            let o = seq[2 * k + 1];
            if !w.contains(&o) { ok = false; break; }
            p.put(o, 2); done += 1;
        }
        if ok { self.longest = self.longest.max(p.stones[1].len() + 1); }
        while done > 0 { p.undo(if done % 2 == 1 { 1 } else { 2 }); done -= 1; }
        ok
    }
    /// X to move
    fn x_node(&mut self, p: &mut Pos) {
        self.nodes += 1; let m = p.m;
        match self.next() {
            "W" => { let s = self.seq(m); assert!(self.forced(p, &s), "forced win does not work"); }
            "M" => { let y = self.cell(m); p.put(y, 1); assert!(p.wins(2).is_empty(), "X ignored a threat"); self.o_node(p); p.undo(1); }
            t => panic!("unexpected token {}", t),
        }
    }
    /// O to move, and O has no winning cell
    fn o_node(&mut self, p: &mut Pos) {
        self.nodes += 1; let m = p.m;
        match self.next() {
            "D" => { assert!(p.wins(1).len() >= 2); self.longest = self.longest.max(p.stones[1].len() + 1); }
            "F" => { let w = p.wins(1); assert!(w.len() == 1); p.put(*w.iter().next().unwrap(), 2); self.x_node(p); p.undo(2); }
            "P" => {
                let s = self.seq(m);
                assert!(self.forced(p, &s), "pending forced win does not work");
                // critical cells: cells of s, and cells on a line with two stones out of (O's stones + O's forced replies in s)
                let mut crit: BTreeSet<usize> = s.iter().cloned().collect();
                let mut os = p.stones[2].clone();
                for k in 0..(s.len() - 1) / 2 - 1 { os.push(s[2 * k + 1]); }
                for i in 0..os.len() { for j in 0..i { if let Some((c, d)) = line(os[i], os[j], m) { crit.insert(c); crit.insert(d); } } }
                if self.full && m == 4 { crit.extend(0..256); }
                let mut seen = HashSet::new();
                loop { match self.next() {
                    "E" => { let y = self.cell(m); p.put(y, 2); self.x_node(p); p.undo(2); seen.insert(y); }
                    "." => break,
                    t => panic!("unexpected token {}", t),
                } }
                for y in crit { if p.occ[y] == 0 && !seen.contains(&y) { p.put(y, 2); assert!(self.forced(p, &s), "an O reply is not answered"); p.undo(2); } }
            }
            t => panic!("unexpected token {}", t),
        }
    }
}

/// all orderings of the four coordinates, with or without swapping 1 and 2: the symmetries used to choose representatives of p1
fn representative(w: &[u8]) -> Vec<u8> {
    let mut best: Option<Vec<u8>> = None;
    for sw in 0..2 { let mut v: Vec<u8> = w.iter().map(|&x| if sw == 1 && (x == 1 || x == 2) { 3 - x } else { x }).collect(); v.sort(); if best.is_none() || v < *best.as_ref().unwrap() { best = Some(v); } }
    best.unwrap()
}

fn main() {
    let full = std::env::args().any(|a| a == "full");
    let stdin = io::stdin();
    // items: (X words, O words) -> set of replies answered by a tree / listed as exceptions
    let mut items: BTreeMap<(Vec<String>, Vec<String>), (BTreeSet<Vec<u8>>, BTreeSet<Vec<u8>>, bool)> = BTreeMap::new();
    let mut cur: Option<(Vec<String>, Vec<String>)> = None;
    let (mut trees, mut nodes, mut seqs, mut longest, mut ended) = (0u64, 0u64, 0u64, 0usize, false);
    for l in stdin.lock().lines() {
        let l = l.unwrap();
        if l == "END" { ended = true; continue; }
        if let Some(r) = l.strip_prefix("ITEM ") {
            let parts: Vec<&str> = r.split('|').collect();
            let xo: Vec<&str> = parts[0].split('/').collect();
            let f = |s: &str| -> Vec<String> { s.split_whitespace().map(|x| x.to_string()).collect() };
            let ex: BTreeSet<Vec<u8>> = if parts.len() > 1 { f(parts[1]).iter().map(|s| word(s)).collect() } else { BTreeSet::new() };
            let key = (f(xo[0]), f(xo[1]));
            assert!(!items.contains_key(&key));
            items.insert(key.clone(), (BTreeSet::new(), ex, false));
            cur = Some(key); continue;
        }
        let r = l.strip_prefix("Q ").expect("line must start with ITEM, Q or END");
        let (head, body) = r.split_once(" : ").unwrap();
        let key = cur.as_ref().unwrap();
        // the reply q is given by the symbols it uses on each of the four fibres; one column per (fibre, symbol)
        let pass = head == "pass";
        let sets: Vec<Vec<u8>> = if pass { vec![vec![0]; 4] } else { head.split_whitespace().map(|s| word(s)).collect() };
        assert!(sets.len() == 4 && sets.iter().all(|s| !s.is_empty() && s.windows(2).all(|w| w[0] < w[1])));
        let m: usize = sets.iter().map(|s| s.len()).sum();
        let lift = |w: &str| -> usize { let w = word(w); let mut v = vec![]; for k in 0..4 { for _ in &sets[k] { v.push(w[k]); } } number(&v) };
        let mut p = Pos::new(m);
        for w in &key.0 { p.put(lift(w), 1); }
        for w in &key.1 { p.put(lift(w), 2); }
        if !pass { let q: Vec<u8> = sets.concat(); p.put(number(&q), 2); }
        let mut c = Checker { tok: body.split_whitespace().collect(), i: 0, full, nodes: 0, seqs: 0, longest: 0 };
        c.x_node(&mut p);
        assert!(c.i == c.tok.len(), "trailing tokens");
        trees += 1; nodes += c.nodes; seqs += c.seqs; longest = longest.max(c.longest);
        let e = items.get_mut(key).unwrap();
        if pass { e.2 = true; } else { let mut code = vec![]; for s in &sets { code.push(s.iter().fold(0u8, |a, &x| a | 1 << x)); } e.0.insert(code); }
    }
    assert!(ended, "certificate is truncated");
    println!("trees checked: {}   nodes: {}   forced sequences replayed: {}   most X moves in any line of play: {}", trees, nodes, seqs, longest);
    // coverage: every pattern V of O's reply reduces, by moving coordinates between twin fibres, to a pattern V' that is
    // isolated, or listed as exceptional, or has a tree
    let (mut npat, mut ntree, mut niso) = (0u64, 0u64, 0u64);
    for ((xs, os), (done, ex, pass)) in &items {
        assert!(*pass, "no tree for the pass position");
        let stones: Vec<Vec<u8>> = xs.iter().chain(os.iter()).map(|s| word(s)).collect();
        for e in ex { assert!(!stones.contains(e)); }
        // class[k] = first fibre on which all stones have the same symbols as on fibre k
        let class: Vec<usize> = (0..4).map(|k| (0..4).find(|&l| stones.iter().all(|w| w[l] == w[k])).unwrap()).collect();
        let count = |v: &[u32; 4]| -> [u8; 16] { let mut n = [0u8; 16]; for k in 0..4 { for s in 0..4 { if v[k] >> s & 1 == 1 { n[4 * class[k] + s] += 1; } } } n };
        let all: Vec<[u32; 4]> = (0..50625u32).map(|c| [c % 15 + 1, c / 15 % 15 + 1, c / 225 % 15 + 1, c / 3375 + 1]).collect();
        let mut good: HashSet<[u8; 16]> = HashSet::new();
        for v in &all {
            let sets: Vec<Vec<u8>> = v.iter().map(|&b| (0..4u8).filter(|s| b >> s & 1 == 1).collect()).collect();
            let q: Vec<u8> = sets.concat(); let m = q.len(); let qn = number(&q);
            let code: Vec<u8> = v.iter().map(|&b| b as u8).collect();
            let mut ok = done.contains(&code) || (m == 4 && ex.contains(&q));
            if !ok && m > 4 {
                // isolated: q lies on no winning line with a cell of the fibre board
                ok = (0..256usize).all(|z| { let z4 = digits(z, 4); let mut w = vec![]; for k in 0..4 { for _ in &sets[k] { w.push(z4[k]); } } line(qn, number(&w), m).is_none() });
                if ok { niso += 1; }
            } else if done.contains(&code) { ntree += 1; }
            if ok { good.insert(count(v)); }
        }
        // After the second move only one fibre for each symbol of p1 has more than one coordinate: the first one on which x2 is 0
        // or, if there is none, the first one. After a third move there is no such restriction.
        let mut big = [true; 4];
        if xs.len() == 2 { for k in 0..4 {
            let same: Vec<usize> = (0..4).filter(|&l| stones[2][l] == stones[2][k]).collect();
            big[k] = k == same.iter().cloned().find(|&l| stones[1][l] == 0).unwrap_or(same[0]);
        } }
        for v in &all {
            if (0..4).any(|k| !big[k] && v[k].count_ones() > 1) { continue; }
            if v.iter().all(|b| b.count_ones() == 1) { let q: Vec<u8> = v.iter().map(|b| b.trailing_zeros() as u8).collect(); if stones.contains(&q) { continue; } }
            npat += 1; let n = count(v); let mut cur = n; let mut found = false;
            'search: loop { // run through all count vectors c with 1 <= c <= n on the support of n
                if good.contains(&cur) { found = true; break; }
                for i in 0..16 { if n[i] > 0 { if cur[i] > 1 { cur[i] -= 1; continue 'search; } else { cur[i] = n[i]; } } }
                break;
            }
            assert!(found, "reply pattern {:?} is not covered", v);
        }
    }
    // the strategy: x1 = 0000; one item for each class of p1; one further item for each exceptional p2
    let mut classes: BTreeSet<Vec<u8>> = BTreeSet::new();
    for c in 1..256usize { classes.insert(representative(&digits(c, 4)[..4])); }
    let mut used = 0;
    for c in &classes {
        let name: String = c.iter().map(|x| (b'0' + x) as char).collect();
        let it: Vec<_> = items.iter().filter(|(k, _)| k.0.len() == 2 && k.0[0] == "0000" && k.1 == vec![name.clone()]).collect();
        assert!(it.len() == 1, "class {} has {} second moves", name, it.len()); used += 1;
        let (k, (_, ex, _)) = it[0];
        let mut list = vec![];
        for e in ex {
            let en: String = e.iter().map(|x| (b'0' + x) as char).collect();
            let deeper: Vec<_> = items.iter().filter(|(j, _)| j.0.len() == 3 && j.0[..2] == k.0[..] && j.1 == vec![name.clone(), en.clone()]).collect();
            assert!(deeper.len() == 1, "exception {} {} is not answered", name, en); assert!((deeper[0].1).1.is_empty()); used += 1;
            list.push(format!("{}->{}", en, deeper[0].0 .0[2]));
        }
        println!("p1={}  x2={}  exceptional p2 -> x3: {}", name, k.0[1], list.join("  "));
    }
    assert!(used == items.len(), "unused items");
    println!("classes of p1: {}   items: {}   reply patterns covered: {}   patterns with a tree: {}   isolated patterns: {}", classes.len(), items.len(), npat, ntree, niso);
    println!("VERIFIED: the first player wins 4^d for every d >= 4.");
}
