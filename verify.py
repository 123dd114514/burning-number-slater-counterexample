"""Python 3.8+, standard library only. Run: python verify.py
Exact state-space search, independent of the lower-bound proof.
"""
from collections import deque
from itertools import combinations
from pathlib import Path
import hashlib
import json


def clique_with_tail(m, tail):
    names = [f'c{i}' for i in range(m)] + [f'v{i}' for i in range(1, tail+1)]
    edges = list(combinations(names[:m], 2))
    if tail:
        edges += [('c0', 'v1')] + [(f'v{i}', f'v{i+1}') for i in range(1, tail)]
    return names, edges


def solve(names, edges):
    pos = {v: i for i, v in enumerate(names)}
    adj = [set() for _ in names]
    for a, b in edges:
        i, j = pos[a], pos[b]
        assert i != j and j not in adj[i]
        adj[i].add(j); adj[j].add(i)
    degrees = sorted(map(len, adj), reverse=True)
    slater = next(k for k in range(1, len(adj)+1) if k + sum(degrees[:k]) >= len(adj))
    full = (1 << len(adj))-1
    neigh = [sum(1 << j for j in row) for row in adj]
    def spread(old):
        new = old
        for i in range(len(adj)):
            if old & (1 << i): new |= neigh[i]
        return new
    def breadth_first(s):
        d = [-1]*len(adj); d[s] = 0; q = deque([s])
        while q:
            i = q.popleft()
            for j in adj[i]:
                if d[j] < 0: d[j] = d[i]+1; q.append(j)
        assert min(d) == 0, 'not connected'
        return d
    dist = [breadth_first(i) for i in range(len(adj))]
    # Key: complete burned set at end of round. All future moves depend only on it.
    states = {0}; levels = []
    while full not in states:
        following = set()
        for old in states:
            propagated = spread(old)
            for i in range(len(adj)):
                if not old & (1 << i): following.add(propagated | (1 << i))
        states = following
        levels.append({'round': len(levels)+1, 'distinct_states': len(states),
                       'max_burned': max(bin(x).count('1') for x in states),
                       'can_burn_all': full in states})
    return slater, degrees, dist, levels, spread


def main():
    root = Path(__file__).resolve().parent
    names, edges = clique_with_tail(7, 8)
    # The distributed edge list is checked independently of its row order.
    lines = (root/'witness_edges.tsv').read_text(encoding='utf-8-sig').splitlines()
    assert lines[0] == 'u\tv'
    listed = [tuple(line.split('\t')) for line in lines[1:] if line.strip()]
    assert len(listed) == len(edges) == 29
    assert {frozenset(pair) for pair in listed} == {frozenset(pair) for pair in edges}
    sl, deg, dist, levels, spread = solve(names, listed)
    cert = ['c0','v4','v6','v8']; old = 0; snapshots = []
    for v in cert:
        bit = 1 << names.index(v)
        assert not spread(old) & bit  # This certificate even avoids redundant ignitions.
        old = spread(old) | bit
        snapshots.append([name for i, name in enumerate(names) if old & (1 << i)])
    path = ['c1','c0'] + [f'v{i}' for i in range(1,9)]
    assert all(dist[names.index(x)][names.index(y)] == abs(i-j)
               for i,x in enumerate(path) for j,y in enumerate(path))
    assert old == (1 << len(names))-1 and sl == 2 and len(levels) == 4
    print(json.dumps({'graph': 'K7 plus an eight-edge pendant path', 'n': len(names),
        'edges':len(edges), 'degree_sequence': deg, 'slater': sl, 'burning_number':len(levels),
        'conjectured_upper_bound': sl+1, 'diameter': max(max(row) for row in dist),
        'isometric_path':path, 'exhaustive_search': levels, 'burning_sequence':cert,
        'burned_after_each_round':snapshots,
        'edge_list_sha256':hashlib.sha256((root/'witness_edges.tsv').read_bytes()).hexdigest()},
        indent=2))

if __name__ == '__main__':
    main()
