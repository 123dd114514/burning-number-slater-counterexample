# Burning number is not bounded by the Slater number

[![Verification](https://github.com/m18964038698-glitch/burning-number-slater-counterexample/actions/workflows/verify.yml/badge.svg)](https://github.com/m18964038698-glitch/burning-number-slater-counterexample/actions/workflows/verify.yml)

A self-contained counterexample, an unbounded family, exact Python checks, and
Lean 4 proofs for a proposed graph-burning inequality from AutoGraphForge.

## Results

The candidate inequality says that every nontrivial finite connected simple
graph satisfies $b(G)\le\operatorname{sl}(G)+1$, where $b$ is the burning number
and $\operatorname{sl}$ is the Slater number.

1. **A 15-vertex counterexample:** take $K_7$ and attach an eight-edge pendant
   path to one clique vertex. It has 29 edges,
   $\operatorname{sl}(G)=2$, and $b(G)=4>3$.
2. **A stronger result:** for $m\ge3$, attach a path with $m+1$ new vertices to
   $K_m$. Then $\operatorname{sl}(G_m)=2$ while
   $b(G_m)\ge\lceil\sqrt{m+3}\rceil$. The burning number is therefore unbounded
   even at Slater number two. No finite-valued function of the Slater number alone
   bounds burning numbers on all such graphs.

The path lower bound follows because a radius-$r$ ball covers at most $2r+1$
vertices of an isometric path, so $t$ burning rounds cover at most $t^2$ of them.
The full proof is in [the Chinese proof note](docs/01_反例与证明.md).
The 15-vertex example is not claimed to be a minimum-order counterexample.

**This is not a refutation of the standard Burning Number Conjecture.** The
target is the separate Slater-number candidate `fe71fb58` in AutoGraphForge.

## Files and formal statements

| Material | Location |
|---|---|
| Counterexample and infinite-family proof | [docs/01_反例与证明.md](docs/01_反例与证明.md) |
| Source and priority-search boundaries | [docs/02_出处与核查.md](docs/02_出处与核查.md) |
| Research process | [docs/03_研究日志.md](docs/03_研究日志.md) |
| Exact edge list and state-space search | [witness_edges.tsv](witness_edges.tsv), [verify.py](verify.py) |
| Complete counterexample formalization | [formal/Refutation.lean](formal/Refutation.lean), [FullStatement.lean](formal/FullStatement.lean), [Audit.lean](formal/Audit.lean) |
| Formal unboundedness theorem | [formal/Structural.lean](formal/Structural.lean) |
| Archived verification evidence | [evidence/original/](evidence/original/) |

The key Lean declarations are:

- `GraphBurningAudit.exact_witness`: the counterexample and exact invariant values.
- `GraphBurningAudit.original_in_full`: the negation of the original universal
  inequality, with all graph quantifiers present in its type.
- `GraphBurningAudit.Structural.family_unbounded`: fixed Slater number two and
  arbitrarily large burning number.
- `GraphBurningAudit.Structural.no_slater_function_bound`: no bounding function
  of the Slater number alone exists for all nontrivial finite connected graphs.

The stronger four-module formalization is included, not only the earlier
three-module finite counterexample. Exact invariant definitions, graph
connectivity, burning dynamics, edge-list agreement, and the universal
statements are checked within Lean.

## Reproduce

The finite Python verifier uses Python 3.8+ and the standard library only:

```sh
python3 verify.py
```

It independently enumerates reachable burning states and verifies the archived
edge list. Do not use Python's `-O` flag, which disables assertions.

For the formal proof, install Git, Python 3, and
[Elan](https://github.com/leanprover/elan), then run:

```sh
cd formal
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected Mathlib.Combinatorics.SimpleGraph.Finite Mathlib.Data.Multiset.Sort Mathlib.Order.Lattice.Nat Mathlib.Tactic.FinCases Mathlib.Tactic.IntervalCases Mathlib.Order.Interval.Finset.Nat Mathlib.Data.Finset.Sum
lake env python3 ../scripts/check_lean.py
```

The project pins Lean **4.31.0** and mathlib commit
`fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. The checker recompiles all four
own modules with `--trust=0` and warnings treated as errors, then runs the
official `leanchecker` on each module. The audited final theorems use only
`propext`, `Classical.choice`, and `Quot.sound`. Replay uses Lean's official
checker, not an independently implemented proof assistant.

`lake build GraphBurningAudit` is the normal Lake build alternative.
On Windows, use `python` instead of `python3` if needed.

## Attribution and status

The exact target is candidate `fe71fb58`, rank 16 in the AutoGraphForge source
snapshot at commit `4d1a8afc99447cacd2328cca20e47b6493e8dbc5`:
[original audit table](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/audit_top100.tex).
The equivalent rank-17 statement is not counted as a separate contribution.
[references/](references/) preserves the attributed candidate excerpts.

The standard burning model and path lower bound have existing literature; this
repository does not claim to have invented them. See the source note for
references and the limits of the priority search. The work was developed with
AI assistance and is shared for inspection, not presented as journal-reviewed
or guaranteed globally novel. Corrections and stars are welcome.
