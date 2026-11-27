import FullStatement

/-! The audited public statement is repeated in FULL here. The only input to the main
proof is Lean source. The edge list below is an additional cross-check, not a premise. -/
namespace GraphBurningAudit
universe u

/-- Independent transcription of the 29 rows in the archived witness_edges.tsv.
Labels: c0,...,c6 are 0,...,6 and v1,...,v8 are 7,...,14. -/
def archiveEdges : List (Fin 15 × Fin 15) :=
  [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2),
   (1,3), (1,4), (1,5), (1,6), (2,3), (2,4), (2,5),
   (2,6), (3,4), (3,5), (3,6), (4,5), (4,6), (5,6),
   (0,7), (7,8), (8,9), (9,10), (10,11), (11,12), (12,13),
   (13,14)]

theorem witness_matches_archive : ∀ a b : Fin 15, witness.Adj a b ↔
    (a,b) ∈ archiveEdges ∨ (b,a) ∈ archiveEdges := by decide +kernel

theorem exact_witness : (2 ≤ Fintype.card (Fin 15) ∧ witness.Connected) ∧
    slaterNumber witness = 2 ∧ burningNumber witness = 4 :=
  ⟨⟨by decide, witness_connected⟩, witness_slater, witness_burning⟩

open scoped Classical in
/-- The negation explicitly quantifies over all finite types and graphs; with no graph
restricted to the K7-plus-tail family, no graph restriction on the sources, and no cutoff. -/
theorem original_in_full : ¬ (∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    (2 ≤ Fintype.card V ∧ G.Connected) → burningNumber G ≤ slaterNumber G + 1) :=
  original_conjecture_false

#print OriginalConjecture
#check @original_in_full
#print axioms exact_witness
#print axioms witness_matches_archive
#print axioms original_in_full

/-- info: 'GraphBurningAudit.original_in_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms original_in_full
end GraphBurningAudit
