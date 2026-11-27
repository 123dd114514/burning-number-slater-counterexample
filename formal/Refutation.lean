import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
AutoGraphForge candidate fe71fb58 (audit rank 16): a refutation of the full statement.
Conjecture is quantified over arbitrary finite vertex types and all simple graphs.
No input data, external test results or native evaluator are imported into the proof.
-/
namespace GraphBurningAudit

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Identical definition body to the author's `SimpleGraph.degreesDesc`. -/
noncomputable def degreesDesc (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map (fun v => G.degree v)).sort (· ≥ ·)

/-- Identical definition body to the author's `SimpleGraph.slaterNumber` (local namespace). -/
noncomputable def slaterNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf { k | Fintype.card V ≤ k + ((degreesDesc G).take k).sum }

/-- Simultaneous round. Only vertices in the OLD set `S` spread. -/
def step (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (source : V) : Finset V :=
  insert source (S ∪ Finset.univ.filter (fun v => ∃ w ∈ S, G.Adj w v))

/-- Exact successful continuation. Zero rounds succeeds iff all vertices are already burnt.
Each subsequent round chooses any vertex not burnt at the START of that round. -/
def BurnsFrom (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ → Prop
  | 0 => S = Finset.univ
  | t+1 => ∃ x : V, x ∉ S ∧ BurnsFrom G (step G S x) t

/-- No cutoff, special-case witness or supplementary winning condition. -/
noncomputable def burningNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {t | BurnsFrom G ∅ t}

section Minimum
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Membership specification for a single simultaneous round. -/
theorem mem_step (S : Finset V) (x v : V) :
    v ∈ step G S x ↔ v = x ∨ v ∈ S ∨ ∃ w ∈ S, G.Adj w v := by
  simp [step]

/-- There is a legal finishing schedule for every finite graph, even from any initial state.
This rules out an empty infimum masquerading as a minimum. -/
theorem finishing_time_exists (S : Finset V) : ∃ t, BurnsFrom G S t := by
  by_cases h : S = Finset.univ
  · exact ⟨0, h⟩
  · have hmissing : ∃ x : V, x ∉ S := by
      by_contra! hfull
      apply h
      exact Finset.eq_univ_iff_forall.mpr hfull
    obtain ⟨x, hx⟩ := hmissing
    have hin : insert x S ⊆ step G S x := by
      intro v hv
      rcases Finset.mem_insert.mp hv with he | he
      · exact (mem_step G S x v).mpr (.inl he)
      · exact (mem_step G S x v).mpr (.inr (.inl he))
    have hcard : S.card + 1 ≤ (step G S x).card := by simpa [hx] using Finset.card_le_card hin

    have hb : (step G S x).card ≤ Fintype.card V := Finset.card_le_univ _
    obtain ⟨t, ht⟩ := finishing_time_exists (step G S x)
    exact ⟨t+1, x, hx, ht⟩
termination_by Fintype.card V - S.card
decreasing_by omega

theorem burningNumber_attained : BurnsFrom G ∅ (burningNumber G) :=
  Nat.sInf_mem (s := {t | BurnsFrom G ∅ t}) (finishing_time_exists G ∅)

theorem burningNumber_le_of_burns {t : ℕ} (h : BurnsFrom G ∅ t) : burningNumber G ≤ t :=
  Nat.sInf_le (s := {t | BurnsFrom G ∅ t}) h
end Minimum

/-- Classical decisions are supplied internally; they do NOT restrict the graph domain.
Quantifiers and premises: all V, finite, all simple graphs, at least two vertices, connected. -/
noncomputable def OriginalConjecture : Prop := by
  classical
  exact ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    (2 ≤ Fintype.card V ∧ G.Connected) → burningNumber G ≤ slaterNumber G + 1

omit [DecidableEq V] in
/-- Supplying classical decision procedures instead of executable ones changes no invariant. -/
theorem bound_decisions (G : SimpleGraph V) (e₁ e₂ : DecidableEq V) (d₁ d₂ : DecidableRel G.Adj) :
    (@burningNumber V _ e₁ G d₁ ≤ @slaterNumber V _ G d₁ + 1) ↔
    (@burningNumber V _ e₂ G d₂ ≤ @slaterNumber V _ G d₂ + 1) := by
  cases Subsingleton.elim e₁ e₂
  cases Subsingleton.elim d₁ d₂
  rfl

/-- Labels 0,...,6 form K7. The tail is 0--7--8--...--14. -/
def WAdj (a b : Fin 15) : Prop :=
  (a.val < 7 ∧ b.val < 7 ∧ a ≠ b) ∨
  (a.val = 0 ∧ b.val = 7) ∨ (b.val = 0 ∧ a.val = 7) ∨
  (7 ≤ a.val ∧ 7 ≤ b.val ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val))

instance instWAdj : DecidableRel WAdj := fun a b => by unfold WAdj; infer_instance

def witness : SimpleGraph (Fin 15) where
  Adj := WAdj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instWitnessAdj : DecidableRel witness.Adj := instWAdj

theorem witness_connected : witness.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable witness).mpr
  refine ⟨0, ?_⟩
  have r7 : witness.Reachable 0 7 := SimpleGraph.Adj.reachable (by decide : witness.Adj 0 7)
  have r8 := r7.trans (SimpleGraph.Adj.reachable (by decide : witness.Adj 7 8))
  have r9 := r8.trans (SimpleGraph.Adj.reachable (by decide : witness.Adj 8 9))
  have r10 := r9.trans (SimpleGraph.Adj.reachable (by decide : witness.Adj 9 10))
  have r11 := r10.trans (SimpleGraph.Adj.reachable (by decide : witness.Adj 10 11))
  have r12 := r11.trans (SimpleGraph.Adj.reachable (by decide : witness.Adj 11 12))
  have r13 := r12.trans (SimpleGraph.Adj.reachable (by decide : witness.Adj 12 13))
  have r14 := r13.trans (SimpleGraph.Adj.reachable (by decide : witness.Adj 13 14))
  intro v
  fin_cases v <;> first | exact SimpleGraph.Reachable.rfl | assumption |
    exact SimpleGraph.Adj.reachable (by decide)

/-- Compute the entire sorted sequence with the genuine mathlib degrees, not a supplied table. -/
theorem witness_degrees : degreesDesc witness = [7,6,6,6,6,6,6,2,2,2,2,2,2,2,1] := by
  unfold degreesDesc
  simp_rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  change ((Finset.univ.val.map (fun x : Fin 15 => (Finset.univ.filter (WAdj x)).card)).sort (· ≥ ·)) = _
  rw [Finset.val_univ_fin]
  simp only [Multiset.map_coe, Multiset.coe_sort]
  change (List.map (fun x : Fin 15 => ((List.finRange 15).filter (fun y => decide (WAdj x y))).length)
    (List.finRange 15)).mergeSort (fun a b => decide (a ≥ b)) = _
  have h : List.map (fun x : Fin 15 => ((List.finRange 15).filter (fun y => decide (WAdj x y))).length)
      (List.finRange 15) = [7,6,6,6,6,6,6,2,2,2,2,2,2,2,1] := by decide +kernel
  rw [h]
  apply List.mergeSort_eq_self (· ≥ ·)
  decide

theorem witness_slater : slaterNumber witness = 2 := by
  let A : Set ℕ := { k | Fintype.card (Fin 15) ≤ k + ((degreesDesc witness).take k).sum }
  change sInf A = 2
  have h2 : 2 ∈ A := by dsimp [A]; rw [witness_degrees]; decide
  apply Nat.le_antisymm (Nat.sInf_le h2)
  have hm := Nat.sInf_mem (s := A) ⟨2, h2⟩
  by_contra! h
  have hh : sInf A = 0 ∨ sInf A = 1 := by omega
  rcases hh with h0 | h1
  · rw [h0] at hm; change Fintype.card (Fin 15) ≤ 0 + ((degreesDesc witness).take 0).sum at hm
    rw [witness_degrees] at hm; exact (by decide : ¬ _) hm
  · rw [h1] at hm; change Fintype.card (Fin 15) ≤ 1 + ((degreesDesc witness).take 1).sum at hm
    rw [witness_degrees] at hm; exact (by decide : ¬ _) hm

/-- The mth word is a set of vertices: bit i is membership of vertex i.
The mask representation below is used only to prove a lower bound, with an explicit soundness proof. -/
private def adjacencyWord (x : Fin 15) : Nat :=
  ((List.finRange 15).filter (fun v => decide (WAdj x v))).foldl (fun w v => w ||| (1 <<< v.val)) 0

/-- Word image of a radius-one spread: every set bit contributes its own adjacency word. -/
private def wordSpread (mask : Nat) : Nat :=
  (List.finRange 15).foldl (fun acc i => if mask.testBit i.val then acc ||| adjacencyWord i else acc) mask

private def wordBall (x : Fin 15) : Nat → Nat
  | 0 => 1 <<< x.val
  | r+1 => wordSpread (wordBall x r)

private def Covered (x : Fin 15) (r : Nat) (v : Fin 15) : Prop := (wordBall x r).testBit v.val = true

private instance (x : Fin 15) (r : Nat) (v : Fin 15) : Decidable (Covered x r v) :=
  inferInstanceAs (Decidable ((wordBall x r).testBit v.val = true))

/-- The following are finite local bridge lemmas, verified on EVERY vertex and neighbor.
They do not rely on the mask table being an exact ball: over-approximation is safe here. -/
private theorem word_center : ∀ x : Fin 15, Covered x 0 x := by decide +kernel
private theorem word_old0 : ∀ x v : Fin 15, Covered x 0 v → Covered x 1 v := by decide +kernel
private theorem word_old1 : ∀ x v : Fin 15, Covered x 1 v → Covered x 2 v := by decide +kernel
private theorem word_edge0 : ∀ x w v : Fin 15, Covered x 0 w → witness.Adj w v → Covered x 1 v := by decide +kernel
private theorem word_edge1 : ∀ x w v : Fin 15, Covered x 1 w → witness.Adj w v → Covered x 2 v := by decide +kernel

private def fullWord := 32767 -- bits 0 through 14
private theorem full_of_all_bits (w : Nat) (h : ∀ v : Fin 15, w.testBit v.val = true) :
    w &&& fullWord = fullWord := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 15
  · rw [h ⟨i,hi⟩]; simp
  · have hf : fullWord.testBit i = false := by
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : fullWord < 2^15)
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 15 ≤ i)))
    rw [hf]; simp

private theorem miss3 : ∀ a b c : Fin 15,
    (wordBall a 2 ||| wordBall b 1 ||| wordBall c 0) &&& fullWord ≠ fullWord := by decide +kernel

private theorem no_three (a b c : Fin 15) :
    step witness (step witness (step witness ∅ a) b) c ≠ Finset.univ := by
  let S1 := step witness ∅ a
  let S2 := step witness S1 b
  intro h
  have cover1 (v : Fin 15) (hv : v ∈ S1) : Covered a 0 v := by
    have he : v = a := by simpa [S1, mem_step] using hv
    exact he ▸ word_center a
  have cover2 (v : Fin 15) (hv : v ∈ S2) : Covered a 1 v ∨ Covered b 0 v := by
    rcases (mem_step witness S1 b v).mp hv with he | hs | ⟨w,hw,had⟩
    · exact Or.inr (he ▸ word_center b)
    · exact Or.inl (word_old0 _ _ (cover1 _ hs))
    · exact Or.inl (word_edge0 _ _ _ (cover1 _ hw) had)
  apply miss3 a b c
  apply full_of_all_bits
  intro v
  have hv : v ∈ step witness S2 c := h.symm ▸ Finset.mem_univ v
  rcases (mem_step witness S2 c v).mp hv with he | hs | ⟨w,hw,had⟩
  · have hc : Covered c 0 v := he ▸ word_center c
    simp [Nat.testBit_or, show (wordBall c 0).testBit v.val = true from hc]
  · rcases cover2 _ hs with ha | hb
    · simp [Nat.testBit_or, show (wordBall a 2).testBit v.val = true from word_old1 _ _ ha]
    · simp [Nat.testBit_or, show (wordBall b 1).testBit v.val = true from word_old0 _ _ hb]
  · rcases cover2 _ hw with ha | hb
    · simp [Nat.testBit_or, show (wordBall a 2).testBit v.val = true from word_edge1 _ _ _ ha had]
    · simp [Nat.testBit_or, show (wordBall b 1).testBit v.val = true from word_edge0 _ _ _ hb had]

private theorem step_full (x : Fin 15) : step witness Finset.univ x = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro v; exact (mem_step witness _ _ _).mpr (.inr (.inl (Finset.mem_univ v)))

private theorem no0 : ¬ BurnsFrom witness ∅ 0 := by change (∅ : Finset (Fin 15)) ≠ Finset.univ; decide
private theorem no1 : ¬ BurnsFrom witness ∅ 1 := by
  rintro ⟨a, _, h⟩; change step witness ∅ a = Finset.univ at h
  apply no_three a 0 0; rw [h, step_full, step_full]
private theorem no2 : ¬ BurnsFrom witness ∅ 2 := by
  rintro ⟨a, _, b, _, h⟩; change step witness (step witness ∅ a) b = Finset.univ at h
  apply no_three a b 0; rw [h, step_full]
private theorem no3 : ¬ BurnsFrom witness ∅ 3 := by
  rintro ⟨a, _, b, _, c, _, h⟩; exact no_three a b c h

theorem witness_four : BurnsFrom witness ∅ 4 := by
  refine ⟨0, by decide, 10, by decide, 12, by decide, 14, by decide, ?_⟩
  change step witness (step witness (step witness (step witness ∅ 0) 10) 12) 14 = Finset.univ
  decide +kernel

theorem witness_burning : burningNumber witness = 4 := by
  have hu := burningNumber_le_of_burns witness witness_four
  have facts := burningNumber_attained witness
  generalize burningNumber witness = b at hu facts ⊢
  interval_cases b <;> first | exact False.elim (no0 facts) | exact False.elim (no1 facts) |
    exact False.elim (no2 facts) | exact False.elim (no3 facts) | rfl

theorem refutation : ¬ OriginalConjecture.{0} := by
  intro conjecture
  have classicalBound := conjecture (Fin 15) witness ⟨by decide, witness_connected⟩
  have bad : burningNumber witness ≤ slaterNumber witness + 1 :=
    (bound_decisions witness _ _ _ _).mp classicalBound
  rw [witness_burning, witness_slater] at bad
  omega

#print axioms refutation
end GraphBurningAudit
