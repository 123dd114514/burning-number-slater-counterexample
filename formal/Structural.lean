import Audit
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Sum

/-! Structural strengthening for the original (not a redefined) pair of invariants. -/
namespace GraphBurningAudit.Structural
universe u
open GraphBurningAudit

section Projection
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (p : V → ℕ) (hLip : ∀ v w, G.Adj v w → p v ≤ p w + 1)
include hLip

/-- For t rounds left, previously burnt vertices are already covered to radius t.
New ignitions contribute at most t² projected levels in total. -/
private theorem projected_cover (t : ℕ) (S : Finset V) (B : Finset ℕ)
    (hB : ∀ y ∈ S, ∀ j : ℕ, j ≤ p y + t → p y ≤ j + t → j ∈ B)
    (h : BurnsFrom G S t) : ∃ C : Finset ℕ,
    C.card ≤ B.card + t*t ∧ ∀ v : V, p v ∈ C := by
  induction t generalizing S B with
  | zero =>
    change S = Finset.univ at h
    subst S
    exact ⟨B, by simp, fun v => hB v (Finset.mem_univ v) _ (by omega) (by omega)⟩
  | succ t ih =>
    obtain ⟨x, _, hx⟩ := h
    let I := Finset.Icc (p x - t) (p x + t)
    have hi : I.card ≤ 2*t+1 := by dsimp [I]; rw [Nat.card_Icc]; omega
    have hcover (v : V) (hv : v ∈ step G S x) (j : ℕ)
        (h₁ : j ≤ p v + t) (h₂ : p v ≤ j+t) : j ∈ B ∪ I := by
      rcases (mem_step G S x v).mp hv with he | hv | ⟨w,hw,hadj⟩
      · subst v; apply Finset.mem_union_right; apply Finset.mem_Icc.mpr; constructor <;> omega
      · exact Finset.mem_union_left _ (hB v hv j (by omega) (by omega))
      · have h₃ := hLip w v hadj
        have h₄ := hLip v w hadj.symm
        exact Finset.mem_union_left _ (hB w hw j (by omega) (by omega))
    obtain ⟨C,hcard,hp⟩ := ih _ (B ∪ I) hcover hx
    have hsum := Finset.card_union_le B I
    refine ⟨C, ?_, hp⟩
    rw [Nat.succ_mul, Nat.mul_succ]; omega

/-- Any interval of L levels realized by a graph map changing by ≤1 on each edge
requires at least √L burning rounds; no centers are assumed to lie on a specified path. -/
theorem projected_lower (L : ℕ) (surj : ∀ i < L, ∃ v : V, p v = i) :
    L ≤ burningNumber G * burningNumber G := by
  obtain ⟨C,hcard,hp⟩ := projected_cover G p hLip (burningNumber G) ∅ ∅
    (by simp) (burningNumber_attained G)
  have hsub : Finset.range L ⊆ C := by
    intro i hi; obtain ⟨v,rfl⟩ := surj i (Finset.mem_range.mp hi); exact hp v
  simpa using (Finset.card_le_card hsub).trans hcard
end Projection

/-- m = n+3 clique vertices and m+1 fresh pendant-path vertices. -/
abbrev Vtx (n : ℕ) := Fin (n+3) ⊕ Fin (n+4)
private def Adj (n : ℕ) : Vtx n → Vtx n → Prop
  | .inl a, .inl b => a ≠ b
  | .inl a, .inr b => a.val = 0 ∧ b.val = 0
  | .inr a, .inl b => b.val = 0 ∧ a.val = 0
  | .inr a, .inr b => a.val+1 = b.val ∨ b.val+1 = a.val

private instance decAdj (n : ℕ) : DecidableRel (Adj n) :=
  fun a b => by cases a <;> cases b <;> unfold Adj <;> infer_instance

def family (n : ℕ) : SimpleGraph (Vtx n) where
  Adj := Adj n
  symm := ⟨by intro a b; cases a <;> cases b <;> simp only [Adj]; exacts [Ne.symm, id, id, Or.symm]⟩
  loopless := ⟨by intro a; cases a <;> simp [Adj]⟩
instance (n : ℕ) : DecidableRel (family n).Adj := decAdj n

private def height {n : ℕ} : Vtx n → ℕ
  | .inl a => if a.val = 0 then 1 else 0
  | .inr a => a.val+2

private theorem lip (n : ℕ) (a b : Vtx n) (h : (family n).Adj a b) : height a ≤ height b + 1 := by
  change Adj n a b at h
  cases a <;> cases b <;> simp only [height, Adj] at * <;> (try split_ifs at *) <;> omega

private theorem levels (n i : ℕ) (hi : i < n+6) : ∃ v : Vtx n, height v = i := by
  rcases i with _ | i
  · exact ⟨.inl ⟨1,by omega⟩,rfl⟩
  · rcases i with _ | i
    · exact ⟨.inl ⟨0,by omega⟩,rfl⟩
    · exact ⟨.inr ⟨i,by omega⟩,rfl⟩

theorem family_burning_bound (n : ℕ) : n+6 ≤ burningNumber (family n) * burningNumber (family n) :=
  projected_lower (family n) height (lip n) (n+6) (levels n)

private theorem tail_reach (n j : ℕ) (hj : j < n+4) :
    (family n).Reachable (.inl 0) (.inr ⟨j,hj⟩) := by
  induction j with
  | zero => exact SimpleGraph.Adj.reachable (show Adj n (.inl 0) (.inr ⟨0,hj⟩) from ⟨rfl,rfl⟩)
  | succ j ih =>
    have hj' : j < n+4 := by omega
    apply (ih hj').trans
    apply SimpleGraph.Adj.reachable
    exact Or.inl rfl

theorem family_connected (n : ℕ) : (family n).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl 0, ?_⟩
  intro v; cases v with
  | inl a =>
    by_cases h : a = 0
    · subst a; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (show Adj n (.inl 0) (.inl a) from Ne.symm h)
  | inr a => exact tail_reach n a.val a.isLt

private theorem clique_neigh (n : ℕ) (a : Fin (n+3)) :
    (family n).neighborFinset (.inl a) =
      (Finset.univ.erase a).disjSum (if a.val = 0 then ({0} : Finset (Fin (n+4))) else ∅) := by
  ext v; cases v with
  | inl b => simp [family, Adj, ne_comm]
  | inr b =>
    by_cases ha : a.val = 0
    · rw [SimpleGraph.mem_neighborFinset, Finset.inr_mem_disjSum, if_pos ha, Finset.mem_singleton]
      change (a.val = 0 ∧ b.val = 0) ↔ b = 0
      exact ⟨fun h => Fin.ext h.2, fun h => ⟨ha, congrArg Fin.val h⟩⟩
    · rw [SimpleGraph.mem_neighborFinset, Finset.inr_mem_disjSum, if_neg ha]
      change (a.val = 0 ∧ b.val = 0) ↔ b ∈ (∅ : Finset (Fin (n+4)))
      simp [ha]

private theorem clique_deg (n : ℕ) (a : Fin (n+3)) :
    (family n).degree (.inl a) = if a.val = 0 then n+3 else n+2 := by
  unfold SimpleGraph.degree; rw [clique_neigh, Finset.card_disjSum]
  by_cases ha : a.val = 0 <;> simp [ha]

/-- Each tail vertex can only have its predecessor and successor as neighbors.
At the first tail vertex the predecessor is the clique attachment. At the last vertex
an unused placeholder for the successor does not invalidate the upper bound. -/
private theorem tail_deg (n : ℕ) (a : Fin (n+4)) : (family n).degree (.inr a) ≤ 2 := by
  let pre : Vtx n := if a.val = 0 then .inl 0 else .inr ⟨a.val-1, by omega⟩
  let post : Vtx n := .inr ⟨min (a.val+1) (n+3), by omega⟩
  have incl : (family n).neighborFinset (.inr a) ⊆ {pre,post} := by
    intro v hv; have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
    cases v with
    | inl b =>
      change b.val = 0 ∧ a.val = 0 at hadj
      apply Finset.mem_insert.mpr; left
      simp [pre, hadj.2, show b = 0 from Fin.ext hadj.1]
    | inr b =>
      change a.val + 1 = b.val ∨ b.val + 1 = a.val at hadj
      rcases hadj with hb | hb
      · apply Finset.mem_insert.mpr; right; apply Finset.mem_singleton.mpr
        apply congrArg Sum.inr; apply Fin.ext; change b.val = min (a.val+1) (n+3); omega
      · apply Finset.mem_insert.mpr; left
        have hpos : a.val ≠ 0 := by omega
        simp only [pre, hpos, ↓reduceIte, Sum.inr.injEq]; apply Fin.ext; change b.val = a.val-1; omega
  exact (Finset.card_le_card incl).trans (by simpa using Finset.card_insert_le pre ({post} : Finset (Vtx n)))

private theorem order_eq (n : ℕ) : Fintype.card (Vtx n) = 2*n+7 := by
  simp [Vtx]; omega

private def hub (n : ℕ) : Vtx n := .inl 0
private def other (n : ℕ) : Vtx n := .inl ⟨1,by omega⟩
private theorem hub_deg (n : ℕ) : (family n).degree (hub n) = n+3 := by
  unfold hub; rw [clique_deg n]; rfl
private theorem other_deg (n : ℕ) : (family n).degree (other n) = n+2 := by
  unfold other; rw [clique_deg n]; rfl
private theorem off_hub (n : ℕ) (v : Vtx n) (hv : v ≠ hub n) : (family n).degree v ≤ n+2 := by
  cases v with
  | inl a =>
    have ha : a.val ≠ 0 := by intro h; apply hv; exact congrArg Sum.inl (Fin.ext h)
    simp [clique_deg, ha]
  | inr a => exact (tail_deg n a).trans (by omega)

private theorem split_erase {α : Type*} [DecidableEq α] (v : α) (S : Finset α) (h : v ∈ S) :
    S.val = v ::ₘ (S.erase v).val := by
  calc
    S.val = (insert v (S.erase v)).val := congrArg Finset.val (Finset.insert_erase h).symm
    _ = _ := Finset.insert_val_of_notMem (Finset.notMem_erase _ _)

/-- Identify just the two leading entries of the genuine sorted degree sequence. -/
private theorem leading_degrees (n : ℕ) : ∃ rest : List ℕ,
    degreesDesc (family n) = (n+3) :: (n+2) :: rest := by
  let G := family n
  let S := (Finset.univ : Finset (Vtx n)).erase (hub n)
  let R := S.erase (other n)
  have hne : other n ≠ hub n := by simp [other, hub]
  have hin : other n ∈ S := by simp [S, hne]
  have h₁ : Finset.univ.val = hub n ::ₘ S.val := split_erase _ _ (Finset.mem_univ _)
  have h₂ : S.val = other n ::ₘ R.val := split_erase _ _ hin
  have small (z : ℕ) (hz : z ∈ R.val.map (fun v => G.degree v)) : z ≤ n+2 := by
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hz
    have hh := Finset.erase_subset (other n) S (show v ∈ R from hv)
    exact off_hub n v (Finset.mem_erase.mp hh).1
  have first : ∀ z ∈ ((n+2) ::ₘ (R.val.map (fun v => G.degree v))), z ≤ n+3 := by
    intro z hz; rcases Multiset.mem_cons.mp hz with rfl | hz
    · omega
    · exact (small _ hz).trans (by omega)
  refine ⟨(R.val.map (fun v => G.degree v)).sort (· ≥ ·), ?_⟩
  unfold degreesDesc
  rw [h₁, h₂, Multiset.map_cons, Multiset.map_cons, hub_deg, other_deg]
  rw [Multiset.sort_cons _ _ _ first, Multiset.sort_cons _ _ _ small]

theorem family_slater (n : ℕ) : slaterNumber (family n) = 2 := by
  obtain ⟨rest,hr⟩ := leading_degrees n
  let A : Set ℕ := {k | Fintype.card (Vtx n) ≤ k + ((degreesDesc (family n)).take k).sum}
  have mem_iff (k : ℕ) : k ∈ A ↔ 2*n+7 ≤ k + (((n+3)::(n+2)::rest).take k).sum := by
    dsimp [A]; rw [hr,order_eq]
  have h₂ : 2 ∈ A := by apply (mem_iff 2).mpr; simp; omega
  change sInf A = 2
  apply Nat.le_antisymm (Nat.sInf_le h₂)
  have hm := (mem_iff _).mp (Nat.sInf_mem (s := A) ⟨2,h₂⟩)
  by_contra! h
  have hcase : sInf A = 0 ∨ sInf A = 1 := by omega
  rcases hcase with he | he
  · rw [he] at hm; simp at hm
  · rw [he] at hm; simp at hm; omega

/-- No finite search is involved: a single construction works for every target K. -/
theorem family_unbounded (K : ℕ) : ∃ n : ℕ, (2 ≤ Fintype.card (Vtx n) ∧ (family n).Connected) ∧
    slaterNumber (family n) = 2 ∧ K < burningNumber (family n) := by
  refine ⟨K*K, ⟨?_, family_connected _⟩, family_slater _, ?_⟩
  · rw [order_eq]; omega
  · by_contra! h
    have hb := family_burning_bound (K*K)
    have hb' := Nat.mul_le_mul h h
    omega

private theorem bound_cast {V : Type*} [Fintype V] (G : SimpleGraph V) (f : ℕ → ℕ)
    (e₁ e₂ : DecidableEq V) (d₁ d₂ : DecidableRel G.Adj) :
    (@burningNumber V _ e₁ G d₁ ≤ f (@slaterNumber V _ G d₁)) ↔
    (@burningNumber V _ e₂ G d₂ ≤ f (@slaterNumber V _ G d₂)) := by
  cases Subsingleton.elim e₁ e₂
  cases Subsingleton.elim d₁ d₂
  rfl

open scoped Classical in
/-- No function of the Slater number alone bounds burning on all nontrivial
finite connected simple graphs (in any type universe). -/
theorem no_slater_function_bound : ¬ ∃ f : ℕ → ℕ,
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    (2 ≤ Fintype.card V ∧ G.Connected) → burningNumber G ≤ f (slaterNumber G) := by
  rintro ⟨f, hf⟩
  obtain ⟨n, hpre, hsl, hburn⟩ := family_unbounded (f 2)
  let U := ULift.{u} (Vtx n)
  let eqv : U ≃ Vtx n := Equiv.ulift
  let H := (family n).comap eqv
  let iso : H ≃g family n := SimpleGraph.Iso.comap eqv (family n)
  have hcard : 2 ≤ Fintype.card U := by rw [Fintype.card_congr eqv]; exact hpre.1
  have hc : H.Connected := iso.connected_iff.mpr hpre.2
  have upper := hf U H ⟨hcard,hc⟩
  have upper' : burningNumber H ≤ f (slaterNumber H) := (bound_cast H f _ _ _ _).mp upper
  rw [burning_iso iso, ← slater_iso iso, hsl] at upper'
  exact (not_lt_of_ge upper') hburn

#check @family_unbounded
#check @no_slater_function_bound
#print axioms family_unbounded
#print axioms no_slater_function_bound
/-- info: 'GraphBurningAudit.Structural.no_slater_function_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_slater_function_bound
end GraphBurningAudit.Structural
