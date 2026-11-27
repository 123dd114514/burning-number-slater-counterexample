import Refutation

/-! Invariance under *any* graph isomorphism, including changes of type universe.
This file upgrades the concrete refutation to `¬ OriginalConjecture.{u}` for every u. -/
namespace GraphBurningAudit
universe u v
section Transport
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable (e : G ≃g H)
include e

omit [DecidableEq V] [DecidableEq W] in
theorem degrees_iso : degreesDesc H = degreesDesc G := by
  unfold degreesDesc
  rw [← Multiset.map_univ_val_equiv e.toEquiv, Multiset.map_map]
  congr 1
  congr 1
  funext x
  exact e.degree_eq x

omit [DecidableEq V] [DecidableEq W] in
theorem slater_iso : slaterNumber H = slaterNumber G := by
  unfold slaterNumber
  rw [degrees_iso e, Fintype.card_congr e.toEquiv]

theorem step_related {S : Finset V} {T : Finset W} (h : ∀ v, v ∈ S ↔ e v ∈ T) (x v : V) :
    v ∈ step G S x ↔ e v ∈ step H T (e x) := by
  rw [mem_step, mem_step]
  constructor
  · rintro (rfl | hv | ⟨w,hw,ha⟩)
    · exact .inl rfl
    · exact .inr (.inl ((h _).mp hv))
    · exact .inr (.inr ⟨e w, (h _).mp hw, e.map_adj_iff.mpr ha⟩)
  · rintro (he | hv | ⟨w,hw,ha⟩)
    · exact .inl (e.injective he)
    · exact .inr (.inl ((h _).mpr hv))
    · obtain ⟨z,rfl⟩ := e.surjective w
      exact .inr (.inr ⟨z, (h _).mpr hw, e.map_adj_iff.mp ha⟩)

theorem burns_iso (t : ℕ) {S : Finset V} {T : Finset W} (h : ∀ v, v ∈ S ↔ e v ∈ T) :
    BurnsFrom G S t ↔ BurnsFrom H T t := by
  induction t generalizing S T with
  | zero =>
    change S = Finset.univ ↔ T = Finset.univ
    rw [Finset.eq_univ_iff_forall, Finset.eq_univ_iff_forall]
    constructor
    · intro hs w; obtain ⟨v,rfl⟩ := e.surjective w; exact (h v).mp (hs v)
    · intro ht v; exact (h v).mpr (ht _)
  | succ k ih =>
    constructor
    · rintro ⟨x,hx,hb⟩
      exact ⟨e x, fun h' => hx ((h _).mpr h'), (ih (step_related e h x)).mp hb⟩
    · rintro ⟨w,hw,hb⟩; obtain ⟨x,rfl⟩ := e.surjective w
      exact ⟨x, fun h' => hw ((h _).mp h'), (ih (step_related e h x)).mpr hb⟩

theorem burning_iso : burningNumber G = burningNumber H := by
  unfold burningNumber
  congr 1; ext t
  exact burns_iso e t (fun _ => by simp)
end Transport

/-- The final theorem: no universe restriction, and no restriction of the graph domain. -/
theorem original_conjecture_false : ¬ OriginalConjecture.{u} := by
  classical
  let U := ULift.{u} (Fin 15)
  let f : U ≃ Fin 15 := Equiv.ulift
  let G := witness.comap f
  let e : G ≃g witness := SimpleGraph.Iso.comap f witness
  intro h
  have hcard : 2 ≤ Fintype.card U := by rw [Fintype.card_congr f]; decide
  have hc : G.Connected := e.connected_iff.mpr witness_connected
  have hb := h U G ⟨hcard, hc⟩
  have hd : burningNumber G ≤ slaterNumber G + 1 := (bound_decisions G _ _ _ _).mp hb
  have he : burningNumber witness ≤ slaterNumber witness + 1 := by
    rw [← burning_iso e, slater_iso e]; exact hd
  have actual : burningNumber witness ≤ slaterNumber witness + 1 :=
    (bound_decisions witness _ _ _ _).mp he
  rw [witness_burning, witness_slater] at actual
  omega

#print axioms original_conjecture_false
end GraphBurningAudit
