import OMAReductions.R_HajosConjecture_hajos_conjecture_variants_five_six_R1

/-!
# Clique case for Hajós' conjecture (k = 5, 6)

Proves `H1` of `HajosConjecture.hajos_conjecture.variants.five_six.R1`:
if `G` is not `k`-clique-free, any `k`-clique gives a subdivision model of `K_k` in `G`
using single-edge paths with no internal vertices.
-/

open SimpleGraph HajosConjecture

theorem OMA.solution : OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R1.H1 := by
  classical
  intro V _ G k _ _ hnotfree
  unfold SimpleGraph.CliqueFree at hnotfree
  push Not at hnotfree
  obtain ⟨t, ht⟩ := hnotfree
  have hcard : Fintype.card t = k := by simpa using ht.card_eq
  let e : Fin k ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin k → V := fun i => (e i).val
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hadj : ∀ w w' : Fin k, (completeGraph (Fin k)).Adj w w' → G.Adj (f w) (f w') := by
    intro w w' hww'
    exact ht.isClique (e w).property (e w').property (hf_inj.ne hww')
  let P : ∀ w w' : Fin k, (completeGraph (Fin k)).Adj w w' → G.Walk (f w) (f w') :=
    fun w w' h => SimpleGraph.Walk.cons (hadj w w' h) SimpleGraph.Walk.nil
  refine ⟨f, P, ?_⟩
  refine
    { injective := hf_inj
      isPath := fun w w' h =>
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [(hadj w w' h).ne])
      internal_avoid := fun w w' h x hx => by
        simp [P] at hx
      internal_disjoint := fun w₁ w₁' h₁ w₂ w₂' h₂ _ x hx => by
        simp [P] at hx }
