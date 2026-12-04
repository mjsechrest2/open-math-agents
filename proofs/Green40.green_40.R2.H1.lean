import OMAReductions.R_Green40_green_40_R2

/-!
# Bridge from integer covering-subspace bound to `Green40.f → ⊤` in `ℝ≥0∞`

Proves `H1` of `Green40.green_40.R2`.
-/

open Filter Topology
open scoped ENNReal

theorem OMA.solution : OMA.R_Green40_green_40_R2.H1 := by
  intro h
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro a
  obtain ⟨M, hM⟩ := exists_nat_gt (a : ℝ)
  obtain ⟨R, hR⟩ := h M
  refine eventually_atTop.mpr ⟨R, fun r hr => ?_⟩
  obtain ⟨N, hN⟩ := hR r hr
  have hM_le : (M : ℝ≥0∞) ≤ Green40.f r := by
    unfold Green40.f
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    unfold Green40.minDensity
    refine le_iInf₂ fun V hV => ?_
    have h2ne0 : (2 ^ n : ℝ≥0∞) ≠ 0 := by positivity
    have h2netop : (2 ^ n : ℝ≥0∞) ≠ ⊤ := by
      exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [ENNReal.le_div_iff_mul_le (Or.inl h2ne0) (Or.inl h2netop)]
    exact_mod_cast hN n hn V hV
  have ha_lt : (a : ℝ≥0∞) < (M : ℝ≥0∞) := by
    exact_mod_cast hM
  exact lt_of_lt_of_le ha_lt hM_le
