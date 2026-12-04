import OMAReductions.R_Green31_green_31_variants_sidon_01n_R1

/-!
# Bridge from 100th-power integer bound to real `(2^n)^0.51` bound for binary Sidon sets

Proves `H1` of `Green31.green_31.variants.sidon_01n.R1`.
-/

open Filter

theorem OMA.solution : OMA.R_Green31_green_31_variants_sidon_01n_R1.H1 := by
  rintro ⟨S, hSidon, hEv⟩
  refine ⟨S, hSidon, hEv.mono fun n hn => ?_⟩
  have hpow : (((2 : ℝ) ^ n) ^ (0.51 : ℝ)) ^ (100 : ℕ) = (2 : ℝ) ^ (51 * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have h51 : (0.51 : ℝ) * (100 : ℕ) = (51 : ℕ) := by norm_num
    rw [h51, Real.rpow_natCast, ← pow_mul, mul_comm]
  have hle : (((2 : ℝ) ^ n) ^ (0.51 : ℝ)) ^ (100 : ℕ) ≤ ((S n).card : ℝ) ^ (100 : ℕ) := by
    rw [hpow]
    exact_mod_cast hn
  exact le_of_pow_le_pow_left₀ (by norm_num : (100 : ℕ) ≠ 0) (Nat.cast_nonneg _) hle
