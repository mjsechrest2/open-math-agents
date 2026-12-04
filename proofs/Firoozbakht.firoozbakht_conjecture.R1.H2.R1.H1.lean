import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1

/-!
# Natural-number power inequality implies Firoozbakht sequence monotonicity

Proves `H1` of `Firoozbakht.firoozbakht_conjecture.R1.H2.R1`.
-/

open Real

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  have hnat := h n hn
  have hreal : (((n + 1).nth Nat.Prime : ℝ)) ^ (n + 1) < ((n.nth Nat.Prime : ℝ)) ^ (n + 2) := by
    exact_mod_cast hnat
  have hp1_pos : (0 : ℝ) < ((n + 1).nth Nat.Prime : ℝ) := by
    have : ((n + 1).nth Nat.Prime).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    exact_mod_cast this.pos
  have hp0_pos : (0 : ℝ) < (n.nth Nat.Prime : ℝ) := by
    have : (n.nth Nat.Prime).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    exact_mod_cast this.pos
  have hnth_eq : ∀ k : ℕ, (k.nth Prime : ℝ) = (k.nth Nat.Prime : ℝ) := fun k => by
    congr 1
    have hpred : (Prime : ℕ → Prop) = Nat.Prime := funext fun m => propext Nat.prime_iff.symm
    rw [hpred]
  unfold Firoozbakht.firoozbakhtSeq
  rw [hnth_eq (n + 1), hnth_eq n]
  have hpos1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have hprod_pos : (0 : ℝ) < (n + 1 : ℝ) * (n + 2 : ℝ) := mul_pos hpos1 hpos2
  have hpow : (((n + 1).nth Nat.Prime : ℝ) ^ (1 / ((n + 1 : ℕ) + 1 : ℝ))) ^ ((n + 1 : ℝ) * (n + 2 : ℝ)) <
      ((n.nth Nat.Prime : ℝ) ^ (1 / (n + 1 : ℝ))) ^ ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
    rw [← Real.rpow_mul hp1_pos.le, ← Real.rpow_mul hp0_pos.le]
    have he1 : (1 / ((n + 1 : ℕ) + 1 : ℝ)) * ((n + 1 : ℝ) * (n + 2 : ℝ)) = ((n + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hpos2.ne']; ring
    have he2 : (1 / (n + 1 : ℝ)) * ((n + 1 : ℝ) * (n + 2 : ℝ)) = ((n + 2 : ℕ) : ℝ) := by
      push_cast; field_simp [hpos1.ne']
    rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast]
    exact hreal
  have h1_nn : 0 ≤ ((n + 1).nth Nat.Prime : ℝ) ^ (1 / ((n + 1 : ℕ) + 1 : ℝ)) :=
    Real.rpow_nonneg hp1_pos.le _
  have h2_nn : 0 ≤ (n.nth Nat.Prime : ℝ) ^ (1 / (n + 1 : ℝ)) :=
    Real.rpow_nonneg hp0_pos.le _
  exact (Real.rpow_lt_rpow_iff h1_nn h2_nn hprod_pos).mp hpow
