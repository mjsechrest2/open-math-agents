import OMAReductions.R_Irrational_algebraicIndependent_e_pi_R1

/-!
# Normalized integer exponential-polynomial reduction for algebraic independence of `e` and `π`

Proves `H1` of `Irrational.algebraicIndependent_e_pi.R1`.
-/

open Finset MvPolynomial

theorem OMA.solution : OMA.R_Irrational_algebraicIndependent_e_pi_R1.H1 := by
  intro h
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hP0
  have hsupp_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP0
  let a : ℕ := P.support.inf' hsupp_ne (fun s => s 0)
  let b : ℕ := P.support.inf' hsupp_ne (fun s => s 1)
  have ha_le : ∀ s ∈ P.support, a ≤ s 0 := fun s hs => Finset.inf'_le _ hs
  have hb_le : ∀ s ∈ P.support, b ≤ s 1 := fun s hs => Finset.inf'_le _ hs
  obtain ⟨sa, hsa, hsa0⟩ := Finset.exists_mem_eq_inf' hsupp_ne (fun s => s 0)
  obtain ⟨sb, hsb, hsb1⟩ := Finset.exists_mem_eq_inf' hsupp_ne (fun s => s 1)
  let d : ℕ := P.support.sup (fun s => max (s 0 - a) (s 1 - b))
  let D : ℕ := ∏ s ∈ P.support, (P.coeff s).den
  have hD_pos : 0 < D := Finset.prod_pos fun s _ => (P.coeff s).pos
  let intCoeff (s : Fin 2 →₀ ℕ) : ℤ :=
    if hs : s ∈ P.support then
      (P.coeff s).num * ((D / (P.coeff s).den : ℕ) : ℤ)
    else 0
  have hintCoeff_cast : ∀ s : Fin 2 →₀ ℕ, (intCoeff s : ℚ) = (D : ℚ) * P.coeff s := by
    intro s
    by_cases hs : s ∈ P.support
    · simp only [intCoeff, dif_pos hs]
      have hdvd : (P.coeff s).den ∣ D := Finset.dvd_prod_of_mem _ hs
      have hmul : (D / (P.coeff s).den : ℕ) * (P.coeff s).den = D := Nat.div_mul_cancel hdvd
      have hden_ne : ((P.coeff s).den : ℚ) ≠ 0 := by exact_mod_cast (P.coeff s).pos.ne'
      have hmul_q : ((D / (P.coeff s).den : ℕ) : ℚ) * ((P.coeff s).den : ℚ) = (D : ℚ) := by
        exact_mod_cast hmul
      rw [Int.cast_mul, Int.cast_natCast]
      conv_rhs => rw [← Rat.num_div_den (P.coeff s)]
      field_simp [hden_ne]
      linear_combination ((P.coeff s).num : ℚ) * hmul_q
    · simp only [intCoeff, dif_neg hs, Int.cast_zero]
      have h0 : P.coeff s = 0 := by simpa [MvPolynomial.mem_support_iff] using hs
      simp [h0]
  have hintCoeff_ne : ∀ s ∈ P.support, intCoeff s ≠ 0 := by
    intro s hs heq
    have hq : (D : ℚ) * P.coeff s = 0 := by
      rw [← hintCoeff_cast s, heq, Int.cast_zero]
    have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hc0 : P.coeff s = 0 := (mul_eq_zero.mp hq).resolve_left hD_ne
    exact (MvPolynomial.mem_support_iff.mp hs) hc0
  let mkF (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (a + i) + Finsupp.single 1 (b + j)
  have hmkF_eq : ∀ s ∈ P.support, mkF (s 0 - a) (s 1 - b) = s := by
    intro s hs
    ext k
    fin_cases k
    · simp [mkF, Nat.add_sub_of_le (ha_le s hs)]
    · simp [mkF, Nat.add_sub_of_le (hb_le s hs)]
  let c : Fin (d + 1) → Fin (d + 1) → ℤ := fun i j => intCoeff (mkF i j)
  have hsum_zero :
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (c i j : ℝ) * Real.exp (i : ℝ) * Real.pi ^ (j : ℕ)) = 0 := by
    have haeval : (D : ℝ) * (MvPolynomial.aeval ![Real.exp 1, Real.pi] P) = 0 := by
      rw [hP, mul_zero]
    have hexp_eval :
        (D : ℝ) * (MvPolynomial.aeval ![Real.exp 1, Real.pi] P) =
          Real.exp (a : ℝ) * Real.pi ^ b *
            (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
              (c i j : ℝ) * Real.exp (i : ℝ) * Real.pi ^ (j : ℕ)) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
      have hterm : ∀ s ∈ P.support,
          (D : ℝ) * ((algebraMap ℚ ℝ (P.coeff s)) * ∏ k : Fin 2, (![Real.exp 1, Real.pi] k) ^ s k) =
            (intCoeff s : ℝ) * Real.exp (s 0 : ℝ) * Real.pi ^ (s 1) := by
        intro s _
        rw [Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hq : ((intCoeff s : ℚ) : ℝ) = ((D : ℚ) * P.coeff s : ℝ) := by
          exact_mod_cast hintCoeff_cast s
        push_cast at hq
        change (D : ℝ) * (((P.coeff s : ℚ) : ℝ) * (Real.exp 1 ^ s 0 * Real.pi ^ s 1)) = _
        rw [← Real.exp_nat_mul, mul_one, ← mul_assoc, ← hq]
        ring
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.mul_sum]
      have hdouble :
          (∑ i : Fin (d + 1),
            Real.exp (a : ℝ) * Real.pi ^ b *
              ∑ j : Fin (d + 1), (c i j : ℝ) * Real.exp (i : ℝ) * Real.pi ^ (j : ℕ)) =
          ∑ p : Fin (d + 1) × Fin (d + 1),
            (intCoeff (mkF p.1 p.2) : ℝ) * Real.exp ((a + p.1 : ℕ) : ℝ) * Real.pi ^ (b + p.2 : ℕ) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [c]
        push_cast
        rw [Real.exp_add, pow_add]
        ring
      rw [hdouble]
      symm
      rw [← Finset.sum_filter_of_ne (p := fun p : Fin (d + 1) × Fin (d + 1) => mkF p.1 p.2 ∈ P.support)]
      · refine Finset.sum_bij (fun p _ => mkF p.1 p.2) ?_ ?_ ?_ ?_
        · intro p hp
          exact (Finset.mem_filter.mp hp).2
        · intro p₁ _ p₂ _ heq
          have h0 : a + (p₁.1 : ℕ) = a + (p₂.1 : ℕ) := by
            have := DFunLike.congr_fun heq 0
            simpa [mkF] using this
          have h1 : b + (p₁.2 : ℕ) = b + (p₂.2 : ℕ) := by
            have := DFunLike.congr_fun heq 1
            simpa [mkF] using this
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · intro s hs
          have hi_lt : s 0 - a < d + 1 :=
            Nat.lt_succ_of_le (le_trans (le_max_left _ _) (Finset.le_sup (f := fun s => max (s 0 - a) (s 1 - b)) hs))
          have hj_lt : s 1 - b < d + 1 :=
            Nat.lt_succ_of_le (le_trans (le_max_right _ _) (Finset.le_sup (f := fun s => max (s 0 - a) (s 1 - b)) hs))
          refine ⟨(⟨s 0 - a, hi_lt⟩, ⟨s 1 - b, hj_lt⟩), ?_, hmkF_eq s hs⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hmkF_eq s hs]⟩
        · intro p _
          have h0 : (mkF p.1 p.2) 0 = a + p.1 := by simp [mkF]
          have h1 : (mkF p.1 p.2) 1 = b + p.2 := by simp [mkF]
          rw [h0, h1]
      · intro p _ hne
        by_contra hnot
        apply hne
        simp only [intCoeff, dif_neg hnot, Int.cast_zero, zero_mul]
    rw [hexp_eval] at haeval
    have hfactor : Real.exp (a : ℝ) * Real.pi ^ b ≠ 0 :=
      mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero _ Real.pi_ne_zero)
    exact (mul_eq_zero.mp haeval).resolve_left hfactor
  have hrow0 : ∃ j : Fin (d + 1), c 0 j ≠ 0 := by
    have hlt : sa 1 - b < d + 1 :=
      Nat.lt_succ_of_le (le_trans (le_max_right _ _) (Finset.le_sup (f := fun s => max (s 0 - a) (s 1 - b)) hsa))
    refine ⟨⟨sa 1 - b, hlt⟩, ?_⟩
    simp only [c, Fin.val_zero]
    have heq : mkF 0 (sa 1 - b) = sa := by
      have := hmkF_eq sa hsa
      rw [← hsa0, Nat.sub_self] at this
      exact this
    rw [heq]
    exact hintCoeff_ne sa hsa
  have hcol0 : ∃ i : Fin (d + 1), c i 0 ≠ 0 := by
    have hlt : sb 0 - a < d + 1 :=
      Nat.lt_succ_of_le (le_trans (le_max_left _ _) (Finset.le_sup (f := fun s => max (s 0 - a) (s 1 - b)) hsb))
    refine ⟨⟨sb 0 - a, hlt⟩, ?_⟩
    simp only [c, Fin.val_zero]
    have heq : mkF (sb 0 - a) 0 = sb := by
      have := hmkF_eq sb hsb
      rw [← hsb1, Nat.sub_self] at this
      exact this
    rw [heq]
    exact hintCoeff_ne sb hsb
  have hpos_term : ∃ i j : Fin (d + 1), 0 < (i : ℕ) + (j : ℕ) ∧ c i j ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hsum_single :
        (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (c i j : ℝ) * Real.exp (i : ℝ) * Real.pi ^ (j : ℕ)) = (c 0 0 : ℝ) := by
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · rw [Finset.sum_eq_single (0 : Fin (d + 1))]
        · simp
        · intro j _ hj0
          have hpos : 0 < ((0 : Fin (d + 1)) : ℕ) + (j : ℕ) := by
            have : 0 < (j : ℕ) := Nat.pos_of_ne_zero (fun h0 => hj0 (Fin.ext h0))
            omega
          simp [hnone 0 j hpos]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro i _ hi0
        refine Finset.sum_eq_zero fun j _ => ?_
        have hpos : 0 < (i : ℕ) + (j : ℕ) := by
          have : 0 < (i : ℕ) := Nat.pos_of_ne_zero (fun h0 => hi0 (Fin.ext h0))
          omega
        simp [hnone i j hpos]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hsum_single] at hsum_zero
    obtain ⟨j, hj⟩ := hrow0
    have hj0 : j = 0 := by
      by_contra hne
      have hpos : 0 < ((0 : Fin (d + 1)) : ℕ) + (j : ℕ) := by
        have : 0 < (j : ℕ) := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
        omega
      exact hj (hnone 0 j hpos)
    subst hj0
    exact hj (by exact_mod_cast hsum_zero)
  exact h d c hrow0 hcol0 hpos_term hsum_zero
