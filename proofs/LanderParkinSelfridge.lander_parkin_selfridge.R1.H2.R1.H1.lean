import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1

/-!
# Primitive symmetry-reduced non-existence reduction for Lander–Parkin–Selfridge

Proves `H1` of `LanderParkinSelfridge.lander_parkin_selfridge.R1.H2.R1`.
-/

private lemma no_solution_of_primitive
    (h : ∀ (k n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ), 5 ≤ k →
      0 < n → n ≤ m → n + m < k →
      (∀ i, 0 < x i) → (∀ j, 0 < y j) → (∀ i j, x i ≠ y j) →
      (∀ p : ℕ, p.Prime → (∃ i, ¬ p ∣ x i) ∨ (∃ j, ¬ p ∣ y j)) →
      ∑ i, x i ^ k ≠ ∑ j, y j ^ k)
    {k n m : ℕ} (hk : 5 ≤ k) (hn : 0 < n) (hnm : n ≤ m) (hsum_lt : n + m < k) :
    ∀ (S : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ),
      ∑ i, x i = S →
      (∀ i, 0 < x i) → (∀ j, 0 < y j) → (∀ i j, x i ≠ y j) →
      ∑ i, x i ^ k ≠ ∑ j, y j ^ k := by
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro x y hS hx hy hdisj heq
    by_cases hprim : ∀ p : ℕ, p.Prime → (∃ i, ¬ p ∣ x i) ∨ (∃ j, ¬ p ∣ y j)
    · exact h k n m x y hk hn hnm hsum_lt hx hy hdisj hprim heq
    · push Not at hprim
      obtain ⟨p, hp, hpx, hpy⟩ := hprim
      let x' : Fin n → ℕ := fun i => x i / p
      let y' : Fin m → ℕ := fun j => y j / p
      have hx'_mul : ∀ i, p * x' i = x i := fun i => Nat.mul_div_cancel' (hpx i)
      have hy'_mul : ∀ j, p * y' j = y j := fun j => Nat.mul_div_cancel' (hpy j)
      have hx'_pos : ∀ i, 0 < x' i := fun i =>
        Nat.div_pos (Nat.le_of_dvd (hx i) (hpx i)) hp.pos
      have hy'_pos : ∀ j, 0 < y' j := fun j =>
        Nat.div_pos (Nat.le_of_dvd (hy j) (hpy j)) hp.pos
      have hdisj' : ∀ i j, x' i ≠ y' j := fun i j hij =>
        hdisj i j (by rw [← hx'_mul i, ← hy'_mul j, hij])
      have heq' : ∑ i, x' i ^ k = ∑ j, y' j ^ k := by
        have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
        have hmul_eq : p ^ k * ∑ i, x' i ^ k = p ^ k * ∑ j, y' j ^ k := by
          rw [Finset.mul_sum, Finset.mul_sum]
          have hl : ∑ i, p ^ k * x' i ^ k = ∑ i, x i ^ k :=
            Finset.sum_congr rfl fun i _ => by rw [← mul_pow, hx'_mul i]
          have hr : ∑ j, p ^ k * y' j ^ k = ∑ j, y j ^ k :=
            Finset.sum_congr rfl fun j _ => by rw [← mul_pow, hy'_mul j]
          rw [hl, hr, heq]
        exact Nat.eq_of_mul_eq_mul_left hpk_pos hmul_eq
      have hS_lt : ∑ i, x' i < S := by
        rw [← hS]
        have h2 : 2 ≤ p := hp.two_le
        have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
        · have := hx'_mul i; nlinarith [hx'_pos i]
        · have := hx'_mul ⟨0, hn⟩; nlinarith [hx'_pos ⟨0, hn⟩]
      exact ih (∑ i, x' i) hS_lt x' y' rfl hx'_pos hy'_pos hdisj' heq'

theorem OMA.solution : OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1.H1 := by
  intro h k n m x y hk hn hm hx hy hdisj heq
  by_contra hlt
  push Not at hlt
  by_cases hnm : n ≤ m
  · exact no_solution_of_primitive h hk hn hnm hlt (∑ i, x i) x y rfl hx hy hdisj heq
  · push Not at hnm
    exact no_solution_of_primitive h hk hm hnm.le (by omega) (∑ j, y j) y x rfl hy hx
      (fun j i => (hdisj i j).symm) heq.symm
