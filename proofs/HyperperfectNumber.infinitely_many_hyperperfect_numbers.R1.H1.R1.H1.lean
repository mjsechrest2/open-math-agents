import OMAReductions.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1

/-!
# Geometric-sum normalization for hyperperfect power-shift primes

Proves `H1` of `HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1.H1.R1`.
-/

private lemma geom_sum_identity (p e : ℕ) (hp : 3 ≤ p) (he : 1 ≤ e) :
    p * (p - 1) * (∑ i ∈ Finset.range e, p ^ i) + 1 = p ^ (e + 1) - (p - 1) := by
  have hgeom : ∀ k : ℕ, (p - 1) * (∑ i ∈ Finset.range k, p ^ i) = p ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hk : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
      have hk1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p (by omega)
      zify [hk, hk1, show 1 ≤ p by omega]
      rw [pow_succ]
      ring
  have h1 : p * ((p - 1) * ∑ i ∈ Finset.range e, p ^ i) = p * (p ^ e - 1) :=
    congrArg (p * ·) (hgeom e)
  rw [← mul_assoc] at h1
  rw [h1]
  have hpe : 1 ≤ p ^ e := Nat.one_le_pow e p (by omega)
  have hp1 : p - 1 ≤ p ^ (e + 1) := by
    have : p ≤ p ^ (e + 1) := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  zify [hpe, hp1, show 1 ≤ p by omega]
  rw [pow_succ']
  ring

theorem OMA.solution :
    OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1.H1 := by
  intro h B
  rcases h B with h1 | ⟨r, e, he, hB, hp, hprime⟩
  · exact Or.inl h1
  · right
    refine ⟨2 * r + 3, e, by omega, he, ?_, hp, ?_⟩
    · rcases hB with hBr | hBe
      · exact hBr.trans (le_max_left _ _)
      · exact hBe.trans (le_max_right _ _)
    · have hid := geom_sum_identity (2 * r + 3) e (by omega) he
      have hsub : 2 * r + 3 - 1 = 2 * r + 2 := by omega
      rw [hsub] at hid
      rwa [hid] at hprime
