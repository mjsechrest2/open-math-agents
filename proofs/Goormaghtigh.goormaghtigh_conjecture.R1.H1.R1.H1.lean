import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1

/-!
# Closed-form odd-exponent Diophantine reduction for Goormaghtigh's cubic branch

Proves `H1` of `Goormaghtigh.goormaghtigh_conjecture.R1.H1.R1`.
-/

private lemma mul_repunit_eq (y n : ℕ) (hy : 2 ≤ y) :
    Goormaghtigh.repunit y n * (y - 1) + 1 = y ^ n := by
  unfold Goormaghtigh.repunit
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul]
    have h1 : 1 ≤ y ^ k := Nat.one_le_pow k y (by omega)
    have h2 : 1 ≤ y ^ (k + 1) := Nat.one_le_pow (k + 1) y (by omega)
    have h3 : (∑ i ∈ Finset.range k, y ^ i) * (y - 1) = y ^ k - 1 := by omega
    rw [h3]
    zify [h1, h2, show 1 ≤ y by omega]
    rw [pow_succ]
    ring

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1.H1 := by
  intro h x y n hx hy hne hn3 hodd heq
  have hrep3 : ∀ z : ℕ, Goormaghtigh.repunit z 3 = z ^ 2 + z + 1 := fun z => by
    simp [Goormaghtigh.repunit, Finset.sum_range_succ]
    ring
  have hn_ne3 : n ≠ 3 := by
    rintro rfl
    rw [hrep3 x, hrep3 y] at heq
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · nlinarith
    · exact hne rfl
    · nlinarith
  have hn5 : 5 ≤ n := by
    obtain ⟨m, rfl⟩ := hodd
    omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k + 5 := by
    obtain ⟨m, rfl⟩ := hodd
    exact ⟨m - 2, by omega⟩
  have hy_lt_x : y < x := by
    by_contra hle
    push Not at hle
    have h4 : y ^ 2 + y + 1 < Goormaghtigh.repunit y n := by
      have hsub : Finset.range 4 ⊆ Finset.range n := Finset.range_mono (by omega)
      have hsum_le : ∑ i ∈ Finset.range 4, y ^ i ≤ Goormaghtigh.repunit y n :=
        Finset.sum_le_sum_of_subset hsub
      have h4_eq : ∑ i ∈ Finset.range 4, y ^ i = y ^ 3 + y ^ 2 + y + 1 := by
        simp [Finset.sum_range_succ]
        ring
      have hy3 : 0 < y ^ 3 := by positivity
      omega
    have hxy : x ^ 2 + x + 1 ≤ y ^ 2 + y + 1 := by nlinarith
    rw [hrep3 x] at heq
    omega
  have hdioph : (x ^ 2 + x + 1) * (y - 1) + 1 = y ^ (2 * k + 5) := by
    rw [← hrep3 x, heq, mul_repunit_eq y n hy, hk]
  rcases h x y k hy hy_lt_x hdioph with rfl | rfl
  · left; rw [hrep3]; norm_num
  · right; rw [hrep3]; norm_num
