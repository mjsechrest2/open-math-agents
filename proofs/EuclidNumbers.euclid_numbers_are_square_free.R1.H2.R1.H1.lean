import OMAReductions.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1

/-!
# Prime-prefix elimination and modular product form for squarefree Euclid numbers

Proves `H1` of `EuclidNumbers.euclid_numbers_are_square_free.R1.H2.R1`.
-/

private lemma nth_prime_eq (k p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hc]
  exact Nat.nth_count hp

private lemma not_sq_dvd_of_prime {E q : ℕ} (hE : E.Prime) (hq : q.Prime) : ¬ q ^ 2 ∣ E := by
  intro hdvd
  have hq_dvd : q ∣ E := (dvd_pow_self q (by decide)).trans hdvd
  rcases (Nat.dvd_prime hE).mp hq_dvd with hq1 | hqE
  · exact hq.ne_one hq1
  · subst hqE
    have hle : q ^ 2 ≤ q := Nat.le_of_dvd hE.pos hdvd
    have h2 : 2 ≤ q := hq.two_le
    nlinarith

theorem OMA.solution : OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1.H1 := by
  intro h n q hq hle hdvd
  have hp0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_eq 0 2 (by decide) (by decide)
  have hp1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_eq 1 3 (by decide) (by decide)
  have hp2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_eq 2 5 (by decide) (by decide)
  have hp3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_eq 3 7 (by decide) (by decide)
  have hp4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_eq 4 11 (by decide) (by decide)
  by_cases hn6 : n < 6
  · interval_cases n
    · have hE : EuclidNumbers.Euclid 0 = 2 := by simp [EuclidNumbers.Euclid]
      rw [hE] at hdvd
      exact not_sq_dvd_of_prime (by decide) hq hdvd
    · have hE : EuclidNumbers.Euclid 1 = 3 := by
        simp [EuclidNumbers.Euclid, hp0]
      rw [hE] at hdvd
      exact not_sq_dvd_of_prime (by decide) hq hdvd
    · have hE : EuclidNumbers.Euclid 2 = 7 := by
        simp [EuclidNumbers.Euclid, Finset.prod_range_succ, hp0, hp1]
      rw [hE] at hdvd
      exact not_sq_dvd_of_prime (by decide) hq hdvd
    · have hE : EuclidNumbers.Euclid 3 = 31 := by
        simp [EuclidNumbers.Euclid, Finset.prod_range_succ, hp0, hp1, hp2]
      rw [hE] at hdvd
      exact not_sq_dvd_of_prime (by norm_num) hq hdvd
    · have hE : EuclidNumbers.Euclid 4 = 211 := by
        simp [EuclidNumbers.Euclid, Finset.prod_range_succ, hp0, hp1, hp2, hp3]
      rw [hE] at hdvd
      exact not_sq_dvd_of_prime (by norm_num) hq hdvd
    · have hE : EuclidNumbers.Euclid 5 = 2311 := by
        simp [EuclidNumbers.Euclid, Finset.prod_range_succ, hp0, hp1, hp2, hp3, hp4]
      rw [hE] at hdvd
      exact not_sq_dvd_of_prime (by norm_num) hq hdvd
  · push Not at hn6
    have hE_pos : 0 < EuclidNumbers.Euclid n := by
      unfold EuclidNumbers.Euclid
      omega
    have hbound : q ^ 2 ≤ 1 + ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i :=
      Nat.le_of_dvd hE_pos hdvd
    have hne := h n q hn6 hq hle hbound
    apply hne
    have hzero : ((EuclidNumbers.Euclid n : ℕ) : ZMod (q ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    unfold EuclidNumbers.Euclid at hzero
    push_cast at hzero
    exact eq_neg_of_add_eq_zero_right hzero
