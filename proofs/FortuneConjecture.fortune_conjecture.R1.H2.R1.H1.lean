import OMAReductions.R_FortuneConjecture_fortune_conjecture_R1_H2_R1

/-!
# `Nat.find`-free prime-in-interval reduction for Fortune's square bound

Proves `H1` of `FortuneConjecture.fortune_conjecture.R1.H2.R1`.
-/

private lemma nth_prime_eq (k p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hc]
  exact Nat.nth_count hp

theorem OMA.solution : OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1.H1 := by
  intro h n
  have hp0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_eq 0 2 (by decide) (by decide)
  have hp1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_eq 1 3 (by decide) (by decide)
  have hp2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_eq 2 5 (by decide) (by decide)
  have hp3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_eq 3 7 (by decide) (by decide)
  have hp4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_eq 4 11 (by decide) (by decide)
  by_cases hn4 : n < 4
  · interval_cases n
    · have hle : FortuneConjecture.fortunateNumber 0 ≤ 3 :=
        Nat.find_le (by rw [hp0]; decide)
      rw [hp1]
      omega
    · have hle : FortuneConjecture.fortunateNumber 1 ≤ 5 :=
        Nat.find_le (by rw [hp1]; decide)
      rw [hp2]
      omega
    · have hle : FortuneConjecture.fortunateNumber 2 ≤ 7 :=
        Nat.find_le (by rw [hp2]; decide)
      rw [hp3]
      omega
    · have hp7 : primorial 7 = 210 := by decide
      have hle : FortuneConjecture.fortunateNumber 3 ≤ 13 :=
        Nat.find_le (by rw [hp3, hp7]; exact ⟨by omega, by norm_num⟩)
      rw [hp4]
      omega
  · push Not at hn4
    obtain ⟨q, hq, hlo, hhi⟩ := h n hn4
    unfold FortuneConjecture.fortunateNumber
    have hle : Nat.find (FortuneConjecture.exists_one_lt_prime_add (primorial (Nat.nth Nat.Prime n))) ≤
        q - primorial (Nat.nth Nat.Prime n) := by
      refine Nat.find_le ⟨by omega, ?_⟩
      have heq : primorial (Nat.nth Nat.Prime n) + (q - primorial (Nat.nth Nat.Prime n)) = q := by
        omega
      rwa [heq]
    omega
