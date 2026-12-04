import OMAReductions.R_Fermat_exists_fermat_not_squarefree_R1_H2_R1

/-!
# Halved-exponent Wieferich witness implies Fermat-Wieferich witness

Proves `H1` of `Fermat.exists_fermat_not_squarefree.R1.H2.R1`.
-/

theorem OMA.solution : OMA.R_Fermat_exists_fermat_not_squarefree_R1_H2_R1.H1 := by
  rintro ⟨n, m, -, hm, hp, hdiv, hsq⟩
  refine ⟨n, m * 2 ^ (n + 2) + 1, hp, hdiv, ?_⟩
  have hsub : m * 2 ^ (n + 2) + 1 - 1 = 2 * (m * 2 ^ (n + 1)) := by
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  rw [hsub, pow_mul']
  have hge : 1 ≤ 2 ^ (m * 2 ^ (n + 1)) := Nat.one_le_two_pow
  have hfac : (2 ^ (m * 2 ^ (n + 1))) ^ 2 - 1 =
      (2 ^ (m * 2 ^ (n + 1)) - 1) * (2 ^ (m * 2 ^ (n + 1)) + 1) := by
    zify [hge, Nat.one_le_pow 2 (2 ^ (m * 2 ^ (n + 1))) (by positivity)]
    ring
  rw [hfac]
  exact hsq.trans (dvd_mul_right _ _)
