import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H1_R1

/-!
# Bounded return implies non-divergence for the Juggler Conjecture

Proves `H1` of `JugglerConjecture.juggler_conjecture.R2.H1.R1`.
-/

open JugglerConjecture

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R1.H1 := by
  intro h n hn ht
  obtain ⟨B, hB⟩ := h n hn
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp ht (B + 1))
  obtain ⟨k, hkK, hkB⟩ := hB K
  have hge := hK k hkK
  omega
