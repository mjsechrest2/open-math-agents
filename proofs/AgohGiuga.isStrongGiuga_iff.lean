import FormalConjectures.Wikipedia.AgohGiuga

/-! Short proof of `AgohGiuga.isStrongGiuga_iff`. -/

namespace AgohGiugaStrongProof
open AgohGiuga
open scoped Nat

private lemma dvd_sqf {n m : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ m) : n ∣ m := by
  rcases eq_or_ne m 0 with rfl | hm0; · exact dvd_zero n
  rw [← Nat.factorization_le_iff_dvd hn0 hm0]
  intro p
  by_cases hp : p ∈ n.primeFactors
  · have hp' := Nat.prime_of_mem_primeFactors hp
    have := (hp'.dvd_iff_one_le_factorization hm0).mp (h p hp)
    by_contra hgt
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp') <| by
      rw [← sq]; exact (pow_dvd_pow p (by omega : 2 ≤ n.factorization p)).trans (n.ordProj_dvd p)
  · simp [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]

private lemma sqf_of_dvd {n : ℕ} (hn0 : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, p ∣ n / p - 1) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  rintro p hp ⟨k, hk⟩
  have hpn : p ∣ n := ⟨p * k, by rw [hk, mul_assoc]⟩
  have hd1 := h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
  have hd2 : p ∣ n / p := ⟨k, by rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]⟩
  have hge := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn) hp.pos
  exact hp.not_dvd_one ((Nat.dvd_add_right hd1).mp (Nat.sub_add_cancel hge ▸ hd2))

private lemma sum_mul_zmod (q d k : ℕ) :
    ((∑ i ∈ Finset.range (q * d), i ^ k : ℕ) : ZMod d) =
      (q : ZMod d) * ∑ r ∈ Finset.range d, (r : ZMod d) ^ k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, Nat.cast_add, ih]
    have : ((∑ r ∈ Finset.range d, (q * d + r) ^ k : ℕ) : ZMod d) =
        ∑ r ∈ Finset.range d, (r : ZMod d) ^ k := by push_cast; simp
    rw [this]; push_cast; ring

private lemma sum_zmod_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ∑ r ∈ Finset.range p, (r : ZMod p) ^ k = if p - 1 ∣ k then -1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hrange : ∑ r ∈ Finset.range p, (r : ZMod p) ^ k = ∑ x : ZMod p, x ^ k :=
    Finset.sum_nbij (fun r : ℕ => (r : ZMod p)) (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        have := congr_arg ZMod.val h
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at this)
      (fun x _ => ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩)
      (fun _ _ => rfl)
  rw [hrange]
  split_ifs with hdvd
  · rcases hdvd with ⟨c, rfl⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow hk.ne', zero_add]
    have : ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ ((p - 1) * c) =
        ∑ _x ∈ Finset.univ.erase (0 : ZMod p), (1 : ZMod p) :=
      Finset.sum_congr rfl fun x hx => by
        rw [pow_mul, ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase hx), one_pow]
    rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_sub hp.pos,
      ZMod.natCast_self, Nat.cast_one, zero_sub]
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hne : (g : ZMod p) ^ k ≠ 1 := fun h1 => hdvd <| by
      have ho : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hp]
      exact ho ▸ orderOf_dvd_iff_pow_eq_one.mpr
        (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1))
    have hbij : ∑ x : ZMod p, ((g : ZMod p) * x) ^ k = ∑ x : ZMod p, x ^ k :=
      Equiv.sum_comp (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) (· ^ k)
    have hmul : ((g : ZMod p) ^ k - 1) * ∑ x : ZMod p, x ^ k = 0 := by
      rw [sub_mul, one_mul, Finset.mul_sum]; simp_rw [← mul_pow]; rw [hbij, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

private lemma sum_pf_iff {n : ℕ} (hn : n.Composite) :
    (∃ m : ℕ, ∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n = m) ↔
      Squarefree n ∧ ∀ p ∈ n.primeFactors, p ∣ n / p - 1 := by
  have hn1 := hn.1
  have hn0 : n ≠ 0 := by omega
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  set S : ℕ := ∑ p ∈ n.primeFactors, n / p
  have hS1 : 1 ≤ S := by
    obtain ⟨p0, hp0⟩ := Nat.nonempty_primeFactors.mpr hn1
    exact le_trans (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp0))
      (Nat.prime_of_mem_primeFactors hp0).pos)
      (Finset.single_le_sum (f := fun p => n / p) (fun _ _ => Nat.zero_le _) hp0)
  have hcl : (n : ℚ) * (∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n) = ((S - 1 : ℕ) : ℚ) := by
    rw [mul_sub, Finset.mul_sum, mul_one_div_cancel hnq, Nat.cast_sub hS1, Nat.cast_one]
    congr 1; push_cast [S]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_one_div, div_eq_iff (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)).symm
  have hdvd : (∃ m : ℕ, ∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n = m) ↔ n ∣ S - 1 :=
    ⟨fun ⟨m, hm⟩ => ⟨m, Nat.cast_injective (by rw [← hcl, hm, Nat.cast_mul])⟩,
     fun ⟨m, hm⟩ => ⟨m, mul_left_cancel₀ hnq (by rw [hcl, hm, Nat.cast_mul])⟩⟩
  have hp_iff : ∀ p ∈ n.primeFactors, p ∣ S - 1 ↔ p ∣ n / p - 1 := fun p hp => by
    have hge := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
      (Nat.prime_of_mem_primeFactors hp).pos
    have hsp := (Finset.add_sum_erase n.primeFactors (fun q => n / q) hp).symm
    have her : p ∣ ∑ q ∈ n.primeFactors.erase p, n / q := Finset.dvd_sum fun q hq => by
      rcases Finset.mem_erase.mp hq with ⟨hqp, hqm⟩
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hqm)).mpr (Ne.symm hqp)).dvd_of_dvd_mul_right
        (by rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hqm)]; exact Nat.dvd_of_mem_primeFactors hp)
    rw [show S - 1 = (n / p - 1) + ∑ q ∈ n.primeFactors.erase p, n / q by omega,
      Nat.dvd_add_left her]
  rw [hdvd]
  exact ⟨fun h => have ha := fun p hp => (hp_iff p hp).mp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) h)
      ⟨sqf_of_dvd hn0 ha, ha⟩,
    fun ⟨hsq, ha⟩ => dvd_sqf hn0 hsq fun p hp => (hp_iff p hp).mpr (ha p hp)⟩

private lemma strong_iff {a : ℕ} (ha : a.Composite) :
    IsStrongGiuga a ↔ Squarefree a ∧ ∀ p ∈ a.primeFactors, (p - 1) ∣ (a - 1) ∧ p ∣ a / p - 1 := by
  have ha1 := ha.1; have ha0 : a ≠ 0 := by omega
  have hp_iff : ∀ p ∈ a.primeFactors,
      p ∣ 1 + ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) ↔ (p - 1) ∣ (a - 1) ∧ p ∣ a / p - 1 := by
    intro p hpm
    have hp := Nat.prime_of_mem_primeFactors hpm
    have : Fact p.Prime := ⟨hp⟩
    have hpa := Nat.dvd_of_mem_primeFactors hpm
    have hge := Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp.pos
    have hIoo : ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) = ∑ i ∈ Finset.range a, i ^ (a - 1) := by
      rw [show Finset.range a = insert 0 (Finset.Ioo 0 a) by ext x; simp; omega,
        Finset.sum_insert (by simp), zero_pow (by omega), zero_add]
    have hmod := sum_mul_zmod (a / p) p (a - 1); rw [Nat.div_mul_cancel hpa] at hmod
    rw [hIoo, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hmod,
      sum_zmod_pow hp (by omega)]
    split_ifs with hdvd
    · rw [mul_neg_one, ← ZMod.natCast_eq_zero_iff (a / p - 1) p, Nat.cast_sub hge, Nat.cast_one]
      exact ⟨fun h => ⟨hdvd, by linear_combination -h⟩, fun ⟨_, h⟩ => by linear_combination -h⟩
    · simp [hdvd]
  exact ⟨fun ⟨_, h⟩ => have hall := fun p hp => (hp_iff p hp).mp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) h)
      ⟨sqf_of_dvd ha0 fun p hp => (hall p hp).2, hall⟩,
    fun ⟨hsq, hall⟩ => ⟨ha, dvd_sqf ha0 hsq fun p hp => (hp_iff p hp).mpr (hall p hp)⟩⟩

end AgohGiugaStrongProof

open AgohGiuga AgohGiugaStrongProof

theorem OMA.solution : type_of% @AgohGiuga.isStrongGiuga_iff := by
  intro a ha
  have ha0 : a ≠ 0 := by have := ha.1; omega
  rw [strong_iff ha, korselts_criterion a ha, sum_pf_iff ha]
  exact ⟨fun ⟨hsq, h⟩ => ⟨⟨hsq, fun p hp hpa => (h p (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩)).1⟩,
      ⟨hsq, fun p hp => (h p hp).2⟩⟩,
    fun ⟨⟨hsq, hc⟩, ⟨_, hw⟩⟩ => ⟨hsq, fun p hp =>
      ⟨hc p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), hw p hp⟩⟩⟩
