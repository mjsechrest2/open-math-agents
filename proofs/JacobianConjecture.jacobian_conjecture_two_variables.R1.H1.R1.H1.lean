import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1

/-!
# Origin-fixing and unit-Jacobian normalization for the 2D Jacobian Conjecture

Proves `H1` of `JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R1`.
-/

open MvPolynomial RegularFunction

private lemma reg_comp_assoc {k σ τ ι ρ : Type*} [CommRing k]
    (P : RegularFunction k σ τ) (Q : RegularFunction k τ ι) (R : RegularFunction k ι ρ) :
    (P.comp Q).comp R = P.comp (Q.comp R) := by
  funext i
  simp only [RegularFunction.comp]
  exact (MvPolynomial.bind₁_bind₁ Q P (R i)).symm

private lemma reg_comp_id {k σ τ : Type*} [CommRing k] (P : RegularFunction k σ τ) :
    P.comp (RegularFunction.id k τ) = P := by
  funext i
  simp [RegularFunction.comp, RegularFunction.id]

private lemma inv_of_conj {k σ : Type*} [CommRing k]
    (F A Ainv G₀ : RegularFunction k σ σ)
    (hAAinv : A.comp Ainv = RegularFunction.id k σ)
    (hG₀F₀ : G₀.comp (F.comp A) = RegularFunction.id k σ)
    (hF₀G₀ : (F.comp A).comp G₀ = RegularFunction.id k σ) :
    (A.comp G₀).comp F = RegularFunction.id k σ ∧
      F.comp (A.comp G₀) = RegularFunction.id k σ := by
  constructor
  · calc (A.comp G₀).comp F
        = ((A.comp G₀).comp F).comp (RegularFunction.id k σ) := (reg_comp_id _).symm
      _ = ((A.comp G₀).comp F).comp (A.comp Ainv) := by rw [hAAinv]
      _ = (((A.comp G₀).comp F).comp A).comp Ainv := (reg_comp_assoc _ _ _).symm
      _ = ((A.comp G₀).comp (F.comp A)).comp Ainv := by rw [reg_comp_assoc (A.comp G₀) F A]
      _ = (A.comp (G₀.comp (F.comp A))).comp Ainv := by rw [reg_comp_assoc A G₀ (F.comp A)]
      _ = (A.comp (RegularFunction.id k σ)).comp Ainv := by rw [hG₀F₀]
      _ = A.comp Ainv := by rw [reg_comp_id]
      _ = RegularFunction.id k σ := hAAinv
  · rw [← reg_comp_assoc F A G₀, hF₀G₀]

theorem OMA.solution :
    OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1.H1 := by
  intro h k _ _ F ⟨c, hc0, hdet⟩
  let a0 : k := MvPolynomial.constantCoeff (F 0)
  let a1 : k := MvPolynomial.constantCoeff (F 1)
  let A : RegularFunction k (Fin 2) (Fin 2) :=
    fun i => if i = 0 then C c⁻¹ * (X 0 - C a0) else X 1 - C a1
  let Ainv : RegularFunction k (Fin 2) (Fin 2) :=
    fun i => if i = 0 then C c * X 0 + C a0 else X 1 + C a1
  have hAAinv : A.comp Ainv = RegularFunction.id k (Fin 2) := by
    funext i
    match i with
    | 0 =>
      simp only [RegularFunction.comp, RegularFunction.id, A, Ainv, Fin.isValue, ↓reduceIte,
        map_add, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul, sub_add_cancel]
    | 1 =>
      simp [RegularFunction.comp, RegularFunction.id, A, Ainv]
  have hF₀0 : (F.comp A) 0 = C c⁻¹ * (F 0 - C a0) := by
    simp [RegularFunction.comp, A]
  have hF₀1 : (F.comp A) 1 = F 1 - C a1 := by
    simp [RegularFunction.comp, A]
  have hconst : ∀ i : Fin 2, MvPolynomial.constantCoeff ((F.comp A) i) = 0 := by
    intro i
    match i with
    | 0 => rw [hF₀0]; simp [a0]
    | 1 => rw [hF₀1]; simp [a1]
  have hdet₀ : (F.comp A).Jacobian.det = 1 := by
    have hp0 : ∀ j : Fin 2, pderiv j ((F.comp A) 0) = C c⁻¹ * pderiv j (F 0) := fun j => by
      rw [hF₀0]; simp
    have hp1 : ∀ j : Fin 2, pderiv j ((F.comp A) 1) = pderiv j (F 1) := fun j => by
      rw [hF₀1]; simp
    have hdet_eq : (F.comp A).Jacobian.det = C c⁻¹ * F.Jacobian.det := by
      simp only [RegularFunction.Jacobian, Matrix.det_fin_two, Matrix.of_apply, hp0, hp1]
      ring
    rw [hdet_eq, hdet, ← map_mul, inv_mul_cancel₀ hc0, map_one]
  obtain ⟨G₀, hG₀F₀, hF₀G₀⟩ := h (F.comp A) hconst hdet₀
  exact ⟨A.comp G₀, inv_of_conj F A Ainv G₀ hAAinv hG₀F₀ hF₀G₀⟩
