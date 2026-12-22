import OMAStatements.S_mo_308165

open Set Matrix Polynomial
open MvPolynomial Polynomial
open Ideal.Quotient (mk mkₐ eq_zero_iff_mem)

namespace P

abbrev K := Polynomial (ZMod 2)
abbrev M := MvPolynomial (Fin 1) K
abbrev PK := Polynomial K

noncomputable def f : M :=
  MvPolynomial.C (X : K) * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0

lemma df : pderiv 0 f = 1 := by
  rw [f, map_add, pderiv_X_self, Derivation.leibniz, pderiv_C, smul_zero, add_zero,
    sq, Derivation.leibniz, pderiv_X_self]
  simp only [smul_eq_mul, mul_one]
  have h2z : (2 : ZMod 2) = 0 := rfl
  have h2k : (2 : K) = 0 := by rw [← map_ofNat Polynomial.C 2, h2z, map_zero]
  have h2m : (2 : M) = 0 := by rw [← map_ofNat MvPolynomial.C 2, h2k, map_zero]
  rw [← two_mul, h2m, zero_mul, mul_zero, zero_add]

lemma lcg :
    (Polynomial.C (X : K) * (X : PK) ^ 2 +
      (X : PK)).leadingCoeff = (X : K) := by
  have ht : (X : K) ≠ 0 := X_ne_zero
  have hlt : (X : PK).natDegree <
      (Polynomial.C (X : K) * (X : PK) ^ 2).natDegree := by
    rw [natDegree_X, natDegree_C_mul ht, natDegree_X_pow]; omega
  rw [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree hlt),
    leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]

lemma nf : ¬ Module.Finite K (M ⧸ Ideal.span (range (fun _ : Fin 1 => f))) := by
  intro hfin
  let I : Ideal M := Ideal.span (range (fun _ : Fin 1 => f))
  let xb : M ⧸ I := mk I (MvPolynomial.X 0)
  rcases (Algebra.IsIntegral.of_finite K (M ⧸ I)).isIntegral xb with ⟨Q, hQm, hQz⟩
  have hc : Polynomial.aeval xb Q = mk I (Polynomial.aeval (MvPolynomial.X 0) Q) :=
    aeval_algHom_apply (mkₐ K I) (MvPolynomial.X 0) Q
  change Polynomial.aeval xb Q = 0 at hQz
  rw [hc] at hQz
  have hm : Polynomial.aeval (MvPolynomial.X 0) Q ∈ I := eq_zero_iff_mem.mp hQz
  have hr : range (fun _ : Fin 1 => f) = {f} := by
    ext y; simp only [mem_range, mem_singleton_iff, exists_const, eq_comm]
  have hI : I = Ideal.span {f} := by dsimp only [I]; rw [hr]
  rw [hI, Ideal.mem_span_singleton] at hm
  rcases hm with ⟨q, hq⟩
  let phi : M →ₐ[K] PK := MvPolynomial.aeval (fun _ : Fin 1 => (X : PK))
  have hphiQ : phi (Polynomial.aeval (MvPolynomial.X 0) Q) = Q := by
    rw [← aeval_algHom_apply phi (MvPolynomial.X 0) Q]
    simp only [phi, MvPolynomial.aeval_X, Polynomial.aeval_X_left, AlgHom.id_apply]
  have hphif : phi f = Polynomial.C (X : K) * (X : PK) ^ 2 + (X : PK) := by
    simp only [phi, f, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Polynomial.algebraMap_eq]
  have hmul : Q = (Polynomial.C (X : K) * (X : PK) ^ 2 + (X : PK)) * phi q := by
    have := congrArg phi hq; rw [hphiQ, map_mul, hphif] at this; exact this
  have hlc : (1 : K) = (X : K) * (phi q).leadingCoeff := by
    have h1 := hQm.leadingCoeff; rw [hmul, leadingCoeff_mul, lcg] at h1; exact h1.symm
  have hev := congrArg (eval (0 : ZMod 2)) hlc
  simp only [eval_one, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hev
  exact one_ne_zero hev

end P

open P in
theorem OMA.solution : type_of% @OMA.S_mo_308165.main := by
  refine ⟨K, inferInstance, inferInstance, 1, fun _ => f, ?_, nf⟩
  simp only [det_fin_one, of_apply, df]
