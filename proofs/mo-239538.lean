import OMAStatements.S_mo_239538
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots

open MvPolynomial Finset

namespace OMA.S_mo_239538.Helper

private abbrev A := MvPolynomial (Fin 2) ℂ

private noncomputable def scale : A →ₐ[ℂ] Polynomial A :=
  MvPolynomial.aeval (fun i => Polynomial.C (X i) * Polynomial.X)

private lemma scale_monomial (s : Fin 2 →₀ ℕ) (a : ℂ) :
    scale (monomial s a) = Polynomial.monomial s.degree (monomial s a) := by
  rw [scale, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp)]
  change Polynomial.C (C a) * (∏ i : Fin 2, (Polynomial.C (X i) * Polynomial.X) ^ s i) = _
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [mul_pow, prod_mul_distrib, ← map_pow, ← map_prod, prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_eq_sum, ← mul_assoc, ← map_mul]
  congr 2
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp)]

private lemma coeff_scale (n : ℕ) (f : A) :
    (scale f).coeff n = homogeneousComponent n f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [scale_monomial, Polynomial.coeff_monomial]
    ext t
    rw [coeff_homogeneousComponent]
    by_cases h : s = t
    · subst t
      split_ifs <;> rfl
    · by_cases hs : s.degree = n <;> by_cases ht : t.degree = n <;>
        simp [hs, ht, coeff_monomial, h]
  | add f g hf hg =>
    simp only [map_add, Polynomial.coeff_add, hf, hg]

private lemma eval_scale (q : ℂ) (f : A) :
    (scale f).eval (C q) = dil q f := by
  have h : (Polynomial.evalRingHom (C q)).comp scale.toRingHom = (dil q).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change (scale (C a)).eval (C q) = dil q (C a)
      rw [scale, dil, aeval_C, aeval_C]
      exact Polynomial.eval_C
    · intro i
      change (scale (X i)).eval (C q) = dil q (X i)
      simp only [scale, dil, aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact mul_comm _ _
  exact DFunLike.congr_fun h f

private lemma dil_mul_apply (u v : ℂ) (f : A) :
    dil u (dil v f) = dil (u * v) f := by
  have h : (dil u).comp (dil v) = dil (u * v) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [dil, algebraMap_eq, mul_left_comm, mul_assoc]
  exact DFunLike.congr_fun h f

private lemma dil_one_apply (f : A) : dil 1 f = f := by
  have h : dil 1 = AlgHom.id ℂ A := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [dil]
  exact DFunLike.congr_fun h f

private lemma pow_injective {q : ℂ} (hq : q ≠ 0)
    (ht : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) : Function.Injective (fun n : ℕ => q ^ n) := by
  have no_lt (a b : ℕ) (hab : a < b) (h : q ^ a = q ^ b) : False := by
    have hc : q ^ a * q ^ (b - a) = q ^ a * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one, h]
    exact ht (b - a) (Nat.sub_pos_of_lt hab) (mul_left_cancel₀ (pow_ne_zero _ hq) hc)
  intro a b h
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (no_lt a b hab h).elim
  · exact hab
  · exact (no_lt b a hab h.symm).elim

private lemma invariance_pow (q : ℂ) (hq : q ≠ 0) (P Q : A) (hQ : Q ≠ 0)
    (h : dil q P * Q = P * dil q Q) (n : ℕ) :
    dil (q ^ n) P * Q = P * dil (q ^ n) Q := by
  have hD : dil q Q ≠ 0 := by
    intro hz
    have hz' := congrArg (dil q⁻¹) hz
    rw [map_zero, dil_mul_apply, inv_mul_cancel₀ hq, dil_one_apply] at hz'
    exact hQ hz'
  induction n with
  | zero => simp [dil_one_apply]
  | succ n ih =>
    have hh := congrArg (dil q) ih
    simp only [map_mul, dil_mul_apply, ← pow_succ'] at hh
    apply mul_right_cancel₀ hD
    calc
      dil (q ^ (n + 1)) P * Q * dil q Q =
          dil (q ^ (n + 1)) P * dil q Q * Q := by ac_rfl
      _ = dil q P * dil (q ^ (n + 1)) Q * Q := by rw [hh]
      _ = (dil q P * Q) * dil (q ^ (n + 1)) Q := by ac_rfl
      _ = P * dil (q ^ (n + 1)) Q * dil q Q := by rw [h]; ac_rfl

end OMA.S_mo_239538.Helper

open OMA.S_mo_239538 OMA.S_mo_239538.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_239538.main := by
  intro q hq ht P Q hQ h
  have hinj : Function.Injective (fun n : ℕ => (C (q ^ n) : A)) :=
    (C_injective (Fin 2) ℂ).comp (pow_injective hq ht)
  have heq : scale P * Polynomial.C Q = Polynomial.C P * scale Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    change (scale P * Polynomial.C Q).eval (C (q ^ n)) =
      (Polynomial.C P * scale Q).eval (C (q ^ n))
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, eval_scale] using
      invariance_pow q hq P Q hQ h n
  obtain ⟨s, hs⟩ := support_nonempty.mpr hQ
  let d := s.degree
  refine ⟨d, homogeneousComponent d P, homogeneousComponent d Q,
    homogeneousComponent_isHomogeneous _ _, homogeneousComponent_isHomogeneous _ _, ?_, ?_⟩
  · intro hz
    apply (mem_support_iff.mp hs)
    have hc := congrArg (coeff s) hz
    simpa [d, coeff_homogeneousComponent] using hc
  · have hc := congrArg (fun p : Polynomial A => p.coeff d) heq
    rw [mul_comm Q (homogeneousComponent d P)]
    simpa only [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, coeff_scale] using hc.symm
