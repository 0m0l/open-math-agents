import OMAStatements.S_mo_370169

open OMA.S_mo_370169
open Polynomial

namespace OMA.P_mo_370169

lemma coordmul {A : Type} [CommRing A] [Algebra ℂ A] (a b : A) (n : ℕ) :
    arcCoord (a*b) n = ∑ i ∈ Finset.range (n+1), arcCoord a i * arcCoord b (n-i) := by
  have h : MvPolynomial.X (a * b,n) - ∑ i ∈ Finset.range (n+1),
      MvPolynomial.X (a,i) * MvPolynomial.X (b,n-i) ∈ arcRel A :=
    Ideal.subset_span (Or.inr ⟨a,b,n,rfl⟩)
  simpa [arcCoord, map_sub, map_sum, sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr h

lemma dcoord {B : Type} [CommRing B] [Algebra ℂ B] (b : B) (n : ℕ) :
    arcDeriv B (arcCoord b n) = (n+1) • arcCoord b (n+1) := by
  change (Ideal.Quotient.mkₐ ℂ (arcRel B)) (MvPolynomial.mkDerivation ℂ
    (fun p : B × ℕ => ((p.2+1 : ℕ) : MvPolynomial (B × ℕ) ℂ) * MvPolynomial.X (p.1,p.2+1))
    (MvPolynomial.X (b,n))) = _
  rw [MvPolynomial.mkDerivation_X, map_mul, map_natCast, nsmul_eq_mul]
  rfl

lemma itercoord {B : Type} [CommRing B] [Algebra ℂ B] (b : B) (n : ℕ) :
    ((arcDeriv B)^[n]) (arcIncl B b) = n.factorial • arcCoord b n := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, dcoord, smul_smul, Nat.factorial_succ, Nat.mul_comm]

lemma evalRel {B R : Type} [CommRing B] [Algebra ℂ B]
    [CommRing R] [Algebra ℂ R] (g : B →ₐ[ℂ] Polynomial R) :
    ∀ x ∈ arcRel B, MvPolynomial.aeval (fun p : B × ℕ => (g p.1).coeff p.2) x = 0 := by
  intro x hx
  have hle : arcRel B ≤ RingHom.ker (MvPolynomial.aeval (fun p : B × ℕ => (g p.1).coeff p.2)).toRingHom := by
    rw [arcRel, Ideal.span_le]
    rintro y (((⟨c,rfl⟩ | ⟨c,n,rfl⟩) | ⟨a,b,n,rfl⟩) | ⟨a,b,n,rfl⟩)
    · simp [RingHom.mem_ker, Polynomial.algebraMap_apply]
    · simp [RingHom.mem_ker, Polynomial.algebraMap_apply]
    · simp [RingHom.mem_ker]
    · change (MvPolynomial.aeval (fun p : B × ℕ => (g p.1).coeff p.2))
        (MvPolynomial.X (a*b,n) - ∑ i ∈ Finset.range (n+1),
          MvPolynomial.X (a,i) * MvPolynomial.X (b,n-i)) = 0
      simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, sub_eq_zero]
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact hle hx

noncomputable def arcEval {B R : Type} [CommRing B] [Algebra ℂ B]
    [CommRing R] [Algebra ℂ R] (g : B →ₐ[ℂ] Polynomial R) : ArcRing B →ₐ[ℂ] R :=
  Ideal.Quotient.liftₐ (arcRel B) (MvPolynomial.aeval (fun p : B × ℕ => (g p.1).coeff p.2)) (evalRel g)

lemma evalcoord {B R : Type} [CommRing B] [Algebra ℂ B]
    [CommRing R] [Algebra ℂ R] (g : B →ₐ[ℂ] Polynomial R) (b : B) (n : ℕ) :
    arcEval g (arcCoord b n) = (g b).coeff n := by
  change ((arcEval g).comp (Ideal.Quotient.mkₐ ℂ (arcRel B))) (MvPolynomial.X (b,n)) = _
  rw [arcEval, Ideal.Quotient.liftₐ_comp, MvPolynomial.aeval_X]

lemma mapcoord {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (f : B →ₐ[ℂ] A) (m : Ideal A) (b : B) (n : ℕ) :
    arcMapBased f m (arcCoord b n) =
      Ideal.Quotient.mk (Ideal.span {arcIncl A a | a ∈ m}) (arcCoord (f b) n) := by
  have h : arcMap f (arcCoord b n) = arcCoord (f b) n := by
    change ((arcMap f).comp (Ideal.Quotient.mkₐ ℂ (arcRel B))) (MvPolynomial.X (b,n)) = _
    rw [arcMap, Ideal.Quotient.liftₐ_comp, MvPolynomial.aeval_X]
  exact congrArg (Ideal.Quotient.mk (Ideal.span {arcIncl A a | a ∈ m})) h

abbrev A := Polynomial ℂ
abbrev B := MvPolynomial (Fin 2) ℂ
noncomputable def m : Ideal A := RingHom.ker (Polynomial.evalRingHom 0)
noncomputable def f : B →ₐ[ℂ] A :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then X^2 else X^3)
noncomputable def J : Ideal A := Ideal.span {X^6}
abbrev R := A ⧸ J
noncomputable def q : A →ₐ[ℂ] R := Ideal.Quotient.mkₐ ℂ J
noncomputable def g : B →ₐ[ℂ] Polynomial R :=
  MvPolynomial.aeval (fun i : Fin 2 =>
    if i = 0 then C (q (X^2)) * X^2 else C (q (X^3)) * X^4)

lemma qhigh (k : ℕ) (hk : 6 ≤ k) : q (X^k) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [J, Ideal.mem_span_singleton]
  exact pow_dvd_pow X hk

lemma coeffg (p : B) (n : ℕ) :
    (g p).coeff n = ∑ k ∈ Finset.range 6,
      if k+k%2 = n then q (monomial k ((f p).coeff k)) else 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr =>
    simp only [map_add, Polynomial.coeff_add, hp, hr, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp [map_add]
  | monomial d c =>
    let a := d 0
    let b := d 1
    let k := 2*a+3*b
    let l := 2*a+4*b
    have hf : f (MvPolynomial.monomial d c) = C c * X^k := by
      simp only [f, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, if_pos rfl, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
      change C c * ((X^2)^a * (X^3)^b) = _
      rw [← pow_mul, ← pow_mul, ← pow_add]
    have hg : g (MvPolynomial.monomial d c) = C (q (C c) * q (X^k)) * X^l := by
      simp only [g, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, if_pos rfl, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
      change C (q (C c)) * ((C (q (X^2)) * X^2)^a * (C (q (X^3)) * X^4)^b) = _
      dsimp [k,l]
      rw [pow_add X (2*a) (3*b), pow_add X (2*a) (4*b)]
      simp only [map_mul, map_pow, mul_pow, pow_mul]
      ring
    rw [hf,hg,Polynomial.coeff_C_mul_X_pow]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases h : 6 ≤ k
    · rw [qhigh _ h, mul_zero, ite_self]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hj'' : j ≠ k := by omega
      simp only [if_neg hj'', monomial_zero_right, map_zero, ite_self]
    · have hw : l = k+k%2 := by dsimp [k,l]; omega
      rw [Finset.sum_eq_single k]
      · rw [if_pos rfl, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, hw]
        by_cases he : n = k+k%2
        · simp only [if_pos he, if_pos he.symm]
        · simp only [if_neg he, if_neg (Ne.symm he)]
      · intro j hj hjk
        simp only [if_neg hjk, monomial_zero_right, map_zero, ite_self]
      · intro hn
        exact False.elim (hn (Finset.mem_range.mpr (by omega)))

lemma coefford (p : A) (n : ℕ) (h : p ∈ m^(n+1)) (k : ℕ) (hk : k ≤ n) :
    p.coeff k = 0 := by
  have hm : m = Ideal.span {X} := by
    ext x
    simp [m, RingHom.mem_ker, Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  obtain ⟨r,rfl⟩ := h
  rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)]

lemma vanishes : arcOrderIdeal f m ≤ RingHom.ker (arcEval g).toRingHom := by
  rw [arcOrderIdeal, Ideal.span_le]
  rintro z ⟨n,p,h,rfl⟩
  change arcEval g (((arcDeriv B)^[n]) (arcIncl B p)) = 0
  rw [itercoord, map_nsmul, evalcoord, coeffg]
  have hz : (∑ k ∈ Finset.range 6, if k+k%2 = n then q (monomial k ((f p).coeff k)) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    split_ifs with he
    · rw [coefford _ _ h _ (by omega), monomial_zero_right, map_zero]
    · rfl
  rw [hz,nsmul_zero]

end OMA.P_mo_370169

open OMA.P_mo_370169

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370169.main) := by
  intro h
  let : m.IsMaximal := RingHom.ker_isMaximal_of_surjective (Polynomial.evalRingHom 0) (Polynomial.eval_surjective 0)
  let x : B := MvPolynomial.X 0
  let y : B := MvPolynomial.X 1
  let z := 2 * arcCoord x 2 * arcCoord y 4 - 3 * arcCoord y 3 * arcCoord x 3
  have hz : z ∈ RingHom.ker (arcMapBased f m).toRingHom := by
    have hx : f x = X^2 := by simp [f,x]
    have hy : f y = X^3 := by simp [f,y]
    let q' := Ideal.Quotient.mk (Ideal.span {arcIncl A a | a ∈ m})
    have hzero : q' (arcCoord (X : A) 0) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.subset_span
      exact ⟨X, by simp [m, RingHom.mem_ker], rfl⟩
    simp only [z, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, map_ofNat,
      mapcoord, hx, hy]
    change 2 * q' (arcCoord (X^2) 2) * q' (arcCoord (X^3) 4) -
      3 * q' (arcCoord (X^3) 3) * q' (arcCoord (X^2) 3) = 0
    rw [pow_succ X 2, pow_two X]
    simp only [coordmul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [hzero]
    ring
  have hz' := vanishes ((h f m) ▸ hz)
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, z, map_sub, map_mul, map_ofNat, evalcoord] at hz'
  have hx2 : (g x).coeff 2 = q (X^2) := by
    unfold g x
    rw [MvPolynomial.aeval_X, if_pos rfl, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  have hx3 : (g x).coeff 3 = 0 := by
    unfold g x
    rw [MvPolynomial.aeval_X, if_pos rfl, Polynomial.coeff_C_mul_X_pow, if_neg (by decide)]
  have hy4 : (g y).coeff 4 = q (X^3) := by
    unfold g y
    rw [MvPolynomial.aeval_X, if_neg (by decide), Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  have hy3 : (g y).coeff 3 = 0 := by
    unfold g y
    rw [MvPolynomial.aeval_X, if_neg (by decide), Polynomial.coeff_C_mul_X_pow, if_neg (by decide)]
  simp only [hx2,hx3,hy4,hy3,mul_zero,sub_zero] at hz'
  have hq : q (X^5) = 0 := by
    have htwo : IsUnit (2 : R) := by
      simpa only [map_ofNat] using (show IsUnit (2 : ℂ) from isUnit_iff_ne_zero.mpr (by norm_num)).map (algebraMap ℂ R)
    apply htwo.mul_left_cancel
    rw [mul_zero, pow_add X 2 3, map_mul]
    simpa only [mul_assoc] using hz'
  have hmem : (X^5 : A) ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hq
  rw [J, Ideal.mem_span_singleton] at hmem
  obtain ⟨p,hp⟩ := hmem
  have hc := congrArg (fun p : A => p.coeff 5) hp
  rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow_mul', if_neg (by decide)] at hc
  exact one_ne_zero hc
