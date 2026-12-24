import OMAStatements.S_mo_251365
open OMA.S_mo_251365
section

private theorem placeAtPrime (B : Type) [CommRing B] [CharZero B]
    [Algebra.IsIntegral ℤ B] (p : ℕ) [Fact p.Prime] :
    Nonempty (B →+* AlgebraicClosure (ZMod p)) := by
  let f := algebraMap ℤ (ZMod p)
  let P := RingHom.ker f
  have hP : P.IsMaximal := RingHom.ker_isMaximal_of_surjective f (ZMod.ringHom_surjective f)
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) P
  let := Ideal.Quotient.field P
  let : Algebra (ℤ ⧸ P) (AlgebraicClosure (ZMod p)) :=
    ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).comp f.kerLift).toAlgebra
  have : Module.IsTorsionFree (ℤ ⧸ P) (AlgebraicClosure (ZMod p)) :=
    DivisionSemiring.to_moduleIsTorsionFree
  let g : (B ⧸ Q) →ₐ[ℤ ⧸ P] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q)⟩

private theorem intIntegralChange (B : Type) [CommRing B] (a b : Algebra ℤ B)
    (h : @Algebra.IsIntegral ℤ B _ _ a) : @Algebra.IsIntegral ℤ B _ _ b := by
  cases Subsingleton.elim a b
  exact h

theorem placesExist : Nonempty ((p : Nat.Primes) →
    integralClosure ℤ (AlgebraicClosure ℚ) →+* AlgebraicClosure (ZMod p.val)) :=
  Classical.nonempty_pi.mpr fun p ↦ by
    refine @placeAtPrime (integralClosure ℤ (AlgebraicClosure ℚ)) _ _ ?_ p.val inferInstance
    exact intIntegralChange _ _ _ integralClosure.AlgebraIsIntegral


section PrimePoints


private theorem frobeniusPoint (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K] [CharP K p] (x : K) (hp : p ≡ 2 [MOD 11]) :
    ∃ a b : K, x ^ 2 * a ^ 11 + (1 - x) ^ 2 * b ^ 11 = 1 := by
  refine ⟨x ^ (p / 11), (1 - x) ^ (p / 11), ?_⟩
  have he : 2 + p / 11 * 11 = p := by
    unfold Nat.ModEq at hp
    omega
  have hx : x + (1 - x) = 1 := by ring
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, he,
      ← add_pow_char x (1 - x) p, hx, one_pow]

theorem manyPoints : Set.Infinite {p : Nat.Primes |
    ∃ a b : RatFunc (AlgebraicClosure (ZMod p.val)),
      RatFunc.X ^ 2 * a ^ 11 + (1 - RatFunc.X) ^ 2 * b ^ 11 = 1} := by
  intro hfin
  apply Nat.infinite_setOfPred_prime_and_modEq (q := 11) (a := 2) (by decide) (by decide)
  apply (hfin.image (fun p : Nat.Primes => p.val)).subset
  rintro p ⟨hp, hmod⟩
  let q : Nat.Primes := ⟨p, hp⟩
  have : Fact q.val.Prime := ⟨q.2⟩
  exact ⟨q, frobeniusPoint q.val (RatFunc.X : RatFunc (AlgebraicClosure (ZMod q.val))) hmod, rfl⟩

end PrimePoints

open Polynomial UniqueFactorizationMonoid

section
variable {K : Type} [Field K]

private theorem split11 (a b : K[X]) (hb : b ≠ 0) :
    ∃ d u v : K[X], d ≠ 0 ∧ a = d*u ∧ b = d*v ∧ IsCoprime u v := by
  classical
  have hd := gcd_ne_zero_of_right (a := a) hb
  exact ⟨gcd a b, _, _, hd,
    (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left a b)).symm,
    (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right a b)).symm,
    isCoprime_div_gcd_div_gcd hb⟩

private theorem single11 {P A D : K[X]} (hp : P.natDegree = 1)
    (h : P^2*A^11 = D^11) : A = 0 ∧ D = 0 := by
  have hn : P ≠ 0 := by intro he; simp [he] at hp
  by_cases ha : A = 0
  · subst A
    have he : D^11 = 0 := by rw [← h]; simp
    exact ⟨rfl, by by_contra hh; exact pow_ne_zero 11 hh he⟩
  have e := congrArg natDegree h
  rw [natDegree_mul (pow_ne_zero _ hn) (pow_ne_zero _ ha), natDegree_pow, natDegree_pow,
    natDegree_pow, hp] at e
  omega

set_option maxHeartbeats 1400000 in
private theorem primitive11 [CharZero K] (A B D : K[X])
    (ha : A ≠ 0) (hb : B ≠ 0) (hab : IsCoprime A B)
    (h : X^2*A^11 + (1-X)^2*B^11 = D^11) : False := by
  classical
  have hx : (X : K[X]) ≠ 0 := X_ne_zero
  have hy : (1-X : K[X]) ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.mpr (by simpa using X_sub_C_ne_zero (1 : K))
  have dy : (1-X : K[X]).natDegree = 1 := by
    rw [← neg_sub, natDegree_neg]
    simpa using natDegree_X_sub_C (1 : K)
  have hf := mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 11 ha)
  have hg := mul_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 11 hb)
  obtain ⟨d,u,v,hd,eu,ev,huv⟩ := split11 (X^2*A^11) _ hg
  have hu := (mul_ne_zero_iff.mp (eu ▸ hf : d*u ≠ 0)).2
  have hv := (mul_ne_zero_iff.mp (ev ▸ hg : d*v ≠ 0)).2
  have dd : d ∣ X^2 * (1-X)^2 := by
    obtain ⟨s,t,est⟩ := (hab.pow : IsCoprime (A^11) (B^11))
    refine ⟨s*(1-X)^2*u + t*X^2*v, ?_⟩
    calc
      _ = X^2 * (1-X)^2 * (s*A^11+t*B^11) := by rw [est,mul_one]
      _ = s*(1-X)^2*(X^2*A^11) + t*X^2*((1-X)^2*B^11) := by ring
      _ = _ := by rw [eu, ev]; ring
  have bd := natDegree_le_of_dvd dd (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))
  rw [natDegree_mul (pow_ne_zero _ hx) (pow_ne_zero _ hy), natDegree_pow,
    natDegree_pow, natDegree_X, dy] at bd
  have du := congrArg natDegree eu
  have dv := congrArg natDegree ev
  rw [natDegree_mul (pow_ne_zero _ hx) (pow_ne_zero _ ha), natDegree_pow,
    natDegree_pow, natDegree_X, natDegree_mul hd hu] at du
  rw [natDegree_mul (pow_ne_zero _ hy) (pow_ne_zero _ hb), natDegree_pow,
    natDegree_pow, dy, natDegree_mul hd hv] at dv
  by_cases hz : D = 0
  · have e : X^2*A^11 = -((1-X)^2*B^11) :=
      eq_neg_of_add_eq_zero_left (by simpa [hz] using h)
    have dle : (X^2*A^11).natDegree ≤ d.natDegree := by
      have e' : u = -v := mul_left_cancel₀ hd (by rw [mul_neg, ← eu, ← ev]; exact e)
      have hunit : IsUnit u := huv.isUnit_of_dvd (by rw [e']; simp)
      rw [eu, natDegree_mul hd hu, natDegree_eq_zero_of_isUnit hunit, add_zero]
    rw [eu, natDegree_mul hd hu] at dle
    have da : A.natDegree = 0 := by omega
    obtain ⟨a, ea⟩ := natDegree_eq_zero.mp da
    have ea1 := congrArg (eval (1 : K)) e
    rw [← ea] at ea1 ha
    simp at ea1 ha
    exact ha ea1
  let w := -(u+v)
  have ew : -(D^11) = d*w := by
    unfold w
    rw [← h, eu, ev, ← mul_add, mul_neg]
  have hw := (mul_ne_zero_iff.mp (ew ▸ (neg_ne_zero.mpr (pow_ne_zero 11 hz)) : d*w ≠ 0)).2
  have dw := congrArg natDegree ew
  rw [natDegree_neg, natDegree_pow, natDegree_mul hd hw] at dw
  rcases Polynomial.abc hu hv hw huv (by exact add_neg_cancel _) with hdeg | hder
  · have hr : radical (u*v*w) ∣ X*(1-X)*A*B*D := by
      apply (exists_dvd_pow_iff_radical_dvd (mul_ne_zero (mul_ne_zero hu hv) hw)).mp
      refine ⟨11, -(d^3*X^9*(1-X)^9), ?_⟩
      calc
        _ = -(X^9*(1-X)^9*(X^2*A^11)*((1-X)^2*B^11)*(-(D^11))) := by ring
        _ = _ := by rw [eu,ev,ew]; ring
    have le := natDegree_le_of_dvd hr
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) ha) hb) hz)
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) ha) hb) hz,
      natDegree_mul (mul_ne_zero (mul_ne_zero hx hy) ha) hb,
      natDegree_mul (mul_ne_zero hx hy) ha, natDegree_mul hx hy, natDegree_X, dy] at le
    obtain ⟨h1,h2,h3⟩ := hdeg
    omega
  · obtain ⟨h1,h2,h3⟩ := hder
    rw [eq_C_of_derivative_eq_zero h1, natDegree_C] at du
    rw [eq_C_of_derivative_eq_zero h3, natDegree_C] at dw
    omega

theorem noPoly11 [CharZero K] (A B C : K[X])
    (h : X^2*A^11 + (1-X)^2*B^11 = C^11) : A = 0 ∧ B = 0 ∧ C = 0 := by
  classical
  by_cases ha : A = 0
  · have dy : (1-X : K[X]).natDegree = 1 := by
      rw [← neg_sub, natDegree_neg]
      simpa using natDegree_X_sub_C (1 : K)
    exact ⟨ha, single11 dy (by simpa [ha] using h)⟩
  by_cases hb : B = 0
  · have e : X^2*A^11 = C^11 := by simpa [hb] using h
    exact (ha (single11 natDegree_X e).1).elim
  obtain ⟨d,u,v,hd,eu,ev,huv⟩ := split11 A B hb
  rw [eu, ev, mul_pow, mul_pow] at h
  have e : C^11 = d^11 * (X^2*u^11 + (1-X)^2*v^11) := by rw [← h]; ring
  obtain ⟨w,ew⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 11 ≠ 0)).mp
    (show d^11 ∣ C^11 from ⟨_,e⟩)
  rw [ew, mul_pow] at e
  rw [eu] at ha
  rw [ev] at hb
  exact (primitive11 u v w (mul_ne_zero_iff.mp ha).2 (mul_ne_zero_iff.mp hb).2 huv (mul_left_cancel₀ (pow_ne_zero _ hd) e.symm)).elim
end

theorem noRat11 {K : Type} [Field K] [CharZero K] (A B C : RatFunc K)
    (h : RatFunc.X^2*A^11 + (1-RatFunc.X)^2*B^11 = C^11) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  let i := algebraMap (Polynomial K) (RatFunc K)
  let d := i A.denom * i B.denom * i C.denom
  have hd : d ≠ 0 := mul_ne_zero
    (mul_ne_zero (RatFunc.algebraMap_ne_zero A.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero B.denom_ne_zero)) (RatFunc.algebraMap_ne_zero C.denom_ne_zero)
  have n (x : RatFunc K) : i x.num = x * i x.denom :=
    (div_eq_iff (RatFunc.algebraMap_ne_zero x.denom_ne_zero)).mp x.num_div_denom
  let a := A.num * B.denom * C.denom
  let b := A.denom * B.num * C.denom
  let c := A.denom * B.denom * C.num
  have ea : i a = A*d := by unfold a d; rw [map_mul, map_mul, n]; ring
  have eb : i b = B*d := by unfold b d; rw [map_mul, map_mul, n]; ring
  have ec : i c = C*d := by unfold c d; rw [map_mul, map_mul, n]; ring
  have ex : i Polynomial.X = RatFunc.X := RatFunc.algebraMap_X
  have e : Polynomial.X^2*a^11 + (1-Polynomial.X)^2*b^11 = c^11 := by
    apply (show Function.Injective i from RatFunc.algebraMap_injective K)
    simp only [map_add, map_mul, map_sub, map_pow, map_one, ex, ea, eb, ec]
    rw [mul_pow A d, mul_pow B d, mul_pow C d, ← mul_assoc _ _ (d^11), ← mul_assoc _ _ (d^11), ← add_mul, h]
  obtain ⟨ha,hb,hc⟩ := noPoly11 a b c e
  rw [ha, map_zero] at ea
  rw [hb, map_zero] at eb
  rw [hc, map_zero] at ec
  exact ⟨(mul_eq_zero.mp ea.symm).resolve_right hd, (mul_eq_zero.mp eb.symm).resolve_right hd,
    (mul_eq_zero.mp ec.symm).resolve_right hd⟩
end

noncomputable section
open MO251365 MvPolynomial

def diag11 {K : Type} [CommRing K] (a b : K) : MvPolynomial (Fin 3) K :=
  X 0 ^ 11 - (C a * X (Fin.succ (0 : Fin 2)) ^ 11 + C b * X (Fin.succ (1 : Fin 2)) ^ 11)

lemma diagMap {K L : Type} [CommRing K] [CommRing L] (r : K →+* L) (a b : K) :
    map r (diag11 a b) = diag11 (r a) (r b) := by simp [diag11]

lemma diagIrred {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : Irreducible (diag11 a b) := by
  let D : MvPolynomial (Fin 2) K := C a * X 0 ^ 11 + C b * X 1 ^ 11
  have hc (c : K) : finSuccEquiv K 2 (C c) = Polynomial.C (C c) := by
    apply (finSuccEquiv K 2).symm.injective
    rw [AlgEquiv.symm_apply_apply]
    exact (DFunLike.congr_fun (finSuccEquiv_comp_C_eq_C (R := K) 2) c).symm
  apply (MulEquiv.irreducible_iff (finSuccEquiv K 2)).mp
  rw [show finSuccEquiv K 2 (diag11 a b) = Polynomial.X ^ 11 - Polynomial.C D by
    simp only [diag11, D, map_sub, map_pow, map_add, map_mul, hc, finSuccEquiv_X_zero,
      finSuccEquiv_X_succ]]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-a / b) (by decide : 0 < 11)
  let v : Fin 2 → K := ![1,z]
  let P := RingHom.ker (eval v)
  have hd : eval v D = 0 := by
    simp [D,v,hz]
    field_simp
    ring
  have hn : D ∉ P ^ 2 := by
    intro h
    rw [pow_two] at h
    have aux : eval v (pderiv 0 D) = 0 := by
      refine Submodule.smul_induction_on (p := fun x => eval v (pderiv 0 x) = 0) h ?_ ?_
      · intro x hx y hy
        change eval v x = 0 at hx
        change eval v y = 0 at hy
        simp [smul_eq_mul,hx,hy]
      · intro x y hx hy
        simp [hx,hy]
    norm_num [D,v,pderiv_mul,pderiv_pow,pderiv_X,ha] at aux
  have hm := Polynomial.monic_X_pow_sub_C D (by decide : 11 ≠ 0)
  refine Polynomial.irreducible_of_eisenstein_criterion (P := P) (RingHom.ker_isPrime _)
    ?_ ?_ ?_ ?_ hm.isPrimitive
  · rw [hm.leadingCoeff]
    simp [P,RingHom.mem_ker]
  · intro n hn'
    rw [Polynomial.degree_X_pow_sub_C (by decide)] at hn'
    have hlt : n < 11 := by exact_mod_cast hn'
    simp [Polynomial.coeff_X_pow,Polynomial.coeff_C,hlt.ne,P,RingHom.mem_ker,hd,
      apply_ite]
  · rw [Polynomial.degree_X_pow_sub_C (by decide)]
    norm_num
  · simpa [Polynomial.coeff_X_pow] using hn

lemma diagSmooth {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    SmoothCone (fun _ : Fin 1 => diag11 a b) := by
  intro x hx _
  refine ⟨Set.univ, ?_, ?_⟩
  · let : Unique (↥(Set.univ : Set (Fin 1))) :=
      ⟨⟨⟨0, Set.mem_univ _⟩⟩, fun _ => Subsingleton.elim _ _⟩
    apply linearIndependent_unique_iff.mpr
    intro hz
    apply hx
    funext j
    have h := congrFun hz j
    fin_cases j <;> norm_num [diag11,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply,ha,hb] at h ⊢ <;>
      split_ifs at h <;> first | contradiction | (norm_num [ha,hb] at h; exact h)
  · intro i
    refine ⟨1, by simp, ?_⟩
    rw [one_mul]
    exact Ideal.subset_span ⟨i, Set.mem_univ _, rfl⟩

lemma diagPoint (a b : E) : HasPoint (fun _ : Fin 1 => diag11 a b) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 11)
  refine ⟨![z,1,0], ?_, fun _ => by simp [diag11,hz]⟩
  intro he
  simpa using congrFun he 1

lemma diagVariety {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    Variety (fun _ : Fin 1 => diag11 a b) := by
  let r := algebraMap F E
  have ha' : r a ≠ 0 := (map_ne_zero_iff r r.injective).mpr ha
  have hb' : r b ≠ 0 := (map_ne_zero_iff r r.injective).mpr hb
  have hloc : IsLocalHom (map (σ := Fin 3) r) := by
    constructor
    intro p hp
    simp only [MvPolynomial.isUnit_iff, coeff_map, isUnit_iff_ne_zero,
      isNilpotent_iff_eq_zero, map_eq_zero_iff r r.injective] at hp ⊢
    exact ⟨fun e => hp.1 (by rw [e,map_zero]), hp.2⟩
  have hi : Irreducible (diag11 a b) := by
    apply Irreducible.of_map (f := map r)
    rw [diagMap]
    exact diagIrred ha' hb'
  unfold Variety
  simp only [diagMap,Set.range_const]
  exact ⟨(Ideal.span_singleton_prime hi.ne_zero).mpr (irreducible_iff_prime.mp hi),
    diagPoint _ _, diagSmooth ha' hb'⟩

lemma specializeX {k : Type} [Field k] (r : O →+* k) :
    specialize r Polynomial.X = RatFunc.X := by
  change Polynomial.eval₂ (RatFunc.C.comp r) RatFunc.X Polynomial.X = _
  rw [Polynomial.eval₂_X]

def model11 : MvPolynomial (Fin 3) (Polynomial O) :=
  diag11 (Polynomial.X ^ 2) ((1 - Polynomial.X) ^ 2)

lemma modelMap {k : Type} [Field k] (r : O →+* k) :
    map (specialize r) model11 = diag11 (RatFunc.X ^ 2) ((1 - RatFunc.X) ^ 2) := by
  rw [model11,diagMap,map_pow,map_pow,map_sub,map_one,specializeX]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251365.main) := by
  intro principle
  obtain ⟨r⟩ := placesExist
  have hom : model11.IsHomogeneous 11 :=
    (isHomogeneous_X_pow _ _).sub ((isHomogeneous_C_mul_X_pow _ _ _).add
      (isHomogeneous_C_mul_X_pow _ _ _))
  have ht : (1 - RatFunc.X : F) ≠ 0 := by
    have h : (1 - Polynomial.X : Polynomial (AlgebraicClosure ℚ)) ≠ 0 := by
      rw [← neg_sub]
      exact neg_ne_zero.mpr (by simpa using Polynomial.X_sub_C_ne_zero (1 : AlgebraicClosure ℚ))
    simpa only [map_sub,map_one,RatFunc.algebraMap_X] using
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective (AlgebraicClosure ℚ))).mpr h
  have hv : Variety (fun _ : Fin 1 => map generic model11) := by
    rw [generic,modelMap]
    exact diagVariety (pow_ne_zero _ RatFunc.X_ne_zero) (pow_ne_zero _ ht)
  have hnone : ¬ HasPoint (fun _ : Fin 1 => map generic model11) := by
    rw [generic,modelMap]
    rintro ⟨x,hx,h⟩
    have e := h 0
    simp only [diag11,map_sub,map_add,map_mul,map_pow,eval_C,eval_X,sub_eq_zero] at e
    obtain ⟨h1,h2,h0⟩ := noRat11 _ _ _ e.symm
    apply hx
    funext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  have hfin := (principle r 3 1 (fun _ => model11) (fun _ => ⟨11,hom⟩) hv).mp hnone
  apply manyPoints
  apply hfin.subset
  rintro p ⟨a,b,h⟩
  change HasPoint (fun _ : Fin 1 => map (specialize (r p)) model11)
  rw [modelMap]
  refine ⟨![1,a,b], ?_, fun _ => ?_⟩
  · intro he
    simpa using congrFun he 0
  · simp [diag11,h]
