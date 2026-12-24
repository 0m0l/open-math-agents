import OMAStatements.S_mo_371719
import Mathlib

namespace OMA.S_mo_371719

open Polynomial

section PolynomialSubalgebra

variable {k : Type*} [Field k]

private theorem swap_coeff_coeff (p : Polynomial (Polynomial k)) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, coeff_add, hp, hq]
  | monomial n f =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, coeff_monomial]
    by_cases h : j = n
    · subst j
      simp
    · simp [h, Ne.symm h]

private theorem natDegree_coeff_le_swap (p : Polynomial (Polynomial k)) (i : ℕ) :
    (p.coeff i).natDegree ≤ (Bivariate.swap p).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← swap_coeff_coeff]
  rw [coeff_eq_zero_of_natDegree_lt hj, coeff_zero]

private noncomputable def difference (S : Subalgebra k (Polynomial k)) (s : S) : Polynomial S :=
  (s : Polynomial k).map (algebraMap k S) - C s

private theorem aeval_difference (S : Subalgebra k (Polynomial k)) (s : S) :
    aeval (R := S) (X : Polynomial k) (difference S s) = 0 := by
  change eval₂ (algebraMap S (Polynomial k)) X
    ((s : Polynomial k).map (algebraMap k S) - C s) = 0
  rw [eval₂_sub, eval₂_map, ← IsScalarTower.algebraMap_eq k S (Polynomial k),
    Polynomial.algebraMap_eq, eval₂_C]
  simp

private theorem map_difference (S : Subalgebra k (Polynomial k)) (s : S) :
    (difference S s).map (algebraMap S (Polynomial k)) =
      (s : Polynomial k).map C - C (s : Polynomial k) := by
  rw [difference, Polynomial.map_sub, map_C, Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq k S (Polynomial k), Polynomial.algebraMap_eq]
  rfl

private theorem monic_difference (S : Subalgebra k (Polynomial k)) (u : S)
    (hu : (u : Polynomial k).Monic) (hd : 0 < (u : Polynomial k).natDegree) :
    (difference S u).Monic := by
  unfold difference
  apply (hu.map (algebraMap k S)).sub_of_left
  have hdeg : 0 < ((u : Polynomial k).map (algebraMap k S)).natDegree := by
    simpa [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective k S)] using hd
  exact degree_lt_degree (by simpa using hdeg)

private theorem minpoly_swap_degree (S : Subalgebra k (Polynomial k)) (u : S)
    (hmin : ∀ v : S, 0 < (v : Polynomial k).natDegree →
      (u : Polynomial k).natDegree ≤ (v : Polynomial k).natDegree)
    (hint : IsIntegral S (X : Polynomial k)) :
    (u : Polynomial k).natDegree ≤
      (Bivariate.swap ((minpoly S (X : Polynomial k)).map
        (algebraMap S (Polynomial k)))).natDegree := by
  let M := (minpoly S (X : Polynomial k)).map (algebraMap S (Polynomial k))
  change _ ≤ (Bivariate.swap M).natDegree
  by_contra! h
  have hcoeff (i : ℕ) : (M.coeff i).natDegree = 0 := by
    by_contra hi
    have h₁ := hmin ((minpoly S (X : Polynomial k)).coeff i) (Nat.pos_of_ne_zero (by
      simpa [M, coeff_map] using hi))
    have h₂ := natDegree_coeff_le_swap M i
    rw [coeff_map] at h₂
    exact (not_le_of_gt h) (h₁.trans h₂)
  have hs : (Bivariate.swap M).natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    ext i
    rw [swap_coeff_coeff]
    exact coeff_eq_zero_of_natDegree_lt (by rw [hcoeff]; exact hj)
  let p := (Bivariate.swap M).coeff 0
  have hM : M = p.map C := by
    rw [← Bivariate.swap_swap_apply M, eq_C_of_natDegree_eq_zero hs, Bivariate.swap_C]
  have hr : M.eval X = 0 := by
    simpa [M, eval_map, aeval_def] using (minpoly.aeval S (X : Polynomial k))
  have hp : p = 0 := by
    simpa [hM, eval_map] using hr
  have hMn : M ≠ 0 := ((minpoly.monic hint).map (algebraMap S (Polynomial k))).ne_zero
  exact hMn (by rw [hM, hp, Polynomial.map_zero])

private theorem difference_eq_minpoly (S : Subalgebra k (Polynomial k))
    [IsIntegrallyClosed S] (u : S) (hu : (u : Polynomial k).Monic)
    (hd : 0 < (u : Polynomial k).natDegree)
    (hmin : ∀ v : S, 0 < (v : Polynomial k).natDegree →
      (u : Polynomial k).natDegree ≤ (v : Polynomial k).natDegree) :
    difference S u = minpoly S (X : Polynomial k) := by
  have hmon := monic_difference S u hu hd
  have hint : IsIntegral S (X : Polynomial k) := ⟨difference S u, hmon, aeval_difference S u⟩
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hint (aeval_difference S u)
  -- Swapping variables makes degree in the coefficient variable additive.
  let M := Bivariate.swap ((minpoly S (X : Polynomial k)).map (algebraMap S (Polynomial k)))
  let Q := Bivariate.swap (q.map (algebraMap S (Polynomial k)))
  have heq : C (u : Polynomial k) - (u : Polynomial k).map C = M * Q := by
    simpa only [map_difference, Polynomial.map_mul, map_sub, map_mul,
      Bivariate.swap_map_C, Bivariate.swap_C, M, Q] using
      congrArg (fun p : Polynomial S =>
        Bivariate.swap (p.map (algebraMap S (Polynomial k)))) hq
  have hlt : (C (u : Polynomial k)).natDegree < ((u : Polynomial k).map C).natDegree := by
    simpa [natDegree_map_eq_of_injective C_injective] using hd
  have hdeg := natDegree_sub_eq_right_of_natDegree_lt hlt
  have hne : C (u : Polynomial k) - (u : Polynomial k).map C ≠ 0 := by
    exact sub_ne_zero.mpr (fun h => (ne_of_lt hlt) (congrArg natDegree h))
  have hM : M ≠ 0 := by
    intro h
    exact hne (by simp [heq, h])
  have hQ : Q ≠ 0 := by
    intro h
    exact hne (by simp [heq, h])
  have hbound := minpoly_swap_degree S u hmin hint
  change (u : Polynomial k).natDegree ≤ M.natDegree at hbound
  rw [heq, natDegree_mul hM hQ, natDegree_map_eq_of_injective C_injective] at hdeg
  have hQdeg : Q.natDegree = 0 := by omega
  -- The leading coefficient after the swap is a scalar, so the quotient is constant.
  have hlead : (C (u : Polynomial k) - (u : Polynomial k).map C).leadingCoeff = -1 := by
    rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree hlt)]
    simp [hu]
  rw [heq, leadingCoeff_mul] at hlead
  have hcdeg : Q.leadingCoeff.natDegree = 0 :=
    natDegree_eq_zero_of_isUnit (isUnit_of_mul_isUnit_right (hlead.symm ▸ isUnit_neg_one))
  have hQconst : Q = C (C (Q.leadingCoeff.coeff 0)) := by
    calc
      Q = C Q.leadingCoeff := by
        rw [← coeff_natDegree, hQdeg]
        exact eq_C_of_natDegree_eq_zero hQdeg
      _ = C (C (Q.leadingCoeff.coeff 0)) := congrArg C (eq_C_of_natDegree_eq_zero hcdeg)
  have hqmap : q.map (algebraMap S (Polynomial k)) = C (C (Q.leadingCoeff.coeff 0)) := by
    calc
      q.map (algebraMap S (Polynomial k)) = Bivariate.swap Q :=
        (Bivariate.swap_swap_apply _).symm
      _ = _ := by conv_lhs => rw [hQconst, Bivariate.swap_C_C]
  have hqdeg : q.natDegree = 0 := by
    simpa only [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective S
      (Polynomial k)) (p := q), natDegree_C] using congrArg natDegree hqmap
  have hqmon : q.Monic := by
    have hh := hq ▸ hmon
    exact (minpoly.monic hint).of_mul_monic_left hh
  rw [hq, hqmon.natDegree_eq_zero.mp hqdeg, mul_one]

private theorem polynomial_subalgebra_equiv (S : Subalgebra k (Polynomial k))
    [IsIntegrallyClosed S] (hs : ∃ s : S, 0 < (s : Polynomial k).natDegree) :
    Nonempty (S ≃ₐ[k] Polynomial k) := by
  classical
  let P := fun d : ℕ => ∃ s : S, 0 < (s : Polynomial k).natDegree ∧
    (s : Polynomial k).natDegree = d
  have hP : ∃ d, P d := by
    obtain ⟨s, hs⟩ := hs
    exact ⟨_, s, hs, rfl⟩
  obtain ⟨w, hw, hwdeg⟩ := Nat.find_spec hP
  have hwn : (w : Polynomial k) ≠ 0 := by
    intro h
    simp [h] at hw
  let u := w * algebraMap k S ((w : Polynomial k).leadingCoeff)⁻¹
  have hd : (u : Polynomial k).natDegree = (w : Polynomial k).natDegree :=
    natDegree_mul_leadingCoeff_self_inv _
  have hu : (u : Polynomial k).Monic := monic_mul_leadingCoeff_inv hwn
  have hpos : 0 < (u : Polynomial k).natDegree := hd.symm ▸ hw
  have hmin (v : S) (hv : 0 < (v : Polynomial k).natDegree) :
      (u : Polynomial k).natDegree ≤ (v : Polynomial k).natDegree := by
    rw [hd, hwdeg]
    exact Nat.find_min' hP ⟨v, hv, rfl⟩
  have hm := difference_eq_minpoly S u hu hpos hmin
  have hint : IsIntegral S (X : Polynomial k) :=
    ⟨difference S u, monic_difference S u hu hpos, aeval_difference S u⟩
  let f : Polynomial k →ₐ[k] S := aeval u
  have hinj : Function.Injective f := by
    have ht := Polynomial.transcendental (u : Polynomial k) hpos.ne'
      (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr hu.ne_zero))
    have hinj : Function.Injective (S.val.comp f) := by
      change Function.Injective (S.val.comp (aeval u))
      rw [← aeval_algHom S.val u]
      exact transcendental_iff_injective.mp ht
    intro p q h
    exact hinj (congrArg S.val h)
  have hsurj : Function.Surjective f := by
    intro s
    let c : S → S := fun s => algebraMap k S ((s : Polynomial k).coeff 0)
    -- The constant term of the divisibility identity gives the induction step.
    have div_step (s : S) : ∃ v : S, s - c s = (u - c u) * v := by
      have hdiv := minpoly.isIntegrallyClosed_dvd hint (aeval_difference S s)
      rw [← hm] at hdiv
      obtain ⟨q, hq⟩ := hdiv
      have h0 := congrArg (constantCoeff (R := S)) hq
      simp only [difference, map_mul, constantCoeff_apply, coeff_sub, coeff_map, coeff_C_zero] at h0
      exact ⟨constantCoeff q, by
        change s - c s = (u - c u) * q.coeff 0
        dsimp [c]
        linear_combination -h0⟩
    generalize hn : (s : Polynomial k).natDegree = n
    induction n using Nat.strong_induction_on generalizing s with
    | h n ih =>
      obtain ⟨v, hv⟩ := div_step s
      by_cases hz : v = 0
      · refine ⟨C ((s : Polynomial k).coeff 0), ?_⟩
        have he : s = c s := sub_eq_zero.mp (by simpa [hz] using hv)
        simpa [f, c] using he.symm
      · have he : (s : Polynomial k) - C ((s : Polynomial k).coeff 0) =
            ((u : Polynomial k) - C ((u : Polynomial k).coeff 0)) * (v : Polynomial k) :=
          congrArg (fun x : S => (x : Polynomial k)) hv
        have hsub : ((u : Polynomial k) - C ((u : Polynomial k).coeff 0)).natDegree =
            (u : Polynomial k).natDegree := natDegree_sub_C
        have hdeg := natDegree_mul
          (p := (u : Polynomial k) - C ((u : Polynomial k).coeff 0))
          (q := (v : Polynomial k))
          (by intro h; rw [h, natDegree_zero] at hsub; omega)
          (fun h => hz (Subtype.ext h))
        rw [hsub, ← he] at hdeg
        simp only [natDegree_sub_C] at hdeg
        obtain ⟨p, hp⟩ := ih (v : Polynomial k).natDegree (by omega) v rfl
        refine ⟨C ((s : Polynomial k).coeff 0) + (X - C ((u : Polynomial k).coeff 0)) * p, ?_⟩
        simpa only [f, map_add, map_mul, map_sub, aeval_C, aeval_X, ← hp] using
          (eq_add_of_sub_eq' hv).symm
  exact ⟨(AlgEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

end PolynomialSubalgebra

private theorem integrallyClosed_of_retraction {R B : Type*} [CommRing R] [IsDomain R]
    [CommRing B] [IsDomain B] [Algebra R B] [IsIntegrallyClosed B]
    (r : B →+* R) (hr : ∀ a, r (algebraMap R B a) = a) : IsIntegrallyClosed R := by
  let f : FractionRing R →ₐ[R] FractionRing B :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId R (FractionRing B))
      ((IsFractionRing.injective B (FractionRing B)).comp (Function.LeftInverse.injective hr))
  have hmap (c : R) : f (algebraMap R (FractionRing R) c) =
      algebraMap B (FractionRing B) (algebraMap R B c) :=
    (f.commutes c).trans (IsScalarTower.algebraMap_apply R B (FractionRing B) c)
  apply (isIntegrallyClosed_iff (FractionRing R)).mpr
  intro x hx
  obtain ⟨a, b, hb, hfrac⟩ := IsFractionRing.div_surjective R x
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((hx.map f).tower_top (A := B))
  have hb' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing R) hb
  have hmul : x * algebraMap R (FractionRing R) b = algebraMap R (FractionRing R) a :=
    (eq_div_iff hb').mp hfrac.symm
  have hpoly : w * algebraMap R B b = algebraMap R B a := by
    apply IsFractionRing.injective B (FractionRing B)
    simpa only [map_mul, ← hw, hmap] using congrArg f hmul
  have hcoeff := congrArg r hpoly
  simp only [map_mul, hr] at hcoeff
  refine ⟨r w, ?_⟩
  rw [← hfrac]
  apply (eq_div_iff hb').mpr
  simpa only [map_mul] using congrArg (algebraMap R (FractionRing R)) hcoeff

open Cardinal in
private theorem cardinal_eq_of_add_nat_eq {c : Cardinal} {m n : ℕ}
    (h : c + (m : Cardinal) = ((m + n : ℕ) : Cardinal)) : c = (n : Cardinal) := by
  have hf : c < ℵ₀ := le_self_add.trans_lt (h ▸ natCast_lt_aleph0)
  obtain ⟨j, rfl⟩ := lt_aleph0.mp hf
  rw [← Nat.cast_add, Nat.cast_inj] at h
  have hj : j = n := by omega
  rw [hj]

private theorem injective_of_transcendental_image {A B : Type*}
    [CommRing A] [IsDomain A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (hA : Algebra.trdeg ℚ A = 1) (φ : A →ₐ[ℚ] B) (a : A)
    (ha : Transcendental ℚ a) (hb : Transcendental ℚ (φ a)) :
    Function.Injective φ := by
  -- The coefficient algebra generated by a already has transcendence degree one.
  let E := (aeval (R := ℚ) a).range
  let e : Polynomial ℚ ≃ₐ[ℚ] E :=
    AlgEquiv.ofInjective _ (transcendental_iff_injective.mp ha)
  have hE : Algebra.trdeg ℚ E = 1 := by simpa using e.lift_trdeg_eq.symm
  have : Nontrivial E := e.injective.nontrivial
  have : FaithfulSMul ℚ E :=
    (faithfulSMul_iff_algebraMap_injective ℚ E).mpr (algebraMap ℚ E).injective
  have ht := trdeg_add_eq ℚ E (A := A)
  rw [hE, hA, add_comm] at ht
  have hzero : Algebra.trdeg E A = 0 := by
    simpa using cardinal_eq_of_add_nat_eq (m := 1) (n := 0) (by simpa using ht)
  have : Algebra.IsAlgebraic E A := trdeg_eq_zero_iff.mp hzero
  have hinj : Function.Injective (φ.comp E.val) := by
    intro x y hxy
    obtain ⟨p, hp⟩ := x.property
    obtain ⟨q, hq⟩ := y.property
    apply Subtype.ext
    change (aeval a) p = (x : A) at hp
    change (aeval a) q = (y : A) at hq
    rw [← hp, ← hq]
    apply congrArg (aeval a)
    apply transcendental_iff_injective.mp hb
    change φ (x : A) = φ (y : A) at hxy
    simpa only [aeval_algHom_apply, hp, hq] using hxy
  rw [injective_iff_map_eq_zero]
  intro b hφb
  by_contra hn
  -- A nonzero algebraic element divides a nonzero element of the coefficient algebra.
  obtain ⟨c, hc, d, hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := E) b).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hn)
  apply hc
  apply hinj
  have he := congrArg φ hd
  change φ (algebraMap E A c) = φ (b * d) at he
  simpa only [map_mul, hφb, zero_mul, AlgHom.comp_apply, map_zero, Subalgebra.algebraMap_def,
    Algebra.algebraMap_self_apply, Subalgebra.val_apply] using he

private theorem specialize_to_line {A σ : Type*} [CommRing A] [Algebra ℚ A]
    (f : A →ₐ[ℚ] MvPolynomial σ ℚ) (hf : Function.Injective f)
    (a : A) (ha : Transcendental ℚ a) :
    ∃ g : A →ₐ[ℚ] Polynomial ℚ, 0 < (g a).natDegree := by
  let p := f a
  have hz : ∃ z : σ → ℚ, MvPolynomial.eval z p ≠ MvPolynomial.eval 0 p := by
    by_contra! h
    have hp : p = MvPolynomial.C (MvPolynomial.eval 0 p) := by
      apply MvPolynomial.funext
      intro x
      simpa only [MvPolynomial.eval_C] using h x
    have he : a = algebraMap ℚ A (MvPolynomial.eval 0 p) :=
      hf (by simpa only [f.commutes, MvPolynomial.algebraMap_eq] using hp)
    exact ha (he ▸ isAlgebraic_algebraMap (MvPolynomial.eval 0 p))
  obtain ⟨z, hz⟩ := hz
  -- The line through zero and z distinguishes the two evaluations of p.
  let g : MvPolynomial σ ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun i => C (z i) * X)
  have hcomp (t : ℚ) :
      (aeval t).comp g = MvPolynomial.aeval (fun i => z i * t) := by
    ext i
    simp [g]
  have hval (t : ℚ) : (g p).eval t = MvPolynomial.eval (fun i => z i * t) p := by
    simpa only [AlgHom.comp_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval, MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun (hcomp t) p
  refine ⟨g.comp f, Nat.pos_of_ne_zero ?_⟩
  change (g p).natDegree ≠ 0
  intro hp
  have he : (g p).eval 1 = (g p).eval 0 := by rw [eq_C_of_natDegree_eq_zero hp, eval_C, eval_C]
  rw [hval, hval] at he
  have h₁ : (fun i => z i * (1 : ℚ)) = z := by
    funext i
    simp
  have h₀ : (fun i => z i * (0 : ℚ)) = (0 : σ → ℚ) := by
    funext i
    simp
  exact hz (h₁ ▸ h₀ ▸ he)

private theorem rational_cancellation (m : ℕ) (A : Type*) [CommRing A]
    (e : MvPolynomial (Fin m) A ≃+* MvPolynomial (Fin (m + 1)) ℚ) :
    Nonempty (A ≃+* Polynomial ℚ) := by
  have : IsDomain (MvPolynomial (Fin m) A) := e.injective.isDomain e
  have : IsDomain A := MvPolynomial.C_injective (Fin m) A |>.isDomain
    (MvPolynomial.C : A →+* MvPolynomial (Fin m) A)
  have : IsIntegrallyClosed (MvPolynomial (Fin m) A) := IsIntegrallyClosed.of_equiv e.symm
  have : IsIntegrallyClosed A :=
    integrallyClosed_of_retraction (B := MvPolynomial (Fin m) A) MvPolynomial.constantCoeff
      (MvPolynomial.constantCoeff_C (Fin m))
  let _ : Algebra ℚ A :=
    (MvPolynomial.constantCoeff.comp (e.symm.toRingHom.comp MvPolynomial.C)).toAlgebra
  let eQ : MvPolynomial (Fin m) A ≃ₐ[ℚ] MvPolynomial (Fin (m + 1)) ℚ :=
    { toRingEquiv := e
      commutes' := fun q => RingHom.congr_fun
        (RingHom.ext_rat (e.toRingHom.comp (algebraMap ℚ (MvPolynomial (Fin m) A)))
          (algebraMap ℚ (MvPolynomial (Fin (m + 1)) ℚ))) q }
  have he : Algebra.trdeg ℚ (MvPolynomial (Fin m) A) = ((m + 1 : ℕ) : Cardinal) := by
    simpa only [Cardinal.lift_id', MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin,
      Cardinal.lift_natCast] using eQ.lift_trdeg_eq
  have ht := trdeg_add_eq ℚ A (A := MvPolynomial (Fin m) A)
  rw [he, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast] at ht
  have hA : Algebra.trdeg ℚ A = 1 := by
    simpa using cardinal_eq_of_add_nat_eq (n := 1) ht
  have htrans : Algebra.Transcendental ℚ A := trdeg_ne_zero_iff.mp (by simp [hA])
  obtain ⟨a, ha⟩ := htrans.transcendental
  let f := eQ.toAlgHom.comp ((Algebra.ofId A (MvPolynomial (Fin m) A)).restrictScalars ℚ)
  obtain ⟨g, hg⟩ := specialize_to_line f
    (eQ.injective.comp (MvPolynomial.C_injective (Fin m) A)) a ha
  have hga := Polynomial.transcendental (g a) hg.ne'
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr (by
      intro h
      simp [h] at hg)))
  have hginj := injective_of_transcendental_image hA g a ha hga
  let eg : A ≃ₐ[ℚ] g.range := AlgEquiv.ofInjective g hginj
  have : IsIntegrallyClosed g.range := IsIntegrallyClosed.of_equiv eg.toRingEquiv
  obtain ⟨h⟩ := polynomial_subalgebra_equiv g.range ⟨eg a, hg⟩
  exact ⟨(eg.trans h).toRingEquiv⟩

end OMA.S_mo_371719

theorem OMA.solution : type_of% @OMA.S_mo_371719.main :=
  OMA.S_mo_371719.rational_cancellation
