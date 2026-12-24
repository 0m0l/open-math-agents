import OMAStatements.S_mo_101106

open OMA.S_mo_101106 Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace OMA.P_mo_101106

variable {F : Type} [Field F]

lemma rat_map (a : F) (p : Polynomial F) :
    algebraMap (RatFunc F) (curve a).toAffine.FunctionField
      (algebraMap (Polynomial F) (RatFunc F) p) =
    algebraMap (Polynomial F) (curve a).toAffine.FunctionField p := by
  unfold ratFuncAlgebra ratFuncToFunctionField
  exact IsFractionRing.lift_algebraMap _ _

lemma coord_sq (a : F) :
    coordU a ^ 2 = algebraMap (RatFunc F) (curve a).toAffine.FunctionField
      (algebraMap (Polynomial F) (RatFunc F) (curvePoly a)) := by
  rw [rat_map]
  let W := (curve a).toAffine
  change (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W X)) ^ 2 = _
  rw [← map_pow]
  change _ = algebraMap W.CoordinateRing W.FunctionField
    (algebraMap (Polynomial F) W.CoordinateRing (curvePoly a))
  congr 1
  have h := CoordinateRing.smul_basis_mul_Y (W' := W) (0 : Polynomial F) 1
  change (0 • 1 + 1 • CoordinateRing.mk W X) * CoordinateRing.mk W X =
    (1 * (X ^ 3 + C 0 * X ^ 2 + C (-a) * X + C 0)) • (1 : W.CoordinateRing) +
      (0 - 1 * (C 0 * X + C 0)) • CoordinateRing.mk W X at h
  simp only [zero_smul, zero_add, one_smul, one_mul, map_zero, zero_mul, add_zero,
    sub_zero, map_neg, neg_mul] at h
  rw [sq, h, Algebra.smul_def, mul_one, curvePoly, sub_eq_add_neg]

lemma extension (a : F) (h2 : (2 : F) ≠ 0) :
    Module.finrank (RatFunc F) (curve a).toAffine.FunctionField = 2 ∧
    IsGalois (RatFunc F) (curve a).toAffine.FunctionField ∧
    Nat.card ((curve a).toAffine.FunctionField ≃ₐ[RatFunc F]
      (curve a).toAffine.FunctionField) = 2 := by
  let W := (curve a).toAffine
  let K := RatFunc F
  let M := W.FunctionField
  letI : IsScalarTower (Polynomial F) K M :=
    IsScalarTower.of_algebraMap_eq (R := Polynomial F) (S := K) (A := M) fun p ↦ (rat_map a p).symm
  have hd : Module.finrank K M = 2 := by
    rw [IsFractionRing.finrank_eq (Polynomial F) K W.CoordinateRing M,
      Module.finrank_eq_card_basis (CoordinateRing.basis W)]
    simp
  letI : FiniteDimensional K M := FiniteDimensional.of_finrank_pos (hd.symm ▸ (by decide : 0 < 2))
  letI : Algebra.IsQuadraticExtension K M := { finrank_eq_two' := hd }
  have h2K : (2 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using
      (algebraMap F K).injective.ne h2
  letI : Algebra.IsSeparable K M := ⟨fun x ↦ by
    have hx : IsIntegral K x := IsIntegral.of_finite K x
    have hm := minpoly.irreducible hx
    have hdvd := minpoly.degree_dvd hx
    rw [hd] at hdvd
    have hn : (minpoly K x).natDegree = 1 ∨ (minpoly K x).natDegree = 2 := by
      have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
      have := hm.natDegree_pos
      omega
    apply (Polynomial.separable_iff_derivative_ne_zero hm).mpr
    intro h
    have hcoeff := congrArg (fun p : Polynomial K ↦ p.coeff ((minpoly K x).natDegree - 1)) h
    have he : (minpoly K x).natDegree - 1 + 1 = (minpoly K x).natDegree := by omega
    change (derivative (minpoly K x)).coeff ((minpoly K x).natDegree - 1) = 0 at hcoeff
    rw [coeff_derivative, he, coeff_natDegree, (minpoly.monic hx).leadingCoeff, one_mul] at hcoeff
    rcases hn with hn | hn
    · rw [hn] at hcoeff
      change (0 : K) + 1 = 0 at hcoeff
      exact one_ne_zero (by simpa only [zero_add] using hcoeff)
    · rw [hn, show (2 - 1 : ℕ) = 1 by decide, Nat.cast_one, one_add_one_eq_two] at hcoeff
      exact h2K hcoeff⟩
  exact ⟨hd, inferInstance, (IsGalois.card_aut_eq_finrank K M).trans hd⟩

variable [Fintype F]

lemma scalar_image (a : F) (ho : Nat.Coprime 2 (Fintype.card F))
    (r : MonoidAlgebra ℤ ((curve a).toAffine.FunctionField ≃ₐ[RatFunc F]
      (curve a).toAffine.FunctionField)) :
    ∃ n : ℤ, galoisRingHom F a ho r = algebraMap ℤ _ n := by
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    exact ⟨galoisSignHom F a ho g, by
      simp [galoisRingHom, MonoidAlgebra.of, MonoidAlgebra.lift_single, galoisMonoidHom]⟩
  | add r s hr hs =>
    obtain ⟨m, hm⟩ := hr
    obtain ⟨n, hn⟩ := hs
    exact ⟨m + n, by rw [map_add, map_add, hm, hn]⟩
  | smul k r hr =>
    obtain ⟨n, hn⟩ := hr
    exact ⟨k * n, by rw [map_smul, hn, Algebra.smul_def, map_mul]⟩

end OMA.P_mo_101106

open OMA.P_mo_101106

theorem OMA.solution : type_of% @OMA.S_mo_101106.main := by
  classical
  intro F _ _ ho
  have hodd := Nat.coprime_two_left.mp ho
  have hc : ringChar F ≠ 2 := by
    intro h
    exact Nat.not_odd_iff.mpr (FiniteField.even_card_of_char_two h) hodd
  have h2 := Ring.two_ne_zero hc
  have hmod := FiniteField.odd_card_of_char_ne_two hc
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hc
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, by simp⟩
  have hd : (curvePoly a).natDegree = 3 := by
    unfold curvePoly
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact (natDegree_mul_le (p := C a) (q := X)).trans_lt (by simp)
  have he : (curve a).IsElliptic := by
    constructor
    apply isUnit_iff_ne_zero.mpr
    have h : (curve a).Δ = (2 : F)^6 * a^3 := by
      simp [curve, Δ, b₂, b₄, b₆, b₈]
      ring
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ ha0)
  letI : (curve a).IsElliptic := he
  obtain ⟨hr, hg, hcard⟩ := extension a h2
  refine ⟨a, by omega, ?_, hd, by rw [hd]; decide, he, coord_sq a, hr, hg, hcard, ?_, ?_, ?_⟩
  · have hir : Irreducible (X ^ 2 - C a) := by
      apply irreducible_of_degree_le_three_of_not_isRoot
      · simp [natDegree_X_pow_sub_C]
      · intro b hb
        exact ha ⟨b, by simpa [IsRoot, pow_two, sub_eq_zero, eq_comm] using hb⟩
    have hf : curvePoly a = X * (X ^ 2 - C a) := by unfold curvePoly; ring
    rw [hf, squarefree_mul_iff]
    exact ⟨irreducible_X.isRelPrime_iff_not_dvd.mpr (by simpa [X_dvd_iff] using ha0),
      irreducible_X.squarefree, hir.squarefree⟩
  · intro P
    have h := Point.map_baseChange (W' := (curve a).toAffine) (qFrobenius F) P
    rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    exact h.symm
  · intro g x y h
    by_cases hg' : g (coordU a) = coordU a <;>
      simp [galoisMonoidHom, galoisSignHom, hg', Algebra.algebraMap_eq_smul_one]
  · rintro ⟨I, r, _, h⟩
    obtain ⟨n, hn⟩ := scalar_image a ho r
    let K := AlgebraicClosure F
    let W := (curve a).toAffine.baseChange K
    let A : K := algebraMap F K a
    have haK : A ≠ 0 := by simpa only [A, map_zero] using (algebraMap F K).injective.ne ha0
    have h2K : (2 : K) ≠ 0 := by
      simpa only [map_ofNat, map_zero] using (algebraMap F K).injective.ne h2
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq A (n := 2) (by decide)
    have hb0 : b ≠ 0 := by intro hb0; exact haK (by simpa [hb0] using hb.symm)
    have hf : b ^ Fintype.card F = -b := by
      have hn' := (FiniteField.pow_dichotomy hc ha0).resolve_left
        (fun h ↦ ha ((FiniteField.isSquare_iff hc ha0).mpr h))
      have hpow : A ^ (Fintype.card F / 2) = -1 := by
        simpa [A] using congrArg (algebraMap F K) hn'
      have hcard' : Fintype.card F = 2 * (Fintype.card F / 2) + 1 := by omega
      conv_lhs => rw [hcard', pow_succ, pow_mul, hb, hpow, neg_one_mul]
    letI : W.IsElliptic := by
      change ((curve a).map (algebraMap F K)).IsElliptic
      infer_instance
    have hp : W.Nonsingular b 0 := by
      apply equation_iff_nonsingular.mp
      simp [W, curve, WeierstrassCurve.baseChange, WeierstrassCurve.map, equation_iff',
        show b ^ 3 = A * b by rw [pow_succ, hb], A] <;> ring
    let P : W.Point := Point.some b 0 hp
    have hneg : -P = P := by
      change -(Point.some b 0 hp : W.Point) = Point.some b 0 hp
      rw [Point.neg_some, Point.some.injEq]
      simp [negY, W, curve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    have htwo : (2 : ℤ) • P = 0 := by
      rw [two_zsmul, ← neg_eq_iff_add_eq_zero]
      exact hneg
    have hz : ∀ k : ℤ, k • P = 0 ∨ k • P = P := by
      intro k
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      have hk : k • P = (k % 2) • P := by
        calc
          k • P = (k % 2 + (k / 2) * 2) • P :=
            congrArg (fun z : ℤ ↦ z • P) (Int.emod_add_ediv_mul k 2).symm
          _ = _ := by rw [add_zsmul, mul_zsmul, htwo, zsmul_zero, add_zero]
      rw [hk]
      rcases hm with hm | hm <;> simp [hm]
    have hval := congrArg (fun f : Module.End ℤ W.Point ↦ f P) (hn.symm.trans h)
    change (algebraMap ℤ (Module.End ℤ W.Point) n) P = (1 - frobEnd F a) P at hval
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
      LinearMap.sub_apply, Module.End.one_apply] at hval
    have hfr : frobEnd F a P = P ∨ frobEnd F a P = 0 := by
      rcases hz n with hn0 | hnP
      · left
        rw [hn0] at hval
        exact (sub_eq_zero.mp hval.symm).symm
      · right
        rw [hnP] at hval
        exact sub_eq_self.mp hval.symm
    change Point.map (W' := (curve a).toAffine) (qFrobenius F) (Point.some b 0 hp) = P ∨ _ at hfr
    rcases hfr with hfr | hfr
    · rw [Point.map_some] at hfr
      have hx := (Point.some.inj hfr).1
      change b ^ Fintype.card F = b at hx
      rw [hf] at hx
      exact (mul_ne_zero h2K hb0) (by rw [two_mul]; linear_combination -hx)
    · change Point.map (W' := (curve a).toAffine) (qFrobenius F) (Point.some b 0 hp) = 0 at hfr
      rw [Point.map_some] at hfr
      cases hfr
