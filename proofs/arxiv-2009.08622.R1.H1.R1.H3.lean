import OMAReductions.R_arxiv_2009_08622_R1_H1_R1

-- Step arxiv-2009.08622.R1.H1.R1.H3: hypothesis H3 of reduction arxiv-2009.08622.R1.H1.R1
-- Credit: @chrisneeley

open Polynomial OMA.S_arxiv_2009_08622

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H3

private noncomputable def ptHeight {P : Model} (p : (genericCurve P).Point) : ℕ :=
  WeierstrassCurve.Affine.Point.rec (motive := fun _ => ℕ) 0
    (fun x _ _ => max x.num.natDegree x.denom.natDegree) p

private lemma height_le_of_eq_div (x : RatFunc ℚ) (N D : ℚ[X]) (hD : D ≠ 0)
    (hx : x = algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) D) :
    max x.num.natDegree x.denom.natDegree ≤ max N.natDegree D.natDegree := by
  have hd0 : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  have hd0' : algebraMap ℚ[X] (RatFunc ℚ) x.denom ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℚ[X] (RatFunc ℚ)) (RatFunc.algebraMap_injective ℚ)).mpr hd0
  have hD' : algebraMap ℚ[X] (RatFunc ℚ) D ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℚ[X] (RatFunc ℚ)) (RatFunc.algebraMap_injective ℚ)).mpr hD
  have hmul' : algebraMap ℚ[X] (RatFunc ℚ) (x.num * D) =
      algebraMap ℚ[X] (RatFunc ℚ) (N * x.denom) := by
    have h1 := (RatFunc.num_div_denom x).trans hx
    rw [div_eq_div_iff hd0' hD'] at h1
    simpa [map_mul] using h1
  have hmul : x.num * D = N * x.denom := RatFunc.algebraMap_injective ℚ hmul'
  have hcop : IsCoprime x.num x.denom := RatFunc.isCoprime_num_denom x
  have hnum_dvd : x.num ∣ N :=
    hcop.dvd_of_dvd_mul_right ⟨D, by rw [← hmul]⟩
  have hden_dvd : x.denom ∣ D :=
    hcop.symm.dvd_of_dvd_mul_left ⟨N, by rw [hmul, mul_comm]⟩
  refine max_le ?_ ?_
  · refine le_trans ?_ (le_max_left _ _)
    by_cases hN : N = 0
    · subst hN
      have : x = 0 := by simp [hx]
      simp [this]
    · exact Polynomial.natDegree_le_of_dvd hnum_dvd hN
  · exact le_trans (Polynomial.natDegree_le_of_dvd hden_dvd hD) (le_max_right _ _)

private lemma exists_poly_of_sq_eq (z : RatFunc ℚ) (W : ℚ[X])
    (hz : z ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) W) :
    ∃ w : ℚ[X], z = algebraMap ℚ[X] (RatFunc ℚ) w ∧ 2 * w.natDegree ≤ W.natDegree := by
  have hd0 : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have hd0' : algebraMap ℚ[X] (RatFunc ℚ) z.denom ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℚ[X] (RatFunc ℚ)) (RatFunc.algebraMap_injective ℚ)).mpr hd0
  have hmul' : algebraMap ℚ[X] (RatFunc ℚ) (z.num ^ 2) =
      algebraMap ℚ[X] (RatFunc ℚ) (W * z.denom ^ 2) := by
    have h1 := RatFunc.num_div_denom z
    have h2 : (algebraMap ℚ[X] (RatFunc ℚ) z.num / algebraMap ℚ[X] (RatFunc ℚ) z.denom) ^ 2 =
        algebraMap ℚ[X] (RatFunc ℚ) W := by rw [h1, hz]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hd0')] at h2
    simpa [map_mul, map_pow] using h2
  have hmul : z.num ^ 2 = W * z.denom ^ 2 := RatFunc.algebraMap_injective ℚ hmul'
  have hcop : IsCoprime z.denom (z.num ^ 2) := (RatFunc.isCoprime_num_denom z).symm.pow_right
  have hdvd : z.denom ∣ z.num ^ 2 := ⟨W * z.denom, by rw [hmul]; ring⟩
  have hunit : IsUnit z.denom := by
    have : z.denom ∣ 1 := by
      have h1 : z.denom ∣ z.num ^ 2 * 1 := by simpa using hdvd
      exact hcop.dvd_of_dvd_mul_left h1
    exact isUnit_of_dvd_one this
  have hmonic : z.denom.Monic := RatFunc.monic_denom z
  have hden1 : z.denom = 1 := by
    have hdeg : z.denom.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    have hlc : z.denom.leadingCoeff = 1 := hmonic.leadingCoeff
    rw [Polynomial.leadingCoeff, hdeg] at hlc
    simp [hlc]
  refine ⟨z.num, ?_, ?_⟩
  · have h1 := RatFunc.num_div_denom z
    rw [hden1, map_one, div_one] at h1
    exact h1.symm
  · have hW : W = z.num ^ 2 := by rw [hden1] at hmul; simpa using hmul.symm
    rw [hW, Polynomial.natDegree_pow]

private lemma natDegree_add_le_max (p q : ℚ[X]) :
    (p + q).natDegree ≤ max p.natDegree q.natDegree :=
  Polynomial.natDegree_add_le p q

private lemma natDegree_sub_le_max (p q : ℚ[X]) :
    (p - q).natDegree ≤ max p.natDegree q.natDegree :=
  Polynomial.natDegree_sub_le p q

private lemma natDegree_mul_le' (p q : ℚ[X]) :
    (p * q).natDegree ≤ p.natDegree + q.natDegree :=
  Polynomial.natDegree_mul_le

private lemma eq_of_genericCurve (P : Model) {x y : RatFunc ℚ}
    (h : (genericCurve P).Nonsingular x y) :
    y ^ 2 = x ^ 3 + algebraMap ℚ[X] (RatFunc ℚ) (P.1.map (Int.castRingHom ℚ)) * x +
      algebraMap ℚ[X] (RatFunc ℚ) (P.2.map (Int.castRingHom ℚ)) := by
  have heq : (genericCurve P).Equation x y := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [genericCurve, zero_mul, add_zero] at heq
  exact heq

open Classical in
private lemma add_x_formula (P : Model) {x y x₀ y₀ : RatFunc ℚ}
    (hp : (genericCurve P).Nonsingular x y)
    (hq : (genericCurve P).Nonsingular x₀ y₀)
    (hx : x ≠ x₀) :
    (genericCurve P).addX x x₀ ((genericCurve P).slope x x₀ y y₀) =
      (x₀ * x ^ 2 + x₀ ^ 2 * x +
        algebraMap ℚ[X] (RatFunc ℚ) (P.1.map (Int.castRingHom ℚ)) * (x + x₀) +
        2 * algebraMap ℚ[X] (RatFunc ℚ) (P.2.map (Int.castRingHom ℚ)) - 2 * y * y₀) /
        (x - x₀) ^ 2 := by
  have hpy := eq_of_genericCurve P hp
  have hqy := eq_of_genericCurve P hq
  have hslope : (genericCurve P).slope x x₀ y y₀ = (y - y₀) / (x - x₀) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  have haddX : (genericCurve P).addX x x₀ ((y - y₀) / (x - x₀)) =
      ((y - y₀) / (x - x₀)) ^ 2 - x - x₀ := by
    simp [WeierstrassCurve.Affine.addX, genericCurve]
  rw [hslope, haddX]
  have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  field_simp [hne]
  linear_combination hpy + hqy

end OMA.P_arxiv_2009_08622_R1_H1_R1_H3

open Classical in
theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1.H3 := by
  intro P _ q
  let q' : (genericCurve P).Point := -q
  let A : ℚ[X] := P.1.map (Int.castRingHom ℚ)
  let B : ℚ[X] := P.2.map (Int.castRingHom ℚ)
  cases hq' : q' with
  | zero =>
    refine ⟨0, fun p => ?_⟩
    have hsub : p - q = p := by
      rw [sub_eq_add_neg]
      change p + q' = p
      rw [hq']
      exact add_zero p
    rw [hsub]
    omega
  | some x₀ y₀ hns0 =>
    let d : ℚ[X] := x₀.denom * y₀.denom
    let u₀ : ℚ[X] := x₀.num * y₀.denom
    let r₀ : ℚ[X] := y₀.num * x₀.denom
    have hd_ne : d ≠ 0 := mul_ne_zero (RatFunc.denom_ne_zero x₀) (RatFunc.denom_ne_zero y₀)
    have hd_ne' : algebraMap ℚ[X] (RatFunc ℚ) d ≠ 0 :=
      (map_ne_zero_iff (algebraMap ℚ[X] (RatFunc ℚ)) (RatFunc.algebraMap_injective ℚ)).mpr hd_ne
    have hx₀_eq : x₀ = algebraMap ℚ[X] (RatFunc ℚ) u₀ / algebraMap ℚ[X] (RatFunc ℚ) d := by
      have h1 := (RatFunc.num_div_denom x₀).symm
      have hy0' : algebraMap ℚ[X] (RatFunc ℚ) y₀.denom ≠ 0 :=
        (map_ne_zero_iff (algebraMap ℚ[X] (RatFunc ℚ)) (RatFunc.algebraMap_injective ℚ)).mpr
          (RatFunc.denom_ne_zero y₀)
      rw [h1]
      simp only [u₀, d, map_mul]
      field_simp [hy0']
    have hy₀_eq : y₀ = algebraMap ℚ[X] (RatFunc ℚ) r₀ / algebraMap ℚ[X] (RatFunc ℚ) d := by
      have h1 := (RatFunc.num_div_denom y₀).symm
      have hx0' : algebraMap ℚ[X] (RatFunc ℚ) x₀.denom ≠ 0 :=
        (map_ne_zero_iff (algebraMap ℚ[X] (RatFunc ℚ)) (RatFunc.algebraMap_injective ℚ)).mpr
          (RatFunc.denom_ne_zero x₀)
      rw [h1]
      simp only [r₀, d, map_mul]
      field_simp [hx0']
    let c₀ : ℕ := max (OMA.P_arxiv_2009_08622_R1_H1_R1_H3.ptHeight (WeierstrassCurve.Affine.Point.some x₀ y₀ hns0))
      (OMA.P_arxiv_2009_08622_R1_H1_R1_H3.ptHeight
        (WeierstrassCurve.Affine.Point.some x₀ y₀ hns0 + WeierstrassCurve.Affine.Point.some x₀ y₀ hns0))
    let c₁ : ℕ := 2 * (d.natDegree + u₀.natDegree + r₀.natDegree + A.natDegree + B.natDegree) + 2
    refine ⟨max c₀ c₁, fun p => ?_⟩
    have hsub : p - q = p + WeierstrassCurve.Affine.Point.some x₀ y₀ hns0 := by
      rw [sub_eq_add_neg]
      change p + q' = _
      rw [hq']
    rw [hsub]
    change OMA.P_arxiv_2009_08622_R1_H1_R1_H3.ptHeight (p + _) ≤
      2 * OMA.P_arxiv_2009_08622_R1_H1_R1_H3.ptHeight p + max c₀ c₁
    cases p with
    | zero =>
      have hz : WeierstrassCurve.Affine.Point.zero + WeierstrassCurve.Affine.Point.some x₀ y₀ hns0 = WeierstrassCurve.Affine.Point.some x₀ y₀ hns0 := zero_add _
      rw [hz]
      have : OMA.P_arxiv_2009_08622_R1_H1_R1_H3.ptHeight
          (WeierstrassCurve.Affine.Point.some x₀ y₀ hns0) ≤ c₀ := le_max_left _ _
      omega
    | some x y hns =>
      by_cases hx : x = x₀
      · have hy2 : y ^ 2 = y₀ ^ 2 := by
          rw [OMA.P_arxiv_2009_08622_R1_H1_R1_H3.eq_of_genericCurve P hns,
              OMA.P_arxiv_2009_08622_R1_H1_R1_H3.eq_of_genericCurve P hns0, hx]
        have hy_cases : y = y₀ ∨ y = -y₀ := sq_eq_sq_iff_eq_or_eq_neg.mp hy2
        rcases hy_cases with rfl | hy_neg
        · subst hx
          have : OMA.P_arxiv_2009_08622_R1_H1_R1_H3.ptHeight
              (WeierstrassCurve.Affine.Point.some x y hns +
               WeierstrassCurve.Affine.Point.some x y hns0) ≤ c₀ := by
            have hpt : WeierstrassCurve.Affine.Point.some x y hns =
                WeierstrassCurve.Affine.Point.some x y hns0 := rfl
            rw [hpt]
            exact le_max_right _ _
          omega
        · have hneg : WeierstrassCurve.Affine.Point.some x y hns =
              -(WeierstrassCurve.Affine.Point.some x₀ y₀ hns0) := by
            rw [WeierstrassCurve.Affine.Point.neg_some]
            simp [hx, hy_neg, genericCurve]
          rw [hneg, neg_add_cancel]
          exact Nat.zero_le _
      · have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := hns) (h₂ := hns0) hx
        rw [hadd]
        simp only [OMA.P_arxiv_2009_08622_R1_H1_R1_H3.ptHeight]
        let u : ℚ[X] := x.num
        let v : ℚ[X] := x.denom
        let H : ℕ := max u.natDegree v.natDegree
        have huH : u.natDegree ≤ H := le_max_left _ _
        have hvH : v.natDegree ≤ H := le_max_right _ _
        have hv_ne : v ≠ 0 := RatFunc.denom_ne_zero x
        have hv_ne' : algebraMap ℚ[X] (RatFunc ℚ) v ≠ 0 :=
          (map_ne_zero_iff (algebraMap ℚ[X] (RatFunc ℚ)) (RatFunc.algebraMap_injective ℚ)).mpr hv_ne
        have hx_eq : x = algebraMap ℚ[X] (RatFunc ℚ) u / algebraMap ℚ[X] (RatFunc ℚ) v :=
          (RatFunc.num_div_denom x).symm
        let W : ℚ[X] := u ^ 3 * v + A * u * v ^ 3 + B * v ^ 4
        have hvy2 : (algebraMap ℚ[X] (RatFunc ℚ) (v ^ 2) * y) ^ 2 =
            algebraMap ℚ[X] (RatFunc ℚ) W := by
          have hy2 := OMA.P_arxiv_2009_08622_R1_H1_R1_H3.eq_of_genericCurve P hns
          rw [mul_pow, hy2, hx_eq]
          simp only [W, map_add, map_mul, map_pow]
          field_simp [hv_ne']
          ring
        obtain ⟨w, hw_eq, hw_deg⟩ :=
          OMA.P_arxiv_2009_08622_R1_H1_R1_H3.exists_poly_of_sq_eq _ W hvy2
        have hW_deg : W.natDegree ≤ 4 * H + max A.natDegree B.natDegree := by
          have h1 : (u ^ 3 * v).natDegree ≤ 4 * H := by
            calc (u ^ 3 * v).natDegree ≤ (u ^ 3).natDegree + v.natDegree := Polynomial.natDegree_mul_le
              _ ≤ 3 * u.natDegree + v.natDegree := by grw [Polynomial.natDegree_pow_le]
              _ ≤ 4 * H := by omega
          have h2 : (A * u * v ^ 3).natDegree ≤ 4 * H + A.natDegree := by
            calc (A * u * v ^ 3).natDegree ≤ (A * u).natDegree + (v ^ 3).natDegree := Polynomial.natDegree_mul_le
              _ ≤ A.natDegree + u.natDegree + 3 * v.natDegree := by
                grw [Polynomial.natDegree_mul_le, Polynomial.natDegree_pow_le]
              _ ≤ 4 * H + A.natDegree := by omega
          have h3 : (B * v ^ 4).natDegree ≤ 4 * H + B.natDegree := by
            calc (B * v ^ 4).natDegree ≤ B.natDegree + (v ^ 4).natDegree := Polynomial.natDegree_mul_le
              _ ≤ B.natDegree + 4 * v.natDegree := by grw [Polynomial.natDegree_pow_le]
              _ ≤ 4 * H + B.natDegree := by omega
          have h12 : (u ^ 3 * v + A * u * v ^ 3).natDegree ≤ 4 * H + max A.natDegree B.natDegree :=
            le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) (by omega))
          exact le_trans (Polynomial.natDegree_add_le _ _) (max_le h12 (by omega))
        have hw_le : w.natDegree ≤ 2 * H + max A.natDegree B.natDegree := by omega
        let N : ℚ[X] := d * u₀ * u ^ 2 + u₀ ^ 2 * u * v + d ^ 2 * A * u * v +
          d * u₀ * A * v ^ 2 + 2 * d ^ 2 * B * v ^ 2 - 2 * d * r₀ * w
        let D : ℚ[X] := (d * u - u₀ * v) ^ 2
        have hD_ne : D ≠ 0 := by
          intro hD0
          have hdu : d * u - u₀ * v = 0 := eq_zero_of_pow_eq_zero hD0
          have hdu' : d * u = u₀ * v := sub_eq_zero.mp hdu
          apply hx
          rw [hx_eq, hx₀_eq, div_eq_div_iff hv_ne' hd_ne']
          have := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hdu'
          simp only [map_mul] at this
          rw [mul_comm]
          exact this
        have hX_eq : (genericCurve P).addX x x₀ ((genericCurve P).slope x x₀ y y₀) =
            algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) D := by
          rw [OMA.P_arxiv_2009_08622_R1_H1_R1_H3.add_x_formula P hns hns0 hx]
          have hx_sub_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
          have hD_ne' : algebraMap ℚ[X] (RatFunc ℚ) D ≠ 0 :=
            (map_ne_zero_iff (algebraMap ℚ[X] (RatFunc ℚ)) (RatFunc.algebraMap_injective ℚ)).mpr hD_ne
          rw [div_eq_div_iff (pow_ne_zero 2 hx_sub_ne) hD_ne']
          rw [hx_eq, hx₀_eq, hy₀_eq]
          have hw' : algebraMap ℚ[X] (RatFunc ℚ) w = algebraMap ℚ[X] (RatFunc ℚ) v ^ 2 * y := by
            simpa [map_pow] using hw_eq.symm
          simp only [N, D, map_sub, map_add, map_mul, map_pow, map_ofNat, hw']
          field_simp [hv_ne', hd_ne']
          ring
        have hN_deg : N.natDegree ≤ 2 * H + c₁ := by
          have ht1 : (d * u₀ * u ^ 2).natDegree ≤ 2 * H + c₁ := by
            calc (d * u₀ * u ^ 2).natDegree ≤ (d * u₀).natDegree + (u ^ 2).natDegree := Polynomial.natDegree_mul_le
              _ ≤ d.natDegree + u₀.natDegree + 2 * u.natDegree := by
                grw [Polynomial.natDegree_mul_le, Polynomial.natDegree_pow_le]
              _ ≤ 2 * H + c₁ := by omega
          have ht2 : (u₀ ^ 2 * u * v).natDegree ≤ 2 * H + c₁ := by
            calc (u₀ ^ 2 * u * v).natDegree ≤ (u₀ ^ 2 * u).natDegree + v.natDegree := Polynomial.natDegree_mul_le
              _ ≤ (u₀ ^ 2).natDegree + u.natDegree + v.natDegree := by grw [Polynomial.natDegree_mul_le]
              _ ≤ 2 * u₀.natDegree + u.natDegree + v.natDegree := by grw [Polynomial.natDegree_pow_le]
              _ ≤ 2 * H + c₁ := by omega
          have ht3 : (d ^ 2 * A * u * v).natDegree ≤ 2 * H + c₁ := by
            calc (d ^ 2 * A * u * v).natDegree ≤ (d ^ 2 * A * u).natDegree + v.natDegree := Polynomial.natDegree_mul_le
              _ ≤ (d ^ 2 * A).natDegree + u.natDegree + v.natDegree := by grw [Polynomial.natDegree_mul_le]
              _ ≤ (d ^ 2).natDegree + A.natDegree + u.natDegree + v.natDegree := by grw [Polynomial.natDegree_mul_le]
              _ ≤ 2 * d.natDegree + A.natDegree + u.natDegree + v.natDegree := by grw [Polynomial.natDegree_pow_le]
              _ ≤ 2 * H + c₁ := by omega
          have ht4 : (d * u₀ * A * v ^ 2).natDegree ≤ 2 * H + c₁ := by
            calc (d * u₀ * A * v ^ 2).natDegree ≤ (d * u₀ * A).natDegree + (v ^ 2).natDegree := Polynomial.natDegree_mul_le
              _ ≤ (d * u₀).natDegree + A.natDegree + 2 * v.natDegree := by
                grw [Polynomial.natDegree_mul_le, Polynomial.natDegree_pow_le]
              _ ≤ d.natDegree + u₀.natDegree + A.natDegree + 2 * v.natDegree := by grw [Polynomial.natDegree_mul_le]
              _ ≤ 2 * H + c₁ := by omega
          have ht5 : (2 * d ^ 2 * B * v ^ 2).natDegree ≤ 2 * H + c₁ := by
            calc (2 * d ^ 2 * B * v ^ 2).natDegree ≤ (2 * d ^ 2 * B).natDegree + (v ^ 2).natDegree := Polynomial.natDegree_mul_le
              _ ≤ (2 * d ^ 2).natDegree + B.natDegree + 2 * v.natDegree := by
                grw [Polynomial.natDegree_mul_le, Polynomial.natDegree_pow_le]
              _ ≤ (2 : ℚ[X]).natDegree + (d ^ 2).natDegree + B.natDegree + 2 * v.natDegree := by
                grw [Polynomial.natDegree_mul_le]
              _ ≤ 0 + 2 * d.natDegree + B.natDegree + 2 * v.natDegree := by
                simp only [Polynomial.natDegree_ofNat]
                grw [Polynomial.natDegree_pow_le]
              _ ≤ 2 * H + c₁ := by omega
          have ht6 : (2 * d * r₀ * w).natDegree ≤ 2 * H + c₁ := by
            calc (2 * d * r₀ * w).natDegree ≤ (2 * d * r₀).natDegree + w.natDegree := Polynomial.natDegree_mul_le
              _ ≤ (2 * d).natDegree + r₀.natDegree + w.natDegree := by grw [Polynomial.natDegree_mul_le]
              _ ≤ (2 : ℚ[X]).natDegree + d.natDegree + r₀.natDegree + w.natDegree := by grw [Polynomial.natDegree_mul_le]
              _ ≤ 0 + d.natDegree + r₀.natDegree + (2 * H + max A.natDegree B.natDegree) := by
                simp only [Polynomial.natDegree_ofNat]; omega
              _ ≤ 2 * H + c₁ := by omega
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ht6)
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ht5)
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ht4)
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ht3)
          exact le_trans (Polynomial.natDegree_add_le _ _) (max_le ht1 ht2)
        have hD_deg : D.natDegree ≤ 2 * H + c₁ := by
          have h1 : (d * u).natDegree ≤ H + d.natDegree := by
            calc (d * u).natDegree ≤ d.natDegree + u.natDegree := Polynomial.natDegree_mul_le
              _ ≤ H + d.natDegree := by omega
          have h2 : (u₀ * v).natDegree ≤ H + u₀.natDegree := by
            calc (u₀ * v).natDegree ≤ u₀.natDegree + v.natDegree := Polynomial.natDegree_mul_le
              _ ≤ H + u₀.natDegree := by omega
          have hsub_deg : (d * u - u₀ * v).natDegree ≤ H + d.natDegree + u₀.natDegree :=
            le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by omega) (by omega))
          calc D.natDegree ≤ 2 * (d * u - u₀ * v).natDegree := Polynomial.natDegree_pow_le
            _ ≤ 2 * H + c₁ := by omega
        have hle := OMA.P_arxiv_2009_08622_R1_H1_R1_H3.height_le_of_eq_div _ N D hD_ne hX_eq
        have hc : 2 * H + c₁ ≤ 2 * H + max c₀ c₁ := Nat.add_le_add_left (le_max_right c₀ c₁) (2 * H)
        exact le_trans hle (max_le (le_trans hN_deg hc) (le_trans hD_deg hc))
