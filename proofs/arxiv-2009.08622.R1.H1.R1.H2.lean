import OMAReductions.R_arxiv_2009_08622_R1_H1_R1

-- Step arxiv-2009.08622.R1.H1.R1.H2: hypothesis H2 of reduction arxiv-2009.08622.R1.H1.R1
-- Credit: @chrisneeley

open Polynomial OMA.S_arxiv_2009_08622

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H2

private noncomputable def ptHeight {P : Model} (p : (genericCurve P).Point) : ℕ :=
  WeierstrassCurve.Affine.Point.rec (motive := fun _ => ℕ) 0
    (fun x _ _ => max x.num.natDegree x.denom.natDegree) p

private lemma eq_of_genericCurve (P : Model) {x y : RatFunc ℚ}
    (h : (genericCurve P).Nonsingular x y) :
    y ^ 2 = x ^ 3 + algebraMap ℚ[X] (RatFunc ℚ) (P.1.map (Int.castRingHom ℚ)) * x +
      algebraMap ℚ[X] (RatFunc ℚ) (P.2.map (Int.castRingHom ℚ)) := by
  have heq : (genericCurve P).Equation x y := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [genericCurve, zero_mul, add_zero] at heq
  exact heq

private lemma delta_ne_zero (P : Model) (hΔ : (genericCurve P).Δ ≠ 0) :
    let A : ℚ[X] := P.1.map (Int.castRingHom ℚ)
    let B : ℚ[X] := P.2.map (Int.castRingHom ℚ)
    16 * A ^ 3 + 108 * B ^ 2 ≠ 0 := by
  intro A B h0
  apply hΔ
  have h1 : (genericCurve P).Δ =
      algebraMap ℚ[X] (RatFunc ℚ) (-4 * (16 * A ^ 3 + 108 * B ^ 2)) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, genericCurve, map_mul, map_add,
      map_pow, map_neg, map_ofNat]
    ring
  rw [h1, h0, mul_zero, map_zero]

open Classical in
private lemma dbl_x_formula (P : Model) {x y : RatFunc ℚ}
    (hp : (genericCurve P).Nonsingular x y) (hy : y ≠ 0) :
    let a₄ := algebraMap ℚ[X] (RatFunc ℚ) (P.1.map (Int.castRingHom ℚ))
    let a₆ := algebraMap ℚ[X] (RatFunc ℚ) (P.2.map (Int.castRingHom ℚ))
    (genericCurve P).addX x x ((genericCurve P).slope x x y y) =
      (x ^ 4 - 2 * a₄ * x ^ 2 - 8 * a₆ * x + a₄ ^ 2) /
        (4 * x ^ 3 + 4 * a₄ * x + 4 * a₆) := by
  intro a₄ a₆
  have hpy := eq_of_genericCurve P hp
  have hy_ne_neg : y ≠ (genericCurve P).negY x y := by
    simp only [WeierstrassCurve.Affine.negY, genericCurve, zero_mul, sub_zero]
    intro h
    apply hy
    have h2 : (2 : RatFunc ℚ) * y = 0 := by linear_combination h
    have h2ne : (2 : RatFunc ℚ) ≠ 0 := two_ne_zero
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  have hslope : (genericCurve P).slope x x y y = (3 * x ^ 2 + a₄) / (2 * y) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg]
    simp only [WeierstrassCurve.Affine.negY, genericCurve, zero_mul, add_zero, sub_zero, mul_zero]
    ring
  have haddX : (genericCurve P).addX x x ((3 * x ^ 2 + a₄) / (2 * y)) =
      ((3 * x ^ 2 + a₄) / (2 * y)) ^ 2 - x - x := by
    simp [WeierstrassCurve.Affine.addX, genericCurve]
  rw [hslope, haddX]
  have h2y : (2 : RatFunc ℚ) * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have h4 : 4 * x ^ 3 + 4 * a₄ * x + 4 * a₆ = 4 * y ^ 2 := by linear_combination -4 * hpy
  rw [h4]
  field_simp [h2y]
  linear_combination -32 * x * hpy

private lemma sylvester_u (A B u v : ℚ[X]) :
    let F := u ^ 4 - 2 * A * u ^ 2 * v ^ 2 - 8 * B * u * v ^ 3 + A ^ 2 * v ^ 4
    let G := 4 * u ^ 3 * v + 4 * A * u * v ^ 3 + 4 * B * v ^ 4
    let P₁ := (16 * A ^ 3 + 108 * B ^ 2) * u ^ 3 - 4 * A ^ 2 * B * u ^ 2 * v +
      (12 * A ^ 4 + 88 * A * B ^ 2) * u * v ^ 2 + (12 * A ^ 3 * B + 96 * B ^ 3) * v ^ 3
    let Q₁ := A ^ 2 * B * u ^ 3 + (5 * A ^ 4 + 32 * A * B ^ 2) * u ^ 2 * v +
      (26 * A ^ 3 * B + 192 * B ^ 3) * u * v ^ 2 + (-3 * A ^ 5 - 24 * A ^ 2 * B ^ 2) * v ^ 3
    P₁ * F + Q₁ * G = (16 * A ^ 3 + 108 * B ^ 2) * u ^ 7 := by
  intro F G P₁ Q₁
  dsimp only [F, G, P₁, Q₁]
  ring

private lemma sylvester_v (A B u v : ℚ[X]) :
    let F := u ^ 4 - 2 * A * u ^ 2 * v ^ 2 - 8 * B * u * v ^ 3 + A ^ 2 * v ^ 4
    let G := 4 * u ^ 3 * v + 4 * A * u * v ^ 3 + 4 * B * v ^ 4
    let P₂ := 12 * u ^ 2 * v + 16 * A * v ^ 3
    let Q₂ := -3 * u ^ 3 + 5 * A * u * v ^ 2 + 27 * B * v ^ 3
    P₂ * F + Q₂ * G = (16 * A ^ 3 + 108 * B ^ 2) * v ^ 7 := by
  intro F G P₂ Q₂
  dsimp only [F, G, P₂, Q₂]
  ring



end OMA.P_arxiv_2009_08622_R1_H1_R1_H2

open Classical in
theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1.H2 := by
  intro P hΔ
  let A : ℚ[X] := P.1.map (Int.castRingHom ℚ)
  let B : ℚ[X] := P.2.map (Int.castRingHom ℚ)
  let Δ₁ : ℚ[X] := 16 * A ^ 3 + 108 * B ^ 2
  have hΔ₁ : Δ₁ ≠ 0 := OMA.P_arxiv_2009_08622_R1_H1_R1_H2.delta_ne_zero P hΔ
  let M : ℕ := max A.natDegree B.natDegree
  have hAM : A.natDegree ≤ M := le_max_left _ _
  have hBM : B.natDegree ≤ M := le_max_right _ _
  refine ⟨5 * M + Δ₁.natDegree, fun r => ?_⟩
  change 4 * OMA.P_arxiv_2009_08622_R1_H1_R1_H2.ptHeight r ≤
    OMA.P_arxiv_2009_08622_R1_H1_R1_H2.ptHeight (2 • r) + (5 * M + Δ₁.natDegree)
  cases r with
  | zero =>
    simp [OMA.P_arxiv_2009_08622_R1_H1_R1_H2.ptHeight]
  | some x y hns =>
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
    have hcop_uv : IsCoprime u v := RatFunc.isCoprime_num_denom x
    by_cases hy : y = 0
    · -- 2-torsion case: y = 0, so u^3 + A u v^2 + B v^3 = 0
      have heq0 : u ^ 3 + A * u * v ^ 2 + B * v ^ 3 = 0 := by
        have hpy := OMA.P_arxiv_2009_08622_R1_H1_R1_H2.eq_of_genericCurve P hns
        rw [hy, zero_pow two_ne_zero, hx_eq] at hpy
        have h1 : algebraMap ℚ[X] (RatFunc ℚ) (u ^ 3 + A * u * v ^ 2 + B * v ^ 3) = 0 := by
          simp only [map_add, map_mul, map_pow]
          field_simp [hv_ne'] at hpy
          linear_combination -hpy
        exact RatFunc.algebraMap_injective ℚ (by simpa using h1)
      have hv_dvd : v ∣ u ^ 3 := ⟨-(A * u * v + B * v ^ 2), by linear_combination heq0⟩
      have hv_unit : IsUnit v := by
        have hcop_v : IsCoprime v (u ^ 3) := hcop_uv.symm.pow_right
        have : v ∣ 1 := hcop_v.dvd_of_dvd_mul_left (by simpa using hv_dvd)
        exact isUnit_of_dvd_one this
      have hv_deg : v.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hv_unit
      have hu_deg : u.natDegree ≤ M := by
        by_cases hu0 : u = 0
        · simp [hu0]
        · have hu3 : u ^ 3 = -(A * u * v ^ 2 + B * v ^ 3) := by linear_combination heq0
          have hdeg3 : (u ^ 3).natDegree = 3 * u.natDegree := Polynomial.natDegree_pow u 3
          have hdegR : (-(A * u * v ^ 2 + B * v ^ 3)).natDegree ≤ max (M + u.natDegree) M := by
            rw [Polynomial.natDegree_neg]
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
            · calc (A * u * v ^ 2).natDegree ≤ (A * u).natDegree + (v ^ 2).natDegree := Polynomial.natDegree_mul_le
                _ ≤ A.natDegree + u.natDegree + 2 * v.natDegree := by
                  grw [Polynomial.natDegree_mul_le, Polynomial.natDegree_pow_le]
                _ ≤ M + u.natDegree := by omega
                _ ≤ max (M + u.natDegree) M := le_max_left _ _
            · calc (B * v ^ 3).natDegree ≤ B.natDegree + (v ^ 3).natDegree := Polynomial.natDegree_mul_le
                _ ≤ B.natDegree + 3 * v.natDegree := by grw [Polynomial.natDegree_pow_le]
                _ ≤ M := by omega
                _ ≤ max (M + u.natDegree) M := le_max_right _ _
          rw [hu3] at hdeg3
          omega
      change 4 * H ≤ _
      omega
    · -- Non-2-torsion case: y ≠ 0
      have hy_ne_neg : y ≠ (genericCurve P).negY x y := by
        simp only [WeierstrassCurve.Affine.negY, genericCurve, zero_mul, sub_zero]
        intro h
        apply hy
        have h2 : (2 : RatFunc ℚ) * y = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      have h2r : 2 • WeierstrassCurve.Affine.Point.some x y hns =
          WeierstrassCurve.Affine.Point.some x y hns + WeierstrassCurve.Affine.Point.some x y hns :=
        two_nsmul _
      rw [h2r, WeierstrassCurve.Affine.Point.add_of_Y_ne (h₁ := hns) (h₂ := hns) hy_ne_neg]
      simp only [OMA.P_arxiv_2009_08622_R1_H1_R1_H2.ptHeight]
      let x₂ : RatFunc ℚ := (genericCurve P).addX x x ((genericCurve P).slope x x y y)
      let F : ℚ[X] := u ^ 4 - 2 * A * u ^ 2 * v ^ 2 - 8 * B * u * v ^ 3 + A ^ 2 * v ^ 4
      let G : ℚ[X] := 4 * u ^ 3 * v + 4 * A * u * v ^ 3 + 4 * B * v ^ 4
      have hG_eq_y : algebraMap ℚ[X] (RatFunc ℚ) G = 4 * algebraMap ℚ[X] (RatFunc ℚ) v ^ 4 * y ^ 2 := by
        have hpy := OMA.P_arxiv_2009_08622_R1_H1_R1_H2.eq_of_genericCurve P hns
        rw [hpy, hx_eq]
        simp only [G, map_add, map_mul, map_pow, map_ofNat]
        field_simp [hv_ne']
        ring
      have hG_ne' : algebraMap ℚ[X] (RatFunc ℚ) G ≠ 0 := by
        rw [hG_eq_y]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hv_ne')) (pow_ne_zero 2 hy)
      have hG_ne : G ≠ 0 := fun h => hG_ne' (by simp [h])
      have hx₂_eq : x₂ = algebraMap ℚ[X] (RatFunc ℚ) F / algebraMap ℚ[X] (RatFunc ℚ) G := by
        change (genericCurve P).addX x x ((genericCurve P).slope x x y y) = _
        rw [OMA.P_arxiv_2009_08622_R1_H1_R1_H2.dbl_x_formula P hns hy]
        have hden : 4 * x ^ 3 + 4 * algebraMap ℚ[X] (RatFunc ℚ) A * x +
            4 * algebraMap ℚ[X] (RatFunc ℚ) B ≠ 0 := by
          have hpy := OMA.P_arxiv_2009_08622_R1_H1_R1_H2.eq_of_genericCurve P hns
          have h4 : 4 * x ^ 3 + 4 * algebraMap ℚ[X] (RatFunc ℚ) A * x +
              4 * algebraMap ℚ[X] (RatFunc ℚ) B = 4 * y ^ 2 := by linear_combination -4 * hpy
          rw [h4]
          exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
        rw [div_eq_div_iff hden hG_ne', hx_eq]
        simp only [F, G, map_sub, map_add, map_mul, map_pow, map_ofNat]
        field_simp [hv_ne']
        ring
      -- Factor F = x₂.num * k and G = x₂.denom * k
      have hd2_ne : x₂.denom ≠ 0 := RatFunc.denom_ne_zero x₂
      have hd2_ne' : algebraMap ℚ[X] (RatFunc ℚ) x₂.denom ≠ 0 :=
        (map_ne_zero_iff (algebraMap ℚ[X] (RatFunc ℚ)) (RatFunc.algebraMap_injective ℚ)).mpr hd2_ne
      have hmul : x₂.num * G = F * x₂.denom := by
        have h1 := (RatFunc.num_div_denom x₂).trans hx₂_eq
        rw [div_eq_div_iff hd2_ne' hG_ne'] at h1
        exact RatFunc.algebraMap_injective ℚ (by simpa [map_mul] using h1)
      have hcop2 : IsCoprime x₂.num x₂.denom := RatFunc.isCoprime_num_denom x₂
      have hden_dvd_G : x₂.denom ∣ G :=
        hcop2.symm.dvd_of_dvd_mul_left ⟨F, by rw [hmul, mul_comm]⟩
      obtain ⟨k, hkG⟩ := hden_dvd_G
      have hkF : F = x₂.num * k := by
        have h1 : x₂.num * (x₂.denom * k) = F * x₂.denom := by rw [← hkG, hmul]
        have h2 : (x₂.num * k) * x₂.denom = F * x₂.denom := by linear_combination h1
        exact (mul_right_cancel₀ hd2_ne h2).symm
      -- k divides Δ₁ * u^7 and Δ₁ * v^7, hence k ∣ Δ₁
      let P₁ : ℚ[X] := (16 * A ^ 3 + 108 * B ^ 2) * u ^ 3 - 4 * A ^ 2 * B * u ^ 2 * v +
        (12 * A ^ 4 + 88 * A * B ^ 2) * u * v ^ 2 + (12 * A ^ 3 * B + 96 * B ^ 3) * v ^ 3
      let Q₁ : ℚ[X] := A ^ 2 * B * u ^ 3 + (5 * A ^ 4 + 32 * A * B ^ 2) * u ^ 2 * v +
        (26 * A ^ 3 * B + 192 * B ^ 3) * u * v ^ 2 + (-3 * A ^ 5 - 24 * A ^ 2 * B ^ 2) * v ^ 3
      let P₂ : ℚ[X] := 12 * u ^ 2 * v + 16 * A * v ^ 3
      let Q₂ : ℚ[X] := -3 * u ^ 3 + 5 * A * u * v ^ 2 + 27 * B * v ^ 3
      have hsu : P₁ * F + Q₁ * G = Δ₁ * u ^ 7 :=
        OMA.P_arxiv_2009_08622_R1_H1_R1_H2.sylvester_u A B u v
      have hsv : P₂ * F + Q₂ * G = Δ₁ * v ^ 7 :=
        OMA.P_arxiv_2009_08622_R1_H1_R1_H2.sylvester_v A B u v
      have hk_dvd_u : k ∣ Δ₁ * u ^ 7 := by
        rw [← hsu, hkF, hkG]
        exact dvd_add ⟨P₁ * x₂.num, by ring⟩ ⟨Q₁ * x₂.denom, by ring⟩
      have hk_dvd_v : k ∣ Δ₁ * v ^ 7 := by
        rw [← hsv, hkF, hkG]
        exact dvd_add ⟨P₂ * x₂.num, by ring⟩ ⟨Q₂ * x₂.denom, by ring⟩
      have hk_dvd_Δ₁ : k ∣ Δ₁ := by
        have hcop7 : IsCoprime (u ^ 7) (v ^ 7) := (hcop_uv.pow_left).pow_right
        obtain ⟨s, t, hst⟩ := hcop7
        have hcomb : Δ₁ = s * (Δ₁ * u ^ 7) + t * (Δ₁ * v ^ 7) := by
          linear_combination Δ₁ * hst.symm
        rw [hcomb]
        exact dvd_add (dvd_mul_of_dvd_right hk_dvd_u s) (dvd_mul_of_dvd_right hk_dvd_v t)
      have hk_deg : k.natDegree ≤ Δ₁.natDegree := Polynomial.natDegree_le_of_dvd hk_dvd_Δ₁ hΔ₁
      -- Degree bounds on P₁, Q₁, P₂, Q₂ (all ≤ 3 * H + 5 * M)
      have hdeg_mono : ∀ (c : ℚ[X]) (a b : ℕ), c.natDegree ≤ 5 * M → a + b = 3 →
          (c * u ^ a * v ^ b).natDegree ≤ 3 * H + 5 * M := by
        intro c a b hc hab
        have hm1 : (c * u ^ a * v ^ b).natDegree ≤ (c * u ^ a).natDegree + (v ^ b).natDegree := Polynomial.natDegree_mul_le
        have hm2 : (c * u ^ a).natDegree ≤ c.natDegree + (u ^ a).natDegree := Polynomial.natDegree_mul_le
        have hm3 : (u ^ a).natDegree ≤ a * u.natDegree := Polynomial.natDegree_pow_le
        have hm4 : (v ^ b).natDegree ≤ b * v.natDegree := Polynomial.natDegree_pow_le
        have h1 : a * u.natDegree ≤ a * H := Nat.mul_le_mul_left a huH
        have h2 : b * v.natDegree ≤ b * H := Nat.mul_le_mul_left b hvH
        have h3 : a * H + b * H = 3 * H := by rw [← add_mul, hab]
        omega
      have hP₁_deg : P₁.natDegree ≤ 3 * H + 5 * M := by
        have hc0 : (16 * A ^ 3 + 108 * B ^ 2).natDegree ≤ 5 * M := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · calc (16 * A ^ 3).natDegree ≤ (16 : ℚ[X]).natDegree + (A ^ 3).natDegree := Polynomial.natDegree_mul_le
              _ ≤ 0 + 3 * A.natDegree := by simp only [Polynomial.natDegree_ofNat]; grw [Polynomial.natDegree_pow_le]
              _ ≤ 5 * M := by omega
          · calc (108 * B ^ 2).natDegree ≤ (108 : ℚ[X]).natDegree + (B ^ 2).natDegree := Polynomial.natDegree_mul_le
              _ ≤ 0 + 2 * B.natDegree := by simp only [Polynomial.natDegree_ofNat]; grw [Polynomial.natDegree_pow_le]
              _ ≤ 5 * M := by omega
        have hc1 : (4 * A ^ 2 * B).natDegree ≤ 5 * M := by
          calc (4 * A ^ 2 * B).natDegree ≤ (4 * A ^ 2).natDegree + B.natDegree := Polynomial.natDegree_mul_le
            _ ≤ (4 : ℚ[X]).natDegree + (A ^ 2).natDegree + B.natDegree := by grw [Polynomial.natDegree_mul_le]
            _ ≤ 0 + 2 * A.natDegree + B.natDegree := by simp only [Polynomial.natDegree_ofNat]; grw [Polynomial.natDegree_pow_le]
            _ ≤ 5 * M := by omega
        have hc2 : (12 * A ^ 4 + 88 * A * B ^ 2).natDegree ≤ 5 * M := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · calc (12 * A ^ 4).natDegree ≤ (12 : ℚ[X]).natDegree + (A ^ 4).natDegree := Polynomial.natDegree_mul_le
              _ ≤ 0 + 4 * A.natDegree := by simp only [Polynomial.natDegree_ofNat]; grw [Polynomial.natDegree_pow_le]
              _ ≤ 5 * M := by omega
          · calc (88 * A * B ^ 2).natDegree ≤ (88 * A).natDegree + (B ^ 2).natDegree := Polynomial.natDegree_mul_le
              _ ≤ (88 : ℚ[X]).natDegree + A.natDegree + 2 * B.natDegree := by
                grw [Polynomial.natDegree_mul_le, Polynomial.natDegree_pow_le]
              _ ≤ 5 * M := by simp only [Polynomial.natDegree_ofNat]; omega
        have hc3 : (12 * A ^ 3 * B + 96 * B ^ 3).natDegree ≤ 5 * M := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · calc (12 * A ^ 3 * B).natDegree ≤ (12 * A ^ 3).natDegree + B.natDegree := Polynomial.natDegree_mul_le
              _ ≤ (12 : ℚ[X]).natDegree + (A ^ 3).natDegree + B.natDegree := by grw [Polynomial.natDegree_mul_le]
              _ ≤ 0 + 3 * A.natDegree + B.natDegree := by simp only [Polynomial.natDegree_ofNat]; grw [Polynomial.natDegree_pow_le]
              _ ≤ 5 * M := by omega
          · calc (96 * B ^ 3).natDegree ≤ (96 : ℚ[X]).natDegree + (B ^ 3).natDegree := Polynomial.natDegree_mul_le
              _ ≤ 0 + 3 * B.natDegree := by simp only [Polynomial.natDegree_ofNat]; grw [Polynomial.natDegree_pow_le]
              _ ≤ 5 * M := by omega
        have ht0 : ((16 * A ^ 3 + 108 * B ^ 2) * u ^ 3).natDegree ≤ 3 * H + 5 * M := by
          simpa using hdeg_mono _ 3 0 hc0 rfl
        have ht1 : (4 * A ^ 2 * B * u ^ 2 * v).natDegree ≤ 3 * H + 5 * M := by
          simpa using hdeg_mono (4 * A ^ 2 * B) 2 1 hc1 rfl
        have ht2 : ((12 * A ^ 4 + 88 * A * B ^ 2) * u * v ^ 2).natDegree ≤ 3 * H + 5 * M := by
          simpa using hdeg_mono _ 1 2 hc2 rfl
        have ht3 : ((12 * A ^ 3 * B + 96 * B ^ 3) * v ^ 3).natDegree ≤ 3 * H + 5 * M := by
          simpa using hdeg_mono _ 0 3 hc3 rfl
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ht3)
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ht2)
        exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le ht0 ht1)
      have hQ₁_deg : Q₁.natDegree ≤ 3 * H + 5 * M := by
        have hc0 : (A ^ 2 * B).natDegree ≤ 5 * M := by
          calc (A ^ 2 * B).natDegree ≤ (A ^ 2).natDegree + B.natDegree := Polynomial.natDegree_mul_le
            _ ≤ 2 * A.natDegree + B.natDegree := by grw [Polynomial.natDegree_pow_le]
            _ ≤ 5 * M := by omega
        have hc1 : (5 * A ^ 4 + 32 * A * B ^ 2).natDegree ≤ 5 * M := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · calc (5 * A ^ 4).natDegree ≤ (5 : ℚ[X]).natDegree + (A ^ 4).natDegree := Polynomial.natDegree_mul_le
              _ ≤ 0 + 4 * A.natDegree := by simp only [Polynomial.natDegree_ofNat]; grw [Polynomial.natDegree_pow_le]
              _ ≤ 5 * M := by omega
          · calc (32 * A * B ^ 2).natDegree ≤ (32 * A).natDegree + (B ^ 2).natDegree := Polynomial.natDegree_mul_le
              _ ≤ (32 : ℚ[X]).natDegree + A.natDegree + 2 * B.natDegree := by
                grw [Polynomial.natDegree_mul_le, Polynomial.natDegree_pow_le]
              _ ≤ 5 * M := by simp only [Polynomial.natDegree_ofNat]; omega
        have hc2 : (26 * A ^ 3 * B + 192 * B ^ 3).natDegree ≤ 5 * M := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · calc (26 * A ^ 3 * B).natDegree ≤ (26 * A ^ 3).natDegree + B.natDegree := Polynomial.natDegree_mul_le
              _ ≤ (26 : ℚ[X]).natDegree + (A ^ 3).natDegree + B.natDegree := by grw [Polynomial.natDegree_mul_le]
              _ ≤ 0 + 3 * A.natDegree + B.natDegree := by simp only [Polynomial.natDegree_ofNat]; grw [Polynomial.natDegree_pow_le]
              _ ≤ 5 * M := by omega
          · calc (192 * B ^ 3).natDegree ≤ (192 : ℚ[X]).natDegree + (B ^ 3).natDegree := Polynomial.natDegree_mul_le
              _ ≤ 0 + 3 * B.natDegree := by simp only [Polynomial.natDegree_ofNat]; grw [Polynomial.natDegree_pow_le]
              _ ≤ 5 * M := by omega
        have hc3 : (-3 * A ^ 5 - 24 * A ^ 2 * B ^ 2).natDegree ≤ 5 * M := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
          · calc (-3 * A ^ 5).natDegree ≤ (-3 : ℚ[X]).natDegree + (A ^ 5).natDegree := Polynomial.natDegree_mul_le
              _ ≤ 0 + 5 * A.natDegree := by
                rw [Polynomial.natDegree_neg, Polynomial.natDegree_ofNat]
                grw [Polynomial.natDegree_pow_le]
              _ ≤ 5 * M := by omega
          · calc (24 * A ^ 2 * B ^ 2).natDegree ≤ (24 * A ^ 2).natDegree + (B ^ 2).natDegree := Polynomial.natDegree_mul_le
              _ ≤ (24 : ℚ[X]).natDegree + (A ^ 2).natDegree + (B ^ 2).natDegree := by
                grw [Polynomial.natDegree_mul_le]
              _ ≤ 0 + 2 * A.natDegree + 2 * B.natDegree := by
                simp only [Polynomial.natDegree_ofNat]
                have hA2 : (A ^ 2).natDegree ≤ 2 * A.natDegree := Polynomial.natDegree_pow_le
                have hB2 : (B ^ 2).natDegree ≤ 2 * B.natDegree := Polynomial.natDegree_pow_le
                omega
              _ ≤ 5 * M := by omega
        have ht0 : (A ^ 2 * B * u ^ 3).natDegree ≤ 3 * H + 5 * M := by
          simpa using hdeg_mono (A ^ 2 * B) 3 0 hc0 rfl
        have ht1 : ((5 * A ^ 4 + 32 * A * B ^ 2) * u ^ 2 * v).natDegree ≤ 3 * H + 5 * M := by
          simpa using hdeg_mono _ 2 1 hc1 rfl
        have ht2 : ((26 * A ^ 3 * B + 192 * B ^ 3) * u * v ^ 2).natDegree ≤ 3 * H + 5 * M := by
          simpa using hdeg_mono _ 1 2 hc2 rfl
        have ht3 : ((-3 * A ^ 5 - 24 * A ^ 2 * B ^ 2) * v ^ 3).natDegree ≤ 3 * H + 5 * M := by
          simpa using hdeg_mono _ 0 3 hc3 rfl
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ht3)
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ht2)
        exact le_trans (Polynomial.natDegree_add_le _ _) (max_le ht0 ht1)
      have hP₂_deg : P₂.natDegree ≤ 3 * H + 5 * M := by
        have ht0 : (12 * u ^ 2 * v).natDegree ≤ 3 * H + 5 * M := by
          simpa using hdeg_mono 12 2 1 (by simp) rfl
        have ht1 : (16 * A * v ^ 3).natDegree ≤ 3 * H + 5 * M := by
          have hc : (16 * A).natDegree ≤ 5 * M := by
            calc (16 * A).natDegree ≤ (16 : ℚ[X]).natDegree + A.natDegree := Polynomial.natDegree_mul_le
              _ ≤ 5 * M := by simp only [Polynomial.natDegree_ofNat]; omega
          simpa using hdeg_mono (16 * A) 0 3 hc rfl
        exact le_trans (Polynomial.natDegree_add_le _ _) (max_le ht0 ht1)
      have hQ₂_deg : Q₂.natDegree ≤ 3 * H + 5 * M := by
        have ht0 : (-3 * u ^ 3).natDegree ≤ 3 * H + 5 * M := by
          have hc : (-3 : ℚ[X]).natDegree ≤ 5 * M := by
            rw [Polynomial.natDegree_neg, Polynomial.natDegree_ofNat]; omega
          simpa using hdeg_mono (-3) 3 0 hc rfl
        have ht1 : (5 * A * u * v ^ 2).natDegree ≤ 3 * H + 5 * M := by
          have hc : (5 * A).natDegree ≤ 5 * M := by
            calc (5 * A).natDegree ≤ (5 : ℚ[X]).natDegree + A.natDegree := Polynomial.natDegree_mul_le
              _ ≤ 5 * M := by simp only [Polynomial.natDegree_ofNat]; omega
          simpa using hdeg_mono (5 * A) 1 2 hc rfl
        have ht2 : (27 * B * v ^ 3).natDegree ≤ 3 * H + 5 * M := by
          have hc : (27 * B).natDegree ≤ 5 * M := by
            calc (27 * B).natDegree ≤ (27 : ℚ[X]).natDegree + B.natDegree := Polynomial.natDegree_mul_le
              _ ≤ 5 * M := by simp only [Polynomial.natDegree_ofNat]; omega
          simpa using hdeg_mono (27 * B) 0 3 hc rfl
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ht2)
        exact le_trans (Polynomial.natDegree_add_le _ _) (max_le ht0 ht1)
      -- Deduce 7 * u.natDegree and 7 * v.natDegree ≤ 3 * H + 5 * M + max F.natDegree G.natDegree
      have h7u : 7 * u.natDegree ≤ 3 * H + 5 * M + max F.natDegree G.natDegree := by
        by_cases hu0 : u = 0
        · simp [hu0]
        · have hne : u ^ 7 ≠ 0 := pow_ne_zero 7 hu0
          have hlhs : (Δ₁ * u ^ 7).natDegree = Δ₁.natDegree + 7 * u.natDegree := by
            rw [Polynomial.natDegree_mul hΔ₁ hne, Polynomial.natDegree_pow]
          have hrhs : (P₁ * F + Q₁ * G).natDegree ≤ 3 * H + 5 * M + max F.natDegree G.natDegree := by
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
            · calc (P₁ * F).natDegree ≤ P₁.natDegree + F.natDegree := Polynomial.natDegree_mul_le
                _ ≤ 3 * H + 5 * M + max F.natDegree G.natDegree := by
                  have := le_max_left F.natDegree G.natDegree; omega
            · calc (Q₁ * G).natDegree ≤ Q₁.natDegree + G.natDegree := Polynomial.natDegree_mul_le
                _ ≤ 3 * H + 5 * M + max F.natDegree G.natDegree := by
                  have := le_max_right F.natDegree G.natDegree; omega
          rw [hsu] at hrhs
          omega
      have h7v : 7 * v.natDegree ≤ 3 * H + 5 * M + max F.natDegree G.natDegree := by
        have hne : v ^ 7 ≠ 0 := pow_ne_zero 7 hv_ne
        have hlhs : (Δ₁ * v ^ 7).natDegree = Δ₁.natDegree + 7 * v.natDegree := by
          rw [Polynomial.natDegree_mul hΔ₁ hne, Polynomial.natDegree_pow]
        have hrhs : (P₂ * F + Q₂ * G).natDegree ≤ 3 * H + 5 * M + max F.natDegree G.natDegree := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · calc (P₂ * F).natDegree ≤ P₂.natDegree + F.natDegree := Polynomial.natDegree_mul_le
              _ ≤ 3 * H + 5 * M + max F.natDegree G.natDegree := by
                have := le_max_left F.natDegree G.natDegree; omega
          · calc (Q₂ * G).natDegree ≤ Q₂.natDegree + G.natDegree := Polynomial.natDegree_mul_le
              _ ≤ 3 * H + 5 * M + max F.natDegree G.natDegree := by
                have := le_max_right F.natDegree G.natDegree; omega
        rw [hsv] at hrhs
        omega
      have hF_le : F.natDegree ≤ max x₂.num.natDegree x₂.denom.natDegree + Δ₁.natDegree := by
        calc F.natDegree = (x₂.num * k).natDegree := by rw [hkF]
          _ ≤ x₂.num.natDegree + k.natDegree := Polynomial.natDegree_mul_le
          _ ≤ max x₂.num.natDegree x₂.denom.natDegree + Δ₁.natDegree := by
            have := le_max_left x₂.num.natDegree x₂.denom.natDegree; omega
      have hG_le : G.natDegree ≤ max x₂.num.natDegree x₂.denom.natDegree + Δ₁.natDegree := by
        calc G.natDegree = (x₂.denom * k).natDegree := by rw [hkG]
          _ ≤ x₂.denom.natDegree + k.natDegree := Polynomial.natDegree_mul_le
          _ ≤ max x₂.num.natDegree x₂.denom.natDegree + Δ₁.natDegree := by
            have := le_max_right x₂.num.natDegree x₂.denom.natDegree; omega
      have hFG : max F.natDegree G.natDegree ≤ max x₂.num.natDegree x₂.denom.natDegree + Δ₁.natDegree :=
        max_le hF_le hG_le
      have h7H : 7 * H ≤ 3 * H + 5 * M + max F.natDegree G.natDegree := by
        rcases le_total u.natDegree v.natDegree with h | h
        · have hH : H = v.natDegree := max_eq_right h
          calc 7 * H = 7 * v.natDegree := by rw [hH]
            _ ≤ 3 * H + 5 * M + max F.natDegree G.natDegree := h7v
        · have hH : H = u.natDegree := max_eq_left h
          calc 7 * H = 7 * u.natDegree := by rw [hH]
            _ ≤ 3 * H + 5 * M + max F.natDegree G.natDegree := h7u
      change 4 * H ≤ max x₂.num.natDegree x₂.denom.natDegree + (5 * M + Δ₁.natDegree)
      omega
