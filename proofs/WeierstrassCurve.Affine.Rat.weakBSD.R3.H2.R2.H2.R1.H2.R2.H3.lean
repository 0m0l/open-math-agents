import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R2
import Mathlib

/-!
# Congruent-number Gauss-sum twist of the L-function (`y² = x³ − x` to `y² = x³ − n²x`)

Proves `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R2.H3`:
for every squarefree `n` with `n % 8 ∈ {1, 2, 3}`, twisting the L-series coefficients of
`E₁ : y² = x³ − x` by the odd-prime Gauss sums and (for even `n`) the `1/8`-phase
recovers the L-series coefficients of `Eₙ : y² = x³ − n²x` up to a scalar `K : ℂ`.

Part 1 adapts minimal-model and reduction-change lemmas from `R1.H3.R1.H2.R3.H4.R3.lean`
(Apache-2.0, open-math-agents).
-/

namespace CongruentGauss

section
open WeierstrassCurve WeierstrassCurve.Affine
private theorem points_map_equiv {K F : Type*} [Field K] [Field F] [DecidableEq K] [DecidableEq F]
    (e : K ≃+* F) (E : Affine K) :
    Nonempty (E.Point ≃+ (E.map e.toRingHom).toAffine.Point) := by
  let : Algebra K F := e.toRingHom.toAlgebra
  let f := Point.map (W' := E) (Algebra.ofId K F)
  have hb : Function.Bijective f := by
    refine ⟨Point.map_injective _, ?_⟩
    rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, rfl⟩
    · obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      exact ⟨.some x y ((E.baseChange_nonsingular (Algebra.ofId K F).injective ..).mp h), rfl⟩
  exact ⟨AddEquiv.ofBijective f hb⟩
end

section
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open WithZero Multiplicative Polynomial

section

section DVRMinimal

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]


private lemma val_le_one_of_isIntegral (W : WeierstrassCurve K) [IsIntegral R W] :
    valuation K (maximalIdeal R) W.a₁ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₂ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₃ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₄ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₆ ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← integralModel_a₁_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₂_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₃_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₄_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₆_eq R W]; exact valuation_le_one _ _

private lemma withZero_mul_lt_mul_left {a b c : ℤᵐ⁰} (ha : 0 < a) (hbc : b < c) :
    a * b < a * c := by
  obtain ⟨ua, hua⟩ := WithZero.ne_zero_iff_exists.mp ha.ne'
  obtain ⟨uc, huc⟩ := WithZero.ne_zero_iff_exists.mp (lt_of_le_of_lt zero_le hbc).ne'
  rw [← hua, ← huc]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [mul_zero, ← WithZero.coe_mul]; exact WithZero.zero_lt_coe _
  · obtain ⟨ub, hub⟩ := WithZero.ne_zero_iff_exists.mp hb
    rw [← huc, ← hub] at hbc
    rw [← hub]
    rw [← WithZero.coe_mul, ← WithZero.coe_mul]
    exact WithZero.coe_lt_coe.mpr (mul_lt_mul_right (WithZero.coe_lt_coe.mp hbc) ua)

private lemma withZero_mul_lt_mul_right {a b c : ℤᵐ⁰} (hc : 0 < c) (hab : a < b) :
    a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact withZero_mul_lt_mul_left hc hab

private lemma withZero_pow_lt_pow {a : ℤᵐ⁰} (ha : 1 < a) {m n : ℕ} (hmn : m < n) :
    a ^ m < a ^ n := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep : a ^ n < a ^ (n + 1) := by
      rw [pow_succ]
      simpa using withZero_mul_lt_mul_left (pow_pos ha0 n) ha
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with h | rfl
    · exact lt_trans (ih h) hstep
    · exact hstep

private lemma val_add_eq_of_lt_left {v : Valuation K ℤᵐ⁰} {x y : K} (h : v x < v y) :
    v (x + y) = v y := by
  rw [add_comm]; exact v.map_add_eq_of_lt_left h

private lemma val_sub_eq_of_lt_left {v : Valuation K ℤᵐ⁰} {x y : K} (h : v x < v y) :
    v (x - y) = v y := by
  rw [sub_eq_add_neg, val_add_eq_of_lt_left (by simpa using h), v.map_neg]

private lemma val_sub_eq_of_lt_right {v : Valuation K ℤᵐ⁰} {x y : K} (h : v y < v x) :
    v (x - y) = v x := by
  rw [sub_eq_add_neg]; exact v.map_add_eq_of_lt_left (by simpa using h)

private lemma withZero_ofAdd_pow (z : ℤ) (n : ℕ) :
    (WithZero.coe (Multiplicative.ofAdd z) : ℤᵐ⁰) ^ n =
      WithZero.coe (Multiplicative.ofAdd ((n : ℤ) * z)) := by
  rw [← WithZero.coe_pow, ← ofAdd_nsmul, nsmul_eq_mul]

private lemma withZero_ofAdd_mul (a b : ℤ) :
    (WithZero.coe (Multiplicative.ofAdd a) : ℤᵐ⁰) * WithZero.coe (Multiplicative.ofAdd b) =
      WithZero.coe (Multiplicative.ofAdd (a + b)) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]

/-- If `W` and `⟨1, r, s, t⟩ • W` are both integral over a DVR `R`, then `r, s, t` have
valuation `≤ 1` (Silverman VII.1.3(b), unit-scale part, valid in every residue characteristic). -/
private lemma val_rst_le_one {W : WeierstrassCurve K} [IsIntegral R W]
    {r s t : K} (hInt : IsIntegral R (VariableChange.mk 1 r s t • W)) :
    valuation K (maximalIdeal R) r ≤ 1 ∧
    valuation K (maximalIdeal R) s ≤ 1 ∧
    valuation K (maximalIdeal R) t ≤ 1 := by
  set v := valuation K (maximalIdeal R)
  obtain ⟨ha1, ha2, ha3, ha4, ha6⟩ := val_le_one_of_isIntegral (R := R) W
  obtain ⟨hb1, hb2, hb3, hb4, hb6⟩ := val_le_one_of_isIntegral (R := R) (VariableChange.mk 1 r s t • W)
  have hb2' : v (W.a₂ - s * W.a₁ + 3 * r - s ^ 2) ≤ 1 := by
    simpa [variableChange_a₂] using hb2
  have hb3' : v (W.a₃ + r * W.a₁ + 2 * t) ≤ 1 := by
    simpa [variableChange_a₃] using hb3
  have hb4' : v (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t) ≤ 1 := by
    simpa [variableChange_a₄] using hb4
  have hb6' : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁) ≤ 1 := by
    simpa [variableChange_a₆] using hb6
  have hv2_le : v (2 : K) ≤ 1 := by
    have := valuation_le_one (K := K) (maximalIdeal R) (2 : R)
    simpa [map_ofNat] using this
  have hv3_le : v (3 : K) ≤ 1 := by
    have := valuation_le_one (K := K) (maximalIdeal R) (3 : R)
    simpa [map_ofNat] using this
  have hmul_le_left {x y : K} (hy : v y ≤ 1) : v (x * y) ≤ v x := by
    rw [map_mul]; exact mul_le_of_le_one_right' hy
  have hmul_le_right {x y : K} (hx : v x ≤ 1) : v (x * y) ≤ v y := by
    rw [map_mul]; exact mul_le_of_le_one_left' hx
  have hr : v r ≤ 1 := by
    by_contra hr_gt
    push Not at hr_gt
    set M := max (v r ^ 3) (v t ^ 2)
    have hM1 : (1 : ℤᵐ⁰) < M :=
      lt_of_lt_of_le (by simpa using withZero_pow_lt_pow hr_gt (by decide : 0 < 3)) (le_max_left _ _)
    have hr3_le : v r ^ 3 ≤ M := le_max_left _ _
    have ht2_le : v t ^ 2 ≤ M := le_max_right _ _
    have hr_lt_r3 : v r < v r ^ 3 := by simpa using withZero_pow_lt_pow hr_gt (by decide : 1 < 3)
    have hr2_lt_r3 : v r ^ 2 < v r ^ 3 := withZero_pow_lt_pow hr_gt (by decide : 2 < 3)
    have ht_lt_M : v t < M := by
      rcases le_or_gt (v t) 1 with ht1 | ht1
      · exact lt_of_le_of_lt ht1 hM1
      · exact lt_of_lt_of_le (by simpa using withZero_pow_lt_pow ht1 (by decide : 1 < 2)) ht2_le
    have hrt_lt_M : v r * v t < M := by
      by_contra hge
      push Not at hge
      have h6 : M ^ 6 ≤ (v r * v t) ^ 6 := pow_le_pow_left' hge 6
      have hpow : (v r * v t) ^ 6 = (v r ^ 3) ^ 2 * (v t ^ 2) ^ 3 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      have h5 : (v r ^ 3) ^ 2 * (v t ^ 2) ^ 3 ≤ M ^ 5 := by
        calc (v r ^ 3) ^ 2 * (v t ^ 2) ^ 3
            ≤ M ^ 2 * M ^ 3 := mul_le_mul' (pow_le_pow_left' hr3_le 2) (pow_le_pow_left' ht2_le 3)
          _ = M ^ 5 := by rw [← pow_add]
      exact not_lt_of_ge (h6.trans (hpow ▸ h5)) (withZero_pow_lt_pow hM1 (by decide : 5 < 6))
    have hrest : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ - t * W.a₃ - r * t * W.a₁) < M := by
      have t1 : v W.a₆ < M := lt_of_le_of_lt ha6 hM1
      have t2 : v (r * W.a₄) < M := lt_of_le_of_lt (hmul_le_left ha4) (lt_of_lt_of_le hr_lt_r3 hr3_le)
      have t3 : v (r ^ 2 * W.a₂) < M := by
        calc v (r ^ 2 * W.a₂) ≤ v (r ^ 2) := hmul_le_left ha2
          _ = v r ^ 2 := map_pow v r 2
          _ < M := lt_of_lt_of_le hr2_lt_r3 hr3_le
      have t4 : v (t * W.a₃) < M := lt_of_le_of_lt (hmul_le_left ha3) ht_lt_M
      have t5 : v (r * t * W.a₁) < M := by
        calc v (r * t * W.a₁) ≤ v (r * t) := hmul_le_left ha1
          _ = v r * v t := map_mul v r t
          _ < M := hrt_lt_M
      have h12 : v (W.a₆ + r * W.a₄) < M := lt_of_le_of_lt (v.map_add _ _) (max_lt t1 t2)
      have h123 : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂) < M := lt_of_le_of_lt (v.map_add _ _) (max_lt h12 t3)
      have h1234 : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ - t * W.a₃) < M :=
        lt_of_le_of_lt (v.map_sub _ _) (max_lt h123 t4)
      exact lt_of_le_of_lt (v.map_sub _ _) (max_lt h1234 t5)
    have hr3_eq_t2 : v r ^ 3 = v t ^ 2 := by
      by_contra hne
      have hdom : v (r ^ 3 - t ^ 2) = M := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · dsimp only [M]; rw [max_eq_right hlt.le]
          rw [← map_pow v t 2]
          exact val_sub_eq_of_lt_left (v := v) (x := r ^ 3) (y := t ^ 2) (by simpa [map_pow] using hlt)
        · dsimp only [M]; rw [max_eq_left hgt.le]
          rw [← map_pow v r 3]
          exact val_sub_eq_of_lt_right (v := v) (x := r ^ 3) (y := t ^ 2) (by simpa [map_pow] using hgt)
      have heq_a6 : W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ =
          (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ - t * W.a₃ - r * t * W.a₁) + (r ^ 3 - t ^ 2) := by ring
      rw [heq_a6] at hb6'
      rw [val_add_eq_of_lt_left (hdom.symm ▸ hrest), hdom] at hb6'
      exact not_lt_of_ge hb6' hM1
    have hr_ne0 : v r ≠ 0 := (lt_trans zero_lt_one hr_gt).ne'
    have ht_ne0 : v t ≠ 0 := by
      intro ht0
      rw [ht0, zero_pow (by decide : 2 ≠ 0)] at hr3_eq_t2
      exact pow_ne_zero 3 hr_ne0 hr3_eq_t2
    obtain ⟨mr, hmr⟩ := WithZero.ne_zero_iff_exists.mp hr_ne0
    obtain ⟨mt, hmt⟩ := WithZero.ne_zero_iff_exists.mp ht_ne0
    set a : ℤ := Multiplicative.toAdd mr
    set b : ℤ := Multiplicative.toAdd mt
    have hvr : v r = WithZero.coe (Multiplicative.ofAdd a) := by simp [a, ← hmr]
    have hvt : v t = WithZero.coe (Multiplicative.ofAdd b) := by simp [b, ← hmt]
    have ha_pos : 0 < a := by
      have : (WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) : ℤᵐ⁰) <
          WithZero.coe (Multiplicative.ofAdd a) := by simpa [← hvr] using hr_gt
      exact WithZero.coe_lt_coe.mp this
    have h3a2b : 3 * a = 2 * b := by
      rw [hvr, hvt, withZero_ofAdd_pow, withZero_ofAdd_pow] at hr3_eq_t2
      have h := Multiplicative.ofAdd.injective (WithZero.coe_inj.mp hr3_eq_t2)
      norm_num at h
      exact h
    set d : ℤ := b - a
    have hd_pos : 0 < d := by omega
    have ha_eq : a = 2 * d := by omega
    have hb_eq : b = 3 * d := by omega
    have hlt_ofAdd {x y : ℤ} (hxy : x < y) :
        (WithZero.coe (Multiplicative.ofAdd x) : ℤᵐ⁰) < WithZero.coe (Multiplicative.ofAdd y) :=
      WithZero.coe_lt_coe.mpr hxy
    have hs_le : v s ≤ WithZero.coe (Multiplicative.ofAdd d) := by
      by_contra hs_gt
      push Not at hs_gt
      have hs1 : (1 : ℤᵐ⁰) < v s := lt_trans (by simpa using hlt_ofAdd hd_pos) hs_gt
      have hs_lt_s2 : v s < v s ^ 2 := by simpa using withZero_pow_lt_pow hs1 (by decide : 1 < 2)
      have hr_lt_s2 : v r < v s ^ 2 := by
        have hpow_d : (WithZero.coe (Multiplicative.ofAdd d) : ℤᵐ⁰) ^ 2 =
            WithZero.coe (Multiplicative.ofAdd (2 * d)) := by
          rw [withZero_ofAdd_pow]; norm_num
        rw [hvr, ha_eq, ← hpow_d]
        exact pow_lt_pow_left₀ hs_gt zero_le (by decide : 2 ≠ 0)
      have h1_lt_s2 : (1 : ℤᵐ⁰) < v s ^ 2 := lt_trans hs1 hs_lt_s2
      have hrest2 : v (W.a₂ - s * W.a₁ + 3 * r) < v (s ^ 2) := by
        rw [map_pow]
        have c1 : v W.a₂ < v s ^ 2 := lt_of_le_of_lt ha2 h1_lt_s2
        have c2 : v (s * W.a₁) < v s ^ 2 := lt_of_le_of_lt (hmul_le_left ha1) hs_lt_s2
        have c3 : v (3 * r) < v s ^ 2 := lt_of_le_of_lt (hmul_le_right hv3_le) hr_lt_s2
        exact lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _) (max_lt c1 c2)) c3)
      rw [val_sub_eq_of_lt_left hrest2, map_pow] at hb2'
      exact not_lt_of_ge hb2' h1_lt_s2
    rcases eq_or_lt_of_le hv2_le with hv2_eq | hv2_lt
    · have h2t : v (2 * t) = WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
        rw [map_mul, hv2_eq, one_mul, hvt, hb_eq]
      have h1_lt_3d : (1 : ℤᵐ⁰) < WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
        simpa using hlt_ofAdd (show (0 : ℤ) < 3 * d by omega)
      have hrest3 : v (W.a₃ + r * W.a₁) < v (2 * t) := by
        rw [h2t]
        refine lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt ha3 h1_lt_3d) ?_)
        calc v (r * W.a₁) ≤ v r := hmul_le_left ha1
          _ = WithZero.coe (Multiplicative.ofAdd (2 * d)) := by rw [hvr, ha_eq]
          _ < WithZero.coe (Multiplicative.ofAdd (3 * d)) := hlt_ofAdd (by omega)
      rw [val_add_eq_of_lt_left hrest3, h2t] at hb3'
      exact not_lt_of_ge hb3' h1_lt_3d
    · have hv3_eq : v (3 : K) = 1 := by
        have h3 : (3 : K) = 2 + 1 := by norm_num
        rw [h3, val_add_eq_of_lt_left (by simpa using hv2_lt), map_one]
      have h3r2 : v (3 * r ^ 2) = WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        rw [map_mul, hv3_eq, one_mul, map_pow, hvr, ha_eq, withZero_ofAdd_pow]
        congr 2; ring
      have h1_lt_4d : (1 : ℤᵐ⁰) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        simpa using hlt_ofAdd (show (0 : ℤ) < 4 * d by omega)
      have h2st_lt : v (2 * s * t) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        rw [map_mul, map_mul]
        calc v 2 * v s * v t
            ≤ v 2 * WithZero.coe (Multiplicative.ofAdd d) * WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
              rw [hvt, hb_eq]; exact mul_le_mul_left (mul_le_mul_right hs_le _) _
          _ = v 2 * WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
              rw [mul_assoc, withZero_ofAdd_mul]; congr 3; ring
          _ < 1 * WithZero.coe (Multiplicative.ofAdd (4 * d)) :=
              withZero_mul_lt_mul_right (WithZero.zero_lt_coe _) hv2_lt
          _ = WithZero.coe (Multiplicative.ofAdd (4 * d)) := one_mul _
      have c1 : v W.a₄ < WithZero.coe (Multiplicative.ofAdd (4 * d)) := lt_of_le_of_lt ha4 h1_lt_4d
      have c2 : v (s * W.a₃) < WithZero.coe (Multiplicative.ofAdd (4 * d)) :=
        lt_of_le_of_lt (hmul_le_left ha3) (lt_of_le_of_lt hs_le (hlt_ofAdd (by omega)))
      have c3 : v (2 * r * W.a₂) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        calc v (2 * r * W.a₂) ≤ v (2 * r) := hmul_le_left ha2
          _ ≤ v r := hmul_le_right hv2_le
          _ = WithZero.coe (Multiplicative.ofAdd (2 * d)) := by rw [hvr, ha_eq]
          _ < _ := hlt_ofAdd (by omega)
      have c4 : v (t * W.a₁) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        calc v (t * W.a₁) ≤ v t := hmul_le_left ha1
          _ = WithZero.coe (Multiplicative.ofAdd (3 * d)) := by rw [hvt, hb_eq]
          _ < _ := hlt_ofAdd (by omega)
      have c5 : v (r * s * W.a₁) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        calc v (r * s * W.a₁) ≤ v (r * s) := hmul_le_left ha1
          _ = v r * v s := map_mul _ _ _
          _ ≤ WithZero.coe (Multiplicative.ofAdd (2 * d)) * WithZero.coe (Multiplicative.ofAdd d) := by
              rw [hvr, ha_eq]; exact mul_le_mul_right hs_le _
          _ = WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
              rw [withZero_ofAdd_mul]; congr 2; ring
          _ < _ := hlt_ofAdd (by omega)
      have heq_a4 : W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t =
          (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - t * W.a₁ - r * s * W.a₁ - 2 * s * t) + 3 * r ^ 2 := by ring
      rw [heq_a4] at hb4'
      have hrest4 : v (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - t * W.a₁ - r * s * W.a₁ - 2 * s * t) < v (3 * r ^ 2) := by
        rw [h3r2]
        have u1 := lt_of_le_of_lt (v.map_sub _ _) (max_lt c1 c2)
        have u2 := lt_of_le_of_lt (v.map_add _ _) (max_lt u1 c3)
        have u3 := lt_of_le_of_lt (v.map_sub _ _) (max_lt u2 c4)
        have u4 := lt_of_le_of_lt (v.map_sub _ _) (max_lt u3 c5)
        exact lt_of_le_of_lt (v.map_sub _ _) (max_lt u4 h2st_lt)
      rw [val_add_eq_of_lt_left hrest4, h3r2] at hb4'
      exact not_lt_of_ge hb4' h1_lt_4d
  have ht : v t ≤ 1 := by
    by_contra ht_gt
    push Not at ht_gt
    have ht_lt_t2 : v t < v t ^ 2 := by simpa using withZero_pow_lt_pow ht_gt (by decide : 1 < 2)
    have h1_lt_t2 : (1 : ℤᵐ⁰) < v t ^ 2 := lt_trans ht_gt ht_lt_t2
    have hr2_le : v (r ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hr 2
    have hr3_le : v (r ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one' hr 3
    have hrest6 : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - r * t * W.a₁) < v (t ^ 2) := by
      rw [map_pow]
      have c1 : v W.a₆ < v t ^ 2 := lt_of_le_of_lt ha6 h1_lt_t2
      have c2 : v (r * W.a₄) < v t ^ 2 := lt_of_le_of_lt ((hmul_le_left ha4).trans hr) h1_lt_t2
      have c3 : v (r ^ 2 * W.a₂) < v t ^ 2 := lt_of_le_of_lt ((hmul_le_left ha2).trans hr2_le) h1_lt_t2
      have c4 : v (r ^ 3) < v t ^ 2 := lt_of_le_of_lt hr3_le h1_lt_t2
      have c5 : v (t * W.a₃) < v t ^ 2 := lt_of_le_of_lt (hmul_le_left ha3) ht_lt_t2
      have c6 : v (r * t * W.a₁) < v t ^ 2 :=
        lt_of_le_of_lt ((hmul_le_left ha1).trans (hmul_le_right hr)) ht_lt_t2
      have u1 := lt_of_le_of_lt (v.map_add _ _) (max_lt c1 c2)
      have u2 := lt_of_le_of_lt (v.map_add _ _) (max_lt u1 c3)
      have u3 := lt_of_le_of_lt (v.map_add _ _) (max_lt u2 c4)
      have u4 := lt_of_le_of_lt (v.map_sub _ _) (max_lt u3 c5)
      exact lt_of_le_of_lt (v.map_sub _ _) (max_lt u4 c6)
    have heq6 : W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ =
        (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - r * t * W.a₁) - t ^ 2 := by ring
    rw [heq6] at hb6'
    rw [val_sub_eq_of_lt_left hrest6, map_pow] at hb6'
    exact not_lt_of_ge hb6' h1_lt_t2
  have hs : v s ≤ 1 := by
    by_contra hs_gt
    push Not at hs_gt
    have hs_lt_s2 : v s < v s ^ 2 := by simpa using withZero_pow_lt_pow hs_gt (by decide : 1 < 2)
    have h1_lt_s2 : (1 : ℤᵐ⁰) < v s ^ 2 := lt_trans hs_gt hs_lt_s2
    have hrest2 : v (W.a₂ - s * W.a₁ + 3 * r) < v (s ^ 2) := by
      rw [map_pow]
      have c1 : v W.a₂ < v s ^ 2 := lt_of_le_of_lt ha2 h1_lt_s2
      have c2 : v (s * W.a₁) < v s ^ 2 := lt_of_le_of_lt (hmul_le_left ha1) hs_lt_s2
      have c3 : v (3 * r) < v s ^ 2 := lt_of_le_of_lt ((hmul_le_right hv3_le).trans hr) h1_lt_s2
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _) (max_lt c1 c2)) c3)
    rw [val_sub_eq_of_lt_left hrest2, map_pow] at hb2'
    exact not_lt_of_ge hb2' h1_lt_s2
  exact ⟨hr, hs, ht⟩

end DVRMinimal
end
end

section
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
private lemma dominating_disc {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [IsMinimal R W]
    (C : VariableChange K) [IsIntegral R (C • W)] :
    valuation K (maximalIdeal R) (C • W).Δ ≤ valuation K (maximalIdeal R) W.Δ := by
  have h := (maximalFor_iff_forall_gt.mp (IsMinimal.val_Δ_maximal (R := R) (W := W))).2
  have hle : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W) :=
    le_of_not_gt (fun hh ↦ h hh inferInstance)
  rw [one_smul] at hle
  change (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) ≤
    (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) at hle
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle

private lemma minimal_of_dominating_disc {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [IsIntegral R W]
    (h : ∀ (C : VariableChange K) [IsIntegral R (C • W)],
      valuation K (maximalIdeal R) (C • W).Δ ≤ valuation K (maximalIdeal R) W.Δ) :
    IsMinimal R W := by
  constructor
  apply maximalFor_iff_forall_gt.mpr
  simp only [one_smul]
  refine ⟨inferInstance, fun C hc hi ↦ ?_⟩
  have := hi
  apply (h C).not_gt
  change (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) <
    (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) at hc
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hc

private lemma integral_map {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [Algebra R K] [Algebra S F] (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (W : WeierstrassCurve K) [IsIntegral R W] : IsIntegral S (W.map e.toRingHom) := by
  obtain ⟨I, rfl⟩ := IsIntegral.integral (R := R) (W := W)
  refine ⟨I.map d.toRingHom, ?_⟩
  change I.map (e.toRingHom.comp (algebraMap R K)) = I.map ((algebraMap S F).comp d.toRingHom)
  congr 1
  exact RingHom.ext hc

private lemma minimal_map {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (hv : ∀ x, valuation F (maximalIdeal S) (e x) = valuation K (maximalIdeal R) x)
    (W : WeierstrassCurve K) [IsMinimal R W] : IsMinimal S (W.map e.toRingHom) := by
  have := integral_map d e hc W
  apply minimal_of_dominating_disc
  intro C hI
  let B := C.map e.symm.toRingHom
  have hB : B.map e.toRingHom = C := by simp [B, VariableChange.map_map]
  have hh : (B • W).map e.toRingHom = C • W.map e.toRingHom := by
    rw [← map_variableChange, hB]
  have hci (x : S) : e.symm (algebraMap S F x) = algebraMap R K (d.symm x) :=
    e.injective (by simp [hc])
  have : IsIntegral R (B • W) := by
    have hh' := integral_map d.symm e.symm hci (C • W.map e.toRingHom)
    rw [← hh, WeierstrassCurve.map_map] at hh'
    simpa using hh'
  rw [← hh, map_Δ, map_Δ]
  exact (hv _).le.trans ((dominating_disc W B).trans (hv _).symm.le)
end

section
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum WithZero
/-- Two minimal equations for an elliptic curve differ by an integral change of variables. -/
lemma lift_minimal_change {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [W.IsElliptic]
    [IsMinimal R W] (C : VariableChange K) [IsMinimal R (C • W)] :
    ∃ B : VariableChange R, B.map (algebraMap R K) = C := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hle := dominating_disc (R := R) W C
  have : IsIntegral R (C⁻¹ • (C • W)) := by simpa using (inferInstance : IsIntegral R W)
  have hge := dominating_disc (R := R) (C • W) C⁻¹
  have he : v (C • W).Δ = v W.Δ := le_antisymm hle (by simpa using hge)
  have hz : v W.Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr W.Δ'.ne_zero
  rw [variableChange_Δ, map_mul, map_pow] at he
  have hp : v (↑C.u⁻¹ : K) ^ 12 = 1 := mul_right_cancel₀ hz (he.trans (one_mul _).symm)
  have hu : v (↑C.u : K) = 1 := by
    have := (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
    simpa [Units.val_inv_eq_inv_val] using this
  have hu' : (↑C.u : K) ∈ MonoidHom.mker v := hu
  rw [show MonoidHom.mker v = _ from mker_valuation_eq_isUnitSubmonoid] at hu'
  obtain ⟨a, ha, h⟩ := hu'
  let b := (show IsUnit a from ha).unit
  have hb : Units.map (algebraMap R K).toMonoidHom b = C.u := Units.ext h
  have hbval : algebraMap R K (b : R) = (C.u : K) := h
  let B := VariableChange.mk b⁻¹ 0 0 0
  let C₀ := VariableChange.mk 1 C.r C.s C.t
  have hmul : B.map (algebraMap R K) * C = C₀ := by
    ext <;> simp [B, C₀, VariableChange.mul_def, hbval]
  have hI : IsIntegral R (C₀ • W) := by
    use B • (C • W).integralModel R
    rw [← hmul, mul_smul]
    exact (congrArg ((B.map (algebraMap R K)) • ·) (baseChange_integralModel_eq R (C • W)).symm).trans
      (map_variableChange _ _ _)
  obtain ⟨hr, hs, ht⟩ := val_rst_le_one hI
  obtain ⟨r, hr⟩ := exists_lift_of_le_one hr
  obtain ⟨s, hs⟩ := exists_lift_of_le_one hs
  obtain ⟨t, ht⟩ := exists_lift_of_le_one ht
  exact ⟨⟨b,r,s,t⟩, VariableChange.ext hb hr hs ht⟩
end

section
open WeierstrassCurve WeierstrassCurve.VariableChange
/-- The affine coordinate bijection, adapted from atlas-lean’s VariableChangePoint
(at commit 805f71dcbadd), preserves the point count in good reduction. -/
private lemma card_change {F : Type*} [Field F] (D : VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] : Nat.card (D • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let f (C : VariableChange F) (p : F × F) : F × F :=
    (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.u ^ 2 * C.s * p.1 + C.t)
  have mul (A B : VariableChange F) (p) : f (A * B) p = f B (f A p) := by
    ext <;> simp only [f, mul_def, Units.val_mul] <;> ring
  have one (p) : f 1 p = p := by ext <;> simp [f, one_def]
  let g : F × F ≃ F × F := ⟨f D, f D⁻¹,
    fun p ↦ by rw [← mul, mul_inv_cancel, one],
    fun p ↦ by rw [← mul, inv_mul_cancel, one]⟩
  have he (p : F × F) : (D • W).toAffine.Equation p.1 p.2 ↔
      W.toAffine.Equation (g p).1 (g p).2 := by
    rcases p with ⟨x, y⟩
    change (D • W).toAffine.Equation x y ↔ W.toAffine.Equation
      (D.u ^ 2 * x + D.r) (D.u ^ 3 * y + D.u ^ 2 * D.s * x + D.t)
    rw [(D • W).toAffine.equation_iff_variableChange, W.toAffine.equation_iff_variableChange,
      ← mul_smul]
    simp only [Affine.equation_zero, variableChange_a₆, mul_def, one_mul, mul_zero, zero_add,
      Units.val_inv_eq_inv_val, inv_pow, mul_eq_zero, inv_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, pow_eq_zero_iff, Units.ne_zero, false_or, inv_one, Units.val_one, one_pow]
    constructor <;> intro h <;> ring_nf at h ⊢ <;> exact h
  exact Nat.card_congr ((D • W).toAffine.pointEquiv.trans
    ((g.subtypeEquiv he).optionCongr.trans W.toAffine.pointEquiv.symm))
end


section
open WeierstrassCurve IsLocalRing Polynomial
section
variable {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
lemma reduction_eq_change (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (A : WeierstrassCurve K) (T : WeierstrassCurve F) [IsMinimal R A] [IsMinimal S T]
    (B : VariableChange S) (hB : B.map (algebraMap S F) • A.map e.toRingHom = T) :
    T.reduction S = B.map (residue S) • (A.reduction R).map (ResidueField.mapEquiv d).toRingHom := by
  have hI : T.integralModel S = B • (A.integralModel R).map d.toRingHom := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective S F)
    change (T.integralModel S).baseChange F = (B • (A.integralModel R).map d.toRingHom).map (algebraMap S F)
    rw [baseChange_integralModel_eq, ← hB, ← map_variableChange]
    congr 1
    calc A.map e.toRingHom = ((A.integralModel R).baseChange K).map e.toRingHom := by
          rw [baseChange_integralModel_eq]
      _ = _ := congrArg (A.integralModel R).map
          (show e.toRingHom.comp (algebraMap R K) = (algebraMap S F).comp d.toRingHom from RingHom.ext hc)
  unfold reduction
  rw [hI, ← map_variableChange]
  rfl

end
end

section ResidueFieldAndPlaces

open NumberField IsDedekindDomain Polynomial

variable {K : Type*} [Field K] [NumberField K]

noncomputable def residueFieldEquiv (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) := by
  let φ : 𝓞 K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
  have hmem_max : ∀ y : v.adicCompletionIntegers K,
      y ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ↔ Valued.v y.1 < 1 := by
    intro y
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hle : Valued.v y.1 ≤ 1 := y.2
    exact ⟨fun hne => lt_of_le_of_ne hle hne, fun hlt => hlt.ne⟩
  have hker : RingHom.ker φ = v.asIdeal := by
    ext a
    simp only [φ, RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, hmem_max]
    have hval : Valued.v (algebraMap (𝓞 K) (v.adicCompletionIntegers K) a : v.adicCompletion K) =
        v.intValuation a := by
      rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
      calc Valued.v ((algebraMap (𝓞 K) K a : v.adicCompletion K))
          = v.valuation K (algebraMap (𝓞 K) K a) :=
            HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 K) K a)
        _ = v.intValuation a := HeightOneSpectrum.valuation_of_algebraMap v a
    rw [hval, HeightOneSpectrum.intValuation_lt_one_iff_mem]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    have hopen : IsOpen {w : v.adicCompletion K | Valued.v (w - z.1) < 1} := by
      have h1 : IsOpen {w : v.adicCompletion K | Valued.v w < 1} := by
        simpa using (Valued.isOpen_ball (v.adicCompletion K) 1)
      exact h1.preimage (continuous_id.sub continuous_const)
    have hz_mem : z.1 ∈ {w : v.adicCompletion K | Valued.v (w - z.1) < 1} := by simp
    obtain ⟨x, hx⟩ := (HeightOneSpectrum.denseRange_algebraMap (K := K) v).exists_mem_open
      hopen ⟨z.1, hz_mem⟩
    have hx_le : v.valuation K x ≤ 1 := by
      have h1 : Valued.v (algebraMap K (v.adicCompletion K) x - z.1) < 1 := hx
      have h2 : Valued.v z.1 ≤ 1 := z.2
      have h3 : Valued.v (x : v.adicCompletion K) ≤ 1 := by
        change Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1
        calc Valued.v (algebraMap K (v.adicCompletion K) x)
            = Valued.v ((algebraMap K (v.adicCompletion K) x - z.1) + z.1) := by ring_nf
          _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) x - z.1)) (Valued.v z.1) :=
              Valued.v.map_add _ _
          _ ≤ 1 := max_le h1.le h2
      rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h3
    have hx_mem : x ∈ HeightOneSpectrum.valuationSubringAtPrime K v := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      exact hx_le
    obtain ⟨⟨a, s⟩, has⟩ :=
      IsLocalization.surj v.asIdeal.primeCompl
        (⟨x, hx_mem⟩ : HeightOneSpectrum.valuationSubringAtPrime K v)
    have hs_not_mem : (s : 𝓞 K) ∉ v.asIdeal := s.2
    have hmax : v.asIdeal.IsMaximal := v.isMaximal
    have hcop : Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal = ⊤ := by
      by_contra hne
      have heq : v.asIdeal = Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal := hmax.eq_of_le hne le_sup_right
      have hmem : (s : 𝓞 K) ∈ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal :=
        (le_sup_left : Ideal.span {(s : 𝓞 K)} ≤ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal)
          (Ideal.subset_span (Set.mem_singleton _))
      rw [← heq] at hmem
      exact hs_not_mem hmem
    have h1_mem : (1 : 𝓞 K) ∈ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal := by rw [hcop]; trivial
    rw [Submodule.mem_sup] at h1_mem
    obtain ⟨u, hu, w, hw, huw⟩ := h1_mem
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨t, rfl⟩ := hu
    refine ⟨a * t, ?_⟩
    apply sub_eq_zero.mp
    dsimp only [φ]
    rw [RingHom.comp_apply, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmem_max]
    have hsub_eq : (algebraMap (𝓞 K) (v.adicCompletionIntegers K) (a * t) - z : v.adicCompletion K) =
        ((algebraMap (𝓞 K) K (a * t) - x : K) : v.adicCompletion K) +
        (algebraMap K (v.adicCompletion K) x - z.1) := by
      change (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * t))) - z.1 =
        (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * t) - x)) +
        (algebraMap K (v.adicCompletion K) x - z.1)
      rw [map_sub]; ring
    change Valued.v ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) (a * t) : v.adicCompletion K) - z.1) < 1
    rw [hsub_eq]
    refine lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ?_ hx)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have hxs : x * algebraMap (𝓞 K) K (s : 𝓞 K) = algebraMap (𝓞 K) K a := by
      have h := congr_arg Subtype.val has
      simpa [IsScalarTower.algebraMap_apply (𝓞 K) (HeightOneSpectrum.valuationSubringAtPrime K v) K] using h
    have hdiff : algebraMap (𝓞 K) K (a * t) - x = -(x * algebraMap (𝓞 K) K w) := by
      have hw' : (s : 𝓞 K) * t - 1 = -w := by
        have : (s : 𝓞 K) * t + w = 1 := huw
        linear_combination this
      have : algebraMap (𝓞 K) K (a * t) = x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t) := by
        rw [map_mul, ← hxs, map_mul]; ring
      rw [this]
      calc x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t) - x
          = x * (algebraMap (𝓞 K) K ((s : 𝓞 K) * t) - 1) := by ring
        _ = x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t - 1) := by rw [map_sub, map_one]
        _ = x * algebraMap (𝓞 K) K (-w) := by rw [hw']
        _ = -(x * algebraMap (𝓞 K) K w) := by rw [map_neg]; ring
    rw [hdiff, Valuation.map_neg, map_mul]
    have hw_lt : v.valuation K (algebraMap (𝓞 K) K w) < 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hw
    calc v.valuation K x * v.valuation K (algebraMap (𝓞 K) K w)
        ≤ 1 * v.valuation K (algebraMap (𝓞 K) K w) := mul_le_mul_of_nonneg_right hx_le zero_le
      _ = v.valuation K (algebraMap (𝓞 K) K w) := one_mul _
      _ < 1 := hw_lt
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

theorem finite_residueField_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  have : Finite (𝓞 K ⧸ v.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal) (residueFieldEquiv v).toEquiv

theorem card_residueField_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal := by
  rw [← Nat.card_congr (residueFieldEquiv v).toEquiv, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]

theorem one_lt_absNorm_heightOne (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨p, n, hn, _, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  rw [hnorm]
  exact one_lt_pow₀ hp.one_lt hn.ne'

end ResidueFieldAndPlaces

open NumberField IsDedekindDomain Polynomial in
private lemma charP_of_card_prime {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hcard : Fintype.card F = ℓ) : CharP F ℓ := by
  have hadd : addOrderOf (1 : F) ∣ ℓ := hcard ▸ addOrderOf_dvd_card
  have hne1 : addOrderOf (1 : F) ≠ 1 := fun h => by
    have h0 := addOrderOf_nsmul_eq_zero (1 : F)
    rw [h, one_nsmul] at h0
    exact one_ne_zero h0
  have hord : addOrderOf (1 : F) = ℓ := (hℓ.eq_one_or_self_of_dvd _ hadd).resolve_left hne1
  exact ⟨fun n => by rw [← hord, addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, mul_one]⟩

private noncomputable def ringEquivZMod {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hcard : Fintype.card F = ℓ) : ZMod ℓ ≃+* F := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  haveI : CharP F ℓ := charP_of_card_prime hℓ hcard
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  refine RingEquiv.ofBijective (ZMod.castHom (dvd_refl ℓ) F) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨(ZMod.castHom (dvd_refl ℓ) F).injective, by rw [ZMod.card, hcard]⟩


-- Recurrence for coefficients of `PowerSeries.invOfUnit (1 - C a * X + C q * X ^ 2) 1`.
open Polynomial in
private lemma coeff_inv_quad_recurrence (a q : ℤ) :
    let P : PowerSeries ℤ := PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1
    PowerSeries.coeff 0 P = 1 ∧
    PowerSeries.coeff 1 P = a ∧
    ∀ n : ℕ, PowerSeries.coeff (n + 2) P = a * PowerSeries.coeff (n + 1) P - q * PowerSeries.coeff n P := by
  intro P
  have hmul : ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * P = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hcoeff : ∀ k : ℕ, PowerSeries.coeff k (((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * P) =
      PowerSeries.coeff k (1 : PowerSeries ℤ) := fun k => congrArg (PowerSeries.coeff k) hmul
  have hexpand : ∀ k : ℕ, PowerSeries.coeff k (((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * P) =
      PowerSeries.coeff k P -
        (if k = 0 then 0 else a * PowerSeries.coeff (k - 1) P) +
        (if k < 2 then 0 else q * PowerSeries.coeff (k - 2) P) := by
    intro k
    have hsplit : ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * P =
        P - PowerSeries.C a * (PowerSeries.X * P) + PowerSeries.C q * (PowerSeries.X ^ 2 * P) := by
      push_cast; ring
    rw [hsplit, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    congr 1
    · congr 1
      cases k with
      | zero => simp
      | succ k => simp
    · rcases k with _ | _ | k
      · simp
      · simp [sq, mul_assoc]
      · simp [sq, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · have h := hcoeff 0; rw [hexpand 0] at h; simpa using h
  · have h0 := hcoeff 0; rw [hexpand 0] at h0; simp at h0
    have h1 := hcoeff 1; rw [hexpand 1] at h1; simp [h0] at h1
    linarith
  · intro n
    have h := hcoeff (n + 2); rw [hexpand (n + 2)] at h
    have h1 : (n + 2 : ℕ) ≠ 0 := by omega
    have h2 : ¬ (n + 2 < 2) := by omega
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega,
      PowerSeries.coeff_one] at h
    -- already simplified by h1
    linarith


-- Over `ℚ`, every height-one prime ideal `v` has prime absolute norm.
open NumberField IsDedekindDomain in
private lemma rat_absNorm_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    (Ideal.absNorm v.asIdeal).Prime := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨ℓ, f, hf_pos, hℓ_mem, hℓ_prime, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have hle : Ideal.span {(ℓ : 𝓞 ℚ)} ≤ v.asIdeal :=
    (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hℓ_mem
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [hnorm, Ideal.absNorm_span_natCast] at hdvd
  have hrank : Module.finrank ℤ (𝓞 ℚ) = 1 := by
    rw [NumberField.RingOfIntegers.rank ℚ, Module.finrank_self]
  have hf_le : f ≤ 1 := by
    have := (Nat.pow_le_pow_iff_right hℓ_prime.one_lt).mp (Nat.le_of_dvd (pow_pos hℓ_prime.pos _) hdvd)
    omega
  have hf1 : f = 1 := by omega
  rw [hnorm, hf1, pow_one]
  exact hℓ_prime



section TwistCore

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
  IsDiscreteValuationRing IsLocalRing Filter
open scoped Classical

private local instance instCharZeroAdicCompletion (v : HeightOneSpectrum (𝓞 ℚ)) :
    CharZero (v.adicCompletion ℚ) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion ℚ)).injective

/- ### Part 2: Completion valuations, uniformizer at `p`, and Newton square root -/

/-- For `v : HeightOneSpectrum (𝓞 ℚ)` with `p = Ideal.absNorm v.asIdeal`, `v.asIdeal = span {(p : 𝓞 ℚ)}`. -/
private lemma rat_heightOne_asIdeal_eq_span (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ)} := by
  set p := Ideal.absNorm v.asIdeal
  have hp : p.Prime := rat_absNorm_prime v
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨q, f, hf_pos, hq_mem, hq_prime, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have hqp : q = p := by
    have hdvd : q ∣ p := by dsimp only [p]; rw [hnorm]; exact dvd_pow_self q hf_pos.ne'
    exact (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hdvd
  rw [hqp] at hq_mem
  have hle : Ideal.span {(p : 𝓞 ℚ)} ≤ v.asIdeal :=
    (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hq_mem
  have hspan_ne_bot : Ideal.span {(p : 𝓞 ℚ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hnorm_span : Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank ℚ, Module.finrank_self, pow_one]
  -- Since `span {q} ≤ v.asIdeal` and both have the same finite nonzero index `q` in `𝓞 ℚ`, they are equal!
  have hcard_eq : Nat.card (𝓞 ℚ ⧸ Ideal.span {(p : 𝓞 ℚ)}) = Nat.card (𝓞 ℚ ⧸ v.asIdeal) := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hnorm_span,
      ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  let fquot : (𝓞 ℚ ⧸ Ideal.span {(p : 𝓞 ℚ)}) →+* (𝓞 ℚ ⧸ v.asIdeal) :=
    Ideal.quotientMap v.asIdeal (RingHom.id _) (by simpa using hle)
  have hsurj : Function.Surjective fquot := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  have hfin : Finite (𝓞 ℚ ⧸ Ideal.span {(p : 𝓞 ℚ)}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hspan_ne_bot
  let : Fintype (𝓞 ℚ ⧸ Ideal.span {(p : 𝓞 ℚ)}) := Fintype.ofFinite _
  have hfin2 : Finite (𝓞 ℚ ⧸ v.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  let : Fintype (𝓞 ℚ ⧸ v.asIdeal) := Fintype.ofFinite _
  have hbij : Function.Bijective fquot := by
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨hsurj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_eq]⟩
  ext x
  constructor
  · intro hx
    have h0 : fquot (Ideal.Quotient.mk _ x) = 0 := by
      change Ideal.Quotient.mk v.asIdeal x = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have h1 : Ideal.Quotient.mk (Ideal.span {(p : 𝓞 ℚ)}) x = 0 :=
      hbij.1 (h0.trans (map_zero fquot).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  · intro hx; exact hle hx

/-- For `v : HeightOneSpectrum (𝓞 ℚ)` with `p = Ideal.absNorm v.asIdeal`, `v.valuation ℚ (p : ℚ) = exp(-1)`. -/
private lemma rat_val_prime_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ (Ideal.absNorm v.asIdeal : ℚ) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
  set p := Ideal.absNorm v.asIdeal
  have hp : p.Prime := rat_absNorm_prime v
  have hne : (p : 𝓞 ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hspan : Ideal.span {(p : 𝓞 ℚ)} = v.asIdeal := (rat_heightOne_asIdeal_eq_span v).symm
  have h1 : v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ)) = v.intValuation (p : 𝓞 ℚ) :=
    HeightOneSpectrum.valuation_of_algebraMap v (p : 𝓞 ℚ)
  have h2 : algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ) = (p : ℚ) := map_natCast _ p
  rw [← h2, h1, HeightOneSpectrum.intValuation_if_neg v hne]
  congr 1
  have hirr : Irreducible (Associates.mk v.asIdeal) :=
    Associates.irreducible_mk.mpr v.prime.irreducible
  have hcount : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(p : 𝓞 ℚ)})).factors = 1 := by
    rw [hspan]
    exact Associates.count_self hirr
  rw [hcount]
  rfl

/-- The two `Algebra ℚ (v.adicCompletion ℚ)` instances agree by uniqueness of ring homs from `ℚ`. -/
private lemma algebra_rat_adicCompletion_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    (DivisionRing.toRatAlgebra : Algebra ℚ (v.adicCompletion ℚ)) =
      HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v := by
  apply Algebra.algebra_ext
  intro q
  exact congrFun (congrArg DFunLike.coe (Subsingleton.elim
    (@algebraMap ℚ (v.adicCompletion ℚ) _ _ DivisionRing.toRatAlgebra)
    (@algebraMap ℚ (v.adicCompletion ℚ) _ _ (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v)))) q

/-- For `v : HeightOneSpectrum (𝓞 ℚ)`, `Valued.v (algebraMap ℚ (v.adicCompletion ℚ) x) = v.valuation ℚ x`. -/
private lemma valued_algebraMap_eq (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    Valued.v (algebraMap ℚ (v.adicCompletion ℚ) x) = v.valuation ℚ x := by
  have h : algebraMap ℚ (v.adicCompletion ℚ) x =
      @algebraMap ℚ (v.adicCompletion ℚ) _ _ (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v) x :=
    congrFun (congrArg DFunLike.coe (Subsingleton.elim _ _)) x
  rw [h]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

/-- For `v : HeightOneSpectrum (𝓞 ℚ)`, `Valued.v (x : v.adicCompletion ℚ) = v.valuation ℚ x` for `x : ℚ`. -/
private lemma valued_ratCast_eq (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    Valued.v (x : v.adicCompletion ℚ) = v.valuation ℚ x := by
  have h1 : (x : v.adicCompletion ℚ) = algebraMap ℚ (v.adicCompletion ℚ) x :=
    (map_ratCast (algebraMap ℚ (v.adicCompletion ℚ)) x).symm
  rw [h1, valued_algebraMap_eq]

/-- In `R = v.adicCompletionIntegers ℚ`, `p = Ideal.absNorm v.asIdeal` has DVR valuation `exp(-1)`. -/
private lemma dvr_val_prime_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      (Ideal.absNorm v.asIdeal : v.adicCompletion ℚ) =
      WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
  set R := v.adicCompletionIntegers ℚ
  set L := v.adicCompletion ℚ
  set p := Ideal.absNorm v.asIdeal
  have hp : p.Prime := rat_absNorm_prime v
  have hvp_val : Valued.v (p : L) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
    have h1 : (p : L) = algebraMap ℚ L (p : ℚ) := by simp
    rw [h1, valued_algebraMap_eq v (p : ℚ), rat_val_prime_eq v]
  let pR : R := ⟨(p : L), by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hvp_val]
    exact WithZero.coe_le_coe.mpr (by decide : (-1 : ℤ) ≤ 0)⟩
  have hpR_span : IsLocalRing.maximalIdeal R = Ideal.span {pR} := by
    apply le_antisymm
    · intro x hx
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at hx
      have hx_lt : Valued.v (x : L) < 1 := lt_of_le_of_ne x.2 hx
      have hdiv_le : Valued.v ((x : L) / (p : L)) ≤ 1 := by
        rw [map_div₀, hvp_val]
        by_cases hx0 : (x : L) = 0
        · simp [hx0]
        · have hvx_ne : Valued.v (x : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr hx0
          obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hvx_ne
          rw [← hk] at hx_lt ⊢
          have hk_lt : Multiplicative.toAdd k < 0 := WithZero.coe_lt_coe.mp hx_lt
          rw [← WithZero.coe_div]
          apply WithZero.coe_le_coe.mpr
          change Multiplicative.toAdd (k / Multiplicative.ofAdd (-1 : ℤ)) ≤ 0
          rw [toAdd_div, toAdd_ofAdd]; omega
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨(x : L) / (p : L), hdiv_le⟩, ?_⟩
      apply Subtype.ext
      change (x : L) = (p : L) * ((x : L) / (p : L))
      exact (mul_div_cancel₀ _ (by exact_mod_cast hp.ne_zero)).symm
    · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
      change Valued.v (p : L) ≠ 1
      rw [hvp_val]; exact (WithZero.coe_lt_coe.mpr (by decide : (-1 : ℤ) < 0)).ne
  have hpR_ne : pR ≠ 0 := fun h0 => by
    have : (p : L) = 0 := congrArg Subtype.val h0
    exact (by exact_mod_cast hp.ne_zero : (p : L) ≠ 0) this
  have h1 : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R L pR) =
      (IsDiscreteValuationRing.maximalIdeal R).intValuation pR :=
    HeightOneSpectrum.valuation_of_algebraMap (IsDiscreteValuationRing.maximalIdeal R) pR
  change HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R L pR) = _
  rw [h1, HeightOneSpectrum.intValuation_if_neg _ hpR_ne]
  congr 1
  have hspan_eq : Ideal.span {pR} = (IsDiscreteValuationRing.maximalIdeal R).asIdeal := hpR_span.symm
  have hirr : Irreducible (Associates.mk (IsDiscreteValuationRing.maximalIdeal R).asIdeal) :=
    Associates.irreducible_mk.mpr (IsDiscreteValuationRing.maximalIdeal R).prime.irreducible
  have hcount : (Associates.mk (IsDiscreteValuationRing.maximalIdeal R).asIdeal).count
      (Associates.mk (Ideal.span {pR})).factors = 1 := by
    rw [hspan_eq]; exact Associates.count_self hirr
  rw [hcount]; rfl

/-- Relating `HeightOneSpectrum.valuation L (maximalIdeal R)` to `Valued.v` on `L = v.adicCompletion ℚ`. -/
private lemma dvr_val_le_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (x : v.adicCompletion ℚ) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) x ≤ 1 ↔
      Valued.v x ≤ 1 := by
  constructor
  · intro h
    have hall : ∀ w : HeightOneSpectrum (v.adicCompletionIntegers ℚ),
        w.valuation (v.adicCompletion ℚ) x ≤ 1 := by
      intro w
      have hw : w = IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ) :=
        HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal w.isMaximal)
      exact hw ▸ h
    obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := v.adicCompletionIntegers ℚ) (K := v.adicCompletion ℚ) x hall
    rw [← hr]; exact r.2
  · intro h
    have hx_mem : x ∈ v.adicCompletionIntegers ℚ :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (K := ℚ) (v := v)).mpr h
    have hval : algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) ⟨x, hx_mem⟩ = x := rfl
    rw [← hval]
    exact HeightOneSpectrum.valuation_le_one
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) ⟨x, hx_mem⟩

private lemma dvr_val_lt_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (x : v.adicCompletion ℚ) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) x < 1 ↔
      Valued.v x < 1 := by
  constructor
  · intro h
    have hle : Valued.v x ≤ 1 := (dvr_val_le_one_iff v x).mp h.le
    have hx_mem : x ∈ v.adicCompletionIntegers ℚ :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (K := ℚ) (v := v)).mpr hle
    have hmem : (⟨x, hx_mem⟩ : v.adicCompletionIntegers ℚ) ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) := by
      have h1 := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
        (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
        (⟨x, hx_mem⟩ : v.adicCompletionIntegers ℚ)
      have h2 : (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).intValuation
          ⟨x, hx_mem⟩ < 1 := by
        rw [← h1]; exact h
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem
        (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) ⟨x, hx_mem⟩).mp h2
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at hmem
    exact lt_of_le_of_ne hle hmem
  · intro h
    have hx_mem : x ∈ v.adicCompletionIntegers ℚ :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (K := ℚ) (v := v)).mpr h.le
    have hmem : (⟨x, hx_mem⟩ : v.adicCompletionIntegers ℚ) ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
      exact h.ne
    have h2 := (HeightOneSpectrum.intValuation_lt_one_iff_mem
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) ⟨x, hx_mem⟩).mpr hmem
    have h1 := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      (⟨x, hx_mem⟩ : v.adicCompletionIntegers ℚ)
    exact h1 ▸ h2

private lemma dvr_val_eq_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (x : v.adicCompletion ℚ) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) x = 1 ↔
      Valued.v x = 1 := by
  constructor
  · intro h
    have h1 := (dvr_val_le_one_iff v x).mp h.le
    have h2 : ¬ Valued.v x < 1 := mt (dvr_val_lt_one_iff v x).mpr (by rw [h]; exact lt_irrefl 1)
    exact le_antisymm h1 (not_lt.mp h2)
  · intro h
    have h1 := (dvr_val_le_one_iff v x).mpr h.le
    have h2 : ¬ HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) x < 1 :=
      mt (dvr_val_lt_one_iff v x).mp (by rw [h]; exact lt_irrefl 1)
    exact le_antisymm h1 (not_lt.mp h2)

/-- For any integer `m : ℤ`, `Valued.v (m : v.adicCompletion ℚ) < 1 ↔ (Ideal.absNorm v.asIdeal : ℤ) ∣ m`. -/
private lemma valued_intCast_lt_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℤ) :
    Valued.v (m : v.adicCompletion ℚ) < 1 ↔ (Ideal.absNorm v.asIdeal : ℤ) ∣ m := by
  set p := Ideal.absNorm v.asIdeal
  have h1 : (m : v.adicCompletion ℚ) = algebraMap ℚ (v.adicCompletion ℚ) (m : ℚ) := by simp
  rw [h1, valued_algebraMap_eq v (m : ℚ)]
  have h2 : (m : ℚ) = algebraMap (𝓞 ℚ) ℚ (m : 𝓞 ℚ) := by simp
  rw [h2, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem,
    rat_heightOne_asIdeal_eq_span v, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have hcQ : (m : ℚ) = (p : ℚ) * (c : ℚ) := by
      have := congrArg (algebraMap (𝓞 ℚ) ℚ) hc
      simpa [p] using this
    have hcZ : ∃ k : ℤ, (c : ℚ) = (k : ℚ) := by
      have hint : IsIntegral ℤ (c : ℚ) := c.2
      exact ⟨(IsIntegrallyClosed.isIntegral_iff.mp hint).choose,
        (IsIntegrallyClosed.isIntegral_iff.mp hint).choose_spec.symm⟩
    obtain ⟨k, hk⟩ := hcZ
    refine ⟨k, ?_⟩
    have : (m : ℚ) = ((p : ℤ) * k : ℤ) := by
      rw [hcQ, hk]; push_cast; ring
    exact_mod_cast this
  · rintro ⟨k, hk⟩
    refine ⟨(k : 𝓞 ℚ), ?_⟩
    have : (m : 𝓞 ℚ) = (p : 𝓞 ℚ) * (k : 𝓞 ℚ) := by exact_mod_cast hk
    simpa [p] using this

/-- For any integer `m : ℤ`, `Valued.v (m : v.adicCompletion ℚ) ≤ 1`. -/
private lemma valued_intCast_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℤ) :
    Valued.v (m : v.adicCompletion ℚ) ≤ 1 := by
  have h1 : (m : v.adicCompletion ℚ) = algebraMap ℚ (v.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ (m : 𝓞 ℚ)) := by simp
  rw [h1, valued_algebraMap_eq, HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_le_one v (m : 𝓞 ℚ)

/-- For any rational `q : ℚ` with `¬ p ∣ q.den`, `Valued.v (q : v.adicCompletion ℚ) ≤ 1`. -/

private lemma coeff_inv_quad_twist {a q χ : ℤ} (hχ : χ ^ 2 = 1) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit ((1 - C (χ * a) * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) =
      χ ^ k * PowerSeries.coeff k (PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) := by
  obtain ⟨hc0, hc1, hrec⟩ := coeff_inv_quad_recurrence a q
  obtain ⟨hd0, hd1, hrec'⟩ := coeff_inv_quad_recurrence (χ * a) q
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · rw [hd0, hc0]; simp
    · rw [hd1, hc1]; simp
    · rw [hrec' k, hrec k, ih (k + 1) (by omega), ih k (by omega)]
      set c1 := PowerSeries.coeff (k + 1) (PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1)
      set c0 := PowerSeries.coeff k (PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1)
      have h1 : χ ^ (k + 2) = χ ^ 2 * χ ^ k := by ring
      have h2 : χ ^ (k + 2) = χ * χ ^ (k + 1) := by ring
      calc χ * a * (χ ^ (k + 1) * c1) - q * (χ ^ k * c0)
          = (χ * χ ^ (k + 1)) * (a * c1) - χ ^ k * (q * c0) := by ring
        _ = χ ^ (k + 2) * (a * c1) - χ ^ k * (q * c0) := by rw [← h2]
        _ = χ ^ k * (a * c1 - q * c0) := by rw [h1, hχ, one_mul]; ring
        _ = χ ^ (k + 2) * (a * c1 - q * c0) := by rw [h1, hχ, one_mul]

/-- Completely multiplicative pointwise multiplication distributes over Dirichlet convolution. -/
private lemma pmul_dirichlet_mul {χ : ArithmeticFunction ℤ}
    (_hχ1 : χ 1 = 1) (hχm : ∀ m n, χ (m * n) = χ m * χ n)
    (f g : ArithmeticFunction ℤ) (n : ℕ) :
    χ n * (f * g) n = (ArithmeticFunction.pmul χ f * ArithmeticFunction.pmul χ g) n := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
  simp only [ArithmeticFunction.pmul_apply]
  rw [← hmul, hχm x.1 x.2]
  ring

private lemma pmul_finset_prod {ι : Type*} (s : Finset ι) {χ : ArithmeticFunction ℤ}
    (hχ1 : χ 1 = 1) (hχm : ∀ m n, χ (m * n) = χ m * χ n)
    (f : ι → ArithmeticFunction ℤ) :
    ArithmeticFunction.pmul χ (∏ v ∈ s, f v) = ∏ v ∈ s, ArithmeticFunction.pmul χ (f v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext n
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [ArithmeticFunction.pmul_apply, hχ1]
    · simp [ArithmeticFunction.pmul_apply, ArithmeticFunction.one_apply_ne hn1]
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv, ← ih]
    ext n
    exact pmul_dirichlet_mul hχ1 hχm (f v) (∏ w ∈ s, f w) n

/- ### Part 4: Legendre point-count twist over `ZMod p` (odd prime `p`) -/

private lemma card_sq_eq_legendre {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = c)).card : ℤ) = 1 + legendreSym p c.val := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by norm_num) h; have := hp.two_le; omega
  have hc_cast : ((c.val : ℤ) : ZMod p) = c := by simp
  by_cases hc0 : c = 0
  · subst hc0
    have hset : Finset.univ.filter (fun y : ZMod p => y ^ 2 = 0) = {0} := by ext y; simp
    rw [hset, Finset.card_singleton]
    simp
  · by_cases hsq : IsSquare c
    · obtain ⟨y, hy⟩ := hsq
      have hy2 : y ^ 2 = c := by rw [sq, hy]
      have hy_ne : y ≠ 0 := fun h0 => hc0 (by rw [← hy2, h0, zero_pow (by norm_num)])
      have hset : Finset.univ.filter (fun z : ZMod p => z ^ 2 = c) = {y, -y} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hy2]
        exact sq_eq_sq_iff_eq_or_eq_neg
      rw [hset, Finset.card_pair]
      · have hleg : legendreSym p c.val = 1 :=
          (legendreSym.eq_one_iff p (by rwa [hc_cast])).mpr (by rw [hc_cast]; exact ⟨y, hy⟩)
        rw [hleg]; norm_num
      · intro heq
        have h2y : (2 : ZMod p) * y = 0 := by
          calc (2 : ZMod p) * y = y + y := by ring
            _ = y + -y := by conv_rhs => rw [← heq]
            _ = 0 := add_neg_cancel y
        exact (mul_eq_zero.mp h2y).elim h2ne hy_ne
    · have hset : Finset.univ.filter (fun z : ZMod p => z ^ 2 = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z _ hz; exact hsq ⟨z, by rw [← sq, hz]⟩
      rw [hset, Finset.card_empty]
      have hleg : legendreSym p c.val = -1 :=
        (legendreSym.eq_neg_one_iff p).mpr (by rwa [hc_cast])
      rw [hleg]; norm_num


/- ### Part 3: Congruent-number point counts, Gauss-sum shift, and 1/8 phase -/

private lemma coeff_inv_zero_odd (q : ℤ) (r : ℕ) :
    PowerSeries.coeff (2 * r + 1)
      (PowerSeries.invOfUnit ((1 - C (0 : ℤ) * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) = 0 := by
  obtain ⟨_, hc1, hrec⟩ := coeff_inv_quad_recurrence 0 q
  induction r with
  | zero => simpa using hc1
  | succ r ih =>
    have h := hrec (2 * r + 1)
    have hidx : 2 * r + 1 + 2 = 2 * (r + 1) + 1 := by omega
    rw [hidx] at h
    rw [h, zero_mul, zero_sub, ih, mul_zero, neg_zero]

private lemma card_congruent_zmod_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p)
    (hc : c ≠ 0) :
    let W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -c, 0⟩
    (Nat.card W.toAffine.Point : ℤ) =
      (p : ℤ) + 1 + ∑ x : ZMod p, legendreSym p (x ^ 3 - c * x).val := by
  intro W
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by norm_num) h; have := hp.two_le; omega
  have hW_ell : W.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    have hΔ : W.Δ = 64 * c ^ 3 := by
      simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    rw [hΔ]
    have h64 : (64 : ZMod p) = 2 ^ 6 := by norm_num
    rw [h64]
    exact mul_ne_zero (pow_ne_zero 6 h2ne) (pow_ne_zero 3 hc)
  let g : ZMod p → ZMod p := fun x => x ^ 3 - c * x
  let Sol : Finset (ZMod p × ZMod p) := Finset.univ.filter (fun q => q.2 ^ 2 = g q.1)
  have hbij : W.toAffine.Point ≃ Option {q : ZMod p × ZMod p // q ∈ Sol} :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨(x, y), by
            simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 := (Affine.equation_iff ..).mp h.left
            dsimp only [W, g] at h1 ⊢
            linear_combination h1⟩
      invFun := fun o => match o with
        | none => .zero
        | some ⟨(x, y), hy⟩ => .some x y
            (W.toAffine.equation_iff_nonsingular.mp <| by
              rw [Affine.equation_iff]
              have hy' : y ^ 2 = g x := (Finset.mem_filter.mp hy).2
              dsimp only [W, g] at hy' ⊢
              linear_combination hy')
      left_inv := fun P => by cases P <;> rfl
      right_inv := fun o => by rcases o with _ | ⟨⟨x, y⟩, hy⟩ <;> rfl }
  have hcard : Nat.card W.toAffine.Point = 1 + Sol.card := by
    rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_coe, add_comm]
  have hSol : (Sol.card : ℤ) = ∑ x : ZMod p, (1 + legendreSym p (g x).val) := by
    have hpart : Sol.card = ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = g x)).card := by
      have h1 : Sol = Finset.univ.biUnion (fun x : ZMod p =>
          (Finset.univ.filter (fun y : ZMod p => y ^ 2 = g x)).map
            ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨x, y⟩
        simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        exact ⟨fun h => ⟨x, y, h, rfl⟩, fun ⟨_, _, h, heq⟩ => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h⟩
      rw [h1, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => Finset.card_map _
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨_, _, h1'⟩ := h1
        obtain ⟨_, _, h2'⟩ := h2
        exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    rw [hpart, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ => card_sq_eq_legendre hp2 (g x)
  rw [hcard, Nat.cast_add, Nat.cast_one, hSol, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring

private lemma legendreSym_eq_of_zmod_eq {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (h : (a : ZMod p) = (b : ZMod p)) : legendreSym p a = legendreSym p b := by
  have hmod : a % (p : ℤ) = b % (p : ℤ) :=
    (ZMod.intCast_eq_intCast_iff a b p).mp h
  rw [legendreSym.mod p a, legendreSym.mod p b, hmod]

private lemma ap_congruent_3mod4_zero {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (c : ZMod p)
    (hc : c ≠ 0) :
    let W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -c, 0⟩
    (p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ) = 0 := by
  intro W
  have hp2 : p ≠ 2 := by omega
  have hcard := card_congruent_zmod_eq hp2 c hc
  change (Nat.card W.toAffine.Point : ℤ) = _ at hcard
  have hsum0 : ∑ x : ZMod p, legendreSym p (x ^ 3 - c * x).val = 0 := by
    have hneg1 : legendreSym p (-1) = -1 := by
      rw [legendreSym.at_neg_one hp2]
      have hz : (p : ZMod 4) = 3 := by
        rw [← Nat.mod_add_div p 4, hp4]; push_cast; simp [show (4 : ZMod 4) = 0 by decide]
      rw [hz]; decide
    have hshift : ∑ x : ZMod p, legendreSym p (x ^ 3 - c * x).val =
        ∑ x : ZMod p, legendreSym p ((-x) ^ 3 - c * (-x)).val :=
      (Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun _ => rfl)).symm
    have hterm : ∀ x : ZMod p, legendreSym p ((-x) ^ 3 - c * (-x)).val =
        -legendreSym p (x ^ 3 - c * x).val := by
      intro x
      have h1 : (-x) ^ 3 - c * (-x) = -(x ^ 3 - c * x) := by ring
      rw [h1]
      have h2 : (((-(x ^ 3 - c * x)).val : ℤ) : ZMod p) =
          (((-1 : ℤ) * ((x ^ 3 - c * x).val : ℤ) : ℤ) : ZMod p) := by
        push_cast; simp
      rw [legendreSym_eq_of_zmod_eq h2, legendreSym.mul, hneg1]; ring
    have hneg : ∑ x : ZMod p, legendreSym p (x ^ 3 - c * x).val =
        -(∑ x : ZMod p, legendreSym p (x ^ 3 - c * x).val) := by
      conv_lhs => rw [hshift]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => hterm x
    linarith
  linarith

private lemma ap_congruent_twist_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ)
    (hpn : ¬ p ∣ n) :
    let W1 : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -1, 0⟩
    let Wn : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -((n : ZMod p) ^ 2), 0⟩
    (p : ℤ) + 1 - (Nat.card Wn.toAffine.Point : ℤ) =
      legendreSym p (n : ℤ) * ((p : ℤ) + 1 - (Nat.card W1.toAffine.Point : ℤ)) := by
  intro W1 Wn
  have hn_ne : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpn
  have h1 := card_congruent_zmod_eq hp2 (1 : ZMod p) one_ne_zero
  have hn := card_congruent_zmod_eq hp2 ((n : ZMod p) ^ 2) (pow_ne_zero 2 hn_ne)
  change (Nat.card W1.toAffine.Point : ℤ) = _ at h1
  change (Nat.card Wn.toAffine.Point : ℤ) = _ at hn
  have hsum : ∑ x : ZMod p, legendreSym p (x ^ 3 - (n : ZMod p) ^ 2 * x).val =
      legendreSym p (n : ℤ) * ∑ u : ZMod p, legendreSym p (u ^ 3 - 1 * u).val := by
    rw [Finset.mul_sum]
    have hshift : ∑ x : ZMod p, legendreSym p (x ^ 3 - (n : ZMod p) ^ 2 * x).val =
        ∑ u : ZMod p, legendreSym p (((n : ZMod p) * u) ^ 3 - (n : ZMod p) ^ 2 * ((n : ZMod p) * u)).val :=
      (Fintype.sum_equiv (Equiv.mulLeft₀ (n : ZMod p) hn_ne) _ _ (fun _ => rfl)).symm
    rw [hshift]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hz : (((((n : ZMod p) * u) ^ 3 - (n : ZMod p) ^ 2 * ((n : ZMod p) * u)).val : ℤ) : ZMod p) =
        (((n : ℤ) ^ 3 * ((u ^ 3 - 1 * u).val : ℤ) : ℤ) : ZMod p) := by
      push_cast; simp; ring
    have hpow3 : legendreSym p ((n : ℤ) ^ 3) = legendreSym p (n : ℤ) ^ 3 := by
      rw [show (n : ℤ) ^ 3 = (n : ℤ) * ((n : ℤ) * (n : ℤ)) by ring, legendreSym.mul, legendreSym.mul]; ring
    rw [legendreSym_eq_of_zmod_eq hz, legendreSym.mul, hpow3]
    have hsq : legendreSym p (n : ℤ) ^ 2 = 1 :=
      legendreSym.sq_one p (by simpa using hn_ne)
    calc legendreSym p (n : ℤ) ^ 3 * legendreSym p (u ^ 3 - 1 * u).val
        = legendreSym p (n : ℤ) ^ 2 * (legendreSym p (n : ℤ) * legendreSym p (u ^ 3 - 1 * u).val) := by ring
      _ = legendreSym p (n : ℤ) * legendreSym p (u ^ 3 - 1 * u).val := by rw [hsq, one_mul]
  linear_combination -hn + legendreSym p (n : ℤ) * h1 - hsum

/-- Euler's criterion: the explicit character `χ p x` in `H3` equals `legendreSym p x.val` for odd prime `p`. -/
private lemma chi_eq_legendreSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : Fin p) :
    (if (x.val : ZMod p) = 0 then (0 : ℤ)
      else if (x.val : ZMod p) ^ (p / 2) = 1 then 1 else -1) =
    legendreSym p (x.val : ℤ) := by
  have hp : p.Prime := Fact.out
  by_cases hx0 : (x.val : ZMod p) = 0
  · rw [if_pos hx0]
    have : ((x.val : ℤ) : ZMod p) = 0 := by simpa using hx0
    exact (legendreSym.eq_zero_iff p _).mpr this |>.symm
  · rw [if_neg hx0]
    have hx_ne : ((x.val : ℤ) : ZMod p) ≠ 0 := by simpa using hx0
    have hpow := legendreSym.eq_pow p (x.val : ℤ)
    have hcast : ((x.val : ℤ) : ZMod p) = (x.val : ZMod p) := by simp
    rw [hcast] at hpow
    rcases legendreSym.eq_one_or_neg_one p hx_ne with h1 | hm1
    · rw [h1] at hpow ⊢
      have h1' : (x.val : ZMod p) ^ (p / 2) = 1 := by simpa using hpow.symm
      rw [if_pos h1']
    · rw [hm1] at hpow ⊢
      have hm1' : (x.val : ZMod p) ^ (p / 2) ≠ 1 := by
        intro h1'
        rw [h1'] at hpow
        have h20 : (2 : ZMod p) = 0 := by
          have : (-1 : ZMod p) = 1 := by simpa using hpow
          linear_combination -this
        rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at h20
        have := Nat.le_of_dvd (by norm_num) h20; have := hp.two_le; omega
      rw [if_neg hm1']

/-- Sum of `legendreSym p x` over `x : ZMod p` vanishes for any odd prime `p`. -/
private lemma sum_legendreSym_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ x : ZMod p, legendreSym p (x.val : ℤ) = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare hchar
  have hg_leg : legendreSym p (g.val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff p]; simpa using hg
  have hg_ne : g ≠ 0 := fun h0 => hg ⟨0, by simp [h0]⟩
  have hshift : ∑ x : ZMod p, legendreSym p (x.val : ℤ) =
      ∑ x : ZMod p, legendreSym p ((g * x).val : ℤ) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ g hg_ne) _ _ (fun _ => rfl)).symm
  have hterm : ∀ x : ZMod p, legendreSym p ((g * x).val : ℤ) = -legendreSym p (x.val : ℤ) := by
    intro x
    have hz : (((g * x).val : ℤ) : ZMod p) = (((g.val : ℤ) * (x.val : ℤ) : ℤ) : ZMod p) := by
      push_cast; simp
    rw [legendreSym_eq_of_zmod_eq hz, legendreSym.mul, hg_leg]; ring
  have hsum_neg : ∑ x : ZMod p, legendreSym p (x.val : ℤ) =
      -(∑ x : ZMod p, legendreSym p (x.val : ℤ)) := by
    conv_lhs => rw [hshift]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => hterm x
  linarith

/-- Gauss-sum shift identity for an odd prime `p` and any `k : ℕ`. -/
private lemma gauss_sum_shift {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    let χ : Fin p → ℤ := fun x =>
      if (x.val : ZMod p) = 0 then 0 else if (x.val : ZMod p) ^ (p / 2) = 1 then 1 else -1
    (∑ x : Fin p, (χ x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((x.val : ℚ) / p : ℚ) : ℂ))) =
      (jacobiSym (k : ℤ) p : ℂ) *
        (∑ x : Fin p, (χ x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x.val : ℚ) / p : ℚ) : ℂ))) := by
  intro χ
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- Rewrite `exp(2πi k (x/p))` using periodicity mod `p`
  have hexp_mod : ∀ a b : ℕ, a % p = b % p →
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (p : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((b : ℂ) / (p : ℂ))) := by
    intro a b hab
    have hdiv : ((a : ℤ) - (b : ℤ)) = (p : ℤ) * (((a / p : ℕ) : ℤ) - ((b / p : ℕ) : ℤ)) := by
      have ha : (a : ℤ) = (p : ℤ) * (a / p : ℕ) + (a % p : ℕ) := by
        exact_mod_cast (Nat.div_add_mod a p).symm
      have hb : (b : ℤ) = (p : ℤ) * (b / p : ℕ) + (b % p : ℕ) := by
        exact_mod_cast (Nat.div_add_mod b p).symm
      rw [hab] at ha
      linarith
    have hdiff : 2 * Real.pi * Complex.I * ((a : ℂ) / (p : ℂ)) -
        2 * Real.pi * Complex.I * ((b : ℂ) / (p : ℂ)) =
        (((a / p : ℕ) : ℤ) - ((b / p : ℕ) : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
      have hdivC : (a : ℂ) - (b : ℂ) = (p : ℂ) * ((((a / p : ℕ) : ℤ) - ((b / p : ℕ) : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast hdiv
      calc 2 * Real.pi * Complex.I * ((a : ℂ) / (p : ℂ)) - 2 * Real.pi * Complex.I * ((b : ℂ) / (p : ℂ))
          = 2 * Real.pi * Complex.I * (((a : ℂ) - (b : ℂ)) / (p : ℂ)) := by ring
        _ = 2 * Real.pi * Complex.I * (((((a / p : ℕ) : ℤ) - ((b / p : ℕ) : ℤ) : ℤ) : ℂ)) := by
            rw [hdivC, mul_div_cancel_left₀ _ hpC]
        _ = _ := by ring
    rw [← sub_eq_zero]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (p : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * ((b : ℂ) / (p : ℂ))) *
        Complex.exp ((((a / p : ℕ) : ℤ) - ((b / p : ℕ) : ℤ) : ℤ) * (2 * Real.pi * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; linear_combination hdiff
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]
  let finToZMod : Fin p ≃ ZMod p :=
    { toFun := fun x => (x.val : ZMod p)
      invFun := fun y => ⟨y.val, ZMod.val_lt y⟩
      left_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.2)
      right_inv := fun y => ZMod.natCast_zmod_val y }
  have hchi : ∀ x : Fin p, χ x = legendreSym p (x.val : ℤ) := fun x => chi_eq_legendreSym hp2 x
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  by_cases hpk : p ∣ k
  · have hleg0 : legendreSym p (k : ℤ) = 0 := by
      rw [legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hpk
    rw [hleg0, Int.cast_zero, zero_mul]
    have hexp1 : ∀ x : Fin p,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((x.val : ℚ) / p : ℚ) : ℂ)) = 1 := by
      intro x
      have h1 : 2 * Real.pi * Complex.I * (k : ℂ) * (((x.val : ℚ) / p : ℚ) : ℂ) =
          2 * Real.pi * Complex.I * (((k * x.val : ℕ) : ℂ) / (p : ℂ)) := by
        push_cast; ring
      rw [h1, hexp_mod (k * x.val) 0 (by rw [Nat.zero_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hpk, zero_mul, Nat.zero_mod])]
      simp
    have hsum : (∑ x : Fin p, (χ x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((x.val : ℚ) / p : ℚ) : ℂ))) =
        ((∑ x : Fin p, legendreSym p (x.val : ℤ) : ℤ) : ℂ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hexp1 x, mul_one, hchi x]
    rw [hsum]
    have hzero : ∑ x : Fin p, legendreSym p (x.val : ℤ) = 0 := by
      have heq : (∑ x : Fin p, legendreSym p (x.val : ℤ)) = ∑ x : ZMod p, legendreSym p (x.val : ℤ) := by
        refine Fintype.sum_equiv finToZMod _ _ fun x => ?_
        dsimp only [finToZMod, Equiv.coe_fn_mk]
        rw [ZMod.val_natCast_of_lt x.2]
      rw [heq]; exact sum_legendreSym_eq_zero hp2
    rw [hzero, Int.cast_zero]
  · have hk_ne : (k : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpk
    have hk_sq : legendreSym p (k : ℤ) ^ 2 = 1 :=
      legendreSym.sq_one p (by simpa using hk_ne)
    -- Transport both sums to `ZMod p`
    have hLHS : (∑ x : Fin p, (χ x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((x.val : ℚ) / p : ℚ) : ℂ))) =
        ∑ x : ZMod p, (legendreSym p (x.val : ℤ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((k * x.val : ℕ) : ℂ) / (p : ℂ))) := by
      refine Fintype.sum_equiv finToZMod _ _ fun x => ?_
      rw [hchi x]
      dsimp only [finToZMod, Equiv.coe_fn_mk]
      rw [ZMod.val_natCast_of_lt x.2]; congr 2; push_cast; ring
    have hRHS : (∑ x : Fin p, (χ x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x.val : ℚ) / p : ℚ) : ℂ))) =
        ∑ y : ZMod p, (legendreSym p (y.val : ℤ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((y.val : ℂ) / (p : ℂ))) := by
      refine Fintype.sum_equiv finToZMod _ _ fun x => ?_
      rw [hchi x]
      dsimp only [finToZMod, Equiv.coe_fn_mk]
      rw [ZMod.val_natCast_of_lt x.2]; congr 2; push_cast; ring
    rw [hLHS, hRHS, Finset.mul_sum]
    have hbij : (∑ y : ZMod p, (legendreSym p (k : ℤ) : ℂ) *
          ((legendreSym p (y.val : ℤ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((y.val : ℂ) / (p : ℂ))))) =
        ∑ x : ZMod p, (legendreSym p (k : ℤ) : ℂ) *
          ((legendreSym p (((k : ZMod p) * x).val : ℤ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((((k : ZMod p) * x).val : ℂ) / (p : ℂ)))) :=
      (Fintype.sum_equiv (Equiv.mulLeft₀ (k : ZMod p) hk_ne) _ _ (fun _ => rfl)).symm
    rw [hbij]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hmod_eq : ((k : ZMod p) * x).val % p = (k * x.val) % p := by
      rw [Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    rw [hexp_mod ((k : ZMod p) * x).val (k * x.val) hmod_eq]
    have hleg_eq : legendreSym p (k : ℤ) * legendreSym p (((k : ZMod p) * x).val : ℤ) =
        legendreSym p (x.val : ℤ) := by
      have hz : ((((k : ZMod p) * x).val : ℤ) : ZMod p) = (((k : ℤ) * (x.val : ℤ) : ℤ) : ZMod p) := by
        push_cast; simp
      rw [legendreSym_eq_of_zmod_eq hz, legendreSym.mul]
      calc legendreSym p (k : ℤ) * (legendreSym p (k : ℤ) * legendreSym p (x.val : ℤ))
          = legendreSym p (k : ℤ) ^ 2 * legendreSym p (x.val : ℤ) := by ring
        _ = legendreSym p (x.val : ℤ) := by rw [hk_sq, one_mul]
    rw [← mul_assoc, ← Int.cast_mul, hleg_eq]

/-- For `k % 4 = 1`, `exp(2πi k / 8) = exp(2πi / 8) * jacobiSym 2 k`. -/
private lemma phase_one_eighth_of_mod_four_eq_one (k : ℕ) (hk4 : k % 4 = 1) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((1 / 8 : ℚ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((1 / 8 : ℚ) : ℂ)) * (jacobiSym 2 k : ℂ) := by
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two hk_odd]
  have hk8 : k % 8 = 1 ∨ k % 8 = 5 := by omega
  rcases hk8 with h1 | h5
  · have hz : (k : ZMod 8) = 1 := by
      rw [← Nat.mod_add_div k 8, h1]; push_cast; simp [show (8 : ZMod 8) = 0 by decide]
    rw [hz, show ZMod.χ₈ 1 = 1 by decide, Int.cast_one, mul_one]
    have hdecomp : (k : ℂ) = 8 * ((k / 8 : ℕ) : ℂ) + 1 := by
      have := Nat.div_add_mod k 8; rw [h1] at this; exact_mod_cast this.symm
    have harg : 2 * Real.pi * Complex.I * (k : ℂ) * ((1 / 8 : ℚ) : ℂ) =
        2 * Real.pi * Complex.I * ((1 / 8 : ℚ) : ℂ) + ((k / 8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hdecomp]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · have hz : (k : ZMod 8) = 5 := by
      rw [← Nat.mod_add_div k 8, h5]; push_cast; simp [show (8 : ZMod 8) = 0 by decide]
    rw [hz, show ZMod.χ₈ 5 = -1 by decide, Int.cast_neg, Int.cast_one]
    have hdecomp : (k : ℂ) = 8 * ((k / 8 : ℕ) : ℂ) + 5 := by
      have := Nat.div_add_mod k 8; rw [h5] at this; exact_mod_cast this.symm
    have harg : 2 * Real.pi * Complex.I * (k : ℂ) * ((1 / 8 : ℚ) : ℂ) =
        2 * Real.pi * Complex.I * ((1 / 8 : ℚ) : ℂ) + Real.pi * Complex.I +
          ((k / 8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hdecomp]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one,
      Complex.exp_pi_mul_I]

/- ### Part 4: Main theorem closing `H3` -/

-- Main theorem proving `H3` of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H2.R2`.
set_option maxHeartbeats 800000 in
theorem congruent_gauss_twist :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R2.H3 := by
  intro n hsq hn8
  let E1 : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  let En : WeierstrassCurve ℚ := ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩
  let qrat : ℚ := if n % 2 = 0 then 1 / 8 else 0
  let n_odd : ℕ := if n % 2 = 0 then n / 2 else n
  let m : List ℕ := n_odd.primeFactorsList
  let phase : ℕ → ℚ → ℂ := fun j r => Complex.exp (2 * Real.pi * Complex.I * (j + 1) * (r : ℂ))
  let χ : (p : ℕ) → Fin p → ℤ := fun p x =>
    if (x.val : ZMod p) = 0 then 0 else if (x.val : ZMod p) ^ (p / 2) = 1 then 1 else -1
  let G : ℕ → ℂ := fun p =>
    ∑ x : Fin p, (χ p x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x.val : ℚ) / p : ℚ) : ℂ))
  let K : ℂ :=
    (if n % 2 = 0 then Complex.exp (2 * Real.pi * Complex.I * ((1 / 8 : ℚ) : ℂ)) else 1) *
      (m.map G).prod
  refine ⟨K, ?_⟩
  have hn_ne0 : n ≠ 0 := hsq.ne_zero
  have hn_odd_ne0 : n_odd ≠ 0 := by
    dsimp only [n_odd]; split_ifs <;> omega
  have hm_prime : ∀ p ∈ m, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hm_odd : ∀ p ∈ m, p ≠ 2 := by
    intro p hp hp2
    have hdvd : p ∣ n_odd := Nat.dvd_of_mem_primeFactorsList hp
    rw [hp2] at hdvd
    dsimp only [n_odd] at hdvd
    split_ifs at hdvd with h2
    · have h4 : 4 ∣ n := by omega
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two) (by simpa [sq] using h4)
    · omega
  have hm_prod : m.prod = n_odd := Nat.prod_primeFactorsList hn_odd_ne0
  have hn_factor : n = (if n % 2 = 0 then 2 else 1) * m.prod := by
    rw [hm_prod]; dsimp only [n_odd]; split_ifs <;> omega
  -- Define completely multiplicative character `ψ : ArithmeticFunction ℤ`
  let ψ : ArithmeticFunction ℤ :=
    ⟨fun k => if k = 0 ∨ k % 2 = 0 then 0
      else (if n % 2 = 0 then jacobiSym 2 k else 1) * (m.map (fun p => jacobiSym (k : ℤ) p)).prod,
      by simp⟩
  have hψ1 : ψ 1 = 1 := by
    simp only [ψ, ArithmeticFunction.coe_mk]
    have h1 : ¬ ((1 : ℕ) = 0 ∨ 1 % 2 = 0) := by omega
    rw [if_neg h1, Nat.cast_one]
    have hprod1 : (m.map (fun p => jacobiSym (1 : ℤ) p)).prod = 1 := by
      refine List.prod_eq_one fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
      exact jacobiSym.one_left p
    rw [hprod1, mul_one]
    split_ifs <;> simp
  have hψm : ∀ a b : ℕ, ψ (a * b) = ψ a * ψ b := by
    intro a b
    by_cases ha : a = 0 ∨ a % 2 = 0
    · have hab : a * b = 0 ∨ (a * b) % 2 = 0 := by
        rcases ha with rfl | h2
        · left; simp
        · right; rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
      simp only [ψ, ArithmeticFunction.coe_mk, if_pos ha, if_pos hab, zero_mul]
    · by_cases hb : b = 0 ∨ b % 2 = 0
      · have hab : a * b = 0 ∨ (a * b) % 2 = 0 := by
          rcases hb with rfl | h2
          · left; simp
          · right; rw [Nat.mul_mod, h2, mul_zero, Nat.zero_mod]
        simp only [ψ, ArithmeticFunction.coe_mk, if_pos hb, if_pos hab, mul_zero]
      · have ha0 : a ≠ 0 := fun h => ha (Or.inl h)
        have hb0 : b ≠ 0 := fun h => hb (Or.inl h)
        have ha2 : a % 2 = 1 := by have : a % 2 ≠ 0 := fun h => ha (Or.inr h); omega
        have hb2 : b % 2 = 1 := by have : b % 2 ≠ 0 := fun h => hb (Or.inr h); omega
        have hab : ¬ (a * b = 0 ∨ (a * b) % 2 = 0) := by
          rintro (h0 | h2)
          · exact (mul_eq_zero.mp h0).elim ha0 hb0
          · rw [Nat.mul_mod, ha2, hb2] at h2; omega
        simp only [ψ, ArithmeticFunction.coe_mk, if_neg ha, if_neg hb, if_neg hab]
        have hlist : ∀ l : List ℕ, (l.map (fun p => jacobiSym ((a * b : ℕ) : ℤ) p)).prod =
            (l.map (fun p => jacobiSym (a : ℤ) p)).prod *
              (l.map (fun p => jacobiSym (b : ℤ) p)).prod := by
          intro l
          induction l with
          | nil => simp
          | cons q qs ih =>
            simp only [List.map_cons, List.prod_cons, ih]
            rw [Nat.cast_mul, jacobiSym.mul_left]
            ring
        rw [hlist m]
        split_ifs
        · rw [jacobiSym.mul_right' 2 ha0 hb0]; ring
        · ring
  -- Local Euler factors of `E1` and `En`
  let fE1 : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ := fun v =>
    (E1.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
  let fEn : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ := fun v =>
    (En.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
  -- Local analysis at every finite place `v` of `ℚ`:
  -- (1) `fEn v = ψ.pmul (fE1 v)` AND (2) `∀ k, fE1 v k ≠ 0 → k % 4 = 1`!
  have hlocal_both : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      fEn v = ArithmeticFunction.pmul ψ (fE1 v) ∧
      ∀ k : ℕ, fE1 v k ≠ 0 → k % 4 = 1 := by
    intro v
    set R := v.adicCompletionIntegers ℚ
    set L := v.adicCompletion ℚ
    set p := Ideal.absNorm v.asIdeal
    have hp : p.Prime := rat_absNorm_prime v
    have hp_gt1 : 1 < p := hp.one_lt
    have hfin : Finite (ResidueField R) := finite_residueField_adicCompletionIntegers v
    let : Fintype (ResidueField R) := Fintype.ofFinite _
    have hcard_eq : Nat.card (ResidueField R) = p := card_residueField_adicCompletionIntegers v
    have hfintype_card : Fintype.card (ResidueField R) = p := by
      rw [← Nat.card_eq_fintype_card, hcard_eq]
    have hE1_Δ : E1.Δ = 64 := by
      simp only [E1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
    have hE1_c4 : E1.c₄ = 48 := by
      simp only [E1, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num
    have hEn_Δ : En.Δ = 64 * (n : ℚ) ^ 6 := by
      simp only [En, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    have hEn_c4 : En.c₄ = 48 * (n : ℚ) ^ 2 := by
      simp only [En, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    have hE1L_ell : (E1.baseChange (v.adicCompletion ℚ)).IsElliptic := by
      refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
      dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_Δ, hE1_Δ]
      exact (map_ne_zero_iff (algebraMap ℚ (v.adicCompletion ℚ)) (algebraMap ℚ (v.adicCompletion ℚ)).injective).mpr (by norm_num)
    have hEnL_ell : (En.baseChange (v.adicCompletion ℚ)).IsElliptic := by
      refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
      dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_Δ, hEn_Δ]
      have hne : (64 : ℚ) * (n : ℚ) ^ 6 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 6 (by exact_mod_cast hn_ne0))
      exact (map_ne_zero_iff (algebraMap ℚ (v.adicCompletion ℚ)) (algebraMap ℚ (v.adicCompletion ℚ)).injective).mpr hne
    have hE1L_int : IsIntegral R (E1.baseChange (v.adicCompletion ℚ)) := by
      apply isIntegral_of_exists_lift R
      · exact ⟨0, by simp [E1, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
      · exact ⟨0, by simp [E1, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
      · exact ⟨0, by simp [E1, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
      · exact ⟨-1, by simp [E1, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
      · exact ⟨0, by simp [E1, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
    have hEnL_int : IsIntegral R (En.baseChange (v.adicCompletion ℚ)) := by
      apply isIntegral_of_exists_lift R
      · exact ⟨0, by simp [En, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
      · exact ⟨0, by simp [En, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
      · exact ⟨0, by simp [En, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
      · exact ⟨-((n : R) ^ 2), by simp [En, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
      · exact ⟨0, by simp [En, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
    -- Helper: if `W` is minimal with `v(W.Δ) < 1` and `v(W.c₄) < 1`, then `W.localEulerFactor R = 1`.
    have hadd_one : ∀ (W : WeierstrassCurve L) [W.IsElliptic] [IsMinimal R W],
        HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) W.Δ < 1 →
        HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) W.c₄ < 1 →
        W.localEulerFactor R = 1 := by
      intro W _ _ hΔlt hc4lt
      set T := W.minimal R
      let C_min := (W.exists_isMinimal R).choose
      have hC_min : C_min • W = T := rfl
      have hT_min : IsMinimal R T := inferInstance
      have hC_min_min : IsMinimal R (C_min • W) := hC_min ▸ hT_min
      obtain ⟨B, hB⟩ := lift_minimal_change (R := R) W C_min
      have hCu_val : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) ((C_min.u⁻¹ : Lˣ) : L) = 1 := by
        have h1 : ((C_min.u⁻¹ : Lˣ) : L) = algebraMap R L ((B.u⁻¹ : Rˣ) : R) := by
          rw [← hB]; simp [VariableChange.map]
        have h2 : (C_min.u : L) = algebraMap R L (B.u : R) := by
          rw [← hB]; simp [VariableChange.map]
        have hle1 := HeightOneSpectrum.valuation_le_one (K := L) (IsDiscreteValuationRing.maximalIdeal R) ((B.u⁻¹ : Rˣ) : R)
        have hle2 := HeightOneSpectrum.valuation_le_one (K := L) (IsDiscreteValuationRing.maximalIdeal R) (B.u : R)
        change HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R L ((B.u⁻¹ : Rˣ) : R)) ≤ 1 at hle1
        change HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R L (B.u : R)) ≤ 1 at hle2
        rw [← h1] at hle1; rw [← h2] at hle2
        have hmul : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) ((C_min.u⁻¹ : Lˣ) : L) *
            HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (C_min.u : L) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        exact le_antisymm hle1 (by
          by_contra hlt; push Not at hlt
          have : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) ((C_min.u⁻¹ : Lˣ) : L) *
              HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (C_min.u : L) < 1 :=
            calc HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) ((C_min.u⁻¹ : Lˣ) : L) *
                  HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (C_min.u : L)
                ≤ HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) ((C_min.u⁻¹ : Lˣ) : L) * 1 :=
                  mul_le_mul_of_nonneg_left hle2 zero_le
              _ = HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) ((C_min.u⁻¹ : Lˣ) : L) :=
                  mul_one _
              _ < 1 := hlt
          exact this.ne hmul)
      have hT_Δ_lt : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) T.Δ < 1 := by
        rw [← hC_min, variableChange_Δ, map_mul, map_pow, hCu_val, one_pow, one_mul]; exact hΔlt
      have hT_c4_lt : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) T.c₄ < 1 := by
        rw [← hC_min, variableChange_c₄, map_mul, map_pow, hCu_val, one_pow, one_mul]; exact hc4lt
      have hnot_good : ¬ HasGoodReduction R T := fun h => hT_Δ_lt.ne h.goodReduction
      have hnot_mult : ¬ HasMultiplicativeReduction R T := fun h => hT_c4_lt.ne h.multiplicativeReduction
      have hnot_split : ¬ HasSplitMultiplicativeReduction R T := fun h => hnot_mult h.toHasMultiplicativeReduction
      have hpoly1 : W.localPolynomial R = 1 := by
        unfold WeierstrassCurve.localPolynomial
        simp only [← show T = W.minimal R from rfl,
          if_neg hnot_good, if_neg hnot_split, if_neg hnot_mult]
      unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
      rw [hpoly1]
      have hps : PowerSeries.invOfUnit ((1 : ℤ[X]) : PowerSeries ℤ) 1 = 1 := by
        have := PowerSeries.mul_invOfUnit ((1 : ℤ[X]) : PowerSeries ℤ) 1 (by simp)
        simpa using this
      rw [hps]
      ext k
      rcases eq_or_ne k 1 with rfl | hk1
      · rw [show (1 : ℕ) = Nat.card (ResidueField R) ^ 0 by simp,
          ArithmeticFunction.ofPowerSeries_apply_pow (hcard_eq ▸ hp_gt1)]
        simp
      · rw [ArithmeticFunction.one_apply_ne hk1,
          ArithmeticFunction.ofPowerSeries_apply (hcard_eq ▸ hp_gt1)]
        by_cases hpow : ∃ r : ℕ, k = Nat.card (ResidueField R) ^ r
        · obtain ⟨r, rfl⟩ := hpow
          have hr0 : r ≠ 0 := fun h => hk1 (by simp [h])
          rw [(Nat.pow_right_injective (hcard_eq ▸ hp.two_le)).extend_apply]
          simp [PowerSeries.coeff_one, hr0]
        · exact Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ => hpow ⟨r, hr.symm⟩)
    -- Helper: `IsMinimal R W` when `v(W.Δ) = exp(-6)` (since `12 ∤ 6`)!
    have hmin_of_val_neg6 : ∀ (W : WeierstrassCurve L) [W.IsElliptic] [IsIntegral R W],
        HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) W.Δ =
          WithZero.coe (Multiplicative.ofAdd (-6 : ℤ)) →
        IsMinimal R W := by
      intro W _ _ hWΔ
      apply minimal_of_dominating_disc
      intro C hI
      rw [variableChange_Δ, map_mul, map_pow, hWΔ]
      have hle1 : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ ≤ 1 := by
        obtain ⟨r, hr⟩ := Δ_integral_of_isIntegral R (C • W)
        rw [← hr]; exact HeightOneSpectrum.valuation_le_one _ r
      rw [variableChange_Δ, map_mul, map_pow, hWΔ] at hle1
      have hcu_ne : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Lˣ) : L) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr C.u⁻¹.ne_zero
      obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hcu_ne
      rw [← hk] at hle1 ⊢
      rw [← WithZero.coe_pow, ← WithZero.coe_mul] at hle1 ⊢
      have hk_le : Multiplicative.toAdd k ≤ 0 := by
        have hle' : Multiplicative.toAdd (k ^ 12 * Multiplicative.ofAdd (-6 : ℤ)) ≤ 0 :=
          WithZero.coe_le_coe.mp hle1
        rw [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hle'
        omega
      apply WithZero.coe_le_coe.mpr
      change Multiplicative.toAdd (k ^ 12 * Multiplicative.ofAdd (-6 : ℤ)) ≤ -6
      rw [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
      omega
    -- Helper: if `ψ p = 0` and `fEn v = 1`, then `fEn v = ψ.pmul (fE1 v)`.
    have hpmul_of_zero : ψ p = 0 → fEn v = 1 → fEn v = ArithmeticFunction.pmul ψ (fE1 v) := by
      intro hψp hfEn1
      rw [hfEn1]
      ext k
      simp only [ArithmeticFunction.pmul_apply]
      rcases eq_or_ne k 1 with rfl | hk1
      · simp only [ArithmeticFunction.one_apply, ↓reduceIte, hψ1, one_mul]
        dsimp only [fE1]
        rw [show (1 : ℕ) = Nat.card (ResidueField R) ^ 0 by simp,
          WeierstrassCurve.localEulerFactor,
          ArithmeticFunction.ofPowerSeries_apply_pow (hcard_eq ▸ hp_gt1)]
        simp [WeierstrassCurve.localPowerSeries, PowerSeries.coeff_zero_eq_constantCoeff]
      · rw [ArithmeticFunction.one_apply_ne hk1]
        by_cases hpow : ∃ r : ℕ, k = p ^ r
        · obtain ⟨r, rfl⟩ := hpow
          have hr0 : r ≠ 0 := fun h => hk1 (by simp [h])
          obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
          rw [pow_succ, hψm, hψp, mul_zero, zero_mul]
        · have h0 : fE1 v k = 0 := by
            dsimp only [fE1]
            rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply (hcard_eq ▸ hp_gt1)]
            exact Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ => hpow ⟨r, (hcard_eq ▸ hr).symm⟩)
          rw [h0, mul_zero]
    -- Now split into Case A (`p = 2`), Case B (`p` odd, `p ∣ n`), Case C/D (`p` odd, `p ∤ n`)!
    by_cases hp2 : p = 2
    · -- CASE A: `p = 2`!
      have hv2 : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (2 : L) =
          WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
        have := dvr_val_prime_eq v; dsimp only [p] at hp2; rw [hp2] at this; exact_mod_cast this
      have hv3 : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (3 : L) = 1 := by
        rw [dvr_val_eq_one_iff]
        have hle := valued_intCast_le_one v 3
        have hnot : ¬ Valued.v ((3 : ℤ) : L) < 1 := by
          rw [valued_intCast_lt_one_iff]; change ¬ ((p : ℤ) ∣ 3); rw [hp2]; omega
        exact le_antisymm (by simpa using hle) (not_lt.mp (by simpa using hnot))
      have hE1_Δ_val : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (E1.baseChange L).Δ =
          WithZero.coe (Multiplicative.ofAdd (-6 : ℤ)) := by
        have h1 : (E1.baseChange L).Δ = (2 : L) ^ 6 := by
          dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_Δ, hE1_Δ]; norm_num
        rw [h1, map_pow, hv2, ← WithZero.coe_pow]; congr 1
      have hE1_c4_lt : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (E1.baseChange L).c₄ < 1 := by
        have h1 : (E1.baseChange L).c₄ = (2 : L) ^ 4 * (3 : L) := by
          dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_c₄, hE1_c4]; norm_num
        rw [h1, map_mul, map_pow, hv2, hv3, mul_one, ← WithZero.coe_pow]
        exact WithZero.coe_lt_coe.mpr (by decide : Multiplicative.ofAdd (-1 : ℤ) ^ 4 < 1)
      have hE1L_min : IsMinimal R (E1.baseChange L) := hmin_of_val_neg6 (E1.baseChange L) hE1_Δ_val
      have hfE1_one : fE1 v = 1 :=
        hadd_one (E1.baseChange L) (by rw [hE1_Δ_val]; exact WithZero.coe_lt_coe.mpr (by decide : (-6 : ℤ) < 0)) hE1_c4_lt
      have hψ2 : ψ p = 0 := by simp [ψ, hp2]
      have hfEn_one : fEn v = 1 := by
        by_cases h2n : n % 2 = 0
        · -- `n % 8 = 2`, so `v₂(n) = exp(-1)`, `v₂(Δ(En)) = exp(-12)`, `v₂(c₄(En)) = exp(-6)`
          have hvn : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (n : L) =
              WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
            have hn2 : n = 2 * (n / 2) := by omega
            have hodd_half : ¬ (2 ∣ n / 2) := by omega
            have hv_half : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) ((n / 2 : ℕ) : L) = 1 := by
              rw [dvr_val_eq_one_iff]
              have hle : Valued.v ((n / 2 : ℕ) : L) ≤ 1 := by
                have := valued_intCast_le_one v ((n / 2 : ℕ) : ℤ); rwa [Int.cast_natCast] at this
              have hnot : ¬ Valued.v ((n / 2 : ℕ) : L) < 1 := by
                have h := (valued_intCast_lt_one_iff v ((n / 2 : ℕ) : ℤ)).not.mpr (by
                  change ¬ ((p : ℤ) ∣ (n / 2 : ℕ)); rw [hp2]; exact_mod_cast hodd_half)
                rwa [Int.cast_natCast] at h
              exact le_antisymm hle (not_lt.mp hnot)
            have hcast : (n : L) = (2 : L) * ((n / 2 : ℕ) : L) := by
              dsimp only [L]; rw [show (2 : v.adicCompletion ℚ) = ((2 : ℕ) : v.adicCompletion ℚ) by norm_num,
                ← Nat.cast_mul, ← hn2]
            rw [hcast, map_mul, hv2, hv_half, mul_one]
          have hEn_Δ_val : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (En.baseChange L).Δ =
              WithZero.coe (Multiplicative.ofAdd (-12 : ℤ)) := by
            have h1 : (En.baseChange L).Δ = (2 : L) ^ 6 * (n : L) ^ 6 := by
              dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_Δ, hEn_Δ]
              rw [map_mul, map_pow, map_natCast]; norm_num
            rw [h1, map_mul, map_pow, map_pow, hv2, hvn, ← WithZero.coe_pow, ← WithZero.coe_mul]
            congr 1
          have hEn_c4_lt : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (En.baseChange L).c₄ < 1 := by
            have h1 : (En.baseChange L).c₄ = (2 : L) ^ 4 * (3 : L) * (n : L) ^ 2 := by
              dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_c₄, hEn_c4]
              rw [map_mul, map_pow, map_natCast]; norm_num
            rw [h1, map_mul, map_mul, map_pow, map_pow, hv2, hv3, hvn, mul_one, ← WithZero.coe_pow,
              ← WithZero.coe_pow, ← WithZero.coe_mul]
            exact WithZero.coe_lt_coe.mpr (by decide : Multiplicative.ofAdd (-1 : ℤ) ^ 4 * Multiplicative.ofAdd (-1 : ℤ) ^ 2 < 1)
          -- Prove `IsMinimal R (En.baseChange L)` by ruling out `v₂(C.u⁻¹) = exp(1)`!
          have hEnL_min : IsMinimal R (En.baseChange L) := by
            apply minimal_of_dominating_disc
            intro C hI
            let val := HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R)
            change val (C • En.baseChange L).Δ ≤ val (En.baseChange L).Δ
            rw [variableChange_Δ, map_mul, map_pow, hEn_Δ_val]
            have hle1 : val (C • En.baseChange L).Δ ≤ 1 := by
              obtain ⟨r, hr⟩ := Δ_integral_of_isIntegral R (C • En.baseChange L)
              rw [← hr]; exact HeightOneSpectrum.valuation_le_one _ r
            rw [variableChange_Δ, map_mul, map_pow, hEn_Δ_val] at hle1
            have hcu_ne : val ((C.u⁻¹ : Lˣ) : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr C.u⁻¹.ne_zero
            obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hcu_ne
            rw [← hk] at hle1 ⊢
            rw [← WithZero.coe_pow, ← WithZero.coe_mul] at hle1 ⊢
            have hk_le1 : Multiplicative.toAdd k ≤ 1 := by
              have hle' : Multiplicative.toAdd (k ^ 12 * Multiplicative.ofAdd (-12 : ℤ)) ≤ 0 :=
                WithZero.coe_le_coe.mp hle1
              rw [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hle'
              omega
            by_cases hk0 : Multiplicative.toAdd k ≤ 0
            · apply WithZero.coe_le_coe.mpr
              change Multiplicative.toAdd (k ^ 12 * Multiplicative.ofAdd (-12 : ℤ)) ≤ -12
              rw [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]; omega
            · -- `toAdd k = 1`, i.e. `val C.u⁻¹ = exp(1)` and `val C.u = exp(-1)`: derive contradiction!
              exfalso
              have hk1 : k = Multiplicative.ofAdd (1 : ℤ) := by
                apply Multiplicative.toAdd.injective; rw [toAdd_ofAdd]; omega
              have hvu_inv : val ((C.u⁻¹ : Lˣ) : L) = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) := by
                rw [← hk, hk1]
              have hvu : val (C.u : L) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
                have hmul : val ((C.u⁻¹ : Lˣ) : L) * val (C.u : L) = 1 := by
                  rw [← map_mul, Units.inv_mul, map_one]
                rw [hvu_inv] at hmul
                have hne : val (C.u : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr C.u.ne_zero
                obtain ⟨j, hj⟩ := WithZero.ne_zero_iff_exists.mp hne
                rw [← hj] at hmul ⊢
                rw [← WithZero.coe_mul] at hmul
                have hmul' : Multiplicative.ofAdd (1 : ℤ) * j = 1 := WithZero.coe_inj.mp hmul
                congr 1; apply Multiplicative.toAdd.injective
                have := congrArg Multiplicative.toAdd hmul'
                rw [toAdd_mul, toAdd_ofAdd, toAdd_one] at this
                rw [toAdd_ofAdd]; omega
              have hcoeffs := val_le_one_of_isIntegral (R := R) (C • En.baseChange L)
              obtain ⟨ha1, ha2, ha3, ha4, _⟩ := hcoeffs
              change val (C • En.baseChange L).a₁ ≤ 1 at ha1
              change val (C • En.baseChange L).a₂ ≤ 1 at ha2
              change val (C • En.baseChange L).a₃ ≤ 1 at ha3
              change val (C • En.baseChange L).a₄ ≤ 1 at ha4
              simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
                En, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_neg, map_pow,
                map_natCast, zero_add, add_zero, mul_zero, sub_zero] at ha1 ha2 ha3 ha4
              -- `val (2 * C.s) ≤ exp(-1) ⇒ val C.s ≤ 1`
              have hvs : val C.s ≤ 1 := by
                rw [map_mul, hvu_inv, map_mul] at ha1
                have hv2' : val (2 : L) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := hv2
                rw [hv2', ← mul_assoc, ← WithZero.coe_mul] at ha1
                have h1 : Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (-1 : ℤ) = 1 := by
                  apply Multiplicative.toAdd.injective; simp
                rw [h1, WithZero.coe_one, one_mul] at ha1; exact ha1
              -- `val (2 * C.t) ≤ exp(-3) ⇒ val C.t ≤ exp(-2)`
              have hvt : val C.t ≤ WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) := by
                rw [map_mul, map_pow, hvu_inv, map_mul] at ha3
                have hv2' : val (2 : L) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := hv2
                rw [hv2', ← mul_assoc, ← WithZero.coe_pow, ← WithZero.coe_mul] at ha3
                have h1 : Multiplicative.ofAdd (1 : ℤ) ^ 3 * Multiplicative.ofAdd (-1 : ℤ) =
                    Multiplicative.ofAdd (2 : ℤ) := by
                  apply Multiplicative.toAdd.injective; simp
                rw [h1] at ha3
                calc val C.t = WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) *
                      (WithZero.coe (Multiplicative.ofAdd (2 : ℤ)) * val C.t) := by
                        rw [← mul_assoc, ← WithZero.coe_mul]
                        have : Multiplicative.ofAdd (-2 : ℤ) * Multiplicative.ofAdd (2 : ℤ) = 1 := by
                          apply Multiplicative.toAdd.injective; simp
                        rw [this, WithZero.coe_one, one_mul]
                  _ ≤ WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) * 1 :=
                      mul_le_mul_of_nonneg_left ha3 zero_le
                  _ = WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) := mul_one _
              -- From `ha4`: `val (-(n:L)^2 + 3 * C.r^2 - 2 * C.s * C.t) ≤ exp(-4)`
              have ha4_bd : val (-(n : L) ^ 2 + 3 * C.r ^ 2 - 2 * C.s * C.t) ≤
                  WithZero.coe (Multiplicative.ofAdd (-4 : ℤ)) := by
                have heq : (-(n : L) ^ 2 + 3 * C.r ^ 2 - 2 * C.s * C.t) =
                    -(n : L) ^ 2 - 2 * C.s * C.t + 3 * C.r ^ 2 := by ring
                rw [map_mul, map_pow, hvu_inv, ← WithZero.coe_pow] at ha4
                have h1 : Multiplicative.ofAdd (1 : ℤ) ^ 4 = Multiplicative.ofAdd (4 : ℤ) := by
                  apply Multiplicative.toAdd.injective; simp
                rw [h1] at ha4
                calc val (-(n : L) ^ 2 + 3 * C.r ^ 2 - 2 * C.s * C.t)
                    = WithZero.coe (Multiplicative.ofAdd (-4 : ℤ)) *
                        (WithZero.coe (Multiplicative.ofAdd (4 : ℤ)) *
                          val (-(n : L) ^ 2 + 3 * C.r ^ 2 - 2 * C.s * C.t)) := by
                          rw [← mul_assoc, ← WithZero.coe_mul]
                          have : Multiplicative.ofAdd (-4 : ℤ) * Multiplicative.ofAdd (4 : ℤ) = 1 := by
                            apply Multiplicative.toAdd.injective; simp
                          rw [this, WithZero.coe_one, one_mul]
                  _ ≤ WithZero.coe (Multiplicative.ofAdd (-4 : ℤ)) * 1 := by
                      apply mul_le_mul_of_nonneg_left _ zero_le
                      convert ha4 using 2
                  _ = WithZero.coe (Multiplicative.ofAdd (-4 : ℤ)) := mul_one _
              have h2st_bd : val (2 * C.s * C.t) ≤ WithZero.coe (Multiplicative.ofAdd (-3 : ℤ)) := by
                rw [map_mul, map_mul]
                have hv2' : val (2 : L) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := hv2
                rw [hv2']
                calc WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) * val C.s * val C.t
                    ≤ WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) * 1 *
                        WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) := by
                        gcongr
                  _ = WithZero.coe (Multiplicative.ofAdd (-3 : ℤ)) := by
                      rw [mul_one, ← WithZero.coe_mul]; congr 1
              have h3r2_sub_n2 : val (3 * C.r ^ 2 - (n : L) ^ 2) ≤
                  WithZero.coe (Multiplicative.ofAdd (-3 : ℤ)) := by
                have hsplit : 3 * C.r ^ 2 - (n : L) ^ 2 =
                    (-(n : L) ^ 2 + 3 * C.r ^ 2 - 2 * C.s * C.t) + 2 * C.s * C.t := by ring
                rw [hsplit]
                exact (val.map_add _ _).trans (max_le
                  (ha4_bd.trans (WithZero.coe_le_coe.mpr (by decide : (-4 : ℤ) ≤ -3))) h2st_bd)
              have hvn2 : val ((n : L) ^ 2) = WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) := by
                rw [map_pow, hvn, ← WithZero.coe_pow]; congr 1
              have hv3r2 : val (3 * C.r ^ 2) = WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) := by
                have hlt : val (3 * C.r ^ 2 - (n : L) ^ 2) < val ((n : L) ^ 2) :=
                  h3r2_sub_n2.trans_lt (by rw [hvn2]; exact WithZero.coe_lt_coe.mpr (by decide : (-3 : ℤ) < -2))
                have hsplit : 3 * C.r ^ 2 = (3 * C.r ^ 2 - (n : L) ^ 2) + (n : L) ^ 2 := by ring
                rw [hsplit, val_add_eq_of_lt_left hlt, hvn2]
              have hvr : val C.r = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
                rw [map_mul, show val (3 : L) = 1 from hv3, one_mul, map_pow] at hv3r2
                have hr_ne : val C.r ≠ 0 := fun h0 => by
                  rw [h0, zero_pow (by norm_num)] at hv3r2; exact WithZero.zero_ne_coe hv3r2
                obtain ⟨m_r, hm_r⟩ := WithZero.ne_zero_iff_exists.mp hr_ne
                rw [← hm_r] at hv3r2 ⊢
                rw [← WithZero.coe_pow] at hv3r2
                congr 1; apply Multiplicative.toAdd.injective
                have h2 := congrArg Multiplicative.toAdd (WithZero.coe_inj.mp hv3r2)
                rw [toAdd_pow, nsmul_eq_mul, toAdd_ofAdd] at h2
                rw [toAdd_ofAdd]; omega
              -- Now from `ha2`: `val (3 * C.r - C.s^2) ≤ exp(-2) < exp(-1) = val (3 * C.r)`!
              have ha2_bd : val (3 * C.r - C.s ^ 2) ≤ WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) := by
                rw [map_mul, map_pow, hvu_inv, ← WithZero.coe_pow] at ha2
                have h1 : Multiplicative.ofAdd (1 : ℤ) ^ 2 = Multiplicative.ofAdd (2 : ℤ) := by
                  apply Multiplicative.toAdd.injective; simp
                rw [h1] at ha2
                calc val (3 * C.r - C.s ^ 2)
                    = WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) *
                        (WithZero.coe (Multiplicative.ofAdd (2 : ℤ)) * val (3 * C.r - C.s ^ 2)) := by
                          rw [← mul_assoc, ← WithZero.coe_mul]
                          have : Multiplicative.ofAdd (-2 : ℤ) * Multiplicative.ofAdd (2 : ℤ) = 1 := by
                            apply Multiplicative.toAdd.injective; simp
                          rw [this, WithZero.coe_one, one_mul]
                  _ ≤ WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) * 1 := by
                      apply mul_le_mul_of_nonneg_left _ zero_le
                      convert ha2 using 2
                  _ = WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) := mul_one _
              have hv3r : val (3 * C.r) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
                rw [map_mul, show val (3 : L) = 1 from hv3, one_mul, hvr]
              have hvs2 : val (C.s ^ 2) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
                have hlt : val (3 * C.r - C.s ^ 2) < val (3 * C.r) :=
                  ha2_bd.trans_lt (by rw [hv3r]; exact WithZero.coe_lt_coe.mpr (by decide : (-2 : ℤ) < -1))
                have hsplit : C.s ^ 2 = 3 * C.r - (3 * C.r - C.s ^ 2) := by ring
                rw [hsplit, val_sub_eq_of_lt_right hlt, hv3r]
              rw [map_pow] at hvs2
              have hs_ne : val C.s ≠ 0 := fun h0 => by
                rw [h0, zero_pow (by norm_num)] at hvs2; exact WithZero.zero_ne_coe hvs2
              obtain ⟨m_s, hm_s⟩ := WithZero.ne_zero_iff_exists.mp hs_ne
              rw [← hm_s, ← WithZero.coe_pow] at hvs2
              have h2 := congrArg Multiplicative.toAdd (WithZero.coe_inj.mp hvs2)
              rw [toAdd_pow, nsmul_eq_mul, toAdd_ofAdd] at h2
              omega
          exact hadd_one (En.baseChange L)
            (by rw [hEn_Δ_val]; exact WithZero.coe_lt_coe.mpr (by decide : (-12 : ℤ) < 0)) hEn_c4_lt
        · -- `n` is odd, so `v₂(n) = 1`, `v₂(Δ(En)) = exp(-6)`, `v₂(c₄(En)) = exp(-4)`!
          have hvn : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (n : L) = 1 := by
            rw [dvr_val_eq_one_iff]
            have hle := valued_intCast_le_one v (n : ℤ)
            have hnot : ¬ Valued.v ((n : ℤ) : L) < 1 := by
              rw [valued_intCast_lt_one_iff]; change ¬ ((p : ℤ) ∣ n); rw [hp2]; omega
            exact le_antisymm (by simpa using hle) (not_lt.mp (by simpa using hnot))
          have hEn_Δ_val : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (En.baseChange L).Δ =
              WithZero.coe (Multiplicative.ofAdd (-6 : ℤ)) := by
            have h1 : (En.baseChange L).Δ = (2 : L) ^ 6 * (n : L) ^ 6 := by
              dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_Δ, hEn_Δ]
              rw [map_mul, map_pow, map_natCast]; norm_num
            rw [h1, map_mul, map_pow, map_pow, hv2, hvn, one_pow, mul_one, ← WithZero.coe_pow]; congr 1
          have hEn_c4_lt : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (En.baseChange L).c₄ < 1 := by
            have h1 : (En.baseChange L).c₄ = (2 : L) ^ 4 * (3 : L) * (n : L) ^ 2 := by
              dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_c₄, hEn_c4]
              rw [map_mul, map_pow, map_natCast]; norm_num
            rw [h1, map_mul, map_mul, map_pow, map_pow, hv2, hv3, hvn, one_pow, mul_one, mul_one, ← WithZero.coe_pow]
            exact WithZero.coe_lt_coe.mpr (by decide : Multiplicative.ofAdd (-1 : ℤ) ^ 4 < 1)
          have hEnL_min : IsMinimal R (En.baseChange L) := hmin_of_val_neg6 (En.baseChange L) hEn_Δ_val
          exact hadd_one (En.baseChange L)
            (by rw [hEn_Δ_val]; exact WithZero.coe_lt_coe.mpr (by decide : (-6 : ℤ) < 0)) hEn_c4_lt
      refine ⟨hpmul_of_zero hψ2 hfEn_one, fun k hk => ?_⟩
      rw [hfE1_one] at hk
      have hk1 : k = 1 := by
        by_contra hne; exact hk (ArithmeticFunction.one_apply_ne hne)
      omega
    · -- `p` is ODD! Both `E1` has good reduction at `p` (`v_p(64) = 1`)!
      have : Fact p.Prime := ⟨hp⟩
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h | h
        · exact absurd h hp2
        · exact h
      have hv2_1 : Valued.v (2 : L) = 1 := by
        have h1 := valued_intCast_le_one v 2
        have h2 : ¬ Valued.v ((2 : ℤ) : L) < 1 := by
          rw [valued_intCast_lt_one_iff]; intro h
          have h2' : p ∣ 2 := by exact_mod_cast h
          have := Nat.le_of_dvd (by norm_num) h2'; have := hp.two_le; omega
        exact le_antisymm (by simpa using h1) (not_lt.mp (by simpa using h2))
      have hE1_Δ_val1 : Valued.v (E1.baseChange L).Δ = 1 := by
        have h1 : (E1.baseChange L).Δ = (2 : L) ^ 6 := by
          dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_Δ, hE1_Δ]; norm_num
        rw [h1, map_pow, hv2_1, one_pow]
      have hE1L_min : IsMinimal R (E1.baseChange L) := by
        apply minimal_of_dominating_disc
        intro C hI
        rw [(dvr_val_eq_one_iff v _).mpr hE1_Δ_val1]
        obtain ⟨r, hr⟩ := Δ_integral_of_isIntegral R (C • E1.baseChange L)
        rw [← hr]; exact HeightOneSpectrum.valuation_le_one _ r
      have hE1L_good : HasGoodReduction R (E1.baseChange L) :=
        ⟨(dvr_val_eq_one_iff v _).mpr hE1_Δ_val1⟩
      -- Helper for minimal-model good-reduction point count and reduction
      have hcard_min_eq : ∀ (W : WeierstrassCurve L) [W.IsElliptic] [IsMinimal R W] [HasGoodReduction R W],
          Nat.card ((W.minimal R).reduction R).toAffine.Point =
            Nat.card (W.reduction R).toAffine.Point := by
        intro W _ _ hW_good
        have : (W.reduction R).IsElliptic :=
          (hasGoodReduction_iff_isElliptic_reduction (R := R)).mp hW_good
        let C_min := (W.exists_isMinimal R).choose
        have hC_min : C_min • W = W.minimal R := rfl
        have hC_min_min : IsMinimal R (C_min • W) := hC_min ▸ inferInstance
        obtain ⟨B, hB⟩ := lift_minimal_change (R := R) W C_min
        have hred : (W.minimal R).reduction R =
            (B.map (residue R)) • (W.reduction R).map (ResidueField.mapEquiv (RingEquiv.refl R)).toRingHom :=
          reduction_eq_change (RingEquiv.refl R) (RingEquiv.refl L) (fun _ => rfl) W (W.minimal R) B
            (by rw [show (RingEquiv.refl L).toRingHom = RingHom.id L from rfl, WeierstrassCurve.map_id, hB, hC_min])
        have hmap_id : (W.reduction R).map (ResidueField.mapEquiv (RingEquiv.refl R)).toRingHom =
            W.reduction R := by
          have : (ResidueField.mapEquiv (RingEquiv.refl R)).toRingHom = RingHom.id _ := by
            ext x; obtain ⟨r, rfl⟩ := residue_surjective x; rfl
          rw [this, WeierstrassCurve.map_id]
        rw [hred, hmap_id, card_change]
      have hmin_good : ∀ (W : WeierstrassCurve L) [W.IsElliptic] [IsMinimal R W],
          HasGoodReduction R W → HasGoodReduction R (W.minimal R) := by
        intro W _ _ hW_good
        let C_min := (W.exists_isMinimal R).choose
        have hC_min : C_min • W = W.minimal R := rfl
        have hC_min_min : IsMinimal R (C_min • W) := hC_min ▸ inferInstance
        obtain ⟨B, hB⟩ := lift_minimal_change (R := R) W C_min
        have hred := reduction_eq_change (RingEquiv.refl R) (RingEquiv.refl L) (fun _ => rfl)
          W (W.minimal R) B
          (by rw [show (RingEquiv.refl L).toRingHom = RingHom.id L from rfl, WeierstrassCurve.map_id, hB, hC_min])
        rw [hasGoodReduction_iff_isElliptic_reduction] at hW_good ⊢
        rw [hred]; simp [isElliptic_iff, variableChange_Δ] at hW_good ⊢; exact hW_good
      have hE1_min_good : HasGoodReduction R ((E1.baseChange L).minimal R) := hmin_good (E1.baseChange L) hE1L_good
      let e : ResidueField R ≃+* ZMod p := (ringEquivZMod hp hfintype_card).symm
      let W1p : WeierstrassCurve (ZMod p) := ((E1.baseChange L).reduction R).map e.toRingHom
      have hW1p_eq : W1p = ⟨0, 0, 0, -1, 0⟩ := by
        have hI := baseChange_integralModel_eq R (E1.baseChange L)
        have ha1 : (integralModel R (E1.baseChange L)).a₁ = 0 :=
          IsFractionRing.injective R L (by simpa [E1, WeierstrassCurve.baseChange, WeierstrassCurve.map] using congrArg WeierstrassCurve.a₁ hI)
        have ha2 : (integralModel R (E1.baseChange L)).a₂ = 0 :=
          IsFractionRing.injective R L (by simpa [E1, WeierstrassCurve.baseChange, WeierstrassCurve.map] using congrArg WeierstrassCurve.a₂ hI)
        have ha3 : (integralModel R (E1.baseChange L)).a₃ = 0 :=
          IsFractionRing.injective R L (by simpa [E1, WeierstrassCurve.baseChange, WeierstrassCurve.map] using congrArg WeierstrassCurve.a₃ hI)
        have ha4 : (integralModel R (E1.baseChange L)).a₄ = -1 :=
          IsFractionRing.injective R L (by simpa [E1, WeierstrassCurve.baseChange, WeierstrassCurve.map] using congrArg WeierstrassCurve.a₄ hI)
        have ha6 : (integralModel R (E1.baseChange L)).a₆ = 0 :=
          IsFractionRing.injective R L (by simpa [E1, WeierstrassCurve.baseChange, WeierstrassCurve.map] using congrArg WeierstrassCurve.a₆ hI)
        ext <;> simp [W1p, WeierstrassCurve.reduction, WeierstrassCurve.map, ha1, ha2, ha3, ha4, ha6]
      have hcard_E1 : Nat.card (((E1.baseChange L).minimal R).reduction R).toAffine.Point =
          Nat.card W1p.toAffine.Point := by
        rw [hcard_min_eq (E1.baseChange L)]
        have : ((E1.baseChange L).reduction R).IsElliptic :=
          (hasGoodReduction_iff_isElliptic_reduction (R := R)).mp hE1L_good
        obtain ⟨g⟩ := points_map_equiv e ((E1.baseChange L).reduction R).toAffine
        exact Nat.card_congr g.toEquiv
      -- Prove the `k % 4 = 1` property for `fE1 v` once and for all!
      have hE1_mod4 : ∀ k : ℕ, fE1 v k ≠ 0 → k % 4 = 1 := by
        intro k hk
        have hpow : ∃ r : ℕ, k = p ^ r := by
          by_contra hnot
          apply hk
          dsimp only [fE1]
          rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply (hcard_eq ▸ hp_gt1)]
          exact Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ => hnot ⟨r, (hcard_eq ▸ hr).symm⟩)
        obtain ⟨r, rfl⟩ := hpow
        have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hp4 with h1 | h3
        · rw [Nat.pow_mod, h1, one_pow, Nat.one_mod]
        · -- `p % 4 = 3`: `a_p(E1) = 0`, so `r` must be even!
          have hap0 : (p : ℤ) + 1 - (Nat.card (((E1.baseChange L).minimal R).reduction R).toAffine.Point : ℤ) = 0 := by
            rw [hcard_E1, hW1p_eq]
            exact ap_congruent_3mod4_zero h3 1 one_ne_zero
          have hr_even : r % 2 = 0 := by
            by_contra hodd_r
            have hr_eq : r = 2 * (r / 2) + 1 := by omega
            apply hk
            dsimp only [fE1]
            rw [WeierstrassCurve.localEulerFactor, ← hcard_eq,
              ArithmeticFunction.ofPowerSeries_apply_pow (hcard_eq ▸ hp_gt1)]
            unfold WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
            have hE1_good' := hE1_min_good
            have hcard' := hcard_eq
            have hap0' := hap0
            dsimp only [R, L] at hE1_good' hcard' hap0'
            simp only [if_pos hE1_good', hcard', hap0']
            rw [hr_eq]
            exact coeff_inv_zero_odd (p : ℤ) (r / 2)
          have hr_eq : r = 2 * (r / 2) := by omega
          rw [hr_eq, pow_mul, Nat.pow_mod, Nat.pow_mod p 2 4, h3]
          norm_num
      refine ⟨?_, hE1_mod4⟩
      -- Now split on `p ∣ n` (Case B) vs `¬ p ∣ n` (Cases C & D)!
      by_cases hpn : p ∣ n
      · -- CASE B: odd `p ∣ n` ⇒ `p ∈ m`, `ψ p = 0`, and `En` has additive reduction at `p`!
        have hp_mem_m : p ∈ m := by
          rw [Nat.mem_primeFactorsList hn_odd_ne0]
          refine ⟨hp, ?_⟩
          dsimp only [n_odd]
          split_ifs with h2
          · have hcop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (fun h => hp2 (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two |>.mp h))
            have h2n : n = 2 * (n / 2) := by omega
            rw [h2n] at hpn
            exact (hcop.dvd_of_dvd_mul_left hpn)
          · exact hpn
        have hψp : ψ p = 0 := by
          simp only [ψ, ArithmeticFunction.coe_mk]
          have hnot0 : ¬ (p = 0 ∨ p % 2 = 0) := by omega
          rw [if_neg hnot0]
          have hprod0 : (m.map (fun q => jacobiSym (p : ℤ) q)).prod = 0 := by
            refine List.prod_eq_zero ?_
            exact List.mem_map.mpr ⟨p, hp_mem_m, by
              rw [jacobiSym.eq_zero_iff]; exact ⟨hp.ne_zero, by simp [hp.ne_one]⟩⟩
          rw [hprod0, mul_zero]
        have hpn2 : ¬ p ^ 2 ∣ n := fun h2 => hp.not_isUnit (hsq p (by simpa [sq] using h2))
        have hvn : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (n : L) =
            WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
          obtain ⟨k, hk⟩ := hpn
          have hpk : ¬ p ∣ k := fun h => hpn2 (by rw [hk, sq]; exact mul_dvd_mul_left p h)
          have hvk1 : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (k : L) = 1 := by
            rw [dvr_val_eq_one_iff]
            have hle := valued_intCast_le_one v (k : ℤ)
            have hnot : ¬ Valued.v ((k : ℤ) : L) < 1 := by
              rw [valued_intCast_lt_one_iff]; exact_mod_cast hpk
            exact le_antisymm (by simpa using hle) (not_lt.mp (by simpa using hnot))
          have hcast : (n : L) = (p : L) * (k : L) := by
            dsimp only [L]; rw [← Nat.cast_mul, ← hk]
          rw [hcast, map_mul, hvk1, mul_one]; exact dvr_val_prime_eq v
        have hEn_Δ_val : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (En.baseChange L).Δ =
            WithZero.coe (Multiplicative.ofAdd (-6 : ℤ)) := by
          have h1 : (En.baseChange L).Δ = (2 : L) ^ 6 * (n : L) ^ 6 := by
            dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_Δ, hEn_Δ]
            rw [map_mul, map_pow, map_natCast]; norm_num
          rw [h1, map_mul, map_pow, map_pow, (dvr_val_eq_one_iff v _).mpr hv2_1, one_pow, one_mul,
            hvn, ← WithZero.coe_pow]; congr 1
        have hEn_c4_lt : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (En.baseChange L).c₄ < 1 := by
          have h1 : (En.baseChange L).c₄ = (48 : L) * (n : L) ^ 2 := by
            dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_c₄, hEn_c4]
            rw [map_mul, map_pow, map_natCast]; norm_num
          have hv48 : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (48 : L) ≤ 1 :=
            (dvr_val_le_one_iff v _).mpr (by simpa using valued_intCast_le_one v 48)
          rw [h1, map_mul, map_pow, hvn, ← WithZero.coe_pow]
          calc HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) (48 : L) *
                WithZero.coe (Multiplicative.ofAdd (-1 : ℤ) ^ 2)
              ≤ 1 * WithZero.coe (Multiplicative.ofAdd (-1 : ℤ) ^ 2) :=
                mul_le_mul_of_nonneg_right hv48 zero_le
            _ = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ) ^ 2) := one_mul _
            _ < 1 := WithZero.coe_lt_coe.mpr (by decide : Multiplicative.ofAdd (-1 : ℤ) ^ 2 < 1)
        have hEnL_min : IsMinimal R (En.baseChange L) := hmin_of_val_neg6 (En.baseChange L) hEn_Δ_val
        have hfEn_one : fEn v = 1 :=
          hadd_one (En.baseChange L)
            (by rw [hEn_Δ_val]; exact WithZero.coe_lt_coe.mpr (by decide : (-6 : ℤ) < 0)) hEn_c4_lt
        exact hpmul_of_zero hψp hfEn_one
      · -- CASES C & D: odd `p ∤ n` ⇒ `En` ALSO has good reduction at `p`!
        have hvn_1 : Valued.v (n : L) = 1 := by
          have h1 := valued_intCast_le_one v (n : ℤ)
          have h2 : ¬ Valued.v ((n : ℤ) : L) < 1 := by
            rw [valued_intCast_lt_one_iff]; exact_mod_cast hpn
          exact le_antisymm (by simpa using h1) (not_lt.mp (by simpa using h2))
        have hEn_Δ_val1 : Valued.v (En.baseChange L).Δ = 1 := by
          have h1 : (En.baseChange L).Δ = (2 : L) ^ 6 * (n : L) ^ 6 := by
            dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_Δ, hEn_Δ]
            rw [map_mul, map_pow, map_natCast]; norm_num
          rw [h1, map_mul, map_pow, map_pow, hv2_1, hvn_1, one_pow, mul_one]
        have hEnL_min : IsMinimal R (En.baseChange L) := by
          apply minimal_of_dominating_disc
          intro C hI
          rw [(dvr_val_eq_one_iff v _).mpr hEn_Δ_val1]
          obtain ⟨r, hr⟩ := Δ_integral_of_isIntegral R (C • En.baseChange L)
          rw [← hr]; exact HeightOneSpectrum.valuation_le_one _ r
        have hEnL_good : HasGoodReduction R (En.baseChange L) :=
          ⟨(dvr_val_eq_one_iff v _).mpr hEn_Δ_val1⟩
        have hEn_min_good : HasGoodReduction R ((En.baseChange L).minimal R) := hmin_good (En.baseChange L) hEnL_good
        let Wnp : WeierstrassCurve (ZMod p) := ((En.baseChange L).reduction R).map e.toRingHom
        have hWnp_eq : Wnp = ⟨0, 0, 0, -((n : ZMod p) ^ 2), 0⟩ := by
          have hI := baseChange_integralModel_eq R (En.baseChange L)
          have ha1 : (integralModel R (En.baseChange L)).a₁ = 0 :=
            IsFractionRing.injective R L (by simpa [En, WeierstrassCurve.baseChange, WeierstrassCurve.map] using congrArg WeierstrassCurve.a₁ hI)
          have ha2 : (integralModel R (En.baseChange L)).a₂ = 0 :=
            IsFractionRing.injective R L (by simpa [En, WeierstrassCurve.baseChange, WeierstrassCurve.map] using congrArg WeierstrassCurve.a₂ hI)
          have ha3 : (integralModel R (En.baseChange L)).a₃ = 0 :=
            IsFractionRing.injective R L (by simpa [En, WeierstrassCurve.baseChange, WeierstrassCurve.map] using congrArg WeierstrassCurve.a₃ hI)
          have ha4 : (integralModel R (En.baseChange L)).a₄ = -((n : R) ^ 2) :=
            IsFractionRing.injective R L (by simpa [En, WeierstrassCurve.baseChange, WeierstrassCurve.map] using congrArg WeierstrassCurve.a₄ hI)
          have ha6 : (integralModel R (En.baseChange L)).a₆ = 0 :=
            IsFractionRing.injective R L (by simpa [En, WeierstrassCurve.baseChange, WeierstrassCurve.map] using congrArg WeierstrassCurve.a₆ hI)
          ext <;> simp [Wnp, WeierstrassCurve.reduction, WeierstrassCurve.map, ha1, ha2, ha3, ha4, ha6]
        have hcard_En : Nat.card (((En.baseChange L).minimal R).reduction R).toAffine.Point =
            Nat.card Wnp.toAffine.Point := by
          rw [hcard_min_eq (En.baseChange L)]
          have : ((En.baseChange L).reduction R).IsElliptic :=
            (hasGoodReduction_iff_isElliptic_reduction (R := R)).mp hEnL_good
          obtain ⟨g⟩ := points_map_equiv e ((En.baseChange L).reduction R).toAffine
          exact Nat.card_congr g.toEquiv
        -- Show `(ψ p) ^ 2 = 1` (since `p` is odd and coprime to every `q ∈ m`)
        have hψp_sq : (ψ p) ^ 2 = 1 := by
          simp only [ψ, ArithmeticFunction.coe_mk]
          have hnot0 : ¬ (p = 0 ∨ p % 2 = 0) := by omega
          rw [if_neg hnot0, mul_pow]
          have hfac1 : (if n % 2 = 0 then jacobiSym 2 p else 1) ^ 2 = 1 := by
            split_ifs
            · rw [jacobiSym.at_two (Nat.odd_iff.mpr hp_odd)]
              have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
              rcases hp8 with h | h | h | h <;> (
                have hz : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := by
                  rw [← Nat.mod_add_div p 8]; push_cast; simp [show (8 : ZMod 8) = 0 by decide]
                rw [hz, h]; decide)
            · norm_num
          have hfac2 : (m.map (fun q => jacobiSym (p : ℤ) q)).prod ^ 2 = 1 := by
            have hall : ∀ q ∈ m, jacobiSym (p : ℤ) q ^ 2 = 1 := by
              intro q hq
              have hq_prime := hm_prime q hq
              have hq_ne_p : q ≠ p := by
                intro heq
                have hdvd_odd : q ∣ n_odd := Nat.dvd_of_mem_primeFactorsList hq
                have hdvd_n : q ∣ n := by
                  dsimp only [n_odd] at hdvd_odd
                  split_ifs at hdvd_odd with h2
                  · exact dvd_trans hdvd_odd (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h2))
                  · exact hdvd_odd
                rw [heq] at hdvd_n
                exact hpn hdvd_n
              have : Fact q.Prime := ⟨hq_prime⟩
              rw [← jacobiSym.legendreSym.to_jacobiSym]
              exact legendreSym.sq_one q (by
                rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
                intro hd
                have hqp : q ∣ p := by exact_mod_cast hd
                exact hq_ne_p ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hqp))
            have hgen : ∀ l : List ℕ, (∀ q ∈ l, jacobiSym (p : ℤ) q ^ 2 = 1) →
                (l.map (fun q => jacobiSym (p : ℤ) q)).prod ^ 2 = 1 := by
              intro l
              induction l with
              | nil => intro _; simp
              | cons q qs ih =>
                intro h
                simp only [List.map_cons, List.prod_cons, mul_pow]
                rw [h q (by simp), one_mul]
                exact ih (fun r hr => h r (by simp [hr]))
            exact hgen m hall
          rw [hfac1, hfac2, one_mul]
        -- Show `a_p(En) = ψ p * a_p(E1)` in both `p % 4 = 3` and `p % 4 = 1`!
        have hap_eq : ((p : ℤ) + 1 - (Nat.card (((En.baseChange L).minimal R).reduction R).toAffine.Point : ℤ)) =
            ψ p * ((p : ℤ) + 1 - (Nat.card (((E1.baseChange L).minimal R).reduction R).toAffine.Point : ℤ)) := by
          rw [hcard_En, hcard_E1, hWnp_eq, hW1p_eq]
          have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
          rcases hp4 with h1 | h3
          · -- `p % 4 = 1`: `ψ p = legendreSym p n` by quadratic reciprocity!
            have hψp_eq : ψ p = legendreSym p (n : ℤ) := by
              simp only [ψ, ArithmeticFunction.coe_mk]
              have hnot0 : ¬ (p = 0 ∨ p % 2 = 0) := by omega
              rw [if_neg hnot0]
              have h2fac : (if n % 2 = 0 then jacobiSym 2 p else 1) =
                  legendreSym p ((if n % 2 = 0 then 2 else 1 : ℕ) : ℤ) := by
                split_ifs
                · exact (jacobiSym.legendreSym.to_jacobiSym p 2).symm
                · simp
              have hlist_eq : (m.map (fun q => jacobiSym (p : ℤ) q)).prod =
                  legendreSym p (m.prod : ℤ) := by
                have hall : ∀ q ∈ m, jacobiSym (p : ℤ) q = legendreSym p (q : ℤ) := by
                  intro q hq
                  have hq_odd : Odd q := Nat.odd_iff.mpr (by
                    rcases (hm_prime q hq).eq_two_or_odd with h2 | ho
                    · exact absurd h2 (hm_odd q hq)
                    · exact ho)
                  rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hq_odd,
                    ← jacobiSym.legendreSym.to_jacobiSym]
                have hgen : ∀ l : List ℕ, (∀ q ∈ l, jacobiSym (p : ℤ) q = legendreSym p (q : ℤ)) →
                    (l.map (fun q => jacobiSym (p : ℤ) q)).prod = legendreSym p (l.prod : ℤ) := by
                  intro l
                  induction l with
                  | nil => intro _; simp
                  | cons q qs ih =>
                    intro h
                    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, legendreSym.mul]
                    rw [h q (by simp), ih (fun r hr => h r (by simp [hr]))]
                exact hgen m hall
              rw [h2fac, hlist_eq, ← legendreSym.mul]
              congr 1
              exact_mod_cast hn_factor.symm
            rw [hψp_eq]
            exact ap_congruent_twist_zmod hp2 n hpn
          · -- `p % 4 = 3`: both `a_p(En) = 0` and `a_p(E1) = 0`!
            have hn_ne : (n : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpn
            rw [ap_congruent_3mod4_zero h3 ((n : ZMod p) ^ 2) (pow_ne_zero 2 hn_ne),
              ap_congruent_3mod4_zero h3 1 one_ne_zero, mul_zero]
        -- Assemble `fEn v = ψ.pmul (fE1 v)` via `coeff_inv_quad_twist`!
        ext k
        simp only [ArithmeticFunction.pmul_apply]
        by_cases hpow : ∃ r : ℕ, k = p ^ r
        · obtain ⟨r, rfl⟩ := hpow
          have hψpr : ψ (p ^ r) = (ψ p) ^ r := by
            induction r with
            | zero => simpa using hψ1
            | succ r ih => rw [pow_succ, hψm, ih, pow_succ]
          rw [hψpr]
          dsimp only [fEn, fE1]
          rw [WeierstrassCurve.localEulerFactor, WeierstrassCurve.localEulerFactor,
            ← hcard_eq, ArithmeticFunction.ofPowerSeries_apply_pow (hcard_eq ▸ hp_gt1),
            ArithmeticFunction.ofPowerSeries_apply_pow (hcard_eq ▸ hp_gt1)]
          unfold WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
          have hcard_eq' : Nat.card (ResidueField R) = p := hcard_eq
          dsimp only [R, L] at hEn_min_good hE1_min_good hcard_eq hap_eq
          simp only [if_pos hEn_min_good, if_pos hE1_min_good, hcard_eq, hcard_eq', hap_eq]
          exact coeff_inv_quad_twist hψp_sq r
        · have h0E1 : fE1 v k = 0 := by
            dsimp only [fE1]
            rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply (hcard_eq ▸ hp_gt1)]
            exact Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ => hpow ⟨r, (hcard_eq ▸ hr).symm⟩)
          have h0En : fEn v k = 0 := by
            dsimp only [fEn]
            rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply (hcard_eq ▸ hp_gt1)]
            exact Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ => hpow ⟨r, (hcard_eq ▸ hr).symm⟩)
          rw [h0E1, h0En, mul_zero]
  -- Global Euler product assembly!
  have hfin_le : ∀ N : ℕ, {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ≤ N}.Finite := by
    intro N
    have hsub : {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ≤ N} ⊆
        (HeightOneSpectrum.asIdeal) ⁻¹' (⋃ k ∈ Finset.range (N + 1), {I : Ideal (𝓞 ℚ) | Ideal.absNorm I = k}) := by
      intro v hv
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨Ideal.absNorm v.asIdeal, Nat.lt_succ_of_le hv, rfl⟩
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.preimage (fun v₁ _ v₂ _ h => HeightOneSpectrum.ext h)
      ((Finset.finite_toSet _).biUnion fun k _ => Ideal.finite_setOfPred_absNorm_eq k)
  have htE1 : ∀ k : ℕ, ∀ᶠ v in cofinite, fE1 v k = (1 : ArithmeticFunction ℤ) k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Eventually.of_forall fun v => by simp [fE1]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk1
      · refine Eventually.of_forall fun v => ?_
        change fE1 v 1 = (1 : ArithmeticFunction ℤ) 1
        have hfin := finite_residueField_adicCompletionIntegers v
        have hq : 1 < Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) := by
          rw [card_residueField_adicCompletionIntegers v]; exact one_lt_absNorm_heightOne v
        dsimp only [fE1]
        rw [show (1 : ℕ) = Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) ^ 0 by simp,
          WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply_pow hq]
        simp [WeierstrassCurve.localPowerSeries, PowerSeries.coeff_zero_eq_constantCoeff]
      · refine Filter.mem_cofinite.mpr ((hfin_le k).subset fun v hv => ?_)
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hv
        rw [ArithmeticFunction.one_apply_ne hk1.ne'] at hv
        have hfin := finite_residueField_adicCompletionIntegers v
        have hcard_v := card_residueField_adicCompletionIntegers v
        have hq : 1 < Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) :=
          hcard_v ▸ one_lt_absNorm_heightOne v
        by_contra hgt
        apply hv
        dsimp only [fE1]
        rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply hq]
        refine Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ => ?_)
        rw [hcard_v] at hr
        have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
        exact hgt (hr ▸ Nat.le_self_pow hr0 _)
  have htEn : ∀ k : ℕ, ∀ᶠ v in cofinite, fEn v k = (1 : ArithmeticFunction ℤ) k := by
    intro k
    filter_upwards [htE1 k] with v hv
    rw [(hlocal_both v).1, ArithmeticFunction.pmul_apply, hv]
    rcases eq_or_ne k 1 with rfl | hk1
    · simp [hψ1]
    · simp [ArithmeticFunction.one_apply_ne hk1]
  have hL_eq : ∀ k : ℕ, En.LFunction k = ψ k * E1.LFunction k := by
    intro k
    have hev1 := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo fE1 htE1 k
    have hevn := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo fEn htEn k
    rw [Filter.eventually_atTop] at hev1 hevn
    obtain ⟨s₁, hs₁⟩ := hev1
    obtain ⟨s₂, hs₂⟩ := hevn
    set s := s₁ ∪ s₂
    have hE1_s : (∏ v ∈ s, fE1 v) k = E1.LFunction k := by
      have h := hs₁ s Finset.subset_union_left
      rw [h, WeierstrassCurve.LFunction]
      congr 2; funext v
      dsimp only [fE1]
      congr 1
      exact congrArg (fun inst => @WeierstrassCurve.baseChange ℚ _ E1 (v.adicCompletion ℚ) _ inst)
        (algebra_rat_adicCompletion_eq v)
    have hEn_s : (∏ v ∈ s, fEn v) k = En.LFunction k := by
      have h := hs₂ s Finset.subset_union_right
      rw [h, WeierstrassCurve.LFunction]
      congr 2; funext v
      dsimp only [fEn]
      congr 1
      exact congrArg (fun inst => @WeierstrassCurve.baseChange ℚ _ En (v.adicCompletion ℚ) _ inst)
        (algebra_rat_adicCompletion_eq v)
    rw [← hE1_s, ← hEn_s]
    have hprod_eq : ∏ v ∈ s, fEn v = ArithmeticFunction.pmul ψ (∏ v ∈ s, fE1 v) := by
      rw [pmul_finset_prod s hψ1 hψm fE1]
      exact Finset.prod_congr rfl fun v _ => (hlocal_both v).1
    rw [hprod_eq, ArithmeticFunction.pmul_apply]
  -- Vanishing of `E1.LFunction k` whenever `k % 4 ≠ 1`!
  have hE1_zero : ∀ k : ℕ, k % 4 ≠ 1 → E1.LFunction k = 0 := by
    intro k hk4
    have hev1 := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo fE1 htE1 k
    rw [Filter.eventually_atTop] at hev1
    obtain ⟨s, hs⟩ := hev1
    have hE1_s : (∏ v ∈ s, fE1 v) k = E1.LFunction k := by
      have h := hs s (Finset.Subset.refl s)
      rw [h, WeierstrassCurve.LFunction]
      congr 2; funext v
      dsimp only [fE1]
      congr 1
      exact congrArg (fun inst => @WeierstrassCurve.baseChange ℚ _ E1 (v.adicCompletion ℚ) _ inst)
        (algebra_rat_adicCompletion_eq v)
    rw [← hE1_s]
    have hfinset : ∀ (t : Finset (HeightOneSpectrum (𝓞 ℚ))) (m₀ : ℕ),
        m₀ % 4 ≠ 1 → (∏ v ∈ t, fE1 v) m₀ = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro m₀ hm₀
        rw [Finset.prod_empty]
        have hm1 : m₀ ≠ 1 := fun h => hm₀ (by simp [h])
        exact ArithmeticFunction.one_apply_ne hm1
      | @insert v t hv ih =>
        intro m₀ hm₀
        rw [Finset.prod_insert hv, ArithmeticFunction.mul_apply]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hmul : x.1 * x.2 = m₀ := (Nat.mem_divisorsAntidiagonal.mp hx).1
        by_cases h1 : fE1 v x.1 = 0
        · simp [h1]
        · have hx1 : x.1 % 4 = 1 := (hlocal_both v).2 x.1 h1
          have hx2 : x.2 % 4 ≠ 1 := by
            intro h2
            apply hm₀
            rw [← hmul, Nat.mul_mod, hx1, h2]
          rw [ih x.2 hx2, mul_zero]
    exact hfinset s k hk4
  -- Final assembly for every `j : ℕ`!
  intro j
  set k := j + 1
  have hkC : (k : ℂ) = (j : ℂ) + 1 := by dsimp only [k]; push_cast; ring
  change (E1.LFunction k : ℂ) * phase j qrat *
      (m.map (fun p => ∑ x : Fin p, (χ p x : ℂ) * phase j ((x.val : ℚ) / p))).prod =
    K * (En.LFunction k : ℂ)
  by_cases hk4 : k % 4 = 1
  · -- `k % 4 = 1`: Gauss sum product + 1/8 phase equals `K * ψ k`!
    have hgauss_prod : (m.map (fun p => ∑ x : Fin p, (χ p x : ℂ) * phase j ((x.val : ℚ) / p))).prod =
        ((m.map (fun p => jacobiSym (k : ℤ) p)).prod : ℂ) * (m.map G).prod := by
      have hterm : ∀ p ∈ m,
          (∑ x : Fin p, (χ p x : ℂ) * phase j ((x.val : ℚ) / p)) =
            (jacobiSym (k : ℤ) p : ℂ) * G p := by
        intro p hp_mem
        have : Fact p.Prime := ⟨hm_prime p hp_mem⟩
        have hshift := gauss_sum_shift (hm_odd p hp_mem) k
        refine (Finset.sum_congr rfl fun x _ => ?_).trans hshift
        dsimp only [phase]; rw [hkC]
      have hmap : m.map (fun p => ∑ x : Fin p, (χ p x : ℂ) * phase j ((x.val : ℚ) / p)) =
          m.map (fun p => (jacobiSym (k : ℤ) p : ℂ) * G p) :=
        List.map_congr_left hterm
      rw [hmap]
      have hgen : ∀ l : List ℕ, (l.map (fun p => (jacobiSym (k : ℤ) p : ℂ) * G p)).prod =
          ((l.map (fun p => jacobiSym (k : ℤ) p)).prod : ℂ) * (l.map G).prod := by
        intro l
        induction l with
        | nil => simp
        | cons q qs ih =>
          simp only [List.map_cons, List.prod_cons, Int.cast_mul, ih]
          ring
      exact hgen m
    have hphase_q : phase j qrat =
        (if n % 2 = 0 then Complex.exp (2 * Real.pi * Complex.I * ((1 / 8 : ℚ) : ℂ)) else 1) *
          ((if n % 2 = 0 then jacobiSym 2 k else 1 : ℤ) : ℂ) := by
      dsimp only [phase, qrat]
      split_ifs
      · rw [← hkC]; exact phase_one_eighth_of_mod_four_eq_one k hk4
      · simp
    have hψk : (ψ k : ℂ) = ((if n % 2 = 0 then jacobiSym 2 k else 1 : ℤ) : ℂ) *
        ((m.map (fun p => jacobiSym (k : ℤ) p)).prod : ℂ) := by
      have hnot0 : ¬ (k = 0 ∨ k % 2 = 0) := by omega
      simp only [ψ, ArithmeticFunction.coe_mk, if_neg hnot0, Int.cast_mul]
    rw [hL_eq k, Int.cast_mul, hψk, hgauss_prod, hphase_q]
    dsimp only [K]
    ring
  · -- `k % 4 ≠ 1`: both `E1.LFunction k = 0` and `En.LFunction k = 0`!
    have ha0 : E1.LFunction k = 0 := hE1_zero k hk4
    have hb0 : En.LFunction k = 0 := by rw [hL_eq k, ha0, mul_zero]
    rw [ha0, hb0]
    simp

end TwistCore

end CongruentGauss

/-- Final solution closing `WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H2.R2.H3`. -/
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R2.H3 :=
  CongruentGauss.congruent_gauss_twist
