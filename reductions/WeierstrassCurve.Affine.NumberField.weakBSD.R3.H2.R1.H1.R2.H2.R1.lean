import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2

/-!
# Separate the completed functional equation from the parity of the rank

A local completed functional equation with a constant multiplier determines
that multiplier by the parity of the first nonzero Laurent exponent. The
archimedean completion is an analytic unit at the center, so the exponent
is the order of the uncompleted meromorphic L-function. The zero germ
satisfies the equation for every multiplier.
-/

-- Credit: @pRizz. The leading-term reflection lemma is from @iansltx's R3.H2.R1.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2_H2_R1

open Filter Topology
open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1.Aux (reflect_order_sign)

private theorem completion_unit (c : ℝ) (d : ℕ) (hc : 0 < c) :
    AnalyticAt ℂ (fun z : ℂ => (c : ℂ) ^ (-z) * Complex.Gamma z ^ d) 1 ∧
      (c : ℂ) ^ (-(1 : ℂ)) * Complex.Gamma 1 ^ d ≠ 0 := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hpow : AnalyticAt ℂ (fun z : ℂ => (c : ℂ) ^ (-z)) 1 := by
    have h : (fun z : ℂ => (c : ℂ) ^ (-z)) =
        fun z => Complex.exp (Complex.log (c : ℂ) * (-z)) :=
      funext fun z => Complex.cpow_def_of_ne_zero hc0 _
    rw [h]
    fun_prop
  have hGamma : AnalyticAt ℂ Complex.Gamma 1 := by
    refine DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re}) ?_
      ((Complex.isOpen_re_gt 0).mem_nhds (by norm_num))
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro m hm
    have hre := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    change 0 < z.re at hz
    linarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨hpow.mul (hGamma.pow d), ?_⟩
  rw [Complex.Gamma_one, one_pow, mul_one]
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl hc0)

/-- A completed local reflection at a finite order has the sign of that order. -/
theorem multiplier_of_finite_order {L : ℂ → ℂ} {c : ℝ} {d : ℕ} {w : ℂ} {m : ℤ}
    (hc : 0 < c) (hL : MeromorphicAt L 1)
    (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ))
    (hfe : ∀ᶠ z : ℂ in 𝓝[≠] 1,
      (c : ℂ) ^ (-(2 - z)) * Complex.Gamma (2 - z) ^ d * L (2 - z) =
        w * ((c : ℂ) ^ (-z) * Complex.Gamma z ^ d * L z)) :
    w = (-1 : ℂ) ^ m := by
  let A : ℂ → ℂ := fun z => (c : ℂ) ^ (-z) * Complex.Gamma z ^ d
  obtain ⟨ha, ha₁⟩ := completion_unit c d hc
  have ha' : AnalyticAt ℂ A 1 := ha
  have ha₁' : A 1 ≠ 0 := ha₁
  have horder : meromorphicOrderAt (A * L) 1 = (m : WithTop ℤ) :=
    (meromorphicOrderAt_mul_of_ne_zero ha' ha₁').trans hm
  have hw : ContinuousAt (fun _ : ℂ => w) 1 := continuousAt_const
  exact reflect_order_sign (ha'.meromorphicAt.mul hL) horder hw hfe

private theorem sign_mod_two (m : ℤ) :
    (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m % 2) := by
  have hn : (-1 : ℂ) ≠ 0 := by norm_num
  calc
    (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m % 2 + 2 * (m / 2)) := by
      have h : m % 2 + 2 * (m / 2) = m := by omega
      rw [h]
    _ = (-1 : ℂ) ^ (m % 2) := by
      rw [zpow_add₀ hn, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
        one_zpow, mul_one]

private theorem sign_eq_iff_parity (m n : ℤ) :
    (-1 : ℂ) ^ m = (-1 : ℂ) ^ n ↔ m ≡ n [ZMOD 2] := by
  rw [sign_mod_two m, sign_mod_two n]
  change (-1 : ℂ) ^ (m % 2) = (-1 : ℂ) ^ (n % 2) ↔ m % 2 = n % 2
  refine ⟨fun h => ?_, fun h => congrArg ((-1 : ℂ) ^ ·) h⟩
  by_contra hne
  have hm0 := Int.emod_nonneg m (by decide : (2 : ℤ) ≠ 0)
  have hn0 := Int.emod_nonneg n (by decide : (2 : ℤ) ≠ 0)
  have hm2 := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 2)
  have hn2 := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 2)
  rcases (show (m % 2 = 0 ∧ n % 2 = 1) ∨ (m % 2 = 1 ∧ n % 2 = 0) by omega)
    with ⟨hm, hn⟩ | ⟨hm, hn⟩ <;> norm_num [hm, hn] at h

/-- Local completed Hasse–Weil functional equation, with an unspecified multiplier. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ (c : ℝ) (w : ℂ), 0 < c ∧
      ∀ᶠ z : ℂ in 𝓝[≠] 1,
        (c : ℂ) ^ (-(2 - z)) * Complex.Gamma (2 - z) ^ Module.finrank ℚ K * L (2 - z) =
          w * ((c : ℂ) ^ (-z) * Complex.Gamma z ^ Module.finrank ℚ K * L z)

/-- Parity of the analytic order when it is finite, independent of any functional equation. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ) (m : ℤ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    m ≡ (Module.finrank ℤ E.Point : ℤ) [ZMOD 2]

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2.H2 := by
  intro heq hpar K _ _ _ E _ L hL
  obtain ⟨c, w, hc, hfe⟩ := heq K E L hL
  refine ⟨c, hc, ?_⟩
  cases hm : meromorphicOrderAt L 1 with
  | top =>
    have hzero : ∀ᶠ z : ℂ in 𝓝[≠] 1, L z = 0 := meromorphicOrderAt_eq_top_iff.mp hm
    have href : Tendsto (fun z : ℂ => 2 - z) (𝓝[≠] 1) (𝓝[≠] 1) := by
      simp only [Tendsto, map_subLeft_nhdsNE, show (2 : ℂ) - 1 = 1 by norm_num, le_refl]
    filter_upwards [hzero, href.eventually hzero] with z hz h'z
    simp [hz, h'z]
  | coe m =>
    have hw := multiplier_of_finite_order hc (hL.1 1) hm hfe
    have hs := (sign_eq_iff_parity m (Module.finrank ℤ E.Point)).mpr
      (hpar K E L m hL hm)
    rw [zpow_natCast] at hs
    simpa only [hw, hs] using hfe

/-- The two conditions together have exactly the strength of the original signed equation. -/
theorem signed_iff :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2.H2 ↔ H1 ∧ H2 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => main h.1 h.2⟩
  · intro K _ _ _ E _ L hL
    obtain ⟨c, hc, hfe⟩ := h K E L hL
    exact ⟨c, (-1 : ℂ) ^ Module.finrank ℤ E.Point, hc, hfe⟩
  · intro K _ _ _ E _ L m hL hm
    obtain ⟨c, hc, hfe⟩ := h K E L hL
    have hw := multiplier_of_finite_order hc (hL.1 1) hm hfe
    exact (sign_eq_iff_parity m (Module.finrank ℤ E.Point)).mp
      (by rw [zpow_natCast]; exact hw.symm)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2_H2_R1
