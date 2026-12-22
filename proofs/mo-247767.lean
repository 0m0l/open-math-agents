import OMAStatements.S_mo_247767
import Mathlib

namespace MO247767

section CroftonMeasure

open scoped BigOperators ENNReal RealInnerProductSpace
open MeasureTheory

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def totalCurv (γ : ℝ → E) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (t : Fin k → ℝ) (_ : 3 ≤ k) (_ : StrictMono t)
      (_ : ∀ i, t i ∈ Set.Ico (0 : ℝ) 1),
    ENNReal.ofReal (∑ i : Fin k,
      InnerProductGeometry.angle
        (γ (t i) - γ (t ((finRotate k).symm i)))
        (γ (t (finRotate k i)) - γ (t i)))

def ball3 : Set E := Metric.ball (0 : E) 1

lemma ball3_measurable : MeasurableSet ball3 := Metric.isOpen_ball.measurableSet

lemma volume_ball3_pos : 0 < volume ball3 :=
  Metric.measure_ball_pos volume 0 zero_lt_one

lemma volume_ball3_lt_top : volume ball3 < ⊤ :=
  measure_ball_lt_top

-- Rotation about the z-axis in EuclideanSpace ℝ (Fin 3)
noncomputable def rotZFun (φ : ℝ) : E →ₗ[ℝ] E where
  toFun u := WithLp.toLp 2 fun i : Fin 3 =>
    match i with
    | 0 => Real.cos φ * u 0 - Real.sin φ * u 1
    | 1 => Real.sin φ * u 0 + Real.cos φ * u 1
    | 2 => u 2
  map_add' u v := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by
    ext i; fin_cases i <;> simp <;> ring

lemma rotZFun_norm (φ : ℝ) (u : E) : ‖rotZFun φ u‖ = ‖u‖ := by
  have hsq : ‖rotZFun φ u‖ ^ 2 = ‖u‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (Real.cos φ * u 0 - Real.sin φ * u 1) ^ 2 +
        (Real.sin φ * u 0 + Real.cos φ * u 1) ^ 2 + u 2 ^ 2 =
        u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2
    have hsc := Real.sin_sq_add_cos_sq φ
    calc
      (Real.cos φ * u 0 - Real.sin φ * u 1) ^ 2 +
          (Real.sin φ * u 0 + Real.cos φ * u 1) ^ 2 + u 2 ^ 2
        = (Real.sin φ ^ 2 + Real.cos φ ^ 2) * (u 0 ^ 2 + u 1 ^ 2) + u 2 ^ 2 := by ring
      _ = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by rw [hsc, one_mul]
  nlinarith [norm_nonneg (rotZFun φ u), norm_nonneg u]

lemma rotZFun_comp_neg (φ : ℝ) (u : E) : rotZFun φ (rotZFun (-φ) u) = u := by
  have hsc := Real.sin_sq_add_cos_sq φ
  ext i
  fin_cases i
  · change Real.cos φ * (Real.cos (-φ) * u 0 - Real.sin (-φ) * u 1) -
        Real.sin φ * (Real.sin (-φ) * u 0 + Real.cos (-φ) * u 1) = u 0
    rw [Real.cos_neg, Real.sin_neg]
    calc
      Real.cos φ * (Real.cos φ * u 0 - -Real.sin φ * u 1) -
          Real.sin φ * (-Real.sin φ * u 0 + Real.cos φ * u 1)
        = (Real.sin φ ^ 2 + Real.cos φ ^ 2) * u 0 := by ring
      _ = u 0 := by rw [hsc, one_mul]
  · change Real.sin φ * (Real.cos (-φ) * u 0 - Real.sin (-φ) * u 1) +
        Real.cos φ * (Real.sin (-φ) * u 0 + Real.cos (-φ) * u 1) = u 1
    rw [Real.cos_neg, Real.sin_neg]
    calc
      Real.sin φ * (Real.cos φ * u 0 - -Real.sin φ * u 1) +
          Real.cos φ * (-Real.sin φ * u 0 + Real.cos φ * u 1)
        = (Real.sin φ ^ 2 + Real.cos φ ^ 2) * u 1 := by ring
      _ = u 1 := by rw [hsc, one_mul]
  · rfl

noncomputable def rotZ (φ : ℝ) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.ofBounds
    (LinearEquiv.ofLinearMap (rotZFun φ) (rotZFun (-φ))
      (LinearMap.ext fun u => rotZFun_comp_neg φ u)
      (LinearMap.ext fun u => by simpa [neg_neg] using rotZFun_comp_neg (-φ) u))
    (fun u => by simp [rotZFun_norm])
    (fun u => by simp [rotZFun_norm])

lemma rotZ_apply0 (φ : ℝ) (u : E) :
    (rotZ φ u) 0 = Real.cos φ * u 0 - Real.sin φ * u 1 := rfl

lemma rotZ_apply1 (φ : ℝ) (u : E) :
    (rotZ φ u) 1 = Real.sin φ * u 0 + Real.cos φ * u 1 := rfl

lemma rotZ_apply2 (φ : ℝ) (u : E) :
    (rotZ φ u) 2 = u 2 := rfl

lemma rotZ_comp_neg (φ : ℝ) (u : E) : rotZ φ (rotZ (-φ) u) = u :=
  rotZFun_comp_neg φ u

-- 3D angular wedge inside ball3
def wedge3 (a b : ℝ) : Set E :=
  {u ∈ ball3 | ∃ ρ > 0, ∃ θ ∈ Set.Ioo a b,
    u 0 = ρ * Real.cos θ ∧ u 1 = ρ * Real.sin θ}

lemma rotZ_preimage_wedge3 (φ a b : ℝ) :
    (rotZ φ) ⁻¹' wedge3 (a + φ) (b + φ) = wedge3 a b := by
  ext u
  simp only [Set.mem_preimage, wedge3, Set.mem_ofPred_eq, ball3, Metric.mem_ball, dist_zero_right,
    LinearIsometryEquiv.norm_map]
  constructor
  · rintro ⟨hu, ρ, hρ, θ, ⟨hθa, hθb⟩, h0, h1⟩
    have hsc := Real.sin_sq_add_cos_sq φ
    rw [rotZ_apply0] at h0
    rw [rotZ_apply1] at h1
    refine ⟨hu, ρ, hρ, θ - φ, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [Real.cos_sub]
      calc
        u 0 = (Real.sin φ ^ 2 + Real.cos φ ^ 2) * u 0 := by rw [hsc, one_mul]
        _ = Real.cos φ * (Real.cos φ * u 0 - Real.sin φ * u 1) +
            Real.sin φ * (Real.sin φ * u 0 + Real.cos φ * u 1) := by ring
        _ = Real.cos φ * (ρ * Real.cos θ) + Real.sin φ * (ρ * Real.sin θ) := by rw [h0, h1]
        _ = ρ * (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) := by ring
    · rw [Real.sin_sub]
      calc
        u 1 = (Real.sin φ ^ 2 + Real.cos φ ^ 2) * u 1 := by rw [hsc, one_mul]
        _ = Real.cos φ * (Real.sin φ * u 0 + Real.cos φ * u 1) -
            Real.sin φ * (Real.cos φ * u 0 - Real.sin φ * u 1) := by ring
        _ = Real.cos φ * (ρ * Real.sin θ) - Real.sin φ * (ρ * Real.cos θ) := by rw [h0, h1]
        _ = ρ * (Real.sin θ * Real.cos φ - Real.cos θ * Real.sin φ) := by ring
  · rintro ⟨hu, ρ, hρ, θ, ⟨hθa, hθb⟩, h0, h1⟩
    refine ⟨hu, ρ, hρ, θ + φ, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [rotZ_apply0, h0, h1, Real.cos_add]; ring
    · rw [rotZ_apply1, h0, h1, Real.sin_add]; ring

lemma volume_wedge3_shift (φ a b : ℝ) :
    volume (wedge3 (a + φ) (b + φ)) = volume (wedge3 a b) := by
  rw [← rotZ_preimage_wedge3 φ a b]
  exact ((rotZ φ).measurePreserving.measure_preimage_emb
    (rotZ φ).toHomeomorph.isOpenEmbedding.measurableEmbedding _).symm

lemma volume_plane_zero (v : E) (hv : v ≠ 0) :
    volume {u : E | ⟪v, u⟫ = 0} = 0 := by
  let S : Submodule ℝ E :=
    { carrier := {u : E | ⟪v, u⟫ = 0}
      add_mem' := fun {x y} hx hy => by
        change ⟪v, x + y⟫ = 0
        rw [inner_add_right, show ⟪v, x⟫ = 0 from hx, show ⟪v, y⟫ = 0 from hy, add_zero]
      zero_mem' := by change ⟪v, 0⟫ = 0; exact inner_zero_right v
      smul_mem' := fun c x hx => by
        change ⟪v, c • x⟫ = 0
        rw [inner_smul_right, show ⟪v, x⟫ = 0 from hx, mul_zero] }
  have hne : S ≠ ⊤ := by
    intro htop
    have hvS : v ∈ S := by rw [htop]; trivial
    have h0 : ⟪v, v⟫ = 0 := hvS
    exact hv (inner_self_eq_zero.mp h0)
  exact Measure.addHaar_submodule volume S hne

lemma volume_ray_plane_zero (θ : ℝ) :
    volume {u : E | Real.sin θ * u 0 - Real.cos θ * u 1 = 0} = 0 := by
  let v : E := WithLp.toLp 2 ![Real.sin θ, -Real.cos θ, 0]
  have hv : v ≠ 0 := by
    intro h
    have h0 : Real.sin θ = 0 := by simpa [v] using congrFun (congrArg WithLp.ofLp h) 0
    have h1 : Real.cos θ = 0 := by simpa [v] using congrFun (congrArg WithLp.ofLp h) 1
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hset : {u : E | Real.sin θ * u 0 - Real.cos θ * u 1 = 0} = {u : E | ⟪v, u⟫ = 0} := by
    ext u
    simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact volume_plane_zero v hv

lemma wedge3_measurable (a b : ℝ) (hab : a ≤ b) : MeasurableSet (wedge3 a b) := by
  by_cases hlt : a < b
  · have hopen : IsOpen (wedge3 a b) := by
      rw [Metric.isOpen_iff]
      intro u hu
      rcases hu with ⟨hub, ρ, hρ, θ, ⟨hθa, hθb⟩, h0, h1⟩
      have hru : ‖u‖ < 1 := by simpa [ball3, Metric.mem_ball, dist_zero_right] using hub
      have hmargin : 0 < min (θ - a) (b - θ) := lt_min (by linarith) (by linarith)
      let η : ℝ := min (min (θ - a) (b - θ)) (Real.pi / 4)
      have hη_pos : 0 < η := lt_min hmargin (by positivity)
      have hη_le : η ≤ Real.pi / 4 := min_le_right _ _
      have hsin_pos : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη_pos (by linarith [Real.pi_pos])
      let δ : ℝ := min (1 - ‖u‖) (ρ * Real.sin η / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
      refine ⟨δ, hδ_pos, fun w hw => ?_⟩
      have hdist : ‖w - u‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hwb : w ∈ ball3 := by
        simp only [ball3, Metric.mem_ball, dist_zero_right]
        have h1' : ‖w‖ ≤ ‖w - u‖ + ‖u‖ := by simpa using norm_add_le (w - u) u
        have h2' : δ ≤ 1 - ‖u‖ := min_le_left _ _
        linarith
      let w' := rotZ (-θ) w
      have hu'0 : (rotZ (-θ) u) 0 = ρ := by
        rw [rotZ_apply0, h0, h1, Real.cos_neg, Real.sin_neg]
        have hsc := Real.sin_sq_add_cos_sq θ
        calc
          Real.cos θ * (ρ * Real.cos θ) - -Real.sin θ * (ρ * Real.sin θ)
            = ρ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
          _ = ρ := by rw [hsc, mul_one]
      have hu'1 : (rotZ (-θ) u) 1 = 0 := by
        rw [rotZ_apply1, h0, h1, Real.cos_neg, Real.sin_neg]
        ring
      have hdiff' : ‖w' - rotZ (-θ) u‖ < δ := by
        have : w' - rotZ (-θ) u = rotZ (-θ) (w - u) := by simp [w']
        rw [this, LinearIsometryEquiv.norm_map]
        exact hdist
      have hw'0_diff : |w' 0 - ρ| < δ := by
        have hc : |w' 0 - (rotZ (-θ) u) 0| ≤ ‖w' - rotZ (-θ) u‖ := by
          simpa using PiLp.norm_apply_le (w' - rotZ (-θ) u) 0
        rw [hu'0] at hc
        linarith
      have hw'1_diff : |w' 1| < δ := by
        have hc : |w' 1 - (rotZ (-θ) u) 1| ≤ ‖w' - rotZ (-θ) u‖ := by
          simpa using PiLp.norm_apply_le (w' - rotZ (-θ) u) 1
        rw [hu'1, sub_zero] at hc
        linarith
      have hδ2 : δ ≤ ρ * Real.sin η / 2 := min_le_right _ _
      have hsin_le1 : Real.sin η ≤ 1 := Real.sin_le_one η
      have hw'0_pos : 0 < w' 0 := by
        have := abs_lt.mp hw'0_diff
        nlinarith
      let ρ' : ℝ := Real.sqrt (w' 0 ^ 2 + w' 1 ^ 2)
      have hρ'_pos : 0 < ρ' := Real.sqrt_pos.mpr (by nlinarith)
      let ψ : ℝ := Real.arctan (w' 1 / w' 0)
      have hcosψ : Real.cos ψ = w' 0 / ρ' := by
        rw [Real.cos_arctan]
        have h1 : 1 + (w' 1 / w' 0) ^ 2 = (w' 0 ^ 2 + w' 1 ^ 2) / w' 0 ^ 2 := by
          field_simp
        rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (le_of_lt hw'0_pos)]
        dsimp [ρ']
        field_simp
      have hsinψ : Real.sin ψ = w' 1 / ρ' := by
        rw [Real.sin_arctan]
        have h1 : 1 + (w' 1 / w' 0) ^ 2 = (w' 0 ^ 2 + w' 1 ^ 2) / w' 0 ^ 2 := by
          field_simp
        rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (le_of_lt hw'0_pos)]
        dsimp [ρ']
        field_simp
      have hψ_abs : |ψ| < η := by
        have htan : |w' 1 / w' 0| < Real.tan η := by
          rw [abs_div, abs_of_pos hw'0_pos]
          have hcos_pos : 0 < Real.cos η :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
          rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hw'0_pos hcos_pos]
          have hcos_le1 : Real.cos η ≤ 1 := Real.cos_le_one η
          have hw'0_lb : ρ / 2 < w' 0 := by
            have := abs_lt.mp hw'0_diff
            nlinarith
          have h1' : |w' 1| < ρ * Real.sin η / 2 := lt_of_lt_of_le hw'1_diff hδ2
          nlinarith
        have hη_lt : η < Real.pi / 2 := by linarith [Real.pi_pos]
        have hatan : Real.arctan (Real.tan η) = η :=
          Real.arctan_tan (by linarith) hη_lt
        rw [abs_lt] at htan ⊢
        constructor
        · have : -η = Real.arctan (-Real.tan η) := by rw [Real.arctan_neg, hatan]
          rw [this]
          exact Real.arctan_strictMono htan.1
        · rw [← hatan]
          exact Real.arctan_strictMono htan.2
      have hψ_bounds := abs_lt.mp hψ_abs
      have hη_a : η ≤ θ - a := le_trans (min_le_left _ _) (min_le_left _ _)
      have hη_b : η ≤ b - θ := le_trans (min_le_left _ _) (min_le_right _ _)
      have hw_eq : w = rotZ θ w' := (rotZ_comp_neg θ w).symm
      have hρ'_ne : ρ' ≠ 0 := ne_of_gt hρ'_pos
      refine ⟨hwb, ρ', hρ'_pos, θ + ψ, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [hw_eq, rotZ_apply0, Real.cos_add, hcosψ, hsinψ]
        field_simp
      · rw [hw_eq, rotZ_apply1, Real.sin_add, hcosψ, hsinψ]
        field_simp
    exact hopen.measurableSet
  · have h_eq : a = b := le_antisymm hab (le_of_not_gt hlt)
    subst h_eq
    have hempty : wedge3 a a = ∅ := by ext u; simp [wedge3]
    rw [hempty]
    exact MeasurableSet.empty

lemma exists_polar_2d (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ ρ > 0, ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      x = ρ * Real.cos θ ∧ y = ρ * Real.sin θ := by
  let z : ℂ := ⟨x, y⟩
  have hz : z ≠ 0 := by
    intro h0
    rcases h with hx | hy
    · exact hx (congrArg Complex.re h0)
    · exact hy (congrArg Complex.im h0)
  let ρ : ℝ := ‖z‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hz
  let a : ℝ := Complex.arg z
  have ha_mem : a ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
  have hcos : ρ * Real.cos a = x := by
    simp [ρ, a, z, Complex.norm_mul_cos_arg]
  have hsin : ρ * Real.sin a = y := by
    simp [ρ, a, z, Complex.norm_mul_sin_arg]
  by_cases ha0 : 0 ≤ a
  · refine ⟨ρ, hρ, a, ⟨ha0, by linarith [ha_mem.2, Real.pi_pos]⟩, hcos.symm, hsin.symm⟩
  · refine ⟨ρ, hρ, a + 2 * Real.pi, ⟨by linarith [ha_mem.1], by linarith⟩, ?_, ?_⟩
    · rw [Real.cos_add_two_pi]; exact hcos.symm
    · rw [Real.sin_add_two_pi]; exact hsin.symm

lemma polar_unique_angle {ρ₁ ρ₂ θ₁ θ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hcos : ρ₁ * Real.cos θ₁ = ρ₂ * Real.cos θ₂)
    (hsin : ρ₁ * Real.sin θ₁ = ρ₂ * Real.sin θ₂)
    (hdiff : |θ₁ - θ₂| < 2 * Real.pi) : θ₁ = θ₂ := by
  have hρ_sq : ρ₁ ^ 2 = ρ₂ ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq θ₁
    have h2 := Real.sin_sq_add_cos_sq θ₂
    calc
      ρ₁ ^ 2 = ρ₁ ^ 2 * (Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2) := by rw [h1, mul_one]
      _ = (ρ₁ * Real.sin θ₁) ^ 2 + (ρ₁ * Real.cos θ₁) ^ 2 := by ring
      _ = (ρ₂ * Real.sin θ₂) ^ 2 + (ρ₂ * Real.cos θ₂) ^ 2 := by rw [hsin, hcos]
      _ = ρ₂ ^ 2 * (Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2) := by ring
      _ = ρ₂ ^ 2 := by rw [h2, mul_one]
  have hρ_eq : ρ₁ = ρ₂ := by nlinarith
  subst hρ_eq
  have hc : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ (ne_of_gt hρ₁) hcos
  have hs : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ (ne_of_gt hρ₁) hsin
  have hcos_sub : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub, hc, hs]
    have := Real.sin_sq_add_cos_sq θ₂
    linarith
  rw [Real.cos_eq_one_iff] at hcos_sub
  rcases hcos_sub with ⟨k, hk⟩
  have hk0 : k = 0 := by
    by_contra hne
    have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h1 : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    rw [hk] at h1
    linarith
  subst hk0
  simp at hk
  linarith

lemma wedge3_add_volume (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 2 * Real.pi) :
    volume (wedge3 0 (a + b)) = volume (wedge3 0 a) + volume (wedge3 0 b) := by
  have hdisj : Disjoint (wedge3 0 a) (wedge3 a (a + b)) := by
    rw [Set.disjoint_left]
    intro u h1 h2
    rcases h1 with ⟨_, ρ₁, hρ₁, θ₁, ⟨h1a, h1b⟩, hc1, hs1⟩
    rcases h2 with ⟨_, ρ₂, hρ₂, θ₂, ⟨h2a, h2b⟩, hc2, hs2⟩
    have hdiff : |θ₁ - θ₂| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith
    have heq := polar_unique_angle hρ₁ hρ₂ (hc1.symm.trans hc2) (hs1.symm.trans hs2) hdiff
    linarith
  have hsub : wedge3 0 a ∪ wedge3 a (a + b) ⊆ wedge3 0 (a + b) := by
    rintro u (⟨hu, ρ, hρ, θ, ⟨h1, h2⟩, hc, hs⟩ | ⟨hu, ρ, hρ, θ, ⟨h1, h2⟩, hc, hs⟩)
    · exact ⟨hu, ρ, hρ, θ, ⟨h1, by linarith⟩, hc, hs⟩
    · exact ⟨hu, ρ, hρ, θ, ⟨by linarith, h2⟩, hc, hs⟩
  have hdiff_sub : wedge3 0 (a + b) \ (wedge3 0 a ∪ wedge3 a (a + b)) ⊆
      {u : E | Real.sin a * u 0 - Real.cos a * u 1 = 0} := by
    rintro u ⟨⟨hu, ρ, hρ, θ, ⟨h1, h2⟩, hc, hs⟩, hnot⟩
    have hθa : θ = a := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot (Or.inl ⟨hu, ρ, hρ, θ, ⟨h1, hlt⟩, hc, hs⟩)
      · exact hnot (Or.inr ⟨hu, ρ, hρ, θ, ⟨hgt, h2⟩, hc, hs⟩)
    subst hθa
    simp [hc, hs]; ring
  have hdiff_zero : volume (wedge3 0 (a + b) \ (wedge3 0 a ∪ wedge3 a (a + b))) = 0 :=
    measure_mono_null hdiff_sub (volume_ray_plane_zero a)
  have hunion : volume (wedge3 0 (a + b)) = volume (wedge3 0 a ∪ wedge3 a (a + b)) := by
    apply le_antisymm
    · calc
        volume (wedge3 0 (a + b))
          ≤ volume ((wedge3 0 a ∪ wedge3 a (a + b)) ∪
            (wedge3 0 (a + b) \ (wedge3 0 a ∪ wedge3 a (a + b)))) :=
              measure_mono (fun u hu => by by_cases h : u ∈ wedge3 0 a ∪ wedge3 a (a + b) <;> simp [h, hu])
        _ ≤ volume (wedge3 0 a ∪ wedge3 a (a + b)) +
            volume (wedge3 0 (a + b) \ (wedge3 0 a ∪ wedge3 a (a + b))) := measure_union_le _ _
        _ = volume (wedge3 0 a ∪ wedge3 a (a + b)) := by rw [hdiff_zero, add_zero]
    · exact measure_mono hsub
  rw [hunion, measure_union hdisj (wedge3_measurable a (a + b) (by linarith))]
  congr 1
  have hshift := volume_wedge3_shift a 0 b
  simpa [zero_add, add_comm] using hshift

lemma volume_wedge3_two_pi : volume (wedge3 0 (2 * Real.pi)) = volume ball3 := by
  apply le_antisymm
  · exact measure_mono (fun _ hu => hu.1)
  · have hdiff : ball3 \ wedge3 0 (2 * Real.pi) ⊆ {u : E | Real.sin 0 * u 0 - Real.cos 0 * u 1 = 0} := by
      rintro u ⟨hub, hnot⟩
      simp only [Set.mem_ofPred_eq, Real.sin_zero, zero_mul, Real.cos_zero, one_mul, zero_sub,
        neg_eq_zero]
      by_contra hu1
      rcases exists_polar_2d (u 0) (u 1) (Or.inr hu1) with ⟨ρ, hρ, θ, ⟨hθ0, hθ2⟩, hc, hs⟩
      have hθ_pos : 0 < θ := by
        rcases eq_or_lt_of_le hθ0 with rfl | hpos
        · rw [Real.sin_zero, mul_zero] at hs; exact (hu1 hs).elim
        · exact hpos
      exact hnot ⟨hub, ρ, hρ, θ, ⟨hθ_pos, hθ2⟩, hc, hs⟩
    have hzero : volume (ball3 \ wedge3 0 (2 * Real.pi)) = 0 :=
      measure_mono_null hdiff (volume_ray_plane_zero 0)
    calc
      volume ball3 ≤ volume (wedge3 0 (2 * Real.pi) ∪ (ball3 \ wedge3 0 (2 * Real.pi))) :=
        measure_mono (fun u hu => by by_cases h : u ∈ wedge3 0 (2 * Real.pi) <;> simp [h, hu])
      _ ≤ volume (wedge3 0 (2 * Real.pi)) + volume (ball3 \ wedge3 0 (2 * Real.pi)) :=
        measure_union_le _ _
      _ = volume (wedge3 0 (2 * Real.pi)) := by rw [hzero, add_zero]

lemma volume_wedge3_nat_mul (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (hna : (n : ℝ) * a ≤ 2 * Real.pi) :
    volume (wedge3 0 ((n : ℝ) * a)) = (n : ℝ≥0∞) * volume (wedge3 0 a) := by
  induction n with
  | zero =>
    have h0 : wedge3 0 0 = ∅ := by ext u; simp [wedge3]
    simp [h0]
  | succ k ih =>
    have hk : (k : ℝ) * a ≤ 2 * Real.pi := by
      have : ((k + 1 : ℕ) : ℝ) * a = (k : ℝ) * a + a := by push_cast; ring
      linarith
    have hadd : ((k + 1 : ℕ) : ℝ) * a = (k : ℝ) * a + a := by push_cast; ring
    rw [hadd, wedge3_add_volume ((k : ℝ) * a) a (by positivity) ha (by linarith), ih hk]
    push_cast
    ring

lemma volume_wedge3 (α : ℝ) (h0 : 0 ≤ α) (h2 : α ≤ 2 * Real.pi) :
    volume (wedge3 0 α) = ENNReal.ofReal (α / (2 * Real.pi)) * volume ball3 := by
  have hfin_ball : volume ball3 ≠ ⊤ := ne_of_lt volume_ball3_lt_top
  have hfin_w : ∀ x, volume (wedge3 0 x) ≠ ⊤ := fun x =>
    ne_of_lt (lt_of_le_of_lt (measure_mono (fun _ hu => hu.1)) volume_ball3_lt_top)
  let V : ℝ := (volume ball3).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  have hV_eq : ENNReal.ofReal V = volume ball3 := ENNReal.ofReal_toReal hfin_ball
  let f : ℝ → ℝ := fun x => (volume (wedge3 0 x)).toReal
  have hf_mono : ∀ {x y : ℝ}, x ≤ y → f x ≤ f y := fun hxy =>
    ENNReal.toReal_mono (hfin_w _) (measure_mono fun u ⟨hu, ρ, hρ, θ, ⟨h1, h2'⟩, hc, hs⟩ =>
      ⟨hu, ρ, hρ, θ, ⟨h1, lt_of_lt_of_le h2' hxy⟩, hc, hs⟩)
  have hf_rat : ∀ (m n : ℕ), 0 < n → m ≤ n →
      f ((m : ℝ) / (n : ℝ) * (2 * Real.pi)) = ((m : ℝ) / (n : ℝ)) * V := by
    intro m n hn hmn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hstep : volume (wedge3 0 ((2 * Real.pi) / (n : ℝ))) * (n : ℝ≥0∞) = volume ball3 := by
      rw [mul_comm, ← volume_wedge3_nat_mul n ((2 * Real.pi) / (n : ℝ)) (by positivity)
        (by rw [mul_div_cancel₀ _ hn0])]
      rw [mul_div_cancel₀ _ hn0, volume_wedge3_two_pi]
    have hmul : volume (wedge3 0 ((m : ℝ) * ((2 * Real.pi) / (n : ℝ)))) =
        (m : ℝ≥0∞) * volume (wedge3 0 ((2 * Real.pi) / (n : ℝ))) :=
      volume_wedge3_nat_mul m _ (by positivity) (by
        have hn_pos : (0 : ℝ) < n := by positivity
        rw [mul_div_assoc', div_le_iff₀ hn_pos]
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        nlinarith [Real.pi_pos])
    have heq_arg : (m : ℝ) / (n : ℝ) * (2 * Real.pi) = (m : ℝ) * ((2 * Real.pi) / (n : ℝ)) := by ring
    dsimp [f, V]
    rw [heq_arg, hmul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    have hstepR := congrArg ENNReal.toReal hstep
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hstepR
    have h1 : (volume (wedge3 0 (2 * Real.pi / (n : ℝ)))).toReal =
        (volume ball3).toReal / (n : ℝ) := by
      rw [eq_div_iff hn0]; exact hstepR
    rw [h1]; ring
  have hf_eq : f α = (α / (2 * Real.pi)) * V := by
    let t : ℝ := α / (2 * Real.pi)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr h2
    have hclose : ∀ n : ℕ, 0 < n → |f α - t * V| ≤ V / (n : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      let m : ℕ := Nat.floor (t * (n : ℝ))
      have hm_le : (m : ℝ) ≤ t * (n : ℝ) := Nat.floor_le (by positivity)
      have hm_lt : t * (n : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm_le_n : m ≤ n := by
        have : (m : ℝ) ≤ n := le_trans hm_le (by nlinarith)
        exact_mod_cast this
      have hlo : (m : ℝ) / (n : ℝ) * (2 * Real.pi) ≤ α := by
        have : (m : ℝ) / (n : ℝ) ≤ t := (div_le_iff₀ hn_pos).mpr hm_le
        dsimp [t] at this
        rwa [le_div_iff₀ (by positivity)] at this
      have hfl : ((m : ℝ) / (n : ℝ)) * V ≤ f α := by
        rw [← hf_rat m n hn hm_le_n]; exact hf_mono hlo
      have hfu : f α ≤ (((m : ℝ) + 1) / (n : ℝ)) * V := by
        by_cases hm1 : m + 1 ≤ n
        · have hhi : α ≤ ((m + 1 : ℕ) : ℝ) / (n : ℝ) * (2 * Real.pi) := by
            have : t ≤ ((m + 1 : ℕ) : ℝ) / (n : ℝ) := by
              rw [le_div_iff₀ hn_pos]; push_cast; linarith
            dsimp [t] at this
            rwa [div_le_iff₀ (by positivity)] at this
          have := hf_mono hhi
          rw [hf_rat (m + 1) n hn hm1] at this
          simpa [Nat.cast_add, Nat.cast_one] using this
        · have hmn : m = n := by omega
          have h1 : f α ≤ V := by
            have := hf_mono h2
            dsimp [f, V] at this ⊢
            rwa [volume_wedge3_two_pi] at this
          have h2' : (1 : ℝ) ≤ ((m : ℝ) + 1) / (n : ℝ) := by
            rw [one_le_div hn_pos, hmn]; linarith
          nlinarith
      have htm1 : (m : ℝ) / (n : ℝ) ≤ t := (div_le_iff₀ hn_pos).mpr hm_le
      have htm2 : t ≤ ((m : ℝ) + 1) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]; linarith
      have hsub_n : ((m : ℝ) + 1) / (n : ℝ) - (m : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by ring
      rw [abs_le]
      constructor
      · have h1 : (t - (m : ℝ) / (n : ℝ)) * V ≤ (1 / (n : ℝ)) * V :=
          mul_le_mul_of_nonneg_right (by linarith) hV_nonneg
        have h2 : (1 / (n : ℝ)) * V = V / (n : ℝ) := by ring
        linarith
      · have h1 : (((m : ℝ) + 1) / (n : ℝ) - t) * V ≤ (1 / (n : ℝ)) * V :=
          mul_le_mul_of_nonneg_right (by linarith) hV_nonneg
        have h2 : (1 / (n : ℝ)) * V = V / (n : ℝ) := by ring
        linarith
    by_contra hne
    have hpos : 0 < |f α - t * V| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (V / |f α - t * V|)
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have : (0 : ℝ) ≤ V / |f α - t * V| := by positivity
      simp at hn; linarith
    have hle := hclose n hn_pos
    have hlt : V / (n : ℝ) < |f α - t * V| := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hn
      linarith
    linarith
  rw [← ENNReal.ofReal_toReal (hfin_w α), ← hV_eq, ← ENNReal.ofReal_mul (by positivity)]
  congr 1

-- Explicit orthonormal-frame linear isometry aligning v -> e0 and w -> (cos α, sin α, 0)
lemma exists_isometry_of_frame (e0 e1 e2 : E)
    (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h2 : ‖e2‖ = 1)
    (h01 : ⟪e0, e1⟫ = 0) (h02 : ⟪e0, e2⟫ = 0) (h12 : ⟪e1, e2⟫ = 0) :
    ∃ L : E ≃ₗᵢ[ℝ] E,
      (∀ u : E, (L u) 0 = ⟪e0, u⟫) ∧
      (∀ u : E, (L u) 1 = ⟪e1, u⟫) ∧
      (∀ u : E, (L u) 2 = ⟪e2, u⟫) := by
  let fwd : E →ₗ[ℝ] E :=
    { toFun := fun u => WithLp.toLp 2 fun i : Fin 3 =>
        match i with | 0 => ⟪e0, u⟫ | 1 => ⟪e1, u⟫ | 2 => ⟪e2, u⟫
      map_add' := fun u v => by ext i; fin_cases i <;> simp [inner_add_right]
      map_smul' := fun c u => by ext i; fin_cases i <;> simp [inner_smul_right] }
  let bwd : E →ₗ[ℝ] E :=
    { toFun := fun x => x 0 • e0 + x 1 • e1 + x 2 • e2
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun c x => by simp [smul_add, smul_smul] }
  have h10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : ⟪e2, e0⟫ = 0 := by rw [real_inner_comm]; exact h02
  have h21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact h12
  have hn0 : ⟪e0, e0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h0]; norm_num
  have hn1 : ⟪e1, e1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have hn2 : ⟪e2, e2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have hcomp1 : ∀ x : E, fwd (bwd x) = x := by
    intro x
    ext i
    fin_cases i
    · change ⟪e0, x 0 • e0 + x 1 • e1 + x 2 • e2⟫ = x 0
      simp [inner_add_right, inner_smul_right, h0, h01, h02]
    · change ⟪e1, x 0 • e0 + x 1 • e1 + x 2 • e2⟫ = x 1
      simp [inner_add_right, inner_smul_right, h1, h10, h12]
    · change ⟪e2, x 0 • e0 + x 1 • e1 + x 2 • e2⟫ = x 2
      simp [inner_add_right, inner_smul_right, h2, h20, h21]
  have hbwd_norm : ∀ x : E, ‖bwd x‖ = ‖x‖ := by
    intro x
    have hsq : ‖bwd x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪x 0 • e0 + x 1 • e1 + x 2 • e2, x 0 • e0 + x 1 • e1 + x 2 • e2⟫ = ‖x‖ ^ 2
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hn0, hn1, hn2, h01, h02, h12, h10, h20, h21]
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (bwd x), norm_nonneg x]
  have hbwd_inj : Function.Injective bwd := by
    intro x y hxy
    have h0' : ‖bwd (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
    rw [hbwd_norm, norm_eq_zero] at h0'
    exact sub_eq_zero.mp h0'
  have hbwd_surj : Function.Surjective bwd :=
    LinearMap.injective_iff_surjective.mp hbwd_inj
  have hcomp2 : ∀ u : E, bwd (fwd u) = u := by
    intro u
    rcases hbwd_surj u with ⟨x, rfl⟩
    rw [hcomp1]
  have hfwd_norm : ∀ u : E, ‖fwd u‖ = ‖u‖ := by
    intro u
    rw [← hbwd_norm (fwd u), hcomp2]
  let L : E ≃ₗᵢ[ℝ] E :=
    LinearIsometryEquiv.ofBounds
      (LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hcomp1) (LinearMap.ext hcomp2))
      (fun u => by simp [hfwd_norm])
      (fun x => by simp [hbwd_norm])
  exact ⟨L, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

lemma exists_isometry_align (v w : E) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ L : E ≃ₗᵢ[ℝ] E,
      (∀ u : E, 0 < ⟪v, u⟫ ↔ 0 < (L u) 0) ∧
      (∀ u : E, ⟪w, u⟫ < 0 ↔
        Real.cos (InnerProductGeometry.angle v w) * (L u) 0 +
          Real.sin (InnerProductGeometry.angle v w) * (L u) 1 < 0) := by
  let α : ℝ := InnerProductGeometry.angle v w
  have hα0 : 0 ≤ α := InnerProductGeometry.angle_nonneg v w
  have hαpi : α ≤ Real.pi := InnerProductGeometry.angle_le_pi v w
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let e0 : E := (‖v‖⁻¹) • v
  have he0_norm : ‖e0‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hv_pos)]
  let w0 : E := (‖w‖⁻¹) • w
  have hw0_norm : ‖w0‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hw_pos)]
  have h_e0_w0 : ⟪e0, w0⟫ = Real.cos α := by
    dsimp [e0, w0, α]
    rw [inner_smul_left, inner_smul_right, InnerProductGeometry.cos_angle]
    simp only [RCLike.conj_to_real]
    have hvne : ‖v‖ ≠ 0 := ne_of_gt hv_pos
    have hwne : ‖w‖ ≠ 0 := ne_of_gt hw_pos
    field_simp
  let w_perp : E := w0 - Real.cos α • e0
  have hw_perp_orth : ⟪e0, w_perp⟫ = 0 := by
    have hlin : ∀ (a b : E) (c : ℝ), ⟪a, b - c • a⟫ = ⟪a, b⟫ - c * ⟪a, a⟫ := fun a b c => by
      rw [inner_sub_right, inner_smul_right]
    change ⟪e0, w0 - Real.cos α • e0⟫ = 0
    rw [hlin, h_e0_w0, real_inner_self_eq_norm_sq, he0_norm]
    ring
  have hw_perp_norm_sq : ‖w_perp‖ ^ 2 = Real.sin α ^ 2 := by
    have hsq : ∀ (a b : E) (c : ℝ),
        ⟪b - c • a, b - c • a⟫ = ⟪b, b⟫ - 2 * c * ⟪a, b⟫ + c ^ 2 * ⟪a, a⟫ := fun a b c => by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
        real_inner_comm b a]
      simp only [RCLike.conj_to_real]
      ring
    rw [← real_inner_self_eq_norm_sq]
    change ⟪w0 - Real.cos α • e0, w0 - Real.cos α • e0⟫ = Real.sin α ^ 2
    rw [hsq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw0_norm, he0_norm, h_e0_w0]
    have := Real.sin_sq_add_cos_sq α
    nlinarith
  have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαpi
  have hw_perp_norm : ‖w_perp‖ = Real.sin α := by nlinarith [norm_nonneg w_perp]
  have he1_exists : ∃ e1 : E, ‖e1‖ = 1 ∧ ⟪e0, e1⟫ = 0 ∧ w_perp = Real.sin α • e1 := by
    by_cases hs : Real.sin α = 0
    · have hw0p : w_perp = 0 := norm_eq_zero.mp (hw_perp_norm.trans hs)
      have hne : (Submodule.span ℝ ({e0} : Set E))ᗮ ≠ ⊥ := by
        intro hbot
        have hdim := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({e0} : Set E))
        rw [hbot, finrank_bot, add_zero] at hdim
        have h1 : Module.finrank ℝ (Submodule.span ℝ ({e0} : Set E)) ≤ 1 := by
          simpa using finrank_span_le_card ({e0} : Set E)
        have h3 : Module.finrank ℝ E = 3 := by simp [E]
        omega
      rw [Submodule.ne_bot_iff] at hne
      rcases hne with ⟨z, hz, hz0⟩
      refine ⟨‖z‖⁻¹ • z,
        by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)],
        ?_, by rw [hs, zero_smul, hw0p]⟩
      rw [inner_smul_right]
      have h0 : ⟪e0, z⟫ = 0 := hz e0 (Submodule.subset_span (Set.mem_singleton e0))
      rw [h0, mul_zero]
    · refine ⟨(Real.sin α)⁻¹ • w_perp, ?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hsin_nn, hw_perp_norm, inv_mul_cancel₀ hs]
      · rw [inner_smul_right, hw_perp_orth, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  rcases he1_exists with ⟨e1, he1_norm, he01, hw_perp_eq⟩
  have he2_exists : ∃ e2 : E, ‖e2‖ = 1 ∧ ⟪e0, e2⟫ = 0 ∧ ⟪e1, e2⟫ = 0 := by
    have hne : (Submodule.span ℝ ({e0, e1} : Set E))ᗮ ≠ ⊥ := by
      intro hbot
      have hdim := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({e0, e1} : Set E))
      rw [hbot, finrank_bot, add_zero] at hdim
      have h2 : Module.finrank ℝ (Submodule.span ℝ ({e0, e1} : Set E)) ≤ 2 := by
        calc
          Module.finrank ℝ (Submodule.span ℝ ({e0, e1} : Set E))
            ≤ ({e0, e1} : Finset E).card := by simpa using finrank_span_le_card ({e0, e1} : Set E)
          _ ≤ 2 := Finset.card_le_two
      have h3 : Module.finrank ℝ E = 3 := by simp [E]
      omega
    rw [Submodule.ne_bot_iff] at hne
    rcases hne with ⟨z, hz, hz0⟩
    refine ⟨‖z‖⁻¹ • z,
      by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)],
      ?_, ?_⟩
    · rw [inner_smul_right]
      have h0 : ⟪e0, z⟫ = 0 := hz e0 (Submodule.subset_span (by simp))
      rw [h0, mul_zero]
    · rw [inner_smul_right]
      have h0 : ⟪e1, z⟫ = 0 := hz e1 (Submodule.subset_span (by simp))
      rw [h0, mul_zero]
  rcases he2_exists with ⟨e2, he2_norm, he02, he12⟩
  rcases exists_isometry_of_frame e0 e1 e2 he0_norm he1_norm he2_norm he01 he02 he12 with
    ⟨L, hL0, hL1, _⟩
  refine ⟨L, ?_, ?_⟩
  · intro u
    rw [hL0]
    dsimp [e0]
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hv_pos)).symm
  · intro u
    rw [hL0, hL1]
    have hw_eq : w0 = Real.cos α • e0 + Real.sin α • e1 := by
      dsimp [w_perp] at hw_perp_eq
      rw [← hw_perp_eq]; abel
    have hinner : ⟪w0, u⟫ = Real.cos α * ⟪e0, u⟫ + Real.sin α * ⟪e1, u⟫ := by
      have ha : ⟪Real.cos α • e0, u⟫ = Real.cos α * ⟪e0, u⟫ := by
        rw [inner_smul_left]; simp only [RCLike.conj_to_real]
      have hb : ⟪Real.sin α • e1, u⟫ = Real.sin α * ⟪e1, u⟫ := by
        rw [inner_smul_left]; simp only [RCLike.conj_to_real]
      rw [hw_eq, inner_add_left, ha, hb]
    rw [← hinner]
    dsimp [w0]
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    have hinv_pos : 0 < ‖w‖⁻¹ := inv_pos.mpr hw_pos
    constructor
    · intro h; exact mul_neg_of_pos_of_neg hinv_pos h
    · intro h; nlinarith [inv_mul_cancel₀ (ne_of_gt hw_pos)]

lemma sector_eq_wedge3 (α : ℝ) (h0 : 0 ≤ α) (hpi : α ≤ Real.pi) :
    {u ∈ ball3 | 0 < u 0 ∧ Real.cos α * u 0 + Real.sin α * u 1 < 0} =
      wedge3 (-(Real.pi / 2)) (α - Real.pi / 2) := by
  ext u
  simp only [Set.mem_ofPred_eq, wedge3]
  constructor
  · rintro ⟨hub, hu0, hneg⟩
    let ρ : ℝ := Real.sqrt (u 0 ^ 2 + u 1 ^ 2)
    have hρ : 0 < ρ := Real.sqrt_pos.mpr (by nlinarith)
    let θ : ℝ := Real.arctan (u 1 / u 0)
    have hθ_lo : -(Real.pi / 2) < θ := Real.neg_pi_div_two_lt_arctan _
    have hθ_hi : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hcos : u 0 = ρ * Real.cos θ := by
      rw [Real.cos_arctan]
      have h1 : 1 + (u 1 / u 0) ^ 2 = (u 0 ^ 2 + u 1 ^ 2) / u 0 ^ 2 := by field_simp
      rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (le_of_lt hu0)]
      dsimp [ρ]; field_simp
    have hsin : u 1 = ρ * Real.sin θ := by
      rw [Real.sin_arctan]
      have h1 : 1 + (u 1 / u 0) ^ 2 = (u 0 ^ 2 + u 1 ^ 2) / u 0 ^ 2 := by field_simp
      rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (le_of_lt hu0)]
      dsimp [ρ]; field_simp
    have hcos_sub_neg : Real.cos (θ - α) < 0 := by
      rw [hcos, hsin] at hneg
      have : Real.cos α * (ρ * Real.cos θ) + Real.sin α * (ρ * Real.sin θ) =
          ρ * Real.cos (θ - α) := by rw [Real.cos_sub]; ring
      rw [this] at hneg
      nlinarith
    have hθ_lt : θ < α - Real.pi / 2 := by
      by_contra hge
      push Not at hge
      have hnonneg : 0 ≤ Real.cos (θ - α) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      linarith
    exact ⟨hub, ρ, hρ, θ, ⟨hθ_lo, hθ_lt⟩, hcos, hsin⟩
  · rintro ⟨hub, ρ, hρ, θ, ⟨hlo, hhi⟩, hcos, hsin⟩
    refine ⟨hub, ?_, ?_⟩
    · rw [hcos]
      exact mul_pos hρ (Real.cos_pos_of_mem_Ioo ⟨hlo, by linarith⟩)
    · rw [hcos, hsin]
      have : Real.cos α * (ρ * Real.cos θ) + Real.sin α * (ρ * Real.sin θ) =
          ρ * Real.cos (θ - α) := by rw [Real.cos_sub]; ring
      rw [this]
      refine mul_neg_of_pos_of_neg hρ ?_
      have h1 : Real.cos (θ - α) = -Real.cos (θ - α + Real.pi) := by
        rw [Real.cos_add_pi]; ring
      rw [h1, neg_lt_zero]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

theorem volume_ball3_dihedral (v w : E) (hv : v ≠ 0) (hw : w ≠ 0) :
    volume {u ∈ ball3 | 0 < ⟪v, u⟫ ∧ ⟪w, u⟫ < 0} =
      ENNReal.ofReal (InnerProductGeometry.angle v w / (2 * Real.pi)) * volume ball3 := by
  rcases exists_isometry_align v w hv hw with ⟨L, hLv, hLw⟩
  let α := InnerProductGeometry.angle v w
  have hpre : {u ∈ ball3 | 0 < ⟪v, u⟫ ∧ ⟪w, u⟫ < 0} =
      L ⁻¹' {u ∈ ball3 | 0 < u 0 ∧ Real.cos α * u 0 + Real.sin α * u 1 < 0} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ball3, Metric.mem_ball, dist_zero_right,
      LinearIsometryEquiv.norm_map, hLv, hLw, α]
  rw [hpre, L.measurePreserving.measure_preimage_emb L.toHomeomorph.isOpenEmbedding.measurableEmbedding,
    sector_eq_wedge3 α (InnerProductGeometry.angle_nonneg v w) (InnerProductGeometry.angle_le_pi v w)]
  have hshift := volume_wedge3_shift (-(Real.pi / 2)) 0 α
  have harg1 : (0 : ℝ) + -(Real.pi / 2) = -(Real.pi / 2) := by ring
  have harg2 : α + -(Real.pi / 2) = α - Real.pi / 2 := by ring
  rw [harg1, harg2] at hshift
  rw [hshift, volume_wedge3 α (InnerProductGeometry.angle_nonneg v w)
    (le_trans (InnerProductGeometry.angle_le_pi v w) (by linarith [Real.pi_pos]))]

-- Clean finRotate value helper lemmas
lemma finRotate_val_eq {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    (finRotate k i).1 = (i.1 + 1) % k := by
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ r =>
      simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < r + 2 by omega)]

lemma finRotate_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : finRotate k i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_val_eq hk] at hv
  by_cases hlt : i.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : i.1 + 1 = k := by omega
    rw [this, Nat.mod_self] at hv; omega

lemma finRotate_symm_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : (finRotate k).symm i ≠ i := by
  intro h
  have h1 : finRotate k ((finRotate k).symm i) = finRotate k i := congrArg (finRotate k) h
  rw [Equiv.apply_symm_apply] at h1
  exact finRotate_ne_self hk i h1.symm

-- Dyadic partitions and local maximum count
noncomputable def dyadic (n : ℕ) (i : Fin (2 ^ (n + 2))) : ℝ := (i : ℝ) / (2 ^ (n + 2) : ℝ)

lemma dyadic_strictMono (n : ℕ) : StrictMono (dyadic n) := by
  intro i j hij
  dsimp [dyadic]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)

lemma dyadic_mem_Ico (n : ℕ) (i : Fin (2 ^ (n + 2))) : dyadic n i ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨by dsimp [dyadic]; positivity, ?_⟩
  dsimp [dyadic]
  rw [div_lt_one (by positivity)]
  exact_mod_cast i.2

lemma dyadic_card_ge_three (n : ℕ) : 3 ≤ 2 ^ (n + 2) := by
  have : 4 ≤ 2 ^ (n + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

def isLocalMaxAt {k : ℕ} (f : Fin k → ℝ) (i : Fin k) : Prop :=
  f ((finRotate k).symm i) < f i ∧ f (finRotate k i) < f i

noncomputable def localMaxCount {k : ℕ} (f : Fin k → ℝ) : ℕ :=
  letI := Classical.decPred (isLocalMaxAt f)
  (Finset.univ.filter fun i : Fin k => isLocalMaxAt f i).card

lemma localMaxCount_dyadic_mono (h : ℝ → ℝ) (n : ℕ)
    (hdist : ∀ (i j : Fin (2 ^ (n + 3))), i ≠ j → h (dyadic (n + 1) i) ≠ h (dyadic (n + 1) j)) :
    localMaxCount (fun i => h (dyadic n i)) ≤ localMaxCount (fun i => h (dyadic (n + 1) i)) := by
  classical
  let N := 2 ^ (n + 2)
  let M := 2 ^ (n + 3)
  have hM : M = 2 * N := by dsimp [N, M]; ring
  have hN2 : 2 ≤ N := by have := dyadic_card_ge_three n; omega
  have hM2 : 2 ≤ M := by omega
  let f : Fin N → ℝ := fun i => h (dyadic n i)
  let g : Fin M → ℝ := fun j => h (dyadic (n + 1) j)
  let dbl (i : Fin N) : Fin M := ⟨2 * i.1, by omega⟩
  have hg_dbl : ∀ i : Fin N, g (dbl i) = f i := by
    intro i
    dsimp [f, g, dbl, dyadic]
    congr 1
    push_cast
    rw [pow_succ]
    field_simp
  have hrot_dbl : ∀ i : Fin N, finRotate M (finRotate M (dbl i)) = dbl (finRotate N i) := by
    intro i
    apply Fin.ext
    rw [finRotate_val_eq hM2, finRotate_val_eq hM2]
    change ((2 * i.1 + 1) % M + 1) % M = 2 * (finRotate N i).1
    rw [finRotate_val_eq hN2]
    have h1 : (2 * i.1 + 1) % M = 2 * i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    by_cases hi : i.1 + 1 < N
    · rw [Nat.mod_eq_of_lt hi, show 2 * i.1 + 1 + 1 = 2 * (i.1 + 1) by omega,
        Nat.mod_eq_of_lt (by omega)]
    · have hi_eq : i.1 = N - 1 := by omega
      rw [hi_eq, show N - 1 + 1 = N by omega, Nat.mod_self,
        show 2 * (N - 1) + 1 + 1 = M by omega, Nat.mod_self, mul_zero]
  have hrot_symm_dbl : ∀ i : Fin N,
      (finRotate M).symm ((finRotate M).symm (dbl i)) = dbl ((finRotate N).symm i) := by
    intro i
    apply (finRotate M).injective
    apply (finRotate M).injective
    simp only [Equiv.apply_symm_apply, hrot_dbl]
  let phi : Fin N → Fin M := fun i =>
    if g ((finRotate M).symm (dbl i)) > g (dbl i) then (finRotate M).symm (dbl i)
    else if g (finRotate M (dbl i)) > g (dbl i) then finRotate M (dbl i)
    else dbl i
  have hphi_mem : ∀ i ∈ Finset.univ.filter (fun i : Fin N => isLocalMaxAt f i),
      phi i ∈ Finset.univ.filter (fun j : Fin M => isLocalMaxAt g j) := by
    intro i hi
    have hi' : isLocalMaxAt f i := (Finset.mem_filter.mp hi).2
    rcases hi' with ⟨hprev, hnext⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp [phi, isLocalMaxAt]
    split_ifs with h1 h2
    · constructor
      · rw [hrot_symm_dbl, hg_dbl]; rw [hg_dbl] at h1; linarith
      · rw [Equiv.apply_symm_apply]; exact h1
    · constructor
      · rw [Equiv.symm_apply_apply]; exact h2
      · rw [hrot_dbl, hg_dbl]; rw [hg_dbl] at h2; linarith
    · exact ⟨lt_of_le_of_ne (not_lt.mp h1) (hdist _ _ (finRotate_symm_ne_self hM2 _)),
        lt_of_le_of_ne (not_lt.mp h2) (hdist _ _ (finRotate_ne_self hM2 _))⟩
  have hphi_inj : Set.InjOn phi (Finset.univ.filter (fun i : Fin N => isLocalMaxAt f i) : Set (Fin N)) := by
    intro i hi j hj heq
    have hi' : isLocalMaxAt f i := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    have hj' : isLocalMaxAt f j := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    have heven : ∀ a : Fin N, (dbl a).1 % 2 = 0 := fun a => by simp [dbl]
    have hodd_next : ∀ a : Fin N, (finRotate M (dbl a)).1 % 2 = 1 := by
      intro a
      rw [finRotate_val_eq hM2]
      change (2 * a.1 + 1) % M % 2 = 1
      have ha : a.1 < N := a.2
      have hltM : 2 * a.1 + 1 < M := by omega
      rw [Nat.mod_eq_of_lt hltM]; omega
    have hodd_prev : ∀ a : Fin N, ((finRotate M).symm (dbl a)).1 % 2 = 1 := by
      intro a
      have h1 : finRotate M ((finRotate M).symm (dbl a)) = dbl a := Equiv.apply_symm_apply _ _
      have hv := congrArg Fin.val h1
      rw [finRotate_val_eq hM2] at hv
      change (((finRotate M).symm (dbl a)).1 + 1) % M = 2 * a.1 at hv
      by_cases hlt : ((finRotate M).symm (dbl a)).1 + 1 < M
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : ((finRotate M).symm (dbl a)).1 + 1 = M := by omega
        omega
    have hdbl_inj : ∀ a b : Fin N, dbl a = dbl b → a = b := fun a b h => by
      apply Fin.ext; have := congrArg Fin.val h; simp [dbl] at this; omega
    have hno_adj : ∀ a b : Fin N, isLocalMaxAt f a → isLocalMaxAt f b → finRotate N a ≠ b := by
      intro a b ha hb hr
      subst hr
      have h1 : f (finRotate N a) < f a := ha.2
      have h2 : f a < f (finRotate N a) := by simpa using hb.1
      linarith
    dsimp [phi] at heq
    split_ifs at heq with hi1 hi2 hj1 hj2 hj1' hj2' hj1'' hj2''
    · exact hdbl_inj i j ((finRotate M).symm.injective heq)
    · have hstep := congrArg (finRotate M) heq
      rw [Equiv.apply_symm_apply, hrot_dbl] at hstep
      exact (hno_adj j i hj' hi' (hdbl_inj _ _ hstep.symm)).elim
    · have h1 := congrArg (fun x : Fin M => x.1 % 2) heq
      rw [hodd_prev, heven] at h1; omega
    · have hstep := congrArg (finRotate M) heq.symm
      rw [Equiv.apply_symm_apply, hrot_dbl] at hstep
      exact (hno_adj i j hi' hj' (hdbl_inj _ _ hstep.symm)).elim
    · exact hdbl_inj i j ((finRotate M).injective heq)
    · have h1 := congrArg (fun x : Fin M => x.1 % 2) heq
      rw [hodd_next, heven] at h1; omega
    · have h1 := congrArg (fun x : Fin M => x.1 % 2) heq
      rw [heven, hodd_prev] at h1; omega
    · have h1 := congrArg (fun x : Fin M => x.1 % 2) heq
      rw [heven, hodd_next] at h1; omega
    · exact hdbl_inj i j heq
  unfold localMaxCount
  convert Finset.card_le_card_of_injOn phi hphi_mem hphi_inj

lemma localMaxCount_eq_sum_indicator {k : ℕ} (f : Fin k → E → ℝ) (u : E) :
    (localMaxCount (fun i => f i u) : ℝ≥0∞) =
      ∑ i : Fin k, Set.indicator
        {u : E | f ((finRotate k).symm i) u < f i u ∧ f (finRotate k i) u < f i u}
        (fun _ => (1 : ℝ≥0∞)) u := by
  unfold localMaxCount
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmem : u ∈ {u : E | f ((finRotate k).symm i) u < f i u ∧ f (finRotate k i) u < f i u} ↔
      isLocalMaxAt (fun j => f j u) i := Iff.rfl
  by_cases h : isLocalMaxAt (fun j => f j u) i
  · rw [if_pos h, Set.indicator_of_mem (hmem.mpr h)]; simp
  · rw [if_neg h, Set.indicator_of_notMem (mt hmem.mp h)]; simp

lemma isOpen_dihedral (v w : E) : IsOpen {u : E | 0 < ⟪v, u⟫ ∧ ⟪w, u⟫ < 0} := by
  have h1 : IsOpen {u : E | (0 : ℝ) < ⟪v, u⟫} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have h2 : IsOpen {u : E | ⟪w, u⟫ < (0 : ℝ)} :=
    isOpen_lt (continuous_const.inner continuous_id) continuous_const
  exact h1.inter h2

lemma lintegral_localMaxCount_dyadic (γ : ℝ → E) (hinj : Set.InjOn γ (Set.Ico 0 1)) (n : ℕ) :
    ∫⁻ u in ball3, (localMaxCount (fun i => ⟪γ (dyadic n i), u⟫) : ℝ≥0∞) ≤
      (totalCurv γ / ENNReal.ofReal (2 * Real.pi)) * volume ball3 := by
  let N := 2 ^ (n + 2)
  let t : Fin N → ℝ := dyadic n
  have hN2 : 2 ≤ N := by have := dyadic_card_ge_three n; omega
  have hsum_eq : ∀ u : E,
      (localMaxCount (fun i => ⟪γ (t i), u⟫) : ℝ≥0∞) =
        ∑ i : Fin N, Set.indicator
          {u : E | 0 < ⟪γ (t i) - γ (t ((finRotate N).symm i)), u⟫ ∧
                   ⟪γ (t (finRotate N i)) - γ (t i), u⟫ < 0}
          (fun _ => (1 : ℝ≥0∞)) u := by
    intro u
    rw [localMaxCount_eq_sum_indicator (fun i u => ⟪γ (t i), u⟫) u]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; ext w
    simp only [Set.mem_ofPred_eq, inner_sub_left, sub_pos, sub_neg]
  change ∫⁻ u in ball3, (localMaxCount (fun i => ⟪γ (t i), u⟫) : ℝ≥0∞) ≤ _
  simp_rw [hsum_eq]
  rw [lintegral_finsetSum]
  · have hterm : ∀ i : Fin N,
        ∫⁻ u in ball3,
          Set.indicator
            {u : E | 0 < ⟪γ (t i) - γ (t ((finRotate N).symm i)), u⟫ ∧
                     ⟪γ (t (finRotate N i)) - γ (t i), u⟫ < 0}
            (fun _ => (1 : ℝ≥0∞)) u =
          ENNReal.ofReal (InnerProductGeometry.angle
            (γ (t i) - γ (t ((finRotate N).symm i)))
            (γ (t (finRotate N i)) - γ (t i)) / (2 * Real.pi)) * volume ball3 := by
      intro i
      let v := γ (t i) - γ (t ((finRotate N).symm i))
      let w := γ (t (finRotate N i)) - γ (t i)
      have hv_ne : v ≠ 0 := by
        intro h0
        have heq : γ (t i) = γ (t ((finRotate N).symm i)) := sub_eq_zero.mp h0
        exact (finRotate_symm_ne_self hN2 i).symm ((dyadic_strictMono n).injective
          (hinj (dyadic_mem_Ico n i) (dyadic_mem_Ico n _) heq))
      have hw_ne : w ≠ 0 := by
        intro h0
        have heq : γ (t (finRotate N i)) = γ (t i) := sub_eq_zero.mp h0
        exact (finRotate_ne_self hN2 i) ((dyadic_strictMono n).injective
          (hinj (dyadic_mem_Ico n _) (dyadic_mem_Ico n i) heq))
      have hopen_s : IsOpen {u : E | 0 < ⟪v, u⟫ ∧ ⟪w, u⟫ < 0} := isOpen_dihedral v w
      rw [lintegral_indicator hopen_s.measurableSet]
      simp only [lintegral_const, one_mul]
      rw [Measure.restrict_apply_univ, Measure.restrict_apply hopen_s.measurableSet, Set.inter_comm]
      exact volume_ball3_dihedral v w hv_ne hw_ne
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    have hsum_ofReal :
        (∑ i : Fin N, ENNReal.ofReal
          (InnerProductGeometry.angle
            (γ (t i) - γ (t ((finRotate N).symm i)))
            (γ (t (finRotate N i)) - γ (t i)) / (2 * Real.pi))) =
        ENNReal.ofReal (∑ i : Fin N,
          InnerProductGeometry.angle
            (γ (t i) - γ (t ((finRotate N).symm i)))
            (γ (t (finRotate N i)) - γ (t i))) / ENNReal.ofReal (2 * Real.pi) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        div_nonneg (InnerProductGeometry.angle_nonneg _ _) (by positivity)),
        ← Finset.sum_div, ENNReal.ofReal_div_of_pos (by positivity)]
    rw [hsum_ofReal]
    gcongr
    exact le_iSup_of_le N (le_iSup_of_le t (le_iSup_of_le (dyadic_card_ge_three n)
      (le_iSup_of_le (dyadic_strictMono n) (le_iSup_of_le (dyadic_mem_Ico n) le_rfl))))
  · intro i _
    exact measurable_const.indicator (isOpen_dihedral _ _).measurableSet

theorem exists_good_direction (γ : ℝ → E) (hinj : Set.InjOn γ (Set.Ico 0 1))
    (hfin : totalCurv γ < ⊤) :
    ∃ (u : E) (b : ℕ), ‖u‖ = 1 ∧
      (∀ (n : ℕ) (i j : Fin (2 ^ (n + 2))), i ≠ j →
        ⟪γ (dyadic n i), u⟫ ≠ ⟪γ (dyadic n j), u⟫) ∧
      (∀ n : ℕ, localMaxCount (fun i => ⟪γ (dyadic n i), u⟫) ≤ b) ∧
      ENNReal.ofReal (2 * Real.pi * (b : ℝ)) ≤ totalCurv γ := by
  classical
  let Bad : Set E :=
    ⋃ (n : ℕ) (i : Fin (2 ^ (n + 2))) (j : Fin (2 ^ (n + 2))) (_ : i ≠ j),
      {u : E | ⟪γ (dyadic n i) - γ (dyadic n j), u⟫ = 0}
  have hBad_meas : MeasurableSet Bad := by
    refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
    exact (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
  have hBad_zero : volume Bad = 0 := by
    refine measure_iUnion_null fun n => measure_iUnion_null fun i =>
      measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
    have hne : γ (dyadic n i) - γ (dyadic n j) ≠ 0 := by
      intro h0
      exact hij ((dyadic_strictMono n).injective
        (hinj (dyadic_mem_Ico n i) (dyadic_mem_Ico n j) (sub_eq_zero.mp h0)))
    exact volume_plane_zero _ hne
  let F : ℕ → E → ℝ≥0∞ := fun n u =>
    if u ∈ Bad then 0 else (localMaxCount (fun i => ⟪γ (dyadic n i), u⟫) : ℝ≥0∞)
  have hF_meas : ∀ n : ℕ, Measurable (F n) := by
    intro n
    refine Measurable.ite hBad_meas measurable_const ?_
    have hsum : (fun u => (localMaxCount (fun i => ⟪γ (dyadic n i), u⟫) : ℝ≥0∞)) =
        fun u => ∑ i : Fin (2 ^ (n + 2)),
          Set.indicator
            {u : E | 0 < ⟪γ (dyadic n i) - γ (dyadic n ((finRotate (2 ^ (n + 2))).symm i)), u⟫ ∧
                     ⟪γ (dyadic n (finRotate (2 ^ (n + 2)) i)) - γ (dyadic n i), u⟫ < 0}
            (fun _ => (1 : ℝ≥0∞)) u := by
      ext u
      rw [localMaxCount_eq_sum_indicator (fun i u => ⟪γ (dyadic n i), u⟫) u]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; ext w
      simp only [Set.mem_ofPred_eq, inner_sub_left, sub_pos, sub_neg]
    rw [hsum]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.indicator (isOpen_dihedral _ _).measurableSet
  have hF_mono : Monotone F := by
    refine monotone_nat_of_le_succ fun n u => ?_
    dsimp [F]
    split_ifs with hu
    · exact le_rfl
    · have hdist : ∀ i j : Fin (2 ^ (n + 3)), i ≠ j →
          ⟪γ (dyadic (n + 1) i), u⟫ ≠ ⟪γ (dyadic (n + 1) j), u⟫ := by
        intro i j hij heq
        apply hu
        refine Set.mem_iUnion.mpr ⟨n + 1, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,
          Set.mem_iUnion.mpr ⟨hij, ?_⟩⟩⟩⟩
        simp [inner_sub_left, heq]
      exact_mod_cast localMaxCount_dyadic_mono (fun x => ⟪γ x, u⟫) n hdist
  have hF_int : ∫⁻ u in ball3, (⨆ n, F n u) ≤
      (totalCurv γ / ENNReal.ofReal (2 * Real.pi)) * volume ball3 := by
    rw [lintegral_iSup hF_meas hF_mono]
    refine iSup_le fun n => ?_
    calc
      ∫⁻ u in ball3, F n u ≤ ∫⁻ u in ball3, (localMaxCount (fun i => ⟪γ (dyadic n i), u⟫) : ℝ≥0∞) := by
        refine lintegral_mono fun u => ?_
        dsimp [F]; split_ifs <;> simp
      _ ≤ (totalCurv γ / ENNReal.ofReal (2 * Real.pi)) * volume ball3 :=
        lintegral_localMaxCount_dyadic γ hinj n
  let b : ℕ := Nat.floor ((totalCurv γ).toReal / (2 * Real.pi))
  have hb_curv : ENNReal.ofReal (2 * Real.pi * (b : ℝ)) ≤ totalCurv γ := by
    have hle : (b : ℝ) ≤ (totalCurv γ).toReal / (2 * Real.pi) := Nat.floor_le (by positivity)
    have hmul : 2 * Real.pi * (b : ℝ) ≤ (totalCurv γ).toReal := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hle
      linarith
    calc
      ENNReal.ofReal (2 * Real.pi * (b : ℝ)) ≤ ENNReal.ofReal (totalCurv γ).toReal :=
        ENNReal.ofReal_le_ofReal hmul
      _ = totalCurv γ := ENNReal.ofReal_toReal (ne_of_lt hfin)
  have hex : ∃ u ∈ ball3, u ∉ Bad ∧ u ≠ 0 ∧ ∀ n : ℕ, localMaxCount (fun i => ⟪γ (dyadic n i), u⟫) ≤ b := by
    by_contra hall
    push Not at hall
    have hge : ∀ u ∈ ball3 \ (Bad ∪ {0}), ((b + 1 : ℕ) : ℝ≥0∞) ≤ ⨆ n, F n u := by
      rintro u ⟨hub, hnot⟩
      have huB : u ∉ Bad := fun h => hnot (Or.inl h)
      have hu0 : u ≠ 0 := fun h => hnot (Or.inr h)
      rcases hall u hub huB hu0 with ⟨n, hn⟩
      refine le_trans ?_ (le_iSup (fun m => F m u) n)
      dsimp [F]
      rw [if_neg huB]
      exact_mod_cast hn
    have hvol_diff : volume (ball3 \ (Bad ∪ {0})) = volume ball3 := by
      have hnull : volume (Bad ∪ ({0} : Set E)) = 0 := by
        refine le_antisymm ?_ bot_le
        calc
          volume (Bad ∪ ({0} : Set E)) ≤ volume Bad + volume ({0} : Set E) := measure_union_le _ _
          _ = 0 := by rw [hBad_zero, measure_singleton, add_zero]
      exact measure_sdiff_null hnull
    have hdiff_meas : MeasurableSet (ball3 \ (Bad ∪ ({0} : Set E))) :=
      ball3_measurable.diff (hBad_meas.union (measurableSet_singleton 0))
    have hlow : ((b + 1 : ℕ) : ℝ≥0∞) * volume ball3 ≤ ∫⁻ u in ball3, (⨆ n, F n u) := by
      calc
        ((b + 1 : ℕ) : ℝ≥0∞) * volume ball3
          = ∫⁻ _ in ball3 \ (Bad ∪ {0}), ((b + 1 : ℕ) : ℝ≥0∞) := by
              rw [lintegral_const, Measure.restrict_apply_univ, hvol_diff]
        _ ≤ ∫⁻ u in ball3 \ (Bad ∪ {0}), (⨆ n, F n u) :=
              setLIntegral_mono' hdiff_meas (fun u hu => hge u hu)
        _ ≤ ∫⁻ u in ball3, (⨆ n, F n u) :=
              lintegral_mono_set Set.sdiff_subset
    have hcomb := le_trans hlow hF_int
    have hcancel : ((b + 1 : ℕ) : ℝ≥0∞) ≤ totalCurv γ / ENNReal.ofReal (2 * Real.pi) :=
      (ENNReal.mul_le_mul_iff_left (ne_of_gt volume_ball3_pos) (ne_of_lt volume_ball3_lt_top)).mp hcomb
    have hlt_real : (totalCurv γ).toReal / (2 * Real.pi) < ((b + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have hrhs_eq : totalCurv γ / ENNReal.ofReal (2 * Real.pi) =
        ENNReal.ofReal ((totalCurv γ).toReal / (2 * Real.pi)) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal (ne_of_lt hfin)]
    rw [hrhs_eq] at hcancel
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcancel
    rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h1
    linarith
  rcases hex with ⟨u, _, huB, hu0, hbound⟩
  let u' : E := ‖u‖⁻¹ • u
  have hu'_norm : ‖u'‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
  have hscale : ∀ x : E, ⟪x, u'⟫ = ‖u‖⁻¹ * ⟪x, u⟫ := fun x => by
    dsimp [u']; rw [inner_smul_right]
  have hpos : 0 < ‖u‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hu0)
  refine ⟨u', b, hu'_norm, ?_, ?_, hb_curv⟩
  · intro n i j hij heq
    apply huB
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,
      Set.mem_iUnion.mpr ⟨hij, ?_⟩⟩⟩⟩
    rw [hscale, hscale] at heq
    have h2 := mul_left_cancel₀ (ne_of_gt hpos) heq
    simp [inner_sub_left, h2]
  · intro n
    have heq_cnt : localMaxCount (fun i => ⟪γ (dyadic n i), u'⟫) =
        localMaxCount (fun i => ⟪γ (dyadic n i), u⟫) := by
      unfold localMaxCount
      refine Finset.card_bij (fun i _ => i) ?_ (fun _ _ _ _ h => h) ?_
      · intro i hi
        have hi' : isLocalMaxAt (fun j => ⟪γ (dyadic n j), u'⟫) i := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [isLocalMaxAt, hscale] at hi' ⊢
        exact ⟨(mul_lt_mul_iff_right₀ hpos).mp hi'.1, (mul_lt_mul_iff_right₀ hpos).mp hi'.2⟩
      · intro i hi
        have hi' : isLocalMaxAt (fun j => ⟪γ (dyadic n j), u⟫) i := (Finset.mem_filter.mp hi).2
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simp only [isLocalMaxAt, hscale] at hi' ⊢
        exact ⟨(mul_lt_mul_iff_right₀ hpos).mpr hi'.1, (mul_lt_mul_iff_right₀ hpos).mpr hi'.2⟩
    rw [heq_cnt]
    exact hbound n

end CroftonMeasure

section MonotoneArcs

open scoped RealInnerProductSpace

-- Monotone decomposition of a continuous 1-periodic scalar function
def IsAlternating (h : ℝ → ℝ) (m : ℕ) (a : Fin (2 * m) → ℝ) : Prop :=
  0 < m ∧ StrictMono a ∧
  (∀ hm : 0 < 2 * m, a ⟨2 * m - 1, by omega⟩ < a ⟨0, hm⟩ + 1) ∧
  (∀ k : Fin m,
    h (a ⟨2 * k.1 + 1, by omega⟩) < h (a ⟨2 * k.1, by omega⟩) ∧
    h (a ⟨2 * k.1 + 1, by omega⟩) <
      if hk : k.1 + 1 < m then h (a ⟨2 * (k.1 + 1), by omega⟩) else h (a ⟨0, by omega⟩))

lemma localMaxCount_ge_of_alternating_fin {K m : ℕ} (f : Fin K → ℝ)
    (hK : 3 ≤ K) (hm : 0 < m)
    (idx : Fin (2 * m) → Fin K) (hidx : StrictMono idx)
    (halt : ∀ k : Fin m,
      f (idx ⟨2 * k.1 + 1, by omega⟩) < f (idx ⟨2 * k.1, by omega⟩) ∧
      f (idx ⟨2 * k.1 + 1, by omega⟩) <
        if hk : k.1 + 1 < m then f (idx ⟨2 * (k.1 + 1), by omega⟩) else f (idx ⟨0, by omega⟩))
    (hdist : ∀ i j : Fin K, i ≠ j → f i ≠ f j) :
    m ≤ localMaxCount f := by
  classical
  have hK2 : 2 ≤ K := by omega
  let oddIdx (k : Fin m) : Fin K := idx ⟨2 * k.1 + 1, by omega⟩
  let evenIdx (k : Fin m) : Fin K := idx ⟨2 * k.1, by omega⟩
  let prevOdd (k : Fin m) : Fin K :=
    if hk : 0 < k.1 then oddIdx ⟨k.1 - 1, by omega⟩ else oddIdx ⟨m - 1, by omega⟩
  let inArc (k : Fin m) (x : Fin K) : Prop :=
    if 0 < k.1 then (prevOdd k).1 < x.1 ∧ x.1 < (oddIdx k).1
    else (prevOdd k).1 < x.1 ∨ x.1 < (oddIdx k).1
  let arcFinset (k : Fin m) : Finset (Fin K) := Finset.univ.filter (inArc k)
  have hord : ∀ a b : Fin (2 * m), a.1 < b.1 → (idx a).1 < (idx b).1 := fun a b h =>
    hidx (Fin.lt_def.mpr h)
  have heven_mem : ∀ k : Fin m, evenIdx k ∈ arcFinset k := by
    intro k
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp [inArc, prevOdd, oddIdx, evenIdx]
    split_ifs with hk
    · exact ⟨hord ⟨2 * (k.1 - 1) + 1, by omega⟩ ⟨2 * k.1, by omega⟩ (by dsimp; omega),
        hord ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ (by dsimp; omega)⟩
    · exact Or.inr (hord ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ (by dsimp; omega))
  have harc_disj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → Disjoint (arcFinset k₁) (arcFinset k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1x : inArc k₁ x := (Finset.mem_filter.mp hx₁).2
    have h2x : inArc k₂ x := (Finset.mem_filter.mp hx₂).2
    dsimp [inArc] at h1x h2x
    by_cases h1 : 0 < k₁.1 <;> by_cases h2 : 0 < k₂.1
    · rw [if_pos h1] at h1x; rw [if_pos h2] at h2x
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : (oddIdx k₁).1 ≤ (prevOdd k₂).1 := by
          dsimp [oddIdx, prevOdd]; rw [dif_pos h2]
          by_cases he : k₁.1 = k₂.1 - 1
          · have hEq : (⟨2 * k₁.1 + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * (k₂.1 - 1) + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hEq]
          · exact le_of_lt (hord _ _ (by dsimp; omega))
        omega
      · have hle : (oddIdx k₂).1 ≤ (prevOdd k₁).1 := by
          dsimp [oddIdx, prevOdd]; rw [dif_pos h1]
          by_cases he : k₂.1 = k₁.1 - 1
          · have hEq : (⟨2 * k₂.1 + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * (k₁.1 - 1) + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hEq]
          · exact le_of_lt (hord _ _ (by dsimp; omega))
        omega
    · rw [if_pos h1] at h1x; rw [if_neg h2] at h2x
      have hk2 : k₂.1 = 0 := by omega
      have hlo : (oddIdx k₂).1 ≤ (prevOdd k₁).1 := by
        dsimp [oddIdx, prevOdd]; rw [dif_pos h1]
        by_cases he : 0 = k₁.1 - 1
        · simp [hk2, ← he]
        · exact le_of_lt (hord _ _ (by dsimp; omega))
      have hhi : (oddIdx k₁).1 ≤ (prevOdd k₂).1 := by
        dsimp [oddIdx, prevOdd]; rw [dif_neg h2]
        by_cases he : k₁.1 = m - 1
        · simp [he]
        · exact le_of_lt (hord _ _ (by dsimp; omega))
      rcases h2x with hx2a | hx2b <;> omega
    · rw [if_neg h1] at h1x; rw [if_pos h2] at h2x
      have hk1 : k₁.1 = 0 := by omega
      have hlo : (oddIdx k₁).1 ≤ (prevOdd k₂).1 := by
        dsimp [oddIdx, prevOdd]; rw [dif_pos h2]
        by_cases he : 0 = k₂.1 - 1
        · simp [hk1, ← he]
        · exact le_of_lt (hord _ _ (by dsimp; omega))
      have hhi : (oddIdx k₂).1 ≤ (prevOdd k₁).1 := by
        dsimp [oddIdx, prevOdd]; rw [dif_neg h1]
        by_cases he : k₂.1 = m - 1
        · simp [he]
        · exact le_of_lt (hord _ _ (by dsimp; omega))
      rcases h1x with hx1a | hx1b <;> omega
    · exact hne (Fin.ext (by omega))
  let maxOn (k : Fin m) : Fin K :=
    Classical.choose (Finset.exists_max_image (arcFinset k) f ⟨evenIdx k, heven_mem k⟩)
  have hmax_spec : ∀ k : Fin m, maxOn k ∈ arcFinset k ∧ ∀ y ∈ arcFinset k, f y ≤ f (maxOn k) :=
    fun k => Classical.choose_spec (Finset.exists_max_image (arcFinset k) f ⟨evenIdx k, heven_mem k⟩)
  have hmax_isLocal : ∀ k : Fin m, isLocalMaxAt f (maxOn k) := by
    intro k
    have hmem := (hmax_spec k).1
    have hge := (hmax_spec k).2
    have hge_even : f (evenIdx k) ≤ f (maxOn k) := hge (evenIdx k) (heven_mem k)
    have hgt_odd : f (oddIdx k) < f (maxOn k) := lt_of_lt_of_le (halt k).1 hge_even
    have hgt_prev : f (prevOdd k) < f (maxOn k) := by
      dsimp [prevOdd]
      split_ifs with hk
      · have h2 := (halt ⟨k.1 - 1, by omega⟩).2
        dsimp at h2
        rw [dif_pos (by omega)] at h2
        have heq : (⟨2 * (k.1 - 1 + 1), by omega⟩ : Fin (2 * m)) = ⟨2 * k.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq] at h2
        exact lt_of_lt_of_le h2 hge_even
      · have hk0 : k.1 = 0 := by omega
        have h2 := (halt ⟨m - 1, by omega⟩).2
        dsimp at h2
        rw [dif_neg (by omega)] at h2
        have heq : evenIdx k = idx ⟨0, by omega⟩ := by
          dsimp [evenIdx]; congr 1; exact Fin.ext (by simp [hk0])
        rw [heq] at hge_even
        exact lt_of_lt_of_le h2 hge_even
    have hne_prev : (finRotate K).symm (maxOn k) ≠ maxOn k := finRotate_symm_ne_self hK2 _
    have hne_next : finRotate K (maxOn k) ≠ maxOn k := finRotate_ne_self hK2 _
    have hmem' : inArc k (maxOn k) := (Finset.mem_filter.mp hmem).2
    have hnb_next : finRotate K (maxOn k) ∈ arcFinset k ∨ finRotate K (maxOn k) = oddIdx k := by
      have hval : (finRotate K (maxOn k)).1 = ((maxOn k).1 + 1) % K := finRotate_val_eq hK2 _
      dsimp [inArc] at hmem'
      by_cases hk : 0 < k.1
      · rw [if_pos hk] at hmem'
        have hlt : (maxOn k).1 + 1 < K := by have := (oddIdx k).2; omega
        rw [Nat.mod_eq_of_lt hlt] at hval
        by_cases he : (maxOn k).1 + 1 = (oddIdx k).1
        · right; exact Fin.ext (hval.trans he)
        · left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp [inArc]; rw [if_pos hk]; omega
      · rw [if_neg hk] at hmem'
        rcases hmem' with hgt | hlt
        · by_cases hwrap : (maxOn k).1 + 1 < K
          · rw [Nat.mod_eq_of_lt hwrap] at hval
            left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp [inArc]; rw [if_neg hk]; left; omega
          · have hwrap_eq : (maxOn k).1 + 1 = K := by have := (maxOn k).2; omega
            rw [hwrap_eq, Nat.mod_self] at hval
            by_cases h0 : (oddIdx k).1 = 0
            · right; exact Fin.ext (hval.trans h0.symm)
            · left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              dsimp [inArc]; rw [if_neg hk]; right; omega
        · have hltK : (maxOn k).1 + 1 < K := by have := (oddIdx k).2; omega
          rw [Nat.mod_eq_of_lt hltK] at hval
          by_cases he : (maxOn k).1 + 1 = (oddIdx k).1
          · right; exact Fin.ext (hval.trans he)
          · left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp [inArc]; rw [if_neg hk]; right; omega
    have hnb_prev : (finRotate K).symm (maxOn k) ∈ arcFinset k ∨
        (finRotate K).symm (maxOn k) = prevOdd k := by
      let p := (finRotate K).symm (maxOn k)
      have hp_rot : (p.1 + 1) % K = (maxOn k).1 := by
        have h1 := congrArg Fin.val (Equiv.apply_symm_apply (finRotate K) (maxOn k))
        rwa [finRotate_val_eq hK2] at h1
      dsimp [inArc] at hmem'
      change p ∈ arcFinset k ∨ p = prevOdd k
      by_cases hk : 0 < k.1
      · rw [if_pos hk] at hmem'
        have hlt : p.1 + 1 < K := by
          by_contra hge'
          have : p.1 + 1 = K := by have := p.2; omega
          rw [this, Nat.mod_self] at hp_rot
          omega
        rw [Nat.mod_eq_of_lt hlt] at hp_rot
        by_cases he : p.1 = (prevOdd k).1
        · right; exact Fin.ext he
        · left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp [inArc]; rw [if_pos hk]; omega
      · rw [if_neg hk] at hmem'
        rcases hmem' with hgt | hlt
        · have hltK : p.1 + 1 < K := by
            by_contra hge'
            have : p.1 + 1 = K := by have := p.2; omega
            rw [this, Nat.mod_self] at hp_rot
            omega
          rw [Nat.mod_eq_of_lt hltK] at hp_rot
          by_cases he : p.1 = (prevOdd k).1
          · right; exact Fin.ext he
          · left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp [inArc]; rw [if_neg hk]; left; omega
        · by_cases h0 : (maxOn k).1 = 0
          · have hp_eq : p.1 = K - 1 := by
              by_contra hne'
              have : p.1 + 1 < K := by have := p.2; omega
              rw [Nat.mod_eq_of_lt this] at hp_rot
              omega
            by_cases he : p.1 = (prevOdd k).1
            · right; exact Fin.ext he
            · left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              dsimp [inArc]; rw [if_neg hk]; left; have := (prevOdd k).2; omega
          · have hltK : p.1 + 1 < K := by
              by_contra hge'
              have : p.1 + 1 = K := by have := p.2; omega
              rw [this, Nat.mod_self] at hp_rot
              omega
            rw [Nat.mod_eq_of_lt hltK] at hp_rot
            left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp [inArc]; rw [if_neg hk]; right; omega
    constructor
    · rcases hnb_prev with hin | heq
      · exact lt_of_le_of_ne (hge _ hin) (hdist _ _ hne_prev)
      · rw [heq]; exact hgt_prev
    · rcases hnb_next with hin | heq
      · exact lt_of_le_of_ne (hge _ hin) (hdist _ _ hne_next)
      · rw [heq]; exact hgt_odd
  have hmax_inj : Function.Injective maxOn := by
    intro k₁ k₂ heq
    by_contra hne
    exact Finset.disjoint_left.mp (harc_disj k₁ k₂ hne) (hmax_spec k₁).1 (heq ▸ (hmax_spec k₂).1)
  unfold localMaxCount
  have hcard : (Finset.univ.image maxOn).card ≤
      (Finset.univ.filter fun i : Fin K => isLocalMaxAt f i).card := by
    refine Finset.card_le_card ?_
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax_isLocal k⟩
  rw [Finset.card_image_of_injective _ hmax_inj, Finset.card_fin] at hcard
  convert hcard using 1

structure MonotoneDecomp (γ : ℝ → E) where
  u : E
  hu_norm : ‖u‖ = 1
  b : ℕ
  hb_pos : 1 ≤ b
  hb_curv : ENNReal.ofReal (2 * Real.pi * (b : ℝ)) ≤ totalCurv γ
  s : Fin b → ℝ
  r : Fin b → ℝ
  hs_lt_r : ∀ k : Fin b, s k < r k
  hr_lt_next : ∀ k : Fin b, r k < if hk : k.1 + 1 < b then s ⟨k.1 + 1, hk⟩ else s ⟨0, by omega⟩ + 1
  hanti : ∀ k : Fin b, StrictAntiOn (fun t => ⟪γ t, u⟫) (Set.Icc (s k) (r k))
  hmono : ∀ k : Fin b, StrictMonoOn (fun t => ⟪γ t, u⟫)
    (Set.Icc (r k) (if hk : k.1 + 1 < b then s ⟨k.1 + 1, hk⟩ else s ⟨0, by omega⟩ + 1))

lemma exists_dyadic_in_Ioo {x y : ℝ} (h0 : 0 ≤ x) (hxy : x < y) (h1 : y ≤ 1) :
    ∃ (n : ℕ) (i : Fin (2 ^ (n + 2))), x < dyadic n i ∧ dyadic n i < y := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (y - x))
  have hpow : (2 : ℝ) / (y - x) < (2 ^ (n + 2) : ℝ) := by
    have h2 : (n : ℝ) < (2 ^ (n + 2) : ℝ) := by
      have : n < 2 ^ (n + 2) := lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    linarith
  let N := 2 ^ (n + 2)
  have hNcast : (N : ℝ) = (2 ^ (n + 2) : ℝ) := by dsimp [N]; push_cast; rfl
  have hNpos : (0 : ℝ) < N := by positivity
  let k : ℕ := Nat.floor (x * (N : ℝ)) + 1
  have hk_gt : x * (N : ℝ) < (k : ℝ) := by
    dsimp [k]; push_cast; exact Nat.lt_floor_add_one _
  have hk_le : (k : ℝ) ≤ x * (N : ℝ) + 1 := by
    dsimp [k]; push_cast
    have := Nat.floor_le (by positivity : 0 ≤ x * (N : ℝ))
    linarith
  have hk_lt_y : (k : ℝ) < y * (N : ℝ) := by
    have hpow' : 2 / (y - x) < (N : ℝ) := hNcast ▸ hpow
    have hgap : 2 < (N : ℝ) * (y - x) := (div_lt_iff₀ (show 0 < y - x by linarith)).mp hpow'
    nlinarith
  have hk_lt_N : k < N := by
    have : (k : ℝ) < N := lt_of_lt_of_le hk_lt_y (by nlinarith)
    exact_mod_cast this
  refine ⟨n, ⟨k, hk_lt_N⟩, ?_, ?_⟩
  · dsimp [dyadic]; rw [← hNcast]; exact (lt_div_iff₀ hNpos).mpr hk_gt
  · dsimp [dyadic]; rw [← hNcast]; exact (div_lt_iff₀ hNpos).mpr hk_lt_y

-- Any alternating sequence of length 2m has m ≤ b0
lemma alternating_le_bound (h : ℝ → ℝ) (hcont : Continuous h) (hper : Function.Periodic h 1)
    (b0 : ℕ)
    (hdist : ∀ (n : ℕ) (i j : Fin (2 ^ (n + 2))), i ≠ j → h (dyadic n i) ≠ h (dyadic n j))
    (hbound : ∀ n : ℕ, localMaxCount (fun i => h (dyadic n i)) ≤ b0)
    (m : ℕ) (a : Fin (2 * m) → ℝ) (halt : IsAlternating h m a) : m ≤ b0 := by
  classical
  rcases halt with ⟨hm, hmono, hwrap, hval⟩
  have hm2 : 0 < 2 * m := by omega
  let shift : ℤ := Int.floor (a ⟨0, hm2⟩)
  let a' : Fin (2 * m) → ℝ := fun i => a i - (shift : ℝ)
  have ha'0 : 0 ≤ a' ⟨0, hm2⟩ ∧ a' ⟨0, hm2⟩ < 1 := by
    have h1 : (shift : ℝ) ≤ a ⟨0, hm2⟩ := Int.floor_le _
    have h2 : a ⟨0, hm2⟩ < (shift : ℝ) + 1 := Int.lt_floor_add_one _
    exact ⟨sub_nonneg.mpr h1, sub_lt_iff_lt_add'.mpr (by linarith)⟩
  have hper_int : ∀ (t : ℝ) (z : ℤ), h (t - (z : ℝ)) = h t := by
    intro t z
    have h1 := hper.int_mul (-z) t
    simpa [sub_eq_add_neg] using h1
  have ha'_mono : StrictMono a' := fun i j hij => sub_lt_sub_right (hmono hij) _
  have ha'_wrap : a' ⟨2 * m - 1, by omega⟩ < a' ⟨0, hm2⟩ + 1 := by
    dsimp [a']; linarith [hwrap hm2]
  have hex_eps : ∃ ε > 0,
      (∀ i : Fin (2 * m), ∀ j : Fin (2 * m), i < j → a' i + ε < a' j - ε) ∧
      (a' ⟨2 * m - 1, by omega⟩ + ε < a' ⟨0, hm2⟩ + 1 - ε) ∧
      (∀ k : Fin m, ∀ x y : ℝ, |x - a' ⟨2 * k.1 + 1, by omega⟩| < ε →
        |y - a' ⟨2 * k.1, by omega⟩| < ε → h x < h y) ∧
      (∀ k : Fin m, ∀ x y : ℝ, |x - a' ⟨2 * k.1 + 1, by omega⟩| < ε →
        |y - (if hk : k.1 + 1 < m then a' ⟨2 * (k.1 + 1), by omega⟩ else a' ⟨0, hm2⟩)| < ε →
        h x < h y) := by
    have hgap_ord : ∃ δ₁ > 0,
        (∀ i j : Fin (2 * m), i < j → a' i + δ₁ < a' j - δ₁) ∧
        a' ⟨2 * m - 1, by omega⟩ + δ₁ < a' ⟨0, hm2⟩ + 1 - δ₁ := by
      let S : Finset ℝ :=
        (((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter (fun p => p.1 < p.2)).image
          (fun p => (a' p.2 - a' p.1) / 3)) ∪
        {(a' ⟨0, hm2⟩ + 1 - a' ⟨2 * m - 1, by omega⟩) / 3}
      have hSne : S.Nonempty := ⟨_, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
      let δ₁ := S.min' hSne
      have hδ₁_pos : 0 < δ₁ := by
        have hmem := Finset.min'_mem S hSne
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨⟨i, j⟩, hij, heq⟩
          have hlt := (Finset.mem_filter.mp hij).2
          have := ha'_mono hlt
          dsimp [δ₁]; rw [← heq]; linarith
        · have heq := Finset.mem_singleton.mp h2
          dsimp [δ₁]; rw [heq]; linarith
      refine ⟨δ₁, hδ₁_pos, ?_, ?_⟩
      · intro i j hij
        have hle : δ₁ ≤ (a' j - a' i) / 3 := Finset.min'_le S _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩))
        linarith
      · have hle : δ₁ ≤ (a' ⟨0, hm2⟩ + 1 - a' ⟨2 * m - 1, by omega⟩) / 3 :=
          Finset.min'_le S _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        linarith
    have hgap_val : ∀ k : Fin m, ∃ δ > 0,
        (∀ x y, |x - a' ⟨2 * k.1 + 1, by omega⟩| < δ → |y - a' ⟨2 * k.1, by omega⟩| < δ → h x < h y) ∧
        (∀ x y, |x - a' ⟨2 * k.1 + 1, by omega⟩| < δ →
          |y - (if hk : k.1 + 1 < m then a' ⟨2 * (k.1 + 1), by omega⟩ else a' ⟨0, hm2⟩)| < δ → h x < h y) := by
      intro k
      have h1 : h (a' ⟨2 * k.1 + 1, by omega⟩) < h (a' ⟨2 * k.1, by omega⟩) := by
        dsimp [a']; rw [hper_int, hper_int]; exact (hval k).1
      have h2 : h (a' ⟨2 * k.1 + 1, by omega⟩) <
          h (if hk : k.1 + 1 < m then a' ⟨2 * (k.1 + 1), by omega⟩ else a' ⟨0, hm2⟩) := by
        split_ifs with hk
        · dsimp [a']; rw [hper_int, hper_int]; have := (hval k).2; rwa [dif_pos hk] at this
        · dsimp [a']; rw [hper_int, hper_int]; have := (hval k).2; rwa [dif_neg hk] at this
      let η := min ((h (a' ⟨2 * k.1, by omega⟩) - h (a' ⟨2 * k.1 + 1, by omega⟩)) / 3)
        ((h (if hk : k.1 + 1 < m then a' ⟨2 * (k.1 + 1), by omega⟩ else a' ⟨0, hm2⟩) -
          h (a' ⟨2 * k.1 + 1, by omega⟩)) / 3)
      have hη : 0 < η := lt_min (by linarith) (by linarith)
      rcases Metric.continuousAt_iff.mp (hcont.continuousAt (x := a' ⟨2 * k.1 + 1, by omega⟩)) η hη with ⟨d1, hd1, hcd1⟩
      rcases Metric.continuousAt_iff.mp (hcont.continuousAt (x := a' ⟨2 * k.1, by omega⟩)) η hη with ⟨d2, hd2, hcd2⟩
      rcases Metric.continuousAt_iff.mp (hcont.continuousAt
        (x := if hk : k.1 + 1 < m then a' ⟨2 * (k.1 + 1), by omega⟩ else a' ⟨0, hm2⟩)) η hη with ⟨d3, hd3, hcd3⟩
      refine ⟨min d1 (min d2 d3), lt_min hd1 (lt_min hd2 hd3), ?_, ?_⟩
      · intro x y hx hy
        have hx' := hcd1 (show dist x (a' ⟨2 * k.1 + 1, by omega⟩) < d1 by
          rw [Real.dist_eq]; exact lt_of_lt_of_le hx (min_le_left _ _))
        have hy' := hcd2 (show dist y (a' ⟨2 * k.1, by omega⟩) < d2 by
          rw [Real.dist_eq]; exact lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_left _ _)))
        rw [Real.dist_eq, abs_lt] at hx' hy'
        have hη1 : η ≤ (h (a' ⟨2 * k.1, by omega⟩) - h (a' ⟨2 * k.1 + 1, by omega⟩)) / 3 := min_le_left _ _
        linarith
      · intro x y hx hy
        have hx' := hcd1 (show dist x (a' ⟨2 * k.1 + 1, by omega⟩) < d1 by
          rw [Real.dist_eq]; exact lt_of_lt_of_le hx (min_le_left _ _))
        have hy' := hcd3 (show dist y _ < d3 by
          rw [Real.dist_eq]; exact lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_right _ _)))
        rw [Real.dist_eq, abs_lt] at hx' hy'
        have hη2 : η ≤ (h (if hk : k.1 + 1 < m then a' ⟨2 * (k.1 + 1), by omega⟩ else a' ⟨0, hm2⟩) -
          h (a' ⟨2 * k.1 + 1, by omega⟩)) / 3 := min_le_right _ _
        linarith
    rcases hgap_ord with ⟨δ₁, hδ₁, hord1, hord2⟩
    let δk : Fin m → ℝ := fun k => Classical.choose (hgap_val k)
    have hδk_pos : ∀ k, 0 < δk k := fun k => (Classical.choose_spec (hgap_val k)).1
    have hδk_1 : ∀ k, ∀ x y, |x - a' ⟨2 * k.1 + 1, by omega⟩| < δk k →
        |y - a' ⟨2 * k.1, by omega⟩| < δk k → h x < h y :=
      fun k => (Classical.choose_spec (hgap_val k)).2.1
    have hδk_2 : ∀ k, ∀ x y, |x - a' ⟨2 * k.1 + 1, by omega⟩| < δk k →
        |y - (if hk : k.1 + 1 < m then a' ⟨2 * (k.1 + 1), by omega⟩ else a' ⟨0, hm2⟩)| < δk k →
        h x < h y :=
      fun k => (Classical.choose_spec (hgap_val k)).2.2
    let T : Finset ℝ := insert δ₁ (Finset.univ.image δk)
    have hTne : T.Nonempty := ⟨δ₁, Finset.mem_insert_self _ _⟩
    let ε := T.min' hTne
    have hε_pos : 0 < ε := by
      have hmem := Finset.min'_mem T hTne
      rcases Finset.mem_insert.mp hmem with heq | him
      · dsimp [ε]; rw [heq]; exact hδ₁
      · rcases Finset.mem_image.mp him with ⟨k, _, heq⟩
        dsimp [ε]; rw [← heq]; exact hδk_pos k
    have hε_le1 : ε ≤ δ₁ := Finset.min'_le T _ (Finset.mem_insert_self _ _)
    have hε_lek : ∀ k, ε ≤ δk k := fun k =>
      Finset.min'_le T _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    refine ⟨ε, hε_pos, ?_, ?_, ?_, ?_⟩
    · intro i j hij; linarith [hord1 i j hij]
    · linarith
    · intro k x y hx hy
      exact hδk_1 k x y (lt_of_lt_of_le hx (hε_lek k)) (lt_of_lt_of_le hy (hε_lek k))
    · intro k x y hx hy
      exact hδk_2 k x y (lt_of_lt_of_le hx (hε_lek k)) (lt_of_lt_of_le hy (hε_lek k))
  rcases hex_eps with ⟨ε, hε, hord1, hord2, hval1, hval2⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  let K := 2 ^ (N + 2)
  have hKcast : (K : ℝ) = (2 ^ (N + 2) : ℝ) := by dsimp [K]; push_cast; rfl
  have hKpos : (0 : ℝ) < K := by positivity
  have hK2 : 2 ≤ K := by have := dyadic_card_ge_three N; omega
  have hstep : (1 : ℝ) / (K : ℝ) < ε / 2 := by
    have hpow : (2 : ℝ) / ε < (K : ℝ) := by
      have : N < K := lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : (N : ℝ) < (K : ℝ) := by exact_mod_cast this
      linarith
    rw [div_lt_div_iff₀ hKpos (by norm_num)]
    have := (div_lt_iff₀ hε).mp hpow
    linarith
  let qNat (i : Fin (2 * m)) : ℕ := Nat.floor (a' i * (K : ℝ)) + 1
  have ha'_nn : ∀ i : Fin (2 * m), 0 ≤ a' i := fun i => by
    by_cases hi : i.1 = 0
    · have : i = ⟨0, hm2⟩ := Fin.ext hi; rw [this]; exact ha'0.1
    · exact le_of_lt (lt_of_le_of_lt ha'0.1 (ha'_mono (Fin.lt_def.mpr (by dsimp; omega))))
  have hq_bounds : ∀ i : Fin (2 * m),
      a' i < (qNat i : ℝ) / (K : ℝ) ∧ (qNat i : ℝ) / (K : ℝ) < a' i + ε / 2 := by
    intro i
    have h1 : a' i * (K : ℝ) < (qNat i : ℝ) := by
      dsimp [qNat]; push_cast; exact Nat.lt_floor_add_one _
    have h2 : (qNat i : ℝ) ≤ a' i * (K : ℝ) + 1 := by
      dsimp [qNat]; push_cast
      linarith [Nat.floor_le (mul_nonneg (ha'_nn i) (le_of_lt hKpos))]
    constructor
    · exact (lt_div_iff₀ hKpos).mpr h1
    · have h3 : (qNat i : ℝ) / (K : ℝ) ≤ a' i + 1 / (K : ℝ) := by
        rw [div_le_iff₀ hKpos, add_mul, one_div_mul_cancel (ne_of_gt hKpos)]; exact h2
      linarith
  have hq_strict : StrictMono qNat := by
    intro i j hij
    have h1 := (hq_bounds i).2
    have h2 := (hq_bounds j).1
    have h3 := hord1 i j hij
    have hlt : (qNat i : ℝ) / (K : ℝ) < (qNat j : ℝ) / (K : ℝ) := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right hKpos).mp hlt
  have hq_wrap : qNat ⟨2 * m - 1, by omega⟩ < qNat ⟨0, hm2⟩ + K := by
    have h1 := (hq_bounds ⟨2 * m - 1, by omega⟩).2
    have h2 := (hq_bounds ⟨0, hm2⟩).1
    have hlt : (qNat ⟨2 * m - 1, by omega⟩ : ℝ) / (K : ℝ) < (qNat ⟨0, hm2⟩ : ℝ) / (K : ℝ) + 1 := by
      linarith
    have hlt2 : (qNat ⟨2 * m - 1, by omega⟩ : ℝ) < (qNat ⟨0, hm2⟩ : ℝ) + (K : ℝ) := by
      have h3 := (div_lt_iff₀ hKpos).mp hlt
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hKpos), one_mul] at h3
      exact h3
    exact_mod_cast hlt2
  let offset : ℕ := qNat ⟨0, hm2⟩ % K
  let rotOff : Fin K ≃ Fin K :=
    { toFun := fun j => ⟨(j.1 + offset) % K, Nat.mod_lt _ (by positivity)⟩
      invFun := fun j => ⟨(j.1 + (K - offset)) % K, Nat.mod_lt _ (by positivity)⟩
      left_inv := fun j => by
        apply Fin.ext; dsimp
        have hK1 : offset < K := Nat.mod_lt _ (by positivity)
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j.1 + offset + (K - offset) = j.1 + K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      right_inv := fun j => by
        apply Fin.ext; dsimp
        have hK1 : offset < K := Nat.mod_lt _ (by positivity)
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j.1 + (K - offset) + offset = j.1 + K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.2] }
  let g : Fin K → ℝ := fun j => h (dyadic N (rotOff j))
  have hrot_comm : ∀ j : Fin K, rotOff (finRotate K j) = finRotate K (rotOff j) := by
    intro j
    apply Fin.ext
    rw [finRotate_val_eq hK2]
    change ((finRotate K j).1 + offset) % K = ((j.1 + offset) % K + 1) % K
    rw [finRotate_val_eq hK2]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  have hrot_symm_comm : ∀ j : Fin K, rotOff ((finRotate K).symm j) = (finRotate K).symm (rotOff j) := by
    intro j
    apply (finRotate K).injective
    rw [← hrot_comm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hcnt_eq : localMaxCount g = localMaxCount (fun j => h (dyadic N j)) := by
    unfold localMaxCount
    refine Finset.card_bij (fun j _ => rotOff j) ?_ (fun _ _ _ _ heq => rotOff.injective heq) ?_
    · intro j hj
      have hj' : isLocalMaxAt g j := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp [isLocalMaxAt, g] at hj' ⊢
      rwa [← hrot_symm_comm, ← hrot_comm]
    · intro y hy
      have hy' : isLocalMaxAt (fun j => h (dyadic N j)) y := (Finset.mem_filter.mp hy).2
      refine ⟨rotOff.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rotOff.apply_symm_apply y⟩
      dsimp [isLocalMaxAt, g] at hy' ⊢
      rwa [hrot_symm_comm, hrot_comm, rotOff.apply_symm_apply]
  let idx (i : Fin (2 * m)) : Fin K := ⟨qNat i - qNat ⟨0, hm2⟩, by
    have h1 : qNat i ≤ qNat ⟨2 * m - 1, by omega⟩ := by
      by_cases he : i.1 = 2 * m - 1
      · have : i = ⟨2 * m - 1, by omega⟩ := Fin.ext he; rw [this]
      · exact le_of_lt (hq_strict (Fin.lt_def.mpr (by dsimp; have := i.2; omega)))
    omega⟩
  have hidx_mono : StrictMono idx := by
    intro i j hij
    apply Fin.lt_def.mpr
    dsimp [idx]
    have h0 : qNat ⟨0, hm2⟩ ≤ qNat i := by
      by_cases he : i.1 = 0
      · have : i = ⟨0, hm2⟩ := Fin.ext he; rw [this]
      · exact le_of_lt (hq_strict (Fin.lt_def.mpr (by dsimp; omega)))
    have hlt := hq_strict hij
    omega
  have hg_idx : ∀ i : Fin (2 * m), g (idx i) = h ((qNat i : ℝ) / (K : ℝ)) := by
    intro i
    dsimp [g, dyadic, rotOff, idx, offset]
    have h0 : qNat ⟨0, hm2⟩ ≤ qNat i := by
      by_cases he : i.1 = 0
      · have : i = ⟨0, hm2⟩ := Fin.ext he; rw [this]
      · exact le_of_lt (hq_strict (Fin.lt_def.mpr (by dsimp; omega)))
    have hmod_eq : ((qNat i - qNat ⟨0, hm2⟩) + qNat ⟨0, hm2⟩ % K) % K = qNat i % K := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel h0]
    rw [hmod_eq, ← hKcast]
    have hdiv : ((qNat i % K : ℕ) : ℝ) / (K : ℝ) + ((qNat i / K : ℕ) : ℝ) = (qNat i : ℝ) / (K : ℝ) := by
      have hEu := Nat.mod_add_div (qNat i) K
      have hEuR : ((qNat i % K : ℕ) : ℝ) + (K : ℝ) * ((qNat i / K : ℕ) : ℝ) = (qNat i : ℝ) := by
        exact_mod_cast hEu
      field_simp
      linarith
    rw [← hdiv]
    have hperN := hper.nat_mul (qNat i / K) (((qNat i % K : ℕ) : ℝ) / (K : ℝ))
    simpa [mul_one] using hperN.symm
  have hq_close : ∀ i : Fin (2 * m), |(qNat i : ℝ) / (K : ℝ) - a' i| < ε := fun i => by
    rw [abs_lt]; constructor <;> linarith [(hq_bounds i).1, (hq_bounds i).2]
  have halt_g : ∀ k : Fin m,
      g (idx ⟨2 * k.1 + 1, by omega⟩) < g (idx ⟨2 * k.1, by omega⟩) ∧
      g (idx ⟨2 * k.1 + 1, by omega⟩) <
        if hk : k.1 + 1 < m then g (idx ⟨2 * (k.1 + 1), by omega⟩) else g (idx ⟨0, hm2⟩) := by
    intro k
    constructor
    · rw [hg_idx, hg_idx]
      exact hval1 k _ _ (hq_close ⟨2 * k.1 + 1, by omega⟩) (hq_close ⟨2 * k.1, by omega⟩)
    · split_ifs with hk
      · rw [hg_idx, hg_idx]
        exact hval2 k ((qNat ⟨2 * k.1 + 1, by omega⟩ : ℝ) / (K : ℝ))
          ((qNat ⟨2 * (k.1 + 1), by omega⟩ : ℝ) / (K : ℝ))
          (hq_close ⟨2 * k.1 + 1, by omega⟩)
          (by rw [dif_pos hk]; exact hq_close ⟨2 * (k.1 + 1), by omega⟩)
      · rw [hg_idx, hg_idx]
        exact hval2 k ((qNat ⟨2 * k.1 + 1, by omega⟩ : ℝ) / (K : ℝ))
          ((qNat ⟨0, hm2⟩ : ℝ) / (K : ℝ))
          (hq_close ⟨2 * k.1 + 1, by omega⟩)
          (by rw [dif_neg hk]; exact hq_close ⟨0, hm2⟩)
  have hdist_g : ∀ i j : Fin K, i ≠ j → g i ≠ g j := fun i j hij =>
    hdist N (rotOff i) (rotOff j) (fun h => hij (rotOff.injective h))
  have hle := localMaxCount_ge_of_alternating_fin g (dyadic_card_ge_three N) hm idx hidx_mono halt_g hdist_g
  rw [hcnt_eq] at hle
  exact le_trans hle (hbound N)

-- Inserting a valley-peak pair (x, y) inside a decreasing interval (a (2k), a (2k+1))
lemma insert_pair_between {h : ℝ → ℝ} {m : ℕ} {a : Fin (2 * m) → ℝ}
    (halt : IsAlternating h m a) (k : Fin m) {x y : ℝ}
    (hx_lo : a ⟨2 * k.1, by omega⟩ < x) (hxy : x < y)
    (hy_hi : y < a ⟨2 * k.1 + 1, by omega⟩)
    (h1 : h x < h (a ⟨2 * k.1, by omega⟩))
    (h2 : h x < h y)
    (h3 : h (a ⟨2 * k.1 + 1, by omega⟩) < h y) :
    ∃ a' : Fin (2 * (m + 1)) → ℝ, IsAlternating h (m + 1) a' := by
  rcases halt with ⟨hm, hmono, hwrap, hval⟩
  let a' : Fin (2 * (m + 1)) → ℝ := fun j =>
    if h1j : j.1 ≤ 2 * k.1 then a ⟨j.1, by omega⟩
    else if j.1 = 2 * k.1 + 1 then x
    else if j.1 = 2 * k.1 + 2 then y
    else a ⟨j.1 - 2, by omega⟩
  have ha'_le : ∀ (j : Fin (2 * (m + 1))) (hj : j.1 ≤ 2 * k.1), a' j = a ⟨j.1, by omega⟩ :=
    fun j hj => by dsimp [a']; rw [dif_pos hj]
  have ha'_x : ∀ (j : Fin (2 * (m + 1))), j.1 = 2 * k.1 + 1 → a' j = x :=
    fun j hj => by dsimp [a']; rw [dif_neg (by omega), if_pos hj]
  have ha'_y : ∀ (j : Fin (2 * (m + 1))), j.1 = 2 * k.1 + 2 → a' j = y :=
    fun j hj => by dsimp [a']; rw [dif_neg (by omega), if_neg (by omega), if_pos hj]
  have ha'_gt : ∀ (j : Fin (2 * (m + 1))) (hj : 2 * k.1 + 3 ≤ j.1), a' j = a ⟨j.1 - 2, by omega⟩ :=
    fun j hj => by dsimp [a']; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨a', by omega, ?_, ?_, ?_⟩
  · intro i j hij
    have hij' : i.1 < j.1 := hij
    dsimp [a']
    split_ifs with hi1 hj1 hj2 hj3 hi2 hj1' hj2' hj3' hi3 hj1'' hj2'' hj3'' hj1''' hj2''' hj3'''
    · exact hmono (Fin.lt_def.mpr (by dsimp; omega))
    · by_cases he : i.1 = 2 * k.1
      · have hEq : (⟨i.1, by omega⟩ : Fin (2 * m)) = ⟨2 * k.1, by omega⟩ := Fin.ext he
        rw [hEq]; exact hx_lo
      · exact lt_trans (hmono (Fin.lt_def.mpr (by dsimp; omega))) hx_lo
    · by_cases he : i.1 = 2 * k.1
      · have hEq : (⟨i.1, by omega⟩ : Fin (2 * m)) = ⟨2 * k.1, by omega⟩ := Fin.ext he
        rw [hEq]; exact lt_trans hx_lo hxy
      · exact lt_trans (hmono (Fin.lt_def.mpr (by dsimp; omega))) (lt_trans hx_lo hxy)
    · exact hmono (Fin.lt_def.mpr (by dsimp; omega))
    · omega
    · omega
    · exact hxy
    · by_cases he : j.1 - 2 = 2 * k.1 + 1
      · have hEq : (⟨j.1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext he
        rw [hEq]; exact lt_trans hxy hy_hi
      · exact lt_trans (lt_trans hxy hy_hi) (hmono (Fin.lt_def.mpr (by dsimp; omega)))
    · omega
    · omega
    · omega
    · by_cases he : j.1 - 2 = 2 * k.1 + 1
      · have hEq : (⟨j.1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext he
        rw [hEq]; exact hy_hi
      · exact lt_trans hy_hi (hmono (Fin.lt_def.mpr (by dsimp; omega)))
    · omega
    · omega
    · omega
    · exact hmono (Fin.lt_def.mpr (by dsimp; omega))
  · intro hm'
    rw [ha'_gt ⟨2 * (m + 1) - 1, by omega⟩ (by dsimp; omega),
      ha'_le ⟨0, hm'⟩ (by dsimp; omega)]
    have hEq1 : (⟨2 * (m + 1) - 1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hEq2 : (⟨0, by omega⟩ : Fin (2 * m)) = ⟨0, by omega⟩ := rfl
    rw [hEq1, hEq2]
    exact hwrap (by omega)
  · intro j
    by_cases hjlt : j.1 < k.1
    · rw [ha'_le ⟨2 * j.1, by omega⟩ (by dsimp; omega),
        ha'_le ⟨2 * j.1 + 1, by omega⟩ (by dsimp; omega),
        dif_pos (by omega),
        ha'_le ⟨2 * (j.1 + 1), by omega⟩ (by dsimp; omega)]
      have hv := hval ⟨j.1, by omega⟩
      dsimp at hv
      rw [dif_pos (by omega)] at hv
      exact hv
    · by_cases hjeq : j.1 = k.1
      · rw [ha'_le ⟨2 * j.1, by omega⟩ (by dsimp; omega),
          ha'_x ⟨2 * j.1 + 1, by omega⟩ (by dsimp; omega),
          dif_pos (by omega),
          ha'_y ⟨2 * (j.1 + 1), by omega⟩ (by dsimp; omega)]
        have hEq : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) = ⟨2 * k.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hEq]; exact ⟨h1, h2⟩
      · by_cases hjeq1 : j.1 = k.1 + 1
        · rw [ha'_y ⟨2 * j.1, by omega⟩ (by dsimp; omega),
            ha'_gt ⟨2 * j.1 + 1, by omega⟩ (by dsimp; omega)]
          have hEq : (⟨2 * j.1 + 1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * k.1 + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hEq]
          refine ⟨h3, ?_⟩
          split_ifs with hnext
          · rw [ha'_gt ⟨2 * (j.1 + 1), by omega⟩ (by dsimp; omega)]
            have hEq2 : (⟨2 * (j.1 + 1) - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (k.1 + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hEq2]
            have hv := (hval k).2; rwa [dif_pos (by omega)] at hv
          · rw [ha'_le ⟨0, by omega⟩ (by dsimp; omega)]
            have hv := (hval k).2; rwa [dif_neg (by omega)] at hv
        · rw [ha'_gt ⟨2 * j.1, by omega⟩ (by dsimp; omega),
            ha'_gt ⟨2 * j.1 + 1, by omega⟩ (by dsimp; omega)]
          have hEq1 : (⟨2 * j.1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (j.1 - 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hEq2 : (⟨2 * j.1 + 1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (j.1 - 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hEq1, hEq2]
          have hv := hval ⟨j.1 - 1, by omega⟩
          dsimp at hv
          refine ⟨hv.1, ?_⟩
          split_ifs with hnext
          · rw [ha'_gt ⟨2 * (j.1 + 1), by omega⟩ (by dsimp; omega)]
            have hEq3 : (⟨2 * (j.1 + 1) - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (j.1 - 1 + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hEq3]
            have hv2 := hv.2; rwa [dif_pos (by omega)] at hv2
          · rw [ha'_le ⟨0, by omega⟩ (by dsimp; omega)]
            have hv2 := hv.2; rwa [dif_neg (by omega)] at hv2

-- Inserting a peak-valley pair (x, y) on an increasing interval (a (2k+1), next_a k)
lemma insert_pair_increasing {h : ℝ → ℝ}
    {m : ℕ} {a : Fin (2 * m) → ℝ}
    (halt : IsAlternating h m a) (k : Fin m) {x y : ℝ}
    (hx_lo : a ⟨2 * k.1 + 1, by omega⟩ < x) (hxy : x < y)
    (hy_hi : y < if hk : k.1 + 1 < m then a ⟨2 * (k.1 + 1), by omega⟩ else a ⟨0, by omega⟩ + 1)
    (h1 : h (a ⟨2 * k.1 + 1, by omega⟩) < h x)
    (h2 : h y < h x)
    (h3 : h y < if hk : k.1 + 1 < m then h (a ⟨2 * (k.1 + 1), by omega⟩) else h (a ⟨0, by omega⟩)) :
    ∃ a' : Fin (2 * (m + 1)) → ℝ, IsAlternating h (m + 1) a' := by
  rcases halt with ⟨hm, hmono, hwrap, hval⟩
  let a' : Fin (2 * (m + 1)) → ℝ := fun j =>
    if h1j : j.1 ≤ 2 * k.1 + 1 then a ⟨j.1, by omega⟩
    else if j.1 = 2 * k.1 + 2 then x
    else if j.1 = 2 * k.1 + 3 then y
    else a ⟨j.1 - 2, by omega⟩
  have ha'_le : ∀ (j : Fin (2 * (m + 1))) (hj : j.1 ≤ 2 * k.1 + 1), a' j = a ⟨j.1, by omega⟩ :=
    fun j hj => by dsimp [a']; rw [dif_pos hj]
  have ha'_x : ∀ (j : Fin (2 * (m + 1))), j.1 = 2 * k.1 + 2 → a' j = x :=
    fun j hj => by dsimp [a']; rw [dif_neg (by omega), if_pos hj]
  have ha'_y : ∀ (j : Fin (2 * (m + 1))), j.1 = 2 * k.1 + 3 → a' j = y :=
    fun j hj => by dsimp [a']; rw [dif_neg (by omega), if_neg (by omega), if_pos hj]
  have ha'_gt : ∀ (j : Fin (2 * (m + 1))) (hj : 2 * k.1 + 4 ≤ j.1), a' j = a ⟨j.1 - 2, by omega⟩ :=
    fun j hj => by dsimp [a']; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨a', by omega, ?_, ?_, ?_⟩
  · intro i j hij
    have hij' : i.1 < j.1 := hij
    dsimp [a']
    split_ifs with hi1 hj1 hj2 hj3 hi2 hj1' hj2' hj3' hi3 hj1'' hj2'' hj3'' hj1''' hj2''' hj3'''
    · exact hmono (Fin.lt_def.mpr (by dsimp; omega))
    · by_cases he : i.1 = 2 * k.1 + 1
      · have hEq : (⟨i.1, by omega⟩ : Fin (2 * m)) = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext he
        rw [hEq]; exact hx_lo
      · exact lt_trans (hmono (Fin.lt_def.mpr (by dsimp; omega))) hx_lo
    · by_cases he : i.1 = 2 * k.1 + 1
      · have hEq : (⟨i.1, by omega⟩ : Fin (2 * m)) = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext he
        rw [hEq]; exact lt_trans hx_lo hxy
      · exact lt_trans (hmono (Fin.lt_def.mpr (by dsimp; omega))) (lt_trans hx_lo hxy)
    · exact hmono (Fin.lt_def.mpr (by dsimp; omega))
    · omega
    · omega
    · exact hxy
    · have hk_lt : k.1 + 1 < m := by omega
      rw [dif_pos hk_lt] at hy_hi
      by_cases he : j.1 - 2 = 2 * (k.1 + 1)
      · have hEq : (⟨j.1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (k.1 + 1), by omega⟩ := Fin.ext he
        rw [hEq]; exact lt_trans hxy hy_hi
      · exact lt_trans (lt_trans hxy hy_hi) (hmono (Fin.lt_def.mpr (by dsimp; omega)))
    · omega
    · omega
    · omega
    · have hk_lt : k.1 + 1 < m := by omega
      rw [dif_pos hk_lt] at hy_hi
      by_cases he : j.1 - 2 = 2 * (k.1 + 1)
      · have hEq : (⟨j.1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (k.1 + 1), by omega⟩ := Fin.ext he
        rw [hEq]; exact hy_hi
      · exact lt_trans hy_hi (hmono (Fin.lt_def.mpr (by dsimp; omega)))
    · omega
    · omega
    · omega
    · exact hmono (Fin.lt_def.mpr (by dsimp; omega))
  · intro hm'
    by_cases hlast : k.1 + 1 = m
    · rw [ha'_y ⟨2 * (m + 1) - 1, by omega⟩ (by dsimp; omega),
        ha'_le ⟨0, hm'⟩ (by dsimp; omega)]
      rw [dif_neg (by omega)] at hy_hi
      exact hy_hi
    · rw [ha'_gt ⟨2 * (m + 1) - 1, by omega⟩ (by dsimp; omega),
        ha'_le ⟨0, hm'⟩ (by dsimp; omega)]
      have hEq1 : (⟨2 * (m + 1) - 1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hEq1]
      exact hwrap (by omega)
  · intro j
    by_cases hjlt : j.1 < k.1
    · rw [ha'_le ⟨2 * j.1, by omega⟩ (by dsimp; omega),
        ha'_le ⟨2 * j.1 + 1, by omega⟩ (by dsimp; omega),
        dif_pos (by omega),
        ha'_le ⟨2 * (j.1 + 1), by omega⟩ (by dsimp; omega)]
      have hv := hval ⟨j.1, by omega⟩
      dsimp at hv
      rw [dif_pos (by omega)] at hv
      exact hv
    · by_cases hjeq : j.1 = k.1
      · rw [ha'_le ⟨2 * j.1, by omega⟩ (by dsimp; omega),
          ha'_le ⟨2 * j.1 + 1, by omega⟩ (by dsimp; omega),
          dif_pos (by omega),
          ha'_x ⟨2 * (j.1 + 1), by omega⟩ (by dsimp; omega)]
        have hEq1 : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) = ⟨2 * k.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hEq2 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * k.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hEq1, hEq2]; exact ⟨(hval k).1, h1⟩
      · by_cases hjeq1 : j.1 = k.1 + 1
        · rw [ha'_x ⟨2 * j.1, by omega⟩ (by dsimp; omega),
            ha'_y ⟨2 * j.1 + 1, by omega⟩ (by dsimp; omega)]
          refine ⟨h2, ?_⟩
          split_ifs with hnext
          · rw [ha'_gt ⟨2 * (j.1 + 1), by omega⟩ (by dsimp; omega)]
            have hEq2 : (⟨2 * (j.1 + 1) - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (k.1 + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hEq2]
            rwa [dif_pos (by omega)] at h3
          · rw [ha'_le ⟨0, by omega⟩ (by dsimp; omega)]
            rwa [dif_neg (by omega)] at h3
        · rw [ha'_gt ⟨2 * j.1, by omega⟩ (by dsimp; omega),
            ha'_gt ⟨2 * j.1 + 1, by omega⟩ (by dsimp; omega)]
          have hEq1 : (⟨2 * j.1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (j.1 - 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hEq2 : (⟨2 * j.1 + 1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (j.1 - 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hEq1, hEq2]
          have hv := hval ⟨j.1 - 1, by omega⟩
          dsimp at hv
          refine ⟨hv.1, ?_⟩
          split_ifs with hnext
          · rw [ha'_gt ⟨2 * (j.1 + 1), by omega⟩ (by dsimp; omega)]
            have hEq3 : (⟨2 * (j.1 + 1) - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (j.1 - 1 + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hEq3]
            have hv2 := hv.2; rwa [dif_pos (by omega)] at hv2
          · rw [ha'_le ⟨0, by omega⟩ (by dsimp; omega)]
            have hv2 := hv.2; rwa [dif_neg (by omega)] at hv2

theorem exists_monotoneDecomp (γ : ℝ → E) (hcont : Continuous γ)
    (hper : Function.Periodic γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1))
    (hfin : totalCurv γ < ⊤) :
    Nonempty (MonotoneDecomp γ) := by
  classical
  rcases exists_good_direction γ hinj hfin with ⟨u, b0, hu_norm, hdist, hbound, hb0_curv⟩
  let h : ℝ → ℝ := fun t => ⟪γ t, u⟫
  have hh_cont : Continuous h := hcont.inner continuous_const
  have hh_per : Function.Periodic h 1 := fun t => by dsimp [h]; rw [hper t]
  have hh_nonconst : ∀ {x y : ℝ}, x < y → ∃ z ∈ Set.Ioo x y, h z ≠ h x := by
    intro x y hxy
    let x' := x - (Int.floor x : ℝ)
    let y' := min (y - (Int.floor x : ℝ)) 1
    have hfl1 : ((Int.floor x : ℤ) : ℝ) ≤ x := Int.floor_le x
    have hfl2 : x < ((Int.floor x : ℤ) : ℝ) + 1 := Int.lt_floor_add_one x
    have hx'0 : 0 ≤ x' := sub_nonneg.mpr hfl1
    have hx'lt : x' < y' := lt_min (sub_lt_sub_right hxy _) (sub_lt_iff_lt_add'.mpr (by linarith))
    have hy'1 : y' ≤ 1 := min_le_right _ _
    rcases exists_dyadic_in_Ioo hx'0 hx'lt hy'1 with ⟨n₁, i₁, h1a, h1b⟩
    rcases exists_dyadic_in_Ioo (le_of_lt (lt_of_le_of_lt hx'0 h1a)) h1b hy'1 with ⟨n₂, i₂, h2a, h2b⟩
    let M := max n₁ n₂
    let lift (n : ℕ) (hn : n ≤ M) (i : Fin (2 ^ (n + 2))) : Fin (2 ^ (M + 2)) :=
      ⟨i.1 * 2 ^ (M - n), by
        have h1 : 2 ^ (n + 2) * 2 ^ (M - n) = 2 ^ (M + 2) := by
          rw [← pow_add]; congr 1; omega
        rw [← h1]
        exact Nat.mul_lt_mul_of_pos_right i.2 (by positivity)⟩
    have hlift_eq : ∀ (n : ℕ) (hn : n ≤ M) (i : Fin (2 ^ (n + 2))),
        dyadic M (lift n hn i) = dyadic n i := by
      intro n hn i
      dsimp [dyadic, lift]
      have h1 : (2 ^ (M + 2) : ℝ) = (2 ^ (n + 2) : ℝ) * (2 ^ (M - n) : ℝ) := by
        rw [← pow_add]; congr 1; omega
      rw [h1]; push_cast; field_simp
    let j₁ := lift n₁ (le_max_left _ _) i₁
    let j₂ := lift n₂ (le_max_right _ _) i₂
    have hj_ne : j₁ ≠ j₂ := by
      intro heq
      have := congrArg (dyadic M) heq
      rw [hlift_eq n₁ (le_max_left _ _) i₁, hlift_eq n₂ (le_max_right _ _) i₂] at this
      linarith
    have hne_val : h (dyadic M j₁) ≠ h (dyadic M j₂) := hdist M j₁ j₂ hj_ne
    have hper_int : ∀ t : ℝ, h (t + (Int.floor x : ℝ)) = h t := fun t => by
      simpa [mul_one] using hh_per.int_mul (Int.floor x) t
    have h1_in : dyadic M j₁ + (Int.floor x : ℝ) ∈ Set.Ioo x y := by
      rw [hlift_eq n₁ (le_max_left _ _) i₁]
      have hy_le : y' ≤ y - (Int.floor x : ℝ) := min_le_left _ _
      have hx'_def : x' = x - (Int.floor x : ℝ) := rfl
      constructor <;> linarith
    have h2_in : dyadic M j₂ + (Int.floor x : ℝ) ∈ Set.Ioo x y := by
      rw [hlift_eq n₂ (le_max_right _ _) i₂]
      have hy_le : y' ≤ y - (Int.floor x : ℝ) := min_le_left _ _
      have hx'_def : x' = x - (Int.floor x : ℝ) := rfl
      constructor <;> linarith
    by_cases h1x : h (dyadic M j₁ + (Int.floor x : ℝ)) = h x
    · refine ⟨dyadic M j₂ + (Int.floor x : ℝ), h2_in, ?_⟩
      rw [hper_int] at h1x ⊢
      intro h2x; exact hne_val (h1x.trans h2x.symm)
    · exact ⟨dyadic M j₁ + (Int.floor x : ℝ), h1_in, h1x⟩
  have hex1 : ∃ a : Fin (2 * 1) → ℝ, IsAlternating h 1 a := by
    have hne : h (dyadic 0 ⟨0, by norm_num⟩) ≠ h (dyadic 0 ⟨1, by norm_num⟩) :=
      hdist 0 ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ (by decide)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let a : Fin 2 → ℝ := ![dyadic 0 ⟨1, by norm_num⟩, dyadic 0 ⟨0, by norm_num⟩ + 1]
      refine ⟨a, by omega, ?_, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp [a, dyadic] at hij ⊢
        norm_num
      · intro _; simp [a, dyadic]
      · intro k; fin_cases k
        have h0 : a ⟨2 * 0, by omega⟩ = dyadic 0 ⟨1, by norm_num⟩ := rfl
        have h1 : a ⟨2 * 0 + 1, by omega⟩ = dyadic 0 ⟨0, by norm_num⟩ + 1 := rfl
        simp only [lt_self_iff_false, ↓reduceDIte]
        rw [h1, h0, hh_per]
        exact ⟨hlt, hlt⟩
    · let a : Fin 2 → ℝ := ![dyadic 0 ⟨0, by norm_num⟩, dyadic 0 ⟨1, by norm_num⟩]
      refine ⟨a, by omega, ?_, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp [a, dyadic] at hij ⊢
      · intro _; simp [a, dyadic]; norm_num
      · intro k; fin_cases k
        have h0 : a ⟨2 * 0, by omega⟩ = dyadic 0 ⟨0, by norm_num⟩ := rfl
        have h1 : a ⟨2 * 0 + 1, by omega⟩ = dyadic 0 ⟨1, by norm_num⟩ := rfl
        simp only [lt_self_iff_false, ↓reduceDIte]
        rw [h1, h0]
        exact ⟨hgt, hgt⟩
  let P : ℕ → Prop := fun m => ∃ a : Fin (2 * m) → ℝ, IsAlternating h m a
  have hP_bdd : ∀ m, P m → m ≤ b0 := fun m ⟨a, ha⟩ =>
    alternating_le_bound h hh_cont hh_per b0 hdist hbound m a ha
  have hFinset_ne : ((Finset.range (b0 + 1)).filter fun m => P m).Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hex1⟩⟩
    have := hP_bdd 1 hex1; omega
  let b := ((Finset.range (b0 + 1)).filter fun m => P m).max' hFinset_ne
  have hb_mem : b ∈ (Finset.range (b0 + 1)).filter fun m => P m := Finset.max'_mem _ hFinset_ne
  have hb_P : P b := (Finset.mem_filter.mp hb_mem).2
  have hb_le_b0 : b ≤ b0 := hP_bdd b hb_P
  have hb_max : ∀ m, P m → m ≤ b := fun m hm =>
    Finset.le_max' _ m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hP_bdd m hm; omega), hm⟩)
  rcases hb_P with ⟨a, halt⟩
  rcases halt with ⟨hb_pos', ha_mono, ha_wrap, ha_val⟩
  have hb2 : 0 < 2 * b := by omega
  let prevOddA (k : Fin b) : ℝ :=
    if hk : 0 < k.1 then a ⟨2 * (k.1 - 1) + 1, by omega⟩
    else a ⟨2 * b - 1, by omega⟩ - 1
  have hprev_lt : ∀ k : Fin b, prevOddA k < a ⟨2 * k.1, by omega⟩ := by
    intro k
    dsimp [prevOddA]
    split_ifs with hk
    · exact ha_mono (Fin.lt_def.mpr (by dsimp; omega))
    · have hk0 : k.1 = 0 := by omega
      have heq : a ⟨2 * k.1, by omega⟩ = a ⟨0, hb2⟩ := by congr 1; exact Fin.ext (by simp [hk0])
      rw [heq]; linarith [ha_wrap hb2]
  have hprev_val : ∀ k : Fin b, h (prevOddA k) < h (a ⟨2 * k.1, by omega⟩) := by
    intro k
    dsimp [prevOddA]
    split_ifs with hk
    · have hv := (ha_val ⟨k.1 - 1, by omega⟩).2
      dsimp at hv
      rw [dif_pos (by omega)] at hv
      have hEq : (⟨2 * (k.1 - 1 + 1), by omega⟩ : Fin (2 * b)) = ⟨2 * k.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hEq] at hv
    · have hk0 : k.1 = 0 := by omega
      have h1 : h (a ⟨2 * b - 1, by omega⟩ - 1) = h (a ⟨2 * b - 1, by omega⟩) := by
        simpa [sub_eq_add_neg] using hh_per.int_mul (-1) (a ⟨2 * b - 1, by omega⟩)
      rw [h1]
      have hv := (ha_val ⟨b - 1, by omega⟩).2
      dsimp at hv
      rw [dif_neg (by omega)] at hv
      have hEq1 : (⟨2 * (b - 1) + 1, by omega⟩ : Fin (2 * b)) = ⟨2 * b - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hEq2 : (⟨0, by omega⟩ : Fin (2 * b)) = ⟨2 * k.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hEq1, hEq2] at hv
  have hs_ex : ∀ k : Fin b, ∃ x ∈ Set.Icc (prevOddA k) (a ⟨2 * k.1 + 1, by omega⟩),
      ∀ y ∈ Set.Icc (prevOddA k) (a ⟨2 * k.1 + 1, by omega⟩), h y ≤ h x := fun k =>
    isCompact_Icc.exists_isMaxOn
      ⟨a ⟨2 * k.1, by omega⟩, le_of_lt (hprev_lt k),
        le_of_lt (ha_mono (Fin.lt_def.mpr (by dsimp; omega)))⟩
      hh_cont.continuousOn
  let s : Fin b → ℝ := fun k => Classical.choose (hs_ex k)
  have hs_mem : ∀ k, s k ∈ Set.Icc (prevOddA k) (a ⟨2 * k.1 + 1, by omega⟩) :=
    fun k => (Classical.choose_spec (hs_ex k)).1
  have hs_max : ∀ k, ∀ y ∈ Set.Icc (prevOddA k) (a ⟨2 * k.1 + 1, by omega⟩), h y ≤ h (s k) :=
    fun k => (Classical.choose_spec (hs_ex k)).2
  have hs_ge_a : ∀ k : Fin b, h (a ⟨2 * k.1, by omega⟩) ≤ h (s k) := fun k =>
    hs_max k _ ⟨le_of_lt (hprev_lt k),
      le_of_lt (ha_mono (Fin.lt_def.mpr (by dsimp; omega)))⟩
  have hs_strict : ∀ k : Fin b, prevOddA k < s k ∧ s k < a ⟨2 * k.1 + 1, by omega⟩ := by
    intro k
    constructor
    · refine lt_of_le_of_ne (hs_mem k).1 fun he => ?_
      have := hprev_val k; have := hs_ge_a k; rw [← he] at *; linarith
    · refine lt_of_le_of_ne (hs_mem k).2 fun he => ?_
      have := (ha_val k).1; have := hs_ge_a k; rw [he] at *; linarith
  let nextS (k : Fin b) : ℝ :=
    if hk : k.1 + 1 < b then s ⟨k.1 + 1, hk⟩ else s ⟨0, by omega⟩ + 1
  have ha_in_s_nextS : ∀ k : Fin b, a ⟨2 * k.1 + 1, by omega⟩ ∈ Set.Ioo (s k) (nextS k) := by
    intro k
    refine ⟨(hs_strict k).2, ?_⟩
    dsimp [nextS]
    split_ifs with hk
    · have h1 := (hs_strict ⟨k.1 + 1, hk⟩).1
      dsimp [prevOddA] at h1
      exact h1
    · have h1 := (hs_strict ⟨0, by omega⟩).1
      dsimp [prevOddA] at h1
      have hk_eq : k.1 = b - 1 := by omega
      have heq : a ⟨2 * k.1 + 1, by omega⟩ = a ⟨2 * b - 1, by omega⟩ := by
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [heq]; linarith
  have hr_ex : ∀ k : Fin b, ∃ x ∈ Set.Icc (s k) (nextS k),
      ∀ y ∈ Set.Icc (s k) (nextS k), h x ≤ h y := fun k =>
    isCompact_Icc.exists_isMinOn
      ⟨a ⟨2 * k.1 + 1, by omega⟩, le_of_lt (ha_in_s_nextS k).1, le_of_lt (ha_in_s_nextS k).2⟩
      hh_cont.continuousOn
  let r : Fin b → ℝ := fun k => Classical.choose (hr_ex k)
  have hr_mem : ∀ k, r k ∈ Set.Icc (s k) (nextS k) := fun k => (Classical.choose_spec (hr_ex k)).1
  have hr_min : ∀ k, ∀ y ∈ Set.Icc (s k) (nextS k), h (r k) ≤ h y :=
    fun k => (Classical.choose_spec (hr_ex k)).2
  have hr_le_a : ∀ k : Fin b, h (r k) ≤ h (a ⟨2 * k.1 + 1, by omega⟩) := fun k =>
    hr_min k _ ⟨le_of_lt (ha_in_s_nextS k).1, le_of_lt (ha_in_s_nextS k).2⟩
  have hr_lt_s : ∀ k : Fin b, h (r k) < h (s k) := fun k =>
    lt_of_le_of_lt (hr_le_a k) (lt_of_lt_of_le (ha_val k).1 (hs_ge_a k))
  have hr_lt_nextS : ∀ k : Fin b, h (r k) < h (nextS k) := by
    intro k
    dsimp [nextS]
    split_ifs with hk
    · have h1 := (ha_val k).2; rw [dif_pos hk] at h1
      exact lt_of_le_of_lt (hr_le_a k) (lt_of_lt_of_le h1 (hs_ge_a ⟨k.1 + 1, hk⟩))
    · rw [hh_per]
      have h1 := (ha_val k).2; rw [dif_neg hk] at h1
      exact lt_of_le_of_lt (hr_le_a k) (lt_of_lt_of_le h1 (hs_ge_a ⟨0, by omega⟩))
  have hs_lt_r : ∀ k : Fin b, s k < r k := fun k =>
    lt_of_le_of_ne (hr_mem k).1 fun he => by have := hr_lt_s k; rw [he] at this; linarith
  have hr_lt_next : ∀ k : Fin b, r k < nextS k := fun k =>
    lt_of_le_of_ne (hr_mem k).2 fun he => by have := hr_lt_nextS k; rw [he] at this; linarith
  let sr : Fin (2 * b) → ℝ := fun j =>
    if j.1 % 2 = 0 then s ⟨j.1 / 2, by omega⟩ else r ⟨j.1 / 2, by omega⟩
  have hsr_even : ∀ (k : Fin b) (hk : 2 * k.1 < 2 * b), sr ⟨2 * k.1, hk⟩ = s k := by
    intro k hk; dsimp [sr]; rw [if_pos (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
  have hsr_odd : ∀ (k : Fin b) (hk : 2 * k.1 + 1 < 2 * b), sr ⟨2 * k.1 + 1, hk⟩ = r k := by
    intro k hk; dsimp [sr]; rw [if_neg (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
  have hsr_zero : sr ⟨0, hb2⟩ = s ⟨0, hb_pos'⟩ := by
    have h0 := hsr_even ⟨0, hb_pos'⟩ (by omega)
    exact h0
  have hsr_alt : IsAlternating h b sr := by
    have hstep_sr : ∀ j : Fin (2 * b), ∀ hj : j.1 + 1 < 2 * b, sr j < sr ⟨j.1 + 1, hj⟩ := by
      intro j hj
      dsimp [sr]
      by_cases he : j.1 % 2 = 0
      · rw [if_pos he, if_neg (by omega)]
        have hEq : (⟨(j.1 + 1) / 2, by omega⟩ : Fin b) = ⟨j.1 / 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hEq]; exact hs_lt_r ⟨j.1 / 2, by omega⟩
      · rw [if_neg he, if_pos (by omega)]
        have h1 := hr_lt_next ⟨j.1 / 2, by omega⟩
        dsimp [nextS] at h1
        rw [dif_pos (by omega)] at h1
        have hEq : (⟨(j.1 + 1) / 2, by omega⟩ : Fin b) = ⟨j.1 / 2 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hEq]; exact h1
    have hsr_mono : StrictMono sr := by
      intro i j hij
      have hrec : ∀ d : ℕ, ∀ (p : ℕ) (hp : p + d < 2 * b), 0 < d →
          sr ⟨p, by omega⟩ < sr ⟨p + d, hp⟩ := by
        intro d
        induction d with
        | zero => intro _ _ hd; omega
        | succ d' ih =>
          intro p hp _
          cases d' with
          | zero => exact hstep_sr ⟨p, by omega⟩ hp
          | succ d'' =>
            exact lt_trans (ih p (by omega) (by omega))
              (hstep_sr ⟨p + (d'' + 1), by omega⟩ hp)
      have h1 := hrec (j.1 - i.1) i.1 (by omega) (by omega)
      have hEq1 : (⟨i.1, by omega⟩ : Fin (2 * b)) = i := Fin.ext rfl
      have hEq2 : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin (2 * b)) = j := Fin.ext (by dsimp; omega)
      rwa [hEq1, hEq2] at h1
    refine ⟨hb_pos', hsr_mono, ?_, ?_⟩
    · intro hm'
      have h1 := hr_lt_next ⟨b - 1, by omega⟩
      dsimp [nextS] at h1
      rw [dif_neg (by omega)] at h1
      have hEq : (⟨2 * b - 1, by omega⟩ : Fin (2 * b)) = ⟨2 * (b - 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hEq, hsr_odd ⟨b - 1, by omega⟩, hsr_zero]
      exact h1
    · intro k
      rw [hsr_even k, hsr_odd k]
      refine ⟨hr_lt_s k, ?_⟩
      split_ifs with hk
      · rw [hsr_even ⟨k.1 + 1, hk⟩]
        have := hr_lt_nextS k; dsimp [nextS] at this; rwa [dif_pos hk] at this
      · rw [hsr_zero]
        have := hr_lt_nextS k; dsimp [nextS] at this; rw [dif_neg hk, hh_per] at this; exact this
  have hs_dom : ∀ k : Fin b, ∀ y ∈ Set.Icc (s k) (r k), h y ≤ h (s k) := by
    intro k y ⟨hy1, hy2⟩
    by_contra hgt
    push Not at hgt
    have hy_gt_a : a ⟨2 * k.1 + 1, by omega⟩ < y := by
      by_contra hle
      push Not at hle
      have h1 := hs_max k y ⟨le_trans (hs_mem k).1 hy1, hle⟩
      linarith
    have hy_lt_r : y < r k := lt_of_le_of_ne hy2 fun he => by
      have := hr_lt_s k; rw [he] at hgt; linarith
    have hlt1 : h (a ⟨2 * k.1 + 1, by omega⟩) < h (s k) :=
      lt_of_lt_of_le (ha_val k).1 (hs_ge_a k)
    have hlt2 : h (a ⟨2 * k.1 + 1, by omega⟩) < h y := lt_trans hlt1 hgt
    have hlt3 : h (r k) < h y := lt_trans (hr_lt_s k) hgt
    have hP1 : P (b + 1) := insert_pair_between hsr_alt k
      ((hsr_even k _).symm ▸ (hs_strict k).2) hy_gt_a ((hsr_odd k _).symm ▸ hy_lt_r)
      ((hsr_even k _).symm ▸ hlt1) hlt2 ((hsr_odd k _).symm ▸ hlt3)
    have := hb_max (b + 1) hP1
    omega
  have hnextS_dom : ∀ k : Fin b, ∀ y ∈ Set.Icc (r k) (nextS k), h y ≤ h (nextS k) := by
    intro k y ⟨hy1, hy2⟩
    by_contra hgt
    push Not at hgt
    have hy_lt_a : y < a ⟨2 * k.1 + 1, by omega⟩ := by
      by_contra hge
      push Not at hge
      dsimp [nextS] at hy2 hgt
      split_ifs at hy2 hgt with hk
      · have h1 := hs_max ⟨k.1 + 1, hk⟩ y ⟨by
            have hEq : prevOddA ⟨k.1 + 1, hk⟩ = a ⟨2 * k.1 + 1, by omega⟩ := by
              dsimp [prevOddA]
            rw [hEq]; exact hge,
          le_trans hy2 (le_of_lt (hs_strict ⟨k.1 + 1, hk⟩).2)⟩
        linarith
      · have h1 := hs_max ⟨0, by omega⟩ (y - 1) ⟨by
            have hEq : prevOddA ⟨0, by omega⟩ = a ⟨2 * b - 1, by omega⟩ - 1 := rfl
            rw [hEq]
            have heq : a ⟨2 * k.1 + 1, by omega⟩ = a ⟨2 * b - 1, by omega⟩ := by
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [heq] at hge; linarith,
          by linarith [(hs_strict ⟨0, by omega⟩).2]⟩
        have hy_per : h (y - 1) = h y := by simpa [sub_eq_add_neg] using hh_per.int_mul (-1) y
        rw [hy_per] at h1
        rw [hh_per] at hgt
        linarith
    have hy_gt_r : r k < y := lt_of_le_of_ne hy1 fun he => by
      have := hr_lt_nextS k; rw [← he] at hgt; linarith
    have hlt1 : h (r k) < h y := lt_trans (hr_lt_nextS k) hgt
    have hlt3 : h (a ⟨2 * k.1 + 1, by omega⟩) < h (nextS k) := by
      dsimp [nextS]; split_ifs with hk
      · have h1 := (ha_val k).2; rw [dif_pos hk] at h1
        exact lt_of_lt_of_le h1 (hs_ge_a ⟨k.1 + 1, hk⟩)
      · rw [hh_per]; have h1 := (ha_val k).2; rw [dif_neg hk] at h1
        exact lt_of_lt_of_le h1 (hs_ge_a ⟨0, by omega⟩)
    have hlt2 : h (a ⟨2 * k.1 + 1, by omega⟩) < h y := lt_trans hlt3 hgt
    have hnext_eq : (if hk : k.1 + 1 < b then sr ⟨2 * (k.1 + 1), by omega⟩ else sr ⟨0, hb2⟩ + 1) =
        nextS k := by
      dsimp [nextS]; split_ifs with hk
      · exact hsr_even ⟨k.1 + 1, hk⟩ _
      · rw [hsr_zero]
    have hnext_val_eq : (if hk : k.1 + 1 < b then h (sr ⟨2 * (k.1 + 1), by omega⟩) else h (sr ⟨0, hb2⟩)) =
        h (nextS k) := by
      dsimp [nextS]; split_ifs with hk
      · rw [hsr_even ⟨k.1 + 1, hk⟩ _]
      · rw [hsr_zero, hh_per]
    have hP1 : P (b + 1) := insert_pair_increasing hsr_alt k
      ((hsr_odd k _).symm ▸ hy_gt_r) hy_lt_a (hnext_eq.symm ▸ (ha_in_s_nextS k).2)
      ((hsr_odd k _).symm ▸ hlt1) hlt2 (hnext_val_eq.symm ▸ hlt3)
    have := hb_max (b + 1) hP1
    omega
  have hanti : ∀ k : Fin b, StrictAntiOn h (Set.Icc (s k) (r k)) := by
    intro k x hx y hy hxy
    by_contra hle
    push Not at hle
    have hstrict_pair : ∃ x' y', x' ∈ Set.Icc (s k) (r k) ∧ y' ∈ Set.Icc (s k) (r k) ∧
        x' < y' ∧ h x' < h y' := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · rcases hh_nonconst hxy with ⟨z, ⟨hz1, hz2⟩, hzne⟩
        have hz_mem : z ∈ Set.Icc (s k) (r k) := ⟨le_trans hx.1 (le_of_lt hz1), le_trans (le_of_lt hz2) hy.2⟩
        rcases lt_or_gt_of_ne hzne with hltz | hgtz
        · exact ⟨z, y, hz_mem, hy, hz2, by linarith⟩
        · exact ⟨x, z, hx, hz_mem, hz1, hgtz⟩
      · exact ⟨x, y, hx, hy, hxy, hlt⟩
    rcases hstrict_pair with ⟨x', y', hx', hy', hxy', hlt⟩
    have hx'_gt : s k < x' := lt_of_le_of_ne hx'.1 fun he => by
      have := hs_dom k y' hy'; rw [he] at this; linarith
    have hy'_lt : y' < r k := lt_of_le_of_ne hy'.2 fun he => by
      have := hr_min k x' ⟨hx'.1, le_trans hx'.2 (le_of_lt (hr_lt_next k))⟩
      rw [← he] at this; linarith
    have hP1 : P (b + 1) := insert_pair_between hsr_alt k
      ((hsr_even k _).symm ▸ hx'_gt) hxy' ((hsr_odd k _).symm ▸ hy'_lt)
      ((hsr_even k _).symm ▸ lt_of_lt_of_le hlt (hs_dom k y' hy'))
      hlt
      ((hsr_odd k _).symm ▸ lt_of_le_of_lt (hr_min k x' ⟨hx'.1, le_trans hx'.2 (le_of_lt (hr_lt_next k))⟩) hlt)
    have := hb_max (b + 1) hP1
    omega
  have hmono : ∀ k : Fin b, StrictMonoOn h (Set.Icc (r k) (nextS k)) := by
    intro k x hx y hy hxy
    by_contra hge
    push Not at hge
    have hstrict_pair : ∃ x' y', x' ∈ Set.Icc (r k) (nextS k) ∧ y' ∈ Set.Icc (r k) (nextS k) ∧
        x' < y' ∧ h y' < h x' := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · rcases hh_nonconst hxy with ⟨z, ⟨hz1, hz2⟩, hzne⟩
        have hz_mem : z ∈ Set.Icc (r k) (nextS k) := ⟨le_trans hx.1 (le_of_lt hz1), le_trans (le_of_lt hz2) hy.2⟩
        rcases lt_or_gt_of_ne hzne with hltz | hgtz
        · exact ⟨x, z, hx, hz_mem, hz1, hltz⟩
        · exact ⟨z, y, hz_mem, hy, hz2, by linarith⟩
      · exact ⟨x, y, hx, hy, hxy, hlt⟩
    rcases hstrict_pair with ⟨x', y', hx', hy', hxy', hlt⟩
    have hx'_gt : r k < x' := lt_of_le_of_ne hx'.1 fun he => by
      have := hr_min k y' ⟨le_trans (le_of_lt (hs_lt_r k)) hy'.1, hy'.2⟩
      rw [he] at this; linarith
    have hy'_lt : y' < nextS k := lt_of_le_of_ne hy'.2 fun he => by
      have := hnextS_dom k x' hx'; rw [← he] at this; linarith
    have hnext_eq : (if hk : k.1 + 1 < b then sr ⟨2 * (k.1 + 1), by omega⟩ else sr ⟨0, hb2⟩ + 1) =
        nextS k := by
      dsimp [nextS]; split_ifs with hk
      · exact hsr_even ⟨k.1 + 1, hk⟩ _
      · rw [hsr_zero]
    have hnext_val_eq : (if hk : k.1 + 1 < b then h (sr ⟨2 * (k.1 + 1), by omega⟩) else h (sr ⟨0, hb2⟩)) =
        h (nextS k) := by
      dsimp [nextS]; split_ifs with hk
      · rw [hsr_even ⟨k.1 + 1, hk⟩ _]
      · rw [hsr_zero, hh_per]
    have hP1 : P (b + 1) := insert_pair_increasing hsr_alt k
      ((hsr_odd k _).symm ▸ hx'_gt) hxy' (hnext_eq.symm ▸ hy'_lt)
      ((hsr_odd k _).symm ▸ lt_of_le_of_lt (hr_min k y' ⟨le_trans (le_of_lt (hs_lt_r k)) hy'.1, hy'.2⟩) hlt)
      hlt
      (hnext_val_eq.symm ▸ lt_of_lt_of_le hlt (hnextS_dom k x' hx'))
    have := hb_max (b + 1) hP1
    omega
  refine ⟨⟨u, hu_norm, b, hb_pos', ?_, s, r, hs_lt_r, hr_lt_next, hanti, hmono⟩⟩
  calc
    ENNReal.ofReal (2 * Real.pi * (b : ℝ)) ≤ ENNReal.ofReal (2 * Real.pi * (b0 : ℝ)) := by
      apply ENNReal.ofReal_le_ofReal
      have : (b : ℝ) ≤ b0 := by exact_mod_cast hb_le_b0
      nlinarith [Real.pi_pos]
    _ ≤ totalCurv γ := hb0_curv

end MonotoneArcs

section Pi1Tools

open scoped unitInterval

section BasicPi1

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

noncomputable def loopClass {x : X} (p : Path x x) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)

lemma loopClass_eq_of_homotopic {x : X} {p q : Path x x} (h : p.Homotopic q) :
    loopClass p = loopClass q := by
  unfold loopClass
  congr 1
  exact Path.Homotopic.Quotient.eq.mpr h

lemma loopClass_refl (x : X) : loopClass (Path.refl x) = 1 := rfl

lemma loopClass_trans {x : X} (p q : Path x x) :
    loopClass (p.trans q) = loopClass q * loopClass p := rfl

lemma loopClass_symm {x : X} (p : Path x x) :
    loopClass p.symm = (loopClass p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← loopClass_trans]
  exact (loopClass_eq_of_homotopic (Path.Homotopic.trans_symm p)).trans (loopClass_refl x)

lemma path_map_refl (f : C(X, Y)) (x : X) :
    (Path.refl x).map f.continuous = Path.refl (f x) := by
  ext t; rfl

lemma path_symm_mem {S : Set X} {x y : X} {p : Path x y}
    (hp : ∀ t, p t ∈ S) (t : I) : p.symm t ∈ S :=
  hp (unitInterval.symm t)

lemma path_trans_mem {S : Set X} {x y z : X} {p : Path x y} {q : Path y z}
    (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) (t : I) : (p.trans q) t ∈ S := by
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

lemma exists_path_loopClass {x : X} (g : FundamentalGroup X x) :
    ∃ p : Path x x, loopClass p = g := by
  rcases Quotient.exists_rep (FundamentalGroup.toPath g) with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  change FundamentalGroup.fromPath ⟦p⟧ = g
  rw [hp]

noncomputable def pi1Map (f : C(X, Y)) (x : X) :
    FundamentalGroup X x →* FundamentalGroup Y (f x) where
  toFun g := FundamentalGroup.fromPath
    (Quotient.liftOn (FundamentalGroup.toPath g)
      (fun p => Path.Homotopic.Quotient.mk (p.map f.continuous))
      (fun _ _ h => Path.Homotopic.Quotient.eq.mpr (h.map f)))
  map_one' := by
    change loopClass ((Path.refl x).map f.continuous) = 1
    rw [path_map_refl, loopClass_refl]
  map_mul' g₁ g₂ := by
    rcases exists_path_loopClass g₁ with ⟨p₁, rfl⟩
    rcases exists_path_loopClass g₂ with ⟨p₂, rfl⟩
    change loopClass ((p₂.trans p₁).map f.continuous) =
      loopClass (p₁.map f.continuous) * loopClass (p₂.map f.continuous)
    rw [Path.map_trans, loopClass_trans]

lemma pi1Map_loopClass (f : C(X, Y)) {x : X} (p : Path x x) :
    pi1Map f x (loopClass p) = loopClass (p.map f.continuous) := rfl

lemma pi1Map_comp {Z : Type*} [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (x : X) (a : FundamentalGroup X x) :
    pi1Map (g.comp f) x a = pi1Map g (f x) (pi1Map f x a) := by
  rcases exists_path_loopClass a with ⟨p, rfl⟩
  rw [pi1Map_loopClass, pi1Map_loopClass, pi1Map_loopClass]
  apply loopClass_eq_of_homotopic
  have : p.map (g.comp f).continuous = (p.map f.continuous).map g.continuous := by
    ext t; rfl
  rw [this]

lemma pi1Map_id (x : X) (a : FundamentalGroup X x) :
    pi1Map (ContinuousMap.id X) x a = a := by
  rcases exists_path_loopClass a with ⟨p, rfl⟩
  rw [pi1Map_loopClass]
  have : p.map (ContinuousMap.id X).continuous = p := by ext t; rfl
  rw [this]
  rfl

lemma pi1Map_homeomorph_surjective (e : X ≃ₜ Y) (x : X) :
    Function.Surjective (pi1Map ⟨e, e.continuous⟩ x) := by
  intro b
  rcases exists_path_loopClass b with ⟨q, rfl⟩
  have h0 : e.symm (e x) = x := e.symm_apply_apply x
  let p : Path x x := (q.map e.symm.continuous).cast h0.symm h0.symm
  refine ⟨loopClass p, ?_⟩
  rw [pi1Map_loopClass]
  have : p.map e.continuous = q := by
    ext t
    change e (e.symm (q t)) = q t
    exact e.apply_symm_apply (q t)
  rw [this]

def HasFinGenBound (X : Type*) [TopologicalSpace X] (x : X) (n : ℕ) : Prop :=
  ∃ T : Finset (FundamentalGroup X x),
    T.card ≤ n ∧ Subgroup.closure (T : Set (FundamentalGroup X x)) = ⊤

lemma hasFinGenBound_of_surj {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (hsurj : Function.Surjective φ) {T : Finset G}
    (hT : Subgroup.closure (T : Set G) = ⊤) :
    ∃ T' : Finset H, T'.card ≤ T.card ∧ Subgroup.closure (T' : Set H) = ⊤ := by
  classical
  refine ⟨T.image φ, Finset.card_image_le, ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure, hT]
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
  exact hsurj y

lemma hasFinGenBound_of_pi1_surj (f : C(X, Y)) (x : X)
    (hsurj : Function.Surjective (pi1Map f x)) {n : ℕ}
    (hX : HasFinGenBound X x n) : HasFinGenBound Y (f x) n := by
  rcases hX with ⟨T, hcard, hgen⟩
  rcases hasFinGenBound_of_surj (pi1Map f x) hsurj hgen with ⟨T', hc', hg'⟩
  exact ⟨T', le_trans hc' hcard, hg'⟩

lemma hasFinGenBound_of_path {x y : X} (p : Path x y) {n : ℕ}
    (hx : HasFinGenBound X x n) : HasFinGenBound X y n := by
  rcases hx with ⟨T, hcard, hgen⟩
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  rcases hasFinGenBound_of_surj e.toMonoidHom e.surjective hgen with ⟨T', hc', hg'⟩
  exact ⟨T', le_trans hc' hcard, hg'⟩

lemma hasFinGenBound_of_homeomorph (e : X ≃ₜ Y) (x : X) {n : ℕ}
    (hx : HasFinGenBound X x n) : HasFinGenBound Y (e x) n :=
  hasFinGenBound_of_pi1_surj ⟨e, e.continuous⟩ x (pi1Map_homeomorph_surjective e x) hx

lemma hasFinGenBound_mono {x : X} {m n : ℕ} (hmn : m ≤ n)
    (h : HasFinGenBound X x m) : HasFinGenBound X x n := by
  rcases h with ⟨T, hc, hg⟩
  exact ⟨T, le_trans hc hmn, hg⟩

-- Simply connected space has HasFinGenBound 0
def IsSimplyConnected (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (p : Path x x), p.Homotopic (Path.refl x)

lemma hasFinGenBound_zero_of_simplyConnected (x : X) (hsc : IsSimplyConnected X) :
    HasFinGenBound X x 0 := by
  refine ⟨∅, by simp, ?_⟩
  ext g
  simp only [Subgroup.mem_top, iff_true]
  rcases exists_path_loopClass g with ⟨p, rfl⟩
  rw [loopClass_eq_of_homotopic (hsc x p), loopClass_refl]
  exact Subgroup.one_mem _

-- Strong deformation retraction induces surjection on pi_1
lemma pi1Map_surj_of_defRetract (ι : C(X, Y)) (r : C(Y, X)) (x₀ : X)
    (hrx : r (ι x₀) = x₀)
    (H : C(I × Y, Y))
    (hH0 : ∀ y : Y, H (0, y) = y)
    (hH1 : ∀ y : Y, H (1, y) = ι (r y))
    (hHx : ∀ s : I, H (s, ι x₀) = ι x₀) :
    Function.Surjective (pi1Map ι x₀) := by
  intro g
  rcases exists_path_loopClass g with ⟨q, rfl⟩
  let p : Path x₀ x₀ := (q.map r.continuous).cast hrx.symm hrx.symm
  refine ⟨loopClass p, ?_⟩
  rw [pi1Map_loopClass]
  apply loopClass_eq_of_homotopic
  have hhom : q.Homotopic (p.map ι.continuous) :=
    Nonempty.intro
      { toFun := fun st => H (st.1, q st.2)
        continuous_toFun := H.continuous.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd))
        map_zero_left := fun t => hH0 (q t)
        map_one_left := fun t => hH1 (q t)
        prop' := fun s t ht => by
          rcases ht with rfl | rfl
          · simpa [q.source] using hHx s
          · simpa [q.target] using hHx s }
  exact hhom.symm

-- Contraction to a point implies IsSimplyConnected
lemma isSimplyConnected_of_contraction (x₀ : X) (H : C(I × X, X))
    (hH0 : ∀ y : X, H (0, y) = y)
    (hH1 : ∀ y : X, H (1, y) = x₀) :
    IsSimplyConnected X := by
  intro x p
  let α : Path x x₀ :=
    { toFun := fun s => H (s, x)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := hH0 x
      target' := hH1 x }
  have hfree : (p.trans α).Homotopic (α.trans (Path.refl x₀)) := by
    let F : C(I × I, X) :=
      { toFun := fun st => H (st.1, p st.2)
        continuous_toFun := H.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd)) }
    let sCoord (u t : I) : I :=
      if ht : (t : ℝ) ≤ 1 / 2 then
        ⟨2 * (t : ℝ) * (u : ℝ), by
          constructor
          · exact mul_nonneg (mul_nonneg zero_le_two t.2.1) u.2.1
          · have hu := u.2.2; nlinarith [t.2.1]⟩
      else
        ⟨(u : ℝ) + (2 * (t : ℝ) - 1) * (1 - (u : ℝ)), by
          constructor
          · have := u.2.1; have := u.2.2; have := t.2.2; nlinarith
          · have := u.2.1; have := u.2.2; have := t.2.2; nlinarith⟩
    let tCoord (u t : I) : I :=
      if ht : (t : ℝ) ≤ 1 / 2 then
        ⟨2 * (t : ℝ) * (1 - (u : ℝ)), by
          constructor
          · have := u.2.2; have := t.2.1; nlinarith
          · have := u.2.1; have := u.2.2; have := t.2.1; nlinarith⟩
      else
        ⟨(1 - (u : ℝ)) + (2 * (t : ℝ) - 1) * (u : ℝ), by
          constructor
          · have := u.2.1; have := u.2.2; have := t.2.2; nlinarith
          · have := u.2.1; have := u.2.2; have := t.2.2; nlinarith⟩
    have hs_cont : Continuous (fun ut : I × I => sCoord ut.1 ut.2) := by
      refine continuous_induced_rng.mpr ?_
      change Continuous (fun ut : I × I => (sCoord ut.1 ut.2 : ℝ))
      have hval : (fun ut : I × I => (sCoord ut.1 ut.2 : ℝ)) =
          fun ut => if (ut.2 : ℝ) ≤ 1 / 2 then 2 * (ut.2 : ℝ) * (ut.1 : ℝ)
            else (ut.1 : ℝ) + (2 * (ut.2 : ℝ) - 1) * (1 - (ut.1 : ℝ)) := by
        ext ut; dsimp [sCoord]; split_ifs <;> rfl
      rw [hval]
      have h1 : Continuous (fun ut : I × I => 2 * (ut.2 : ℝ) * (ut.1 : ℝ)) := by continuity
      have h2 : Continuous (fun ut : I × I => (ut.1 : ℝ) + (2 * (ut.2 : ℝ) - 1) * (1 - (ut.1 : ℝ))) := by continuity
      refine continuousOn_univ.mp (ContinuousOn.if ?_ h1.continuousOn h2.continuousOn)
      intro ut hfr
      have hhalf : (ut.2 : ℝ) = 1 / 2 :=
        frontier_le_subset_eq (continuous_subtype_val.comp continuous_snd) continuous_const hfr.2
      simp [hhalf]
    have ht_cont : Continuous (fun ut : I × I => tCoord ut.1 ut.2) := by
      refine continuous_induced_rng.mpr ?_
      change Continuous (fun ut : I × I => (tCoord ut.1 ut.2 : ℝ))
      have hval : (fun ut : I × I => (tCoord ut.1 ut.2 : ℝ)) =
          fun ut => if (ut.2 : ℝ) ≤ 1 / 2 then 2 * (ut.2 : ℝ) * (1 - (ut.1 : ℝ))
            else (1 - (ut.1 : ℝ)) + (2 * (ut.2 : ℝ) - 1) * (ut.1 : ℝ) := by
        ext ut; dsimp [tCoord]; split_ifs <;> rfl
      rw [hval]
      have h1 : Continuous (fun ut : I × I => 2 * (ut.2 : ℝ) * (1 - (ut.1 : ℝ))) := by continuity
      have h2 : Continuous (fun ut : I × I => (1 - (ut.1 : ℝ)) + (2 * (ut.2 : ℝ) - 1) * (ut.1 : ℝ)) := by continuity
      refine continuousOn_univ.mp (ContinuousOn.if ?_ h1.continuousOn h2.continuousOn)
      intro ut hfr
      have hhalf : (ut.2 : ℝ) = 1 / 2 :=
        frontier_le_subset_eq (continuous_subtype_val.comp continuous_snd) continuous_const hfr.2
      simp [hhalf]
    have hs0 : ∀ u : I, sCoord u 0 = 0 := fun u => by
      apply Subtype.ext; dsimp [sCoord]
      rw [dif_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]; simp
    have ht0 : ∀ u : I, tCoord u 0 = 0 := fun u => by
      apply Subtype.ext; dsimp [tCoord]
      rw [dif_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]; simp
    have hs1 : ∀ u : I, sCoord u 1 = 1 := fun u => by
      apply Subtype.ext; dsimp [sCoord]
      rw [dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]; dsimp; ring
    refine Nonempty.intro
      { toFun := fun ut => F (sCoord ut.1 ut.2, tCoord ut.1 ut.2)
        continuous_toFun := F.continuous.comp (hs_cont.prodMk ht_cont)
        map_zero_left := fun t => by
          dsimp [F]
          rw [Path.trans_apply]
          by_cases ht : (t : ℝ) ≤ 1 / 2
          · rw [dif_pos ht]
            have hs : sCoord 0 t = 0 := by
              apply Subtype.ext; dsimp [sCoord]; rw [dif_pos ht]; simp
            have htt : tCoord 0 t = ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ := by
              apply Subtype.ext; dsimp [tCoord]; rw [dif_pos ht]; simp
            rw [hs, htt, hH0]
          · rw [dif_neg ht]
            have hs : sCoord 0 t = ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩ := by
              apply Subtype.ext; dsimp [sCoord]; rw [dif_neg ht]; simp
            have htt : tCoord 0 t = 1 := by
              apply Subtype.ext; dsimp [tCoord]; rw [dif_neg ht]; simp
            rw [hs, htt, p.target]; rfl
        map_one_left := fun t => by
          dsimp [F]
          rw [Path.trans_apply]
          by_cases ht : (t : ℝ) ≤ 1 / 2
          · rw [dif_pos ht]
            have hs : sCoord 1 t = ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ := by
              apply Subtype.ext; dsimp [sCoord]; rw [dif_pos ht]; simp
            have htt : tCoord 1 t = 0 := by
              apply Subtype.ext; dsimp [tCoord]; rw [dif_pos ht]; simp
            rw [hs, htt, p.source]; rfl
          · rw [dif_neg ht]
            have hs : sCoord 1 t = 1 := by
              apply Subtype.ext; dsimp [sCoord]; rw [dif_neg ht]; simp
            rw [hs, hH1]; rfl
        prop' := fun u t ht => by
          rcases ht with rfl | rfl
          · dsimp [F]; rw [hs0 u, ht0 u, hH0, p.source, (p.trans α).source]
          · dsimp [F]; rw [hs1 u, hH1, (p.trans α).target] }
  have h1 : p.Homotopic ((p.trans α).trans α.symm) :=
    ((Path.Homotopic.trans_refl p).symm.trans
      (Path.Homotopic.hcomp (Path.Homotopic.refl p) (Path.Homotopic.trans_symm α).symm)).trans
      (Path.Homotopic.trans_assoc p α α.symm).symm
  have h2 : ((p.trans α).trans α.symm).Homotopic ((α.trans (Path.refl x₀)).trans α.symm) :=
    Path.Homotopic.hcomp hfree (Path.Homotopic.refl α.symm)
  have h3 : ((α.trans (Path.refl x₀)).trans α.symm).Homotopic (Path.refl x) :=
    (Path.Homotopic.hcomp (Path.Homotopic.trans_refl α) (Path.Homotopic.refl α.symm)).trans
      (Path.Homotopic.trans_symm α)
  exact h1.trans (h2.trans h3)

-- Reparametrization homotopy for paths
lemma homotopic_reparam {x y : X} (p : Path x y) (φ : C(I, I))
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    (⟨⟨fun t => p (φ t), p.continuous.comp φ.continuous⟩,
      by simp [h0, p.source], by simp [h1, p.target]⟩ : Path x y).Homotopic p := by
  let lin (s t : I) : I :=
    ⟨(1 - (s : ℝ)) * (φ t : ℝ) + (s : ℝ) * (t : ℝ), by
      have hs0 := s.2.1; have hs1 := s.2.2
      have hφ0 := (φ t).2.1; have hφ1 := (φ t).2.2
      have ht0 := t.2.1; have ht1 := t.2.2
      constructor <;> nlinarith⟩
  have hlin_cont : Continuous (fun st : I × I => lin st.1 st.2) := by
    refine Continuous.subtype_mk ?_ _
    have hφ : Continuous (fun st : I × I => (φ st.2 : ℝ)) :=
      continuous_subtype_val.comp (φ.continuous.comp continuous_snd)
    have hs : Continuous (fun st : I × I => (st.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have ht : Continuous (fun st : I × I => (st.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub hs).mul hφ).add (hs.mul ht)
  have hlin0 : ∀ s : I, lin s 0 = 0 := fun s => by
    apply Subtype.ext; dsimp [lin]; simp [h0]
  have hlin1 : ∀ s : I, lin s 1 = 1 := fun s => by
    apply Subtype.ext; dsimp [lin]; simp [h1]
  refine Nonempty.intro
    { toFun := fun st => p (lin st.1 st.2)
      continuous_toFun := p.continuous.comp hlin_cont
      map_zero_left := fun t => by
        dsimp [lin]; congr 1; apply Subtype.ext; simp
      map_one_left := fun t => by
        dsimp [lin]; congr 1; apply Subtype.ext; simp
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · change p (lin s 0) = p (φ 0); rw [hlin0 s, h0]
        · change p (lin s 1) = p (φ 1); rw [hlin1 s, h1] }

-- Subpath of p on [a, b] ⊆ [0, 1]
noncomputable def subpath {x y : X} (p : Path x y) (a b : I) (_hab : a ≤ b) : Path (p a) (p b) :=
  let g : I → I := fun t => ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), by
    have ht0 := t.2.1; have ht1 := t.2.2
    have ha0 := a.2.1; have ha1 := a.2.2
    have hb0 := b.2.1; have hb1 := b.2.2
    constructor <;> nlinarith⟩
  have hg : Continuous g := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun t : I => (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ))
    continuity
  { toFun := fun t => p (g t)
    continuous_toFun := p.continuous.comp hg
    source' := by congr 1; apply Subtype.ext; simp [g]
    target' := by congr 1; apply Subtype.ext; simp [g] }

lemma subpath_mem_image {x y : X} (p : Path x y) (a b : I) (hab : a ≤ b) (t : I) :
    subpath p a b hab t ∈ p '' Set.Icc a b := by
  refine ⟨⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), _⟩, ?_, rfl⟩
  have ht0 := t.2.1; have ht1 := t.2.2
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  constructor
  · change (a : ℝ) ≤ _; nlinarith
  · change _ ≤ (b : ℝ); nlinarith

lemma subpath_trans_homotopic {x y : X} (p : Path x y) (a b c : I)
    (hab : a ≤ b) (hbc : b ≤ c) :
    ((subpath p a b hab).trans (subpath p b c hbc)).Homotopic
      (subpath p a c (le_trans hab hbc)) := by
  by_cases hac : a = c
  · have hab' : a = b := le_antisymm hab (hac ▸ hbc)
    subst hac; subst hab'
    have hconst : ∀ q : Path (p a) (p a), (∀ t, q t = p a) → q.Homotopic (Path.refl (p a)) := by
      intro q hq
      have : q = Path.refl (p a) := by ext t; exact hq t
      rw [this]
    have h1 : (subpath p a a le_rfl).Homotopic (Path.refl (p a)) :=
      hconst _ fun t => by dsimp [subpath]; congr 1; apply Subtype.ext; dsimp; ring
    exact ((Path.Homotopic.hcomp h1 h1).trans (Path.Homotopic.refl_trans _)).trans h1.symm
  · have hac_lt : (a : ℝ) < (c : ℝ) := lt_of_le_of_ne (le_trans hab hbc) (fun h => hac (Subtype.ext h))
    have hden : 0 < (c : ℝ) - (a : ℝ) := sub_pos.mpr hac_lt
    let ratio : ℝ := ((b : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ))
    have hrat0 : 0 ≤ ratio := div_nonneg (sub_nonneg.mpr hab) (le_of_lt hden)
    have hrat1 : ratio ≤ 1 := (div_le_one hden).mpr (by linarith [show (b : ℝ) ≤ (c : ℝ) from hbc])
    let φFun : I → I := fun t =>
      if ht : (t : ℝ) ≤ 1 / 2 then
        ⟨2 * (t : ℝ) * ratio, by constructor <;> nlinarith [t.2.1]⟩
      else
        ⟨ratio + (2 * (t : ℝ) - 1) * (1 - ratio), by constructor <;> nlinarith [t.2.2]⟩
    have hφ_cont : Continuous φFun := by
      refine continuous_induced_rng.mpr ?_
      change Continuous (fun t : I => (φFun t : ℝ))
      have hval : (fun t : I => (φFun t : ℝ)) =
          fun t : I => if (t : ℝ) ≤ 1 / 2 then 2 * (t : ℝ) * ratio
            else ratio + (2 * (t : ℝ) - 1) * (1 - ratio) := by
        ext t; dsimp [φFun]; split_ifs <;> rfl
      rw [hval]
      have h1 : Continuous (fun t : I => 2 * (t : ℝ) * ratio) := by continuity
      have h2 : Continuous (fun t : I => ratio + (2 * (t : ℝ) - 1) * (1 - ratio)) := by continuity
      refine continuousOn_univ.mp (ContinuousOn.if ?_ h1.continuousOn h2.continuousOn)
      intro t hfr
      have hhalf : (t : ℝ) = 1 / 2 :=
        frontier_le_subset_eq continuous_subtype_val continuous_const hfr.2
      simp [hhalf]
    let φ : C(I, I) := ⟨φFun, hφ_cont⟩
    have hφ0 : φ 0 = 0 := by apply Subtype.ext; simp [φ, φFun]
    have hφ1 : φ 1 = 1 := by
      apply Subtype.ext
      dsimp [φ, φFun]
      rw [dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]; dsimp; ring
    have hre := homotopic_reparam (subpath p a c (le_trans hab hbc)) φ hφ0 hφ1
    have heq : ((subpath p a b hab).trans (subpath p b c hbc)) =
        ⟨⟨fun t => subpath p a c (le_trans hab hbc) (φ t),
          (subpath p a c (le_trans hab hbc)).continuous.comp φ.continuous⟩,
          by simp [hφ0, Path.source], by simp [hφ1, Path.target]⟩ := by
      ext t
      rw [Path.trans_apply]
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [dif_pos ht]
        change p ⟨(1 - 2 * (t : ℝ)) * (a : ℝ) + 2 * (t : ℝ) * (b : ℝ), _⟩ =
          p ⟨(1 - (φFun t : ℝ)) * (a : ℝ) + (φFun t : ℝ) * (c : ℝ), _⟩
        have hφt : (φFun t : ℝ) = 2 * (t : ℝ) * ratio := by dsimp [φFun]; rw [dif_pos ht]
        congr 1; apply Subtype.ext; dsimp only; rw [hφt]; dsimp [ratio]
        have hne : (c : ℝ) - (a : ℝ) ≠ 0 := ne_of_gt hden
        field_simp; ring
      · rw [dif_neg ht]
        change p ⟨(1 - (2 * (t : ℝ) - 1)) * (b : ℝ) + (2 * (t : ℝ) - 1) * (c : ℝ), _⟩ =
          p ⟨(1 - (φFun t : ℝ)) * (a : ℝ) + (φFun t : ℝ) * (c : ℝ), _⟩
        have hφt : (φFun t : ℝ) = ratio + (2 * (t : ℝ) - 1) * (1 - ratio) := by
          dsimp [φFun]; rw [dif_neg ht]
        congr 1; apply Subtype.ext; dsimp only; rw [hφt]; dsimp [ratio]
        have hne : (c : ℝ) - (a : ℝ) ≠ 0 := ne_of_gt hden
        field_simp; ring
    rw [heq]
    exact hre

-- Path lifted into a subspace S ⊆ X
def liftPath {S : Set X} {x y : X} (p : Path x y)
    (hp : ∀ t, p t ∈ S) : Path (⟨x, p.source ▸ hp 0⟩ : S) ⟨y, p.target ▸ hp 1⟩ where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk hp
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

lemma liftPath_map {S : Set X} {x y : X} (p : Path x y) (hp : ∀ t, p t ∈ S) :
    (liftPath p hp).map continuous_subtype_val = p := by
  ext t; rfl

-- Uniform grid points 0 = t_0 ≤ t_1 ≤ ... ≤ t_N = 1
noncomputable def gridPt (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) : I :=
  ⟨(k : ℝ) / (N : ℝ), by
    constructor
    · positivity
    · rw [div_le_one (Nat.cast_pos.mpr hN)]; exact_mod_cast hk⟩

lemma gridPt_le {N : ℕ} (hN : 0 < N) {j k : ℕ} (hj : j ≤ k) (hk : k ≤ N) :
    gridPt N hN j (le_trans hj hk) ≤ gridPt N hN k hk := by
  change (j : ℝ) / (N : ℝ) ≤ (k : ℝ) / (N : ℝ)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hj) (by positivity)

-- Lebesgue number gives uniform partition N ≥ 1 for any 2-set open cover of I
lemma exists_uniform_cover {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = Set.univ) {x y : X} (p : Path x y) :
    ∃ (N : ℕ) (hN : 0 < N), ∀ k : Fin N,
      let a := gridPt N hN k.1 (le_of_lt k.2)
      let b := gridPt N hN (k.1 + 1) k.2
      (∀ t ∈ Set.Icc a b, p t ∈ U) ∨ (∀ t ∈ Set.Icc a b, p t ∈ V) := by
  let c : Bool → Set I := fun b => if b then p ⁻¹' U else p ⁻¹' V
  have hopen : ∀ b : Bool, IsOpen (c b) := fun b => by
    cases b
    · exact hV.preimage p.continuous
    · exact hU.preimage p.continuous
  have hsub : (Set.univ : Set I) ⊆ ⋃ b : Bool, c b := by
    intro t _
    have ht : p t ∈ U ∪ V := by rw [hcov]; trivial
    rcases ht with hu | hv
    · exact Set.mem_iUnion.mpr ⟨true, hu⟩
    · exact Set.mem_iUnion.mpr ⟨false, hv⟩
  rcases lebesgue_number_lemma_of_metric isCompact_univ hopen hsub with ⟨δ, hδ, hleb⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have : N = 0 := by omega
    subst this; simp at hN; linarith [div_pos zero_lt_one hδ]
  refine ⟨N, hNpos, fun k => ?_⟩
  let a := gridPt N hNpos k.1 (le_of_lt k.2)
  let b := gridPt N hNpos (k.1 + 1) k.2
  rcases hleb a (Set.mem_univ _) with ⟨flag, hball⟩
  have hIcc_sub : Set.Icc a b ⊆ Metric.ball a δ := by
    intro t ⟨hta, htb⟩
    have hta' : (a : ℝ) ≤ (t : ℝ) := hta
    have htb' : (t : ℝ) ≤ (b : ℝ) := htb
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hta')]
    have hdiff : (b : ℝ) - (a : ℝ) = 1 / (N : ℝ) := by
      dsimp [a, b, gridPt]; push_cast; field_simp; ring
    have hlt : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
      rw [div_lt_iff₀ hδ] at hN
      linarith
    linarith
  cases flag
  · right; intro t ht; exact hball (hIcc_sub ht)
  · left; intro t ht; exact hball (hIcc_sub ht)

-- Reusable path homotopy helpers for union arguments
lemma homotopic_bridge {x y : X} (q : Path x y) (c d : Path y x) :
    (q.trans d).Homotopic ((q.trans c).trans (c.symm.trans d)) :=
  ((Path.Homotopic.hcomp (Path.Homotopic.trans_refl q).symm (Path.Homotopic.refl d)).trans
    (Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl q) (Path.Homotopic.trans_symm c).symm)
      (Path.Homotopic.refl d))).trans
    ((Path.Homotopic.hcomp (Path.Homotopic.trans_assoc q c c.symm).symm (Path.Homotopic.refl d)).trans
      (Path.Homotopic.trans_assoc (q.trans c) c.symm d))

lemma homotopic_cancel_seg {x y z : X} (qk : Path x y) (qk1 : Path x z)
    (seg : Path y z) (hqk1 : (qk.trans seg).Homotopic qk1) (c : Path y x) :
    (qk1.trans (seg.symm.trans c)).Homotopic (qk.trans c) :=
  (Path.Homotopic.hcomp hqk1.symm (Path.Homotopic.refl _)).trans
    ((Path.Homotopic.trans_assoc qk seg (seg.symm.trans c)).trans
      (Path.Homotopic.hcomp (Path.Homotopic.refl qk)
        ((Path.Homotopic.trans_assoc seg seg.symm c).symm.trans
          ((Path.Homotopic.hcomp (Path.Homotopic.trans_symm seg) (Path.Homotopic.refl c)).trans
            (Path.Homotopic.refl_trans c)))))

lemma loopClass_symm_trans {x y : X} (α : Path x y) (β : Path y x) :
    loopClass (β.symm.trans α.symm) = (loopClass (α.trans β))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← loopClass_trans]
  have h1 : ((α.trans β).trans (β.symm.trans α.symm)).Homotopic (Path.refl x) :=
    (Path.Homotopic.trans_assoc α β (β.symm.trans α.symm)).trans
      ((Path.Homotopic.hcomp (Path.Homotopic.refl α)
        ((Path.Homotopic.trans_assoc β β.symm α.symm).symm.trans
          ((Path.Homotopic.hcomp (Path.Homotopic.trans_symm β) (Path.Homotopic.refl α.symm)).trans
            (Path.Homotopic.refl_trans α.symm)))).trans
        (Path.Homotopic.trans_symm α))
  exact (loopClass_eq_of_homotopic h1).trans (loopClass_refl x)

lemma homotopic_cast {x y x' y' : X} {p q : Path x y} (h : p.Homotopic q)
    (hx : x' = x) (hy : y' = y) :
    (p.cast hx hy).Homotopic (q.cast hx hy) := by
  subst hx; subst hy; exact h

lemma path_cast_trans {x y z x' : X} (p : Path x y) (q : Path y z) (hx : x' = x) :
    (p.cast hx rfl).trans q = (p.trans q).cast hx rfl := by
  subst hx; rfl

-- 1-Component Open Union Generator Lemma
theorem pi1_union_one_comp {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = Set.univ)
    {x₀ : X} (hxU : x₀ ∈ U) (hxV : x₀ ∈ V)
    (hUV_conn : IsPathConnected (U ∩ V))
    (H : Subgroup (FundamentalGroup X x₀))
    (hH_U : ∀ g : FundamentalGroup U ⟨x₀, hxU⟩,
      pi1Map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hxU⟩ g ∈ H)
    (hH_V : ∀ g : FundamentalGroup V ⟨x₀, hxV⟩,
      pi1Map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hxV⟩ g ∈ H) :
    H = ⊤ := by
  ext g
  simp only [Subgroup.mem_top, iff_true]
  rcases exists_path_loopClass g with ⟨p, rfl⟩
  rcases exists_uniform_cover hU hV hcov p with ⟨N, hN, hseg⟩
  have hconn : ∀ z ∈ U ∩ V, ∃ α : Path x₀ z, ∀ t, α t ∈ U ∩ V := fun z hz =>
    hUV_conn.joinedIn x₀ ⟨hxU, hxV⟩ z hz
  have hloop_in_U : ∀ c : Path x₀ x₀, (∀ t, c t ∈ U) → loopClass c ∈ H := by
    intro c hc
    have h1 := hH_U (loopClass (liftPath c hc))
    rw [pi1Map_loopClass, liftPath_map] at h1
    exact h1
  have hloop_in_V : ∀ c : Path x₀ x₀, (∀ t, c t ∈ V) → loopClass c ∈ H := by
    intro c hc
    have h1 := hH_V (loopClass (liftPath c hc))
    rw [pi1Map_loopClass, liftPath_map] at h1
    exact h1
  have hind : ∀ (k : ℕ) (hk : k ≤ N),
      let tk := gridPt N hN k hk
      let qk : Path x₀ (p tk) := (subpath p 0 tk tk.2.1).cast p.source.symm rfl
      (∃ c : Path (p tk) x₀, (∀ t, c t ∈ U) ∧ loopClass (qk.trans c) ∈ H) ∨
      (∃ c : Path (p tk) x₀, (∀ t, c t ∈ V) ∧ loopClass (qk.trans c) ∈ H) := by
    intro k
    induction k with
    | zero =>
      intro hk
      left
      have h0 : gridPt N hN 0 hk = 0 := by apply Subtype.ext; simp [gridPt]
      refine ⟨(Path.refl x₀).cast (by rw [h0, p.source]) rfl, fun t => by simp [hxU], ?_⟩
      have heq : ((subpath p 0 (gridPt N hN 0 hk) (gridPt N hN 0 hk).2.1).cast p.source.symm rfl).trans
          ((Path.refl x₀).cast (by rw [h0, p.source]) rfl) = Path.refl x₀ := by
        ext t
        rw [Path.trans_apply]
        split_ifs with h
        · dsimp [subpath, Path.cast]
          exact (congrArg p (Subtype.ext (by dsimp only; rw [h0]; simp))).trans p.source
        · rfl
      rw [heq, loopClass_refl]
      exact H.one_mem
    | succ k ih =>
      intro hk
      have hk0 : k ≤ N := by omega
      let tk := gridPt N hN k hk0
      let tk1 := gridPt N hN (k + 1) hk
      let qk : Path x₀ (p tk) := (subpath p 0 tk tk.2.1).cast p.source.symm rfl
      let qk1 : Path x₀ (p tk1) := (subpath p 0 tk1 tk1.2.1).cast p.source.symm rfl
      let seg : Path (p tk) (p tk1) := subpath p tk tk1 (gridPt_le hN (Nat.le_succ k) hk)
      have hqk1_hom : (qk.trans seg).Homotopic qk1 := by
        dsimp only [qk, qk1, seg]
        rw [path_cast_trans]
        exact homotopic_cast (subpath_trans_homotopic p 0 tk tk1 tk.2.1
          (gridPt_le hN (Nat.le_succ k) hk)) p.source.symm rfl
      have hseg_cov : (∀ t, seg t ∈ U) ∨ (∀ t, seg t ∈ V) := by
        rcases hseg ⟨k, by omega⟩ with hU' | hV'
        · left; intro t
          rcases subpath_mem_image p tk tk1 (gridPt_le hN (Nat.le_succ k) hk) t with ⟨s, hs, hse⟩
          exact hse ▸ hU' s hs
        · right; intro t
          rcases subpath_mem_image p tk tk1 (gridPt_le hN (Nat.le_succ k) hk) t with ⟨s, hs, hse⟩
          exact hse ▸ hV' s hs
      have hcancel : ∀ (c : Path (p tk) x₀),
          loopClass (qk1.trans (seg.symm.trans c)) = loopClass (qk.trans c) := fun c =>
        loopClass_eq_of_homotopic (homotopic_cancel_seg qk qk1 seg hqk1_hom c)
      rcases ih hk0 with ⟨c, hcU, hqU⟩ | ⟨c, hcV, hqV⟩
      · rcases hseg_cov with hsegU | hsegV
        · left
          refine ⟨seg.symm.trans c, path_trans_mem (path_symm_mem hsegU) hcU, ?_⟩
          rw [hcancel c]; exact hqU
        · right
          have hmemUV : p tk ∈ U ∩ V := ⟨c.source ▸ hcU 0, seg.source ▸ hsegV 0⟩
          rcases hconn (p tk) hmemUV with ⟨α, hα⟩
          refine ⟨seg.symm.trans α.symm,
            path_trans_mem (path_symm_mem hsegV) (path_symm_mem fun t => (hα t).2), ?_⟩
          rw [hcancel α.symm, loopClass_eq_of_homotopic (homotopic_bridge qk c α.symm), loopClass_trans]
          refine H.mul_mem ?_ hqU
          exact hloop_in_U _ (path_trans_mem (path_symm_mem hcU) (path_symm_mem fun t => (hα t).1))
      · rcases hseg_cov with hsegU | hsegV
        · left
          have hmemUV : p tk ∈ U ∩ V := ⟨seg.source ▸ hsegU 0, c.source ▸ hcV 0⟩
          rcases hconn (p tk) hmemUV with ⟨α, hα⟩
          refine ⟨seg.symm.trans α.symm,
            path_trans_mem (path_symm_mem hsegU) (path_symm_mem fun t => (hα t).1), ?_⟩
          rw [hcancel α.symm, loopClass_eq_of_homotopic (homotopic_bridge qk c α.symm), loopClass_trans]
          refine H.mul_mem ?_ hqV
          exact hloop_in_V _ (path_trans_mem (path_symm_mem hcV) (path_symm_mem fun t => (hα t).2))
        · right
          refine ⟨seg.symm.trans c, path_trans_mem (path_symm_mem hsegV) hcV, ?_⟩
          rw [hcancel c]; exact hqV
  have hN1 : gridPt N hN N le_rfl = 1 := by
    apply Subtype.ext; dsimp [gridPt]; exact div_self (ne_of_gt (Nat.cast_pos.mpr hN))
  have hfinish : ∀ c : Path (p (gridPt N hN N le_rfl)) x₀,
      loopClass (((subpath p 0 (gridPt N hN N le_rfl) (gridPt N hN N le_rfl).2.1).cast p.source.symm rfl).trans c) ∈ H →
      loopClass (c.cast (by rw [hN1, p.target]) rfl) ∈ H →
      loopClass p ∈ H := by
    intro c hpc hcH
    let c' : Path x₀ x₀ := c.cast (by rw [hN1, p.target]) rfl
    have hsub_eq : (subpath p 0 (gridPt N hN N le_rfl) (gridPt N hN N le_rfl).2.1).cast p.source.symm rfl =
        p.cast rfl (by rw [hN1, p.target]) := by
      ext t; dsimp [subpath, Path.cast]; congr 1; apply Subtype.ext
      dsimp [gridPt]; rw [div_self (ne_of_gt (Nat.cast_pos.mpr hN))]; ring
    have heq : ((subpath p 0 (gridPt N hN N le_rfl) (gridPt N hN N le_rfl).2.1).cast p.source.symm rfl).trans c =
        p.trans c' := by
      rw [hsub_eq]; ext t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs <;> rfl
    rw [heq, loopClass_trans] at hpc
    have hcH' : loopClass c' ∈ H := hcH
    have hmul := H.mul_mem (H.inv_mem hcH') hpc
    rw [← mul_assoc, inv_mul_cancel, one_mul] at hmul
    exact hmul
  rcases hind N le_rfl with ⟨c, hcU, hpc⟩ | ⟨c, hcV, hpc⟩
  · exact hfinish c hpc (hloop_in_U _ hcU)
  · exact hfinish c hpc (hloop_in_V _ hcV)

-- 2-Component Open Union Generator Lemma (produces cyclic pi_1 generated by ONE explicit loop!)
theorem pi1_union_two_comp {W U₃ Cplus Cminus : Set X}
    (hW : IsOpen W) (hU₃ : IsOpen U₃) (hcov : W ∪ U₃ = Set.univ)
    (hW_sc : IsSimplyConnected W) (hU₃_sc : IsSimplyConnected U₃)
    (hinter : W ∩ U₃ ⊆ Cplus ∪ Cminus)
    (hCp_sub : Cplus ⊆ W ∩ U₃) (hCm_sub : Cminus ⊆ W ∩ U₃)
    (hCp_conn : IsPathConnected Cplus) (hCm_conn : IsPathConnected Cminus)
    {qplus qminus : X} (hqplus : qplus ∈ Cplus) (hqminus : qminus ∈ Cminus)
    (α : Path qplus qminus) (hα : ∀ t, α t ∈ U₃)
    (β : Path qminus qplus) (hβ : ∀ t, β t ∈ W) :
    Subgroup.closure ({loopClass (α.trans β)} : Set (FundamentalGroup X qplus)) = ⊤ := by
  let H := Subgroup.closure ({loopClass (α.trans β)} : Set (FundamentalGroup X qplus))
  have hℓ : loopClass (α.trans β) ∈ H := Subgroup.subset_closure (Set.mem_singleton _)
  have hnull_W : ∀ c : Path qplus qplus, (∀ t, c t ∈ W) → loopClass c = 1 := by
    intro c hc
    have h1 := hW_sc ⟨qplus, (hCp_sub hqplus).1⟩ (liftPath c hc)
    have h2 := h1.map ⟨Subtype.val, continuous_subtype_val⟩
    rw [liftPath_map, path_map_refl] at h2
    exact (loopClass_eq_of_homotopic h2).trans (loopClass_refl _)
  have hnull_U₃ : ∀ c : Path qplus qplus, (∀ t, c t ∈ U₃) → loopClass c = 1 := by
    intro c hc
    have h1 := hU₃_sc ⟨qplus, (hCp_sub hqplus).2⟩ (liftPath c hc)
    have h2 := h1.map ⟨Subtype.val, continuous_subtype_val⟩
    rw [liftPath_map, path_map_refl] at h2
    exact (loopClass_eq_of_homotopic h2).trans (loopClass_refl _)
  ext g
  simp only [Subgroup.mem_top, iff_true]
  rcases exists_path_loopClass g with ⟨p, rfl⟩
  rcases exists_uniform_cover hW hU₃ hcov p with ⟨N, hN, hseg⟩
  have hind : ∀ (k : ℕ) (hk : k ≤ N),
      let tk := gridPt N hN k hk
      let qk : Path qplus (p tk) := (subpath p 0 tk tk.2.1).cast p.source.symm rfl
      (∃ c : Path (p tk) qplus, (∀ t, c t ∈ W) ∧ loopClass (qk.trans c) ∈ H) ∨
      (∃ c : Path (p tk) qplus, (∀ t, c t ∈ U₃) ∧ loopClass (qk.trans c) ∈ H) := by
    intro k
    induction k with
    | zero =>
      intro hk
      left
      have h0 : gridPt N hN 0 hk = 0 := by apply Subtype.ext; simp [gridPt]
      refine ⟨(Path.refl qplus).cast (by rw [h0, p.source]) rfl,
        fun t => by simp [(hCp_sub hqplus).1], ?_⟩
      have heq : ((subpath p 0 (gridPt N hN 0 hk) (gridPt N hN 0 hk).2.1).cast p.source.symm rfl).trans
          ((Path.refl qplus).cast (by rw [h0, p.source]) rfl) = Path.refl qplus := by
        ext t
        rw [Path.trans_apply]
        split_ifs with h
        · dsimp [subpath, Path.cast]
          exact (congrArg p (Subtype.ext (by dsimp only; rw [h0]; simp))).trans p.source
        · rfl
      rw [heq, loopClass_refl]
      exact H.one_mem
    | succ k ih =>
      intro hk
      have hk0 : k ≤ N := by omega
      let tk := gridPt N hN k hk0
      let tk1 := gridPt N hN (k + 1) hk
      let qk : Path qplus (p tk) := (subpath p 0 tk tk.2.1).cast p.source.symm rfl
      let qk1 : Path qplus (p tk1) := (subpath p 0 tk1 tk1.2.1).cast p.source.symm rfl
      let seg : Path (p tk) (p tk1) := subpath p tk tk1 (gridPt_le hN (Nat.le_succ k) hk)
      have hqk1_hom : (qk.trans seg).Homotopic qk1 := by
        dsimp only [qk, qk1, seg]
        rw [path_cast_trans]
        exact homotopic_cast (subpath_trans_homotopic p 0 tk tk1 tk.2.1
          (gridPt_le hN (Nat.le_succ k) hk)) p.source.symm rfl
      have hseg_cov : (∀ t, seg t ∈ W) ∨ (∀ t, seg t ∈ U₃) := by
        rcases hseg ⟨k, by omega⟩ with hW' | hU'
        · left; intro t
          rcases subpath_mem_image p tk tk1 (gridPt_le hN (Nat.le_succ k) hk) t with ⟨s, hs, hse⟩
          exact hse ▸ hW' s hs
        · right; intro t
          rcases subpath_mem_image p tk tk1 (gridPt_le hN (Nat.le_succ k) hk) t with ⟨s, hs, hse⟩
          exact hse ▸ hU' s hs
      have hcancel : ∀ (c : Path (p tk) qplus),
          loopClass (qk1.trans (seg.symm.trans c)) = loopClass (qk.trans c) := fun c =>
        loopClass_eq_of_homotopic (homotopic_cancel_seg qk qk1 seg hqk1_hom c)
      rcases ih hk0 with ⟨c, hcW, hqW⟩ | ⟨c, hcU, hqU⟩
      · rcases hseg_cov with hsegW | hsegU
        · left
          refine ⟨seg.symm.trans c, path_trans_mem (path_symm_mem hsegW) hcW, ?_⟩
          rw [hcancel c]; exact hqW
        · right
          have hmem : p tk ∈ W ∩ U₃ := ⟨c.source ▸ hcW 0, seg.source ▸ hsegU 0⟩
          rcases hinter hmem with hCp | hCm
          · rcases hCp_conn.joinedIn qplus hqplus (p tk) hCp with ⟨γz, hγz⟩
            refine ⟨seg.symm.trans γz.symm,
              path_trans_mem (path_symm_mem hsegU) (path_symm_mem fun t => (hCp_sub (hγz t)).2), ?_⟩
            rw [hcancel γz.symm, loopClass_eq_of_homotopic (homotopic_bridge qk c γz.symm), loopClass_trans]
            have h0 : loopClass (c.symm.trans γz.symm) = 1 :=
              hnull_W _ (path_trans_mem (path_symm_mem hcW) (path_symm_mem fun t => (hCp_sub (hγz t)).1))
            rw [h0, one_mul]; exact hqW
          · rcases hCm_conn.joinedIn qminus hqminus (p tk) hCm with ⟨γz, hγz⟩
            let d : Path (p tk) qplus := γz.symm.trans α.symm
            refine ⟨seg.symm.trans d,
              path_trans_mem (path_symm_mem hsegU)
                (path_trans_mem (path_symm_mem fun t => (hCm_sub (hγz t)).2) (path_symm_mem hα)), ?_⟩
            rw [hcancel d]
            have hd_hom : (c.symm.trans d).Homotopic
                ((c.symm.trans (γz.symm.trans β)).trans (β.symm.trans α.symm)) := by
              have h1 : (c.symm.trans (γz.symm.trans α.symm)).Homotopic
                  ((c.symm.trans γz.symm).trans ((β.trans β.symm).trans α.symm)) :=
                (Path.Homotopic.trans_assoc c.symm γz.symm α.symm).symm.trans
                  (Path.Homotopic.hcomp (Path.Homotopic.refl _)
                    ((Path.Homotopic.refl_trans α.symm).symm.trans
                      (Path.Homotopic.hcomp (Path.Homotopic.trans_symm β).symm (Path.Homotopic.refl α.symm))))
              have h2 : ((c.symm.trans γz.symm).trans ((β.trans β.symm).trans α.symm)).Homotopic
                  ((c.symm.trans (γz.symm.trans β)).trans (β.symm.trans α.symm)) :=
                (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_assoc β β.symm α.symm)).trans
                  ((Path.Homotopic.trans_assoc (c.symm.trans γz.symm) β (β.symm.trans α.symm)).symm.trans
                    (Path.Homotopic.hcomp (Path.Homotopic.trans_assoc c.symm γz.symm β)
                      (Path.Homotopic.refl _)))
              exact h1.trans h2
            rw [loopClass_eq_of_homotopic ((homotopic_bridge qk c d).trans
              (Path.Homotopic.hcomp (Path.Homotopic.refl _) hd_hom)),
              loopClass_trans, loopClass_trans, loopClass_symm_trans]
            have h0 : loopClass (c.symm.trans (γz.symm.trans β)) = 1 :=
              hnull_W _ (path_trans_mem (path_symm_mem hcW)
                (path_trans_mem (path_symm_mem fun t => (hCm_sub (hγz t)).1) hβ))
            rw [h0, mul_one]
            exact H.mul_mem (H.inv_mem hℓ) hqW
      · rcases hseg_cov with hsegW | hsegU
        · left
          have hmem : p tk ∈ W ∩ U₃ := ⟨seg.source ▸ hsegW 0, c.source ▸ hcU 0⟩
          rcases hinter hmem with hCp | hCm
          · rcases hCp_conn.joinedIn qplus hqplus (p tk) hCp with ⟨γz, hγz⟩
            refine ⟨seg.symm.trans γz.symm,
              path_trans_mem (path_symm_mem hsegW) (path_symm_mem fun t => (hCp_sub (hγz t)).1), ?_⟩
            rw [hcancel γz.symm, loopClass_eq_of_homotopic (homotopic_bridge qk c γz.symm), loopClass_trans]
            have h0 : loopClass (c.symm.trans γz.symm) = 1 :=
              hnull_U₃ _ (path_trans_mem (path_symm_mem hcU) (path_symm_mem fun t => (hCp_sub (hγz t)).2))
            rw [h0, one_mul]; exact hqU
          · rcases hCm_conn.joinedIn qminus hqminus (p tk) hCm with ⟨γz, hγz⟩
            let d : Path (p tk) qplus := γz.symm.trans β
            refine ⟨seg.symm.trans d,
              path_trans_mem (path_symm_mem hsegW)
                (path_trans_mem (path_symm_mem fun t => (hCm_sub (hγz t)).1) hβ), ?_⟩
            rw [hcancel d]
            have hd_hom : (c.symm.trans d).Homotopic
                ((c.symm.trans (γz.symm.trans α.symm)).trans (α.trans β)) := by
              have h1 : (c.symm.trans (γz.symm.trans β)).Homotopic
                  ((c.symm.trans γz.symm).trans ((α.symm.trans α).trans β)) :=
                (Path.Homotopic.trans_assoc c.symm γz.symm β).symm.trans
                  (Path.Homotopic.hcomp (Path.Homotopic.refl _)
                    ((Path.Homotopic.refl_trans β).symm.trans
                      (Path.Homotopic.hcomp (Path.Homotopic.symm_trans α).symm (Path.Homotopic.refl β))))
              have h2 : ((c.symm.trans γz.symm).trans ((α.symm.trans α).trans β)).Homotopic
                  ((c.symm.trans (γz.symm.trans α.symm)).trans (α.trans β)) :=
                (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_assoc α.symm α β)).trans
                  ((Path.Homotopic.trans_assoc (c.symm.trans γz.symm) α.symm (α.trans β)).symm.trans
                    (Path.Homotopic.hcomp (Path.Homotopic.trans_assoc c.symm γz.symm α.symm)
                      (Path.Homotopic.refl _)))
              exact h1.trans h2
            rw [loopClass_eq_of_homotopic ((homotopic_bridge qk c d).trans
              (Path.Homotopic.hcomp (Path.Homotopic.refl _) hd_hom)),
              loopClass_trans, loopClass_trans]
            have h0 : loopClass (c.symm.trans (γz.symm.trans α.symm)) = 1 :=
              hnull_U₃ _ (path_trans_mem (path_symm_mem hcU)
                (path_trans_mem (path_symm_mem fun t => (hCm_sub (hγz t)).2) (path_symm_mem hα)))
            rw [h0, mul_one]
            exact H.mul_mem hℓ hqU
        · right
          refine ⟨seg.symm.trans c, path_trans_mem (path_symm_mem hsegU) hcU, ?_⟩
          rw [hcancel c]; exact hqU
  have hN1 : gridPt N hN N le_rfl = 1 := by
    apply Subtype.ext; dsimp [gridPt]; exact div_self (ne_of_gt (Nat.cast_pos.mpr hN))
  have hfinish : ∀ c : Path (p (gridPt N hN N le_rfl)) qplus,
      loopClass (((subpath p 0 (gridPt N hN N le_rfl) (gridPt N hN N le_rfl).2.1).cast p.source.symm rfl).trans c) ∈ H →
      loopClass (c.cast (by rw [hN1, p.target]) rfl) = 1 →
      loopClass p ∈ H := by
    intro c hpc hc1
    let c' : Path qplus qplus := c.cast (by rw [hN1, p.target]) rfl
    have hsub_eq : (subpath p 0 (gridPt N hN N le_rfl) (gridPt N hN N le_rfl).2.1).cast p.source.symm rfl =
        p.cast rfl (by rw [hN1, p.target]) := by
      ext t; dsimp [subpath, Path.cast]; congr 1; apply Subtype.ext
      dsimp [gridPt]; rw [div_self (ne_of_gt (Nat.cast_pos.mpr hN))]; ring
    have heq : ((subpath p 0 (gridPt N hN N le_rfl) (gridPt N hN N le_rfl).2.1).cast p.source.symm rfl).trans c =
        p.trans c' := by
      rw [hsub_eq]; ext t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs <;> rfl
    rw [heq, loopClass_trans, hc1, one_mul] at hpc
    exact hpc
  rcases hind N le_rfl with ⟨c, hcW, hpc⟩ | ⟨c, hcU, hpc⟩
  · exact hfinish c hpc (hnull_W _ hcW)
  · exact hfinish c hpc (hnull_U₃ _ hcU)

-- Convenience wrapper for adding a 1-generator open set V to U when U ∩ V is path-connected
lemma hasFinGenBound_union_add_one {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = Set.univ)
    {x₀ : X} (hxU : x₀ ∈ U) (hxV : x₀ ∈ V)
    (hUV_conn : IsPathConnected (U ∩ V))
    {n : ℕ} (hUn : HasFinGenBound U ⟨x₀, hxU⟩ n)
    (hV1 : HasFinGenBound V ⟨x₀, hxV⟩ 1) :
    HasFinGenBound X x₀ (n + 1) := by
  classical
  rcases hUn with ⟨TU, hTUc, hTUg⟩
  rcases hV1 with ⟨TV, hTVc, hTVg⟩
  let ιU : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιV : C(V, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let T : Finset (FundamentalGroup X x₀) :=
    TU.image (pi1Map ιU ⟨x₀, hxU⟩) ∪ TV.image (pi1Map ιV ⟨x₀, hxV⟩)
  refine ⟨T, ?_, ?_⟩
  · calc
      T.card ≤ (TU.image (pi1Map ιU ⟨x₀, hxU⟩)).card + (TV.image (pi1Map ιV ⟨x₀, hxV⟩)).card :=
        Finset.card_union_le _ _
      _ ≤ TU.card + TV.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ n + 1 := add_le_add hTUc hTVc
  · apply pi1_union_one_comp hU hV hcov hxU hxV hUV_conn (Subgroup.closure (T : Set _))
    · intro g
      have hg : g ∈ Subgroup.closure (TU : Set _) := by rw [hTUg]; trivial
      have hmap : pi1Map ιU ⟨x₀, hxU⟩ g ∈ Subgroup.map (pi1Map ιU ⟨x₀, hxU⟩) (Subgroup.closure (TU : Set _)) :=
        Subgroup.mem_map_of_mem _ hg
      rw [MonoidHom.map_closure] at hmap
      refine Subgroup.closure_mono ?_ hmap
      intro y hy
      rcases hy with ⟨a, ha, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
    · intro g
      have hg : g ∈ Subgroup.closure (TV : Set _) := by rw [hTVg]; trivial
      have hmap : pi1Map ιV ⟨x₀, hxV⟩ g ∈ Subgroup.map (pi1Map ιV ⟨x₀, hxV⟩) (Subgroup.closure (TV : Set _)) :=
        Subgroup.mem_map_of_mem _ hg
      rw [MonoidHom.map_closure] at hmap
      refine Subgroup.closure_mono ?_ hmap
      intro y hy
      rcases hy with ⟨a, ha, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))

-- Convenience wrapper for adding V whose pi_1 generators ALREADY lie in U ∩ V (+0 new generators!)
lemma hasFinGenBound_union_add_zero {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = Set.univ)
    {x₀ : X} (hxU : x₀ ∈ U) (hxV : x₀ ∈ V)
    (hUV_conn : IsPathConnected (U ∩ V))
    {n : ℕ} (hUn : HasFinGenBound U ⟨x₀, hxU⟩ n)
    (hV_in_U : ∀ g : FundamentalGroup V ⟨x₀, hxV⟩,
      ∃ g' : FundamentalGroup U ⟨x₀, hxU⟩,
        pi1Map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hxV⟩ g =
          pi1Map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hxU⟩ g') :
    HasFinGenBound X x₀ n := by
  classical
  rcases hUn with ⟨TU, hTUc, hTUg⟩
  let ιU : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let T : Finset (FundamentalGroup X x₀) := TU.image (pi1Map ιU ⟨x₀, hxU⟩)
  refine ⟨T, le_trans Finset.card_image_le hTUc, ?_⟩
  have him_U : ∀ g : FundamentalGroup U ⟨x₀, hxU⟩,
      pi1Map ιU ⟨x₀, hxU⟩ g ∈ Subgroup.closure (T : Set (FundamentalGroup X x₀)) := by
    intro g
    have hg : g ∈ Subgroup.closure (TU : Set _) := by rw [hTUg]; trivial
    have hmap : pi1Map ιU ⟨x₀, hxU⟩ g ∈ Subgroup.map (pi1Map ιU ⟨x₀, hxU⟩) (Subgroup.closure (TU : Set _)) :=
      Subgroup.mem_map_of_mem _ hg
    rw [MonoidHom.map_closure] at hmap
    have hcoe : (pi1Map ιU ⟨x₀, hxU⟩) '' (TU : Set _) = (T : Set (FundamentalGroup X x₀)) := by
      dsimp [T]; rw [Finset.coe_image]
    rwa [hcoe] at hmap
  apply pi1_union_one_comp hU hV hcov hxU hxV hUV_conn (Subgroup.closure (T : Set (FundamentalGroup X x₀)))
  · intro g; exact him_U g
  · intro g
    rcases hV_in_U g with ⟨g', hg'⟩
    rw [hg']
    exact him_U g'

end BasicPi1

end Pi1Tools

section AmbientIsotopy

open scoped unitInterval

-- Smooth-enough Lipschitz radial cutoff: 1 for ρ ≤ R/3, 0 for ρ ≥ 2R/3, Lipschitz with constant 3/R
noncomputable def bumpCutoff (R ρ : ℝ) : ℝ :=
  max 0 (min 1 (2 - 3 * ρ / R))

lemma bumpCutoff_nonneg (R ρ : ℝ) : 0 ≤ bumpCutoff R ρ := le_max_left _ _

lemma bumpCutoff_le_one (R ρ : ℝ) : bumpCutoff R ρ ≤ 1 := by
  dsimp [bumpCutoff]
  exact max_le zero_le_one (min_le_left _ _)

lemma bumpCutoff_eq_one {R ρ : ℝ} (hR : 0 < R) (hρ : ρ ≤ R / 3) : bumpCutoff R ρ = 1 := by
  dsimp [bumpCutoff]
  have h1 : 1 ≤ 2 - 3 * ρ / R := by
    have h2 : 3 * ρ / R ≤ 1 := by
      rw [div_le_one hR]; linarith
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma bumpCutoff_eq_zero {R ρ : ℝ} (hR : 0 < R) (hρ : 2 * R / 3 ≤ ρ) : bumpCutoff R ρ = 0 := by
  dsimp [bumpCutoff]
  have h1 : 2 - 3 * ρ / R ≤ 0 := by
    have h2 : 2 ≤ 3 * ρ / R := by
      rw [le_div_iff₀ hR]; linarith
    linarith
  rw [min_eq_right (le_trans h1 zero_le_one), max_eq_left h1]

lemma bumpCutoff_continuous (R : ℝ) : Continuous (bumpCutoff R) := by
  unfold bumpCutoff
  exact continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_const.mul continuous_id).div_const R)))

lemma bumpCutoff_lipschitz {R : ℝ} (hR : 0 < R) (ρ₁ ρ₂ : ℝ) :
    |bumpCutoff R ρ₁ - bumpCutoff R ρ₂| ≤ (3 / R) * |ρ₁ - ρ₂| := by
  unfold bumpCutoff
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right ha, min_eq_right hb]
  calc
    |max 0 (min 1 (2 - 3 * ρ₁ / R)) - max 0 (min 1 (2 - 3 * ρ₂ / R))|
      ≤ |min 1 (2 - 3 * ρ₁ / R) - min 1 (2 - 3 * ρ₂ / R)| := hmax _ _
    _ ≤ |(2 - 3 * ρ₁ / R) - (2 - 3 * ρ₂ / R)| := hmin _ _
    _ = (3 / R) * |ρ₁ - ρ₂| := by
      have heq : (2 - 3 * ρ₁ / R) - (2 - 3 * ρ₂ / R) = -(3 / R) * (ρ₁ - ρ₂) := by ring
      rw [heq, abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) hR)]

-- Bump-translation map w ↦ w + bumpCutoff R ‖w‖ • v on ℂ
noncomputable def bumpFwd (R : ℝ) (v w : ℂ) : ℂ :=
  w + (bumpCutoff R ‖w‖ : ℂ) * v

lemma bumpFwd_lipschitz_pert {R : ℝ} (hR : 0 < R) {v : ℂ} (hv : ‖v‖ ≤ R / 4) (w₁ w₂ : ℂ) :
    ‖(bumpCutoff R ‖w₁‖ : ℂ) * v - (bumpCutoff R ‖w₂‖ : ℂ) * v‖ ≤ (3 / 4 : ℝ) * ‖w₁ - w₂‖ := by
  have hsub : (bumpCutoff R ‖w₁‖ : ℂ) * v - (bumpCutoff R ‖w₂‖ : ℂ) * v =
      ((bumpCutoff R ‖w₁‖ - bumpCutoff R ‖w₂‖ : ℝ) : ℂ) * v := by
    push_cast; ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := bumpCutoff_lipschitz hR ‖w₁‖ ‖w₂‖
  have h2 : |‖w₁‖ - ‖w₂‖| ≤ ‖w₁ - w₂‖ := abs_norm_sub_norm_le w₁ w₂
  have h3 : (3 / R) * ‖v‖ ≤ 3 / 4 := by
    have : (3 / R) * ‖v‖ ≤ (3 / R) * (R / 4) := mul_le_mul_of_nonneg_left hv (by positivity)
    have h4 : (3 / R) * (R / 4) = 3 / 4 := by field_simp
    linarith
  calc
    |bumpCutoff R ‖w₁‖ - bumpCutoff R ‖w₂‖| * ‖v‖
      ≤ ((3 / R) * |‖w₁‖ - ‖w₂‖|) * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
    _ ≤ ((3 / R) * ‖w₁ - w₂‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (norm_nonneg v)
    _ = ((3 / R) * ‖v‖) * ‖w₁ - w₂‖ := by ring
    _ ≤ (3 / 4 : ℝ) * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)

lemma bumpFwd_contracting {R : ℝ} (hR : 0 < R) {v : ℂ} (hv : ‖v‖ ≤ R / 4) (y : ℂ) :
    ContractingWith (⟨3 / 4, by norm_num⟩ : NNReal)
      (fun w : ℂ => y - (bumpCutoff R ‖w‖ : ℂ) * v) := by
  refine ⟨show ((⟨3 / 4, by norm_num⟩ : NNReal) : ℝ) < 1 by norm_num,
    LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have heq : (y - (bumpCutoff R ‖w₁‖ : ℂ) * v) - (y - (bumpCutoff R ‖w₂‖ : ℂ) * v) =
      -((bumpCutoff R ‖w₁‖ : ℂ) * v - (bumpCutoff R ‖w₂‖ : ℂ) * v) := by ring
  rw [heq, norm_neg]
  exact bumpFwd_lipschitz_pert hR hv w₁ w₂

noncomputable def bumpInv {R : ℝ} (hR : 0 < R) {v : ℂ} (hv : ‖v‖ ≤ R / 4) (y : ℂ) : ℂ :=
  (bumpFwd_contracting hR hv y).fixedPoint (fun w => y - (bumpCutoff R ‖w‖ : ℂ) * v)

lemma bumpFwd_bumpInv {R : ℝ} (hR : 0 < R) {v : ℂ} (hv : ‖v‖ ≤ R / 4) (y : ℂ) :
    bumpFwd R v (bumpInv hR hv y) = y := by
  have hfix := (bumpFwd_contracting hR hv y).fixedPoint_isFixedPt
  change bumpInv hR hv y + (bumpCutoff R ‖bumpInv hR hv y‖ : ℂ) * v = y
  have h1 : y - (bumpCutoff R ‖bumpInv hR hv y‖ : ℂ) * v = bumpInv hR hv y := hfix
  linear_combination -h1

lemma bumpInv_bumpFwd {R : ℝ} (hR : 0 < R) {v : ℂ} (hv : ‖v‖ ≤ R / 4) (w : ℂ) :
    bumpInv hR hv (bumpFwd R v w) = w :=
  ((bumpFwd_contracting hR hv (bumpFwd R v w)).fixedPoint_unique (x := w) (by
    change bumpFwd R v w - (bumpCutoff R ‖w‖ : ℂ) * v = w
    dsimp [bumpFwd]; ring)).symm

lemma bumpInv_lipschitz_joint {R : ℝ} (hR : 0 < R) {v₁ v₂ : ℂ}
    (hv₁ : ‖v₁‖ ≤ R / 4) (hv₂ : ‖v₂‖ ≤ R / 4) (y₁ y₂ : ℂ) :
    ‖bumpInv hR hv₁ y₁ - bumpInv hR hv₂ y₂‖ ≤ 4 * (‖y₁ - y₂‖ + ‖v₁ - v₂‖) := by
  let w₁ := bumpInv hR hv₁ y₁
  let w₂ := bumpInv hR hv₂ y₂
  have hf₁ : w₁ + (bumpCutoff R ‖w₁‖ : ℂ) * v₁ = y₁ := bumpFwd_bumpInv hR hv₁ y₁
  have hf₂ : w₂ + (bumpCutoff R ‖w₂‖ : ℂ) * v₂ = y₂ := bumpFwd_bumpInv hR hv₂ y₂
  have hdiff : w₁ - w₂ =
      (y₁ - y₂) - ((bumpCutoff R ‖w₁‖ : ℂ) * v₁ - (bumpCutoff R ‖w₂‖ : ℂ) * v₁) -
      (bumpCutoff R ‖w₂‖ : ℂ) * (v₁ - v₂) := by
    linear_combination hf₁ - hf₂
  have h1 : ‖(bumpCutoff R ‖w₁‖ : ℂ) * v₁ - (bumpCutoff R ‖w₂‖ : ℂ) * v₁‖ ≤
      (3 / 4 : ℝ) * ‖w₁ - w₂‖ := bumpFwd_lipschitz_pert hR hv₁ w₁ w₂
  have h2 : ‖(bumpCutoff R ‖w₂‖ : ℂ) * (v₁ - v₂)‖ ≤ ‖v₁ - v₂‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bumpCutoff_nonneg R _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (bumpCutoff_le_one R _)
  have htri : ‖w₁ - w₂‖ ≤
      ‖y₁ - y₂‖ + ‖(bumpCutoff R ‖w₁‖ : ℂ) * v₁ - (bumpCutoff R ‖w₂‖ : ℂ) * v₁‖ +
      ‖(bumpCutoff R ‖w₂‖ : ℂ) * (v₁ - v₂)‖ := by
    rw [hdiff]
    calc
      ‖(y₁ - y₂) - ((bumpCutoff R ‖w₁‖ : ℂ) * v₁ - (bumpCutoff R ‖w₂‖ : ℂ) * v₁) -
          (bumpCutoff R ‖w₂‖ : ℂ) * (v₁ - v₂)‖
        ≤ ‖(y₁ - y₂) - ((bumpCutoff R ‖w₁‖ : ℂ) * v₁ - (bumpCutoff R ‖w₂‖ : ℂ) * v₁)‖ +
          ‖(bumpCutoff R ‖w₂‖ : ℂ) * (v₁ - v₂)‖ := norm_sub_le _ _
      _ ≤ ‖y₁ - y₂‖ + ‖(bumpCutoff R ‖w₁‖ : ℂ) * v₁ - (bumpCutoff R ‖w₂‖ : ℂ) * v₁‖ +
          ‖(bumpCutoff R ‖w₂‖ : ℂ) * (v₁ - v₂)‖ := by gcongr; exact norm_sub_le _ _
  linarith

-- Height-preserving bump-translation homeomorphism on ℂ × ℝ centered at p with displacement v(z)
noncomputable def bumpCylHomeo {R : ℝ} (hR : 0 < R) (p : ℂ)
    (v : ℝ → ℂ) (hv_cont : Continuous v) (hv_bound : ∀ z, ‖v z‖ ≤ R / 4) :
    (ℂ × ℝ) ≃ₜ (ℂ × ℝ) where
  toFun wz := (p + bumpFwd R (v wz.2) (wz.1 - p), wz.2)
  invFun wz := (p + bumpInv hR (hv_bound wz.2) (wz.1 - p), wz.2)
  left_inv wz := by
    ext
    · dsimp only
      rw [add_sub_cancel_left, bumpInv_bumpFwd]
      ring
    · rfl
  right_inv wz := by
    ext
    · dsimp only
      rw [add_sub_cancel_left, bumpFwd_bumpInv]
      ring
    · rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ continuous_snd
    unfold bumpFwd
    refine continuous_const.add ((continuous_fst.sub continuous_const).add ?_)
    refine Continuous.mul ?_ (hv_cont.comp continuous_snd)
    exact Complex.continuous_ofReal.comp ((bumpCutoff_continuous R).comp
      (continuous_norm.comp (continuous_fst.sub continuous_const)))
  continuous_invFun := by
    refine Continuous.prodMk ?_ continuous_snd
    rw [Metric.continuous_iff]
    intro wz ε hε
    rcases Metric.continuousAt_iff.mp (hv_cont.continuousAt (x := wz.2)) (ε / 16) (by positivity) with
      ⟨δv, hδv, hcdv⟩
    let δ := min δv (ε / 16)
    refine ⟨δ, lt_min hδv (by positivity), fun wz' hwz' => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hwz'
    have h1 : ‖(wz'.1 - p) - (wz.1 - p)‖ < ε / 16 := by
      have : (wz'.1 - p) - (wz.1 - p) = wz'.1 - wz.1 := by ring
      rw [this]
      have hdist1 : ‖wz'.1 - wz.1‖ < δ := by rw [← dist_eq_norm]; exact hwz'.1
      exact lt_of_lt_of_le hdist1 (min_le_right _ _)
    have h2 : ‖v wz'.2 - v wz.2‖ < ε / 16 := by
      simpa [dist_eq_norm] using hcdv (lt_of_lt_of_le hwz'.2 (min_le_left _ _))
    rw [dist_eq_norm]
    have hsub : (p + bumpInv hR (hv_bound wz'.2) (wz'.1 - p)) -
        (p + bumpInv hR (hv_bound wz.2) (wz.1 - p)) =
        bumpInv hR (hv_bound wz'.2) (wz'.1 - p) - bumpInv hR (hv_bound wz.2) (wz.1 - p) := by ring
    rw [hsub]
    have hlip := bumpInv_lipschitz_joint hR (hv_bound wz'.2) (hv_bound wz.2) (wz'.1 - p) (wz.1 - p)
    linarith

lemma bumpCylHomeo_snd {R : ℝ} (hR : 0 < R) (p : ℂ) (v : ℝ → ℂ)
    (hv_cont : Continuous v) (hv_bound : ∀ z, ‖v z‖ ≤ R / 4) (wz : ℂ × ℝ) :
    (bumpCylHomeo hR p v hv_cont hv_bound wz).2 = wz.2 := rfl

lemma bumpCylHomeo_eq_self_of_far {R : ℝ} (hR : 0 < R) (p : ℂ) (v : ℝ → ℂ)
    (hv_cont : Continuous v) (hv_bound : ∀ z, ‖v z‖ ≤ R / 4) (wz : ℂ × ℝ)
    (hfar : 2 * R / 3 ≤ ‖wz.1 - p‖) :
    bumpCylHomeo hR p v hv_cont hv_bound wz = wz := by
  ext
  · change p + (wz.1 - p + (bumpCutoff R ‖wz.1 - p‖ : ℂ) * v wz.2) = wz.1
    rw [bumpCutoff_eq_zero hR hfar]
    simp
  · rfl

lemma bumpCylHomeo_eq_self_of_zero {R : ℝ} (hR : 0 < R) (p : ℂ) (v : ℝ → ℂ)
    (hv_cont : Continuous v) (hv_bound : ∀ z, ‖v z‖ ≤ R / 4) (wz : ℂ × ℝ)
    (hz : v wz.2 = 0) :
    bumpCylHomeo hR p v hv_cont hv_bound wz = wz := by
  ext
  · change p + (wz.1 - p + (bumpCutoff R ‖wz.1 - p‖ : ℂ) * v wz.2) = wz.1
    rw [hz]; simp
  · rfl

lemma bumpCylHomeo_apply_center {R : ℝ} (hR : 0 < R) (p : ℂ) (v : ℝ → ℂ)
    (hv_cont : Continuous v) (hv_bound : ∀ z, ‖v z‖ ≤ R / 4) (z : ℝ) :
    bumpCylHomeo hR p v hv_cont hv_bound (p, z) = (p + v z, z) := by
  ext
  · change p + (p - p + (bumpCutoff R ‖p - p‖ : ℂ) * v z) = p + v z
    rw [sub_self, norm_zero, bumpCutoff_eq_one hR (by positivity)]
    simp
  · rfl

lemma bumpCylHomeo_preserves_ball {R : ℝ} (hR : 0 < R) (p : ℂ) (v : ℝ → ℂ)
    (hv_cont : Continuous v) (hv_bound : ∀ z, ‖v z‖ ≤ R / 4) (wz : ℂ × ℝ) :
    ‖(bumpCylHomeo hR p v hv_cont hv_bound wz).1 - p‖ < R ↔ ‖wz.1 - p‖ < R := by
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have hfar : 2 * R / 3 ≤ ‖wz.1 - p‖ := by linarith
    rw [bumpCylHomeo_eq_self_of_far hR p v hv_cont hv_bound wz hfar] at hlt
    linarith
  · intro hlt
    by_cases hfar : 2 * R / 3 ≤ ‖wz.1 - p‖
    · rw [bumpCylHomeo_eq_self_of_far hR p v hv_cont hv_bound wz hfar]; exact hlt
    · push Not at hfar
      change ‖p + (wz.1 - p + (bumpCutoff R ‖wz.1 - p‖ : ℂ) * v wz.2) - p‖ < R
      have h1 : p + (wz.1 - p + (bumpCutoff R ‖wz.1 - p‖ : ℂ) * v wz.2) - p =
          (wz.1 - p) + (bumpCutoff R ‖wz.1 - p‖ : ℂ) * v wz.2 := by ring
      rw [h1]
      have h2 : ‖(bumpCutoff R ‖wz.1 - p‖ : ℂ) * v wz.2‖ ≤ R / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bumpCutoff_nonneg R _)]
        calc
          bumpCutoff R ‖wz.1 - p‖ * ‖v wz.2‖ ≤ 1 * (R / 4) :=
            mul_le_mul (bumpCutoff_le_one R _) (hv_bound wz.2) (norm_nonneg _) zero_le_one
          _ = R / 4 := one_mul _
      have htri := norm_add_le (wz.1 - p) ((bumpCutoff R ‖wz.1 - p‖ : ℂ) * v wz.2)
      linarith

-- Clamping z to [a, b]
noncomputable def clampIcc (a b z : ℝ) : ℝ := max a (min b z)

lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (z : ℝ) : clampIcc a b z ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

lemma clampIcc_eq_left {a b z : ℝ} (hab : a ≤ b) (hz : z ≤ a) : clampIcc a b z = a := by
  dsimp [clampIcc]
  rw [min_eq_right (le_trans hz hab), max_eq_left hz]

lemma clampIcc_eq_right {a b z : ℝ} (hab : a ≤ b) (hz : b ≤ z) : clampIcc a b z = b := by
  dsimp [clampIcc]
  rw [min_eq_left hz, max_eq_right hab]

lemma clampIcc_eq_self {a b z : ℝ} (hza : a ≤ z) (hzb : z ≤ b) : clampIcc a b z = z := by
  dsimp [clampIcc]
  rw [min_eq_right hzb, max_eq_right hza]

lemma clampIcc_continuous (a b : ℝ) : Continuous (clampIcc a b) := by
  unfold clampIcc
  exact continuous_const.max (continuous_const.min continuous_id)

-- One small step of multi-strand isotopy on [z₀, z₁]
lemma multiStrand_one_step {k m : ℕ} (f : Fin k → ℝ → ℂ) (hf_cont : ∀ i, Continuous (f i))
    {z₀ z₁ δ : ℝ} (hz : z₀ ≤ z₁) (hδ : 0 < δ)
    (hsep : ∀ i j : Fin k, i ≠ j → 4 * δ ≤ ‖f i z₀ - f j z₀‖)
    (hmove : ∀ i : Fin k, ∀ z ∈ Set.Icc z₀ z₁, ‖f i z - f i z₀‖ ≤ δ / 4)
    (forb : Fin m → ℂ) (R_forb : ℝ)
    (hforb : ∀ (i : Fin k) (l : Fin m), R_forb + δ ≤ ‖f i z₀ - forb l‖) :
    ∃ Φ : (ℂ × ℝ) ≃ₜ (ℂ × ℝ),
      (∀ wz, (Φ wz).2 = wz.2) ∧
      (∀ wz, wz.2 ≤ z₀ → Φ wz = wz) ∧
      (∀ i : Fin k, ∀ z : ℝ, Φ (f i z₀, z) = (f i (clampIcc z₀ z₁ z), z)) ∧
      (∀ (l : Fin m) (wz : ℂ × ℝ), ‖wz.1 - forb l‖ ≤ R_forb → Φ wz = wz) := by
  -- Build by induction on r ≤ k: composing τ_0, ..., τ_{r-1}
  have hrec : ∀ r : ℕ, r ≤ k →
      ∃ Φ : (ℂ × ℝ) ≃ₜ (ℂ × ℝ),
        (∀ wz, (Φ wz).2 = wz.2) ∧
        (∀ wz, wz.2 ≤ z₀ → Φ wz = wz) ∧
        (∀ i : Fin k, i.1 < r → ∀ z : ℝ, Φ (f i z₀, z) = (f i (clampIcc z₀ z₁ z), z)) ∧
        (∀ i : Fin k, r ≤ i.1 → ∀ z : ℝ, Φ (f i z₀, z) = (f i z₀, z)) ∧
        (∀ (l : Fin m) (wz : ℂ × ℝ), ‖wz.1 - forb l‖ ≤ R_forb → Φ wz = wz) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl,
        fun i hi => by omega, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨Φ₀, h0_snd, h0_le, h0_done, h0_todo, h0_forb⟩
      let idx : Fin k := ⟨r, hr⟩
      let v : ℝ → ℂ := fun z => f idx (clampIcc z₀ z₁ z) - f idx z₀
      have hv_cont : Continuous v := ((hf_cont idx).comp (clampIcc_continuous z₀ z₁)).sub continuous_const
      have hv_bound : ∀ z, ‖v z‖ ≤ δ / 4 := fun z => hmove idx _ (clampIcc_mem hz z)
      let τ := bumpCylHomeo hδ (f idx z₀) v hv_cont hv_bound
      refine ⟨Φ₀.trans τ, ?_, ?_, ?_, ?_, ?_⟩
      · intro wz; exact (bumpCylHomeo_snd hδ _ _ hv_cont hv_bound _).trans (h0_snd wz)
      · intro wz hwz
        change τ (Φ₀ wz) = wz
        rw [h0_le wz hwz]
        refine bumpCylHomeo_eq_self_of_zero hδ _ _ _ _ wz ?_
        dsimp [v]; rw [clampIcc_eq_left hz hwz, sub_self]
      · intro i hi z
        change τ (Φ₀ (f i z₀, z)) = (f i (clampIcc z₀ z₁ z), z)
        by_cases hlt : i.1 < r
        · rw [h0_done i hlt z]
          refine bumpCylHomeo_eq_self_of_far hδ _ _ _ _ _ ?_
          have hne : i ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
          have hs := hsep i idx hne
          have hm := hmove i (clampIcc z₀ z₁ z) (clampIcc_mem hz z)
          have htri := norm_sub_le (f i z₀ - f idx z₀) (f i z₀ - f i (clampIcc z₀ z₁ z))
          have hsub : (f i z₀ - f idx z₀) - (f i z₀ - f i (clampIcc z₀ z₁ z)) =
              f i (clampIcc z₀ z₁ z) - f idx z₀ := by ring
          rw [hsub] at htri
          have hsymm : ‖f i z₀ - f i (clampIcc z₀ z₁ z)‖ = ‖f i (clampIcc z₀ z₁ z) - f i z₀‖ :=
            norm_sub_rev _ _
          have htri2 := norm_add_le (f i (clampIcc z₀ z₁ z) - f idx z₀) (f i z₀ - f i (clampIcc z₀ z₁ z))
          have hadd : (f i (clampIcc z₀ z₁ z) - f idx z₀) + (f i z₀ - f i (clampIcc z₀ z₁ z)) =
              f i z₀ - f idx z₀ := by ring
          rw [hadd, hsymm] at htri2
          linarith
        · have heq : i = idx := Fin.ext (by dsimp [idx]; omega)
          subst heq
          rw [h0_todo idx (by dsimp [idx]; omega) z, bumpCylHomeo_apply_center]
          dsimp [v]; simp
      · intro i hi z
        change τ (Φ₀ (f i z₀, z)) = (f i z₀, z)
        rw [h0_todo i (by omega) z]
        refine bumpCylHomeo_eq_self_of_far hδ _ _ _ _ _ ?_
        have hne : i ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
        have hs := hsep i idx hne
        linarith
      · intro l wz hwz
        change τ (Φ₀ wz) = wz
        rw [h0_forb l wz hwz]
        refine bumpCylHomeo_eq_self_of_far hδ _ _ _ _ _ ?_
        have hf := hforb idx l
        have htri := norm_add_le (wz.1 - forb l) (f idx z₀ - wz.1)
        have hadd : (wz.1 - forb l) + (f idx z₀ - wz.1) = f idx z₀ - forb l := by ring
        rw [hadd, norm_sub_rev (f idx z₀) wz.1] at htri
        linarith
  rcases hrec k le_rfl with ⟨Φ, hsnd, hle, hdone, _, hfb⟩
  exact ⟨Φ, hsnd, hle, fun i => hdone i i.2, hfb⟩

-- Full multi-strand height-preserving ambient isotopy on [a, b]
theorem multiStrandIsotopy {k m : ℕ} (f : Fin k → ℝ → ℂ) (hf_cont : ∀ i, Continuous (f i))
    {a b : ℝ} (hab : a ≤ b)
    (hsep : ∀ i j : Fin k, i ≠ j → ∀ z ∈ Set.Icc a b, f i z ≠ f j z)
    (forb : Fin m → ℂ) (R_forb : ℝ)
    (hforb : ∀ (i : Fin k) (l : Fin m), ∀ z ∈ Set.Icc a b, R_forb < ‖f i z - forb l‖) :
    ∃ Φ : (ℂ × ℝ) ≃ₜ (ℂ × ℝ),
      (∀ wz, (Φ wz).2 = wz.2) ∧
      (∀ wz, wz.2 ≤ a → Φ wz = wz) ∧
      (∀ i : Fin k, ∀ z ∈ Set.Icc a b, Φ (f i a, z) = (f i z, z)) ∧
      (∀ (l : Fin m) (wz : ℂ × ℝ), ‖wz.1 - forb l‖ ≤ R_forb → Φ wz = wz) := by
  -- Find uniform separation δ > 0 on compact [a, b]
  have hδ_ex : ∃ δ > 0,
      (∀ i j : Fin k, i ≠ j → ∀ z ∈ Set.Icc a b, 4 * δ ≤ ‖f i z - f j z‖) ∧
      (∀ (i : Fin k) (l : Fin m), ∀ z ∈ Set.Icc a b, R_forb + δ ≤ ‖f i z - forb l‖) := by
    have hpair : ∀ i j : Fin k, i ≠ j → ∃ d > 0, ∀ z ∈ Set.Icc a b, 4 * d ≤ ‖f i z - f j z‖ := by
      intro i j hij
      have hcont_ij : Continuous (fun z => ‖f i z - f j z‖) :=
        continuous_norm.comp ((hf_cont i).sub (hf_cont j))
      rcases isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab⟩ hcont_ij.continuousOn with ⟨z0, hz0, hmin⟩
      have hpos : 0 < ‖f i z0 - f j z0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hsep i j hij z0 hz0))
      refine ⟨‖f i z0 - f j z0‖ / 4, by positivity, fun z hz => ?_⟩
      have hle : ‖f i z0 - f j z0‖ ≤ ‖f i z - f j z‖ := hmin hz
      linarith
    have hfb : ∀ (i : Fin k) (l : Fin m), ∃ d > 0, ∀ z ∈ Set.Icc a b, R_forb + d ≤ ‖f i z - forb l‖ := by
      intro i l
      have hcont_il : Continuous (fun z => ‖f i z - forb l‖) :=
        continuous_norm.comp ((hf_cont i).sub continuous_const)
      rcases isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab⟩ hcont_il.continuousOn with ⟨z0, hz0, hmin⟩
      have hpos : 0 < ‖f i z0 - forb l‖ - R_forb := sub_pos.mpr (hforb i l z0 hz0)
      refine ⟨‖f i z0 - forb l‖ - R_forb, hpos, fun z hz => ?_⟩
      have hle : ‖f i z0 - forb l‖ ≤ ‖f i z - forb l‖ := hmin hz
      linarith
    classical
    let S1 : Finset ℝ :=
      ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≠ p.2)).image
        (fun p => if h : p.1 ≠ p.2 then Classical.choose (hpair p.1 p.2 h) else 1)
    let S2 : Finset ℝ :=
      (Finset.univ : Finset (Fin k × Fin m)).image (fun p => Classical.choose (hfb p.1 p.2))
    let S : Finset ℝ := insert 1 (S1 ∪ S2)
    have hSne : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    let δ := S.min' hSne
    have hδ_pos : 0 < δ := by
      have hmem := Finset.min'_mem S hSne
      rcases Finset.mem_insert.mp hmem with h1 | h12
      · dsimp [δ]; rw [h1]; norm_num
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨⟨i, j⟩, hij, heq⟩
          have hne : i ≠ j := (Finset.mem_filter.mp hij).2
          dsimp [δ]; rw [← heq, dif_pos hne]; exact (Classical.choose_spec (hpair i j hne)).1
        · rcases Finset.mem_image.mp h2 with ⟨⟨i, l⟩, _, heq⟩
          dsimp [δ]; rw [← heq]; exact (Classical.choose_spec (hfb i l)).1
    refine ⟨δ, hδ_pos, ?_, ?_⟩
    · intro i j hij z hz
      have hle : δ ≤ Classical.choose (hpair i j hij) := by
        have hmem : Classical.choose (hpair i j hij) ∈ S := by
          refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
          refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
          simp [hij]
        exact Finset.min'_le S _ hmem
      have hspec := (Classical.choose_spec (hpair i j hij)).2 z hz
      linarith
    · intro i l z hz
      have hle : δ ≤ Classical.choose (hfb i l) := by
        have hmem : Classical.choose (hfb i l) ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(i, l), Finset.mem_univ _, rfl⟩))
        exact Finset.min'_le S _ hmem
      have hspec := (Classical.choose_spec (hfb i l)).2 z hz
      linarith
  rcases hδ_ex with ⟨δ, hδ, hsepδ, hforbδ⟩
  -- Uniform continuity on compact [a, b] gives N ≥ 1
  have huc : ∃ N : ℕ, 0 < N ∧ ∀ i : Fin k, ∀ z w : ℝ,
      z ∈ Set.Icc a b → w ∈ Set.Icc a b → |z - w| ≤ (b - a) / (N : ℝ) →
      ‖f i z - f i w‖ ≤ δ / 4 := by
    have hη : ∀ i : Fin k, ∃ η > 0, ∀ z ∈ Set.Icc a b, ∀ w ∈ Set.Icc a b,
        |z - w| < η → ‖f i z - f i w‖ < δ / 4 := by
      intro i
      have hu : UniformContinuousOn (f i) (Set.Icc a b) :=
        isCompact_Icc.uniformContinuousOn_of_continuous (hf_cont i).continuousOn
      rw [Metric.uniformContinuousOn_iff] at hu
      rcases hu (δ / 4) (by positivity) with ⟨η, hη, hη_spec⟩
      exact ⟨η, hη, fun z hz w hw hzw => by
        simpa [Real.dist_eq, dist_eq_norm] using hη_spec z hz w hw (by simpa [Real.dist_eq] using hzw)⟩
    classical
    let T : Finset ℝ := insert 1 (Finset.univ.image fun i : Fin k => Classical.choose (hη i))
    have hTne : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    let η := T.min' hTne
    have hη_pos : 0 < η := by
      have hmem := Finset.min'_mem T hTne
      rcases Finset.mem_insert.mp hmem with h1 | him
      · dsimp [η]; rw [h1]; norm_num
      · rcases Finset.mem_image.mp him with ⟨i, _, heq⟩
        dsimp [η]; rw [← heq]; exact (Classical.choose_spec (hη i)).1
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / η + 1)
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      subst hN0
      have : 0 ≤ (b - a) / η := div_nonneg (sub_nonneg.mpr hab) (le_of_lt hη_pos)
      simp at hN; linarith
    refine ⟨N, hN_pos, fun i z w hz hw hzw => ?_⟩
    have hstep_lt : (b - a) / (N : ℝ) < η := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
      have h1 : (b - a) / η < (N : ℝ) := by linarith
      have h2 := (div_lt_iff₀ hη_pos).mp h1
      linarith
    have hle_i : η ≤ Classical.choose (hη i) :=
      Finset.min'_le T _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    exact le_of_lt ((Classical.choose_spec (hη i)).2 z hz w hw (lt_of_le_of_lt hzw (lt_of_lt_of_le hstep_lt hle_i)))
  rcases huc with ⟨N, hN_pos, huc_spec⟩
  let zPt (s : ℕ) : ℝ := a + (s : ℝ) * ((b - a) / (N : ℝ))
  have hzPt_mem : ∀ s ≤ N, zPt s ∈ Set.Icc a b := by
    intro s hs
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have h1 : 0 ≤ (s : ℝ) * ((b - a) / (N : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg s) (div_nonneg (sub_nonneg.mpr hab) (le_of_lt hN0))
    have h2 : (s : ℝ) * ((b - a) / (N : ℝ)) ≤ b - a := by
      have hs' : (s : ℝ) ≤ N := by exact_mod_cast hs
      calc
        (s : ℝ) * ((b - a) / (N : ℝ)) ≤ (N : ℝ) * ((b - a) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hs' (div_nonneg (sub_nonneg.mpr hab) (le_of_lt hN0))
        _ = b - a := mul_div_cancel₀ _ (ne_of_gt hN0)
    exact ⟨by dsimp [zPt]; linarith, by dsimp [zPt]; linarith⟩
  have hzPt_mono : ∀ s : ℕ, zPt s ≤ zPt (s + 1) := by
    intro s; dsimp [zPt]; push_cast
    have : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
    linarith
  have hzPt_zero : zPt 0 = a := by simp [zPt]
  have hzPt_N : zPt N = b := by
    dsimp [zPt]; rw [mul_div_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr hN_pos))]; ring
  -- Compose N steps by induction on s ≤ N
  have hcomp : ∀ s : ℕ, s ≤ N →
      ∃ Φ : (ℂ × ℝ) ≃ₜ (ℂ × ℝ),
        (∀ wz, (Φ wz).2 = wz.2) ∧
        (∀ wz, wz.2 ≤ a → Φ wz = wz) ∧
        (∀ i : Fin k, ∀ z : ℝ, a ≤ z → Φ (f i a, z) = (f i (clampIcc a (zPt s) z), z)) ∧
        (∀ (l : Fin m) (wz : ℂ × ℝ), ‖wz.1 - forb l‖ ≤ R_forb → Φ wz = wz) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl, ?_, fun _ _ _ => rfl⟩
      intro i z hz
      rw [hzPt_zero, clampIcc_eq_right le_rfl hz]
      rfl
    | succ s ih =>
      intro hs
      rcases ih (by omega) with ⟨Φ₀, h0_snd, h0_le, h0_str, h0_forb⟩
      have hstep_ex := multiStrand_one_step f hf_cont (hzPt_mono s) hδ
        (fun i j hij => hsepδ i j hij (zPt s) (hzPt_mem s (by omega)))
        (fun i z hz => huc_spec i z (zPt s)
          ⟨le_trans (hzPt_mem s (by omega)).1 hz.1, le_trans hz.2 (hzPt_mem (s + 1) hs).2⟩
          (hzPt_mem s (by omega))
          (by
            rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]
            have hdiff : zPt (s + 1) - zPt s = (b - a) / (N : ℝ) := by
              dsimp [zPt]; push_cast; ring
            linarith [hz.2]))
        forb R_forb (fun i l => hforbδ i l (zPt s) (hzPt_mem s (by omega)))
      rcases hstep_ex with ⟨Ψ, hΨ_snd, hΨ_le, hΨ_str, hΨ_forb⟩
      refine ⟨Φ₀.trans Ψ, ?_, ?_, ?_, ?_⟩
      · intro wz; exact (hΨ_snd _).trans (h0_snd wz)
      · intro wz hwz
        change Ψ (Φ₀ wz) = wz
        rw [h0_le wz hwz]
        exact hΨ_le wz (le_trans hwz (hzPt_mem s (by omega)).1)
      · intro i z hza
        change Ψ (Φ₀ (f i a, z)) = (f i (clampIcc a (zPt (s + 1)) z), z)
        rw [h0_str i z hza]
        by_cases hle : z ≤ zPt s
        · rw [clampIcc_eq_self hza hle, clampIcc_eq_self hza (le_trans hle (hzPt_mono s))]
          exact hΨ_le _ hle
        · push Not at hle
          rw [clampIcc_eq_right (hzPt_mem s (by omega)).1 (le_of_lt hle), hΨ_str i z]
          have hcl : clampIcc (zPt s) (zPt (s + 1)) z = clampIcc a (zPt (s + 1)) z := by
            by_cases h2 : z ≤ zPt (s + 1)
            · rw [clampIcc_eq_self (le_of_lt hle) h2, clampIcc_eq_self hza h2]
            · push Not at h2
              rw [clampIcc_eq_right (hzPt_mono s) (le_of_lt h2),
                clampIcc_eq_right (hzPt_mem (s + 1) hs).1 (le_of_lt h2)]
          rw [hcl]
      · intro l wz hwz
        change Ψ (Φ₀ wz) = wz
        rw [h0_forb l wz hwz]
        exact hΨ_forb l wz hwz
  rcases hcomp N le_rfl with ⟨Φ, hsnd, hle, hstr, hfb⟩
  refine ⟨Φ, hsnd, hle, ?_, hfb⟩
  intro i z ⟨hza, hzb⟩
  rw [hstr i z hza, hzPt_N, clampIcc_eq_self hza hzb]

-- Vertical straight-down strong deformation retraction for any open subset Y ⊆ ℂ × ℝ
-- whose intersection with {z ≥ t₀} is a cylinder S × [t₀, t₁)
lemma hasFinGenBound_of_vertical_extension
    {Y : Set (ℂ × ℝ)} {t₀ : ℝ} {p₀ : Y} (hp₀ : p₀.1.2 < t₀)
    (hdown : ∀ (y : Y) (z : ℝ), t₀ ≤ y.1.2 → t₀ ≤ z → z ≤ y.1.2 → (y.1.1, z) ∈ Y)
    {t₁ : ℝ} (ht01 : t₀ < t₁)
    {n : ℕ}
    (hsub : HasFinGenBound {y : Y | y.1.2 < t₁} ⟨p₀, lt_trans hp₀ ht01⟩ n) :
    HasFinGenBound Y p₀ n := by
  let A : Set Y := {y : Y | y.1.2 < t₁}
  let ι : C(A, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let rFun : Y → Y := fun y =>
    ⟨(y.1.1, min y.1.2 t₀), by
      by_cases h : y.1.2 ≤ t₀
      · rw [min_eq_left h]; exact y.2
      · push Not at h
        rw [min_eq_right (le_of_lt h)]
        exact hdown y t₀ (le_of_lt h) le_rfl (le_of_lt h)⟩
  have hr_cont : Continuous rFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_
    exact (continuous_snd.comp continuous_subtype_val).min continuous_const
  let r : C(Y, A) :=
    ⟨fun y => ⟨rFun y, lt_of_le_of_lt (min_le_right _ _) ht01⟩,
      hr_cont.subtype_mk _⟩
  let HFun : I × Y → Y := fun sy =>
    ⟨(sy.2.1.1, (1 - (sy.1 : ℝ)) * sy.2.1.2 + (sy.1 : ℝ) * min sy.2.1.2 t₀), by
      by_cases h : sy.2.1.2 ≤ t₀
      · rw [min_eq_left h]
        have heq : (1 - (sy.1 : ℝ)) * sy.2.1.2 + (sy.1 : ℝ) * sy.2.1.2 = sy.2.1.2 := by ring
        rw [heq]; exact sy.2.2
      · push Not at h
        rw [min_eq_right (le_of_lt h)]
        have hs0 := sy.1.2.1; have hs1 := sy.1.2.2
        exact hdown sy.2 _ (le_of_lt h) (by nlinarith) (by nlinarith)⟩
  have hH_cont : Continuous HFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)) ?_
    have hs : Continuous (fun sy : I × Y => (sy.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hz : Continuous (fun sy : I × Y => sy.2.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.sub hs).mul hz).add (hs.mul (hz.min continuous_const))
  let H : C(I × Y, Y) := ⟨HFun, hH_cont⟩
  have hrx : r (ι ⟨p₀, lt_trans hp₀ ht01⟩) = ⟨p₀, lt_trans hp₀ ht01⟩ := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · rfl
    · exact min_eq_left (le_of_lt hp₀)
  have hsurj : Function.Surjective (pi1Map ι ⟨p₀, lt_trans hp₀ ht01⟩) := by
    refine pi1Map_surj_of_defRetract ι r ⟨p₀, lt_trans hp₀ ht01⟩ hrx H ?_ ?_ ?_
    · intro y; apply Subtype.ext; apply Prod.ext; rfl; simp [H, HFun]
    · intro y; apply Subtype.ext; apply Prod.ext; rfl; simp [H, HFun, ι, r, rFun]
    · intro s; apply Subtype.ext; apply Prod.ext; rfl
      change (1 - (s : ℝ)) * p₀.1.2 + (s : ℝ) * min p₀.1.2 t₀ = p₀.1.2
      rw [min_eq_left (le_of_lt hp₀)]; ring
  exact hasFinGenBound_of_pi1_surj ι ⟨p₀, lt_trans hp₀ ht01⟩ hsurj hsub

end AmbientIsotopy

section StdLambda

open scoped unitInterval

lemma convex_lt {t a b c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a < c) (hb : b < c) :
    (1 - t) * a + t * b < c := by
  have h : (1 - t) * a + t * b ≤ (1 - t) * max a b + t * max a b := by
    nlinarith [le_max_left a b, le_max_right a b]
  have hm : max a b < c := max_lt ha hb
  linarith

lemma convex_gt {t a b c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : c < a) (hb : c < b) :
    c < (1 - t) * a + t * b := by
  have h : (1 - t) * min a b + t * min a b ≤ (1 - t) * a + t * b := by
    nlinarith [min_le_left a b, min_le_right a b]
  have hm : c < min a b := lt_min ha hb
  linarith

def StdLambdaComp (r : ℝ → ℝ) (R ε : ℝ) : Set (ℂ × ℝ) :=
  {p : ℂ × ℝ | ‖p.1‖ < R ∧ |p.2| < ε ∧ ¬ (p.2 ≤ 0 ∧ (p.1 = (r p.2 : ℂ) ∨ p.1 = -(r p.2 : ℂ)))}

def StdIout (r : ℝ → ℝ) (R ε : ℝ) : Set (StdLambdaComp r R ε) :=
  {p | 0 < p.1.2 ∨ r p.1.2 < |p.1.1.re|}

def StdU1 (r : ℝ → ℝ) (R ε : ℝ) : Set (StdLambdaComp r R ε) :=
  {p | 0 < p.1.1.im ∨ p ∈ StdIout r R ε}

def StdU2 (r : ℝ → ℝ) (R ε : ℝ) : Set (StdLambdaComp r R ε) :=
  {p | p.1.1.im < 0 ∨ p ∈ StdIout r R ε}

def StdW (r : ℝ → ℝ) (R ε : ℝ) : Set (StdLambdaComp r R ε) :=
  StdU1 r R ε ∪ StdU2 r R ε

def StdU3 (r : ℝ → ℝ) (R ε : ℝ) : Set (StdLambdaComp r R ε) :=
  {p | p.1.2 < 0 ∧ |p.1.1.re| < r p.1.2}

def StdCplus (r : ℝ → ℝ) (R ε : ℝ) : Set (StdLambdaComp r R ε) :=
  {p | p.1.2 < 0 ∧ |p.1.1.re| < r p.1.2 ∧ 0 < p.1.1.im}

def StdCminus (r : ℝ → ℝ) (R ε : ℝ) : Set (StdLambdaComp r R ε) :=
  {p | p.1.2 < 0 ∧ |p.1.1.re| < r p.1.2 ∧ p.1.1.im < 0}

lemma stdLambda_r_nonneg {r : ℝ → ℝ} {R ε : ℝ} (hr0 : r 0 = 0)
    (hr_pos : ∀ z ∈ Set.Ico (-ε) 0, 0 < r z) {p : StdLambdaComp r R ε} (hz : p.1.2 ≤ 0) :
    0 ≤ r p.1.2 := by
  rcases eq_or_lt_of_le hz with h0 | hlt
  · rw [h0, hr0]
  · exact le_of_lt (hr_pos p.1.2 ⟨le_of_lt (abs_lt.mp p.2.2.1).1, hlt⟩)

lemma stdLambda_open_and_cover {r : ℝ → ℝ} {R ε : ℝ} (hε : 0 < ε)
    (hr_cont : ContinuousOn r (Set.Icc (-ε) 0))
    (hr0 : r 0 = 0)
    (hr_pos : ∀ z ∈ Set.Ico (-ε) 0, 0 < r z) :
    IsOpen (StdIout r R ε) ∧ IsOpen (StdU1 r R ε) ∧ IsOpen (StdU2 r R ε) ∧
    IsOpen (StdW r R ε) ∧ IsOpen (StdU3 r R ε) ∧
    StdW r R ε ∪ StdU3 r R ε = Set.univ := by
  let X := StdLambdaComp r R ε
  have hr_at_neg : ∀ p : X, p.1.2 < 0 → ContinuousAt (fun x : X => r x.1.2) p := by
    intro p hp
    have hlo : -ε < p.1.2 := (abs_lt.mp p.2.2.1).1
    have hr_at : ContinuousAt r p.1.2 :=
      (hr_cont p.1.2 ⟨le_of_lt hlo, le_of_lt hp⟩).continuousAt (Icc_mem_nhds hlo hp)
    exact ContinuousAt.comp (g := r) (f := fun x : X => x.1.2)
      hr_at (continuous_snd.comp continuous_subtype_val).continuousAt
  have hIout_open : IsOpen (StdIout r R ε) := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    rcases hp with hz | hrx
    · have h1 : IsOpen {x : X | (0 : ℝ) < x.1.2} :=
        isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
      exact Filter.mem_of_superset (h1.mem_nhds hz) fun _ hx => Or.inl hx
    · rcases lt_trichotomy p.1.2 0 with hlt | heq | hgt
      · have hcont_sub : ContinuousAt (fun x : X => |x.1.1.re| - r x.1.2) p :=
          (continuous_abs.comp (Complex.continuous_re.comp
            (continuous_fst.comp continuous_subtype_val))).continuousAt.sub (hr_at_neg p hlt)
        have h1 : {x : X | 0 < |x.1.1.re| - r x.1.2} ∈ nhds p :=
          hcont_sub.preimage_mem_nhds (isOpen_Ioi.mem_nhds (sub_pos.mpr hrx))
        exact Filter.mem_of_superset h1 fun x hx => Or.inr (sub_pos.mp hx)
      · rw [heq, hr0] at hrx
        have hr0_c : ContinuousWithinAt r (Set.Icc (-ε) 0) 0 := hr_cont 0 ⟨by linarith, le_rfl⟩
        rw [Metric.continuousWithinAt_iff] at hr0_c
        rcases hr0_c (|p.1.1.re| / 2) (by positivity) with ⟨δ, hδ, hδ_spec⟩
        let S : Set X := {x : X | |p.1.1.re| / 2 < |x.1.1.re| ∧ |x.1.2| < δ}
        have hS_open : IsOpen S :=
          (isOpen_lt continuous_const (continuous_abs.comp
            (Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)))).inter
          (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_subtype_val)) continuous_const)
        have hpS : p ∈ S := ⟨by linarith, by rw [heq, abs_zero]; exact hδ⟩
        refine Filter.mem_of_superset (hS_open.mem_nhds hpS) fun x hx => ?_
        by_cases hxz : 0 < x.1.2
        · exact Or.inl hxz
        · push Not at hxz
          right
          have hx_in : x.1.2 ∈ Set.Icc (-ε) 0 := ⟨le_of_lt (abs_lt.mp x.2.2.1).1, hxz⟩
          have h1 := hδ_spec hx_in (by simpa [Real.dist_eq] using hx.2)
          rw [hr0, Real.dist_eq, sub_zero] at h1
          have h2 := (abs_lt.mp h1).2
          linarith [hx.1]
      · have h1 : IsOpen {x : X | (0 : ℝ) < x.1.2} :=
          isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
        exact Filter.mem_of_superset (h1.mem_nhds hgt) fun _ hx => Or.inl hx
  have hU₁_open : IsOpen (StdU1 r R ε) :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp
      (continuous_fst.comp continuous_subtype_val))).union hIout_open
  have hU₂_open : IsOpen (StdU2 r R ε) :=
    (isOpen_lt (Complex.continuous_im.comp
      (continuous_fst.comp continuous_subtype_val)) continuous_const).union hIout_open
  have hW_open : IsOpen (StdW r R ε) := hU₁_open.union hU₂_open
  have hU₃_open : IsOpen (StdU3 r R ε) := by
    rw [isOpen_iff_mem_nhds]
    intro p ⟨hz, hxr⟩
    have h1 : {x : X | x.1.2 < 0} ∈ nhds p :=
      (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const).mem_nhds hz
    have hcont_sub : ContinuousAt (fun x : X => r x.1.2 - |x.1.1.re|) p :=
      (hr_at_neg p hz).sub (continuous_abs.comp
        (Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val))).continuousAt
    have h2 : {x : X | 0 < r x.1.2 - |x.1.1.re|} ∈ nhds p :=
      hcont_sub.preimage_mem_nhds (isOpen_Ioi.mem_nhds (sub_pos.mpr hxr))
    exact Filter.mem_of_superset (Filter.inter_mem h1 h2) fun x ⟨hx1, hx2⟩ => ⟨hx1, sub_pos.mp hx2⟩
  have hcov : StdW r R ε ∪ StdU3 r R ε = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases lt_trichotomy p.1.2 0 with hz | hz | hz
    · rcases lt_trichotomy |p.1.1.re| (r p.1.2) with hlt | heq | hgt
      · exact Or.inr ⟨hz, hlt⟩
      · have him_ne : p.1.1.im ≠ 0 := by
          intro him0
          apply p.2.2.2
          refine ⟨le_of_lt hz, ?_⟩
          rcases (abs_eq (le_of_lt (hr_pos p.1.2 ⟨le_of_lt (abs_lt.mp p.2.2.1).1, hz⟩))).mp heq with hre | hre
          · left; apply Complex.ext <;> simp [hre, him0]
          · right; apply Complex.ext <;> simp [hre, him0]
        rcases lt_or_gt_of_ne him_ne with him_lt | him_gt
        · exact Or.inl (Or.inr (Or.inl him_lt))
        · exact Or.inl (Or.inl (Or.inl him_gt))
      · exact Or.inl (Or.inl (Or.inr (Or.inr hgt)))
    · by_cases hre0 : p.1.1.re = 0
      · have him_ne : p.1.1.im ≠ 0 := by
          intro him0
          apply p.2.2.2
          refine ⟨le_of_eq hz, Or.inl ?_⟩
          apply Complex.ext <;> simp [hz, hr0, hre0, him0]
        rcases lt_or_gt_of_ne him_ne with him_lt | him_gt
        · exact Or.inl (Or.inr (Or.inl him_lt))
        · exact Or.inl (Or.inl (Or.inl him_gt))
      · exact Or.inl (Or.inl (Or.inr (Or.inr (by rw [hz, hr0]; exact abs_pos.mpr hre0))))
    · exact Or.inl (Or.inl (Or.inr (Or.inl hz)))
  exact ⟨hIout_open, hU₁_open, hU₂_open, hW_open, hU₃_open, hcov⟩

lemma stdLambda_U1_sc {r : ℝ → ℝ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hr0 : r 0 = 0) (hr_pos : ∀ z ∈ Set.Ico (-ε) 0, 0 < r z) :
    IsSimplyConnected (StdU1 r R ε) := by
  let U₁ := StdU1 r R ε
  let p₁ : U₁ := ⟨⟨((R / 2 : ℝ) * Complex.I, 0), by
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        Complex.norm_I, mul_one]; linarith
    · simp [hε]
    · rintro ⟨_, h1 | h2⟩ <;> (have := congrArg Complex.im ‹_›; simp at this; linarith)⟩,
    Or.inl (by simp; positivity)⟩
  have hy_in_ball : ∀ (x y : ℝ), x ^ 2 + y ^ 2 < R ^ 2 →
      let yp := Real.sqrt (R ^ 2 - x ^ 2) / 2
      0 < yp ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, x ^ 2 + ((1 - s) * y + s * yp) ^ 2 < R ^ 2 := by
    intro x y hxy yp
    have hRx : 0 < R ^ 2 - x ^ 2 := by nlinarith
    have hyp_pos : 0 < yp := div_pos (Real.sqrt_pos.mpr hRx) two_pos
    have hyp_sq : yp ^ 2 = (R ^ 2 - x ^ 2) / 4 := by
      dsimp [yp]; rw [div_pow, Real.sq_sqrt (le_of_lt hRx)]; norm_num
    have h1 : x ^ 2 + yp ^ 2 < R ^ 2 := by linarith
    refine ⟨hyp_pos, fun s ⟨hs0, hs1⟩ => ?_⟩
    have hconv : ((1 - s) * y + s * yp) ^ 2 ≤ (1 - s) * y ^ 2 + s * yp ^ 2 := by
      have hid : (1 - s) * y ^ 2 + s * yp ^ 2 - ((1 - s) * y + s * yp) ^ 2 =
          s * (1 - s) * (y - yp) ^ 2 := by ring
      have hnn : 0 ≤ s * (1 - s) * (y - yp) ^ 2 :=
        mul_nonneg (mul_nonneg hs0 (by linarith)) (sq_nonneg _)
      linarith
    have hlt := convex_lt hs0 hs1 hxy h1
    linarith
  have hnorm_sq : ∀ w : ℂ, ‖w‖ < R ↔ w.re ^ 2 + w.im ^ 2 < R ^ 2 := fun w => by
    have h1 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    constructor <;> intro h <;> nlinarith [norm_nonneg w]
  let HFun : I × U₁ → U₁ := fun sp =>
    let s : ℝ := sp.1
    let x : ℝ := sp.2.1.1.1.re
    let y : ℝ := sp.2.1.1.1.im
    let z : ℝ := sp.2.1.1.2
    let yp : ℝ := Real.sqrt (R ^ 2 - x ^ 2) / 2
    if hs : s ≤ 1 / 2 then
      let u := 2 * s
      let w' : ℂ := ⟨x, (1 - u) * y + u * yp⟩
      have hxy : x ^ 2 + y ^ 2 < R ^ 2 := (hnorm_sq _).mp sp.2.1.2.1
      have hstep1 := hy_in_ball x y hxy
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [sp.1.2.1], by linarith⟩
      have hw'_ball : ‖w'‖ < R := (hnorm_sq w').mpr (hstep1.2 u hu)
      have hw'_u1 : 0 < w'.im ∨ (0 < z ∨ r z < |w'.re|) := by
        rcases sp.2.2 with hy_pos | hz_or_x
        · left; dsimp [w']
          exact convex_gt hu.1 hu.2 hy_pos hstep1.1
        · right; exact hz_or_x
      ⟨⟨(w', z), hw'_ball, sp.2.1.2.2.1, by
        rintro ⟨hz0, h1 | h2⟩
        · rcases hw'_u1 with him | (hzp | hrx)
          · have := congrArg Complex.im h1; simp at this; linarith
          · linarith
          · have := congrArg Complex.re h1; simp at this
            have hnn := stdLambda_r_nonneg hr0 hr_pos (p := sp.2.1) hz0
            rw [this, abs_of_nonneg hnn] at hrx; linarith
        · rcases hw'_u1 with him | (hzp | hrx)
          · have := congrArg Complex.im h2; simp at this; linarith
          · linarith
          · have := congrArg Complex.re h2; simp at this
            have hnn := stdLambda_r_nonneg hr0 hr_pos (p := sp.2.1) hz0
            rw [this, abs_neg, abs_of_nonneg hnn] at hrx; linarith⟩, hw'_u1⟩
    else
      let u := 2 * s - 1
      let w' : ℂ := ⟨(1 - u) * x, (1 - u) * yp + u * (R / 2)⟩
      let z' : ℝ := (1 - u) * z
      have hxy : x ^ 2 + y ^ 2 < R ^ 2 := (hnorm_sq _).mp sp.2.1.2.1
      have hstep1 := hy_in_ball x y hxy
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [sp.1.2.2]⟩
      have hw'_im : 0 < w'.im := convex_gt hu.1 hu.2 hstep1.1 (by positivity)
      have hw'_ball : ‖w'‖ < R := by
        have hA : ‖(⟨x, yp⟩ : ℂ)‖ < R := (hnorm_sq _).mpr (by simpa using hstep1.2 1 ⟨zero_le_one, le_rfl⟩)
        have hB : ‖((R / 2 : ℝ) * Complex.I)‖ < R := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
            Complex.norm_I, mul_one]; linarith
        have hlin : w' = ((1 - u : ℝ) : ℂ) * ⟨x, yp⟩ + (u : ℂ) * ((R / 2 : ℝ) * Complex.I) := by
          apply Complex.ext <;> simp [w']
        rw [hlin]
        have htri := norm_add_le (((1 - u : ℝ) : ℂ) * ⟨x, yp⟩) ((u : ℂ) * ((R / 2 : ℝ) * Complex.I))
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.2]),
          abs_of_nonneg hu.1] at htri
        exact lt_of_le_of_lt htri (convex_lt hu.1 hu.2 hA hB)
      have hz'_abs : |z'| < ε := by
        dsimp [z']
        rw [abs_mul, abs_of_nonneg (by linarith [hu.2])]
        have hz_lt : |z| < ε := sp.2.1.2.2.1
        nlinarith [abs_nonneg z, hu.1, hu.2]
      ⟨⟨(w', z'), hw'_ball, hz'_abs, by
        rintro ⟨_, h1 | h2⟩ <;> (have := congrArg Complex.im ‹_›; simp at this; linarith)⟩,
        Or.inl hw'_im⟩
  have hH_cont : Continuous HFun := by
    refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
    have hval : (fun sp : I × U₁ => (HFun sp).1.1) = fun sp =>
        if (sp.1 : ℝ) ≤ 1 / 2 then
          (⟨sp.2.1.1.1.re, (1 - 2 * (sp.1 : ℝ)) * sp.2.1.1.1.im +
            2 * (sp.1 : ℝ) * (Real.sqrt (R ^ 2 - sp.2.1.1.1.re ^ 2) / 2)⟩, sp.2.1.1.2)
        else
          (⟨(1 - (2 * (sp.1 : ℝ) - 1)) * sp.2.1.1.1.re,
            (1 - (2 * (sp.1 : ℝ) - 1)) * (Real.sqrt (R ^ 2 - sp.2.1.1.1.re ^ 2) / 2) +
            (2 * (sp.1 : ℝ) - 1) * (R / 2)⟩,
            (1 - (2 * (sp.1 : ℝ) - 1)) * sp.2.1.1.2) := by
      ext sp <;> dsimp [HFun] <;> split_ifs <;> rfl
    change Continuous (fun sp : I × U₁ => (HFun sp).1.1)
    rw [hval]
    have hre : Continuous (fun sp : I × U₁ => sp.2.1.1.1.re) :=
      Complex.continuous_re.comp (continuous_fst.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd)))
    have him : Continuous (fun sp : I × U₁ => sp.2.1.1.1.im) :=
      Complex.continuous_im.comp (continuous_fst.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd)))
    have hz : Continuous (fun sp : I × U₁ => sp.2.1.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hs : Continuous (fun sp : I × U₁ => (sp.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hyp : Continuous (fun sp : I × U₁ => Real.sqrt (R ^ 2 - sp.2.1.1.1.re ^ 2) / 2) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (hre.pow 2))).div_const 2
    have h1 : Continuous (fun sp : I × U₁ =>
        ((⟨sp.2.1.1.1.re, (1 - 2 * (sp.1 : ℝ)) * sp.2.1.1.1.im +
          2 * (sp.1 : ℝ) * (Real.sqrt (R ^ 2 - sp.2.1.1.1.re ^ 2) / 2)⟩ : ℂ), sp.2.1.1.2)) := by
      refine Continuous.prodMk ?_ hz
      have hc : Continuous (fun sp : I × U₁ =>
          (sp.2.1.1.1.re : ℂ) +
          ((((1 - 2 * (sp.1 : ℝ)) * sp.2.1.1.1.im +
            2 * (sp.1 : ℝ) * (Real.sqrt (R ^ 2 - sp.2.1.1.1.re ^ 2) / 2)) : ℝ) : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp hre).add
          ((Complex.continuous_ofReal.comp (((continuous_const.sub (continuous_const.mul hs)).mul him).add
            ((continuous_const.mul hs).mul hyp))).mul continuous_const)
      convert hc using 1; ext sp; apply Complex.ext <;> simp
    have h2 : Continuous (fun sp : I × U₁ =>
        ((⟨(1 - (2 * (sp.1 : ℝ) - 1)) * sp.2.1.1.1.re,
          (1 - (2 * (sp.1 : ℝ) - 1)) * (Real.sqrt (R ^ 2 - sp.2.1.1.1.re ^ 2) / 2) +
          (2 * (sp.1 : ℝ) - 1) * (R / 2)⟩ : ℂ),
          (1 - (2 * (sp.1 : ℝ) - 1)) * sp.2.1.1.2)) := by
      have hu : Continuous (fun sp : I × U₁ => 2 * (sp.1 : ℝ) - 1) :=
        (continuous_const.mul hs).sub continuous_const
      have h1u : Continuous (fun sp : I × U₁ => 1 - (2 * (sp.1 : ℝ) - 1)) :=
        continuous_const.sub hu
      refine Continuous.prodMk ?_ (h1u.mul hz)
      have hc : Continuous (fun sp : I × U₁ =>
          (((1 - (2 * (sp.1 : ℝ) - 1)) * sp.2.1.1.1.re : ℝ) : ℂ) +
          ((((1 - (2 * (sp.1 : ℝ) - 1)) * (Real.sqrt (R ^ 2 - sp.2.1.1.1.re ^ 2) / 2) +
            (2 * (sp.1 : ℝ) - 1) * (R / 2)) : ℝ) : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp (h1u.mul hre)).add
          ((Complex.continuous_ofReal.comp ((h1u.mul hyp).add (hu.mul continuous_const))).mul continuous_const)
      convert hc using 1; ext sp; apply Complex.ext <;> simp
    refine continuousOn_univ.mp (ContinuousOn.if ?_ h1.continuousOn h2.continuousOn)
    intro sp hfr
    have hhalf : (sp.1 : ℝ) = 1 / 2 :=
      frontier_le_subset_eq (continuous_subtype_val.comp continuous_fst) continuous_const hfr.2
    apply Prod.ext
    · apply Complex.ext <;> simp [hhalf]
    · simp [hhalf]
  refine isSimplyConnected_of_contraction p₁ ⟨HFun, hH_cont⟩ ?_ ?_
  · intro y
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · dsimp [HFun]; rw [dif_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      apply Complex.ext <;> simp
    · dsimp [HFun]; rw [dif_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · intro y
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · dsimp [HFun]; rw [dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
      apply Complex.ext
      · norm_num [p₁]
      · simp [p₁]; ring
    · dsimp [HFun]; rw [dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
      dsimp [p₁]; ring

lemma stdLambda_Iout_conn {r : ℝ → ℝ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hr0 : r 0 = 0)
    (hr_pos : ∀ z ∈ Set.Ico (-ε) 0, 0 < r z)
    (hr_lt : ∀ z ∈ Set.Icc (-ε) 0, r z < R / 4) :
    IsPathConnected (StdIout r R ε) := by
  let X := StdLambdaComp r R ε
  let Iout := StdIout r R ε
  have hbase_mem : ((0 : ℂ), ε / 2) ∈ X :=
    ⟨by simpa using hR, by rw [abs_of_pos (by positivity)]; linarith, by rintro ⟨hz, _⟩; linarith⟩
  let base : X := ⟨(0, ε / 2), hbase_mem⟩
  have hbase_Iout : base ∈ Iout := Or.inl (by positivity)
  refine ⟨base, hbase_Iout, fun p hp => ?_⟩
  have hjoin_pos : ∀ q : X, 0 < q.1.2 → JoinedIn Iout base q := by
    intro q hqz
    refine ⟨{
      toFun := fun t => ⟨((t : ℝ) • q.1.1, (1 - (t : ℝ)) * (ε / 2) + (t : ℝ) * q.1.2), by
        have ht0 := t.2.1; have ht1 := t.2.2
        have hnorm : ‖(t : ℝ) • q.1.1‖ < R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
          nlinarith [q.2.1, norm_nonneg q.1.1]
        have hzp : 0 < (1 - (t : ℝ)) * (ε / 2) + (t : ℝ) * q.1.2 :=
          convex_gt ht0 ht1 (by positivity) hqz
        have hzlt : (1 - (t : ℝ)) * (ε / 2) + (t : ℝ) * q.1.2 < ε :=
          convex_lt ht0 ht1 (by linarith) (abs_lt.mp q.2.2.1).2
        exact ⟨hnorm, by rw [abs_of_pos hzp]; exact hzlt, by rintro ⟨h0, _⟩; linarith⟩⟩
      continuous_toFun := continuous_induced_rng.mpr
        (((continuous_subtype_val).smul continuous_const).prodMk
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)))
      source' := by apply Subtype.ext; apply Prod.ext <;> simp [base]
      target' := by apply Subtype.ext; apply Prod.ext <;> simp }, fun t => by
        left; dsimp only [Path.coe_mk_mk]; exact convex_gt t.2.1 t.2.2 (by positivity) hqz⟩
  rcases hp with hpz | hprx
  · exact hjoin_pos p hpz
  · by_cases hpz : 0 < p.1.2
    · exact hjoin_pos p hpz
    · push Not at hpz
      let sgn : ℝ := if 0 ≤ p.1.1.re then 1 else -1
      have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have hp_mem_Icc : p.1.2 ∈ Set.Icc (-ε) 0 := ⟨le_of_lt (abs_lt.mp p.2.2.1).1, hpz⟩
      have hrp_nn : 0 ≤ r p.1.2 := stdLambda_r_nonneg hr0 hr_pos hpz
      have hq1_mem : (⟨p.1.1.re, 0⟩, p.1.2) ∈ X := by
        have h1 : ‖(⟨p.1.1.re, 0⟩ : ℂ)‖ < R := by
          have := Complex.abs_re_le_norm p.1.1
          have h2 : ‖(⟨p.1.1.re, 0⟩ : ℂ)‖ = |p.1.1.re| := by
            rw [show (⟨p.1.1.re, 0⟩ : ℂ) = (p.1.1.re : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
          linarith [p.2.1]
        refine ⟨h1, p.2.2.1, ?_⟩
        rintro ⟨_, h2 | h3⟩
        · have := congrArg Complex.re h2; simp at this
          rw [this, abs_of_nonneg hrp_nn] at hprx; linarith
        · have := congrArg Complex.re h3; simp at this
          rw [this, abs_neg, abs_of_nonneg hrp_nn] at hprx; linarith
      let q1 : X := ⟨(⟨p.1.1.re, 0⟩, p.1.2), hq1_mem⟩
      have hq2_mem : (((sgn * (R / 2) : ℝ) : ℂ), p.1.2) ∈ X := by
        refine ⟨by rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul,
            abs_of_pos (by positivity)]; linarith, p.2.2.1, ?_⟩
        rintro ⟨_, h1 | h2⟩
        · have := congrArg Complex.re h1; simp at this
          have habs : |r p.1.2| = R / 2 := by
            rw [← this, abs_mul, hsgn_abs, one_mul, abs_of_pos (by positivity)]
          have hlt := hr_lt p.1.2 hp_mem_Icc
          rw [abs_of_nonneg hrp_nn] at habs; linarith
        · have := congrArg Complex.re h2; simp at this
          have habs : |r p.1.2| = R / 2 := by
            have : |-(r p.1.2)| = |sgn * (R / 2)| := congrArg abs this.symm
            simpa [abs_mul, hsgn_abs, abs_of_pos (show 0 < R / 2 by positivity)] using this
          have hlt := hr_lt p.1.2 hp_mem_Icc
          rw [abs_of_nonneg hrp_nn] at habs; linarith
      let q2 : X := ⟨(((sgn * (R / 2) : ℝ) : ℂ), p.1.2), hq2_mem⟩
      have hq3_mem : (((sgn * (R / 2) : ℝ) : ℂ), ε / 2) ∈ X := by
        refine ⟨by rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul,
            abs_of_pos (by positivity)]; linarith,
          by rw [abs_of_pos (by positivity)]; linarith,
          by rintro ⟨h0, _⟩; linarith⟩
      let q3 : X := ⟨(((sgn * (R / 2) : ℝ) : ℂ), ε / 2), hq3_mem⟩
      have hseg1 : JoinedIn Iout q1 p := by
        refine ⟨{
          toFun := fun t => ⟨(⟨p.1.1.re, (t : ℝ) * p.1.1.im⟩, p.1.2), by
            have hsq : p.1.1.re ^ 2 + ((t : ℝ) * p.1.1.im) ^ 2 < R ^ 2 := by
              have h0 : p.1.1.re ^ 2 + p.1.1.im ^ 2 < R ^ 2 := by
                have hns : ‖p.1.1‖ ^ 2 = p.1.1.re ^ 2 + p.1.1.im ^ 2 := by
                  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
                nlinarith [p.2.1, norm_nonneg p.1.1]
              have ht : (t : ℝ) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
              nlinarith [sq_nonneg p.1.1.im]
            have hnorm : ‖(⟨p.1.1.re, (t : ℝ) * p.1.1.im⟩ : ℂ)‖ < R := by
              have hns : ‖(⟨p.1.1.re, (t : ℝ) * p.1.1.im⟩ : ℂ)‖ ^ 2 =
                  p.1.1.re ^ 2 + ((t : ℝ) * p.1.1.im) ^ 2 := by
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
              nlinarith [norm_nonneg (⟨p.1.1.re, (t : ℝ) * p.1.1.im⟩ : ℂ)]
            refine ⟨hnorm, p.2.2.1, ?_⟩
            rintro ⟨_, h1 | h2⟩
            · have := congrArg Complex.re h1; simp at this
              rw [this, abs_of_nonneg hrp_nn] at hprx; linarith
            · have := congrArg Complex.re h2; simp at this
              rw [this, abs_neg, abs_of_nonneg hrp_nn] at hprx; linarith⟩
          continuous_toFun := continuous_induced_rng.mpr (by
            refine Continuous.prodMk ?_ continuous_const
            have hc : Continuous (fun t : I => ((p.1.1.re : ℂ) + (((t : ℝ) * p.1.1.im : ℝ) : ℂ) * Complex.I)) :=
              continuous_const.add ((Complex.continuous_ofReal.comp
                (continuous_subtype_val.mul continuous_const)).mul continuous_const)
            convert hc using 1; ext t; apply Complex.ext <;> simp)
          source' := by
            apply Subtype.ext; apply Prod.ext
            · apply Complex.ext <;> simp [q1]
            · rfl
          target' := by
            apply Subtype.ext; apply Prod.ext
            · apply Complex.ext <;> simp
            · rfl },
          fun _ => Or.inr hprx⟩
      have hseg2 : JoinedIn Iout q2 q1 := by
        have hre_sgn : |p.1.1.re| = sgn * p.1.1.re := by
          dsimp [sgn]; split_ifs with hge
          · rw [abs_of_nonneg hge, one_mul]
          · rw [abs_of_neg (lt_of_not_ge hge)]; ring
        refine ⟨{
          toFun := fun t =>
            let x : ℝ := (1 - (t : ℝ)) * (sgn * (R / 2)) + (t : ℝ) * p.1.1.re
            have h2 : sgn * x = (1 - (t : ℝ)) * (R / 2) + (t : ℝ) * |p.1.1.re| := by
              dsimp [x]; rw [hre_sgn]; dsimp [sgn]; split_ifs <;> ring
            have h3 : 0 < sgn * x := by
              rw [h2]; exact convex_gt t.2.1 t.2.2 (by positivity) (by linarith [hrp_nn])
            have h4 : |x| = sgn * x := by
              have := congrArg abs h2
              rw [abs_mul, hsgn_abs, one_mul,
                abs_of_pos (by linarith : 0 < (1 - (t : ℝ)) * (R / 2) + (t : ℝ) * |p.1.1.re|)] at this
              linarith
            have hx_abs_gt : r p.1.2 < |x| := by
              rw [h4, h2]
              have hlt := hr_lt p.1.2 hp_mem_Icc
              exact convex_gt t.2.1 t.2.2 (by linarith) hprx
            have hx_lt_R : |x| < R := by
              rw [h4, h2]
              have hre_lt : |p.1.1.re| < R := lt_of_le_of_lt (Complex.abs_re_le_norm p.1.1) p.2.1
              exact convex_lt t.2.1 t.2.2 (by linarith) hre_lt
            ⟨((x : ℂ), p.1.2), by
              refine ⟨by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx_lt_R, p.2.2.1, ?_⟩
              rintro ⟨_, h1 | h2'⟩
              · have := congrArg Complex.re h1; simp at this
                rw [this, abs_of_nonneg hrp_nn] at hx_abs_gt; linarith
              · have := congrArg Complex.re h2'; simp at this
                rw [this, abs_neg, abs_of_nonneg hrp_nn] at hx_abs_gt; linarith⟩
          continuous_toFun := continuous_induced_rng.mpr
            ((Complex.continuous_ofReal.comp (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const))).prodMk continuous_const)
          source' := by apply Subtype.ext; apply Prod.ext; simp [q2]; rfl
          target' := by apply Subtype.ext; apply Prod.ext; apply Complex.ext <;> simp [q1]; rfl },
          fun t => by
            right; dsimp only [Path.coe_mk_mk]; simp only [Complex.ofReal_re]
            have h2 : sgn * ((1 - (t : ℝ)) * (sgn * (R / 2)) + (t : ℝ) * p.1.1.re) =
                (1 - (t : ℝ)) * (R / 2) + (t : ℝ) * |p.1.1.re| := by
              rw [hre_sgn]; dsimp [sgn]; split_ifs <;> ring
            have hpos : 0 < (1 - (t : ℝ)) * (R / 2) + (t : ℝ) * |p.1.1.re| :=
              convex_gt t.2.1 t.2.2 (by positivity) (by linarith [hrp_nn])
            have h4 : |(1 - (t : ℝ)) * (sgn * (R / 2)) + (t : ℝ) * p.1.1.re| =
                (1 - (t : ℝ)) * (R / 2) + (t : ℝ) * |p.1.1.re| := by
              have := congrArg abs h2
              rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hpos] at this
              exact this
            rw [h4]
            have hlt := hr_lt p.1.2 hp_mem_Icc
            exact convex_gt t.2.1 t.2.2 (by linarith) hprx⟩
      have hseg3 : JoinedIn Iout q3 q2 := by
        refine ⟨{
          toFun := fun t =>
            let z' : ℝ := (1 - (t : ℝ)) * (ε / 2) + (t : ℝ) * p.1.2
            have hz'_abs : |z'| < ε := by
              have h1 := abs_lt.mp p.2.2.1
              rw [abs_lt]
              exact ⟨convex_gt t.2.1 t.2.2 (by linarith) h1.1,
                convex_lt t.2.1 t.2.2 (by linarith) h1.2⟩
            ⟨(((sgn * (R / 2) : ℝ) : ℂ), z'), by
              refine ⟨by rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul,
                  abs_of_pos (by positivity)]; linarith, hz'_abs, ?_⟩
              rintro ⟨hz0, h1 | h2⟩
              · have := congrArg Complex.re h1; simp at this
                have hlt := hr_lt z' ⟨le_of_lt (abs_lt.mp hz'_abs).1, hz0⟩
                have hnn : 0 ≤ r z' := by
                  rcases eq_or_lt_of_le hz0 with h0 | hlt'
                  · dsimp at h0; rw [h0, hr0]
                  · exact le_of_lt (hr_pos z' ⟨le_of_lt (abs_lt.mp hz'_abs).1, hlt'⟩)
                have habs : |r z'| = R / 2 := by
                  rw [← this, abs_mul, hsgn_abs, one_mul, abs_of_pos (by positivity)]
                rw [abs_of_nonneg hnn] at habs; linarith
              · have := congrArg Complex.re h2; simp at this
                have hlt := hr_lt z' ⟨le_of_lt (abs_lt.mp hz'_abs).1, hz0⟩
                have hnn : 0 ≤ r z' := by
                  rcases eq_or_lt_of_le hz0 with h0 | hlt'
                  · dsimp at h0; rw [h0, hr0]
                  · exact le_of_lt (hr_pos z' ⟨le_of_lt (abs_lt.mp hz'_abs).1, hlt'⟩)
                have habs : |r z'| = R / 2 := by
                  have h3 := congrArg abs this.symm
                  simpa [abs_mul, hsgn_abs, abs_of_pos (show 0 < R / 2 by positivity)] using h3
                rw [abs_of_nonneg hnn] at habs; linarith⟩
          continuous_toFun := continuous_induced_rng.mpr (continuous_const.prodMk
            (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const)))
          source' := by apply Subtype.ext; apply Prod.ext; rfl; simp [q3]
          target' := by apply Subtype.ext; apply Prod.ext; rfl; simp [q2] },
          fun t => by
            dsimp only [Path.coe_mk_mk]
            let z' : ℝ := (1 - (t : ℝ)) * (ε / 2) + (t : ℝ) * p.1.2
            by_cases hzp : 0 < z'
            · exact Or.inl hzp
            · push Not at hzp
              right
              change r z' < |(sgn * (R / 2) : ℝ)|
              rw [abs_mul, hsgn_abs, one_mul, abs_of_pos (by positivity)]
              have h1 := abs_lt.mp p.2.2.1
              have hlo' : -ε < z' := convex_gt t.2.1 t.2.2 (by linarith) h1.1
              have hlt := hr_lt z' ⟨le_of_lt hlo', hzp⟩
              linarith⟩
      exact ((hjoin_pos q3 (by positivity)).trans hseg3).trans (hseg2.trans hseg1)

lemma stdLambda_W_sc {r : ℝ → ℝ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hr_cont : ContinuousOn r (Set.Icc (-ε) 0))
    (hr0 : r 0 = 0)
    (hr_pos : ∀ z ∈ Set.Ico (-ε) 0, 0 < r z)
    (hr_lt : ∀ z ∈ Set.Icc (-ε) 0, r z < R / 4) :
    IsSimplyConnected (StdW r R ε) := by
  let X := StdLambdaComp r R ε
  let Iout := StdIout r R ε
  let U₁ := StdU1 r R ε
  let U₂ := StdU2 r R ε
  let W := StdW r R ε
  have ⟨_, hU₁_open, hU₂_open, _, _, _⟩ := stdLambda_open_and_cover (R := R) hε hr_cont hr0 hr_pos
  have hU₁_sc : IsSimplyConnected U₁ := stdLambda_U1_sc hR hε hr0 hr_pos
  have hIout_conn : IsPathConnected Iout := stdLambda_Iout_conn hR hε hr0 hr_pos hr_lt
  have hbase_mem : ((0 : ℂ), ε / 2) ∈ X :=
    ⟨by simpa using hR, by rw [abs_of_pos (by positivity)]; linarith, by rintro ⟨hz, _⟩; linarith⟩
  let base : X := ⟨(0, ε / 2), hbase_mem⟩
  have hbase_Iout : base ∈ Iout := Or.inl (by positivity)
  have hU₁₂_eq : U₁ ∩ U₂ = Iout := by
    ext p
    simp only [Set.mem_inter_iff, U₁, U₂, StdU1, StdU2, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · linarith
      · exact h2
      · exact h1
      · exact h1
    · intro h; exact ⟨Or.inr h, Or.inr h⟩
  have hU₁_pc : ∀ u : U₁, JoinedIn U₁ base u.1 := by
    intro u
    rcases u.2 with him | hiout
    · have hp_top_mem : (((R / 2 : ℝ) * Complex.I), ε / 2) ∈ X := by
        refine ⟨?_, by rw [abs_of_pos (by positivity)]; linarith, by rintro ⟨hz, _⟩; linarith⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
          Complex.norm_I, mul_one]; linarith
      let ptop : X := ⟨(((R / 2 : ℝ) * Complex.I), ε / 2), hp_top_mem⟩
      have hseg_a : JoinedIn U₁ base ptop := by
        refine ⟨{
          toFun := fun t => ⟨(((t : ℝ) * (R / 2) : ℝ) * Complex.I, ε / 2), by
            refine ⟨?_, by rw [abs_of_pos (by positivity)]; linarith, by rintro ⟨hz, _⟩; linarith⟩
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg t.2.1 (by positivity)), Complex.norm_I, mul_one]
            nlinarith [t.2.2]⟩
          continuous_toFun := continuous_induced_rng.mpr
            (((Complex.continuous_ofReal.comp (continuous_subtype_val.mul continuous_const)).mul
              continuous_const).prodMk continuous_const)
          source' := by apply Subtype.ext; apply Prod.ext <;> simp [base]
          target' := by apply Subtype.ext; apply Prod.ext <;> simp [ptop] },
          fun _ => Or.inr (Or.inl (by dsimp only [Path.coe_mk_mk]; positivity))⟩
      have hseg_b : JoinedIn U₁ ptop u.1 := by
        refine ⟨{
          toFun := fun t =>
            let w' : ℂ := ((1 - (t : ℝ) : ℝ) : ℂ) * ((R / 2 : ℝ) * Complex.I) + ((t : ℝ) : ℂ) * u.1.1.1
            let z' : ℝ := (1 - (t : ℝ)) * (ε / 2) + (t : ℝ) * u.1.1.2
            have hw'_im : 0 < w'.im := by
              dsimp [w']; simp; exact convex_gt t.2.1 t.2.2 (by positivity) him
            have hw'_ball : ‖w'‖ < R := by
              have hA : ‖((R / 2 : ℝ) * Complex.I)‖ < R := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
                  Complex.norm_I, mul_one]; linarith
              have htri := norm_add_le (((1 - (t : ℝ) : ℝ) : ℂ) * ((R / 2 : ℝ) * Complex.I))
                (((t : ℝ) : ℂ) * u.1.1.1)
              have h1 : ‖((1 - (t : ℝ) : ℝ) : ℂ) * ((R / 2 : ℝ) * Complex.I)‖ =
                  (1 - (t : ℝ)) * ‖((R / 2 : ℝ) * Complex.I)‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.2])]
              have h2 : ‖((t : ℝ) : ℂ) * u.1.1.1‖ = (t : ℝ) * ‖u.1.1.1‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
              rw [h1, h2] at htri
              exact lt_of_le_of_lt htri (convex_lt t.2.1 t.2.2 hA u.1.2.1)
            have hz'_abs : |z'| < ε := by
              have h1 := abs_lt.mp u.1.2.2.1
              rw [abs_lt]
              exact ⟨convex_gt t.2.1 t.2.2 (by linarith) h1.1,
                convex_lt t.2.1 t.2.2 (by linarith) h1.2⟩
            ⟨(w', z'), hw'_ball, hz'_abs, by
              rintro ⟨_, h1 | h2⟩ <;> (have := congrArg Complex.im ‹_›; simp at this; linarith)⟩
          continuous_toFun := continuous_induced_rng.mpr
            ((((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul continuous_const).add
              ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)).prodMk
              (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                (continuous_subtype_val.mul continuous_const)))
          source' := by apply Subtype.ext; apply Prod.ext <;> simp [ptop]
          target' := by apply Subtype.ext; apply Prod.ext <;> simp },
          fun t => by left; dsimp only [Path.coe_mk_mk]; simp; exact convex_gt t.2.1 t.2.2 (by positivity) him⟩
      exact hseg_a.trans hseg_b
    · rcases hIout_conn.joinedIn base hbase_Iout u.1 hiout with ⟨γ, hγ⟩
      exact ⟨γ, fun t => Or.inr (hγ t)⟩
  let conjX : X → X := fun p =>
    ⟨(starRingEnd ℂ p.1.1, p.1.2), by
      refine ⟨by simpa using p.2.1, p.2.2.1, ?_⟩
      rintro ⟨hz, h1 | h2⟩
      · apply p.2.2.2; refine ⟨hz, Or.inl ?_⟩
        have := congrArg (starRingEnd ℂ) h1; simpa using this
      · apply p.2.2.2; refine ⟨hz, Or.inr ?_⟩
        have := congrArg (starRingEnd ℂ) h2; simpa using this⟩
  have hconjX_cont : Continuous conjX :=
    continuous_induced_rng.mpr
      ((Complex.continuous_conj.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val))
  have hU₂_sc : IsSimplyConnected U₂ := by
    let conjFun : U₂ → U₁ := fun p => ⟨conjX p.1, by
      rcases p.2 with him | hiout
      · left; change -(p.1.1.1.im) > 0; linarith
      · right; simpa [conjX, Iout, StdIout] using hiout⟩
    let conjInv : U₁ → U₂ := fun p => ⟨conjX p.1, by
      rcases p.2 with him | hiout
      · left; change -(p.1.1.1.im) < 0; linarith
      · right; simpa [conjX, Iout, StdIout] using hiout⟩
    have hconj_cont : Continuous conjFun :=
      continuous_induced_rng.mpr (hconjX_cont.comp continuous_subtype_val)
    have hinv_cont : Continuous conjInv :=
      continuous_induced_rng.mpr (hconjX_cont.comp continuous_subtype_val)
    intro x p
    have h1 := hU₁_sc (conjFun x) (p.map hconj_cont)
    have h2 := h1.map ⟨conjInv, hinv_cont⟩
    have hinv_x : conjInv (conjFun x) = x := by
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> simp [conjFun, conjInv, conjX]
    have h3 := homotopic_cast h2 hinv_x.symm hinv_x.symm
    have h3l : ((p.map hconj_cont).map hinv_cont).cast hinv_x.symm hinv_x.symm = p := by
      ext t <;> simp [conjFun, conjInv, conjX]
    have h3r : ((Path.refl (conjFun x)).map hinv_cont).cast hinv_x.symm hinv_x.symm = Path.refl x := by
      ext t <;> simp [conjFun, conjInv, conjX]
    rw [h3l, h3r] at h3
    exact h3
  have hU₂_pc : ∀ u : U₂, JoinedIn U₂ base u.1 := by
    intro u
    have hu1 : conjX u.1 ∈ U₁ := by
      rcases u.2 with him | hiout
      · left; change -(u.1.1.1.im) > 0; linarith
      · right; simpa [conjX, Iout, StdIout] using hiout
    rcases hU₁_pc ⟨conjX u.1, hu1⟩ with ⟨γ, hγ⟩
    have hbase_fix : conjX base = base := by apply Subtype.ext; apply Prod.ext <;> simp [conjX, base]
    have hu_fix : conjX (conjX u.1) = u.1 := by apply Subtype.ext; apply Prod.ext <;> simp [conjX]
    refine ⟨(γ.map hconjX_cont).cast hbase_fix.symm hu_fix.symm, fun t => ?_⟩
    rcases hγ t with him | hiout
    · left; change -(γ t).1.1.im < 0; linarith
    · right; simpa [conjX, Iout, StdIout] using hiout
  let U₁W : Set W := {x : W | x.1 ∈ U₁}
  let U₂W : Set W := {x : W | x.1 ∈ U₂}
  have hU₁W_open : IsOpen U₁W := hU₁_open.preimage continuous_subtype_val
  have hU₂W_open : IsOpen U₂W := hU₂_open.preimage continuous_subtype_val
  have hcovW : U₁W ∪ U₂W = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]; exact x.2
  have hIout_in_W : Iout ⊆ W := fun x hx => Or.inl (Or.inr hx)
  have hinter_W : U₁W ∩ U₂W = Subtype.val ⁻¹' Iout := by
    ext x
    change x.1 ∈ U₁ ∩ U₂ ↔ x.1 ∈ Iout
    rw [hU₁₂_eq]
  have hconnW : IsPathConnected (U₁W ∩ U₂W) := by
    rw [hinter_W]
    rcases hIout_conn with ⟨x₀, hx₀, hjoin⟩
    refine ⟨⟨x₀, hIout_in_W hx₀⟩, hx₀, fun y hy => ?_⟩
    rcases hjoin hy with ⟨γ, hγ⟩
    exact ⟨{ toFun := fun t => ⟨γ t, hIout_in_W (hγ t)⟩
             continuous_toFun := γ.continuous.subtype_mk _
             source' := Subtype.ext γ.source
             target' := Subtype.ext γ.target }, hγ⟩
  let baseW : W := ⟨base, hIout_in_W hbase_Iout⟩
  have hbaseW_1 : baseW ∈ U₁W := Or.inr hbase_Iout
  have hbaseW_2 : baseW ∈ U₂W := Or.inr hbase_Iout
  have hbot : (⊥ : Subgroup (FundamentalGroup W baseW)) = ⊤ := by
    apply pi1_union_one_comp hU₁W_open hU₂W_open hcovW hbaseW_1 hbaseW_2 hconnW ⊥
    · intro g
      rcases exists_path_loopClass g with ⟨c, rfl⟩
      rw [pi1Map_loopClass]
      have hc1 : c.Homotopic (Path.refl (⟨baseW, hbaseW_1⟩ : U₁W)) := by
        let e : U₁W → U₁ := fun u => ⟨u.1.1, u.2⟩
        have he_cont : Continuous e :=
          continuous_induced_rng.mpr
            ((continuous_subtype_val : Continuous fun u : W => u.1).comp
              (continuous_subtype_val : Continuous fun u : U₁W => u.1))
        have hsc := hU₁_sc ⟨baseW.1, hbaseW_1⟩ (c.map he_cont)
        let e' : U₁ → U₁W := fun u => ⟨⟨u.1, Or.inl u.2⟩, u.2⟩
        have he'_cont : Continuous e' :=
          continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_subtype_val)
        have hmap := hsc.map ⟨e', he'_cont⟩
        have hcl : (c.map he_cont).map he'_cont = c := by ext t <;> rfl
        have hcr : (Path.refl (⟨baseW.1, hbaseW_1⟩ : U₁)).map he'_cont = Path.refl (⟨baseW, hbaseW_1⟩ : U₁W) := by
          ext t <;> rfl
        rw [hcl, hcr] at hmap
        exact hmap
      have h2 := hc1.map ⟨Subtype.val, continuous_subtype_val⟩
      rw [path_map_refl] at h2
      rw [loopClass_eq_of_homotopic h2, loopClass_refl]
      exact Subgroup.one_mem _
    · intro g
      rcases exists_path_loopClass g with ⟨c, rfl⟩
      rw [pi1Map_loopClass]
      have hc2 : c.Homotopic (Path.refl (⟨baseW, hbaseW_2⟩ : U₂W)) := by
        let e : U₂W → U₂ := fun u => ⟨u.1.1, u.2⟩
        have he_cont : Continuous e :=
          continuous_induced_rng.mpr
            ((continuous_subtype_val : Continuous fun u : W => u.1).comp
              (continuous_subtype_val : Continuous fun u : U₂W => u.1))
        have hsc := hU₂_sc ⟨baseW.1, hbaseW_2⟩ (c.map he_cont)
        let e' : U₂ → U₂W := fun u => ⟨⟨u.1, Or.inr u.2⟩, u.2⟩
        have he'_cont : Continuous e' :=
          continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_subtype_val)
        have hmap := hsc.map ⟨e', he'_cont⟩
        have hcl : (c.map he_cont).map he'_cont = c := by ext t <;> rfl
        have hcr : (Path.refl (⟨baseW.1, hbaseW_2⟩ : U₂)).map he'_cont = Path.refl (⟨baseW, hbaseW_2⟩ : U₂W) := by
          ext t <;> rfl
        rw [hcl, hcr] at hmap
        exact hmap
      have h2 := hc2.map ⟨Subtype.val, continuous_subtype_val⟩
      rw [path_map_refl] at h2
      rw [loopClass_eq_of_homotopic h2, loopClass_refl]
      exact Subgroup.one_mem _
  intro w p
  have hpath : ∃ α : Path baseW w, True := by
    rcases w.2 with hw1 | hw2
    · rcases hU₁_pc ⟨w.1, hw1⟩ with ⟨γ, hγ⟩
      exact ⟨{ toFun := fun t => ⟨γ t, Or.inl (hγ t)⟩
               continuous_toFun := γ.continuous.subtype_mk _
               source' := Subtype.ext γ.source
               target' := Subtype.ext γ.target }, trivial⟩
    · rcases hU₂_pc ⟨w.1, hw2⟩ with ⟨γ, hγ⟩
      exact ⟨{ toFun := fun t => ⟨γ t, Or.inr (hγ t)⟩
               continuous_toFun := γ.continuous.subtype_mk _
               source' := Subtype.ext γ.source
               target' := Subtype.ext γ.target }, trivial⟩
  rcases hpath with ⟨α, _⟩
  have hconj : loopClass (α.trans (p.trans α.symm)) = 1 := by
    have hm : loopClass (α.trans (p.trans α.symm)) ∈ (⊥ : Subgroup (FundamentalGroup W baseW)) := by
      rw [hbot]; trivial
    exact Subgroup.mem_bot.mp hm
  have hhom1 : (α.trans (p.trans α.symm)).Homotopic (Path.refl baseW) := by
    have hconj' : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.trans (p.trans α.symm))) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl baseW)) := hconj
    exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath hconj')
  have hhom2 : p.Homotopic ((α.symm.trans (α.trans (p.trans α.symm))).trans α) := by
    have ha : p.Homotopic ((Path.refl w).trans (p.trans (Path.refl w))) :=
      (Path.Homotopic.refl_trans p).symm.trans
        (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_refl p).symm)
    have hb : ((Path.refl w).trans (p.trans (Path.refl w))).Homotopic
        ((α.symm.trans α).trans (p.trans (α.symm.trans α))) :=
      Path.Homotopic.hcomp (Path.Homotopic.symm_trans α).symm
        (Path.Homotopic.hcomp (Path.Homotopic.refl p) (Path.Homotopic.symm_trans α).symm)
    have hc : ((α.symm.trans α).trans (p.trans (α.symm.trans α))).Homotopic
        ((α.symm.trans (α.trans (p.trans α.symm))).trans α) :=
      (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_assoc p α.symm α).symm).trans
        ((Path.Homotopic.trans_assoc (α.symm.trans α) (p.trans α.symm) α).symm.trans
          (Path.Homotopic.hcomp (Path.Homotopic.trans_assoc α.symm α (p.trans α.symm))
            (Path.Homotopic.refl α)))
    exact ha.trans (hb.trans hc)
  have hhom3 : ((α.symm.trans (α.trans (p.trans α.symm))).trans α).Homotopic (Path.refl w) :=
    (Path.Homotopic.hcomp
      ((Path.Homotopic.hcomp (Path.Homotopic.refl α.symm) hhom1).trans (Path.Homotopic.trans_refl α.symm))
      (Path.Homotopic.refl α)).trans (Path.Homotopic.symm_trans α)
  exact hhom2.trans hhom3

lemma stdLambda_U3_sc {r : ℝ → ℝ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hr_pos : ∀ z ∈ Set.Ico (-ε) 0, 0 < r z) :
    IsSimplyConnected (StdU3 r R ε) := by
  let X := StdLambdaComp r R ε
  let U₃ := StdU3 r R ε
  have hpt_mem : ((0 : ℂ), -(3 * ε / 4)) ∈ X := by
    refine ⟨by simpa using hR, by rw [abs_neg, abs_of_pos (by positivity)]; linarith, ?_⟩
    rintro ⟨_, h1 | h2⟩
    · have hpos := hr_pos (-(3 * ε / 4)) ⟨by linarith, by linarith⟩
      have := congrArg Complex.re h1; simp at this; linarith
    · have hpos := hr_pos (-(3 * ε / 4)) ⟨by linarith, by linarith⟩
      have := congrArg Complex.re h2; simp at this; linarith
  let p₃ : U₃ := ⟨⟨(0, -(3 * ε / 4)), hpt_mem⟩, by
    refine ⟨by linarith, ?_⟩
    simp [hr_pos (-(3 * ε / 4)) ⟨by linarith, by linarith⟩]⟩
  let H₃Fun : I × U₃ → U₃ := fun sp =>
    let s : ℝ := sp.1
    let w : ℂ := sp.2.1.1.1
    let z : ℝ := sp.2.1.1.2
    if hs : s ≤ 1 / 2 then
      let u := 1 - 2 * s
      let w' : ℂ := (u : ℂ) * w
      have hu0 : 0 ≤ u := by dsimp [u]; linarith
      have hu1 : u ≤ 1 := by dsimp [u]; linarith [sp.1.2.1]
      have hw'_ball : ‖w'‖ < R := by
        dsimp [w']; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
        nlinarith [sp.2.1.2.1, norm_nonneg w]
      have hw'_re : |w'.re| < r z := by
        have hre : w'.re = u * w.re := by dsimp [w']; simp
        rw [hre, abs_mul, abs_of_nonneg hu0]
        nlinarith [sp.2.2.2, abs_nonneg w.re]
      ⟨⟨(w', z), hw'_ball, sp.2.1.2.2.1, by
        rintro ⟨_, h1 | h2⟩
        · have hre := congrArg Complex.re h1; simp at hre
          have hnn := le_of_lt (hr_pos z ⟨le_of_lt (abs_lt.mp sp.2.1.2.2.1).1, sp.2.2.1⟩)
          rw [hre, abs_of_nonneg hnn] at hw'_re; linarith
        · have hre := congrArg Complex.re h2; simp at hre
          have hnn := le_of_lt (hr_pos z ⟨le_of_lt (abs_lt.mp sp.2.1.2.2.1).1, sp.2.2.1⟩)
          rw [hre, abs_neg, abs_of_nonneg hnn] at hw'_re; linarith⟩, ⟨sp.2.2.1, hw'_re⟩⟩
    else
      let u := 2 * s - 1
      let z' : ℝ := (1 - u) * z + u * (-(3 * ε / 4))
      have hu0 : 0 ≤ u := by dsimp [u]; linarith
      have hu1 : u ≤ 1 := by dsimp [u]; linarith [sp.1.2.2]
      have hz'_lo : -ε < z' := convex_gt hu0 hu1 (abs_lt.mp sp.2.1.2.2.1).1 (by linarith)
      have hz'_neg : z' < 0 := convex_lt hu0 hu1 sp.2.2.1 (by linarith)
      have hrz' : 0 < r z' := hr_pos z' ⟨le_of_lt hz'_lo, hz'_neg⟩
      ⟨⟨(0, z'), by simpa using hR, by rw [abs_lt]; exact ⟨hz'_lo, by linarith⟩, by
        rintro ⟨_, h1 | h2⟩
        · have := congrArg Complex.re h1; simp at this; linarith
        · have := congrArg Complex.re h2; simp at this; linarith⟩, ⟨hz'_neg, by simpa using hrz'⟩⟩
  have hH₃_cont : Continuous H₃Fun := by
    refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
    change Continuous (fun sp : I × U₃ => (H₃Fun sp).1.1)
    have hval : (fun sp : I × U₃ => (H₃Fun sp).1.1) = fun sp =>
        if (sp.1 : ℝ) ≤ 1 / 2 then (((1 - 2 * (sp.1 : ℝ) : ℝ) : ℂ) * sp.2.1.1.1, sp.2.1.1.2)
        else (0, (1 - (2 * (sp.1 : ℝ) - 1)) * sp.2.1.1.2 + (2 * (sp.1 : ℝ) - 1) * (-(3 * ε / 4))) := by
      ext sp <;> dsimp [H₃Fun] <;> split_ifs <;> rfl
    rw [hval]
    have hw : Continuous (fun sp : I × U₃ => sp.2.1.1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hz : Continuous (fun sp : I × U₃ => sp.2.1.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hs : Continuous (fun sp : I × U₃ => (sp.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h1 : Continuous (fun sp : I × U₃ => (((1 - 2 * (sp.1 : ℝ) : ℝ) : ℂ) * sp.2.1.1.1, sp.2.1.1.2)) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul hs))).mul hw).prodMk hz
    have h2 : Continuous (fun sp : I × U₃ =>
        ((0 : ℂ), (1 - (2 * (sp.1 : ℝ) - 1)) * sp.2.1.1.2 + (2 * (sp.1 : ℝ) - 1) * (-(3 * ε / 4)))) :=
      continuous_const.prodMk (((continuous_const.sub ((continuous_const.mul hs).sub continuous_const)).mul hz).add
        (((continuous_const.mul hs).sub continuous_const).mul continuous_const))
    refine continuousOn_univ.mp (ContinuousOn.if ?_ h1.continuousOn h2.continuousOn)
    intro sp hfr
    have hhalf : (sp.1 : ℝ) = 1 / 2 :=
      frontier_le_subset_eq (continuous_subtype_val.comp continuous_fst) continuous_const hfr.2
    apply Prod.ext <;> simp [hhalf]
  refine isSimplyConnected_of_contraction p₃ ⟨H₃Fun, hH₃_cont⟩ ?_ ?_
  · intro y
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · dsimp [H₃Fun]; rw [dif_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]; simp
    · dsimp [H₃Fun]; rw [dif_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · intro y
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · dsimp [H₃Fun]; rw [dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
    · dsimp [H₃Fun]; rw [dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]; dsimp [p₃]; ring

lemma stdLambda_pi1_gen {r : ℝ → ℝ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hr_cont : ContinuousOn r (Set.Icc (-ε) 0))
    (hr0 : r 0 = 0)
    (hr_pos : ∀ z ∈ Set.Ico (-ε) 0, 0 < r z)
    (hr_lt : ∀ z ∈ Set.Icc (-ε) 0, r z < R / 4) :
    let X := StdLambdaComp r R ε
    let qplus : X := ⟨((R / 2 : ℝ) * Complex.I, -(3 * ε / 4)), by
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
          Complex.norm_I, mul_one]; linarith
      · rw [abs_neg, abs_of_pos (by positivity)]; linarith
      · rintro ⟨_, h1 | h2⟩
        · have := congrArg Complex.im h1; simp at this; linarith
        · have := congrArg Complex.im h2; simp at this; linarith⟩
    ∃ ℓ : Path qplus qplus,
      (∀ t : I, (ℓ t).1.2 = -(3 * ε / 4)) ∧
      Subgroup.closure ({loopClass ℓ} : Set (FundamentalGroup X qplus)) = ⊤ := by
  intro X qplus
  let Iout := StdIout r R ε
  let W := StdW r R ε
  let U₃ := StdU3 r R ε
  let Cplus := StdCplus r R ε
  let Cminus := StdCminus r R ε
  have ⟨_, _, _, hW_open, hU₃_open, hcov_WU₃⟩ := stdLambda_open_and_cover (R := R) hε hr_cont hr0 hr_pos
  have hW_sc : IsSimplyConnected W := stdLambda_W_sc hR hε hr_cont hr0 hr_pos hr_lt
  have hU₃_sc : IsSimplyConnected U₃ := stdLambda_U3_sc hR hε hr_pos
  have hinter_WU₃ : W ∩ U₃ ⊆ Cplus ∪ Cminus := by
    rintro p ⟨hpW, hz, hxr⟩
    have hnotIout : p ∉ Iout := by rintro (hpz | hgt) <;> linarith
    rcases hpW with (him | hi) | (him | hi)
    · exact Or.inl ⟨hz, hxr, him⟩
    · exact absurd hi hnotIout
    · exact Or.inr ⟨hz, hxr, him⟩
    · exact absurd hi hnotIout
  have hCp_sub : Cplus ⊆ W ∩ U₃ := fun p ⟨hz, hxr, him⟩ => ⟨Or.inl (Or.inl him), hz, hxr⟩
  have hCm_sub : Cminus ⊆ W ∩ U₃ := fun p ⟨hz, hxr, him⟩ => ⟨Or.inr (Or.inl him), hz, hxr⟩
  let qminus : X := ⟨(-((R / 2 : ℝ) * Complex.I), -(3 * ε / 4)), by
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        Complex.norm_I, mul_one]; linarith
    · rw [abs_neg, abs_of_pos (by positivity)]; linarith
    · rintro ⟨_, h1 | h2⟩ <;> (have := congrArg Complex.im ‹_›; simp at this; linarith)⟩
  have hqplus_mem : qplus ∈ Cplus := by
    refine ⟨by dsimp [qplus]; linarith, ?_, by dsimp [qplus]; simp; positivity⟩
    dsimp [qplus]; simp [hr_pos (-(3 * ε / 4)) ⟨by linarith, by linarith⟩]
  have hqminus_mem : qminus ∈ Cminus := by
    refine ⟨by dsimp [qminus]; linarith, ?_, by dsimp [qminus]; simp; positivity⟩
    dsimp [qminus]; simp [hr_pos (-(3 * ε / 4)) ⟨by linarith, by linarith⟩]
  have hCp_conn : IsPathConnected Cplus := by
    refine ⟨qplus, hqplus_mem, fun p ⟨hpz, hpxr, hpim⟩ => ?_⟩
    have hp0_mem : (⟨0, p.1.1.im⟩, p.1.2) ∈ X := by
      have hnorm : ‖(⟨0, p.1.1.im⟩ : ℂ)‖ < R := by
        have h1 : ‖(⟨0, p.1.1.im⟩ : ℂ)‖ = |p.1.1.im| := by
          have : (⟨0, p.1.1.im⟩ : ℂ) = (p.1.1.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
          rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        linarith [Complex.abs_im_le_norm p.1.1, p.2.1]
      exact ⟨hnorm, p.2.2.1, by rintro ⟨_, h1 | h2⟩ <;> (have := congrArg Complex.im ‹_›; simp at this; linarith)⟩
    let p0 : X := ⟨(⟨0, p.1.1.im⟩, p.1.2), hp0_mem⟩
    have hseg_a : JoinedIn Cplus qplus p0 := by
      refine ⟨{
        toFun := fun t =>
          let y' : ℝ := (1 - (t : ℝ)) * (R / 2) + (t : ℝ) * p.1.1.im
          let z' : ℝ := (1 - (t : ℝ)) * (-(3 * ε / 4)) + (t : ℝ) * p.1.2
          have hy'_pos : 0 < y' := convex_gt t.2.1 t.2.2 (by positivity) hpim
          have hy'_lt : y' < R :=
            convex_lt t.2.1 t.2.2 (by linarith) (abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm p.1.1) p.2.1)).2
          have hz'_lo : -ε < z' := convex_gt t.2.1 t.2.2 (by linarith) (abs_lt.mp p.2.2.1).1
          have hz'_neg : z' < 0 := convex_lt t.2.1 t.2.2 (by linarith) hpz
          ⟨((y' : ℂ) * Complex.I, z'),
            by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy'_pos,
                Complex.norm_I, mul_one]; exact hy'_lt,
            by rw [abs_lt]; exact ⟨hz'_lo, by linarith⟩,
            by rintro ⟨_, h1 | h2⟩ <;> (have := congrArg Complex.im ‹_›; simp at this; linarith)⟩
        continuous_toFun := continuous_induced_rng.mpr
          (((Complex.continuous_ofReal.comp (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const))).mul continuous_const).prodMk
            (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const)))
        source' := by apply Subtype.ext; apply Prod.ext <;> simp [qplus]
        target' := by
          apply Subtype.ext; apply Prod.ext
          · apply Complex.ext <;> simp [p0]
          · simp [p0] },
        fun t => by
          dsimp only [Path.coe_mk_mk]
          have hz'_lo : -ε < (1 - (t : ℝ)) * (-(3 * ε / 4)) + (t : ℝ) * p.1.2 :=
            convex_gt t.2.1 t.2.2 (by linarith) (abs_lt.mp p.2.2.1).1
          have hz'_neg : (1 - (t : ℝ)) * (-(3 * ε / 4)) + (t : ℝ) * p.1.2 < 0 :=
            convex_lt t.2.1 t.2.2 (by linarith) hpz
          refine ⟨hz'_neg, ?_, by simp; exact convex_gt t.2.1 t.2.2 (by positivity) hpim⟩
          simpa using hr_pos _ ⟨le_of_lt hz'_lo, hz'_neg⟩⟩
    have hseg_b : JoinedIn Cplus p0 p := by
      refine ⟨{
        toFun := fun t =>
          let w' : ℂ := ⟨(t : ℝ) * p.1.1.re, p.1.1.im⟩
          have hnorm : ‖w'‖ < R := by
            have hsq : ((t : ℝ) * p.1.1.re) ^ 2 + p.1.1.im ^ 2 < R ^ 2 := by
              have h0 : p.1.1.re ^ 2 + p.1.1.im ^ 2 < R ^ 2 := by
                have hns : ‖p.1.1‖ ^ 2 = p.1.1.re ^ 2 + p.1.1.im ^ 2 := by
                  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
                nlinarith [p.2.1, norm_nonneg p.1.1]
              have ht : (t : ℝ) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
              nlinarith [sq_nonneg p.1.1.re]
            have hns : ‖w'‖ ^ 2 = ((t : ℝ) * p.1.1.re) ^ 2 + p.1.1.im ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [w', sq]
            nlinarith [norm_nonneg w']
          ⟨(w', p.1.2), hnorm, p.2.2.1,
            by rintro ⟨_, h1 | h2⟩ <;> (have := congrArg Complex.im ‹_›; simp [w'] at this; linarith)⟩
        continuous_toFun := continuous_induced_rng.mpr (by
          refine Continuous.prodMk ?_ continuous_const
          have hc : Continuous (fun t : I => (((t : ℝ) * p.1.1.re : ℝ) : ℂ) + (p.1.1.im : ℂ) * Complex.I) :=
            (Complex.continuous_ofReal.comp (continuous_subtype_val.mul continuous_const)).add continuous_const
          convert hc using 1; ext t; apply Complex.ext <;> simp)
        source' := by
          apply Subtype.ext; apply Prod.ext
          · apply Complex.ext <;> simp [p0]
          · rfl
        target' := by
          apply Subtype.ext; apply Prod.ext
          · apply Complex.ext <;> simp
          · rfl },
        fun t => by
          dsimp only [Path.coe_mk_mk]
          refine ⟨hpz, ?_, hpim⟩
          change |(t : ℝ) * p.1.1.re| < r p.1.2
          rw [abs_mul, abs_of_nonneg t.2.1]
          nlinarith [t.2.2, abs_nonneg p.1.1.re]⟩
    exact hseg_a.trans hseg_b
  have hCm_conn : IsPathConnected Cminus := by
    let conjX : X → X := fun p =>
      ⟨(starRingEnd ℂ p.1.1, p.1.2), by
        refine ⟨by simpa using p.2.1, p.2.2.1, ?_⟩
        rintro ⟨hz, h1 | h2⟩
        · apply p.2.2.2; refine ⟨hz, Or.inl ?_⟩
          have := congrArg (starRingEnd ℂ) h1; simpa using this
        · apply p.2.2.2; refine ⟨hz, Or.inr ?_⟩
          have := congrArg (starRingEnd ℂ) h2; simpa using this⟩
    have hconjX_cont : Continuous conjX :=
      continuous_induced_rng.mpr
        ((Complex.continuous_conj.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val))
    refine ⟨qminus, hqminus_mem, fun p ⟨hpz, hpxr, hpim⟩ => ?_⟩
    have hp_cp : conjX p ∈ Cplus := ⟨hpz, by simpa [conjX] using hpxr, by change -(p.1.1.im) > 0; linarith⟩
    rcases hCp_conn.joinedIn qplus hqplus_mem (conjX p) hp_cp with ⟨γ, hγ⟩
    have hq_fix : conjX qplus = qminus := by
      apply Subtype.ext; apply Prod.ext
      · change starRingEnd ℂ (((R / 2 : ℝ) : ℂ) * Complex.I) = -(((R / 2 : ℝ) : ℂ) * Complex.I)
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
      · rfl
    have hp_fix : conjX (conjX p) = p := by apply Subtype.ext; apply Prod.ext <;> simp [conjX]
    refine ⟨(γ.map hconjX_cont).cast hq_fix.symm hp_fix.symm, fun t => ?_⟩
    rcases hγ t with ⟨h1, h2, h3⟩
    exact ⟨h1, by simpa [conjX] using h2, by change -(γ t).1.1.im < 0; linarith⟩
  let α : Path qplus qminus :=
    { toFun := fun t =>
        let y : ℝ := (1 - 2 * (t : ℝ)) * (R / 2)
        have hy_abs : |y| ≤ R / 2 := by
          dsimp [y]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < R / 2)]
          have : |1 - 2 * (t : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2]
          nlinarith
        ⟨((y : ℂ) * Complex.I, -(3 * ε / 4)),
          by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; linarith,
          by rw [abs_neg, abs_of_pos (by positivity)]; linarith,
          by rintro ⟨_, h1 | h2⟩
             · have hpos := hr_pos (-(3 * ε / 4)) ⟨by linarith, by linarith⟩
               have := congrArg Complex.re h1; simp at this; linarith
             · have hpos := hr_pos (-(3 * ε / 4)) ⟨by linarith, by linarith⟩
               have := congrArg Complex.re h2; simp at this; linarith⟩
      continuous_toFun := continuous_induced_rng.mpr
        (((Complex.continuous_ofReal.comp ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul
          continuous_const)).mul continuous_const).prodMk continuous_const)
      source' := by apply Subtype.ext; apply Prod.ext; simp [qplus]; rfl
      target' := by apply Subtype.ext; apply Prod.ext; simp [qminus]; ring; rfl }
  have hα_U₃ : ∀ t, α t ∈ U₃ := fun _ =>
    ⟨by dsimp [α]; linarith, by dsimp [α]; simp [hr_pos (-(3 * ε / 4)) ⟨by linarith, by linarith⟩]⟩
  let β : Path qminus qplus :=
    { toFun := fun t =>
        let w : ℂ := ⟨(R / 2) * Real.sin (Real.pi * (t : ℝ)), -(R / 2) * Real.cos (Real.pi * (t : ℝ))⟩
        have hw_norm : ‖w‖ = R / 2 := by
          have hsq : ‖w‖ ^ 2 = (R / 2) ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            dsimp [w]
            have hsc := Real.sin_sq_add_cos_sq (Real.pi * (t : ℝ))
            calc
              (R / 2) * Real.sin (Real.pi * (t : ℝ)) * ((R / 2) * Real.sin (Real.pi * (t : ℝ))) +
                  -(R / 2) * Real.cos (Real.pi * (t : ℝ)) * (-(R / 2) * Real.cos (Real.pi * (t : ℝ)))
                = (R / 2) ^ 2 * (Real.sin (Real.pi * (t : ℝ)) ^ 2 + Real.cos (Real.pi * (t : ℝ)) ^ 2) := by ring
              _ = (R / 2) ^ 2 := by rw [hsc, mul_one]
          nlinarith [norm_nonneg w]
        ⟨(w, -(3 * ε / 4)),
          by rw [hw_norm]; linarith,
          by rw [abs_neg, abs_of_pos (by positivity)]; linarith,
          by rintro ⟨_, h1 | h2⟩
             · have hlt := hr_lt (-(3 * ε / 4)) ⟨by linarith, by linarith⟩
               have hnn := le_of_lt (hr_pos (-(3 * ε / 4)) ⟨by linarith, by linarith⟩)
               have hn : ‖w‖ = |r (-(3 * ε / 4))| := by
                 dsimp at h1; rw [h1, Complex.norm_real, Real.norm_eq_abs]
               rw [hw_norm, abs_of_nonneg hnn] at hn; linarith
             · have hlt := hr_lt (-(3 * ε / 4)) ⟨by linarith, by linarith⟩
               have hnn := le_of_lt (hr_pos (-(3 * ε / 4)) ⟨by linarith, by linarith⟩)
               have hn : ‖w‖ = |r (-(3 * ε / 4))| := by
                 dsimp at h2; rw [h2, norm_neg, Complex.norm_real, Real.norm_eq_abs]
               rw [hw_norm, abs_of_nonneg hnn] at hn; linarith⟩
      continuous_toFun := continuous_induced_rng.mpr (by
        refine Continuous.prodMk ?_ continuous_const
        have hc : Continuous (fun t : I =>
            (((R / 2) * Real.sin (Real.pi * (t : ℝ)) : ℝ) : ℂ) +
            ((-(R / 2) * Real.cos (Real.pi * (t : ℝ)) : ℝ) : ℂ) * Complex.I) :=
          (Complex.continuous_ofReal.comp (continuous_const.mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)))).add
          ((Complex.continuous_ofReal.comp (continuous_const.mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)))).mul continuous_const)
        convert hc using 1; ext t; apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, mul_one, sub_zero, add_zero, zero_add])
      source' := by
        apply Subtype.ext; apply Prod.ext
        · apply Complex.ext <;> simp [qminus]
        · rfl
      target' := by
        apply Subtype.ext; apply Prod.ext
        · apply Complex.ext <;> simp [qplus]
        · rfl }
  have hβ_W : ∀ t, β t ∈ W := by
    intro t
    by_cases hcos : Real.cos (Real.pi * (t : ℝ)) = 0
    · left; right; right
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * (t : ℝ))
      have hsin1 : |Real.sin (Real.pi * (t : ℝ))| = 1 := by
        have hsq : Real.sin (Real.pi * (t : ℝ)) ^ 2 = 1 := by nlinarith
        nlinarith [sq_abs (Real.sin (Real.pi * (t : ℝ))), abs_nonneg (Real.sin (Real.pi * (t : ℝ)))]
      have hre : |(β t).1.1.re| = R / 2 := by
        change |(R / 2) * Real.sin (Real.pi * (t : ℝ))| = R / 2
        rw [abs_mul, abs_of_pos (by positivity), hsin1, mul_one]
      have hβz : (β t).1.2 = -(3 * ε / 4) := rfl
      rw [hre, hβz]
      have hlt := hr_lt (-(3 * ε / 4)) ⟨by linarith, by linarith⟩
      linarith
    · rcases lt_or_gt_of_ne hcos with hc_neg | hc_pos
      · left; left; change 0 < -(R / 2) * Real.cos (Real.pi * (t : ℝ)); nlinarith
      · right; left; change -(R / 2) * Real.cos (Real.pi * (t : ℝ)) < 0; nlinarith
  refine ⟨α.trans β, ?_, ?_⟩
  · intro t
    rw [Path.trans_apply]; split_ifs <;> rfl
  · exact pi1_union_two_comp hW_open hU₃_open hcov_WU₃ hW_sc hU₃_sc
      hinter_WU₃ hCp_sub hCm_sub hCp_conn hCm_conn hqplus_mem hqminus_mem α hα_U₃ β hβ_W

end StdLambda

section CuspModel

open scoped unitInterval

-- Section 1: Continuous argument lifting for nonvanishing complex curves on [-ε, 0)
lemma mem_slitPlane_of_norm_sub_one_lt_one {z : ℂ} (h : ‖z - 1‖ < 1) :
    z ∈ Complex.slitPlane := by
  left
  have hre : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm (z - 1)
  have h1 : (z - 1).re = z.re - 1 := by simp
  have hlt : |z.re - 1| < 1 := lt_of_le_of_lt (by simpa [h1] using hre) h
  linarith [(abs_lt.mp hlt).1]

lemma exists_arg_lift_Icc {d : ℝ → ℂ} {a b θ₀ : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn d (Set.Icc a b))
    (hne : ∀ z ∈ Set.Icc a b, d z ≠ 0)
    (hinit : (‖d a‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)) = d a) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc a b) ∧ θ a = θ₀ ∧
      ∀ z ∈ Set.Icc a b, (‖d z‖ : ℂ) * Complex.exp (Complex.I * (θ z : ℂ)) = d z := by
  -- Minimum norm m > 0 on compact [a, b]
  have hnorm_cont : ContinuousOn (fun z => ‖d z‖) (Set.Icc a b) :=
    continuous_norm.comp_continuousOn hcont
  rcases isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab⟩ hnorm_cont with ⟨zmin, hzmin, hmin⟩
  have hm_pos : 0 < ‖d zmin‖ := norm_pos_iff.mpr (hne zmin hzmin)
  -- Uniform continuity of d on [a, b]
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hu
  rcases hu (‖d zmin‖ / 2) (by positivity) with ⟨η, hη, hη_spec⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / η + 1)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have : 0 ≤ (b - a) / η := div_nonneg (sub_nonneg.mpr hab) (le_of_lt hη)
    simp at hN; linarith
  have hstep_lt : (b - a) / (N : ℝ) < η := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have h1 : (b - a) / η < (N : ℝ) := by linarith
    have h2 := (div_lt_iff₀ hη).mp h1
    linarith
  let t (k : ℕ) : ℝ := a + (k : ℝ) * ((b - a) / (N : ℝ))
  have ht_mem : ∀ k ≤ N, t k ∈ Set.Icc a b := by
    intro k hk
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have h1 : 0 ≤ (k : ℝ) * ((b - a) / (N : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg k) (div_nonneg (sub_nonneg.mpr hab) (le_of_lt hN0))
    have h2 : (k : ℝ) * ((b - a) / (N : ℝ)) ≤ b - a := by
      have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
      calc
        (k : ℝ) * ((b - a) / (N : ℝ)) ≤ (N : ℝ) * ((b - a) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hk' (div_nonneg (sub_nonneg.mpr hab) (le_of_lt hN0))
        _ = b - a := mul_div_cancel₀ _ (ne_of_gt hN0)
    exact ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have ht_mono : ∀ k : ℕ, t k ≤ t (k + 1) := by
    intro k; dsimp [t]; push_cast
    have : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
    linarith
  have ht_zero : t 0 = a := by simp [t]
  have ht_N : t N = b := by
    dsimp [t]; rw [mul_div_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr hN_pos))]; ring
  -- Induction on k ≤ N
  have hrec : ∀ k : ℕ, k ≤ N →
      ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc a (t k)) ∧ θ a = θ₀ ∧
        ∀ z ∈ Set.Icc a (t k), (‖d z‖ : ℂ) * Complex.exp (Complex.I * (θ z : ℂ)) = d z := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => θ₀, continuousOn_const, rfl, fun z hz => ?_⟩
      rw [ht_zero] at hz
      have hza : z = a := le_antisymm hz.2 hz.1
      rw [hza]; exact hinit
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨θk, hθk_cont, hθk_a, hθk_eq⟩
      let θ' : ℝ → ℝ := fun z =>
        if z ≤ t k then θk z else θk (t k) + Complex.arg (d z / d (t k))
      have htk_mem : t k ∈ Set.Icc a b := ht_mem k (by omega)
      have htk1_mem : t (k + 1) ∈ Set.Icc a b := ht_mem (k + 1) hk
      have hslit : ∀ z ∈ Set.Icc (t k) (t (k + 1)), d z / d (t k) ∈ Complex.slitPlane := by
        intro z hz
        have hz_ab : z ∈ Set.Icc a b := ⟨le_trans htk_mem.1 hz.1, le_trans hz.2 htk1_mem.2⟩
        have hdist : dist z (t k) < η := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
          have hdiff : t (k + 1) - t k = (b - a) / (N : ℝ) := by dsimp [t]; push_cast; ring
          linarith [hz.2]
        have hdz : ‖d z - d (t k)‖ < ‖d zmin‖ / 2 := by
          simpa [dist_eq_norm] using hη_spec z hz_ab (t k) htk_mem hdist
        have hdtk_ge : ‖d zmin‖ ≤ ‖d (t k)‖ := hmin htk_mem
        have hdtk_pos : 0 < ‖d (t k)‖ := lt_of_lt_of_le hm_pos hdtk_ge
        refine mem_slitPlane_of_norm_sub_one_lt_one ?_
        have hsub : d z / d (t k) - 1 = (d z - d (t k)) / d (t k) := by
          have hne0 : d (t k) ≠ 0 := hne _ htk_mem
          field_simp
        rw [hsub, norm_div, div_lt_one hdtk_pos]
        linarith
      have hcont_right : ContinuousOn (fun z => θk (t k) + Complex.arg (d z / d (t k)))
          (Set.Icc (t k) (t (k + 1))) := by
        refine continuousOn_const.add ?_
        intro z hz
        have hz_ab : z ∈ Set.Icc a b := ⟨le_trans htk_mem.1 hz.1, le_trans hz.2 htk1_mem.2⟩
        have hdiv_cont : ContinuousWithinAt (fun w => d w / d (t k)) (Set.Icc (t k) (t (k + 1))) z :=
          (hcont.mono (fun w hw => ⟨le_trans htk_mem.1 hw.1, le_trans hw.2 htk1_mem.2⟩) z hz).div_const _
        exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun w => d w / d (t k))
          (Complex.continuousAt_arg (hslit z hz)) hdiv_cont
      have hcont_θ' : ContinuousOn θ' (Set.Icc a (t (k + 1))) := by
        have hunion : Set.Icc a (t (k + 1)) = Set.Icc a (t k) ∪ Set.Icc (t k) (t (k + 1)) := by
          ext z; simp only [Set.mem_Icc, Set.mem_union]
          constructor
          · rintro ⟨h1, h2⟩
            rcases le_total z (t k) with hle | hge
            · exact Or.inl ⟨h1, hle⟩
            · exact Or.inr ⟨hge, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, le_trans h2 (ht_mono k)⟩
            · exact ⟨le_trans htk_mem.1 h1, h2⟩
        rw [hunion]
        have hagree1 : Set.EqOn θ' θk (Set.Icc a (t k)) := fun z hz => by
          dsimp [θ']; rw [if_pos hz.2]
        have hagree2 : Set.EqOn θ' (fun z => θk (t k) + Complex.arg (d z / d (t k)))
            (Set.Icc (t k) (t (k + 1))) := by
          intro z hz
          dsimp [θ']
          split_ifs with hle
          · have heq : z = t k := le_antisymm hle hz.1
            rw [heq, div_self (hne _ htk_mem), Complex.arg_one, add_zero]
          · rfl
        have h1 : ContinuousOn θ' (Set.Icc a (t k)) := hθk_cont.congr hagree1
        have h2 : ContinuousOn θ' (Set.Icc (t k) (t (k + 1))) := hcont_right.congr hagree2
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      refine ⟨θ', hcont_θ', ?_, ?_⟩
      · dsimp [θ']; rw [if_pos htk_mem.1]; exact hθk_a
      · intro z hz
        dsimp [θ']
        split_ifs with hle
        · exact hθk_eq z ⟨hz.1, hle⟩
        · push Not at hle
          have htk_in : t k ∈ Set.Icc a (t k) := ⟨htk_mem.1, le_rfl⟩
          have hprev := hθk_eq (t k) htk_in
          have hne0 : d (t k) ≠ 0 := hne _ htk_mem
          have hnorm0 : (‖d (t k)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne0)
          have harg_eq := Complex.norm_mul_exp_arg_mul_I (d z / d (t k))
          have hmul_exp : Complex.exp (Complex.I * ((θk (t k) + Complex.arg (d z / d (t k)) : ℝ) : ℂ)) =
              Complex.exp (Complex.I * (θk (t k) : ℂ)) *
              Complex.exp ((Complex.arg (d z / d (t k)) : ℂ) * Complex.I) := by
            push_cast
            rw [← Complex.exp_add]
            congr 1; ring
          rw [hmul_exp]
          have hnorm_div : (‖d z‖ : ℂ) = (‖d (t k)‖ : ℂ) * (‖d z / d (t k)‖ : ℂ) := by
            rw [norm_div, Complex.ofReal_div, mul_div_cancel₀ _ hnorm0]
          calc
            (‖d z‖ : ℂ) * (Complex.exp (Complex.I * (θk (t k) : ℂ)) *
                Complex.exp ((Complex.arg (d z / d (t k)) : ℂ) * Complex.I))
              = ((‖d (t k)‖ : ℂ) * Complex.exp (Complex.I * (θk (t k) : ℂ))) *
                ((‖d z / d (t k)‖ : ℂ) * Complex.exp ((Complex.arg (d z / d (t k)) : ℂ) * Complex.I)) := by
                  rw [hnorm_div]; ring
            _ = d (t k) * (d z / d (t k)) := by rw [hprev, harg_eq]
            _ = d z := mul_div_cancel₀ _ hne0
  rcases hrec N le_rfl with ⟨θ, hcontθ, haθ, heqθ⟩
  rw [ht_N] at hcontθ heqθ
  exact ⟨θ, hcontθ, haθ, heqθ⟩

lemma exists_continuous_arg_lift {d : ℝ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hcont : ContinuousOn d (Set.Ico (-ε) 0))
    (hne : ∀ z ∈ Set.Ico (-ε) 0, d z ≠ 0) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Ico (-ε) 0) ∧
      ∀ z ∈ Set.Ico (-ε) 0, (‖d z‖ : ℂ) * Complex.exp (Complex.I * (θ z : ℂ)) = d z := by
  classical
  -- Dyadic sequence a_n = -ε / 2^n converging to 0⁻
  let a (n : ℕ) : ℝ := -ε / (2 ^ n : ℝ)
  have ha_neg : ∀ n, a n < 0 := fun n => div_neg_of_neg_of_pos (by linarith) (by positivity)
  have ha_ge : ∀ n, -ε ≤ a n := fun n => by
    dsimp [a]
    have h1 : (1 : ℝ) ≤ (2 ^ n : ℝ) := one_le_pow₀ (by norm_num)
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    rw [le_div_iff₀ hpos]; nlinarith
  have ha_mono : ∀ n, a n < a (n + 1) := fun n => by
    dsimp [a]
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    have hpos1 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    rw [div_lt_div_iff₀ hpos hpos1, pow_succ]
    nlinarith
  have ha_le_mono : Monotone a := monotone_nat_of_le_succ fun n => le_of_lt (ha_mono n)
  have ha_sub : ∀ n, Set.Icc (-ε) (a n) ⊆ Set.Ico (-ε) 0 := fun n z hz =>
    ⟨hz.1, lt_of_le_of_lt hz.2 (ha_neg n)⟩
  -- Construct extending chain of continuous lifts Θ_n on [-ε, a n]
  let Pack (n : ℕ) := { θ : ℝ → ℝ // ContinuousOn θ (Set.Icc (-ε) (a n)) ∧
    ∀ z ∈ Set.Icc (-ε) (a n), (‖d z‖ : ℂ) * Complex.exp (Complex.I * (θ z : ℂ)) = d z }
  have hstep : ∀ n (pn : Pack n), { p : Pack (n + 1) // ∀ z ≤ a n, p.1 z = pn.1 z } := by
    intro n pn
    have hsub_seg : Set.Icc (a n) (a (n + 1)) ⊆ Set.Ico (-ε) 0 := fun z hz =>
      ⟨le_trans (ha_ge n) hz.1, lt_of_le_of_lt hz.2 (ha_neg (n + 1))⟩
    have hinit : (‖d (a n)‖ : ℂ) * Complex.exp (Complex.I * (pn.1 (a n) : ℂ)) = d (a n) :=
      pn.2.2 (a n) ⟨ha_ge n, le_rfl⟩
    have hex := exists_arg_lift_Icc (le_of_lt (ha_mono n)) (hcont.mono hsub_seg)
      (fun z hz => hne z (hsub_seg hz)) hinit
    let φ := Classical.choose hex
    have hφ := Classical.choose_spec hex
    let θ' : ℝ → ℝ := fun z => if z ≤ a n then pn.1 z else φ z
    have hcont' : ContinuousOn θ' (Set.Icc (-ε) (a (n + 1))) := by
      have hunion : Set.Icc (-ε) (a (n + 1)) = Set.Icc (-ε) (a n) ∪ Set.Icc (a n) (a (n + 1)) := by
        ext z; simp only [Set.mem_Icc, Set.mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          rcases le_total z (a n) with hle | hge
          · exact Or.inl ⟨h1, hle⟩
          · exact Or.inr ⟨hge, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, le_trans h2 (le_of_lt (ha_mono n))⟩
          · exact ⟨le_trans (ha_ge n) h1, h2⟩
      rw [hunion]
      have h1 : ContinuousOn θ' (Set.Icc (-ε) (a n)) :=
        pn.2.1.congr fun z hz => by dsimp [θ']; rw [if_pos hz.2]
      have h2 : ContinuousOn θ' (Set.Icc (a n) (a (n + 1))) :=
        hφ.1.congr fun z hz => by
          dsimp [θ']; split_ifs with hle
          · have heq : z = a n := le_antisymm hle hz.1
            rw [heq, hφ.2.1]
          · rfl
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    have heq' : ∀ z ∈ Set.Icc (-ε) (a (n + 1)),
        (‖d z‖ : ℂ) * Complex.exp (Complex.I * (θ' z : ℂ)) = d z := by
      intro z hz
      dsimp [θ']; split_ifs with hle
      · exact pn.2.2 z ⟨hz.1, hle⟩
      · exact hφ.2.2 z ⟨le_of_not_ge hle, hz.2⟩
    exact ⟨⟨θ', hcont', heq'⟩, fun z hz => by dsimp [θ']; rw [if_pos hz]⟩
  have hbase : Pack 0 := by
    refine ⟨fun _ => Complex.arg (d (-ε)), continuousOn_const, fun z hz => ?_⟩
    have ha0 : a 0 = -ε := by simp [a]
    rw [ha0] at hz
    have hze : z = -ε := le_antisymm hz.2 hz.1
    rw [hze, mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I (d (-ε))
  let chain : ∀ n : ℕ, Pack n := Nat.rec hbase (fun n pn => (hstep n pn).1)
  have hchain_succ : ∀ n (z : ℝ), z ≤ a n → (chain (n + 1)).1 z = (chain n).1 z :=
    fun n z hz => (hstep n (chain n)).2 z hz
  have hchain_agree : ∀ {m n : ℕ}, m ≤ n → ∀ z ≤ a m, (chain n).1 z = (chain m).1 z := by
    intro m n hmn
    induction n with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; intro _ _; rfl
    | succ k ih =>
      intro z hz
      by_cases hmk : m = k + 1
      · subst hmk; rfl
      · have hle : m ≤ k := by omega
        rw [hchain_succ k z (le_trans hz (ha_le_mono hle)), ih hle z hz]
  have hex_gt : ∀ z < (0 : ℝ), ∃ n : ℕ, z < a n := by
    intro z hz
    obtain ⟨n, hn⟩ := exists_nat_gt (ε / (-z))
    refine ⟨n, ?_⟩
    have h2 : (n : ℝ) < (2 ^ n : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    have hpow : ε / (-z) < (2 ^ n : ℝ) := lt_trans hn h2
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    have hmul := (div_lt_iff₀ (show 0 < -z by linarith)).mp hpow
    dsimp [a]
    rw [lt_div_iff₀ hpos]
    linarith
  let θ : ℝ → ℝ := fun z =>
    if hz : z < 0 then (chain (Nat.find (hex_gt z hz))).1 z else 0
  have hθ_eq_chain : ∀ n (z : ℝ), z < a n → θ z = (chain n).1 z := by
    intro n z hzn
    have hz0 : z < 0 := lt_trans hzn (ha_neg n)
    dsimp [θ]; rw [dif_pos hz0]
    let m := Nat.find (hex_gt z hz0)
    have hm_gt : z < a m := Nat.find_spec (hex_gt z hz0)
    rcases le_total m n with hle | hge
    · exact (hchain_agree hle z (le_of_lt hm_gt)).symm
    · exact hchain_agree hge z (le_of_lt hzn)
  refine ⟨θ, ?_, ?_⟩
  · intro z₀ hz₀
    rcases hex_gt z₀ hz₀.2 with ⟨n, hzn⟩
    have hcont_n : ContinuousWithinAt (chain n).1 (Set.Icc (-ε) (a n)) z₀ :=
      (chain n).2.1 z₀ ⟨hz₀.1, le_of_lt hzn⟩
    have hnhds : Set.Ico (-ε) (a n) ∈ nhdsWithin z₀ (Set.Ico (-ε) 0) := by
      have hopen : IsOpen (Set.Iio (a n)) := isOpen_Iio
      have hmem : Set.Iio (a n) ∈ nhds z₀ := hopen.mem_nhds hzn
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ico (-ε) 0) hmem) ?_
      intro z ⟨hz1, hz2⟩
      exact ⟨hz1.1, hz2⟩
    have hsub : Set.Ico (-ε) (a n) ⊆ Set.Icc (-ε) (a n) := fun z hz => ⟨hz.1, le_of_lt hz.2⟩
    have hcw : ContinuousWithinAt (chain n).1 (Set.Ico (-ε) (a n)) z₀ := hcont_n.mono hsub
    have hcw_ico : ContinuousWithinAt (chain n).1 (Set.Ico (-ε) 0) z₀ :=
      hcw.mono_of_mem_nhdsWithin hnhds
    refine hcw_ico.congr_of_eventuallyEq ?_ (hθ_eq_chain n z₀ hzn)
    filter_upwards [hnhds] with z hz
    exact hθ_eq_chain n z hz.2
  · intro z hz
    rcases hex_gt z hz.2 with ⟨n, hzn⟩
    rw [hθ_eq_chain n z hzn]
    exact (chain n).2.2 z ⟨hz.1, le_of_lt hzn⟩

-- Section 2: Radial unwinding homeomorphism on B(0, R) × (-ε, ε)
noncomputable def radCutoff (r ρ : ℝ) : ℝ :=
  max 0 (min 1 (2 - ρ / r))

lemma radCutoff_eq_one {r ρ : ℝ} (hr : 0 < r) (hρ : ρ ≤ r) : radCutoff r ρ = 1 := by
  dsimp [radCutoff]
  have h1 : 1 ≤ 2 - ρ / r := by
    have : ρ / r ≤ 1 := (div_le_one hr).mpr hρ
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma radCutoff_eq_zero {r ρ : ℝ} (hr : 0 < r) (hρ : 2 * r ≤ ρ) : radCutoff r ρ = 0 := by
  dsimp [radCutoff]
  have h1 : 2 - ρ / r ≤ 0 := by
    have : 2 ≤ ρ / r := (le_div_iff₀ hr).mpr (by linarith)
    linarith
  rw [min_eq_right (le_trans h1 zero_le_one), max_eq_left h1]

lemma norm_exp_I_mul_real (φ : ℝ) : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

-- Height-preserving radial rotation on ℂ × ℝ for a given continuous angle θ on [-ε, 0)
noncomputable def radRotFun (r θ : ℝ → ℝ) (s : ℝ) (wz : ℂ × ℝ) : ℂ × ℝ :=
  if wz.2 < 0 then
    (Complex.exp (Complex.I * ((s * radCutoff (r wz.2) ‖wz.1‖ * θ wz.2 : ℝ) : ℂ)) * wz.1, wz.2)
  else wz

lemma radRotFun_norm (r θ : ℝ → ℝ) (s : ℝ) (wz : ℂ × ℝ) :
    ‖(radRotFun r θ s wz).1‖ = ‖wz.1‖ := by
  dsimp [radRotFun]
  split_ifs
  · rw [norm_mul, norm_exp_I_mul_real, one_mul]
  · rfl

lemma radRotFun_snd (r θ : ℝ → ℝ) (s : ℝ) (wz : ℂ × ℝ) :
    (radRotFun r θ s wz).2 = wz.2 := by
  dsimp [radRotFun]; split_ifs <;> rfl

lemma radRotFun_comp_neg (r θ : ℝ → ℝ) (s : ℝ) (wz : ℂ × ℝ) :
    radRotFun r θ (-s) (radRotFun r θ s wz) = wz := by
  ext
  · dsimp [radRotFun]
    split_ifs with h1
    · rw [norm_mul, norm_exp_I_mul_real, one_mul, ← mul_assoc, ← Complex.exp_add]
      have h0 : Complex.I * ((-s * radCutoff (r wz.2) ‖wz.1‖ * θ wz.2 : ℝ) : ℂ) +
          Complex.I * ((s * radCutoff (r wz.2) ‖wz.1‖ * θ wz.2 : ℝ) : ℂ) = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero, one_mul]
    · rfl
  · rw [radRotFun_snd, radRotFun_snd]

lemma radRotFun_continuousOn {r θ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hr_cont : ContinuousOn r (Set.Icc (-ε) 0))
    (hr0 : r 0 = 0)
    (hr_pos : ∀ z ∈ Set.Ico (-ε) 0, 0 < r z)
    (hθ_cont : ContinuousOn θ (Set.Ico (-ε) 0))
    (s : ℝ) :
    ContinuousOn (radRotFun r θ s) {wz : ℂ × ℝ | -ε < wz.2 ∧ wz.2 < ε} := by
  intro wz₀ ⟨hlo, hhi⟩
  let Dom : Set (ℂ × ℝ) := {wz : ℂ × ℝ | -ε < wz.2 ∧ wz.2 < ε}
  have hDom_open : IsOpen Dom :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  rw [continuousWithinAt_iff_continuousAt (hDom_open.mem_nhds ⟨hlo, hhi⟩)]
  rcases lt_trichotomy wz₀.2 0 with hlt | heq | hgt
  · -- Case z₀ < 0: open neighborhood {(-ε < z) ∧ (z < 0)}
    have hnb : {wz : ℂ × ℝ | -ε < wz.2 ∧ wz.2 < 0} ∈ nhds wz₀ :=
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨hlo, hlt⟩
    have hr_at : ContinuousAt r wz₀.2 :=
      (hr_cont wz₀.2 ⟨le_of_lt hlo, le_of_lt hlt⟩).continuousAt
        (Icc_mem_nhds hlo hlt)
    have hθ_at : ContinuousAt θ wz₀.2 :=
      (hθ_cont wz₀.2 ⟨le_of_lt hlo, hlt⟩).continuousAt
        (Ico_mem_nhds hlo hlt)
    have hr_ne : r wz₀.2 ≠ 0 := ne_of_gt (hr_pos wz₀.2 ⟨le_of_lt hlo, hlt⟩)
    have hphi_at : ContinuousAt (fun wz : ℂ × ℝ => s * radCutoff (r wz.2) ‖wz.1‖ * θ wz.2) wz₀ := by
      unfold radCutoff
      have hdiv : ContinuousAt (fun wz : ℂ × ℝ => ‖wz.1‖ / r wz.2) wz₀ :=
        (continuous_norm.comp continuous_fst).continuousAt.div
          (hr_at.comp continuous_snd.continuousAt) hr_ne
      have hcut : ContinuousAt (fun wz : ℂ × ℝ => max 0 (min 1 (2 - ‖wz.1‖ / r wz.2))) wz₀ :=
        continuousAt_const.max (continuousAt_const.min (continuousAt_const.sub hdiv))
      exact (continuousAt_const.mul hcut).mul (hθ_at.comp continuous_snd.continuousAt)
    have hf_at : ContinuousAt
        (fun wz : ℂ × ℝ =>
          (Complex.exp (Complex.I * ((s * radCutoff (r wz.2) ‖wz.1‖ * θ wz.2 : ℝ) : ℂ)) * wz.1, wz.2)) wz₀ := by
      refine ContinuousAt.prodMk ?_ continuous_snd.continuousAt
      refine ContinuousAt.mul ?_ continuous_fst.continuousAt
      exact Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hphi_at))
    refine hf_at.congr ?_
    filter_upwards [hnb] with wz hwz
    dsimp [radRotFun]; rw [if_pos hwz.2]
  · -- Case z₀ = 0: split into w₀ ≠ 0 vs w₀ = 0
    by_cases hw0 : wz₀.1 = 0
    · -- w₀ = 0, z₀ = 0: norm-preserving gives dist(F(w,z), (0,0)) = dist((w,z), (0,0))!
      have hwz0 : wz₀ = (0, 0) := Prod.ext hw0 heq
      rw [hwz0, Metric.continuousAt_iff]
      intro η hη
      refine ⟨η, hη, fun wz hwz => ?_⟩
      have h0 : radRotFun r θ s (0, 0) = (0, 0) := by dsimp [radRotFun]; simp
      rw [h0, Prod.dist_eq, dist_zero_right, radRotFun_norm, radRotFun_snd]
      simpa [Prod.dist_eq, dist_zero_right] using hwz
    · -- w₀ ≠ 0, z₀ = 0: on small ball around (w₀, 0), 2 * r z ≤ ‖w‖ so radRotFun = id!
      have hw_pos : 0 < ‖wz₀.1‖ := norm_pos_iff.mpr hw0
      have hr0_cont : ContinuousWithinAt r (Set.Icc (-ε) 0) 0 := hr_cont 0 ⟨by linarith, le_rfl⟩
      rw [Metric.continuousWithinAt_iff] at hr0_cont
      rcases hr0_cont (‖wz₀.1‖ / 4) (by positivity) with ⟨δ, hδ, hδ_spec⟩
      let δ' := min δ ε
      have hδ'_pos : 0 < δ' := lt_min hδ hε
      have hnb : {wz : ℂ × ℝ | ‖wz.1 - wz₀.1‖ < ‖wz₀.1‖ / 2 ∧ |wz.2| < δ'} ∈ nhds wz₀ := by
        have h1 : IsOpen {wz : ℂ × ℝ | ‖wz.1 - wz₀.1‖ < ‖wz₀.1‖ / 2} :=
          isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_const)) continuous_const
        have h2 : IsOpen {wz : ℂ × ℝ | |wz.2| < δ'} :=
          isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
        refine (h1.inter h2).mem_nhds ⟨by simp [hw_pos], by change |wz₀.2| < δ'; rw [heq, abs_zero]; exact hδ'_pos⟩
      refine continuousAt_id.congr ?_
      filter_upwards [hnb] with wz ⟨hw_cl, hz_cl⟩
      dsimp [radRotFun]
      split_ifs with hz_neg
      · have hz_in : wz.2 ∈ Set.Icc (-ε) 0 := by
          have := abs_lt.mp hz_cl
          have hle : δ' ≤ ε := min_le_right _ _
          exact ⟨by linarith, le_of_lt hz_neg⟩
        have hz_dist : dist wz.2 0 < δ := by
          rw [Real.dist_eq, sub_zero]
          exact lt_of_lt_of_le hz_cl (min_le_left _ _)
        have hrz_lt : r wz.2 < ‖wz₀.1‖ / 4 := by
          have h1 := hδ_spec hz_in hz_dist
          rw [hr0, Real.dist_eq, sub_zero] at h1
          exact (abs_lt.mp h1).2
        have hw_ge : ‖wz₀.1‖ / 2 < ‖wz.1‖ := by
          have htri := norm_add_le (wz₀.1 - wz.1) wz.1
          have hadd : (wz₀.1 - wz.1) + wz.1 = wz₀.1 := by ring
          rw [hadd, norm_sub_rev] at htri
          linarith
        have hrz_pos : 0 < r wz.2 := hr_pos wz.2 ⟨hz_in.1, hz_neg⟩
        rw [radCutoff_eq_zero hrz_pos (by linarith)]
        simp
      · rfl
  · -- Case z₀ > 0: identically id on {z > 0}
    have hnb : {wz : ℂ × ℝ | 0 < wz.2} ∈ nhds wz₀ :=
      (isOpen_lt continuous_const continuous_snd).mem_nhds hgt
    refine continuousAt_id.congr ?_
    filter_upwards [hnb] with wz hwz
    dsimp [radRotFun]; rw [if_neg (not_lt.mpr (le_of_lt hwz))]

-- Section 4: Unwinding arbitrary local-max Λ-arc and local-min V-arc cylinders
theorem localMax_cylinder_gen {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (w₀ : ℂ) (z₀ : ℝ)
    (f₁ f₂ : ℝ → ℂ)
    (hf₁_cont : ContinuousOn f₁ (Set.Icc (z₀ - ε) z₀))
    (hf₂_cont : ContinuousOn f₂ (Set.Icc (z₀ - ε) z₀))
    (hf₁_0 : f₁ z₀ = w₀) (hf₂_0 : f₂ z₀ = w₀)
    (hne : ∀ z ∈ Set.Ico (z₀ - ε) z₀, f₁ z ≠ f₂ z)
    (hbound : ∀ z ∈ Set.Icc (z₀ - ε) z₀, ‖f₁ z - w₀‖ < R / 4 ∧ ‖f₂ z - w₀‖ < R / 4) :
    let D : Set (ℂ × ℝ) :=
      {p : ℂ × ℝ | ‖p.1 - w₀‖ < R ∧ z₀ - ε < p.2 ∧ p.2 < z₀ + ε ∧
        ¬ (p.2 ≤ z₀ ∧ (p.1 = f₁ p.2 ∨ p.1 = f₂ p.2))}
    ∃ (q : D) (ℓ : Path q q),
      q.1.2 = z₀ - 3 * ε / 4 ∧
      (∀ t : I, (ℓ t).1.2 = z₀ - 3 * ε / 4) ∧
      Subgroup.closure ({loopClass ℓ} : Set (FundamentalGroup D q)) = ⊤ := by
  intro D
  -- Translate to origin: g₁(z) = f₁(z + z₀) - w₀, g₂(z) = f₂(z + z₀) - w₀ on [-ε, 0]
  let g₁ : ℝ → ℂ := fun z => f₁ (z + z₀) - w₀
  let g₂ : ℝ → ℂ := fun z => f₂ (z + z₀) - w₀
  have hg₁_cont : ContinuousOn g₁ (Set.Icc (-ε) 0) :=
    (hf₁_cont.comp (continuous_add_const z₀).continuousOn
      (fun z (hz : z ∈ Set.Icc (-ε) 0) => ⟨by linarith [hz.1], by linarith [hz.2]⟩)).sub continuousOn_const
  have hg₂_cont : ContinuousOn g₂ (Set.Icc (-ε) 0) :=
    (hf₂_cont.comp (continuous_add_const z₀).continuousOn
      (fun z (hz : z ∈ Set.Icc (-ε) 0) => ⟨by linarith [hz.1], by linarith [hz.2]⟩)).sub continuousOn_const
  let m : ℝ → ℂ := fun z => (g₁ (clampIcc (-ε) 0 z) + g₂ (clampIcc (-ε) 0 z)) / 2
  let d : ℝ → ℂ := fun z => (g₁ z - g₂ z) / 2
  let r : ℝ → ℝ := fun z => ‖d z‖
  have hm_cont : Continuous m := by
    have hcl : Continuous (clampIcc (-ε) 0) := clampIcc_continuous (-ε) 0
    have hmem : ∀ z, clampIcc (-ε) 0 z ∈ Set.Icc (-ε) 0 := clampIcc_mem (by linarith)
    exact ((hg₁_cont.comp_continuous hcl hmem).add (hg₂_cont.comp_continuous hcl hmem)).div_const 2
  have hm_bound : ∀ z : ℝ, ‖m z‖ ≤ R / 4 := by
    intro z
    have hmem := clampIcc_mem (by linarith : -ε ≤ 0) z
    have hb := hbound (clampIcc (-ε) 0 z + z₀) ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    dsimp [m, g₁, g₂]
    rw [norm_div, Complex.norm_ofNat]
    have htri := norm_add_le (f₁ (clampIcc (-ε) 0 z + z₀) - w₀) (f₂ (clampIcc (-ε) 0 z + z₀) - w₀)
    linarith [hb.1, hb.2]
  have hd_cont : ContinuousOn d (Set.Icc (-ε) 0) := (hg₁_cont.sub hg₂_cont).div_const 2
  have hd_ne : ∀ z ∈ Set.Ico (-ε) 0, d z ≠ 0 := by
    intro z ⟨h1, h2⟩ h0
    have hsub : g₁ z - g₂ z = 0 := by
      have := congrArg (· * 2) h0; dsimp [d] at this; simpa using this
    have heq : f₁ (z + z₀) = f₂ (z + z₀) := by
      dsimp [g₁, g₂] at hsub; linear_combination hsub
    exact hne (z + z₀) ⟨by linarith, by linarith⟩ heq
  have hr_cont : ContinuousOn r (Set.Icc (-ε) 0) := continuous_norm.comp_continuousOn hd_cont
  have hr0 : r 0 = 0 := by dsimp [r, d, g₁, g₂]; simp [hf₁_0, hf₂_0]
  have hr_pos : ∀ z ∈ Set.Ico (-ε) 0, 0 < r z := fun z hz => norm_pos_iff.mpr (hd_ne z hz)
  have hr_lt : ∀ z ∈ Set.Icc (-ε) 0, r z < R / 4 := by
    intro z hz
    have hb := hbound (z + z₀) ⟨by linarith [hz.1], by linarith [hz.2]⟩
    dsimp [r, d, g₁, g₂]
    rw [norm_div, Complex.norm_ofNat]
    have htri := norm_sub_le (f₁ (z + z₀) - w₀) (f₂ (z + z₀) - w₀)
    linarith [hb.1, hb.2]
  rcases exists_continuous_arg_lift hε (hd_cont.mono Set.Ico_subset_Icc_self) hd_ne with ⟨θ, hθ_cont, hθ_eq⟩
  -- Compose height-preserving homeomorphisms: StdLambdaComp r R ε ≃ₜ D
  -- Step 1: radRotFun r θ 1 maps (±r z, z) -> (±d z, z) on cyl
  -- Step 2: bumpCylHomeo hR 0 m hm_cont hm_bound maps (±d z, z) -> (m z ± d z, z) = (g₁ z / g₂ z, z)
  -- Step 3: translate by (w₀, z₀) maps (g₁ z / g₂ z, z) -> (f₁(z+z₀) / f₂(z+z₀), z+z₀)
  let B := bumpCylHomeo hR 0 m hm_cont hm_bound
  let fwdAll : ℂ × ℝ → ℂ × ℝ := fun p =>
    let p1 := radRotFun r θ 1 p
    let p2 := B p1
    (p2.1 + w₀, p2.2 + z₀)
  let bwdAll : ℂ × ℝ → ℂ × ℝ := fun p =>
    let p0 : ℂ × ℝ := (p.1 - w₀, p.2 - z₀)
    let p1 := B.symm p0
    radRotFun r θ (-1) p1
  have hfwd_snd : ∀ p, (fwdAll p).2 = p.2 + z₀ := fun p => by
    dsimp [fwdAll]; rw [bumpCylHomeo_snd, radRotFun_snd]
  have hfwd_inv : ∀ p, bwdAll (fwdAll p) = p := fun p => by
    dsimp [fwdAll, bwdAll]
    have h1 : ((B (radRotFun r θ 1 p)).1 + w₀ - w₀, (B (radRotFun r θ 1 p)).2 + z₀ - z₀) =
        B (radRotFun r θ 1 p) := by apply Prod.ext <;> ring
    rw [h1, B.symm_apply_apply, radRotFun_comp_neg]
  have hinv_fwd : ∀ p, fwdAll (bwdAll p) = p := fun p => by
    dsimp [fwdAll, bwdAll]
    have hrad : radRotFun r θ 1 (radRotFun r θ (-1) (B.symm (p.1 - w₀, p.2 - z₀))) =
        B.symm (p.1 - w₀, p.2 - z₀) := by
      simpa using radRotFun_comp_neg r θ (-1) (B.symm (p.1 - w₀, p.2 - z₀))
    rw [hrad, B.apply_symm_apply]
    apply Prod.ext <;> simp
  have hfwd_arc : ∀ z ∈ Set.Icc (-ε) 0,
      fwdAll ((r z : ℂ), z) = (f₁ (z + z₀), z + z₀) ∧
      fwdAll (-(r z : ℂ), z) = (f₂ (z + z₀), z + z₀) := by
    intro z hz
    have hrad_pos : radRotFun r θ 1 ((r z : ℂ), z) = (d z, z) := by
      dsimp [radRotFun]
      split_ifs with hz_neg
      · apply Prod.ext
        · have hrz_pos : 0 < r z := hr_pos z ⟨hz.1, hz_neg⟩
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrz_pos,
            radCutoff_eq_one hrz_pos le_rfl, one_mul, one_mul, mul_comm]
          exact hθ_eq z ⟨hz.1, hz_neg⟩
        · rfl
      · have hz0 : z = 0 := le_antisymm hz.2 (not_lt.mp hz_neg)
        subst hz0; apply Prod.ext
        · rw [hr0]; dsimp [d, g₁, g₂]; simp [hf₁_0, hf₂_0]
        · rfl
    have hrad_neg : radRotFun r θ 1 (-(r z : ℂ), z) = (-d z, z) := by
      dsimp [radRotFun]
      split_ifs with hz_neg
      · apply Prod.ext
        · have hrz_pos : 0 < r z := hr_pos z ⟨hz.1, hz_neg⟩
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrz_pos,
            radCutoff_eq_one hrz_pos le_rfl, one_mul, one_mul, mul_neg, mul_comm]
          rw [hθ_eq z ⟨hz.1, hz_neg⟩]
        · rfl
      · have hz0 : z = 0 := le_antisymm hz.2 (not_lt.mp hz_neg)
        subst hz0; apply Prod.ext
        · rw [hr0]; dsimp [d, g₁, g₂]; simp [hf₁_0, hf₂_0]
        · rfl
    have hm_eq : m z = (g₁ z + g₂ z) / 2 := by
      dsimp [m]; rw [clampIcc_eq_self hz.1 hz.2]
    have hd_le : ‖d z‖ ≤ R / 3 := by have := hr_lt z hz; dsimp [r] at this; linarith
    constructor
    · dsimp [fwdAll]; rw [hrad_pos]
      have hB : B (d z, z) = (d z + m z, z) := by
        apply Prod.ext
        · change 0 + (d z - 0 + (bumpCutoff R ‖d z - 0‖ : ℂ) * m z) = d z + m z
          rw [sub_zero, bumpCutoff_eq_one hR hd_le]; simp
        · rfl
      rw [hB]; apply Prod.ext
      · dsimp; rw [hm_eq]; dsimp [d, g₁, g₂]; ring
      · rfl
    · dsimp [fwdAll]; rw [hrad_neg]
      have hB : B (-d z, z) = (-d z + m z, z) := by
        apply Prod.ext
        · change 0 + (-d z - 0 + (bumpCutoff R ‖-d z - 0‖ : ℂ) * m z) = -d z + m z
          rw [sub_zero, norm_neg, bumpCutoff_eq_one hR hd_le]; simp
        · rfl
      rw [hB]; apply Prod.ext
      · dsimp; rw [hm_eq]; dsimp [d, g₁, g₂]; ring
      · rfl
  have hfwd_mem : ∀ p ∈ StdLambdaComp r R ε, fwdAll p ∈ D := by
    intro p ⟨hball, habs, hnot⟩
    have hball1 : ‖(radRotFun r θ 1 p).1‖ < R := by rw [radRotFun_norm]; exact hball
    have hball2 : ‖(B (radRotFun r θ 1 p)).1‖ < R := by
      have := (bumpCylHomeo_preserves_ball hR 0 m hm_cont hm_bound (radRotFun r θ 1 p)).mpr
      simpa using this (by simpa using hball1)
    have hlo : -ε < p.2 := (abs_lt.mp habs).1
    have hhi : p.2 < ε := (abs_lt.mp habs).2
    refine ⟨by dsimp [fwdAll]; simpa using hball2,
      by rw [hfwd_snd]; linarith,
      by rw [hfwd_snd]; linarith, ?_⟩
    rw [hfwd_snd]
    rintro ⟨hzle, hf1 | hf2⟩
    · have hz_in : p.2 ∈ Set.Icc (-ε) 0 := ⟨le_of_lt hlo, by linarith⟩
      have heq : fwdAll p = fwdAll ((r p.2 : ℂ), p.2) := by
        rw [(hfwd_arc p.2 hz_in).1]; exact Prod.ext hf1 (hfwd_snd p)
      have hp_eq := congrArg bwdAll heq
      rw [hfwd_inv, hfwd_inv] at hp_eq
      exact hnot ⟨by linarith, Or.inl (congrArg Prod.fst hp_eq)⟩
    · have hz_in : p.2 ∈ Set.Icc (-ε) 0 := ⟨le_of_lt hlo, by linarith⟩
      have heq : fwdAll p = fwdAll (-(r p.2 : ℂ), p.2) := by
        rw [(hfwd_arc p.2 hz_in).2]; exact Prod.ext hf2 (hfwd_snd p)
      have hp_eq := congrArg bwdAll heq
      rw [hfwd_inv, hfwd_inv] at hp_eq
      exact hnot ⟨by linarith, Or.inr (congrArg Prod.fst hp_eq)⟩
  have hbwd_mem : ∀ p ∈ D, bwdAll p ∈ StdLambdaComp r R ε := by
    intro p ⟨hball, hlo, hhi, hnot⟩
    have h0_ball : ‖(p.1 - w₀, p.2 - z₀).1 - 0‖ < R := by simpa using hball
    have hB_ball : ‖(B.symm (p.1 - w₀, p.2 - z₀)).1‖ < R := by
      have h1 := (bumpCylHomeo_preserves_ball hR 0 m hm_cont hm_bound
        (B.symm (p.1 - w₀, p.2 - z₀))).mp
      rw [B.apply_symm_apply] at h1
      simpa using h1 h0_ball
    have hB_snd : (B.symm (p.1 - w₀, p.2 - z₀)).2 = p.2 - z₀ := by
      have h1 := bumpCylHomeo_snd hR 0 m hm_cont hm_bound (B.symm (p.1 - w₀, p.2 - z₀))
      rw [B.apply_symm_apply] at h1
      exact h1.symm
    have hrad_ball : ‖(bwdAll p).1‖ < R := by dsimp [bwdAll]; rw [radRotFun_norm]; exact hB_ball
    have hrad_snd : (bwdAll p).2 = p.2 - z₀ := by dsimp [bwdAll]; rw [radRotFun_snd, hB_snd]
    refine ⟨hrad_ball, by rw [hrad_snd, abs_lt]; constructor <;> linarith, ?_⟩
    rw [hrad_snd]
    rintro ⟨hzle, hr1 | hr2⟩
    · have hz_in : p.2 - z₀ ∈ Set.Icc (-ε) 0 := ⟨by linarith, hzle⟩
      have heq : bwdAll p = ((r (p.2 - z₀) : ℂ), p.2 - z₀) := Prod.ext hr1 hrad_snd
      have hp_eq := congrArg fwdAll heq
      rw [hinv_fwd, (hfwd_arc (p.2 - z₀) hz_in).1, sub_add_cancel] at hp_eq
      exact hnot ⟨by linarith, Or.inl (congrArg Prod.fst hp_eq)⟩
    · have hz_in : p.2 - z₀ ∈ Set.Icc (-ε) 0 := ⟨by linarith, hzle⟩
      have heq : bwdAll p = (-(r (p.2 - z₀) : ℂ), p.2 - z₀) := Prod.ext hr2 hrad_snd
      have hp_eq := congrArg fwdAll heq
      rw [hinv_fwd, (hfwd_arc (p.2 - z₀) hz_in).2, sub_add_cancel] at hp_eq
      exact hnot ⟨by linarith, Or.inr (congrArg Prod.fst hp_eq)⟩
  -- Build Homeomorph e : StdLambdaComp r R ε ≃ₜ D
  let e : StdLambdaComp r R ε ≃ₜ D :=
    { toFun := fun p => ⟨fwdAll p.1, hfwd_mem p.1 p.2⟩
      invFun := fun p => ⟨bwdAll p.1, hbwd_mem p.1 p.2⟩
      left_inv := fun p => Subtype.ext (hfwd_inv p.1)
      right_inv := fun p => Subtype.ext (hinv_fwd p.1)
      continuous_toFun := by
        refine continuous_induced_rng.mpr ?_
        have hrad_c : Continuous (fun p : StdLambdaComp r R ε => radRotFun r θ 1 p.1) :=
          (radRotFun_continuousOn hε hr_cont hr0 hr_pos hθ_cont 1).comp_continuous
            continuous_subtype_val (fun p => abs_lt.mp p.2.2.1)
        have hB_c : Continuous (fun p : StdLambdaComp r R ε => B (radRotFun r θ 1 p.1)) :=
          B.continuous.comp hrad_c
        exact ((continuous_fst.comp hB_c).add continuous_const).prodMk
          ((continuous_snd.comp hB_c).add continuous_const)
      continuous_invFun := by
        refine continuous_induced_rng.mpr ?_
        have h0_c : Continuous (fun p : D => (p.1.1 - w₀, p.1.2 - z₀)) :=
          ((continuous_fst.comp continuous_subtype_val).sub continuous_const).prodMk
            ((continuous_snd.comp continuous_subtype_val).sub continuous_const)
        have hB_c : Continuous (fun p : D => B.symm (p.1.1 - w₀, p.1.2 - z₀)) :=
          B.symm.continuous.comp h0_c
        have hB_in : ∀ p : D, (B.symm (p.1.1 - w₀, p.1.2 - z₀)) ∈ {wz : ℂ × ℝ | -ε < wz.2 ∧ wz.2 < ε} := by
          intro p
          have h1 := bumpCylHomeo_snd hR 0 m hm_cont hm_bound (B.symm (p.1.1 - w₀, p.1.2 - z₀))
          rw [B.apply_symm_apply] at h1
          exact ⟨by linarith [p.2.2.1], by linarith [p.2.2.2.1]⟩
        exact (radRotFun_continuousOn hε hr_cont hr0 hr_pos hθ_cont (-1)).comp_continuous hB_c hB_in }
  -- Transport the generator from StdLambdaComp r R ε via e!
  rcases stdLambda_pi1_gen hR hε hr_cont hr0 hr_pos hr_lt with ⟨ℓ₀, hℓ₀_z, hℓ₀_gen⟩
  let q₀ : StdLambdaComp r R ε := ⟨((R / 2 : ℝ) * Complex.I, -(3 * ε / 4)), by
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        Complex.norm_I, mul_one]; linarith
    · rw [abs_neg, abs_of_pos (by positivity)]; linarith
    · rintro ⟨_, h1 | h2⟩ <;> (have := congrArg Complex.im ‹_›; simp at this; linarith)⟩
  refine ⟨e q₀, ℓ₀.map e.continuous, ?_, ?_, ?_⟩
  · change (fwdAll q₀.1).2 = z₀ - 3 * ε / 4
    rw [hfwd_snd]; dsimp [q₀]; ring
  · intro t
    change (fwdAll (ℓ₀ t).1).2 = z₀ - 3 * ε / 4
    rw [hfwd_snd, hℓ₀_z t]; ring
  · have hsurj := pi1Map_homeomorph_surjective e q₀
    have hmap : Subgroup.map (pi1Map ⟨e, e.continuous⟩ q₀)
        (Subgroup.closure ({loopClass ℓ₀} : Set (FundamentalGroup (StdLambdaComp r R ε) q₀))) =
        Subgroup.closure ({loopClass (ℓ₀.map e.continuous)} : Set (FundamentalGroup D (e q₀))) := by
      rw [MonoidHom.map_closure, Set.image_singleton, pi1Map_loopClass]
    rw [← hmap, hℓ₀_gen]
    ext g; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]; exact hsurj g

-- Local minimum V-arc cylinder: flip z ↦ 2 * z₀ - z to reduce directly to localMax_cylinder_gen!
theorem localMin_cylinder_bound {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (w₀ : ℂ) (z₀ : ℝ)
    (f₁ f₂ : ℝ → ℂ)
    (hf₁_cont : ContinuousOn f₁ (Set.Icc z₀ (z₀ + ε)))
    (hf₂_cont : ContinuousOn f₂ (Set.Icc z₀ (z₀ + ε)))
    (hf₁_0 : f₁ z₀ = w₀) (hf₂_0 : f₂ z₀ = w₀)
    (hne : ∀ z ∈ Set.Ioc z₀ (z₀ + ε), f₁ z ≠ f₂ z)
    (hbound : ∀ z ∈ Set.Icc z₀ (z₀ + ε), ‖f₁ z - w₀‖ < R / 4 ∧ ‖f₂ z - w₀‖ < R / 4) :
    let C : Set (ℂ × ℝ) :=
      {p : ℂ × ℝ | ‖p.1 - w₀‖ < R ∧ z₀ - ε < p.2 ∧ p.2 < z₀ + ε ∧
        ¬ (z₀ ≤ p.2 ∧ (p.1 = f₁ p.2 ∨ p.1 = f₂ p.2))}
    ∃ q : C, HasFinGenBound C q 1 := by
  intro C
  let g₁ : ℝ → ℂ := fun z => f₁ (2 * z₀ - z)
  let g₂ : ℝ → ℂ := fun z => f₂ (2 * z₀ - z)
  have hg₁_cont : ContinuousOn g₁ (Set.Icc (z₀ - ε) z₀) :=
    hf₁_cont.comp (continuous_const.sub continuous_id).continuousOn (fun z ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩)
  have hg₂_cont : ContinuousOn g₂ (Set.Icc (z₀ - ε) z₀) :=
    hf₂_cont.comp (continuous_const.sub continuous_id).continuousOn (fun z ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩)
  have hg₁_0 : g₁ z₀ = w₀ := by dsimp [g₁]; rw [show 2 * z₀ - z₀ = z₀ by ring]; exact hf₁_0
  have hg₂_0 : g₂ z₀ = w₀ := by dsimp [g₂]; rw [show 2 * z₀ - z₀ = z₀ by ring]; exact hf₂_0
  have hgne : ∀ z ∈ Set.Ico (z₀ - ε) z₀, g₁ z ≠ g₂ z := fun z ⟨h1, h2⟩ =>
    hne (2 * z₀ - z) ⟨by linarith, by linarith⟩
  have hgbound : ∀ z ∈ Set.Icc (z₀ - ε) z₀, ‖g₁ z - w₀‖ < R / 4 ∧ ‖g₂ z - w₀‖ < R / 4 :=
    fun z ⟨h1, h2⟩ => hbound (2 * z₀ - z) ⟨by linarith, by linarith⟩
  let D : Set (ℂ × ℝ) :=
    {p : ℂ × ℝ | ‖p.1 - w₀‖ < R ∧ z₀ - ε < p.2 ∧ p.2 < z₀ + ε ∧
      ¬ (p.2 ≤ z₀ ∧ (p.1 = g₁ p.2 ∨ p.1 = g₂ p.2))}
  rcases localMax_cylinder_gen hR hε w₀ z₀ g₁ g₂ hg₁_cont hg₂_cont hg₁_0 hg₂_0 hgne hgbound with
    ⟨qD, ℓD, _, _, hgenD⟩
  let flip : D ≃ₜ C :=
    { toFun := fun p => ⟨(p.1.1, 2 * z₀ - p.1.2), by
        refine ⟨p.2.1, by linarith [p.2.2.2.1], by linarith [p.2.2.1], ?_⟩
        rintro ⟨hz, h1 | h2⟩
        · exact p.2.2.2.2 ⟨by linarith, Or.inl (by dsimp [g₁]; rwa [show 2 * z₀ - p.1.2 = 2 * z₀ - p.1.2 from rfl] at h1)⟩
        · exact p.2.2.2.2 ⟨by linarith, Or.inr (by dsimp [g₂]; exact h2)⟩⟩
      invFun := fun p => ⟨(p.1.1, 2 * z₀ - p.1.2), by
        refine ⟨p.2.1, by linarith [p.2.2.2.1], by linarith [p.2.2.1], ?_⟩
        rintro ⟨hz, h1 | h2⟩
        · apply p.2.2.2.2; refine ⟨by linarith, Or.inl ?_⟩
          dsimp [g₁] at h1; rwa [show 2 * z₀ - (2 * z₀ - p.1.2) = p.1.2 by ring] at h1
        · apply p.2.2.2.2; refine ⟨by linarith, Or.inr ?_⟩
          dsimp [g₂] at h2; rwa [show 2 * z₀ - (2 * z₀ - p.1.2) = p.1.2 by ring] at h2⟩
      left_inv := fun p => by apply Subtype.ext; apply Prod.ext; rfl; dsimp; ring
      right_inv := fun p => by apply Subtype.ext; apply Prod.ext; rfl; dsimp; ring
      continuous_toFun := continuous_induced_rng.mpr
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_const.sub (continuous_snd.comp continuous_subtype_val)))
      continuous_invFun := continuous_induced_rng.mpr
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_const.sub (continuous_snd.comp continuous_subtype_val))) }
  have hD1 : HasFinGenBound D qD 1 := ⟨{loopClass ℓD}, by simp, by simpa using hgenD⟩
  exact ⟨flip qD, hasFinGenBound_of_homeomorph flip qD hD1⟩

-- Section 5: Path-connectedness of punctured disks B(w₀, R) \ F (parabola trick) and critical overlap cups
lemma finite_quadratic_roots {A B C : ℝ} (h : A ≠ 0 ∨ B ≠ 0) :
    {t : ℝ | A * t ^ 2 + B * t + C = 0}.Finite := by
  by_contra hinf
  have h1 : ∃ t₁ ∈ {t : ℝ | A * t ^ 2 + B * t + C = 0}, True := by
    by_contra he; push Not at he
    exact hinf (Set.finite_empty.subset fun t ht => (he t ht).elim)
  rcases h1 with ⟨t₁, ht₁, _⟩
  have h2 : ∃ t₂ ∈ {t : ℝ | A * t ^ 2 + B * t + C = 0}, t₂ ≠ t₁ := by
    by_contra hall; push Not at hall
    exact hinf ((Set.finite_singleton t₁).subset fun t ht => hall t ht)
  rcases h2 with ⟨t₂, ht₂, h21⟩
  have h3 : ∃ t₃ ∈ {t : ℝ | A * t ^ 2 + B * t + C = 0}, t₃ ≠ t₁ ∧ t₃ ≠ t₂ := by
    by_contra hall; push Not at hall
    have hsub : {t : ℝ | A * t ^ 2 + B * t + C = 0} ⊆ {t₁, t₂} := by
      intro t ht
      by_cases e1 : t = t₁
      · exact Or.inl e1
      · exact Or.inr (hall t ht e1)
    exact hinf (((Set.finite_singleton t₁).union (Set.finite_singleton t₂)).subset hsub)
  rcases h3 with ⟨t₃, ht₃, h31, h32⟩
  dsimp at ht₁ ht₂ ht₃
  have hd1 : A * (t₂ + t₁) + B = 0 := by
    have hfac : (t₂ - t₁) * (A * (t₂ + t₁) + B) = 0 := by linear_combination ht₂ - ht₁
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h21)
  have hd2 : A * (t₃ + t₁) + B = 0 := by
    have hfac : (t₃ - t₁) * (A * (t₃ + t₁) + B) = 0 := by linear_combination ht₃ - ht₁
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h31)
  have hA0 : A = 0 := by
    have hfac : A * (t₃ - t₂) = 0 := by linear_combination hd2 - hd1
    exact (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr h32)
  have hB0 : B = 0 := by rw [hA0, zero_mul, zero_add] at hd1; exact hd1
  rcases h with hA | hB
  · exact hA hA0
  · exact hB hB0

lemma joinedIn_ball_diff_finset {R : ℝ} (hR : 0 < R) (w₀ : ℂ) (F : Finset ℂ)
    {w₁ w₂ : ℂ} (hw₁ : ‖w₁ - w₀‖ < R) (hw₂ : ‖w₂ - w₀‖ < R)
    (h1F : w₁ ∉ F) (h2F : w₂ ∉ F) :
    JoinedIn {w : ℂ | ‖w - w₀‖ < R ∧ w ∉ F} w₁ w₂ := by
  let u (t : ℝ) : ℂ := w₀ + ((R / 4 : ℝ) : ℂ) * ⟨t, t ^ 2⟩
  have hu_ball : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖u t - w₀‖ < R := by
    intro t ⟨ht0, ht1⟩
    have hsub : u t - w₀ = ((R / 4 : ℝ) : ℂ) * ⟨t, t ^ 2⟩ := by dsimp [u]; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hns : ‖(⟨t, t ^ 2⟩ : ℂ)‖ < 2 := by
      have hsq : ‖(⟨t, t ^ 2⟩ : ℂ)‖ ^ 2 = t ^ 2 + (t ^ 2) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have ht2 : t ^ 2 < 1 := by nlinarith
      have ht4 : (t ^ 2) ^ 2 < 1 := by nlinarith [sq_nonneg t]
      nlinarith [norm_nonneg (⟨t, t ^ 2⟩ : ℂ)]
    nlinarith
  have hbad_fin : ∀ (w : ℂ) (a : ℂ), w ≠ a →
      {t : ℝ | ∃ s : ℝ, ((1 - s : ℝ) : ℂ) * w + (s : ℂ) * u t = a}.Finite := by
    intro w a hwa
    let dx := (a - w).re
    let dy := (a - w).im
    have hdne : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra h0; push Not at h0
      apply hwa
      have : a - w = 0 := Complex.ext h0.1 h0.2
      linear_combination -this
    have hsub : {t : ℝ | ∃ s : ℝ, ((1 - s : ℝ) : ℂ) * w + (s : ℂ) * u t = a} ⊆
        {t : ℝ | (dx * (R / 4)) * t ^ 2 + (-(dy * (R / 4))) * t +
          (dx * (w₀ - w).im - dy * (w₀ - w).re) = 0} := by
      rintro t ⟨s, hs⟩
      have hre := congrArg Complex.re hs
      have him := congrArg Complex.im hs
      dsimp [u] at hre him
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.add_im, Complex.mul_im, add_zero] at hre him
      have hre' : s * ((R / 4) * t + (w₀ - w).re) = dx := by
        have h1 : (w₀ - w).re = w₀.re - w.re := rfl
        have h2 : dx = a.re - w.re := rfl
        rw [h1, h2]; linarith
      have him' : s * ((R / 4) * t ^ 2 + (w₀ - w).im) = dy := by
        have h1 : (w₀ - w).im = w₀.im - w.im := rfl
        have h2 : dy = a.im - w.im := rfl
        rw [h1, h2]; linarith
      have hcross : dx * ((R / 4) * t ^ 2 + (w₀ - w).im) - dy * ((R / 4) * t + (w₀ - w).re) = 0 := by
        linear_combination -((R / 4) * t ^ 2 + (w₀ - w).im) * hre' + ((R / 4) * t + (w₀ - w).re) * him'
      change (dx * (R / 4)) * t ^ 2 + (-(dy * (R / 4))) * t +
        (dx * (w₀ - w).im - dy * (w₀ - w).re) = 0
      linear_combination hcross
    have hne_coeff : dx * (R / 4) ≠ 0 ∨ -(dy * (R / 4)) ≠ 0 := by
      rcases hdne with hx | hy
      · exact Or.inl (mul_ne_zero hx (by positivity))
      · exact Or.inr (neg_ne_zero.mpr (mul_ne_zero hy (by positivity)))
    exact (finite_quadratic_roots hne_coeff).subset hsub
  let Bad : Set ℝ :=
    ⋃ a ∈ (F : Set ℂ),
      ({t : ℝ | ∃ s : ℝ, ((1 - s : ℝ) : ℂ) * w₁ + (s : ℂ) * u t = a} ∪
       {t : ℝ | ∃ s : ℝ, ((1 - s : ℝ) : ℂ) * u t + (s : ℂ) * w₂ = a})
  have hBad_fin : Bad.Finite := by
    refine F.finite_toSet.biUnion fun a ha => (hbad_fin w₁ a (fun h => h1F (h ▸ ha))).union ?_
    have hsymm : {t : ℝ | ∃ s : ℝ, ((1 - s : ℝ) : ℂ) * u t + (s : ℂ) * w₂ = a} =
        {t : ℝ | ∃ s : ℝ, ((1 - s : ℝ) : ℂ) * w₂ + (s : ℂ) * u t = a} := by
      ext t; constructor
      · rintro ⟨s, hs⟩; refine ⟨1 - s, ?_⟩; push_cast at hs ⊢; linear_combination hs
      · rintro ⟨s, hs⟩; refine ⟨1 - s, ?_⟩; push_cast at hs ⊢; linear_combination hs
    rw [hsymm]
    exact hbad_fin w₂ a (fun h => h2F (h ▸ ha))
  have hex_t : ∃ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ Bad :=
    (Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).sdiff hBad_fin |>.nonempty
  rcases hex_t with ⟨t₀, ht₀, ht₀_not⟩
  have hseg1 : JoinedIn {w : ℂ | ‖w - w₀‖ < R ∧ w ∉ F} w₁ (u t₀) := by
    refine ⟨{
      toFun := fun s => ((1 - (s : ℝ) : ℝ) : ℂ) * w₁ + ((s : ℝ) : ℂ) * u t₀
      continuous_toFun := ((Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_subtype_val)).mul continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
      source' := by simp
      target' := by simp }, fun s => ?_⟩
    constructor
    · change ‖(((1 - (s : ℝ) : ℝ) : ℂ) * w₁ + ((s : ℝ) : ℂ) * u t₀) - w₀‖ < R
      have hsub : (((1 - (s : ℝ) : ℝ) : ℂ) * w₁ + ((s : ℝ) : ℂ) * u t₀) - w₀ =
          ((1 - (s : ℝ) : ℝ) : ℂ) * (w₁ - w₀) + ((s : ℝ) : ℂ) * (u t₀ - w₀) := by
        push_cast; ring
      rw [hsub]
      have htri := norm_add_le (((1 - (s : ℝ) : ℝ) : ℂ) * (w₁ - w₀)) (((s : ℝ) : ℂ) * (u t₀ - w₀))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (by linarith [s.2.2]), abs_of_nonneg s.2.1] at htri
      exact lt_of_le_of_lt htri (convex_lt s.2.1 s.2.2 hw₁ (hu_ball t₀ ht₀))
    · intro hmem
      apply ht₀_not
      exact Set.mem_biUnion hmem (Or.inl ⟨(s : ℝ), rfl⟩)
  have hseg2 : JoinedIn {w : ℂ | ‖w - w₀‖ < R ∧ w ∉ F} (u t₀) w₂ := by
    refine ⟨{
      toFun := fun s => ((1 - (s : ℝ) : ℝ) : ℂ) * u t₀ + ((s : ℝ) : ℂ) * w₂
      continuous_toFun := ((Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_subtype_val)).mul continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
      source' := by simp
      target' := by simp }, fun s => ?_⟩
    constructor
    · change ‖(((1 - (s : ℝ) : ℝ) : ℂ) * u t₀ + ((s : ℝ) : ℂ) * w₂) - w₀‖ < R
      have hsub : (((1 - (s : ℝ) : ℝ) : ℂ) * u t₀ + ((s : ℝ) : ℂ) * w₂) - w₀ =
          ((1 - (s : ℝ) : ℝ) : ℂ) * (u t₀ - w₀) + ((s : ℝ) : ℂ) * (w₂ - w₀) := by
        push_cast; ring
      rw [hsub]
      have htri := norm_add_le (((1 - (s : ℝ) : ℝ) : ℂ) * (u t₀ - w₀)) (((s : ℝ) : ℂ) * (w₂ - w₀))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (by linarith [s.2.2]), abs_of_nonneg s.2.1] at htri
      exact lt_of_le_of_lt htri (convex_lt s.2.1 s.2.2 (hu_ball t₀ ht₀) hw₂)
    · intro hmem
      apply ht₀_not
      exact Set.mem_biUnion hmem (Or.inr ⟨(s : ℝ), rfl⟩)
  exact hseg1.trans hseg2

-- Path-connectedness of the critical overlap cup (for BOTH min and max cylinders!)
lemma isPathConnected_critical_cup {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (w₀ : ℂ) (z₀ : ℝ)
    (K : Set (ℂ × ℝ))
    (hK_outer : ∀ p ∈ K, ‖p.1 - w₀‖ < R → z₀ - ε < p.2 → p.2 < z₀ + ε → ‖p.1 - w₀‖ ≤ R / 4)
    (hK_slice_fin : ∀ z ∈ Set.Ioo (z₀ - ε) (z₀ - ε / 2),
      ∃ F : Finset ℂ, ∀ w : ℂ, (w, z) ∈ K → w ∈ F) :
    IsPathConnected
      {p : ℂ × ℝ | ‖p.1 - w₀‖ < R ∧ z₀ - ε < p.2 ∧ p.2 < z₀ + ε ∧ p ∉ K ∧
        (p.2 < z₀ - ε / 2 ∨ R / 2 < ‖p.1 - w₀‖)} := by
  let Cup : Set (ℂ × ℝ) :=
    {p : ℂ × ℝ | ‖p.1 - w₀‖ < R ∧ z₀ - ε < p.2 ∧ p.2 < z₀ + ε ∧ p ∉ K ∧
      (p.2 < z₀ - ε / 2 ∨ R / 2 < ‖p.1 - w₀‖)}
  let basePt : ℂ × ℝ := (w₀ + ((3 * R / 4 : ℝ) : ℂ), z₀ - 3 * ε / 4)
  have hbase_mem : basePt ∈ Cup := by
    refine ⟨by dsimp [basePt]; rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]; linarith,
      by dsimp [basePt]; linarith, by dsimp [basePt]; linarith, ?_,
      Or.inl (by dsimp [basePt]; linarith)⟩
    intro hK
    have := hK_outer basePt hK (by dsimp [basePt]; rw [add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith)
      (by dsimp [basePt]; linarith) (by dsimp [basePt]; linarith)
    dsimp [basePt] at this
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
    linarith
  refine ⟨basePt, hbase_mem, fun p ⟨hball, hlo, hhi, hnotK, hlow_or_out⟩ => ?_⟩
  -- Helper: join any outer point (‖w - w₀‖ > R/2) vertically down to z₀ - 3ε/4, then horizontally to basePt!
  have hjoin_outer : ∀ q : ℂ × ℝ, ‖q.1 - w₀‖ < R → R / 2 < ‖q.1 - w₀‖ →
      z₀ - ε < q.2 → q.2 < z₀ + ε → JoinedIn Cup basePt q := by
    intro q hqb hqout hqlo hqhi
    let q' : ℂ × ℝ := (q.1, z₀ - 3 * ε / 4)
    have hvert : JoinedIn Cup q' q := by
      refine ⟨{
        toFun := fun t => (q.1, (1 - (t : ℝ)) * (z₀ - 3 * ε / 4) + (t : ℝ) * q.2)
        continuous_toFun := continuous_const.prodMk
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const))
        source' := by simp [q']
        target' := by simp }, fun t => by
          dsimp only [Path.coe_mk_mk]
          have hz1 : z₀ - ε < (1 - (t : ℝ)) * (z₀ - 3 * ε / 4) + (t : ℝ) * q.2 :=
            convex_gt t.2.1 t.2.2 (by linarith) hqlo
          have hz2 : (1 - (t : ℝ)) * (z₀ - 3 * ε / 4) + (t : ℝ) * q.2 < z₀ + ε :=
            convex_lt t.2.1 t.2.2 (by linarith) hqhi
          refine ⟨hqb, hz1, hz2, ?_, Or.inr hqout⟩
          intro hK; have := hK_outer _ hK hqb hz1 hz2; linarith⟩
    -- Join basePt to q' at constant height z₀ - 3ε/4 avoiding F (slice of K)
    rcases hK_slice_fin (z₀ - 3 * ε / 4) ⟨by linarith, by linarith⟩ with ⟨F, hF⟩
    classical
    let F' : Finset ℂ := F.filter (fun w => ‖w - w₀‖ ≤ R / 4)
    have h1F' : basePt.1 ∉ F' := by
      intro hm; have hle := (Finset.mem_filter.mp hm).2
      dsimp [basePt] at hle
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
      linarith
    have h2F' : q.1 ∉ F' := by
      intro hm; have hle := (Finset.mem_filter.mp hm).2; linarith
    rcases joinedIn_ball_diff_finset hR w₀ F'
        (by dsimp [basePt]; rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]; linarith)
        hqb h1F' h2F' with ⟨γ, hγ⟩
    have hhoriz : JoinedIn Cup basePt q' := by
      refine ⟨{
        toFun := fun t => (γ t, z₀ - 3 * ε / 4)
        continuous_toFun := γ.continuous.prodMk continuous_const
        source' := by apply Prod.ext; exact γ.source; rfl
        target' := by apply Prod.ext; exact γ.target; rfl }, fun t => by
          dsimp only [Path.coe_mk_mk]
          have ⟨hgb, hgnot⟩ := hγ t
          refine ⟨hgb, by linarith, by linarith, ?_, Or.inl (by linarith)⟩
          intro hK
          apply hgnot
          refine Finset.mem_filter.mpr ⟨hF (γ t) hK, ?_⟩
          exact hK_outer (γ t, z₀ - 3 * ε / 4) hK hgb (by linarith) (by linarith)⟩
    exact hhoriz.trans hvert
  rcases hlow_or_out with hlow | hout
  · -- p.2 < z₀ - ε / 2: first move horizontally at fixed height p.2 to outer point (w₀ + 3R/4, p.2), then use hjoin_outer!
    rcases hK_slice_fin p.2 ⟨hlo, hlow⟩ with ⟨F, hF⟩
    classical
    let F' : Finset ℂ := F.filter (fun w => (w, p.2) ∈ K)
    have hp_notF' : p.1 ∉ F' := fun hm => hnotK (Finset.mem_filter.mp hm).2
    let wout : ℂ := w₀ + ((3 * R / 4 : ℝ) : ℂ)
    have hwout_ball : ‖wout - w₀‖ < R := by
      dsimp [wout]; rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]; linarith
    have hwout_out : R / 2 < ‖wout - w₀‖ := by
      dsimp [wout]; rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]; linarith
    have hwout_notF' : wout ∉ F' := by
      intro hm
      have hK := (Finset.mem_filter.mp hm).2
      have := hK_outer (wout, p.2) hK hwout_ball hlo hhi
      linarith
    rcases joinedIn_ball_diff_finset hR w₀ F' hwout_ball hball hwout_notF' hp_notF' with ⟨γ, hγ⟩
    have hhoriz : JoinedIn Cup (wout, p.2) p := by
      refine ⟨{
        toFun := fun t => (γ t, p.2)
        continuous_toFun := γ.continuous.prodMk continuous_const
        source' := by apply Prod.ext; exact γ.source; rfl
        target' := by apply Prod.ext; exact γ.target; rfl }, fun t => by
          have ⟨hgb, hgnot⟩ := hγ t
          refine ⟨hgb, hlo, hhi, ?_, Or.inl hlow⟩
          intro hK
          exact hgnot (Finset.mem_filter.mpr ⟨hF (γ t) hK, hK⟩)⟩
    exact (hjoin_outer (wout, p.2) hwout_ball hwout_out hlo hhi).trans hhoriz
  · exact hjoin_outer p hball hout hlo hhi

end CuspModel

section KnotSetup

open scoped BigOperators ENNReal RealInnerProductSpace unitInterval

-- Section 1: Orthonormal frame completing any unit vector u to e2, and homeomorphism E ≃ₜ ℂ × ℝ
lemma exists_frame_with_e2 (u : E) (hu : ‖u‖ = 1) :
    ∃ (e0 e1 : E), ‖e0‖ = 1 ∧ ‖e1‖ = 1 ∧
      ⟪e0, e1⟫ = 0 ∧ ⟪e0, u⟫ = 0 ∧ ⟪e1, u⟫ = 0 := by
  let std0 : E := WithLp.toLp 2 ![1, 0, 0]
  let std1 : E := WithLp.toLp 2 ![0, 1, 0]
  have hsq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hv_ex : ∃ v : E, ‖v‖ = 1 ∧ |⟪v, u⟫| < 1 := by
    by_cases h0 : |u 0| < 1
    · refine ⟨std0, ?_, ?_⟩
      · have hns : ‖std0‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp [std0]
        nlinarith [norm_nonneg std0]
      · have hin : ⟪std0, u⟫ = u 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          simp [std0]
        rwa [hin]
    · push Not at h0
      have hu0_sq : 1 ≤ u 0 ^ 2 := by nlinarith [sq_abs (u 0), abs_nonneg (u 0)]
      have hu1_zero : u 1 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
      refine ⟨std1, ?_, ?_⟩
      · have hns : ‖std1‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp [std1]
        nlinarith [norm_nonneg std1]
      · have hin : ⟪std1, u⟫ = u 1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          simp [std1]
        rw [hin, hu1_zero, abs_zero]; norm_num
  rcases hv_ex with ⟨v, hv, hvu⟩
  let w : E := v - ⟪v, u⟫ • u
  have hwu : ⟪w, u⟫ = 0 := by
    dsimp [w]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu]
    ring
  have hw_sq : ‖w‖ ^ 2 = 1 - ⟪v, u⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp [w]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm u v,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv, hu]
    ring
  have hw_pos : 0 < ‖w‖ := by
    have hlt1 : ⟪v, u⟫ ^ 2 < 1 := by nlinarith [sq_abs ⟪v, u⟫, abs_nonneg ⟪v, u⟫]
    nlinarith [norm_nonneg w]
  let e0 : E := ‖w‖⁻¹ • w
  have he0_norm : ‖e0‖ = 1 := by
    dsimp [e0]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hw_pos)]
  have he0_u : ⟪e0, u⟫ = 0 := by
    dsimp [e0]; rw [inner_smul_left, RCLike.conj_to_real, hwu, mul_zero]
  let e1 : E := WithLp.toLp 2 fun i : Fin 3 =>
    match i with
    | 0 => u 1 * e0 2 - u 2 * e0 1
    | 1 => u 2 * e0 0 - u 0 * e0 2
    | 2 => u 0 * e0 1 - u 1 * e0 0
  have he0_sq : e0 0 ^ 2 + e0 1 ^ 2 + e0 2 ^ 2 = 1 := by
    have h1 : ‖e0‖ ^ 2 = 1 := by rw [he0_norm]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have he0u_coord : e0 0 * u 0 + e0 1 * u 1 + e0 2 * u 2 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at he0_u
    simpa [mul_comm] using he0_u
  have he1_norm : ‖e1‖ = 1 := by
    have h1 : ‖e1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      change (u 1 * e0 2 - u 2 * e0 1) ^ 2 + (u 2 * e0 0 - u 0 * e0 2) ^ 2 +
          (u 0 * e0 1 - u 1 * e0 0) ^ 2 = 1
      have hlag : (u 1 * e0 2 - u 2 * e0 1) ^ 2 + (u 2 * e0 0 - u 0 * e0 2) ^ 2 +
          (u 0 * e0 1 - u 1 * e0 0) ^ 2 =
          (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (e0 0 ^ 2 + e0 1 ^ 2 + e0 2 ^ 2) -
          (e0 0 * u 0 + e0 1 * u 1 + e0 2 * u 2) ^ 2 := by ring
      rw [hlag, hsq, he0_sq, he0u_coord]; norm_num
    nlinarith [norm_nonneg e1]
  have he01 : ⟪e0, e1⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    change (u 1 * e0 2 - u 2 * e0 1) * e0 0 + (u 2 * e0 0 - u 0 * e0 2) * e0 1 +
      (u 0 * e0 1 - u 1 * e0 0) * e0 2 = 0
    ring
  have he1u : ⟪e1, u⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    change u 0 * (u 1 * e0 2 - u 2 * e0 1) + u 1 * (u 2 * e0 0 - u 0 * e0 2) +
      u 2 * (u 0 * e0 1 - u 1 * e0 0) = 0
    ring
  exact ⟨e0, e1, he0_norm, he1_norm, he01, he0_u, he1u⟩

noncomputable def toC3 : E ≃ₜ ℂ × ℝ where
  toFun x := (⟨x 0, x 1⟩, x 2)
  invFun wz := WithLp.toLp 2 fun i : Fin 3 =>
    match i with | 0 => wz.1.re | 1 => wz.1.im | 2 => wz.2
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv wz := by apply Prod.ext; apply Complex.ext <;> rfl; rfl
  continuous_toFun := by
    have h0 : Continuous (fun x : E => x 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous
    have h1 : Continuous (fun x : E => x 1) := (EuclideanSpace.proj (1 : Fin 3)).continuous
    have h2 : Continuous (fun x : E => x 2) := (EuclideanSpace.proj (2 : Fin 3)).continuous
    refine Continuous.prodMk ?_ h2
    have hc : Continuous (fun x : E => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp h0).add ((Complex.continuous_ofReal.comp h1).mul continuous_const)
    convert hc using 1; ext x; apply Complex.ext <;> simp
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp continuous_fst
    · exact Complex.continuous_im.comp continuous_fst
    · exact continuous_snd

-- Section 2: Continuous inverse for strictly monotone/antitone functions on compact [a, b]
lemma exists_continuous_inv_strictMonoOn {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn h (Set.Icc a b)) (hmono : StrictMonoOn h (Set.Icc a b)) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧
      (∀ z, τ z ∈ Set.Icc a b) ∧
      (∀ z ∈ Set.Icc (h a) (h b), h (τ z) = z) ∧
      (∀ t ∈ Set.Icc a b, τ (h t) = t) := by
  have hlt : h a < h b := hmono ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ hab
  let fwd : Set.Icc a b → Set.Icc (h a) (h b) := fun t =>
    ⟨h t.1, hmono.monotoneOn ⟨le_rfl, le_of_lt hab⟩ t.2 t.2.1,
      hmono.monotoneOn t.2 ⟨le_of_lt hab, le_rfl⟩ t.2.2⟩
  have hbij : Function.Bijective fwd := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hmono.injOn x.2 y.2 (congrArg Subtype.val hxy))
    · intro y
      have hy : y.1 ∈ h '' Set.Icc a b := intermediate_value_Icc (le_of_lt hab) hcont y.2
      rcases hy with ⟨t, ht, hht⟩
      exact ⟨⟨t, ht⟩, Subtype.ext hht⟩
  have hfwd_cont : Continuous fwd := (hcont.domRestrict).subtype_mk _
  let e : Set.Icc a b ≃ₜ Set.Icc (h a) (h b) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fwd hbij) hfwd_cont
  let τ : ℝ → ℝ := fun z =>
    (e.symm ⟨clampIcc (h a) (h b) z, clampIcc_mem (le_of_lt hlt) z⟩).1
  refine ⟨τ, continuous_subtype_val.comp (e.symm.continuous.comp
      ((clampIcc_continuous (h a) (h b)).subtype_mk _)),
    fun z => (e.symm _).2, ?_, ?_⟩
  · intro z hz
    have hcl : clampIcc (h a) (h b) z = z := clampIcc_eq_self hz.1 hz.2
    have h1 := e.apply_symm_apply ⟨z, hz⟩
    have h2 : fwd (e.symm ⟨z, hz⟩) = ⟨z, hz⟩ := h1
    have h3 : h (e.symm ⟨z, hz⟩).1 = z := congrArg Subtype.val h2
    have hsub : (⟨clampIcc (h a) (h b) z, clampIcc_mem (le_of_lt hlt) z⟩ : Set.Icc (h a) (h b)) = ⟨z, hz⟩ :=
      Subtype.ext hcl
    dsimp [τ]; rw [hsub]; exact h3
  · intro t ht
    have hht : h t ∈ Set.Icc (h a) (h b) :=
      ⟨hmono.monotoneOn ⟨le_rfl, le_of_lt hab⟩ ht ht.1,
       hmono.monotoneOn ht ⟨le_of_lt hab, le_rfl⟩ ht.2⟩
    have hcl : clampIcc (h a) (h b) (h t) = h t := clampIcc_eq_self hht.1 hht.2
    have h1 := e.symm_apply_apply ⟨t, ht⟩
    dsimp [τ]
    have heq : (⟨clampIcc (h a) (h b) (h t), clampIcc_mem (le_of_lt hlt) (h t)⟩ : Set.Icc (h a) (h b)) =
        e ⟨t, ht⟩ := Subtype.ext hcl
    rw [heq, h1]

lemma exists_continuous_inv_strictAntiOn {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn h (Set.Icc a b)) (hanti : StrictAntiOn h (Set.Icc a b)) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧
      (∀ z, τ z ∈ Set.Icc a b) ∧
      (∀ z ∈ Set.Icc (h b) (h a), h (τ z) = z) ∧
      (∀ t ∈ Set.Icc a b, τ (h t) = t) := by
  have hmono : StrictMonoOn (fun t => -h t) (Set.Icc a b) :=
    fun x hx y hy hxy => neg_lt_neg (hanti hx hy hxy)
  rcases exists_continuous_inv_strictMonoOn hab hcont.neg hmono with ⟨τ₀, hτc, hτm, hτr, hτl⟩
  refine ⟨fun z => τ₀ (-z), hτc.comp continuous_neg, fun z => hτm (-z), ?_, ?_⟩
  · intro z hz
    have h1 : -h (τ₀ (-z)) = -z := hτr (-z) ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
    linarith
  · intro t ht
    exact hτl t ht

-- Section 3: Packaged knot data in ℂ × ℝ after rotating u ↦ e₂
structure KnotData (γ : ℝ → E) where
  b : ℕ
  hb_pos : 1 ≤ b
  hb_curv : ENNReal.ofReal (2 * Real.pi * (b : ℝ)) ≤ totalCurv γ
  ΦE : E ≃ₜ ℂ × ℝ
  β : ℝ → ℂ × ℝ
  hβ_def : ∀ t, β t = ΦE (γ t)
  K : Set (ℂ × ℝ)
  hK_def : K = Set.range β
  s : Fin b → ℝ
  r : Fin b → ℝ
  hs_lt_r : ∀ k : Fin b, s k < r k
  hr_lt_next : ∀ k : Fin b, r k < if hk : k.1 + 1 < b then s ⟨k.1 + 1, hk⟩ else s ⟨0, by omega⟩ + 1
  zLo : Fin (2 * b) → ℝ
  zHi : Fin (2 * b) → ℝ
  hz_lt : ∀ α : Fin (2 * b), zLo α < zHi α
  tL : Fin (2 * b) → ℝ
  tR : Fin (2 * b) → ℝ
  ht_lt : ∀ α : Fin (2 * b), tL α < tR α
  branch : Fin (2 * b) → ℝ → ℂ
  τ : Fin (2 * b) → ℝ → ℝ
  hbranch_cont : ∀ α, Continuous (branch α)
  hτ_cont : ∀ α, Continuous (τ α)
  hτ_mem : ∀ α z, τ α z ∈ Set.Icc (tL α) (tR α)
  hbranch_eq : ∀ α z, branch α z = (β (τ α z)).1
  hτ_height : ∀ α z, z ∈ Set.Icc (zLo α) (zHi α) → (β (τ α z)).2 = z
  hτ_left : ∀ α t, t ∈ Set.Icc (tL α) (tR α) → τ α (β t).2 = t
  hK_iff : ∀ p : ℂ × ℝ, p ∈ K ↔ ∃ α : Fin (2 * b), p.2 ∈ Set.Icc (zLo α) (zHi α) ∧ p.1 = branch α p.2
  hK_closed : IsClosed K
  M_K : ℝ
  hM_K_pos : 0 < M_K
  hK_norm : ∀ p ∈ K, ‖p.1‖ < M_K
  zMin : ℝ
  zMax : ℝ
  hK_z : ∀ p ∈ K, zMin ≤ p.2 ∧ p.2 ≤ zMax
  -- Endpoint / critical height correspondences
  htL_even : ∀ (k : Fin b) (hk : 2 * k.1 < 2 * b), tL ⟨2 * k.1, hk⟩ = s k
  htR_even : ∀ (k : Fin b) (hk : 2 * k.1 < 2 * b), tR ⟨2 * k.1, hk⟩ = r k
  htL_odd : ∀ (k : Fin b) (hk : 2 * k.1 + 1 < 2 * b), tL ⟨2 * k.1 + 1, hk⟩ = r k
  htR_odd : ∀ (k : Fin b) (hk : 2 * k.1 + 1 < 2 * b),
    tR ⟨2 * k.1 + 1, hk⟩ = if h1 : k.1 + 1 < b then s ⟨k.1 + 1, h1⟩ else s ⟨0, by omega⟩ + 1
  hzHi_even : ∀ (k : Fin b) (hk : 2 * k.1 < 2 * b), zHi ⟨2 * k.1, hk⟩ = (β (s k)).2
  hzLo_even : ∀ (k : Fin b) (hk : 2 * k.1 < 2 * b), zLo ⟨2 * k.1, hk⟩ = (β (r k)).2
  hzLo_odd : ∀ (k : Fin b) (hk : 2 * k.1 + 1 < 2 * b), zLo ⟨2 * k.1 + 1, hk⟩ = (β (r k)).2
  hzHi_odd : ∀ (k : Fin b) (hk : 2 * k.1 + 1 < 2 * b),
    zHi ⟨2 * k.1 + 1, hk⟩ = (β (if h1 : k.1 + 1 < b then s ⟨k.1 + 1, h1⟩ else s ⟨0, by omega⟩)).2
  -- Critical heights finset
  Zcrit : Finset ℝ
  hZcrit_mem : ∀ z : ℝ, z ∈ Zcrit ↔ (∃ k : Fin b, (β (s k)).2 = z) ∨ (∃ k : Fin b, (β (r k)).2 = z)
  hZcrit_bounds : ∀ z ∈ Zcrit, zMin ≤ z ∧ z ≤ zMax
  -- Disjointness properties
  hbranch_disj_noncrit : ∀ α₁ α₂ : Fin (2 * b), α₁ ≠ α₂ →
    ∀ z : ℝ, z ∈ Set.Icc (zLo α₁) (zHi α₁) → z ∈ Set.Icc (zLo α₂) (zHi α₂) →
    z ∉ Zcrit → branch α₁ z ≠ branch α₂ z
  hbranch_disj_of_interior : ∀ α₁ α₂ : Fin (2 * b), α₁ ≠ α₂ →
    ∀ z : ℝ, zLo α₁ < z → z < zHi α₁ → z ∈ Set.Icc (zLo α₂) (zHi α₂) →
    branch α₁ z ≠ branch α₂ z
  hcrit_inj : ∀ (k₁ k₂ : Fin b),
    ((k₁ ≠ k₂ → β (s k₁) ≠ β (s k₂)) ∧
     (k₁ ≠ k₂ → β (r k₁) ≠ β (r k₂)) ∧
     β (s k₁) ≠ β (r k₂))
  hreg_ne_crit : ∀ (α : Fin (2 * b)) (z : ℝ), zLo α < z → z < zHi α →
    (∀ k : Fin b, (β (s k)).2 = z → branch α z ≠ (β (s k)).1) ∧
    (∀ k : Fin b, (β (r k)).2 = z → branch α z ≠ (β (r k)).1)
  hbranch_end_min : ∀ (k : Fin b) (hk0 : 2 * k.1 < 2 * b) (hk1 : 2 * k.1 + 1 < 2 * b),
    branch ⟨2 * k.1, hk0⟩ (β (r k)).2 = (β (r k)).1 ∧
    branch ⟨2 * k.1 + 1, hk1⟩ (β (r k)).2 = (β (r k)).1
  hbranch_end_max : ∀ (k : Fin b) (hk0 : 2 * k.1 < 2 * b)
      (hp : 2 * (if k.1 = 0 then b - 1 else k.1 - 1) + 1 < 2 * b),
    branch ⟨2 * k.1, hk0⟩ (β (s k)).2 = (β (s k)).1 ∧
    branch ⟨2 * (if k.1 = 0 then b - 1 else k.1 - 1) + 1, hp⟩ (β (s k)).2 = (β (s k)).1

lemma exists_knotData {γ : ℝ → E} (hcont : Continuous γ) (hper : Function.Periodic γ 1)
    (hinj : Set.InjOn γ (Set.Ico 0 1)) (D : MonotoneDecomp γ) :
    Nonempty (KnotData γ) := by
  classical
  rcases exists_frame_with_e2 D.u D.hu_norm with ⟨e0, e1, he0, he1, he01, he0u, he1u⟩
  rcases exists_isometry_of_frame e0 e1 D.u he0 he1 D.hu_norm he01 he0u he1u with ⟨L, _, _, hL2⟩
  let ΦE : E ≃ₜ ℂ × ℝ := L.toHomeomorph.trans toC3
  let β : ℝ → ℂ × ℝ := fun t => ΦE (γ t)
  have hβ_cont : Continuous β := ΦE.continuous.comp hcont
  have hβ_per : Function.Periodic β 1 := fun t => by dsimp [β]; rw [hper t]
  have hβ_z : ∀ t, (β t).2 = ⟪γ t, D.u⟫ := fun t => by
    dsimp [β, ΦE, toC3]
    change (L (γ t)) 2 = ⟪γ t, D.u⟫
    rw [hL2, real_inner_comm]
  have hβ_inj_period : ∀ x y : ℝ, β x = β y → ∃ m : ℤ, x - y = (m : ℝ) := by
    intro x y hxy
    have hγ : γ x = γ y := L.injective (toC3.injective hxy)
    let mx : ℤ := Int.floor x
    let my : ℤ := Int.floor y
    have hx' : x - (mx : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩
    have hy' : y - (my : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le y), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)⟩
    have hγx : γ (x - (mx : ℝ)) = γ x := by
      have h1 := hper.int_mul mx (x - (mx : ℝ))
      simpa [mul_one, sub_add_cancel] using h1.symm
    have hγy : γ (y - (my : ℝ)) = γ y := by
      have h1 := hper.int_mul my (y - (my : ℝ))
      simpa [mul_one, sub_add_cancel] using h1.symm
    have heq : x - (mx : ℝ) = y - (my : ℝ) := hinj hx' hy' (by rw [hγx, hγy, hγ])
    refine ⟨mx - my, ?_⟩
    push_cast; linarith
  let b := D.b
  have hb_pos : 1 ≤ b := D.hb_pos
  let nextS (k : Fin b) : ℝ :=
    if hk : k.1 + 1 < b then D.s ⟨k.1 + 1, hk⟩ else D.s ⟨0, by omega⟩ + 1
  let tL (α : Fin (2 * b)) : ℝ :=
    if α.1 % 2 = 0 then D.s ⟨α.1 / 2, by omega⟩ else D.r ⟨α.1 / 2, by omega⟩
  let tR (α : Fin (2 * b)) : ℝ :=
    if α.1 % 2 = 0 then D.r ⟨α.1 / 2, by omega⟩ else nextS ⟨α.1 / 2, by omega⟩
  have ht_lt : ∀ α : Fin (2 * b), tL α < tR α := by
    intro α; dsimp [tL, tR]
    split_ifs
    · exact D.hs_lt_r _
    · exact D.hr_lt_next _
  have htL_next : ∀ (α : Fin (2 * b)) (h : α.1 + 1 < 2 * b), tR α = tL ⟨α.1 + 1, h⟩ := by
    intro α h
    dsimp [tL, tR, nextS]
    by_cases hev : α.1 % 2 = 0
    · rw [if_pos hev, if_neg (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
    · rw [if_neg hev, if_pos (by omega), dif_pos (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
  have ht_mono_L : StrictMono tL := by
    have hstep : ∀ i : ℕ, (hi : i + 1 < 2 * b) → tL ⟨i, by omega⟩ < tL ⟨i + 1, hi⟩ := by
      intro i hi
      rw [← htL_next ⟨i, by omega⟩ hi]
      exact ht_lt ⟨i, by omega⟩
    intro i j hij
    have hrec : ∀ d : ℕ, ∀ i : ℕ, (hi : i + d < 2 * b) → 0 < d →
        tL ⟨i, by omega⟩ < tL ⟨i + d, hi⟩ := by
      intro d
      induction d with
      | zero => intro _ _ h; omega
      | succ d ih =>
        intro i hi _
        rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
        · simpa using hstep i hi
        · exact lt_trans (ih i (by omega) hd) (hstep (i + d) (by omega))
    have hd : 0 < j.1 - i.1 := by have : i.1 < j.1 := hij; omega
    have hj : i.1 + (j.1 - i.1) = j.1 := by have : i.1 < j.1 := hij; omega
    have h1 := hrec (j.1 - i.1) i.1 (by omega) hd
    have heq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin (2 * b)) = j := Fin.ext hj
    rwa [heq] at h1
  have ht_bounds : ∀ α : Fin (2 * b), D.s ⟨0, by omega⟩ ≤ tL α ∧ tR α ≤ D.s ⟨0, by omega⟩ + 1 := by
    intro α
    have h0 : tL ⟨0, by omega⟩ = D.s ⟨0, by omega⟩ := by simp [tL]
    have hlast : tR ⟨2 * b - 1, by omega⟩ = D.s ⟨0, by omega⟩ + 1 := by
      dsimp [tR, nextS]
      rw [if_neg (by omega), dif_neg (by omega)]
    constructor
    · rw [← h0]; exact ht_mono_L.monotone (Fin.le_def.mpr (Nat.zero_le α.1))
    · by_cases htop : α.1 + 1 < 2 * b
      · rw [htL_next α htop]
        have hle : tL ⟨α.1 + 1, htop⟩ ≤ tL ⟨2 * b - 1, by omega⟩ :=
          ht_mono_L.monotone (Fin.le_def.mpr (by dsimp; omega))
        exact le_trans hle (le_of_lt (hlast ▸ ht_lt ⟨2 * b - 1, by omega⟩))
      · have hα_lt : α.1 < 2 * b := α.2
        have heq : α = ⟨2 * b - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq, hlast]
  have hcover : ∀ t ∈ Set.Icc (D.s ⟨0, by omega⟩) (D.s ⟨0, by omega⟩ + 1),
      ∃ α : Fin (2 * b), t ∈ Set.Icc (tL α) (tR α) := by
    intro t ⟨hlo, hhi⟩
    let S : Finset (Fin (2 * b)) := Finset.univ.filter (fun α => tL α ≤ t)
    have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [tL] using hlo⟩⟩
    let α := S.max' hSne
    have hα_le : tL α ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    refine ⟨α, hα_le, ?_⟩
    by_cases htop : α.1 + 1 < 2 * b
    · rw [htL_next α htop]
      by_contra hgt; push Not at hgt
      have hmem : (⟨α.1 + 1, htop⟩ : Fin (2 * b)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt⟩
      have hle := Finset.le_max' S _ hmem
      have : α.1 + 1 ≤ α.1 := hle
      omega
    · have hα_lt : α.1 < 2 * b := α.2
      have heq : α = ⟨2 * b - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]
      have hlast : tR ⟨2 * b - 1, by omega⟩ = D.s ⟨0, by omega⟩ + 1 := by
        dsimp [tR, nextS]; rw [if_neg (by omega), dif_neg (by omega)]
      rwa [hlast]
  let zLo (α : Fin (2 * b)) : ℝ :=
    if α.1 % 2 = 0 then (β (tR α)).2 else (β (tL α)).2
  let zHi (α : Fin (2 * b)) : ℝ :=
    if α.1 % 2 = 0 then (β (tL α)).2 else (β (tR α)).2
  have hinv_ex : ∀ α : Fin (2 * b),
      ∃ τ : ℝ → ℝ, Continuous τ ∧
        (∀ z, τ z ∈ Set.Icc (tL α) (tR α)) ∧
        (∀ z ∈ Set.Icc (zLo α) (zHi α), (β (τ z)).2 = z) ∧
        (∀ t ∈ Set.Icc (tL α) (tR α), τ (β t).2 = t) := by
    intro α
    have hh_cont : ContinuousOn (fun t => (β t).2) (Set.Icc (tL α) (tR α)) :=
      (continuous_snd.comp hβ_cont).continuousOn
    by_cases hev : α.1 % 2 = 0
    · have hanti : StrictAntiOn (fun t => (β t).2) (Set.Icc (tL α) (tR α)) := by
        intro x hx y hy hxy
        dsimp; rw [hβ_z, hβ_z]
        dsimp [tL, tR] at hx hy; rw [if_pos hev, if_pos hev] at hx hy
        exact D.hanti ⟨α.1 / 2, by omega⟩ hx hy hxy
      simpa [zLo, zHi, hev] using exists_continuous_inv_strictAntiOn (ht_lt α) hh_cont hanti
    · have hmono : StrictMonoOn (fun t => (β t).2) (Set.Icc (tL α) (tR α)) := by
        intro x hx y hy hxy
        dsimp; rw [hβ_z, hβ_z]
        dsimp [tL, tR] at hx hy; rw [if_neg hev, if_neg hev] at hx hy
        exact D.hmono ⟨α.1 / 2, by omega⟩ hx hy hxy
      simpa [zLo, zHi, hev] using exists_continuous_inv_strictMonoOn (ht_lt α) hh_cont hmono
  let τ : Fin (2 * b) → ℝ → ℝ := fun α => Classical.choose (hinv_ex α)
  have hτ_spec : ∀ α, Continuous (τ α) ∧ (∀ z, τ α z ∈ Set.Icc (tL α) (tR α)) ∧
      (∀ z ∈ Set.Icc (zLo α) (zHi α), (β (τ α z)).2 = z) ∧
      (∀ t ∈ Set.Icc (tL α) (tR α), τ α (β t).2 = t) := fun α => Classical.choose_spec (hinv_ex α)
  let branch : Fin (2 * b) → ℝ → ℂ := fun α z => (β (τ α z)).1
  have hz_lt : ∀ α : Fin (2 * b), zLo α < zHi α := by
    intro α; dsimp [zLo, zHi]
    split_ifs with hev
    · rw [hβ_z, hβ_z]; dsimp [tL, tR]; rw [if_pos hev, if_pos hev]
      exact D.hanti ⟨α.1 / 2, by omega⟩ ⟨le_rfl, le_of_lt (D.hs_lt_r _)⟩
        ⟨le_of_lt (D.hs_lt_r _), le_rfl⟩ (D.hs_lt_r _)
    · rw [hβ_z, hβ_z]; dsimp [tL, tR]; rw [if_neg hev, if_neg hev]
      exact D.hmono ⟨α.1 / 2, by omega⟩ ⟨le_rfl, le_of_lt (D.hr_lt_next _)⟩
        ⟨le_of_lt (D.hr_lt_next _), le_rfl⟩ (D.hr_lt_next _)
  let K : Set (ℂ × ℝ) := Set.range β
  have hK_eq_image : K = β '' Set.Icc (D.s ⟨0, by omega⟩) (D.s ⟨0, by omega⟩ + 1) := by
    ext p; constructor
    · rintro ⟨t, rfl⟩
      let m : ℤ := Int.floor (t - D.s ⟨0, by omega⟩)
      let t' : ℝ := t - (m : ℝ)
      have ht'_mem : t' ∈ Set.Icc (D.s ⟨0, by omega⟩) (D.s ⟨0, by omega⟩ + 1) := by
        have h1 := Int.floor_le (t - D.s ⟨0, by omega⟩)
        have h2 := Int.lt_floor_add_one (t - D.s ⟨0, by omega⟩)
        exact ⟨by dsimp [t']; linarith, by dsimp [t']; linarith⟩
      refine ⟨t', ht'_mem, ?_⟩
      have h1 := hβ_per.int_mul m t'
      simpa [t', mul_one, sub_add_cancel] using h1.symm
    · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  have hK_compact : IsCompact K := by
    rw [hK_eq_image]; exact isCompact_Icc.image hβ_cont
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_iff : ∀ p : ℂ × ℝ, p ∈ K ↔ ∃ α : Fin (2 * b), p.2 ∈ Set.Icc (zLo α) (zHi α) ∧ p.1 = branch α p.2 := by
    intro p; constructor
    · intro hp
      rw [hK_eq_image] at hp
      rcases hp with ⟨t, ht, rfl⟩
      rcases hcover t ht with ⟨α, htα⟩
      have hz_mem : (β t).2 ∈ Set.Icc (zLo α) (zHi α) := by
        dsimp [zLo, zHi]
        split_ifs with hev
        · let k : Fin b := ⟨α.1 / 2, by omega⟩
          have htL_eq : tL α = D.s k := by dsimp [tL, k]; rw [if_pos hev]
          have htR_eq : tR α = D.r k := by dsimp [tR, k]; rw [if_pos hev]
          rw [htL_eq, htR_eq] at htα ⊢
          rw [hβ_z, hβ_z, hβ_z]
          exact ⟨(D.hanti k).antitoneOn htα ⟨le_of_lt (D.hs_lt_r k), le_rfl⟩ htα.2,
            (D.hanti k).antitoneOn ⟨le_rfl, le_of_lt (D.hs_lt_r k)⟩ htα htα.1⟩
        · let k : Fin b := ⟨α.1 / 2, by omega⟩
          have htL_eq : tL α = D.r k := by dsimp [tL, k]; rw [if_neg hev]
          have htR_eq : tR α = nextS k := by dsimp [tR, k]; rw [if_neg hev]
          rw [htL_eq, htR_eq] at htα ⊢
          rw [hβ_z, hβ_z, hβ_z]
          exact ⟨(D.hmono k).monotoneOn ⟨le_rfl, le_of_lt (D.hr_lt_next k)⟩ htα htα.1,
            (D.hmono k).monotoneOn htα ⟨le_of_lt (D.hr_lt_next k), le_rfl⟩ htα.2⟩
      refine ⟨α, hz_mem, ?_⟩
      dsimp [branch]
      rw [(hτ_spec α).2.2.2 t htα]
    · rintro ⟨α, hz, hw⟩
      refine ⟨τ α p.2, ?_⟩
      apply Prod.ext
      · exact hw.symm
      · exact (hτ_spec α).2.2.1 p.2 hz
  -- Bounds M_K, zMin, zMax from compactness of K
  have hK_ne : K.Nonempty := ⟨β 0, 0, rfl⟩
  rcases hK_compact.exists_isMaxOn hK_ne (continuous_norm.comp continuous_fst).continuousOn with ⟨pM, _, hpM⟩
  rcases hK_compact.exists_isMinOn hK_ne continuous_snd.continuousOn with ⟨pMin, _, hpMin⟩
  rcases hK_compact.exists_isMaxOn hK_ne continuous_snd.continuousOn with ⟨pMax, _, hpMax⟩
  let M_K := ‖pM.1‖ + 1
  let zMin := pMin.2
  let zMax := pMax.2
  let Zcrit : Finset ℝ :=
    (Finset.univ.image fun k : Fin b => (β (D.s k)).2) ∪
    (Finset.univ.image fun k : Fin b => (β (D.r k)).2)
  have hZcrit_mem : ∀ z : ℝ, z ∈ Zcrit ↔ (∃ k : Fin b, (β (D.s k)).2 = z) ∨ (∃ k : Fin b, (β (D.r k)).2 = z) := by
    intro z; simp [Zcrit]
  have hZcrit_bounds : ∀ z ∈ Zcrit, zMin ≤ z ∧ z ≤ zMax := by
    intro z hz
    rcases (hZcrit_mem z).mp hz with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨hpMin ⟨D.s k, rfl⟩, hpMax ⟨D.s k, rfl⟩⟩
    · exact ⟨hpMin ⟨D.r k, rfl⟩, hpMax ⟨D.r k, rfl⟩⟩
  -- Key helper: interior point of [tL α, tR α] cannot coincide mod 1 with any point of [tL α', tR α'] for α ≠ α'
  have ht_sep : ∀ (α₁ α₂ : Fin (2 * b)) (t₁ t₂ : ℝ), α₁ ≠ α₂ →
      t₁ ∈ Set.Ioo (tL α₁) (tR α₁) → t₂ ∈ Set.Icc (tL α₂) (tR α₂) → β t₁ ≠ β t₂ := by
    intro α₁ α₂ t₁ t₂ hne ht₁ ht₂ hβeq
    rcases hβ_inj_period t₁ t₂ hβeq with ⟨m, hm⟩
    have hb1 := ht_bounds α₁
    have hb2 := ht_bounds α₂
    have hlt1 : D.s ⟨0, by omega⟩ < t₁ := lt_of_le_of_lt hb1.1 ht₁.1
    have hlt2 : t₁ < D.s ⟨0, by omega⟩ + 1 := lt_of_lt_of_le ht₁.2 hb1.2
    have hdiff_lt : |t₁ - t₂| < 1 := by
      rw [abs_lt]; constructor <;> linarith [ht₂.1, ht₂.2, hb2.1, hb2.2]
    have hm0 : m = 0 := by
      by_contra hne0
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne0
      rw [← hm] at this; linarith
    have ht_eq : t₁ = t₂ := by rw [hm0, Int.cast_zero] at hm; linarith
    subst ht_eq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : tR α₁ ≤ tL α₂ := by
        rw [htL_next α₁ (by have := α₂.2; omega)]
        exact ht_mono_L.monotone (Fin.le_def.mpr (by dsimp; omega))
      linarith [ht₁.2, ht₂.1]
    · have hle : tR α₂ ≤ tL α₁ := by
        rw [htL_next α₂ (by have := α₁.2; omega)]
        exact ht_mono_L.monotone (Fin.le_def.mpr (by dsimp; omega))
      linarith [ht₁.1, ht₂.2]
  have hτ_interior : ∀ α z, zLo α < z → z < zHi α → τ α z ∈ Set.Ioo (tL α) (tR α) := by
    intro α z hlo hhi
    have hm := (hτ_spec α).2.1 z
    have hhz := (hτ_spec α).2.2.1 z ⟨le_of_lt hlo, le_of_lt hhi⟩
    refine ⟨lt_of_le_of_ne hm.1 fun he => ?_, lt_of_le_of_ne hm.2 fun he => ?_⟩
    · rw [← he] at hhz; dsimp [zLo, zHi] at hlo hhi; split_ifs at hlo hhi <;> linarith
    · rw [he] at hhz; dsimp [zLo, zHi] at hlo hhi; split_ifs at hlo hhi <;> linarith
  have hbranch_disj_of_interior : ∀ α₁ α₂ : Fin (2 * b), α₁ ≠ α₂ →
      ∀ z : ℝ, zLo α₁ < z → z < zHi α₁ → z ∈ Set.Icc (zLo α₂) (zHi α₂) →
      branch α₁ z ≠ branch α₂ z := by
    intro α₁ α₂ hne z hlo hhi hz₂ hEq
    have hβeq : β (τ α₁ z) = β (τ α₂ z) := Prod.ext hEq
      (by rw [(hτ_spec α₁).2.2.1 z ⟨le_of_lt hlo, le_of_lt hhi⟩, (hτ_spec α₂).2.2.1 z hz₂])
    exact ht_sep α₁ α₂ (τ α₁ z) (τ α₂ z) hne (hτ_interior α₁ z hlo hhi) ((hτ_spec α₂).2.1 z) hβeq
  have hzEnd_in_Zcrit : ∀ α : Fin (2 * b), zLo α ∈ Zcrit ∧ zHi α ∈ Zcrit := by
    intro α
    dsimp [zLo, zHi, tL, tR, nextS]
    by_cases hev : α.1 % 2 = 0
    · rw [if_pos hev, if_pos hev, if_pos hev, if_pos hev]
      exact ⟨(hZcrit_mem _).mpr (Or.inr ⟨⟨α.1 / 2, by omega⟩, rfl⟩),
        (hZcrit_mem _).mpr (Or.inl ⟨⟨α.1 / 2, by omega⟩, rfl⟩)⟩
    · rw [if_neg hev, if_neg hev, if_neg hev, if_neg hev]
      refine ⟨(hZcrit_mem _).mpr (Or.inr ⟨⟨α.1 / 2, by omega⟩, rfl⟩), ?_⟩
      split_ifs with h1
      · exact (hZcrit_mem _).mpr (Or.inl ⟨⟨α.1 / 2 + 1, h1⟩, rfl⟩)
      · rw [hβ_per]; exact (hZcrit_mem _).mpr (Or.inl ⟨⟨0, by omega⟩, rfl⟩)
  have hbranch_disj_noncrit : ∀ α₁ α₂ : Fin (2 * b), α₁ ≠ α₂ →
      ∀ z : ℝ, z ∈ Set.Icc (zLo α₁) (zHi α₁) → z ∈ Set.Icc (zLo α₂) (zHi α₂) →
      z ∉ Zcrit → branch α₁ z ≠ branch α₂ z := by
    intro α₁ α₂ hne z hz₁ hz₂ hnc
    have hlo : zLo α₁ < z := lt_of_le_of_ne hz₁.1 fun he => hnc (he ▸ (hzEnd_in_Zcrit α₁).1)
    have hhi : z < zHi α₁ := lt_of_le_of_ne hz₁.2 fun he => hnc (he ▸ (hzEnd_in_Zcrit α₁).2)
    exact hbranch_disj_of_interior α₁ α₂ hne z hlo hhi hz₂
  have htL_in_Ico : ∀ α : Fin (2 * b), tL α ∈ Set.Ico (D.s ⟨0, by omega⟩) (D.s ⟨0, by omega⟩ + 1) := by
    intro α
    have hb := ht_bounds α
    exact ⟨hb.1, lt_of_lt_of_le (ht_lt α) hb.2⟩
  have hβ_inj_tL : Function.Injective (fun α : Fin (2 * b) => β (tL α)) := by
    intro α₁ α₂ hEq
    rcases hβ_inj_period (tL α₁) (tL α₂) hEq with ⟨m, hm⟩
    have h1 := htL_in_Ico α₁
    have h2 := htL_in_Ico α₂
    have hdiff : |tL α₁ - tL α₂| < 1 := by rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hm0 : m = 0 := by
      by_contra hne0
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne0
      rw [← hm] at this; linarith
    have heq : tL α₁ = tL α₂ := by rw [hm0, Int.cast_zero] at hm; linarith
    exact ht_mono_L.injective heq
  have htL_even : ∀ (k : Fin b) (hk : 2 * k.1 < 2 * b), tL ⟨2 * k.1, hk⟩ = D.s k := by
    intro k hk; dsimp [tL]; rw [if_pos (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
  have htR_even : ∀ (k : Fin b) (hk : 2 * k.1 < 2 * b), tR ⟨2 * k.1, hk⟩ = D.r k := by
    intro k hk; dsimp [tR]; rw [if_pos (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
  have htL_odd : ∀ (k : Fin b) (hk : 2 * k.1 + 1 < 2 * b), tL ⟨2 * k.1 + 1, hk⟩ = D.r k := by
    intro k hk; dsimp [tL]; rw [if_neg (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
  have htR_odd : ∀ (k : Fin b) (hk : 2 * k.1 + 1 < 2 * b),
      tR ⟨2 * k.1 + 1, hk⟩ = if h1 : k.1 + 1 < b then D.s ⟨k.1 + 1, h1⟩ else D.s ⟨0, by omega⟩ + 1 := by
    intro k hk; dsimp [tR, nextS]; rw [if_neg (by omega)]
    have hdiv : (2 * k.1 + 1) / 2 = k.1 := by omega
    simp only [hdiv]
  have hcrit_inj : ∀ (k₁ k₂ : Fin b),
      ((k₁ ≠ k₂ → β (D.s k₁) ≠ β (D.s k₂)) ∧
       (k₁ ≠ k₂ → β (D.r k₁) ≠ β (D.r k₂)) ∧
       β (D.s k₁) ≠ β (D.r k₂)) := by
    intro k₁ k₂
    refine ⟨fun hne heq => hne ?_, fun hne heq => hne ?_, fun heq => ?_⟩
    · rw [← htL_even k₁ (by omega), ← htL_even k₂ (by omega)] at heq
      have := hβ_inj_tL heq
      have hval := congrArg Fin.val this; dsimp at hval; exact Fin.ext (by omega)
    · rw [← htL_odd k₁ (by omega), ← htL_odd k₂ (by omega)] at heq
      have := hβ_inj_tL heq
      have hval := congrArg Fin.val this; dsimp at hval; exact Fin.ext (by omega)
    · rw [← htL_even k₁ (by omega), ← htL_odd k₂ (by omega)] at heq
      have := hβ_inj_tL heq
      have hval := congrArg Fin.val this; dsimp at hval; omega
  have hreg_ne_crit : ∀ (α : Fin (2 * b)) (z : ℝ), zLo α < z → z < zHi α →
      (∀ k : Fin b, (β (D.s k)).2 = z → branch α z ≠ (β (D.s k)).1) ∧
      (∀ k : Fin b, (β (D.r k)).2 = z → branch α z ≠ (β (D.r k)).1) := by
    intro α z hlo hhi
    have hint := hτ_interior α z hlo hhi
    have hhz := (hτ_spec α).2.2.1 z ⟨le_of_lt hlo, le_of_lt hhi⟩
    have hnot_tL : ∀ α' : Fin (2 * b), (β (tL α')).2 = z → branch α z ≠ (β (tL α')).1 := by
      intro α' hα'z hEq
      have hβeq : β (τ α z) = β (tL α') := Prod.ext hEq (by rw [hhz, hα'z])
      by_cases hsame : α = α'
      · subst hsame
        have ht1 := (hτ_spec α).2.2.2 (tL α) ⟨le_rfl, le_of_lt (ht_lt α)⟩
        rw [hα'z] at ht1
        linarith [hint.1]
      · exact ht_sep α α' (τ α z) (tL α') hsame hint ⟨le_rfl, le_of_lt (ht_lt α')⟩ hβeq
    constructor
    · intro k hkz
      rw [← htL_even k (by omega)] at hkz ⊢
      exact hnot_tL ⟨2 * k.1, by omega⟩ hkz
    · intro k hkz
      rw [← htL_odd k (by omega)] at hkz ⊢
      exact hnot_tL ⟨2 * k.1 + 1, by omega⟩ hkz
  refine ⟨{
    b := b, hb_pos := hb_pos, hb_curv := D.hb_curv,
    ΦE := ΦE, β := β, hβ_def := fun _ => rfl, K := K, hK_def := rfl,
    s := D.s, r := D.r, hs_lt_r := D.hs_lt_r, hr_lt_next := D.hr_lt_next,
    zLo := zLo, zHi := zHi, hz_lt := hz_lt,
    tL := tL, tR := tR, ht_lt := ht_lt,
    branch := branch, τ := τ,
    hbranch_cont := fun α => (continuous_fst.comp hβ_cont).comp (hτ_spec α).1,
    hτ_cont := fun α => (hτ_spec α).1,
    hτ_mem := fun α => (hτ_spec α).2.1,
    hbranch_eq := fun _ _ => rfl,
    hτ_height := fun α => (hτ_spec α).2.2.1,
    hτ_left := fun α => (hτ_spec α).2.2.2,
    hK_iff := hK_iff, hK_closed := hK_closed,
    M_K := M_K, hM_K_pos := by dsimp [M_K]; linarith [norm_nonneg pM.1],
    hK_norm := fun p hp => by have := hpM hp; dsimp [M_K] at *; linarith,
    zMin := zMin, zMax := zMax,
    hK_z := fun p hp => ⟨hpMin hp, hpMax hp⟩,
    htL_even := htL_even, htR_even := htR_even, htL_odd := htL_odd, htR_odd := htR_odd,
    hzHi_even := fun k hk => by dsimp [zHi]; rw [if_pos (by omega), htL_even k hk],
    hzLo_even := fun k hk => by dsimp [zLo]; rw [if_pos (by omega), htR_even k hk],
    hzLo_odd := fun k hk => by dsimp [zLo]; rw [if_neg (by omega), htL_odd k hk],
    hzHi_odd := fun k hk => by
      dsimp [zHi]; rw [if_neg (by omega), htR_odd k hk]
      split_ifs with h1
      · rfl
      · exact congrArg Prod.snd (hβ_per (D.s ⟨0, by omega⟩)),
    Zcrit := Zcrit, hZcrit_mem := hZcrit_mem, hZcrit_bounds := hZcrit_bounds,
    hbranch_disj_noncrit := hbranch_disj_noncrit,
    hbranch_disj_of_interior := hbranch_disj_of_interior,
    hcrit_inj := hcrit_inj, hreg_ne_crit := hreg_ne_crit,
    hbranch_end_min := fun k hk0 hk1 => by
      constructor
      · dsimp [branch]
        have hm : D.r k ∈ Set.Icc (tL ⟨2 * k.1, hk0⟩) (tR ⟨2 * k.1, hk0⟩) := by
          rw [htL_even k hk0, htR_even k hk0]; exact ⟨le_of_lt (D.hs_lt_r k), le_rfl⟩
        rw [(hτ_spec ⟨2 * k.1, hk0⟩).2.2.2 (D.r k) hm]
      · dsimp [branch]
        have hm : D.r k ∈ Set.Icc (tL ⟨2 * k.1 + 1, hk1⟩) (tR ⟨2 * k.1 + 1, hk1⟩) := by
          rw [htL_odd k hk1, htR_odd k hk1]; exact ⟨le_rfl, le_of_lt (D.hr_lt_next k)⟩
        rw [(hτ_spec ⟨2 * k.1 + 1, hk1⟩).2.2.2 (D.r k) hm],
    hbranch_end_max := fun k hk0 hp => by
      constructor
      · dsimp [branch]
        have hm : D.s k ∈ Set.Icc (tL ⟨2 * k.1, hk0⟩) (tR ⟨2 * k.1, hk0⟩) := by
          rw [htL_even k hk0, htR_even k hk0]; exact ⟨le_rfl, le_of_lt (D.hs_lt_r k)⟩
        rw [(hτ_spec ⟨2 * k.1, hk0⟩).2.2.2 (D.s k) hm]
      · dsimp [branch]
        by_cases hkzero : k.1 = 0
        · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hkzero
          let α : Fin (2 * b) := ⟨2 * (if k.1 = 0 then b - 1 else k.1 - 1) + 1, hp⟩
          have hα : α = ⟨2 * (b - 1) + 1, by omega⟩ := Fin.ext (by dsimp [α]; simp [hkzero])
          have hm : D.s k + 1 ∈ Set.Icc (tL α) (tR α) := by
            have h1 := htL_odd ⟨b - 1, by omega⟩ (by omega)
            have h2 := htR_odd ⟨b - 1, by omega⟩ (by omega)
            have hsk : D.s k = D.s ⟨0, by omega⟩ := congrArg D.s hk_eq
            rw [hα, h1, h2, dif_neg (by dsimp; omega), hsk]
            have hlt := D.hr_lt_next ⟨b - 1, by omega⟩
            rw [dif_neg (by dsimp; omega)] at hlt
            exact ⟨le_of_lt hlt, le_rfl⟩
          have hper2 : (β (D.s k)).2 = (β (D.s k + 1)).2 :=
            (congrArg Prod.snd (hβ_per (D.s k))).symm
          rw [hper2, (hτ_spec α).2.2.2 (D.s k + 1) hm]
          exact congrArg Prod.fst (hβ_per (D.s k))
        · let α : Fin (2 * b) := ⟨2 * (if k.1 = 0 then b - 1 else k.1 - 1) + 1, hp⟩
          have hα : α = ⟨2 * (k.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp [α]; simp [hkzero])
          have hklt : k.1 < b := k.2
          have hm : D.s k ∈ Set.Icc (tL α) (tR α) := by
            rw [hα, htL_odd ⟨k.1 - 1, by omega⟩ (by omega), htR_odd ⟨k.1 - 1, by omega⟩ (by omega),
              dif_pos (by dsimp; omega)]
            have hlt := D.hr_lt_next ⟨k.1 - 1, by omega⟩
            rw [dif_pos (by dsimp; omega)] at hlt
            have hkeq : (⟨k.1 - 1 + 1, by omega⟩ : Fin b) = k := Fin.ext (by dsimp; omega)
            rw [hkeq] at hlt ⊢
            exact ⟨le_of_lt hlt, le_rfl⟩
          rw [(hτ_spec α).2.2.2 (D.s k) hm] }⟩

-- Section 4: Sublevel complements X_sub and global path-connectedness
def Xsub (K : Set (ℂ × ℝ)) (t : ℝ) : Set (ℂ × ℝ) :=
  {p : ℂ × ℝ | p.2 < t ∧ p ∉ K}

lemma isOpen_Xsub {K : Set (ℂ × ℝ)} (hK : IsClosed K) (t : ℝ) : IsOpen (Xsub K t) :=
  (isOpen_lt continuous_snd continuous_const).inter hK.isOpen_compl

lemma knotData_slice_fin {γ : ℝ → E} (KD : KnotData γ) (z : ℝ) :
    ∃ F : Finset ℂ, ∀ w : ℂ, (w, z) ∈ KD.K → w ∈ F := by
  classical
  refine ⟨Finset.univ.image (fun α : Fin (2 * KD.b) => KD.branch α z), fun w hw => ?_⟩
  rcases (KD.hK_iff (w, z)).mp hw with ⟨α, _, hw'⟩
  dsimp at hw'
  rw [hw']
  exact Finset.mem_image_of_mem _ (Finset.mem_univ α)

lemma isPathConnected_Xsub {γ : ℝ → E} (KD : KnotData γ) {t : ℝ} (ht : KD.zMin - 1 < t) :
    IsPathConnected (Xsub KD.K t) := by
  let p₀ : ℂ × ℝ := (0, KD.zMin - 1)
  have hp₀_mem : p₀ ∈ Xsub KD.K t := ⟨ht, fun hK => by have := (KD.hK_z _ hK).1; dsimp [p₀] at this; linarith⟩
  refine ⟨p₀, hp₀_mem, fun p ⟨hpt, hpK⟩ => ?_⟩
  let Rbig : ℝ := max ‖p.1‖ KD.M_K + 2
  have hRbig : 0 < Rbig := by dsimp [Rbig]; linarith [le_max_right ‖p.1‖ KD.M_K, KD.hM_K_pos]
  rcases knotData_slice_fin KD p.2 with ⟨F, hF⟩
  classical
  let F' : Finset ℂ := F.filter (fun w => (w, p.2) ∈ KD.K)
  have hp_notF' : p.1 ∉ F' := fun hm => hpK (Finset.mem_filter.mp hm).2
  let wout : ℂ := ((Rbig - 1 : ℝ) : ℂ)
  have hwout_norm : ‖wout‖ = Rbig - 1 := by
    dsimp [wout]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by dsimp [Rbig]; linarith [le_max_right ‖p.1‖ KD.M_K, KD.hM_K_pos])]
  have hwout_notF' : wout ∉ F' := by
    intro hm
    have hK := (Finset.mem_filter.mp hm).2
    have hlt := KD.hK_norm (wout, p.2) hK
    dsimp [Rbig] at hwout_norm
    linarith [le_max_right ‖p.1‖ KD.M_K]
  have hp_ball : ‖p.1 - 0‖ < Rbig := by
    rw [sub_zero]; dsimp [Rbig]; linarith [le_max_left ‖p.1‖ KD.M_K]
  have hwout_ball : ‖wout - 0‖ < Rbig := by rw [sub_zero, hwout_norm]; linarith
  rcases joinedIn_ball_diff_finset hRbig 0 F' hwout_ball hp_ball hwout_notF' hp_notF' with ⟨γh, hγh⟩
  have hseg3 : JoinedIn (Xsub KD.K t) (wout, p.2) p := by
    refine ⟨{
      toFun := fun s => (γh s, p.2)
      continuous_toFun := γh.continuous.prodMk continuous_const
      source' := by apply Prod.ext; exact γh.source; rfl
      target' := by apply Prod.ext; exact γh.target; rfl }, fun s => by
        dsimp only [Path.coe_mk_mk]
        exact ⟨hpt, fun hK => (hγh s).2 (Finset.mem_filter.mpr ⟨hF _ hK, hK⟩)⟩⟩
  have hseg2 : JoinedIn (Xsub KD.K t) (wout, KD.zMin - 1) (wout, p.2) := by
    refine ⟨{
      toFun := fun s => (wout, (1 - (s : ℝ)) * (KD.zMin - 1) + (s : ℝ) * p.2)
      continuous_toFun := continuous_const.prodMk
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const))
      source' := by simp
      target' := by simp }, fun s => by
        dsimp only [Path.coe_mk_mk]
        refine ⟨convex_lt s.2.1 s.2.2 ht hpt, fun hK => ?_⟩
        have hlt := KD.hK_norm _ hK
        dsimp [Rbig] at hwout_norm
        linarith [le_max_right ‖p.1‖ KD.M_K]⟩
  have hseg1 : JoinedIn (Xsub KD.K t) p₀ (wout, KD.zMin - 1) := by
    refine ⟨{
      toFun := fun s => (((s : ℝ) : ℂ) * wout, KD.zMin - 1)
      continuous_toFun := ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const).prodMk
        continuous_const
      source' := by simp [p₀]
      target' := by simp }, fun s => by
        dsimp only [Path.coe_mk_mk]
        exact ⟨ht, fun hK => by have := (KD.hK_z _ hK).1; linarith⟩⟩
  exact (hseg1.trans hseg2).trans hseg3

lemma isPathConnected_Kcompl {γ : ℝ → E} (KD : KnotData γ) :
    IsPathConnected KD.Kᶜ := by
  let p₀ : ℂ × ℝ := (0, KD.zMin - 1)
  have hp₀ : p₀ ∈ KD.Kᶜ := fun hK => by have := (KD.hK_z _ hK).1; dsimp [p₀] at this; linarith
  refine ⟨p₀, hp₀, fun p hp => ?_⟩
  let t := max p.2 KD.zMin + 1
  have ht : KD.zMin - 1 < t := by dsimp [t]; linarith [le_max_right p.2 KD.zMin]
  have hp_in : p ∈ Xsub KD.K t := ⟨by dsimp [t]; linarith [le_max_left p.2 KD.zMin], hp⟩
  rcases (isPathConnected_Xsub KD ht).joinedIn p₀ ⟨ht, hp₀⟩ p hp_in with ⟨c, hc⟩
  exact ⟨c, fun s => (hc s).2⟩

-- Section 5: Base case, top retraction, regular slab, and slotted base deformation retraction
lemma hasFinGenBound_base {γ : ℝ → E} (KD : KnotData γ) {t : ℝ} (ht_lo : KD.zMin - 1 < t)
    (ht_hi : t ≤ KD.zMin) :
    let p₀ : Xsub KD.K t := ⟨(0, KD.zMin - 1), ht_lo, fun hK => by have := (KD.hK_z _ hK).1; linarith⟩
    HasFinGenBound (Xsub KD.K t) p₀ 0 := by
  intro p₀
  have hsc : IsSimplyConnected (Xsub KD.K t) := by
    let HFun : I × Xsub KD.K t → Xsub KD.K t := fun sy =>
      ⟨((1 - (sy.1 : ℝ) : ℝ) • sy.2.1.1,
        (1 - (sy.1 : ℝ)) * sy.2.1.2 + (sy.1 : ℝ) * (KD.zMin - 1)), by
        have hz : (1 - (sy.1 : ℝ)) * sy.2.1.2 + (sy.1 : ℝ) * (KD.zMin - 1) < t :=
          convex_lt sy.1.2.1 sy.1.2.2 sy.2.2.1 ht_lo
        exact ⟨hz, fun hK => by have := (KD.hK_z _ hK).1; linarith⟩⟩
    have hH_cont : Continuous HFun :=
      continuous_induced_rng.mpr
        ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
          ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).add
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))
    refine isSimplyConnected_of_contraction p₀ ⟨HFun, hH_cont⟩ ?_ ?_
    · intro y; apply Subtype.ext; apply Prod.ext <;> simp [HFun]
    · intro y; apply Subtype.ext; apply Prod.ext <;> simp [HFun, p₀]
  exact hasFinGenBound_zero_of_simplyConnected p₀ hsc

lemma hasFinGenBound_top {γ : ℝ → E} (KD : KnotData γ) {t : ℝ} (ht : KD.zMax < t) {n : ℕ}
    (ht_lo : KD.zMin - 1 < t)
    (hsub : HasFinGenBound (Xsub KD.K t)
      ⟨(0, KD.zMin - 1), ht_lo, fun hK => by have := (KD.hK_z _ hK).1; linarith⟩ n) :
    HasFinGenBound (KD.Kᶜ : Set (ℂ × ℝ))
      ⟨(0, KD.zMin - 1), fun hK => by have := (KD.hK_z _ hK).1; linarith⟩ n := by
  let t₀ := (KD.zMax + t) / 2
  have ht0_gt : KD.zMax < t₀ := by dsimp [t₀]; linarith
  have ht0_lt : t₀ < t := by dsimp [t₀]; linarith
  have hp₀_lt : KD.zMin - 1 < t₀ := by
    have hle : KD.zMin ≤ KD.zMax := by
      have hmem : KD.β 0 ∈ KD.K := by rw [KD.hK_def]; exact ⟨0, rfl⟩
      have h0 := KD.hK_z (KD.β 0) hmem; linarith
    linarith
  let KC : Set (ℂ × ℝ) := KD.Kᶜ
  let p₀K : KC := ⟨(0, KD.zMin - 1), fun hK => by have := (KD.hK_z _ hK).1; linarith⟩
  let heq_sub : {y : KC | y.1.2 < t} ≃ₜ Xsub KD.K t :=
    { toFun := fun y => ⟨y.1.1, y.2, y.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_induced_rng.mpr
        ((continuous_subtype_val : Continuous fun y : KC => y.1).comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_subtype_val) }
  have hsub' : HasFinGenBound {y : KC | y.1.2 < t} ⟨p₀K, ht_lo⟩ n := by
    have := hasFinGenBound_of_homeomorph heq_sub.symm
      ⟨(0, KD.zMin - 1), ht_lo, fun hK => by have := (KD.hK_z _ hK).1; linarith⟩ hsub
    exact this
  refine hasFinGenBound_of_vertical_extension (Y := KC) (t₀ := t₀) (p₀ := p₀K) hp₀_lt ?_ ht0_lt hsub'
  intro y z _ hzt0 _ hK
  have := (KD.hK_z _ hK).2
  linarith

lemma regular_slab_step {γ : ℝ → E} (KD : KnotData γ) {a b : ℝ}
    (ha_lo : KD.zMin - 1 < a) (hab : a ≤ b)
    (hno_crit : ∀ z ∈ KD.Zcrit, z ∉ Set.Icc a b)
    {n : ℕ}
    (hsub : HasFinGenBound (Xsub KD.K a)
      ⟨(0, KD.zMin - 1), ha_lo, fun hK => by have := (KD.hK_z _ hK).1; linarith⟩ n) :
    HasFinGenBound (Xsub KD.K b)
      ⟨(0, KD.zMin - 1), lt_of_lt_of_le ha_lo hab, fun hK => by have := (KD.hK_z _ hK).1; linarith⟩ n := by
  classical
  -- Choose a' < a with KD.zMin - 1 < a' and [a', b] still disjoint from Zcrit
  have ha'_ex : ∃ a' : ℝ, KD.zMin - 1 < a' ∧ a' < a ∧ ∀ z ∈ KD.Zcrit, z ∉ Set.Icc a' b := by
    let below : Finset ℝ := KD.Zcrit.filter (fun z => z < a)
    by_cases hne : below.Nonempty
    · let zhi := below.max' hne
      have hzhi_lt : zhi < a := (Finset.mem_filter.mp (Finset.max'_mem below hne)).2
      refine ⟨max (KD.zMin - 1) zhi + (a - max (KD.zMin - 1) zhi) / 2, ?_, ?_, ?_⟩
      · have hmax_lt : max (KD.zMin - 1) zhi < a := max_lt ha_lo hzhi_lt
        linarith [le_max_left (KD.zMin - 1) zhi]
      · have hmax_lt : max (KD.zMin - 1) zhi < a := max_lt ha_lo hzhi_lt
        linarith
      · intro z hz ⟨hz1, hz2⟩
        by_cases hza : z < a
        · have hle : z ≤ zhi := Finset.le_max' below z (Finset.mem_filter.mpr ⟨hz, hza⟩)
          have hmax_lt : max (KD.zMin - 1) zhi < a := max_lt ha_lo hzhi_lt
          linarith [le_max_right (KD.zMin - 1) zhi]
        · push Not at hza
          exact hno_crit z hz ⟨hza, hz2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨(KD.zMin - 1 + a) / 2, by linarith, by linarith, fun z hz ⟨hz1, hz2⟩ => ?_⟩
      by_cases hza : z < a
      · have hmem : z ∈ below := Finset.mem_filter.mpr ⟨hz, hza⟩
        rw [hne] at hmem; exact Finset.notMem_empty z hmem
      · push Not at hza
        exact hno_crit z hz ⟨hza, hz2⟩
  rcases ha'_ex with ⟨a', ha'_lo, ha'_lt, ha'_nc⟩
  have hcrit_end : ∀ α : Fin (2 * KD.b), KD.zLo α ∈ KD.Zcrit ∧ KD.zHi α ∈ KD.Zcrit := by
    intro α
    by_cases hev : α.1 % 2 = 0
    · have hα : α = ⟨2 * (α.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hα, KD.hzLo_even ⟨α.1 / 2, by omega⟩ (by omega), KD.hzHi_even ⟨α.1 / 2, by omega⟩ (by omega)]
      exact ⟨(KD.hZcrit_mem _).mpr (Or.inr ⟨_, rfl⟩), (KD.hZcrit_mem _).mpr (Or.inl ⟨_, rfl⟩)⟩
    · have hα : α = ⟨2 * (α.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hα, KD.hzLo_odd ⟨α.1 / 2, by omega⟩ (by omega), KD.hzHi_odd ⟨α.1 / 2, by omega⟩ (by omega)]
      refine ⟨(KD.hZcrit_mem _).mpr (Or.inr ⟨_, rfl⟩), ?_⟩
      split_ifs <;> exact (KD.hZcrit_mem _).mpr (Or.inl ⟨_, rfl⟩)
  let Act : Finset (Fin (2 * KD.b)) := Finset.univ.filter (fun α => KD.zLo α < a' ∧ b < KD.zHi α)
  let eAct : Fin Act.card ≃ Act := (Fintype.equivFinOfCardEq (Fintype.card_coe Act)).symm
  let f : Fin Act.card → ℝ → ℂ := fun i => KD.branch (eAct i).1
  have hf_cont : ∀ i, Continuous (f i) := fun i => KD.hbranch_cont _
  have hf_sep : ∀ i j : Fin Act.card, i ≠ j → ∀ z ∈ Set.Icc a' b, f i z ≠ f j z := by
    intro i j hij z hz
    have hα_ne : (eAct i).1 ≠ (eAct j).1 := fun h => hij (eAct.injective (Subtype.ext h))
    have hi := (Finset.mem_filter.mp (eAct i).2).2
    have hj := (Finset.mem_filter.mp (eAct j).2).2
    exact KD.hbranch_disj_of_interior _ _ hα_ne z (lt_of_lt_of_le hi.1 hz.1)
      (lt_of_le_of_lt hz.2 hi.2) ⟨le_of_lt (lt_of_lt_of_le hj.1 hz.1), le_of_lt (lt_of_le_of_lt hz.2 hj.2)⟩
  rcases multiStrandIsotopy f hf_cont (le_trans (le_of_lt ha'_lt) hab) hf_sep Fin.elim0 0
      (fun _ l => l.elim0) with ⟨Φ, hΦ_snd, hΦ_le, hΦ_str, _⟩
  let Y : Set (ℂ × ℝ) := {wz : ℂ × ℝ | Φ wz ∈ Xsub KD.K b}
  have hp₀_fix : Φ (0, KD.zMin - 1) = (0, KD.zMin - 1) := hΦ_le _ (le_of_lt ha'_lo)
  let p₀Y : Y := ⟨(0, KD.zMin - 1), by
    change Φ (0, KD.zMin - 1) ∈ Xsub KD.K b
    rw [hp₀_fix]; exact ⟨lt_of_lt_of_le ha_lo hab, fun hK => by have := (KD.hK_z _ hK).1; linarith⟩⟩
  let eY : Y ≃ₜ Xsub KD.K b :=
    { toFun := fun y => ⟨Φ y.1, y.2⟩
      invFun := fun x => ⟨Φ.symm x.1, by change Φ (Φ.symm x.1) ∈ Xsub KD.K b; rw [Φ.apply_symm_apply]; exact x.2⟩
      left_inv := fun y => Subtype.ext (Φ.symm_apply_apply y.1)
      right_inv := fun x => Subtype.ext (Φ.apply_symm_apply x.1)
      continuous_toFun := continuous_induced_rng.mpr (Φ.continuous.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.mpr (Φ.symm.continuous.comp continuous_subtype_val) }
  let eYa : {y : Y | y.1.2 < a} ≃ₜ Xsub KD.K a :=
    { toFun := fun y => ⟨Φ y.1.1, by rw [hΦ_snd]; exact y.2, y.1.2.2⟩
      invFun := fun x =>
        ⟨⟨Φ.symm x.1, by
            change Φ (Φ.symm x.1) ∈ Xsub KD.K b
            rw [Φ.apply_symm_apply]; exact ⟨lt_of_lt_of_le x.2.1 hab, x.2.2⟩⟩,
          by change (Φ.symm x.1).2 < a
             have h1 := hΦ_snd (Φ.symm x.1); rw [Φ.apply_symm_apply] at h1; rw [← h1]; exact x.2.1⟩
      left_inv := fun y => Subtype.ext (Subtype.ext (Φ.symm_apply_apply y.1.1))
      right_inv := fun x => Subtype.ext (Φ.apply_symm_apply x.1)
      continuous_toFun := continuous_induced_rng.mpr
        (Φ.continuous.comp ((continuous_subtype_val : Continuous fun y : Y => y.1).comp continuous_subtype_val))
      continuous_invFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr
        (Φ.symm.continuous.comp continuous_subtype_val)) }
  have hYa_bound : HasFinGenBound {y : Y | y.1.2 < a} ⟨p₀Y, ha_lo⟩ n := by
    have h1 := hasFinGenBound_of_homeomorph eYa.symm
      ⟨(0, KD.zMin - 1), ha_lo, fun hK => by have := (KD.hK_z _ hK).1; linarith⟩ hsub
    have heq : eYa.symm ⟨(0, KD.zMin - 1), ha_lo, fun hK => by have := (KD.hK_z _ hK).1; linarith⟩ =
        ⟨p₀Y, ha_lo⟩ := by
      apply Subtype.ext; apply Subtype.ext
      change Φ.symm (0, KD.zMin - 1) = (0, KD.zMin - 1)
      exact Φ.injective (by rw [Φ.apply_symm_apply, hp₀_fix])
    rwa [heq] at h1
  have hY_bound : HasFinGenBound Y p₀Y n := by
    refine hasFinGenBound_of_vertical_extension (Y := Y) (t₀ := a') (p₀ := p₀Y) ha'_lo ?_ ha'_lt hYa_bound
    intro y z hya' hza' hzy
    have hyb : y.1.2 < b := by have := y.2.1; rwa [hΦ_snd] at this
    refine ⟨by rw [hΦ_snd]; linarith, fun hK => ?_⟩
    rcases (KD.hK_iff (Φ (y.1.1, z))).mp hK with ⟨α, hαz, hαw⟩
    rw [hΦ_snd] at hαz hαw
    have hα_act : α ∈ Act := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · by_contra hge; push Not at hge
        exact ha'_nc (KD.zLo α) (hcrit_end α).1 ⟨hge, le_trans hαz.1 (le_of_lt (lt_of_le_of_lt hzy hyb))⟩
      · by_contra hle; push Not at hle
        exact ha'_nc (KD.zHi α) (hcrit_end α).2 ⟨le_trans hza' hαz.2, hle⟩
    let i : Fin Act.card := eAct.symm ⟨α, hα_act⟩
    have hi_eq : (eAct i).1 = α := congrArg Subtype.val (eAct.apply_symm_apply ⟨α, hα_act⟩)
    have hΦeq : Φ (y.1.1, z) = Φ (f i a', z) := by
      rw [hΦ_str i z ⟨hza', le_of_lt (lt_of_le_of_lt hzy hyb)⟩]
      apply Prod.ext
      · rw [hαw]; dsimp [f]; rw [hi_eq]
      · exact hΦ_snd _
    have hy1_eq : y.1.1 = f i a' := congrArg Prod.fst (Φ.injective hΦeq)
    apply y.2.2
    have hΦy : Φ y.1 = (f i y.1.2, y.1.2) := by
      have : y.1 = (f i a', y.1.2) := Prod.ext hy1_eq rfl
      rw [this]; exact hΦ_str i y.1.2 ⟨hya', le_of_lt hyb⟩
    rw [hΦy]
    have hi_prop := (Finset.mem_filter.mp (eAct i).2).2
    exact (KD.hK_iff _).mpr ⟨(eAct i).1, ⟨le_of_lt (lt_of_lt_of_le hi_prop.1 hya'),
      le_of_lt (lt_trans hyb hi_prop.2)⟩, rfl⟩
  have hres := hasFinGenBound_of_homeomorph eY p₀Y hY_bound
  have heq : eY p₀Y = ⟨(0, KD.zMin - 1), lt_of_lt_of_le ha_lo hab,
      fun hK => by have := (KD.hK_z _ hK).1; linarith⟩ := Subtype.ext hp₀_fix
  rwa [heq] at hres

end KnotSetup

section Sweep

open scoped BigOperators ENNReal RealInnerProductSpace unitInterval

-- Section 1: Path-connectedness of open unions and critical cylinders
lemma isPathConnected_union {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsPathConnected U) (hV : IsPathConnected V) (hUV : (U ∩ V).Nonempty) :
    IsPathConnected (U ∪ V) := by
  rcases hUV with ⟨x₀, hxU, hxV⟩
  refine ⟨x₀, Or.inl hxU, fun y hy => ?_⟩
  rcases hy with hyU | hyV
  · rcases hU.joinedIn x₀ hxU y hyU with ⟨c, hc⟩
    exact ⟨c, fun t => Or.inl (hc t)⟩
  · rcases hV.joinedIn x₀ hxV y hyV with ⟨c, hc⟩
    exact ⟨c, fun t => Or.inr (hc t)⟩

lemma isPathConnected_crit_cyl {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (w₀ : ℂ) (z₀ : ℝ)
    (K : Set (ℂ × ℝ))
    (hK_outer : ∀ p ∈ K, ‖p.1 - w₀‖ < R → z₀ - ε < p.2 → p.2 < z₀ + ε → ‖p.1 - w₀‖ ≤ R / 4)
    (hK_slice_fin : ∀ z : ℝ, ∃ F : Finset ℂ, ∀ w : ℂ, (w, z) ∈ K → w ∈ F) :
    IsPathConnected {p : ℂ × ℝ | ‖p.1 - w₀‖ < R ∧ z₀ - ε < p.2 ∧ p.2 < z₀ + ε ∧ p ∉ K} := by
  let C : Set (ℂ × ℝ) := {p : ℂ × ℝ | ‖p.1 - w₀‖ < R ∧ z₀ - ε < p.2 ∧ p.2 < z₀ + ε ∧ p ∉ K}
  let wout : ℂ := w₀ + ((3 * R / 4 : ℝ) : ℂ)
  have hwout_ball : ‖wout - w₀‖ < R := by
    dsimp [wout]; rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]; linarith
  have hwout_out : R / 2 < ‖wout - w₀‖ := by
    dsimp [wout]; rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]; linarith
  let basePt : ℂ × ℝ := (wout, z₀)
  have hbase_mem : basePt ∈ C := by
    refine ⟨hwout_ball, by linarith, by linarith, fun hK => ?_⟩
    have := hK_outer basePt hK hwout_ball (by linarith) (by linarith)
    linarith
  refine ⟨basePt, hbase_mem, fun p ⟨hball, hlo, hhi, hnotK⟩ => ?_⟩
  have hvert : JoinedIn C basePt (wout, p.2) := by
    refine ⟨{
      toFun := fun t => (wout, (1 - (t : ℝ)) * z₀ + (t : ℝ) * p.2)
      continuous_toFun := continuous_const.prodMk
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const))
      source' := by simp [basePt]
      target' := by simp }, fun t => by
        dsimp only [Path.coe_mk_mk]
        have hz1 : z₀ - ε < (1 - (t : ℝ)) * z₀ + (t : ℝ) * p.2 :=
          convex_gt t.2.1 t.2.2 (by linarith) hlo
        have hz2 : (1 - (t : ℝ)) * z₀ + (t : ℝ) * p.2 < z₀ + ε :=
          convex_lt t.2.1 t.2.2 (by linarith) hhi
        refine ⟨hwout_ball, hz1, hz2, fun hK => ?_⟩
        have := hK_outer _ hK hwout_ball hz1 hz2
        linarith⟩
  rcases hK_slice_fin p.2 with ⟨F, hF⟩
  classical
  let F' : Finset ℂ := F.filter (fun w => (w, p.2) ∈ K)
  have hp_notF' : p.1 ∉ F' := fun hm => hnotK (Finset.mem_filter.mp hm).2
  have hwout_notF' : wout ∉ F' := fun hm => by
    have hK := (Finset.mem_filter.mp hm).2
    have := hK_outer (wout, p.2) hK hwout_ball hlo hhi
    linarith
  rcases joinedIn_ball_diff_finset hR w₀ F' hwout_ball hball hwout_notF' hp_notF' with ⟨γ, hγ⟩
  have hhoriz : JoinedIn C (wout, p.2) p := by
    refine ⟨{
      toFun := fun t => (γ t, p.2)
      continuous_toFun := γ.continuous.prodMk continuous_const
      source' := by apply Prod.ext; exact γ.source; rfl
      target' := by apply Prod.ext; exact γ.target; rfl }, fun t => by
        dsimp only [Path.coe_mk_mk]
        exact ⟨(hγ t).1, hlo, hhi, fun hK => (hγ t).2 (Finset.mem_filter.mpr ⟨hF _ hK, hK⟩)⟩⟩
  exact hvert.trans hhoriz

-- Section 2: Slotted base U₀ via ambient isotopy + spatially-weighted vertical retraction
lemma slotted_base_step {γ : ℝ → E} (KD : KnotData γ) {z₀ R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hz_lo : KD.zMin - 1 < z₀ - ε)
    {m : ℕ} (forb : Fin m → ℂ)
    (Act : Finset (Fin (2 * KD.b)))
    (hAct_mem : ∀ α ∈ Act, KD.zLo α < z₀ - ε ∧ z₀ + ε < KD.zHi α)
    (hAct_far : ∀ α ∈ Act, ∀ l : Fin m, ∀ z ∈ Set.Icc (z₀ - ε) (z₀ + ε),
      3 * R / 2 < ‖KD.branch α z - forb l‖)
    (hNonAct_near : ∀ α : Fin (2 * KD.b), α ∉ Act →
      ∀ z ∈ Set.Icc (z₀ - ε) (z₀ + ε), z ∈ Set.Icc (KD.zLo α) (KD.zHi α) →
      ∃ l : Fin m, ‖KD.branch α z - forb l‖ < R / 4) :
    let U₀ : Set (ℂ × ℝ) :=
      {p : ℂ × ℝ | p ∈ Xsub KD.K (z₀ + ε) ∧ (p.2 < z₀ - ε / 2 ∨ ∀ l : Fin m, R / 2 < ‖p.1 - forb l‖)}
    IsOpen U₀ ∧ IsPathConnected U₀ ∧
    (∀ n : ℕ,
      HasFinGenBound (Xsub KD.K (z₀ - ε / 2))
        ⟨(0, KD.zMin - 1), by linarith, fun hK => by have := (KD.hK_z _ hK).1; linarith⟩ n →
      HasFinGenBound U₀
        ⟨(0, KD.zMin - 1), ⟨⟨by linarith, fun hK => by have := (KD.hK_z _ hK).1; linarith⟩,
          Or.inl (by linarith)⟩⟩ n) := by
  classical
  intro U₀
  have hU₀_open : IsOpen U₀ := by
    have h1 : IsOpen (Xsub KD.K (z₀ + ε)) := isOpen_Xsub KD.hK_closed (z₀ + ε)
    have h2 : IsOpen {p : ℂ × ℝ | p.2 < z₀ - ε / 2} := isOpen_lt continuous_snd continuous_const
    have h3 : IsOpen {p : ℂ × ℝ | ∀ l : Fin m, R / 2 < ‖p.1 - forb l‖} := by
      have heq : {p : ℂ × ℝ | ∀ l : Fin m, R / 2 < ‖p.1 - forb l‖} =
          ⋂ l : Fin m, {p : ℂ × ℝ | R / 2 < ‖p.1 - forb l‖} := by ext p; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun l =>
        isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.sub continuous_const))
    exact h1.inter (h2.union h3)
  -- Straighten active strands on [z₀ - 3ε/4, z₀ + ε] fixing closedBall (forb l) R pointwise
  let eAct : Fin Act.card ≃ Act := (Fintype.equivFinOfCardEq (Fintype.card_coe Act)).symm
  let f : Fin Act.card → ℝ → ℂ := fun i => KD.branch (eAct i).1
  have hf_cont : ∀ i, Continuous (f i) := fun i => KD.hbranch_cont _
  have hf_sep : ∀ i j : Fin Act.card, i ≠ j → ∀ z ∈ Set.Icc (z₀ - 3 * ε / 4) (z₀ + ε), f i z ≠ f j z := by
    intro i j hij z hz
    have hα_ne : (eAct i).1 ≠ (eAct j).1 := fun h => hij (eAct.injective (Subtype.ext h))
    have hi := hAct_mem (eAct i).1 (eAct i).2
    have hj := hAct_mem (eAct j).1 (eAct j).2
    exact KD.hbranch_disj_of_interior _ _ hα_ne z (by linarith [hz.1]) (by linarith [hz.2])
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hf_forb : ∀ (i : Fin Act.card) (l : Fin m), ∀ z ∈ Set.Icc (z₀ - 3 * ε / 4) (z₀ + ε),
      R < ‖f i z - forb l‖ := fun i l z hz => by
    have h1 := hAct_far (eAct i).1 (eAct i).2 l z ⟨by linarith [hz.1], hz.2⟩
    linarith
  rcases multiStrandIsotopy f hf_cont (by linarith : z₀ - 3 * ε / 4 ≤ z₀ + ε)
      hf_sep forb R hf_forb with ⟨Φ, hΦ_snd, hΦ_le, hΦ_str, hΦ_forb⟩
  -- Φ preserves membership in closedBall (forb l) R and distance > R/2 from forb l
  have hΦ_ball_iff : ∀ (l : Fin m) (wz : ℂ × ℝ),
      ‖(Φ wz).1 - forb l‖ ≤ R ↔ ‖wz.1 - forb l‖ ≤ R := by
    intro l wz; constructor
    · intro hle
      have hfix : Φ (Φ wz) = Φ wz := hΦ_forb l (Φ wz) hle
      have heq : Φ wz = wz := Φ.injective hfix
      rwa [heq] at hle
    · intro hle
      rw [hΦ_forb l wz hle]; exact hle
  have hΦ_half_iff : ∀ (l : Fin m) (wz : ℂ × ℝ),
      R / 2 < ‖(Φ wz).1 - forb l‖ ↔ R / 2 < ‖wz.1 - forb l‖ := by
    intro l wz
    by_cases hle : ‖wz.1 - forb l‖ ≤ R
    · rw [hΦ_forb l wz hle]
    · push Not at hle
      have hgt : R < ‖(Φ wz).1 - forb l‖ := by
        by_contra h1; push Not at h1
        have := (hΦ_ball_iff l wz).mp h1; linarith
      constructor <;> intro _ <;> linarith
  -- Pull back U₀ to Y₀ = Φ⁻¹ '' U₀
  let Y₀ : Set (ℂ × ℝ) := {wz : ℂ × ℝ | Φ wz ∈ U₀}
  have hp₀_fix : Φ (0, KD.zMin - 1) = (0, KD.zMin - 1) := hΦ_le _ (by linarith)
  have hp₀_U₀ : (0, KD.zMin - 1) ∈ U₀ :=
    ⟨⟨by linarith, fun hK => by have := (KD.hK_z _ hK).1; linarith⟩, Or.inl (by linarith)⟩
  let p₀Y : Y₀ := ⟨(0, KD.zMin - 1), by change Φ (0, KD.zMin - 1) ∈ U₀; rwa [hp₀_fix]⟩
  let eY : Y₀ ≃ₜ U₀ :=
    { toFun := fun y => ⟨Φ y.1, y.2⟩
      invFun := fun x => ⟨Φ.symm x.1, by change Φ (Φ.symm x.1) ∈ U₀; rw [Φ.apply_symm_apply]; exact x.2⟩
      left_inv := fun y => Subtype.ext (Φ.symm_apply_apply y.1)
      right_inv := fun x => Subtype.ext (Φ.apply_symm_apply x.1)
      continuous_toFun := continuous_induced_rng.mpr (Φ.continuous.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.mpr (Φ.symm.continuous.comp continuous_subtype_val) }
  let A : Set Y₀ := {y : Y₀ | y.1.2 < z₀ - ε / 2}
  let eA : A ≃ₜ Xsub KD.K (z₀ - ε / 2) :=
    { toFun := fun y => ⟨Φ y.1.1, by rw [hΦ_snd]; exact y.2, y.1.2.1.2⟩
      invFun := fun x =>
        ⟨⟨Φ.symm x.1, by
            change Φ (Φ.symm x.1) ∈ U₀
            rw [Φ.apply_symm_apply]
            exact ⟨⟨by linarith [x.2.1], x.2.2⟩, Or.inl x.2.1⟩⟩,
          by change (Φ.symm x.1).2 < z₀ - ε / 2
             have h1 := hΦ_snd (Φ.symm x.1); rw [Φ.apply_symm_apply] at h1; rw [← h1]; exact x.2.1⟩
      left_inv := fun y => Subtype.ext (Subtype.ext (Φ.symm_apply_apply y.1.1))
      right_inv := fun x => Subtype.ext (Φ.apply_symm_apply x.1)
      continuous_toFun := continuous_induced_rng.mpr
        (Φ.continuous.comp ((continuous_subtype_val : Continuous fun y : Y₀ => y.1).comp continuous_subtype_val))
      continuous_invFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr
        (Φ.symm.continuous.comp continuous_subtype_val)) }
  -- Spatially-weighted ceiling function ceil(w) ∈ [z₀ - 5ε/8, z₀ - ε/2]
  let fac (l : Fin m) (w : ℂ) : ℝ := max 0 (min 1 ((‖w - forb l‖ - R / 3) / (R / 6)))
  let ψ (w : ℂ) : ℝ := ∏ l : Fin m, fac l w
  have hfac_bounds : ∀ l w, 0 ≤ fac l w ∧ fac l w ≤ 1 := fun l w =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hψ_bounds : ∀ w, 0 ≤ ψ w ∧ ψ w ≤ 1 := fun w =>
    ⟨Finset.prod_nonneg fun l _ => (hfac_bounds l w).1,
     Finset.prod_le_one (fun l _ => (hfac_bounds l w).1) (fun l _ => (hfac_bounds l w).2)⟩
  have hψ_zero : ∀ w, (∃ l : Fin m, ‖w - forb l‖ ≤ R / 3) → ψ w = 0 := by
    rintro w ⟨l, hl⟩
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    dsimp [fac]
    have hle : (‖w - forb l‖ - R / 3) / (R / 6) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [min_eq_right (le_trans hle zero_le_one), max_eq_left hle]
  have hψ_one : ∀ w, (∀ l : Fin m, R / 2 ≤ ‖w - forb l‖) → ψ w = 1 := by
    intro w hw
    refine Finset.prod_eq_one fun l _ => ?_
    dsimp [fac]
    have hge : 1 ≤ (‖w - forb l‖ - R / 3) / (R / 6) := by
      rw [one_le_div (by positivity : (0 : ℝ) < R / 6)]
      linarith [hw l]
    rw [min_eq_left hge, max_eq_right zero_le_one]
  have hψ_cont : Continuous ψ :=
    continuous_finsetProd _ fun l _ =>
      continuous_const.max (continuous_const.min
        (((continuous_norm.comp (continuous_id.sub continuous_const)).sub continuous_const).div_const _))
  let ceil (w : ℂ) : ℝ := (1 - ψ w) * (z₀ - ε / 2) + ψ w * (z₀ - 5 * ε / 8)
  have hceil_cont : Continuous ceil :=
    ((continuous_const.sub hψ_cont).mul continuous_const).add (hψ_cont.mul continuous_const)
  have hceil_bounds : ∀ w, z₀ - 5 * ε / 8 ≤ ceil w ∧ ceil w ≤ z₀ - ε / 2 := fun w => by
    have ⟨h0, h1⟩ := hψ_bounds w
    dsimp [ceil]; constructor <;> nlinarith
  have hY₀_down : ∀ (y : Y₀) (s : I),
      (y.1.1, (1 - (s : ℝ)) * y.1.2 + (s : ℝ) * min y.1.2 (ceil y.1.1)) ∈ Y₀ := by
    intro y s
    by_cases hle : y.1.2 ≤ ceil y.1.1
    · rw [min_eq_left hle]
      have heq : (1 - (s : ℝ)) * y.1.2 + (s : ℝ) * y.1.2 = y.1.2 := by ring
      rw [heq]; exact y.2
    · push Not at hle
      rw [min_eq_right (le_of_lt hle)]
      let z' : ℝ := (1 - (s : ℝ)) * y.1.2 + (s : ℝ) * ceil y.1.1
      have hy_lt : y.1.2 < z₀ + ε := by have := y.2.1.1; rwa [hΦ_snd] at this
      have hy_slot : y.1.2 < z₀ - ε / 2 ∨ ∀ l : Fin m, R / 2 < ‖y.1.1 - forb l‖ := by
        rcases y.2.2 with h1 | h2
        · left; rwa [hΦ_snd] at h1
        · right; intro l; exact (hΦ_half_iff l y.1).mp (h2 l)
      have hy_far3 : ∀ l : Fin m, R / 3 < ‖y.1.1 - forb l‖ := by
        intro l
        by_contra h1; push Not at h1
        have hψ0 : ψ y.1.1 = 0 := hψ_zero y.1.1 ⟨l, h1⟩
        have hceil_eq : ceil y.1.1 = z₀ - ε / 2 := by dsimp [ceil]; rw [hψ0]; ring
        rw [hceil_eq] at hle
        rcases hy_slot with hlt | hfar
        · linarith
        · have := hfar l; linarith
      have hz'_lo : z₀ - 5 * ε / 8 ≤ z' := by
        have hcb := (hceil_bounds y.1.1).1
        dsimp [z']; nlinarith [s.2.1, s.2.2]
      have hz'_le : z' ≤ y.1.2 := by dsimp [z']; nlinarith [s.2.1, s.2.2]
      have hy_ge : z₀ - 5 * ε / 8 ≤ y.1.2 := le_trans hz'_lo hz'_le
      refine ⟨⟨by rw [hΦ_snd]; linarith, fun hK => ?_⟩, ?_⟩
      · rcases (KD.hK_iff (Φ (y.1.1, z'))).mp hK with ⟨α, hαz, hαw⟩
        rw [hΦ_snd] at hαz hαw
        by_cases hα : α ∈ Act
        · let i : Fin Act.card := eAct.symm ⟨α, hα⟩
          have hi_eq : (eAct i).1 = α := congrArg Subtype.val (eAct.apply_symm_apply ⟨α, hα⟩)
          have hΦeq : Φ (y.1.1, z') = Φ (f i (z₀ - 3 * ε / 4), z') := by
            rw [hΦ_str i z' ⟨by linarith, by linarith⟩]
            apply Prod.ext
            · rw [hαw]; dsimp [f]; rw [hi_eq]
            · exact hΦ_snd _
          have hy1 : y.1.1 = f i (z₀ - 3 * ε / 4) := congrArg Prod.fst (Φ.injective hΦeq)
          apply y.2.1.2
          have hΦy : Φ y.1 = (f i y.1.2, y.1.2) := by
            have : y.1 = (f i (z₀ - 3 * ε / 4), y.1.2) := Prod.ext hy1 rfl
            rw [this]; exact hΦ_str i y.1.2 ⟨by linarith, le_of_lt hy_lt⟩
          rw [hΦy]
          have hi_prop := hAct_mem (eAct i).1 (eAct i).2
          exact (KD.hK_iff _).mpr ⟨(eAct i).1, ⟨by linarith, by linarith⟩, rfl⟩
        · rcases hNonAct_near α hα z' ⟨by linarith, by linarith⟩ hαz with ⟨l, hl⟩
          rw [← hαw] at hl
          have hball_y : ‖y.1.1 - forb l‖ ≤ R := (hΦ_ball_iff l (y.1.1, z')).mp (by linarith)
          rw [hΦ_forb l (y.1.1, z') hball_y] at hl
          have := hy_far3 l; linarith
      · by_cases hz'2 : z' < z₀ - ε / 2
        · left; rw [hΦ_snd]; exact hz'2
        · push Not at hz'2
          right
          rcases hy_slot with hlt | hfar
          · linarith
          · intro l; exact (hΦ_half_iff l (y.1.1, z')).mpr (hfar l)
  have hmin_lt : ∀ y : Y₀, min y.1.2 (ceil y.1.1) < z₀ - ε / 2 := by
    intro y
    by_cases hfar : ∀ l : Fin m, R / 2 ≤ ‖y.1.1 - forb l‖
    · have h1 : ψ y.1.1 = 1 := hψ_one y.1.1 hfar
      have hceil_eq : ceil y.1.1 = z₀ - 5 * ε / 8 := by dsimp [ceil]; rw [h1]; ring
      exact lt_of_le_of_lt (min_le_right _ _) (by rw [hceil_eq]; linarith)
    · push Not at hfar
      rcases hfar with ⟨l, hl⟩
      rcases y.2.2 with hlt | hall
      · rw [hΦ_snd] at hlt; exact lt_of_le_of_lt (min_le_left _ _) hlt
      · have := (hΦ_half_iff l y.1).mp (hall l); linarith
  let HFun : I × Y₀ → Y₀ := fun sy =>
    ⟨(sy.2.1.1, (1 - (sy.1 : ℝ)) * sy.2.1.2 + (sy.1 : ℝ) * min sy.2.1.2 (ceil sy.2.1.1)),
      hY₀_down sy.2 sy.1⟩
  have hH_cont : Continuous HFun := by
    refine continuous_induced_rng.mpr ?_
    have hs : Continuous (fun sy : I × Y₀ => (sy.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hw : Continuous (fun sy : I × Y₀ => sy.2.1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    have hz : Continuous (fun sy : I × Y₀ => sy.2.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    exact hw.prodMk (((continuous_const.sub hs).mul hz).add (hs.mul (hz.min (hceil_cont.comp hw))))
  let rFun : Y₀ → A := fun y =>
    ⟨⟨(y.1.1, min y.1.2 (ceil y.1.1)), by
        have := hY₀_down y 1; simpa using this⟩, hmin_lt y⟩
  have hr_cont : Continuous rFun :=
    (continuous_induced_rng.mpr
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).min
          (hceil_cont.comp (continuous_fst.comp continuous_subtype_val))))).subtype_mk _
  -- Path-connectedness of Y₀ (every y joins via HFun to rFun y ∈ A ≃ₜ Xsub KD.K (z₀ - ε/2))
  have hY₀_pc : IsPathConnected Y₀ := by
    have hA_pc : IsPathConnected (Set.univ : Set A) := by
      have hX_pc := isPathConnected_Xsub KD (t := z₀ - ε / 2) (by linarith)
      rcases hX_pc with ⟨x₀, hx₀, hjoin⟩
      refine ⟨eA.symm ⟨x₀, hx₀⟩, trivial, fun a _ => ?_⟩
      rcases hjoin (eA a).2 with ⟨c, hc⟩
      let c' : Path ⟨x₀, hx₀⟩ (eA a) :=
        { toFun := fun t => ⟨c t, hc t⟩
          continuous_toFun := c.continuous.subtype_mk _
          source' := Subtype.ext c.source
          target' := Subtype.ext c.target }
      refine ⟨(c'.map eA.symm.continuous).cast rfl (eA.symm_apply_apply a).symm, fun _ => trivial⟩
    have hY_univ : IsPathConnected (Set.univ : Set Y₀) := by
      refine ⟨p₀Y, trivial, fun y _ => ?_⟩
      have h1 : JoinedIn (Set.univ : Set Y₀) y (rFun y).1 := by
        refine ⟨{
          toFun := fun s => HFun (s, y)
          continuous_toFun := hH_cont.comp (continuous_id.prodMk continuous_const)
          source' := by apply Subtype.ext; apply Prod.ext <;> simp [HFun]
          target' := by apply Subtype.ext; apply Prod.ext <;> simp [HFun, rFun] }, fun _ => trivial⟩
      have h2 : JoinedIn (Set.univ : Set Y₀) (rFun p₀Y).1 (rFun y).1 := by
        rcases hA_pc.joinedIn (rFun p₀Y) trivial (rFun y) trivial with ⟨c, _⟩
        exact ⟨c.map continuous_subtype_val, fun _ => trivial⟩
      have hp₀_r : (rFun p₀Y).1 = p₀Y := by
        apply Subtype.ext; apply Prod.ext; rfl
        have hcb := (hceil_bounds p₀Y.1.1).1
        exact min_eq_left (by dsimp [p₀Y]; linarith)
      rw [hp₀_r] at h2
      exact h2.trans h1.symm
    rcases hY_univ with ⟨y₀, _, hjoin⟩
    refine ⟨y₀.1, y₀.2, fun y hy => ?_⟩
    rcases hjoin (y := ⟨y, hy⟩) trivial with ⟨c, _⟩
    exact ⟨c.map continuous_subtype_val, fun t => (c t).2⟩
  have hU₀_pc : IsPathConnected U₀ := by
    rcases hY₀_pc with ⟨y₀, hy₀, hjoin⟩
    refine ⟨Φ y₀, hy₀, fun x hx => ?_⟩
    rcases hjoin (y := Φ.symm x) (by change Φ (Φ.symm x) ∈ U₀; rw [Φ.apply_symm_apply]; exact hx) with ⟨c, hc⟩
    refine ⟨(c.map Φ.continuous).cast rfl (Φ.apply_symm_apply x).symm, fun t => hc t⟩
  refine ⟨hU₀_open, hU₀_pc, fun n hsub => ?_⟩
  let ι : C(A, Y₀) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(Y₀, A) := ⟨rFun, hr_cont⟩
  let H : C(I × Y₀, Y₀) := ⟨HFun, hH_cont⟩
  have hp₀_A : p₀Y ∈ A := by dsimp [A, p₀Y]; linarith
  have hp₀_min : min p₀Y.1.2 (ceil p₀Y.1.1) = p₀Y.1.2 :=
    min_eq_left (by have := (hceil_bounds p₀Y.1.1).1; dsimp [p₀Y]; linarith)
  have hrx : r (ι ⟨p₀Y, hp₀_A⟩) = ⟨p₀Y, hp₀_A⟩ := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext; rfl; exact hp₀_min
  have hsurj : Function.Surjective (pi1Map ι ⟨p₀Y, hp₀_A⟩) := by
    refine pi1Map_surj_of_defRetract ι r ⟨p₀Y, hp₀_A⟩ hrx H ?_ ?_ ?_
    · intro y; apply Subtype.ext; apply Prod.ext; rfl; simp [H, HFun]
    · intro y; apply Subtype.ext; apply Prod.ext; rfl; simp [H, HFun, ι, r, rFun]
    · intro s; apply Subtype.ext; apply Prod.ext; rfl
      change (1 - (s : ℝ)) * p₀Y.1.2 + (s : ℝ) * min p₀Y.1.2 (ceil p₀Y.1.1) = p₀Y.1.2
      rw [hp₀_min]; ring
  have hA_bound : HasFinGenBound A ⟨p₀Y, hp₀_A⟩ n := by
    have h1 := hasFinGenBound_of_homeomorph eA.symm
      ⟨(0, KD.zMin - 1), by linarith, fun hK => by have := (KD.hK_z _ hK).1; linarith⟩ hsub
    have heq : eA.symm ⟨(0, KD.zMin - 1), by linarith, fun hK => by have := (KD.hK_z _ hK).1; linarith⟩ =
        ⟨p₀Y, hp₀_A⟩ := by
      apply Subtype.ext; apply Subtype.ext
      change Φ.symm (0, KD.zMin - 1) = (0, KD.zMin - 1)
      exact Φ.injective (by rw [Φ.apply_symm_apply, hp₀_fix])
    rwa [heq] at h1
  have hY_bound : HasFinGenBound Y₀ p₀Y n := hasFinGenBound_of_pi1_surj ι ⟨p₀Y, hp₀_A⟩ hsurj hA_bound
  have hres := hasFinGenBound_of_homeomorph eY p₀Y hY_bound
  have heq : eY p₀Y = ⟨(0, KD.zMin - 1), hp₀_U₀⟩ := Subtype.ext hp₀_fix
  rwa [heq] at hres

-- Section 3: Critical level step (adding all min & max cylinders at critical height z₀)
lemma critical_level_step {γ : ℝ → E} (KD : KnotData γ) {z₀ ε_max : ℝ}
    (hz₀ : z₀ ∈ KD.Zcrit) (hε_max : 0 < ε_max) :
    ∃ (ε : ℝ) (hε : 0 < ε) (_ : ε ≤ ε_max) (hz_lo : KD.zMin - 1 < z₀ - ε),
      (∀ z ∈ KD.Zcrit, z ≠ z₀ → z ∉ Set.Icc (z₀ - ε) (z₀ + ε)) ∧
      ∀ n : ℕ,
        HasFinGenBound (Xsub KD.K (z₀ - ε / 2))
          ⟨(0, KD.zMin - 1), by linarith,
            fun hK => by have := (KD.hK_z _ hK).1; linarith⟩ n →
        HasFinGenBound (Xsub KD.K (z₀ + ε))
          ⟨(0, KD.zMin - 1), by linarith,
            fun hK => by have := (KD.hK_z _ hK).1; linarith⟩
          (n + (Finset.univ.filter fun k : Fin KD.b => (KD.β (KD.r k)).2 = z₀).card) := by
  classical
  let MinSet : Finset (Fin KD.b) := Finset.univ.filter (fun k => (KD.β (KD.r k)).2 = z₀)
  let MaxSet : Finset (Fin KD.b) := Finset.univ.filter (fun k => (KD.β (KD.s k)).2 = z₀)
  let Act : Finset (Fin (2 * KD.b)) := Finset.univ.filter (fun α => KD.zLo α < z₀ ∧ z₀ < KD.zHi α)
  let eMin : Fin MinSet.card ≃ MinSet := (Fintype.equivFinOfCardEq (Fintype.card_coe MinSet)).symm
  let eMax : Fin MaxSet.card ≃ MaxSet := (Fintype.equivFinOfCardEq (Fintype.card_coe MaxSet)).symm
  let m := MinSet.card + MaxSet.card
  let forb : Fin m → ℂ := fun c =>
    if hc : c.1 < MinSet.card then (KD.β (KD.r (eMin ⟨c.1, hc⟩).1)).1
    else (KD.β (KD.s (eMax ⟨c.1 - MinSet.card, by omega⟩).1)).1
  have hforb_sep : ∀ c₁ c₂ : Fin m, c₁ ≠ c₂ → forb c₁ ≠ forb c₂ := by
    intro c₁ c₂ hne heq
    dsimp [forb] at heq
    split_ifs at heq with h1 h2 h2
    · let k₁ := (eMin ⟨c₁.1, h1⟩).1
      let k₂ := (eMin ⟨c₂.1, h2⟩).1
      have hz1 : (KD.β (KD.r k₁)).2 = z₀ := (Finset.mem_filter.mp (eMin ⟨c₁.1, h1⟩).2).2
      have hz2 : (KD.β (KD.r k₂)).2 = z₀ := (Finset.mem_filter.mp (eMin ⟨c₂.1, h2⟩).2).2
      have hkeq : k₁ = k₂ := by
        by_contra hk
        exact (KD.hcrit_inj k₁ k₂).2.1 hk (Prod.ext heq (hz1.trans hz2.symm))
      have hfeq : (⟨c₁.1, h1⟩ : Fin MinSet.card) = ⟨c₂.1, h2⟩ := eMin.injective (Subtype.ext hkeq)
      have hval : c₁.1 = c₂.1 := congrArg (Fin.val : Fin MinSet.card → ℕ) hfeq
      exact hne (Fin.ext hval)
    · let k₁ := (eMin ⟨c₁.1, h1⟩).1
      let k₂ := (eMax ⟨c₂.1 - MinSet.card, by omega⟩).1
      have hz1 : (KD.β (KD.r k₁)).2 = z₀ := (Finset.mem_filter.mp (eMin ⟨c₁.1, h1⟩).2).2
      have hz2 : (KD.β (KD.s k₂)).2 = z₀ := (Finset.mem_filter.mp (eMax ⟨c₂.1 - MinSet.card, by omega⟩).2).2
      exact (KD.hcrit_inj k₂ k₁).2.2 (Prod.ext heq.symm (hz2.trans hz1.symm))
    · let k₁ := (eMax ⟨c₁.1 - MinSet.card, by omega⟩).1
      let k₂ := (eMin ⟨c₂.1, h2⟩).1
      have hz1 : (KD.β (KD.s k₁)).2 = z₀ := (Finset.mem_filter.mp (eMax ⟨c₁.1 - MinSet.card, by omega⟩).2).2
      have hz2 : (KD.β (KD.r k₂)).2 = z₀ := (Finset.mem_filter.mp (eMin ⟨c₂.1, h2⟩).2).2
      exact (KD.hcrit_inj k₁ k₂).2.2 (Prod.ext heq (hz1.trans hz2.symm))
    · let k₁ := (eMax ⟨c₁.1 - MinSet.card, by omega⟩).1
      let k₂ := (eMax ⟨c₂.1 - MinSet.card, by omega⟩).1
      have hz1 : (KD.β (KD.s k₁)).2 = z₀ := (Finset.mem_filter.mp (eMax ⟨c₁.1 - MinSet.card, by omega⟩).2).2
      have hz2 : (KD.β (KD.s k₂)).2 = z₀ := (Finset.mem_filter.mp (eMax ⟨c₂.1 - MinSet.card, by omega⟩).2).2
      have hkeq : k₁ = k₂ := by
        by_contra hk
        exact (KD.hcrit_inj k₁ k₂).1 hk (Prod.ext heq (hz1.trans hz2.symm))
      have : (⟨c₁.1 - MinSet.card, by omega⟩ : Fin MaxSet.card) = ⟨c₂.1 - MinSet.card, by omega⟩ :=
        eMax.injective (Subtype.ext hkeq)
      have hval := congrArg Fin.val this; dsimp at hval
      exact hne (Fin.ext (by omega))
  have hAct_ne_forb : ∀ α ∈ Act, ∀ c : Fin m, KD.branch α z₀ ≠ forb c := by
    intro α hα c
    have ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hα).2
    dsimp [forb]; split_ifs with hc
    · exact (KD.hreg_ne_crit α z₀ hlo hhi).2 _ (Finset.mem_filter.mp (eMin ⟨c.1, hc⟩).2).2
    · exact (KD.hreg_ne_crit α z₀ hlo hhi).1 _ (Finset.mem_filter.mp (eMax ⟨c.1 - MinSet.card, by omega⟩).2).2
  -- Choose R > 0 separating all forb points by ≥ 4R and all Act crossings by > 2R
  have hR_ex : ∃ R > 0,
      (∀ c₁ c₂ : Fin m, c₁ ≠ c₂ → 4 * R ≤ ‖forb c₁ - forb c₂‖) ∧
      (∀ α ∈ Act, ∀ c : Fin m, 2 * R < ‖KD.branch α z₀ - forb c‖) := by
    let S1 : Finset ℝ :=
      ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2)).image
        (fun p => ‖forb p.1 - forb p.2‖ / 4)
    let S2 : Finset ℝ :=
      (Act ×ˢ (Finset.univ : Finset (Fin m))).image (fun p => ‖KD.branch p.1 z₀ - forb p.2‖ / 3)
    let S : Finset ℝ := insert 1 (S1 ∪ S2)
    have hSne : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    let R := S.min' hSne
    have hR_pos : 0 < R := by
      have hmem := Finset.min'_mem S hSne
      rcases Finset.mem_insert.mp hmem with h1 | h12
      · dsimp [R]; rw [h1]; norm_num
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨⟨c₁, c₂⟩, hc, heq⟩
          dsimp [R]; rw [← heq]
          exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hforb_sep c₁ c₂ (Finset.mem_filter.mp hc).2))) (by norm_num)
        · rcases Finset.mem_image.mp h2 with ⟨⟨α, c⟩, hαc, heq⟩
          dsimp [R]; rw [← heq]
          exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
            (hAct_ne_forb α (Finset.mem_product.mp hαc).1 c))) (by norm_num)
    refine ⟨R, hR_pos, ?_, ?_⟩
    · intro c₁ c₂ hne
      have hle : R ≤ ‖forb c₁ - forb c₂‖ / 4 := Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(c₁, c₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)))
      linarith
    · intro α hα c
      have hle : R ≤ ‖KD.branch α z₀ - forb c‖ / 3 := Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(α, c), Finset.mem_product.mpr ⟨hα, Finset.mem_univ c⟩, rfl⟩)))
      linarith
  rcases hR_ex with ⟨R, hR, hR_forb, hR_act⟩
  -- Choose ε > 0 small enough for gap to other critical heights AND continuity of all 2b branches at z₀
  have hε_ex : ∃ ε > 0, ε ≤ ε_max ∧ KD.zMin - 1 < z₀ - ε ∧
      (∀ z ∈ KD.Zcrit, z ≠ z₀ → |z - z₀| > ε) ∧
      (∀ α : Fin (2 * KD.b), ∀ z ∈ Set.Icc (z₀ - ε) (z₀ + ε),
        ‖KD.branch α z - KD.branch α z₀‖ < R / 4) := by
    have hδ_branch : ∀ α : Fin (2 * KD.b), ∃ δ > 0, ∀ z, |z - z₀| ≤ δ →
        ‖KD.branch α z - KD.branch α z₀‖ < R / 4 := by
      intro α
      have hc := Metric.continuousAt_iff.mp ((KD.hbranch_cont α).continuousAt (x := z₀)) (R / 4) (by positivity)
      rcases hc with ⟨δ, hδ, hδ_spec⟩
      refine ⟨δ / 2, by positivity, fun z hz => ?_⟩
      simpa [dist_eq_norm, Real.dist_eq] using hδ_spec (by rw [Real.dist_eq]; linarith)
    let S1 : Finset ℝ := (KD.Zcrit.filter (fun z => z ≠ z₀)).image (fun z => |z - z₀| / 2)
    let S2 : Finset ℝ := Finset.univ.image (fun α : Fin (2 * KD.b) => Classical.choose (hδ_branch α))
    let S : Finset ℝ := insert (min ε_max (1 / 2)) (S1 ∪ S2)
    have hSne : S.Nonempty := ⟨min ε_max (1 / 2), Finset.mem_insert_self _ _⟩
    let ε := S.min' hSne
    have hε_pos : 0 < ε := by
      have hmem := Finset.min'_mem S hSne
      rcases Finset.mem_insert.mp hmem with h1 | h12
      · dsimp [ε]; rw [h1]; exact lt_min hε_max (by norm_num)
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨z, hz, heq⟩
          dsimp [ε]; rw [← heq]
          exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hz).2)) two_pos
        · rcases Finset.mem_image.mp h2 with ⟨α, _, heq⟩
          dsimp [ε]; rw [← heq]; exact (Classical.choose_spec (hδ_branch α)).1
    have hε_le_top : ε ≤ min ε_max (1 / 2) := Finset.min'_le S _ (Finset.mem_insert_self _ _)
    refine ⟨ε, hε_pos, le_trans hε_le_top (min_le_left _ _), ?_, ?_, ?_⟩
    · have := (KD.hZcrit_bounds z₀ hz₀).1
      have := le_trans hε_le_top (min_le_right _ _)
      linarith
    · intro z hz hne
      have hle : ε ≤ |z - z₀| / 2 := Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hne⟩, rfl⟩)))
      have hpos : 0 < |z - z₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
      linarith
    · intro α z hz
      have hle : ε ≤ Classical.choose (hδ_branch α) := Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨α, Finset.mem_univ α, rfl⟩)))
      have habs : |z - z₀| ≤ ε := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
      exact (Classical.choose_spec (hδ_branch α)).2 z (le_trans habs hle)
  rcases hε_ex with ⟨ε, hε, hε_le, hz_lo, hε_gap, hε_cont⟩
  have hno_other : ∀ z ∈ KD.Zcrit, z ≠ z₀ → z ∉ Set.Icc (z₀ - ε) (z₀ + ε) := by
    intro z hz hne ⟨h1, h2⟩
    have := hε_gap z hz hne
    have habs : |z - z₀| ≤ ε := by rw [abs_le]; constructor <;> linarith
    linarith
  have hcrit_end : ∀ α : Fin (2 * KD.b), KD.zLo α ∈ KD.Zcrit ∧ KD.zHi α ∈ KD.Zcrit := by
    intro α
    by_cases hev : α.1 % 2 = 0
    · have hα : α = ⟨2 * (α.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hα, KD.hzLo_even ⟨α.1 / 2, by omega⟩ (by omega), KD.hzHi_even ⟨α.1 / 2, by omega⟩ (by omega)]
      exact ⟨(KD.hZcrit_mem _).mpr (Or.inr ⟨_, rfl⟩), (KD.hZcrit_mem _).mpr (Or.inl ⟨_, rfl⟩)⟩
    · have hα : α = ⟨2 * (α.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hα, KD.hzLo_odd ⟨α.1 / 2, by omega⟩ (by omega), KD.hzHi_odd ⟨α.1 / 2, by omega⟩ (by omega)]
      refine ⟨(KD.hZcrit_mem _).mpr (Or.inr ⟨_, rfl⟩), ?_⟩
      split_ifs <;> exact (KD.hZcrit_mem _).mpr (Or.inl ⟨_, rfl⟩)
  -- Classify EVERY arc α visiting [z₀ - ε, z₀ + ε]
  have hAct_mem : ∀ α ∈ Act, KD.zLo α < z₀ - ε ∧ z₀ + ε < KD.zHi α := by
    intro α hα
    have ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hα).2
    constructor
    · by_contra hge; push Not at hge
      exact hno_other (KD.zLo α) (hcrit_end α).1 (ne_of_lt hlo) ⟨hge, by linarith⟩
    · by_contra hle; push Not at hle
      exact hno_other (KD.zHi α) (hcrit_end α).2 (ne_of_gt hhi) ⟨by linarith, hle⟩
  have hAct_far : ∀ α ∈ Act, ∀ l : Fin m, ∀ z ∈ Set.Icc (z₀ - ε) (z₀ + ε),
      3 * R / 2 < ‖KD.branch α z - forb l‖ := by
    intro α hα l z hz
    have h1 := hR_act α hα l
    have h2 := hε_cont α z hz
    have htri := norm_add_le (KD.branch α z₀ - KD.branch α z) (KD.branch α z - forb l)
    have hadd : (KD.branch α z₀ - KD.branch α z) + (KD.branch α z - forb l) =
        KD.branch α z₀ - forb l := by ring
    rw [hadd, norm_sub_rev (KD.branch α z₀) (KD.branch α z)] at htri
    linarith
  -- Helper: classify non-Act arc α touching [z₀ - ε, z₀ + ε] to its exact critical vertex c : Fin m
  have hNonAct_class : ∀ α : Fin (2 * KD.b), α ∉ Act →
      ∀ z ∈ Set.Icc (z₀ - ε) (z₀ + ε), z ∈ Set.Icc (KD.zLo α) (KD.zHi α) →
      (∃ (c : Fin m) (hc : c.1 < MinSet.card),
        let k := (eMin ⟨c.1, hc⟩).1
        (α.1 = 2 * k.1 ∨ α.1 = 2 * k.1 + 1) ∧ z₀ ≤ z ∧ ‖KD.branch α z - forb c‖ < R / 4) ∨
      (∃ (c : Fin m) (hc : ¬ c.1 < MinSet.card),
        let k := (eMax ⟨c.1 - MinSet.card, by omega⟩).1
        (α.1 = 2 * k.1 ∨ α.1 = 2 * (if k.1 = 0 then KD.b - 1 else k.1 - 1) + 1) ∧
          z ≤ z₀ ∧ ‖KD.branch α z - forb c‖ < R / 4) := by
    intro α hα z hz hαz
    have hnot_both : ¬ (KD.zLo α < z₀ ∧ z₀ < KD.zHi α) := fun h =>
      hα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    by_cases hlo_ge : z₀ ≤ KD.zLo α
    · have hzLo_eq : KD.zLo α = z₀ := by
        by_contra hne
        exact hno_other (KD.zLo α) (hcrit_end α).1 hne ⟨by linarith, le_trans hαz.1 hz.2⟩
      left
      let k : Fin KD.b := ⟨α.1 / 2, by omega⟩
      have hk_mem : k ∈ MinSet := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hev : α.1 % 2 = 0
        · have hαeq : α = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hαeq, KD.hzLo_even k (by omega)] at hzLo_eq; exact hzLo_eq
        · have hαeq : α = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hαeq, KD.hzLo_odd k (by omega)] at hzLo_eq; exact hzLo_eq
      let idx := eMin.symm ⟨k, hk_mem⟩
      let c : Fin m := ⟨idx.1, by omega⟩
      have hc : c.1 < MinSet.card := idx.2
      have hk_eq : (eMin ⟨c.1, hc⟩).1 = k := congrArg Subtype.val (eMin.apply_symm_apply ⟨k, hk_mem⟩)
      refine ⟨c, hc, ?_, by linarith [hαz.1], ?_⟩
      · rw [hk_eq]; dsimp [k]; omega
      · have hforb_eq : forb c = (KD.β (KD.r k)).1 := by dsimp [forb]; rw [dif_pos hc, hk_eq]
        have hbr0 : KD.branch α z₀ = (KD.β (KD.r k)).1 := by
          have hrk : (KD.β (KD.r k)).2 = z₀ := (Finset.mem_filter.mp hk_mem).2
          rw [← hrk]
          by_cases hev : α.1 % 2 = 0
          · have hαeq : α = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
            rw [hαeq]; exact (KD.hbranch_end_min k (by omega) (by omega)).1
          · have hαeq : α = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
            rw [hαeq]; exact (KD.hbranch_end_min k (by omega) (by omega)).2
        rw [hforb_eq, ← hbr0]; exact hε_cont α z hz
    · push Not at hlo_ge
      have hhi_le : KD.zHi α ≤ z₀ := by
        by_contra hgt; push Not at hgt; exact hnot_both ⟨hlo_ge, hgt⟩
      have hzHi_eq : KD.zHi α = z₀ := by
        by_contra hne
        exact hno_other (KD.zHi α) (hcrit_end α).2 hne ⟨le_trans hz.1 hαz.2, by linarith⟩
      right
      by_cases hev : α.1 % 2 = 0
      · let k : Fin KD.b := ⟨α.1 / 2, by omega⟩
        have hαeq : α = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        have hk_mem : k ∈ MaxSet := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hαeq, KD.hzHi_even k (by omega)] at hzHi_eq; exact hzHi_eq
        let idx := eMax.symm ⟨k, hk_mem⟩
        let c : Fin m := ⟨MinSet.card + idx.1, by omega⟩
        have hc : ¬ c.1 < MinSet.card := by dsimp [c]; omega
        have hk_eq : (eMax ⟨c.1 - MinSet.card, by omega⟩).1 = k := by
          have hidx : (⟨c.1 - MinSet.card, by omega⟩ : Fin MaxSet.card) = idx := Fin.ext (by dsimp [c]; omega)
          rw [hidx]; exact congrArg Subtype.val (eMax.apply_symm_apply ⟨k, hk_mem⟩)
        refine ⟨c, hc, ?_, by linarith [hαz.2], ?_⟩
        · left; rw [hk_eq]; dsimp [k]; omega
        · have hforb_eq : forb c = (KD.β (KD.s k)).1 := by dsimp [forb]; rw [dif_neg hc, hk_eq]
          have hbr0 : KD.branch α z₀ = (KD.β (KD.s k)).1 := by
            have hsk : (KD.β (KD.s k)).2 = z₀ := (Finset.mem_filter.mp hk_mem).2
            rw [← hsk, hαeq]
            exact (KD.hbranch_end_max k (by omega) (by split_ifs <;> have := KD.hb_pos <;> omega)).1
          rw [hforb_eq, ← hbr0]; exact hε_cont α z hz
      · let j : Fin KD.b := ⟨α.1 / 2, by omega⟩
        have hαeq : α = ⟨2 * j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        let k : Fin KD.b := if h1 : j.1 + 1 < KD.b then ⟨j.1 + 1, h1⟩ else ⟨0, by have := KD.hb_pos; omega⟩
        have hk_mem : k ∈ MaxSet := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hαeq, KD.hzHi_odd j (by omega)] at hzHi_eq
          dsimp [k]; split_ifs at hzHi_eq ⊢ <;> exact hzHi_eq
        let idx := eMax.symm ⟨k, hk_mem⟩
        let c : Fin m := ⟨MinSet.card + idx.1, by omega⟩
        have hc : ¬ c.1 < MinSet.card := by dsimp [c]; omega
        have hk_eq : (eMax ⟨c.1 - MinSet.card, by omega⟩).1 = k := by
          have hidx : (⟨c.1 - MinSet.card, by omega⟩ : Fin MaxSet.card) = idx := Fin.ext (by dsimp [c]; omega)
          rw [hidx]; exact congrArg Subtype.val (eMax.apply_symm_apply ⟨k, hk_mem⟩)
        have hj_prev : (if k.1 = 0 then KD.b - 1 else k.1 - 1) = j.1 := by
          by_cases h1 : j.1 + 1 < KD.b
          · have hk1 : k.1 = j.1 + 1 := by dsimp [k]; rw [dif_pos h1]
            rw [hk1]; simp
          · have hk1 : k.1 = 0 := by dsimp [k]; rw [dif_neg h1]
            rw [hk1]; simp; have := j.2; omega
        refine ⟨c, hc, ?_, by linarith [hαz.2], ?_⟩
        · right; rw [hk_eq, hj_prev]; dsimp [j]; omega
        · have hforb_eq : forb c = (KD.β (KD.s k)).1 := by dsimp [forb]; rw [dif_neg hc, hk_eq]
          have hbr0 : KD.branch α z₀ = (KD.β (KD.s k)).1 := by
            have hsk : (KD.β (KD.s k)).2 = z₀ := (Finset.mem_filter.mp hk_mem).2
            rw [← hsk]
            have hα' : α = ⟨2 * (if k.1 = 0 then KD.b - 1 else k.1 - 1) + 1, by rw [hj_prev]; have := j.2; omega⟩ :=
              Fin.ext (by dsimp; rw [hj_prev]; dsimp [j]; omega)
            rw [hα']
            exact (KD.hbranch_end_max k (by omega) (by rw [hj_prev]; have := j.2; omega)).2
          rw [hforb_eq, ← hbr0]; exact hε_cont α z hz
  have hNonAct_near : ∀ α : Fin (2 * KD.b), α ∉ Act →
      ∀ z ∈ Set.Icc (z₀ - ε) (z₀ + ε), z ∈ Set.Icc (KD.zLo α) (KD.zHi α) →
      ∃ l : Fin m, ‖KD.branch α z - forb l‖ < R / 4 := fun α hα z hz hαz => by
    rcases hNonAct_class α hα z hz hαz with ⟨c, _, _, _, hlt⟩ | ⟨c, _, _, _, hlt⟩ <;> exact ⟨c, hlt⟩
  -- Build slotted base U₀
  have hslot := slotted_base_step KD hR hε hz_lo forb Act hAct_mem hAct_far hNonAct_near
  let U₀ : Set (ℂ × ℝ) :=
    {p : ℂ × ℝ | p ∈ Xsub KD.K (z₀ + ε) ∧ (p.2 < z₀ - ε / 2 ∨ ∀ l : Fin m, R / 2 < ‖p.1 - forb l‖)}
  -- Define each critical cylinder C c
  let Cyl (c : Fin m) : Set (ℂ × ℝ) :=
    {p : ℂ × ℝ | ‖p.1 - forb c‖ < R ∧ z₀ - ε < p.2 ∧ p.2 < z₀ + ε ∧ p ∉ KD.K}
  have hCyl_open : ∀ c : Fin m, IsOpen (Cyl c) := fun c =>
    (isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_const)) continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        ((isOpen_lt continuous_snd continuous_const).inter KD.hK_closed.isOpen_compl))
  have hK_outer : ∀ (c : Fin m), ∀ p ∈ KD.K, ‖p.1 - forb c‖ < R →
      z₀ - ε < p.2 → p.2 < z₀ + ε → ‖p.1 - forb c‖ ≤ R / 4 := by
    intro c p hp hball hlo hhi
    rcases (KD.hK_iff p).mp hp with ⟨α, hαz, hαw⟩
    by_cases hα : α ∈ Act
    · have := hAct_far α hα c p.2 ⟨le_of_lt hlo, le_of_lt hhi⟩
      rw [← hαw] at this; linarith
    · rcases hNonAct_near α hα p.2 ⟨le_of_lt hlo, le_of_lt hhi⟩ hαz with ⟨l, hl⟩
      rw [← hαw] at hl
      by_cases hlc : l = c
      · subst hlc; exact le_of_lt hl
      · have hsep := hR_forb l c hlc
        have htri := norm_add_le (forb l - p.1) (p.1 - forb c)
        have hadd : (forb l - p.1) + (p.1 - forb c) = forb l - forb c := by ring
        rw [hadd, norm_sub_rev (forb l) p.1] at htri
        linarith
  have hCyl_pc : ∀ c : Fin m, IsPathConnected (Cyl c) := fun c =>
    isPathConnected_crit_cyl hR hε (forb c) z₀ KD.K (hK_outer c) (knotData_slice_fin KD)
  have hCyl_disj : ∀ c₁ c₂ : Fin m, c₁ ≠ c₂ → Disjoint (Cyl c₁) (Cyl c₂) := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    intro p hp1 hp2
    have hsep := hR_forb c₁ c₂ hne
    have htri := norm_add_le (forb c₁ - p.1) (p.1 - forb c₂)
    have hadd : (forb c₁ - p.1) + (p.1 - forb c₂) = forb c₁ - forb c₂ := by ring
    rw [hadd, norm_sub_rev (forb c₁) p.1] at htri
    linarith [hp1.1, hp2.1]
  -- Exact identification of Cyl c with localMin / localMax cylinder sets
  have hCyl_min_eq : ∀ (c : Fin m) (hc : c.1 < MinSet.card),
      let k := (eMin ⟨c.1, hc⟩).1
      Cyl c = {p : ℂ × ℝ | ‖p.1 - forb c‖ < R ∧ z₀ - ε < p.2 ∧ p.2 < z₀ + ε ∧
        ¬ (z₀ ≤ p.2 ∧ (p.1 = KD.branch ⟨2 * k.1, by omega⟩ p.2 ∨
          p.1 = KD.branch ⟨2 * k.1 + 1, by omega⟩ p.2))} := by
    intro c hc k
    have hk_z : (KD.β (KD.r k)).2 = z₀ := (Finset.mem_filter.mp (eMin ⟨c.1, hc⟩).2).2
    have hlo0 : KD.zLo ⟨2 * k.1, by omega⟩ = z₀ := by rw [KD.hzLo_even k (by omega), hk_z]
    have hlo1 : KD.zLo ⟨2 * k.1 + 1, by omega⟩ = z₀ := by rw [KD.hzLo_odd k (by omega), hk_z]
    have hhi0 : z₀ + ε < KD.zHi ⟨2 * k.1, by omega⟩ := by
      have hlt : z₀ < KD.zHi ⟨2 * k.1, by omega⟩ := lt_of_eq_of_lt hlo0.symm (KD.hz_lt _)
      by_contra hle; push Not at hle
      exact hno_other _ (hcrit_end ⟨2 * k.1, by omega⟩).2 (ne_of_gt hlt) ⟨by linarith, hle⟩
    have hhi1 : z₀ + ε < KD.zHi ⟨2 * k.1 + 1, by omega⟩ := by
      have hlt : z₀ < KD.zHi ⟨2 * k.1 + 1, by omega⟩ := lt_of_eq_of_lt hlo1.symm (KD.hz_lt _)
      by_contra hle; push Not at hle
      exact hno_other _ (hcrit_end ⟨2 * k.1 + 1, by omega⟩).2 (ne_of_gt hlt) ⟨by linarith, hle⟩
    ext p; simp only [Cyl, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hball, hlo, hhi, hnotK⟩
      refine ⟨hball, hlo, hhi, ?_⟩
      rintro ⟨hzle, h1 | h2⟩
      · exact hnotK ((KD.hK_iff p).mpr ⟨⟨2 * k.1, by omega⟩, ⟨by linarith, by linarith⟩, h1⟩)
      · exact hnotK ((KD.hK_iff p).mpr ⟨⟨2 * k.1 + 1, by omega⟩, ⟨by linarith, by linarith⟩, h2⟩)
    · rintro ⟨hball, hlo, hhi, hnot⟩
      refine ⟨hball, hlo, hhi, fun hK => ?_⟩
      rcases (KD.hK_iff p).mp hK with ⟨α, hαz, hαw⟩
      by_cases hα : α ∈ Act
      · have := hAct_far α hα c p.2 ⟨le_of_lt hlo, le_of_lt hhi⟩
        rw [← hαw] at this; linarith
      · rcases hNonAct_class α hα p.2 ⟨le_of_lt hlo, le_of_lt hhi⟩ hαz with
          ⟨c', hc', hαeq, hzle, hlt⟩ | ⟨c', _, _, _, hlt⟩
        · have hcc' : c' = c := by
            by_contra hne
            have hsep := hR_forb c' c hne
            have htri := norm_add_le (forb c' - p.1) (p.1 - forb c)
            have hadd : (forb c' - p.1) + (p.1 - forb c) = forb c' - forb c := by ring
            rw [hadd, norm_sub_rev (forb c') p.1] at htri
            rw [← hαw] at hlt
            linarith
          subst hcc'
          apply hnot; refine ⟨hzle, ?_⟩
          rcases hαeq with h0 | h1
          · left; have : α = ⟨2 * k.1, by omega⟩ := Fin.ext h0; rwa [← this]
          · right; have : α = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext h1; rwa [← this]
        · have hne : c' ≠ c := fun h => by subst h; exact ‹¬ c'.1 < MinSet.card› hc
          have hsep := hR_forb c' c hne
          have htri := norm_add_le (forb c' - p.1) (p.1 - forb c)
          have hadd : (forb c' - p.1) + (p.1 - forb c) = forb c' - forb c := by ring
          rw [hadd, norm_sub_rev (forb c') p.1] at htri
          rw [← hαw] at hlt
          linarith
  have hCyl_max_eq : ∀ (c : Fin m) (hc : ¬ c.1 < MinSet.card),
      let k := (eMax ⟨c.1 - MinSet.card, by omega⟩).1
      let hp : 2 * (if k.1 = 0 then KD.b - 1 else k.1 - 1) + 1 < 2 * KD.b := by
        split_ifs <;> have := KD.hb_pos <;> omega
      Cyl c = {p : ℂ × ℝ | ‖p.1 - forb c‖ < R ∧ z₀ - ε < p.2 ∧ p.2 < z₀ + ε ∧
        ¬ (p.2 ≤ z₀ ∧ (p.1 = KD.branch ⟨2 * k.1, by omega⟩ p.2 ∨
          p.1 = KD.branch ⟨2 * (if k.1 = 0 then KD.b - 1 else k.1 - 1) + 1, hp⟩ p.2))} := by
    intro c hc k hp
    have hk_z : (KD.β (KD.s k)).2 = z₀ := (Finset.mem_filter.mp (eMax ⟨c.1 - MinSet.card, by omega⟩).2).2
    let α1 : Fin (2 * KD.b) := ⟨2 * k.1, by omega⟩
    let α2 : Fin (2 * KD.b) := ⟨2 * (if k.1 = 0 then KD.b - 1 else k.1 - 1) + 1, hp⟩
    have hhi1 : KD.zHi α1 = z₀ := by rw [KD.hzHi_even k (by omega), hk_z]
    have hhi2 : KD.zHi α2 = z₀ := by
      let j : Fin KD.b := ⟨if k.1 = 0 then KD.b - 1 else k.1 - 1, by split_ifs <;> have := KD.hb_pos <;> omega⟩
      have hα2 : α2 = ⟨2 * j.1 + 1, by omega⟩ := Fin.ext rfl
      rw [hα2, KD.hzHi_odd j (by omega)]
      by_cases hk0 : k.1 = 0
      · have hj : j.1 = KD.b - 1 := by dsimp [j]; simp [hk0]
        rw [dif_neg (by omega)]
        have hk_eq : k = ⟨0, by have := KD.hb_pos; omega⟩ := Fin.ext hk0
        rwa [← hk_eq]
      · have hj : j.1 = k.1 - 1 := by dsimp [j]; simp [hk0]
        rw [dif_pos (by have := k.2; omega)]
        have hk_eq : (⟨j.1 + 1, by have := k.2; omega⟩ : Fin KD.b) = k := Fin.ext (by dsimp; omega)
        rwa [hk_eq]
    have hlo1 : KD.zLo α1 < z₀ - ε := by
      have hlt : KD.zLo α1 < z₀ := hhi1 ▸ KD.hz_lt α1
      by_contra hge; push Not at hge
      exact hno_other _ (hcrit_end α1).1 (ne_of_lt hlt) ⟨hge, by linarith⟩
    have hlo2 : KD.zLo α2 < z₀ - ε := by
      have hlt : KD.zLo α2 < z₀ := hhi2 ▸ KD.hz_lt α2
      by_contra hge; push Not at hge
      exact hno_other _ (hcrit_end α2).1 (ne_of_lt hlt) ⟨hge, by linarith⟩
    ext p; simp only [Cyl, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hball, hlo, hhi, hnotK⟩
      refine ⟨hball, hlo, hhi, ?_⟩
      rintro ⟨hzle, h1 | h2⟩
      · exact hnotK ((KD.hK_iff p).mpr ⟨α1, ⟨by linarith, by linarith⟩, h1⟩)
      · exact hnotK ((KD.hK_iff p).mpr ⟨α2, ⟨by linarith, by linarith⟩, h2⟩)
    · rintro ⟨hball, hlo, hhi, hnot⟩
      refine ⟨hball, hlo, hhi, fun hK => ?_⟩
      rcases (KD.hK_iff p).mp hK with ⟨α, hαz, hαw⟩
      by_cases hα : α ∈ Act
      · have := hAct_far α hα c p.2 ⟨le_of_lt hlo, le_of_lt hhi⟩
        rw [← hαw] at this; linarith
      · rcases hNonAct_class α hα p.2 ⟨le_of_lt hlo, le_of_lt hhi⟩ hαz with
          ⟨c', hc', _, _, hlt⟩ | ⟨c', hc', hαeq, hzle, hlt⟩
        · have hne : c' ≠ c := fun h => by subst h; exact hc hc'
          have hsep := hR_forb c' c hne
          have htri := norm_add_le (forb c' - p.1) (p.1 - forb c)
          have hadd : (forb c' - p.1) + (p.1 - forb c) = forb c' - forb c := by ring
          rw [hadd, norm_sub_rev (forb c') p.1] at htri
          rw [← hαw] at hlt
          linarith
        · have hcc' : c' = c := by
            by_contra hne
            have hsep := hR_forb c' c hne
            have htri := norm_add_le (forb c' - p.1) (p.1 - forb c)
            have hadd : (forb c' - p.1) + (p.1 - forb c) = forb c' - forb c := by ring
            rw [hadd, norm_sub_rev (forb c') p.1] at htri
            rw [← hαw] at hlt
            linarith
          subst hcc'
          apply hnot; refine ⟨hzle, ?_⟩
          rcases hαeq with h0 | h1
          · left; change p.1 = KD.branch α1 p.2; have : α = α1 := Fin.ext h0; rwa [← this]
          · right; change p.1 = KD.branch α2 p.2; have : α = α2 := Fin.ext h1; rwa [← this]
  -- Induction adding cylinders c = 0, 1, ..., m - 1 to U₀
  let Upref (j : ℕ) : Set (ℂ × ℝ) := U₀ ∪ ⋃ (c : Fin m) (_ : c.1 < j), Cyl c
  have hp₀_U₀ : (0, KD.zMin - 1) ∈ U₀ :=
    ⟨⟨by linarith, fun hK => by have := (KD.hK_z _ hK).1; linarith⟩, Or.inl (by linarith)⟩
  have hp₀_Upref : ∀ j, (0, KD.zMin - 1) ∈ Upref j := fun _ => Or.inl hp₀_U₀
  refine ⟨ε, hε, hε_le, hz_lo, hno_other, fun n hsub => ?_⟩
  have hind : ∀ j : ℕ, j ≤ m →
      IsOpen (Upref j) ∧ IsPathConnected (Upref j) ∧
      HasFinGenBound (Upref j) ⟨(0, KD.zMin - 1), hp₀_Upref j⟩ (n + min j MinSet.card) := by
    intro j
    induction j with
    | zero =>
      intro _
      have heq : Upref 0 = U₀ := by
        ext p; simp [Upref]
      refine ⟨heq ▸ hslot.1, heq ▸ hslot.2.1, ?_⟩
      have h0 : n + min 0 MinSet.card = n := by simp
      rw [h0]
      let e0 : U₀ ≃ₜ Upref 0 :=
        { toFun := fun x => ⟨x.1, Or.inl x.2⟩
          invFun := fun x => ⟨x.1, heq ▸ x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
          continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
      exact hasFinGenBound_of_homeomorph e0 ⟨(0, KD.zMin - 1), hp₀_U₀⟩ (hslot.2.2 n hsub)
    | succ j ih =>
      intro hj
      rcases ih (by omega) with ⟨hUj_open, hUj_pc, hUj_gen⟩
      let c : Fin m := ⟨j, by omega⟩
      have hUsucc_eq : Upref (j + 1) = Upref j ∪ Cyl c := by
        ext p; simp only [Upref, Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro (h | ⟨c', hc', hp⟩)
          · exact Or.inl (Or.inl h)
          · by_cases heq : c'.1 = j
            · have : c' = c := Fin.ext heq; rw [this] at hp; exact Or.inr hp
            · exact Or.inl (Or.inr ⟨c', by omega, hp⟩)
        · rintro ((h | ⟨c', hc', hp⟩) | hp)
          · exact Or.inl h
          · exact Or.inr ⟨c', by omega, hp⟩
          · exact Or.inr ⟨c, by dsimp [c]; omega, hp⟩
      have hinter_eq : Upref j ∩ Cyl c =
          {p : ℂ × ℝ | ‖p.1 - forb c‖ < R ∧ z₀ - ε < p.2 ∧ p.2 < z₀ + ε ∧ p ∉ KD.K ∧
            (p.2 < z₀ - ε / 2 ∨ R / 2 < ‖p.1 - forb c‖)} := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hpU, hball, hlo, hhi, hnotK⟩
          refine ⟨hball, hlo, hhi, hnotK, ?_⟩
          rcases hpU with ⟨_, hlow | hall⟩ | hp_prev
          · exact Or.inl hlow
          · exact Or.inr (hall c)
          · simp only [Set.mem_iUnion] at hp_prev
            rcases hp_prev with ⟨c', hc', hp'⟩
            have hne : c' ≠ c := fun h => by have := congrArg Fin.val h; dsimp [c] at this; omega
            exact False.elim (Set.disjoint_left.mp (hCyl_disj c' c hne) hp' ⟨hball, hlo, hhi, hnotK⟩)
        · rintro ⟨hball, hlo, hhi, hnotK, hlow | hout⟩
          · exact ⟨Or.inl ⟨⟨hhi, hnotK⟩, Or.inl hlow⟩, hball, hlo, hhi, hnotK⟩
          · refine ⟨Or.inl ⟨⟨hhi, hnotK⟩, Or.inr fun l => ?_⟩, hball, hlo, hhi, hnotK⟩
            by_cases hlc : l = c
            · rwa [hlc]
            · have hsep := hR_forb l c hlc
              have htri := norm_add_le (forb l - p.1) (p.1 - forb c)
              have hadd : (forb l - p.1) + (p.1 - forb c) = forb l - forb c := by ring
              rw [hadd, norm_sub_rev (forb l) p.1] at htri
              linarith
      have hCup_pc : IsPathConnected (Upref j ∩ Cyl c) := by
        rw [hinter_eq]
        exact isPathConnected_critical_cup hR hε (forb c) z₀ KD.K (hK_outer c)
          (fun z _ => knotData_slice_fin KD z)
      have hUsucc_open : IsOpen (Upref (j + 1)) := by
        rw [hUsucc_eq]; exact hUj_open.union (hCyl_open c)
      have hUsucc_pc : IsPathConnected (Upref (j + 1)) := by
        rw [hUsucc_eq]; exact isPathConnected_union hUj_pc (hCyl_pc c) hCup_pc.nonempty
      refine ⟨hUsucc_open, hUsucc_pc, ?_⟩
      -- Subsets U', V' inside Upref (j + 1)
      let Xnext := Upref (j + 1)
      have hU_sub : Upref j ⊆ Xnext := fun p hp => by change p ∈ Upref (j + 1); rw [hUsucc_eq]; exact Or.inl hp
      have hV_sub : Cyl c ⊆ Xnext := fun p hp => by change p ∈ Upref (j + 1); rw [hUsucc_eq]; exact Or.inr hp
      let U' : Set Xnext := {x : Xnext | x.1 ∈ Upref j}
      let V' : Set Xnext := {x : Xnext | x.1 ∈ Cyl c}
      have hU'_open : IsOpen U' := hUj_open.preimage continuous_subtype_val
      have hV'_open : IsOpen V' := (hCyl_open c).preimage continuous_subtype_val
      have hcov' : U' ∪ V' = Set.univ := by
        ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
        have hx : x.1 ∈ Upref (j + 1) := x.2
        rw [hUsucc_eq] at hx; exact hx
      have hUV'_pc : IsPathConnected (U' ∩ V') := by
        rcases hCup_pc with ⟨q, hq, hjoin⟩
        refine ⟨⟨q, hU_sub hq.1⟩, hq, fun y hy => ?_⟩
        rcases hjoin hy with ⟨γ, hγ⟩
        exact ⟨{ toFun := fun t => ⟨γ t, hU_sub (hγ t).1⟩
                 continuous_toFun := γ.continuous.subtype_mk _
                 source' := Subtype.ext γ.source
                 target' := Subtype.ext γ.target }, hγ⟩
      let eU' : Upref j ≃ₜ U' :=
        { toFun := fun x => ⟨⟨x.1, hU_sub x.2⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_subtype_val)
          continuous_invFun := continuous_induced_rng.mpr
            ((continuous_subtype_val : Continuous fun x : Xnext => x.1).comp continuous_subtype_val) }
      let eV' : Cyl c ≃ₜ V' :=
        { toFun := fun x => ⟨⟨x.1, hV_sub x.2⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_subtype_val)
          continuous_invFun := continuous_induced_rng.mpr
            ((continuous_subtype_val : Continuous fun x : Xnext => x.1).comp continuous_subtype_val) }
      by_cases hc_min : c.1 < MinSet.card
      · -- Local minimum cylinder: +1 generator via localMin_cylinder_bound + hasFinGenBound_union_add_one
        have hmin_eq : n + min (j + 1) MinSet.card = (n + min j MinSet.card) + 1 := by
          dsimp [c] at hc_min; omega
        rw [hmin_eq]
        let k := (eMin ⟨c.1, hc_min⟩).1
        have hk_z : (KD.β (KD.r k)).2 = z₀ := (Finset.mem_filter.mp (eMin ⟨c.1, hc_min⟩).2).2
        have hforb_k : forb c = (KD.β (KD.r k)).1 := by dsimp [forb]; rw [dif_pos hc_min]
        let f₁ := KD.branch ⟨2 * k.1, by omega⟩
        let f₂ := KD.branch ⟨2 * k.1 + 1, by omega⟩
        have hlo0 : KD.zLo ⟨2 * k.1, by omega⟩ = z₀ := by rw [KD.hzLo_even k (by omega), hk_z]
        have hlo1 : KD.zLo ⟨2 * k.1 + 1, by omega⟩ = z₀ := by rw [KD.hzLo_odd k (by omega), hk_z]
        have hhi0 : z₀ + ε < KD.zHi ⟨2 * k.1, by omega⟩ := by
          have hlt : z₀ < KD.zHi ⟨2 * k.1, by omega⟩ := lt_of_eq_of_lt hlo0.symm (KD.hz_lt _)
          by_contra hle; push Not at hle
          exact hno_other _ (hcrit_end ⟨2 * k.1, by omega⟩).2 (ne_of_gt hlt) ⟨by linarith, hle⟩
        have hhi1 : z₀ + ε < KD.zHi ⟨2 * k.1 + 1, by omega⟩ := by
          have hlt : z₀ < KD.zHi ⟨2 * k.1 + 1, by omega⟩ := lt_of_eq_of_lt hlo1.symm (KD.hz_lt _)
          by_contra hle; push Not at hle
          exact hno_other _ (hcrit_end ⟨2 * k.1 + 1, by omega⟩).2 (ne_of_gt hlt) ⟨by linarith, hle⟩
        have hf1_0 : f₁ z₀ = forb c := by
          rw [hforb_k, ← hk_z]; exact (KD.hbranch_end_min k (by omega) (by omega)).1
        have hf2_0 : f₂ z₀ = forb c := by
          rw [hforb_k, ← hk_z]; exact (KD.hbranch_end_min k (by omega) (by omega)).2
        have hf_ne : ∀ z ∈ Set.Ioc z₀ (z₀ + ε), f₁ z ≠ f₂ z := fun z ⟨hz1, hz2⟩ =>
          KD.hbranch_disj_of_interior ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega) z
            (by linarith) (by linarith) ⟨by linarith, by linarith⟩
        have hf_bound : ∀ z ∈ Set.Icc z₀ (z₀ + ε), ‖f₁ z - forb c‖ < R / 4 ∧ ‖f₂ z - forb c‖ < R / 4 :=
          fun z hz => ⟨by rw [← hf1_0]; exact hε_cont _ z ⟨by linarith [hz.1], hz.2⟩,
            by rw [← hf2_0]; exact hε_cont _ z ⟨by linarith [hz.1], hz.2⟩⟩
        rcases localMin_cylinder_bound hR hε (forb c) z₀ f₁ f₂
            (KD.hbranch_cont _).continuousOn (KD.hbranch_cont _).continuousOn
            hf1_0 hf2_0 hf_ne hf_bound with ⟨qMin, hqMin⟩
        have hCyl_eq := hCyl_min_eq c hc_min
        have hmem_min : ∀ p : ℂ × ℝ,
            p ∈ {p : ℂ × ℝ | ‖p.1 - forb c‖ < R ∧ z₀ - ε < p.2 ∧ p.2 < z₀ + ε ∧
              ¬ (z₀ ≤ p.2 ∧ (p.1 = f₁ p.2 ∨ p.1 = f₂ p.2))} ↔ p ∈ Cyl c := fun p => by
          rw [hCyl_eq]
        rcases hCup_pc.nonempty with ⟨q₀, hq₀U, hq₀V⟩
        let x₀ : Xnext := ⟨q₀, hU_sub hq₀U⟩
        -- Transfer hUj_gen to U' at ⟨x₀, hq₀U⟩
        rcases hUj_pc.joinedIn (0, KD.zMin - 1) (hp₀_Upref j) q₀ hq₀U with ⟨pU, hpU⟩
        let pU_sub : Path (⟨(0, KD.zMin - 1), hp₀_Upref j⟩ : Upref j) (⟨q₀, hq₀U⟩ : Upref j) :=
          { toFun := fun t => ⟨pU t, hpU t⟩
            continuous_toFun := pU.continuous.subtype_mk _
            source' := Subtype.ext pU.source
            target' := Subtype.ext pU.target }
        have hU'_gen : HasFinGenBound U' ⟨x₀, hq₀U⟩ (n + min j MinSet.card) :=
          hasFinGenBound_of_homeomorph eU' ⟨q₀, hq₀U⟩ (hasFinGenBound_of_path pU_sub hUj_gen)
        -- Transfer hqMin to V' at ⟨x₀, hq₀V⟩
        have hqMin_C : HasFinGenBound (Cyl c) ⟨qMin.1, (hmem_min qMin.1).mp qMin.2⟩ 1 := by
          let eC : {p : ℂ × ℝ | ‖p.1 - forb c‖ < R ∧ z₀ - ε < p.2 ∧ p.2 < z₀ + ε ∧
              ¬ (z₀ ≤ p.2 ∧ (p.1 = f₁ p.2 ∨ p.1 = f₂ p.2))} ≃ₜ Cyl c :=
            { toFun := fun x => ⟨x.1, (hmem_min x.1).mp x.2⟩
              invFun := fun x => ⟨x.1, (hmem_min x.1).mpr x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
              continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
          exact hasFinGenBound_of_homeomorph eC qMin hqMin
        rcases (hCyl_pc c).joinedIn qMin.1 ((hmem_min qMin.1).mp qMin.2) q₀ hq₀V with ⟨pV, hpV⟩
        let pV_sub : Path (⟨qMin.1, (hmem_min qMin.1).mp qMin.2⟩ : Cyl c) (⟨q₀, hq₀V⟩ : Cyl c) :=
          { toFun := fun t => ⟨pV t, hpV t⟩
            continuous_toFun := pV.continuous.subtype_mk _
            source' := Subtype.ext pV.source
            target' := Subtype.ext pV.target }
        have hV'_gen : HasFinGenBound V' ⟨x₀, hq₀V⟩ 1 :=
          hasFinGenBound_of_homeomorph eV' ⟨q₀, hq₀V⟩ (hasFinGenBound_of_path pV_sub hqMin_C)
        have hX_q₀ : HasFinGenBound Xnext x₀ ((n + min j MinSet.card) + 1) :=
          hasFinGenBound_union_add_one hU'_open hV'_open hcov' hq₀U hq₀V hUV'_pc hU'_gen hV'_gen
        -- Transfer back to p₀ in Xnext
        let pBack : Path x₀ ⟨(0, KD.zMin - 1), hp₀_Upref (j + 1)⟩ :=
          { toFun := fun t => ⟨pU.symm t, hU_sub (hpU (σ t))⟩
            continuous_toFun := pU.symm.continuous.subtype_mk _
            source' := Subtype.ext pU.symm.source
            target' := Subtype.ext pU.symm.target }
        exact hasFinGenBound_of_path pBack hX_q₀
      · -- Local maximum cylinder: +0 new generators via localMax_cylinder_gen + hasFinGenBound_union_add_zero
        have hmin_eq : n + min (j + 1) MinSet.card = n + min j MinSet.card := by
          dsimp [c] at hc_min; omega
        rw [hmin_eq]
        let k := (eMax ⟨c.1 - MinSet.card, by omega⟩).1
        have hp_lt : 2 * (if k.1 = 0 then KD.b - 1 else k.1 - 1) + 1 < 2 * KD.b := by
          split_ifs <;> have := KD.hb_pos <;> omega
        have hk_z : (KD.β (KD.s k)).2 = z₀ := (Finset.mem_filter.mp (eMax ⟨c.1 - MinSet.card, by omega⟩).2).2
        have hforb_k : forb c = (KD.β (KD.s k)).1 := by dsimp [forb]; rw [dif_neg hc_min]
        let α1 : Fin (2 * KD.b) := ⟨2 * k.1, by omega⟩
        let α2 : Fin (2 * KD.b) := ⟨2 * (if k.1 = 0 then KD.b - 1 else k.1 - 1) + 1, hp_lt⟩
        let f₁ := KD.branch α1
        let f₂ := KD.branch α2
        have hhi1 : KD.zHi α1 = z₀ := by rw [KD.hzHi_even k (by omega), hk_z]
        have hhi2 : KD.zHi α2 = z₀ := by
          let j' : Fin KD.b := ⟨if k.1 = 0 then KD.b - 1 else k.1 - 1, by split_ifs <;> have := KD.hb_pos <;> omega⟩
          have hα2 : α2 = ⟨2 * j'.1 + 1, by omega⟩ := Fin.ext rfl
          rw [hα2, KD.hzHi_odd j' (by omega)]
          by_cases hk0 : k.1 = 0
          · have hj' : j'.1 = KD.b - 1 := by dsimp [j']; simp [hk0]
            rw [dif_neg (by omega)]
            have hk_eq : k = ⟨0, by have := KD.hb_pos; omega⟩ := Fin.ext hk0
            rwa [← hk_eq]
          · have hj' : j'.1 = k.1 - 1 := by dsimp [j']; simp [hk0]
            rw [dif_pos (by have := k.2; omega)]
            have hk_eq : (⟨j'.1 + 1, by have := k.2; omega⟩ : Fin KD.b) = k := Fin.ext (by dsimp; omega)
            rwa [hk_eq]
        have hlo1 : KD.zLo α1 < z₀ - ε := by
          have hlt : KD.zLo α1 < z₀ := hhi1 ▸ KD.hz_lt α1
          by_contra hge; push Not at hge
          exact hno_other _ (hcrit_end α1).1 (ne_of_lt hlt) ⟨hge, by linarith⟩
        have hlo2 : KD.zLo α2 < z₀ - ε := by
          have hlt : KD.zLo α2 < z₀ := hhi2 ▸ KD.hz_lt α2
          by_contra hge; push Not at hge
          exact hno_other _ (hcrit_end α2).1 (ne_of_lt hlt) ⟨hge, by linarith⟩
        have hf1_0 : f₁ z₀ = forb c := by
          rw [hforb_k, ← hk_z]; exact (KD.hbranch_end_max k (by omega) hp_lt).1
        have hf2_0 : f₂ z₀ = forb c := by
          rw [hforb_k, ← hk_z]; exact (KD.hbranch_end_max k (by omega) hp_lt).2
        have hf_ne : ∀ z ∈ Set.Ico (z₀ - ε) z₀, f₁ z ≠ f₂ z := fun z ⟨hz1, hz2⟩ =>
          KD.hbranch_disj_of_interior α1 α2
            (by intro h; have := congrArg Fin.val h; dsimp [α1, α2] at this; omega) z
            (by linarith) (by linarith) ⟨by linarith, by linarith⟩
        have hf_bound : ∀ z ∈ Set.Icc (z₀ - ε) z₀, ‖f₁ z - forb c‖ < R / 4 ∧ ‖f₂ z - forb c‖ < R / 4 :=
          fun z hz => ⟨by rw [← hf1_0]; exact hε_cont _ z ⟨hz.1, by linarith [hz.2]⟩,
            by rw [← hf2_0]; exact hε_cont _ z ⟨hz.1, by linarith [hz.2]⟩⟩
        rcases localMax_cylinder_gen hR hε (forb c) z₀ f₁ f₂
            (KD.hbranch_cont _).continuousOn (KD.hbranch_cont _).continuousOn
            hf1_0 hf2_0 hf_ne hf_bound with ⟨qMax, ℓMax, hqMax_z, hℓMax_z, hℓMax_gen⟩
        have hCyl_eq := hCyl_max_eq c hc_min
        have hmem_max : ∀ p : ℂ × ℝ,
            p ∈ {p : ℂ × ℝ | ‖p.1 - forb c‖ < R ∧ z₀ - ε < p.2 ∧ p.2 < z₀ + ε ∧
              ¬ (p.2 ≤ z₀ ∧ (p.1 = f₁ p.2 ∨ p.1 = f₂ p.2))} ↔ p ∈ Cyl c := fun p => by
          rw [hCyl_eq]
        have hqMax_V : qMax.1 ∈ Cyl c := (hmem_max qMax.1).mp qMax.2
        have hqMax_U : qMax.1 ∈ Upref j :=
          Or.inl ⟨⟨by linarith [hqMax_z], hqMax_V.2.2.2⟩, Or.inl (by linarith [hqMax_z])⟩
        let x₀ : Xnext := ⟨qMax.1, hU_sub hqMax_U⟩
        -- Transfer hUj_gen to U' at ⟨x₀, hqMax_U⟩
        rcases hUj_pc.joinedIn (0, KD.zMin - 1) (hp₀_Upref j) qMax.1 hqMax_U with ⟨pU, hpU⟩
        let pU_sub : Path (⟨(0, KD.zMin - 1), hp₀_Upref j⟩ : Upref j) (⟨qMax.1, hqMax_U⟩ : Upref j) :=
          { toFun := fun t => ⟨pU t, hpU t⟩
            continuous_toFun := pU.continuous.subtype_mk _
            source' := Subtype.ext pU.source
            target' := Subtype.ext pU.target }
        have hU'_gen : HasFinGenBound U' ⟨x₀, hqMax_U⟩ (n + min j MinSet.card) :=
          hasFinGenBound_of_homeomorph eU' ⟨qMax.1, hqMax_U⟩ (hasFinGenBound_of_path pU_sub hUj_gen)
        -- Every g ∈ FundamentalGroup V' ⟨x₀, hqMax_V⟩ lifts to U' because the generator ℓMax lies in U'!
        let eDV' : {p : ℂ × ℝ | ‖p.1 - forb c‖ < R ∧ z₀ - ε < p.2 ∧ p.2 < z₀ + ε ∧
            ¬ (p.2 ≤ z₀ ∧ (p.1 = f₁ p.2 ∨ p.1 = f₂ p.2))} ≃ₜ V' :=
          { toFun := fun x => ⟨⟨x.1, hV_sub ((hmem_max x.1).mp x.2)⟩, (hmem_max x.1).mp x.2⟩
            invFun := fun x => ⟨x.1.1, (hmem_max x.1.1).mpr x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_subtype_val)
            continuous_invFun := continuous_induced_rng.mpr
              ((continuous_subtype_val : Continuous fun x : Xnext => x.1).comp continuous_subtype_val) }
        have hV'_gen_single : Subgroup.closure ({loopClass (ℓMax.map eDV'.continuous)} :
            Set (FundamentalGroup V' (eDV' qMax))) = ⊤ := by
          have hsurj := pi1Map_homeomorph_surjective eDV' qMax
          have hmap : Subgroup.map (pi1Map ⟨eDV', eDV'.continuous⟩ qMax)
              (Subgroup.closure ({loopClass ℓMax} : Set _)) =
              Subgroup.closure ({loopClass (ℓMax.map eDV'.continuous)} : Set _) := by
            rw [MonoidHom.map_closure, Set.image_singleton, pi1Map_loopClass]
          rw [← hmap, hℓMax_gen]
          ext g; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]; exact hsurj g
        have hV_in_U : ∀ g : FundamentalGroup V' ⟨x₀, hqMax_V⟩,
            ∃ g' : FundamentalGroup U' ⟨x₀, hqMax_U⟩,
              pi1Map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hqMax_V⟩ g =
                pi1Map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hqMax_U⟩ g' := by
          -- Show the subgroup of liftable elements is ⊤ (contains the single generator ℓMax!)
          let ιV' : C(V', Xnext) := ⟨Subtype.val, continuous_subtype_val⟩
          let ιU' : C(U', Xnext) := ⟨Subtype.val, continuous_subtype_val⟩
          let L : Subgroup (FundamentalGroup V' ⟨x₀, hqMax_V⟩) :=
            (MonoidHom.range (pi1Map ιU' ⟨x₀, hqMax_U⟩)).comap (pi1Map ιV' ⟨x₀, hqMax_V⟩)
          have hℓ_mem : loopClass (ℓMax.map eDV'.continuous) ∈ L := by
            let ℓU : Path (⟨x₀, hqMax_U⟩ : U') (⟨x₀, hqMax_U⟩ : U') :=
              { toFun := fun t =>
                  let pt := (ℓMax t).1
                  have hptV : pt ∈ Cyl c := (hmem_max pt).mp (ℓMax t).2
                  have hptU : pt ∈ Upref j :=
                    Or.inl ⟨⟨by linarith [hℓMax_z t], hptV.2.2.2⟩, Or.inl (by linarith [hℓMax_z t])⟩
                  ⟨⟨pt, hU_sub hptU⟩, hptU⟩
                continuous_toFun :=
                  ((continuous_subtype_val.comp ℓMax.continuous).subtype_mk _).subtype_mk _
                source' := Subtype.ext (Subtype.ext (by
                  change (ℓMax 0).1 = qMax.1
                  exact congrArg Subtype.val ℓMax.source))
                target' := Subtype.ext (Subtype.ext (by
                  change (ℓMax 1).1 = qMax.1
                  exact congrArg Subtype.val ℓMax.target)) }
            refine ⟨loopClass ℓU, ?_⟩
            rw [pi1Map_loopClass, pi1Map_loopClass]
            rfl
          have hL_top : L = ⊤ := by
            rw [eq_top_iff, ← hV'_gen_single, Subgroup.closure_le]
            intro a ha; rcases Set.mem_singleton_iff.mp ha with rfl; exact hℓ_mem
          intro g
          have hg : g ∈ L := by rw [hL_top]; trivial
          rcases hg with ⟨g', hg'⟩
          exact ⟨g', hg'.symm⟩
        have hX_q₀ : HasFinGenBound Xnext x₀ (n + min j MinSet.card) :=
          hasFinGenBound_union_add_zero hU'_open hV'_open hcov' hqMax_U hqMax_V hUV'_pc hU'_gen hV_in_U
        let pBack : Path x₀ ⟨(0, KD.zMin - 1), hp₀_Upref (j + 1)⟩ :=
          { toFun := fun t => ⟨pU.symm t, hU_sub (hpU (σ t))⟩
            continuous_toFun := pU.symm.continuous.subtype_mk _
            source' := Subtype.ext pU.symm.source
            target' := Subtype.ext pU.symm.target }
        exact hasFinGenBound_of_path pBack hX_q₀
  -- At j = m, Upref m = Xsub KD.K (z₀ + ε) and min m MinSet.card = MinSet.card!
  rcases hind m le_rfl with ⟨_, _, hm_gen⟩
  have hmin_m : min m MinSet.card = MinSet.card := min_eq_right (Nat.le_add_right _ _)
  rw [hmin_m] at hm_gen
  have hUpref_m_eq : Upref m = Xsub KD.K (z₀ + ε) := by
    ext p; simp only [Upref, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (hp | ⟨c, _, hp⟩)
      · exact hp.1
      · exact ⟨hp.2.2.1, hp.2.2.2⟩
    · intro ⟨hlt, hnotK⟩
      by_cases hlow : p.2 < z₀ - ε / 2
      · exact Or.inl ⟨⟨hlt, hnotK⟩, Or.inl hlow⟩
      · push Not at hlow
        by_cases hall : ∀ l : Fin m, R / 2 < ‖p.1 - forb l‖
        · exact Or.inl ⟨⟨hlt, hnotK⟩, Or.inr hall⟩
        · push Not at hall
          rcases hall with ⟨c, hc⟩
          exact Or.inr ⟨c, c.2, by linarith, by linarith, hlt, hnotK⟩
  let em : Upref m ≃ₜ Xsub KD.K (z₀ + ε) :=
    { toFun := fun x => ⟨x.1, hUpref_m_eq ▸ x.2⟩
      invFun := fun x => ⟨x.1, hUpref_m_eq.symm ▸ x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
      continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
  exact hasFinGenBound_of_homeomorph em ⟨(0, KD.zMin - 1), hp₀_Upref m⟩ hm_gen

-- Section 4: Global height-sweep induction over sorted critical heights
theorem knot_hasFinGenBound {γ : ℝ → E} (hcont : Continuous γ) (hper : Function.Periodic γ 1)
    (hinj : Set.InjOn γ (Set.Ico 0 1)) (hfin : totalCurv γ < ⊤) (p : ((Set.range γ)ᶜ : Set E)) :
    ∃ b : ℕ, HasFinGenBound ((Set.range γ)ᶜ : Set E) p b ∧
      ENNReal.ofReal (2 * Real.pi * (b : ℝ)) ≤ totalCurv γ := by
  classical
  rcases exists_monotoneDecomp γ hcont hper hinj hfin with ⟨D⟩
  rcases exists_knotData hcont hper hinj D with ⟨KD⟩
  let L : List ℝ := KD.Zcrit.sort (· ≤ ·)
  have hL_mem : ∀ z, z ∈ L ↔ z ∈ KD.Zcrit := fun z => Finset.mem_sort (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup KD.Zcrit (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort KD.Zcrit (· ≤ ·)
  have hL_strict : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] := by
    intro i j hi hj hij
    have hle : L[i] ≤ L[j] := List.pairwise_iff_getElem.mp hL_sorted i j hi hj hij
    have hne : L[i] ≠ L[j] := fun heq => by
      have := List.nodup_iff_injective_getElem.mp hL_nodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      have hval := congrArg Fin.val this; dsimp at hval; omega
    exact lt_of_le_of_ne hle hne
  let minCount (z : ℝ) : ℕ := (Finset.univ.filter fun k : Fin KD.b => (KD.β (KD.r k)).2 = z).card
  have hp₀_notK : (0, KD.zMin - 1) ∉ KD.K := fun hK => by have := (KD.hK_z _ hK).1; linarith
  -- Induction on k ≤ L.length: sweep past the first k critical heights
  have hsweep : ∀ (k : ℕ) (hk : k ≤ L.length),
      ∃ (t : ℝ) (ht_lo : KD.zMin - 1 < t),
        (∀ i : ℕ, (hi : i < k) → L[i]'(by omega) < t) ∧
        (∀ i : ℕ, (hi : i < L.length) → k ≤ i → t < L[i]) ∧
        HasFinGenBound (Xsub KD.K t) ⟨(0, KD.zMin - 1), ht_lo, hp₀_notK⟩
          (∑ i : Fin k, minCount (L[i.1]'(by omega))) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨KD.zMin - 1 / 2, by linarith, fun _ hi => by omega, ?_, ?_⟩
      · intro i hi _
        have hmem : L[i] ∈ KD.Zcrit := (hL_mem _).mp (List.getElem_mem hi)
        have := (KD.hZcrit_bounds _ hmem).1
        linarith
      · simpa using hasFinGenBound_base KD (t := KD.zMin - 1 / 2) (by linarith) (by linarith)
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨tk, htk_lo, htk_above, htk_below, htk_gen⟩
      let z₀ : ℝ := L[k]'(by omega)
      have hz₀_crit : z₀ ∈ KD.Zcrit := (hL_mem _).mp (List.getElem_mem (by omega))
      have htk_lt_z₀ : tk < z₀ := htk_below k (by omega) le_rfl
      -- Choose ε_max so tk < z₀ - ε_max / 2 and z₀ + ε_max < L[k+1] (if k + 1 < L.length)
      let ε_max : ℝ :=
        if hnext : k + 1 < L.length then min (z₀ - tk) ((L[k + 1]'hnext - z₀) / 2)
        else z₀ - tk
      have hε_max_pos : 0 < ε_max := by
        dsimp [ε_max]; split_ifs with hnext
        · refine lt_min (by linarith) ?_
          have hlt := hL_strict k (k + 1) (by omega) hnext (by omega)
          linarith
        · linarith
      rcases critical_level_step KD hz₀_crit hε_max_pos with
        ⟨ε, hε, hε_le, _, _, hcrit_step⟩
      have hε_le_gap : ε ≤ z₀ - tk := by
        dsimp [ε_max] at hε_le
        split_ifs at hε_le with hnext
        · exact le_trans hε_le (min_le_left _ _)
        · exact hε_le
      have htk_le_lo : tk ≤ z₀ - ε / 2 := by linarith
      -- No critical height lies in [tk, z₀ - ε / 2]
      have hno_crit : ∀ z ∈ KD.Zcrit, z ∉ Set.Icc tk (z₀ - ε / 2) := by
        intro z hz ⟨hz1, hz2⟩
        rcases List.getElem_of_mem ((hL_mem z).mpr hz) with ⟨i, hi, rfl⟩
        by_cases hik : i < k
        · have := htk_above i hik; linarith
        · push Not at hik
          by_cases hieq : i = k
          · subst hieq; change z₀ ≤ z₀ - ε / 2 at hz2; linarith
          · have hlt := hL_strict k i (by omega) hi (by omega)
            change z₀ < L[i] at hlt; linarith
      have hmid_gen := regular_slab_step KD htk_lo htk_le_lo hno_crit htk_gen
      have hnext_gen := hcrit_step _ hmid_gen
      refine ⟨z₀ + ε, by linarith, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hik : i < k
        · have := htk_above i hik; linarith
        · have hieq : i = k := by omega
          subst hieq; change z₀ < z₀ + ε; linarith
      · intro i hi hki
        have hnext : k + 1 < L.length := by omega
        have hε_le_next : ε ≤ (L[k + 1]'hnext - z₀) / 2 := by
          dsimp [ε_max] at hε_le; rw [dif_pos hnext] at hε_le
          exact le_trans hε_le (min_le_right _ _)
        have hlt_next : z₀ < L[k + 1]'hnext := hL_strict k (k + 1) (by omega) hnext (by omega)
        by_cases hieq : i = k + 1
        · subst hieq; linarith
        · have hlt2 := hL_strict (k + 1) i hnext hi (by omega)
          linarith
      · have hsum : (∑ i : Fin (k + 1), minCount (L[i.1]'(by omega))) =
            (∑ i : Fin k, minCount (L[i.1]'(by omega))) + minCount z₀ := by
          rw [Fin.sum_univ_castSucc]; rfl
        rw [hsum]
        exact hnext_gen
  rcases hsweep L.length le_rfl with ⟨tTop, htTop_lo, htTop_above, _, htTop_gen⟩
  -- Sum of minCount over all elements of L equals KD.b!
  have hsum_eq_b : (∑ i : Fin L.length, minCount (L[i.1]'i.2)) = KD.b := by
    have hL_finset : (Finset.univ : Finset (Fin L.length)).image (fun i => L[i.1]'i.2) = KD.Zcrit := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (hL_mem _).mp (List.getElem_mem i.2)
      · intro hz
        rcases List.getElem_of_mem ((hL_mem z).mpr hz) with ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    have hinjL : Function.Injective (fun i : Fin L.length => L[i.1]'i.2) :=
      List.nodup_iff_injective_getElem.mp hL_nodup
    have h1 : (∑ i : Fin L.length, minCount (L[i.1]'i.2)) = ∑ z ∈ KD.Zcrit, minCount z := by
      rw [← hL_finset, Finset.sum_image fun a _ b _ h => hinjL h]
    rw [h1]
    have h2 : ∑ z ∈ KD.Zcrit, minCount z =
        (Finset.univ : Finset (Fin KD.b)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext k; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨(KD.β (KD.r k)).2, (KD.hZcrit_mem _).mpr (Or.inr ⟨k, rfl⟩), rfl⟩
      · intro z₁ _ z₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have h1 := (Finset.mem_filter.mp hk1).2
        have h2 := (Finset.mem_filter.mp hk2).2
        exact hne (h1.symm.trans h2)
    simpa using h2
  rw [hsum_eq_b] at htTop_gen
  -- Extend past zMax using regular_slab_step (all critical heights are strictly below tTop!)
  let tTop' : ℝ := max tTop (KD.zMax + 1)
  have hno_crit_top : ∀ z ∈ KD.Zcrit, z ∉ Set.Icc tTop tTop' := by
    intro z hz ⟨hz1, _⟩
    rcases List.getElem_of_mem ((hL_mem z).mpr hz) with ⟨i, hi, rfl⟩
    have := htTop_above i hi
    linarith
  have htTop'_gen := regular_slab_step KD htTop_lo (le_max_left _ _) hno_crit_top htTop_gen
  have hzMax_lt : KD.zMax < tTop' := by dsimp [tTop']; linarith [le_max_right tTop (KD.zMax + 1)]
  have htTop'_lo : KD.zMin - 1 < tTop' := lt_of_lt_of_le htTop_lo (le_max_left _ _)
  have hK_gen : HasFinGenBound (KD.Kᶜ : Set (ℂ × ℝ)) ⟨(0, KD.zMin - 1), hp₀_notK⟩ KD.b :=
    hasFinGenBound_top KD hzMax_lt htTop'_lo htTop'_gen
  -- Transport via KD.ΦE.symm : KD.Kᶜ ≃ₜ (Set.range γ)ᶜ and change basepoint to p!
  have hmemK : ∀ z : ℂ × ℝ, z ∈ KD.K ↔ ∃ t, KD.β t = z := fun z => by rw [KD.hK_def]; rfl
  let eCompl : (KD.Kᶜ : Set (ℂ × ℝ)) ≃ₜ ((Set.range γ)ᶜ : Set E) :=
    { toFun := fun x => ⟨KD.ΦE.symm x.1, by
        rintro ⟨t, ht⟩
        apply x.2
        exact (hmemK x.1).mpr ⟨t, by rw [KD.hβ_def, ht, KD.ΦE.apply_symm_apply]⟩⟩
      invFun := fun y => ⟨KD.ΦE y.1, by
        intro hK
        rcases (hmemK (KD.ΦE y.1)).mp hK with ⟨t, ht⟩
        apply y.2
        refine ⟨t, ?_⟩
        rw [KD.hβ_def] at ht
        exact KD.ΦE.injective ht⟩
      left_inv := fun x => Subtype.ext (KD.ΦE.apply_symm_apply x.1)
      right_inv := fun y => Subtype.ext (KD.ΦE.symm_apply_apply y.1)
      continuous_toFun := continuous_induced_rng.mpr (KD.ΦE.symm.continuous.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.mpr (KD.ΦE.continuous.comp continuous_subtype_val) }
  have hp_base := hasFinGenBound_of_homeomorph eCompl ⟨(0, KD.zMin - 1), hp₀_notK⟩ hK_gen
  -- Change basepoint from eCompl ⟨(0, KD.zMin - 1), hp₀_notK⟩ to p via isPathConnected_Kcompl!
  rcases (isPathConnected_Kcompl KD).joinedIn (0, KD.zMin - 1) hp₀_notK (eCompl.symm p).1 (eCompl.symm p).2 with
    ⟨cK, hcK⟩
  let cSub : Path ⟨(0, KD.zMin - 1), hp₀_notK⟩ (eCompl.symm p) :=
    { toFun := fun t => ⟨cK t, hcK t⟩
      continuous_toFun := cK.continuous.subtype_mk _
      source' := Subtype.ext cK.source
      target' := Subtype.ext cK.target }
  let cG : Path (eCompl ⟨(0, KD.zMin - 1), hp₀_notK⟩) p :=
    (cSub.map eCompl.continuous).cast rfl (eCompl.apply_symm_apply p).symm
  exact ⟨KD.b, hasFinGenBound_of_path cG hp_base, KD.hb_curv⟩

end Sweep

end MO247767

theorem OMA.solution : type_of% @OMA.S_mo_247767.main := by
  intro γ hcont hper hinj X p S _ hS_min
  change ENNReal.ofReal (2 * Real.pi * (S.card : ℝ)) ≤ MO247767.totalCurv γ
  rcases eq_top_or_lt_top (MO247767.totalCurv γ) with htop | hfin
  · rw [htop]; exact le_top
  · rcases MO247767.knot_hasFinGenBound hcont hper hinj hfin p with ⟨b, ⟨T, hT_card, hT_gen⟩, hb_curv⟩
    have hS_le : S.card ≤ b := le_trans (hS_min T hT_gen) hT_card
    calc
      ENNReal.ofReal (2 * Real.pi * (S.card : ℝ))
        ≤ ENNReal.ofReal (2 * Real.pi * (b : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have hcast : (S.card : ℝ) ≤ (b : ℝ) := by exact_mod_cast hS_le
          nlinarith [Real.pi_pos]
      _ ≤ MO247767.totalCurv γ := hb_curv
