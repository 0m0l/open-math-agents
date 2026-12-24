import OMAReductions.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @brunopjacob, Left to Solve receipt 117698, following Antonio Córdoba.
-- Adapted to the planar hypothesis of the projection reduction. The import and
-- target change, and the full two-dimensional argument is preserved.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bc6918559adca2400bb94beb6d0c2e0ce6bd43b0/proofs/Kakeya.kakeya_3d.R2.H1.lean

-- Step Kakeya.kakeya_3d.R2.H1: Davies' planar Kakeya theorem (Cordoba tube-overlap proof)
-- Credit: @brunopjacob

namespace OMA.P_Kakeya_2d

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

noncomputable section

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def mk2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

@[simp] lemma mk2_apply_zero (x y : ℝ) : mk2 x y 0 = x := rfl
@[simp] lemma mk2_apply_one (x y : ℝ) : mk2 x y 1 = y := rfl

lemma mk2_eta (v : E2) : mk2 (v 0) (v 1) = v := by
  ext i; fin_cases i <;> rfl

lemma inner_e2 (u v : E2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

lemma norm_sq_e2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e2]; ring

def uvec (θ : ℝ) : E2 := mk2 (Real.cos θ) (Real.sin θ)
def pvec (θ : ℝ) : E2 := mk2 (-Real.sin θ) (Real.cos θ)

lemma norm_uvec (θ : ℝ) : ‖uvec θ‖ = 1 := by
  have hsq : ‖uvec θ‖ ^ 2 = 1 := by
    rw [norm_sq_e2]; simp [uvec, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (uvec θ)]

lemma norm_pvec (θ : ℝ) : ‖pvec θ‖ = 1 := by
  have hsq : ‖pvec θ‖ ^ 2 = 1 := by
    rw [norm_sq_e2]; simp [pvec, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (pvec θ)]

lemma rot2_decomp (a x : E2) (θ : ℝ) :
    x = a + inner ℝ (x - a) (uvec θ) • uvec θ + inner ℝ (x - a) (pvec θ) • pvec θ := by
  have hsc := Real.sin_sq_add_cos_sq θ
  ext i; fin_cases i
  · change x 0 = a 0 + inner ℝ (x - a) (uvec θ) * Real.cos θ + inner ℝ (x - a) (pvec θ) * (-Real.sin θ)
    rw [inner_e2, inner_e2]
    simp only [PiLp.sub_apply, uvec, pvec, mk2_apply_zero, mk2_apply_one]
    have h : a 0 + ((x 0 - a 0) * Real.cos θ + (x 1 - a 1) * Real.sin θ) * Real.cos θ +
        ((x 0 - a 0) * -Real.sin θ + (x 1 - a 1) * Real.cos θ) * -Real.sin θ =
        a 0 + (x 0 - a 0) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    rw [h, hsc]; ring
  · change x 1 = a 1 + inner ℝ (x - a) (uvec θ) * Real.sin θ + inner ℝ (x - a) (pvec θ) * Real.cos θ
    rw [inner_e2, inner_e2]
    simp only [PiLp.sub_apply, uvec, pvec, mk2_apply_zero, mk2_apply_one]
    have h : a 1 + ((x 0 - a 0) * Real.cos θ + (x 1 - a 1) * Real.sin θ) * Real.sin θ +
        ((x 0 - a 0) * -Real.sin θ + (x 1 - a 1) * Real.cos θ) * Real.cos θ =
        a 1 + (x 1 - a 1) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    rw [h, hsc]; ring

def rot2Linear (θ : ℝ) : E2 →ₗ[ℝ] E2 where
  toFun v := mk2 (Real.cos θ * v 0 - Real.sin θ * v 1) (Real.sin θ * v 0 + Real.cos θ * v 1)
  map_add' u v := by ext i; fin_cases i <;> simp [mk2] <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp [mk2] <;> ring

lemma rot2Linear_norm (θ : ℝ) (v : E2) : ‖rot2Linear θ v‖ = ‖v‖ := by
  have hsq : ‖rot2Linear θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_e2, norm_sq_e2]
    simp only [rot2Linear, LinearMap.coe_mk, AddHom.coe_mk, mk2_apply_zero, mk2_apply_one]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  nlinarith [norm_nonneg (rot2Linear θ v), norm_nonneg v]

lemma rot2Linear_comp (θ₁ θ₂ : ℝ) (v : E2) :
    rot2Linear θ₁ (rot2Linear θ₂ v) = rot2Linear (θ₁ + θ₂) v := by
  ext i; fin_cases i <;> simp [rot2Linear, mk2, Real.cos_add, Real.sin_add] <;> ring

lemma rot2Linear_zero (v : E2) : rot2Linear 0 v = v := by
  ext i; fin_cases i <;> simp [rot2Linear, mk2]

def rot2 (θ : ℝ) : E2 ≃ₗᵢ[ℝ] E2 :=
  { toLinearEquiv := LinearEquiv.ofLinearMap (rot2Linear θ) (rot2Linear (-θ))
      (by ext v; simp [rot2Linear_comp, rot2Linear_zero])
      (by ext v; simp [rot2Linear_comp, rot2Linear_zero])
    norm_map' := rot2Linear_norm θ }

@[simp] lemma rot2_apply_zero (θ : ℝ) (v : E2) :
    rot2 θ v 0 = Real.cos θ * v 0 - Real.sin θ * v 1 := rfl

@[simp] lemma rot2_apply_one (θ : ℝ) (v : E2) :
    rot2 θ v 1 = Real.sin θ * v 0 + Real.cos θ * v 1 := rfl

lemma rot2_neg_apply_zero (θ : ℝ) (v : E2) :
    rot2 (-θ) v 0 = inner ℝ v (uvec θ) := by
  rw [rot2_apply_zero, Real.cos_neg, Real.sin_neg, inner_e2, uvec, mk2_apply_zero, mk2_apply_one]
  ring

lemma rot2_neg_apply_one (θ : ℝ) (v : E2) :
    rot2 (-θ) v 1 = inner ℝ v (pvec θ) := by
  rw [rot2_apply_one, Real.cos_neg, Real.sin_neg, inner_e2, pvec, mk2_apply_zero, mk2_apply_one]
  ring

def prodEquivE2 : (ℝ × ℝ) ≃ᵐ E2 where
  toFun p := mk2 p.1 p.2
  invFun v := (v 0, v 1)
  left_inv p := by ext <;> rfl
  right_inv v := mk2_eta v
  measurable_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp ?_
    rw [measurable_pi_iff]; intro i; fin_cases i
    · exact measurable_fst
    · exact measurable_snd
  measurable_invFun :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable.prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable)

lemma prodEquivE2_measurePreserving :
    MeasurePreserving prodEquivE2 (volume.prod volume) (volume : Measure E2) := by
  have h1 := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have h2 := PiLp.volume_preserving_toLp (Fin 2)
  have hcomp : MeasurePreserving ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ∘
      (MeasurableEquiv.finTwoArrow (α := ℝ)).symm) (volume.prod volume) (volume : Measure E2) :=
    h2.comp h1
  convert hcomp using 1
  ext ⟨x, y⟩ i; fin_cases i <;> rfl

lemma volume_box (A B : Set ℝ) :
    (volume : Measure E2) {x : E2 | x 0 ∈ A ∧ x 1 ∈ B} = volume A * volume B := by
  have hpre : prodEquivE2 ⁻¹' {x : E2 | x 0 ∈ A ∧ x 1 ∈ B} = A ×ˢ B := by
    ext ⟨u, v⟩; exact Iff.rfl
  rw [← Measure.prod_prod, ← hpre]
  exact (prodEquivE2_measurePreserving.measure_preimage_emb prodEquivE2.measurableEmbedding _).symm

lemma volume_rot_box (a : E2) (θ : ℝ) (A B : Set ℝ) :
    (volume : Measure E2)
        {x : E2 | inner ℝ (x - a) (uvec θ) ∈ A ∧ inner ℝ (x - a) (pvec θ) ∈ B} =
      volume A * volume B := by
  let f : E2 ≃ᵐ E2 :=
    (MeasurableEquiv.addRight (-a)).trans (rot2 (-θ)).toHomeomorph.toMeasurableEquiv
  have hf_mp : MeasurePreserving f (volume : Measure E2) volume :=
    (rot2 (-θ)).measurePreserving.comp (measurePreserving_add_right volume (-a))
  have hpre : f ⁻¹' {y : E2 | y 0 ∈ A ∧ y 1 ∈ B} =
      {x : E2 | inner ℝ (x - a) (uvec θ) ∈ A ∧ inner ℝ (x - a) (pvec θ) ∈ B} := by
    ext x
    change (rot2 (-θ) (x + -a)) 0 ∈ A ∧ (rot2 (-θ) (x + -a)) 1 ∈ B ↔ _
    rw [← sub_eq_add_neg, rot2_neg_apply_zero, rot2_neg_apply_one]
    rfl
  rw [← hpre, hf_mp.measure_preimage_emb f.measurableEmbedding, volume_box]

lemma volume_closedBall_le (x : E2) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure E2) (closedBall x r) ≤ ENNReal.ofReal (4 * r ^ 2) := by
  have hsub : closedBall x r ⊆
      {y : E2 | y 0 ∈ Icc (x 0 - r) (x 0 + r) ∧ y 1 ∈ Icc (x 1 - r) (x 1 + r)} := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have h0 : |y 0 - x 0| ≤ r := by
      have := PiLp.norm_apply_le (y - x) (0 : Fin 2)
      rw [PiLp.sub_apply, Real.norm_eq_abs] at this
      exact this.trans hy
    have h1 : |y 1 - x 1| ≤ r := by
      have := PiLp.norm_apply_le (y - x) (1 : Fin 2)
      rw [PiLp.sub_apply, Real.norm_eq_abs] at this
      exact this.trans hy
    rw [abs_le] at h0 h1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  calc (volume : Measure E2) (closedBall x r)
      ≤ volume {y : E2 | y 0 ∈ Icc (x 0 - r) (x 0 + r) ∧ y 1 ∈ Icc (x 1 - r) (x 1 + r)} :=
        measure_mono hsub
    _ = volume (Icc (x 0 - r) (x 0 + r)) * volume (Icc (x 1 - r) (x 1 + r)) := volume_box _ _
    _ = ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * r) := by
        rw [Real.volume_Icc, Real.volume_Icc]
        congr 2 <;> ring
    _ = ENNReal.ofReal (4 * r ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

-- Tubes, cross-section containment, and two-tube overlap bound

def tube (a : E2) (θ δ : ℝ) : Set E2 :=
  {x : E2 | inner ℝ (x - a) (uvec θ) ∈ Icc (0 : ℝ) 1 ∧ inner ℝ (x - a) (pvec θ) ∈ Icc (-δ) δ}

lemma measurableSet_tube (a : E2) (θ δ : ℝ) : MeasurableSet (tube a θ δ) := by
  have hc1 : Continuous (fun x : E2 => inner ℝ (x - a) (uvec θ)) :=
    (continuous_id.sub continuous_const).inner continuous_const
  have hc2 : Continuous (fun x : E2 => inner ℝ (x - a) (pvec θ)) :=
    (continuous_id.sub continuous_const).inner continuous_const
  exact (isClosed_Icc.preimage hc1).measurableSet.inter (isClosed_Icc.preimage hc2).measurableSet

lemma volume_tube (a : E2) (θ : ℝ) {δ : ℝ} (_hδ : 0 ≤ δ) :
    (volume : Measure E2) (tube a θ δ) = ENNReal.ofReal (2 * δ) := by
  rw [tube, volume_rot_box, Real.volume_Icc, Real.volume_Icc]
  rw [sub_zero, ENNReal.ofReal_one, one_mul]
  congr 1; ring

lemma volume_tube_inter_enlarged {a : E2} {θ δ : ℝ} (_hδ : 0 ≤ δ) {U E : Set E2}
    (hUE : ∀ τ ∈ Icc (0 : ℝ) 1, a + τ • uvec θ ∈ U →
      ∀ σ ∈ Icc (-δ) δ, a + τ • uvec θ + σ • pvec θ ∈ E) :
    ENNReal.ofReal (2 * δ) * volume {τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧ a + τ • uvec θ ∈ U} ≤
      (volume : Measure E2) (tube a θ δ ∩ E) := by
  set L : Set ℝ := {τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧ a + τ • uvec θ ∈ U}
  have hsub : {x : E2 | inner ℝ (x - a) (uvec θ) ∈ L ∧ inner ℝ (x - a) (pvec θ) ∈ Icc (-δ) δ} ⊆
      tube a θ δ ∩ E := by
    intro x ⟨hxL, hxσ⟩
    refine ⟨⟨hxL.1, hxσ⟩, ?_⟩
    have hx := rot2_decomp a x θ
    rw [hx]
    exact hUE _ hxL.1 hxL.2 _ hxσ
  calc ENNReal.ofReal (2 * δ) * volume L
      = volume L * volume (Icc (-δ) δ) := by
        rw [Real.volume_Icc, mul_comm]; congr 2; ring
    _ = volume {x : E2 | inner ℝ (x - a) (uvec θ) ∈ L ∧ inner ℝ (x - a) (pvec θ) ∈ Icc (-δ) δ} :=
        (volume_rot_box a θ L (Icc (-δ) δ)).symm
    _ ≤ volume (tube a θ δ ∩ E) := measure_mono hsub

/-- Two-tube intersection area bound via the 2×2 linear map `(⟨·, pvec θ₁⟩, ⟨·, pvec θ₂⟩)`. -/
lemma volume_tube_inter_le (a₁ a₂ : E2) (θ₁ θ₂ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsin : Real.sin (θ₂ - θ₁) ≠ 0) :
    (volume : Measure E2) (tube a₁ θ₁ δ ∩ tube a₂ θ₂ δ) ≤
      ENNReal.ofReal (4 * δ ^ 2 / |Real.sin (θ₂ - θ₁)|) := by
  let L : E2 →ₗ[ℝ] E2 :=
    { toFun := fun x => mk2 (inner ℝ x (pvec θ₁)) (inner ℝ x (pvec θ₂))
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [mk2, inner_add_left]
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp [mk2, inner_smul_left] }
  have hdet : LinearMap.det L = Real.sin (θ₂ - θ₁) := by
    let ob := EuclideanSpace.basisFun (Fin 2) ℝ
    let b := ob.toBasis
    rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix b b L 0 0 = -Real.sin θ₁ := by
      simp [LinearMap.toMatrix_apply, b, ob, L, inner_e2, pvec]
    have h01 : LinearMap.toMatrix b b L 0 1 = Real.cos θ₁ := by
      simp [LinearMap.toMatrix_apply, b, ob, L, inner_e2, pvec]
    have h10 : LinearMap.toMatrix b b L 1 0 = -Real.sin θ₂ := by
      simp [LinearMap.toMatrix_apply, b, ob, L, inner_e2, pvec]
    have h11 : LinearMap.toMatrix b b L 1 1 = Real.cos θ₂ := by
      simp [LinearMap.toMatrix_apply, b, ob, L, inner_e2, pvec]
    rw [h00, h01, h10, h11, Real.sin_sub]; ring
  have hdet_ne : LinearMap.det L ≠ 0 := hdet ▸ hsin
  set c₁ : ℝ := inner ℝ a₁ (pvec θ₁)
  set c₂ : ℝ := inner ℝ a₂ (pvec θ₂)
  set B : Set E2 := {y : E2 | y 0 ∈ Icc (c₁ - δ) (c₁ + δ) ∧ y 1 ∈ Icc (c₂ - δ) (c₂ + δ)}
  have hsub : tube a₁ θ₁ δ ∩ tube a₂ θ₂ δ ⊆ L ⁻¹' B := by
    intro x ⟨hx1, hx2⟩
    have h1 : inner ℝ x (pvec θ₁) - c₁ ∈ Icc (-δ) δ := by
      simpa [c₁, inner_sub_left] using hx1.2
    have h2 : inner ℝ x (pvec θ₂) - c₂ ∈ Icc (-δ) δ := by
      simpa [c₂, inner_sub_left] using hx2.2
    change inner ℝ x (pvec θ₁) ∈ Icc (c₁ - δ) (c₁ + δ) ∧
      inner ℝ x (pvec θ₂) ∈ Icc (c₂ - δ) (c₂ + δ)
    refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  calc (volume : Measure E2) (tube a₁ θ₁ δ ∩ tube a₂ θ₂ δ)
      ≤ volume (L ⁻¹' B) := measure_mono hsub
    _ = ENNReal.ofReal |(LinearMap.det L)⁻¹| * volume B :=
        Measure.addHaar_preimage_linearMap volume hdet_ne B
    _ = ENNReal.ofReal (|Real.sin (θ₂ - θ₁)|⁻¹) * (ENNReal.ofReal (2 * δ) * ENNReal.ofReal (2 * δ)) := by
        rw [hdet, abs_inv, volume_box, Real.volume_Icc, Real.volume_Icc]
        congr 2 <;> congr 1 <;> ring
    _ = ENNReal.ofReal (4 * δ ^ 2 / |Real.sin (θ₂ - θ₁)|) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp; ring

-- Elementary harmonic, telescoping, exponential-growth, and Cauchy-Schwarz helpers

lemma sum_inv_two_pow_le (k : ℕ) :
    ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ k), (1 : ℝ) / (d : ℝ) ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (k + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ k) ∪ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc]
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ k)) (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]; intro d hd1 hd2
      simp only [Finset.mem_Icc] at hd1 hd2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (d : ℝ) ≤ 1 := by
      have hle : ∀ d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)),
          (1 : ℝ) / (d : ℝ) ≤ (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := fun d hd => by
        simp only [Finset.mem_Icc] at hd
        have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
        have hge : ((2 ^ k : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ^ k ≤ d)
        exact one_div_le_one_div_of_le hpos hge
      refine (Finset.sum_le_sum hle).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : 2 ^ (k + 1) + 1 - (2 ^ k + 1) = 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      rw [hcard]
      have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
      rw [mul_one_div_cancel hne]
    push_cast; linarith

lemma tsum_inv_mul_succ_le (k₀ : ℕ) (hk₀ : 2 ≤ k₀) :
    (∑' k : ℕ, if k₀ ≤ k then ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1))) else 0) ≤
      ENNReal.ofReal (1 / 2) := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  have hle : ∀ k : ℕ, (if k₀ ≤ k then ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1))) else 0) ≤
      if 2 ≤ k then ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1))) else 0 := fun k => by
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact bot_le
    · exact le_rfl
  refine (Finset.sum_le_sum fun k _ => hle k).trans ?_
  have hr : ∀ n : ℕ, (∑ k ∈ Finset.range n,
      if 2 ≤ k then (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0) ≤ 1 / 2 := by
    intro n
    have htele : ∀ m : ℕ, (∑ k ∈ Finset.Ico 2 (m + 2),
        (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) = 1 / 2 - 1 / ((m : ℝ) + 2) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show m + 1 + 2 = (m + 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ihm]
        have h1 : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
        have h2 : ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 := by push_cast; ring
        rw [h1, h2]
        have hp1 : (m : ℝ) + 2 ≠ 0 := by positivity
        have hp2 : (m : ℝ) + 3 ≠ 0 := by positivity
        field_simp [hp1, hp2]; ring
    by_cases hn : n ≤ 2
    · have h0 : ∀ k ∈ Finset.range n,
          (if 2 ≤ k then (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0) = 0 := fun k hk => by
        rw [Finset.mem_range] at hk; rw [if_neg (by omega)]
      rw [Finset.sum_eq_zero h0]; norm_num
    · push Not at hn
      have heq : (∑ k ∈ Finset.range n,
            if 2 ≤ k then (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0) =
          ∑ k ∈ Finset.Ico 2 n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
        rw [← Finset.sum_filter]
        congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [heq, show n = (n - 2) + 2 by omega, htele (n - 2)]
      have : (0 : ℝ) ≤ 1 / (((n - 2 : ℕ) : ℝ) + 2) := by positivity
      linarith
  have hof : (∑ k ∈ Finset.range N,
      if 2 ≤ k then ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1))) else 0) =
      ENNReal.ofReal (∑ k ∈ Finset.range N,
        if 2 ≤ k then (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by split_ifs <;> positivity)]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hof]
  exact ENNReal.ofReal_le_ofReal (hr N)

lemma exists_k0_poly_le_two_pow {α : ℝ} (hα : 0 < α) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ((k : ℝ) + 2) ^ 9 ≤ (2 : ℝ) ^ (α * (k : ℝ)) := by
  set c : ℝ := α * Real.log 2
  have hc : 0 < c := mul_pos hα (Real.log_pos (by norm_num))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 ^ 9 * (10 / c) ^ 10)
  refine ⟨max N 2, le_max_right _ _, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hkN : N ≤ k := le_trans (le_max_left _ _) hk
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hkNr : 2 ^ 9 * (10 / c) ^ 10 < (k : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hkN)
  have hpow_eq : (2 : ℝ) ^ (α * (k : ℝ)) = Real.exp (c * (k : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; simp only [c]; ring
  rw [hpow_eq]
  have hexp_ge : (c * (k : ℝ) / 10) ^ 10 ≤ Real.exp (c * (k : ℝ)) := by
    have h1 : c * (k : ℝ) / 10 ≤ Real.exp (c * (k : ℝ) / 10) := by
      linarith [Real.add_one_le_exp (c * (k : ℝ) / 10)]
    calc (c * (k : ℝ) / 10) ^ 10
        ≤ (Real.exp (c * (k : ℝ) / 10)) ^ 10 := pow_le_pow_left₀ (by positivity) h1 10
      _ = Real.exp (c * (k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hk2_le : (k : ℝ) + 2 ≤ 2 * (k : ℝ) := by linarith
  have h9 : ((k : ℝ) + 2) ^ 9 ≤ 2 ^ 9 * (k : ℝ) ^ 9 := by
    calc ((k : ℝ) + 2) ^ 9 ≤ (2 * (k : ℝ)) ^ 9 := pow_le_pow_left₀ (by positivity) hk2_le 9
      _ = 2 ^ 9 * (k : ℝ) ^ 9 := by ring
  have h10 : 2 ^ 9 * (k : ℝ) ^ 9 ≤ (c * (k : ℝ) / 10) ^ 10 := by
    have hpos : (0 : ℝ) < (c / 10) ^ 10 := by positivity
    have hmul : 2 ^ 9 ≤ (c / 10) ^ 10 * (k : ℝ) := by
      have hinv : (c / 10) ^ 10 * (10 / c) ^ 10 = 1 := by
        rw [← mul_pow]; field_simp [hc.ne']
      have hlt := mul_lt_mul_of_pos_left hkNr hpos
      calc 2 ^ 9 = (c / 10) ^ 10 * (2 ^ 9 * (10 / c) ^ 10) := by
            calc 2 ^ 9 = 2 ^ 9 * 1 := by ring
              _ = 2 ^ 9 * ((c / 10) ^ 10 * (10 / c) ^ 10) := by rw [hinv]
              _ = (c / 10) ^ 10 * (2 ^ 9 * (10 / c) ^ 10) := by ring
        _ ≤ (c / 10) ^ 10 * (k : ℝ) := hlt.le
    calc 2 ^ 9 * (k : ℝ) ^ 9
        ≤ ((c / 10) ^ 10 * (k : ℝ)) * (k : ℝ) ^ 9 :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (c * (k : ℝ) / 10) ^ 10 := by ring
  exact h9.trans (h10.trans hexp_ge)

/-- Finite indicator Cauchy-Schwarz inequality on a finite-measure set `E` via quadratic discriminant. -/
lemma tube_cauchy_schwarz {ι : Type*} (S : Finset ι) (T : ι → Set E2)
    (hTm : ∀ i ∈ S, MeasurableSet (T i)) (hTf : ∀ i ∈ S, volume (T i) < ∞)
    {E : Set E2} (hEm : MeasurableSet E) (hEf : volume E < ∞) :
    (∑ i ∈ S, (volume (T i ∩ E)).toReal) ^ 2 ≤
      (volume E).toReal * ∑ i ∈ S, ∑ j ∈ S, (volume (T i ∩ T j)).toReal := by
  let F : E2 → ℝ := fun x => ∑ i ∈ S, (T i).indicator (fun _ => (1 : ℝ)) x
  have hind_int : ∀ i ∈ S, Integrable ((T i).indicator (fun _ => (1 : ℝ))) volume := fun i hi =>
    (integrableOn_const (hs := (hTf i hi).ne)).integrable_indicator (hTm i hi)
  have hind_prod_int : ∀ i ∈ S, ∀ j ∈ S,
      Integrable (fun x : E2 => (T i).indicator (fun _ => (1 : ℝ)) x *
        (T j).indicator (fun _ => (1 : ℝ)) x) volume := fun i hi j hj => by
    have heq : (fun x : E2 => (T i).indicator (fun _ => (1 : ℝ)) x *
        (T j).indicator (fun _ => (1 : ℝ)) x) = (T i ∩ T j).indicator (fun _ => (1 : ℝ)) := by
      ext x; by_cases h1 : x ∈ T i <;> by_cases h2 : x ∈ T j <;> simp [h1, h2]
    rw [heq]
    exact (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono inter_subset_left) (hTf i hi)).ne)).integrable_indicator
      ((hTm i hi).inter (hTm j hj))
  have hF_int : Integrable F volume := integrable_finsetSum S hind_int
  have hFsq_eq : (fun x : E2 => (F x) ^ 2) =
      fun x => ∑ i ∈ S, ∑ j ∈ S, (T i).indicator (fun _ => (1 : ℝ)) x *
        (T j).indicator (fun _ => (1 : ℝ)) x := by
    ext x; simp only [F, sq, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
  have hFsq_int : Integrable (fun x : E2 => (F x) ^ 2) volume := by
    rw [hFsq_eq]
    exact integrable_finsetSum S fun i hi => integrable_finsetSum S fun j hj => hind_prod_int i hi j hj
  set a : ℝ := (volume E).toReal
  set b : ℝ := ∫ x in E, F x
  set c : ℝ := ∫ x in E, (F x) ^ 2
  have hb_eq : b = ∑ i ∈ S, (volume (T i ∩ E)).toReal := by
    simp only [b, F]
    rw [integral_finsetSum S fun i hi => (hind_int i hi).integrableOn]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← integral_indicator hEm]
    have heq : E.indicator ((T i).indicator (fun _ => (1 : ℝ))) =
        (T i ∩ E).indicator (fun _ => (1 : ℝ)) := by
      ext x; by_cases h1 : x ∈ T i <;> by_cases h2 : x ∈ E <;> simp [h1, h2]
    rw [heq, integral_indicator_const _ ((hTm i hi).inter hEm), smul_eq_mul, mul_one,
      Measure.real_def]
  have hc_le : c ≤ ∑ i ∈ S, ∑ j ∈ S, (volume (T i ∩ T j)).toReal := by
    have h1 : c ≤ ∫ x : E2, (F x) ^ 2 := by
      rw [show c = ∫ x : E2, E.indicator (fun y => (F y) ^ 2) x from (integral_indicator hEm).symm]
      refine integral_mono (hFsq_int.integrableOn.integrable_indicator hEm) hFsq_int fun x => ?_
      by_cases hx : x ∈ E <;> simp [hx, sq_nonneg]
    refine h1.trans (le_of_eq ?_)
    rw [hFsq_eq, integral_finsetSum S fun i hi => integrable_finsetSum S fun j hj => hind_prod_int i hi j hj]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum S fun j hj => hind_prod_int i hi j hj]
    refine Finset.sum_congr rfl fun j hj => ?_
    have heq : (fun x : E2 => (T i).indicator (fun _ => (1 : ℝ)) x *
        (T j).indicator (fun _ => (1 : ℝ)) x) = (T i ∩ T j).indicator (fun _ => (1 : ℝ)) := by
      ext x; by_cases h1 : x ∈ T i <;> by_cases h2 : x ∈ T j <;> simp [h1, h2]
    rw [heq, integral_indicator_const _ ((hTm i hi).inter (hTm j hj)), smul_eq_mul, mul_one,
      Measure.real_def]
  have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
  have hcs : b ^ 2 ≤ a * c := by
    by_cases ha0 : a = 0
    · have hE0 : volume E = 0 := (ENNReal.toReal_eq_zero_iff (volume E)).mp ha0 |>.resolve_right hEf.ne
      have hb0 : b = 0 := by
        rw [hb_eq]; refine Finset.sum_eq_zero fun i _ => ?_
        have h0 : volume (T i ∩ E) = 0 := le_antisymm ((measure_mono inter_subset_right).trans hE0.le) bot_le
        simp [h0]
      simp [ha0, hb0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      let t : ℝ := b / a
      have hquad : 0 ≤ ∫ x in E, (F x - t) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hexp : ∀ x : E2, (F x - t) ^ 2 = (F x) ^ 2 - (2 * t) * F x + t ^ 2 := fun x => by ring
      have h1 : IntegrableOn (fun x : E2 => (F x) ^ 2) E volume := hFsq_int.integrableOn
      have h2 : IntegrableOn (fun x : E2 => (2 * t) * F x) E volume := hF_int.integrableOn.const_mul _
      have h12 : IntegrableOn (fun x : E2 => (F x) ^ 2 - (2 * t) * F x) E volume := h1.sub h2
      have h3 : IntegrableOn (fun _ : E2 => t ^ 2) E volume := integrableOn_const (hs := hEf.ne)
      simp_rw [hexp] at hquad
      rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
        setIntegral_const, smul_eq_mul, Measure.real_def] at hquad
      change 0 ≤ c - 2 * t * b + a * t ^ 2 at hquad
      have hsimp : c - 2 * t * b + a * t ^ 2 = c - b ^ 2 / a := by
        simp only [t]; field_simp [ha_pos.ne']; ring
      rw [hsimp] at hquad
      have hdiv : b ^ 2 / a ≤ c := by linarith
      linarith [(div_le_iff₀ ha_pos).mp hdiv]
  rw [← hb_eq]
  exact hcs.trans (mul_le_mul_of_nonneg_left hc_le ha_nn)

-- Dyadic scale binning and main Davies theorem

lemma exists_dyadic_scale {r : ℝ} {k₀ : ℕ} (hr0 : 0 < r) (hr1 : r ≤ (2 : ℝ)⁻¹ ^ k₀) :
    ∃ k : ℕ, k₀ ≤ k ∧ (2 : ℝ)⁻¹ ^ (k + 1) < r ∧ r ≤ (2 : ℝ)⁻¹ ^ k := by
  have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m < r :=
    exists_pow_lt_of_lt_one hr0 (by norm_num : (2 : ℝ)⁻¹ < 1)
  classical
  let m := Nat.find hex
  have hm_lt : (2 : ℝ)⁻¹ ^ m < r := Nat.find_spec hex
  have hm_gt : k₀ < m := by
    by_contra hle
    push Not at hle
    have hpow : (2 : ℝ)⁻¹ ^ k₀ ≤ (2 : ℝ)⁻¹ ^ m :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hle
    linarith
  refine ⟨m - 1, by omega, ?_, ?_⟩
  · rwa [show m - 1 + 1 = m by omega]
  · have hnot : ¬ (2 : ℝ)⁻¹ ^ (m - 1) < r := Nat.find_min hex (by omega)
    exact le_of_not_gt hnot

set_option maxHeartbeats 800000 in
lemma hausdorffMeasure_ne_zero_of_isKakeya {S : Set E2} (hS : Kakeya.IsKakeya S)
    {s : ℝ≥0} (hs0 : 0 < (s : ℝ)) (hs2 : (s : ℝ) < 2) :
    μH[(s : ℝ)] S ≠ 0 := by
  classical
  intro hzero
  obtain ⟨k₀, hk₀_ge2, hk₀_bound⟩ := exists_k0_poly_le_two_pow (α := 2 - (s : ℝ)) (by linarith)
  set r₀ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k₀)
  have hr₀_pos : 0 < r₀ := ENNReal.ofReal_pos.mpr (by positivity)
  set ε : ℝ := (2 : ℝ) ^ (-(s : ℝ)) / 1000
  have hε_pos : 0 < ε := by positivity
  -- Extract a cover of S with diameters ≤ 2^{-k₀} and s-sum < ε
  have hinf_zero :
      (⨅ (t : ℕ → Set E2) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r₀),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s : ℝ)) = 0 := by
    rw [Measure.hausdorffMeasure_apply] at hzero
    exact le_antisymm ((le_iSup₂ (f := fun r (_ : 0 < r) =>
      ⨅ (t : ℕ → Set E2) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s : ℝ)) r₀ hr₀_pos).trans hzero.le) bot_le
  have hlt : (⨅ (t : ℕ → Set E2) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r₀),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s : ℝ)) < ENNReal.ofReal ε := by
    rw [hinf_zero]; exact ENNReal.ofReal_pos.mpr hε_pos
  simp only [iInf_lt_iff] at hlt
  obtain ⟨t, hSt, hdiam_le, hsum_lt⟩ := hlt
  -- Diameter in ℝ and dyadic scale assignment for positive-diameter pieces
  let d : ℕ → ℝ := fun n => (ediam (t n)).toReal
  have hd_fin : ∀ n, ediam (t n) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam_le n)
  have hd_le : ∀ n, d n ≤ (2 : ℝ)⁻¹ ^ k₀ := fun n => by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdiam_le n)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hscale_ex : ∀ n, 0 < d n → ∃ k : ℕ, k₀ ≤ k ∧ (2 : ℝ)⁻¹ ^ (k + 1) < d n ∧ d n ≤ (2 : ℝ)⁻¹ ^ k :=
    fun n hpos => exists_dyadic_scale hpos (hd_le n)
  let scale : ℕ → ℕ := fun n => if h : 0 < d n then (hscale_ex n h).choose else 0
  have hscale_spec : ∀ n, 0 < d n →
      k₀ ≤ scale n ∧ (2 : ℝ)⁻¹ ^ (scale n + 1) < d n ∧ d n ≤ (2 : ℝ)⁻¹ ^ (scale n) := by
    intro n hpos; simp only [scale, dif_pos hpos]; exact (hscale_ex n hpos).choose_spec
  -- Choose a representative point x_n ∈ t n whenever (t n).Nonempty
  let xrep : ℕ → E2 := fun n => if h : (t n).Nonempty then h.choose else 0
  have hsub_ball : ∀ n, (t n).Nonempty → t n ⊆ closedBall (xrep n) (d n) := by
    intro n hne y hy
    rw [mem_closedBall]
    have hx : xrep n ∈ t n := by simp only [xrep, dif_pos hne]; exact hne.choose_spec
    have h1 : edist y (xrep n) ≤ ediam (t n) := Metric.edist_le_ediam_of_mem hy hx
    have h2 := ENNReal.toReal_mono (hd_fin n) h1
    rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at h2
  -- Dyadic bins I k are finite
  let I : ℕ → Set ℕ := fun k => {n : ℕ | (t n).Nonempty ∧ 0 < d n ∧ scale n = k}
  have hI_fin : ∀ k : ℕ, (I k).Finite := by
    intro k
    by_contra hinf
    set c : ℝ := ((2 : ℝ)⁻¹ ^ (k + 1)) ^ (s : ℝ)
    have hc_pos : 0 < c := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (ε / c)
    obtain ⟨F, hFI, hFcard⟩ := (Set.Infinite.exists_subset_card_eq hinf N)
    have hterm_ge : ∀ n ∈ F, ENNReal.ofReal c ≤ ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s : ℝ) := by
      intro n hn
      have ⟨hne, hdpos, hsc⟩ := hFI hn
      rw [ciSup_pos hne]
      have hgt : (2 : ℝ)⁻¹ ^ (k + 1) < d n := hsc ▸ (hscale_spec n hdpos).2.1
      have hof : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) ≤ ediam (t n) := by
        rw [← ENNReal.ofReal_toReal (hd_fin n)]
        exact ENNReal.ofReal_le_ofReal hgt.le
      calc ENNReal.ofReal c
          = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) ^ (s : ℝ) :=
            (ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le).symm
        _ ≤ ediam (t n) ^ (s : ℝ) := ENNReal.rpow_le_rpow hof hs0.le
    have hsum_ge : ENNReal.ofReal ((N : ℝ) * c) ≤
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s : ℝ) := by
      calc ENNReal.ofReal ((N : ℝ) * c)
          = ∑ _n ∈ F, ENNReal.ofReal c := by
            rw [Finset.sum_const, hFcard, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
        _ ≤ ∑ n ∈ F, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s : ℝ) := Finset.sum_le_sum hterm_ge
        _ ≤ ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s : ℝ) := ENNReal.sum_le_tsum F
    have hlt_nc : ENNReal.ofReal ε < ENNReal.ofReal ((N : ℝ) * c) := by
      have hlt_r : ε < (N : ℝ) * c := (div_lt_iff₀ hc_pos).mp hN
      exact (ENNReal.ofReal_lt_ofReal_iff (hε_pos.trans hlt_r)).mpr hlt_r
    exact not_lt_of_ge hsum_ge (hsum_lt.trans hlt_nc)
  let Ifin : ℕ → Finset ℕ := fun k => (hI_fin k).toFinset
  let U : ℕ → Set E2 := fun k => ⋃ n ∈ Ifin k, closedBall (xrep n) (d n)
  -- For every angle θ ∈ [0, π/2], pick a Kakeya segment a θ + τ • uvec θ ⊆ S
  have ha_ex : ∀ θ : ℝ, ∃ a : E2, affineSegment ℝ a (a + uvec θ) ⊆ S :=
    fun θ => hS (uvec θ) (norm_uvec θ)
  let a : ℝ → E2 := fun θ => (ha_ex θ).choose
  have ha_sub : ∀ θ : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, a θ + τ • uvec θ ∈ S := by
    intro θ τ hτ
    apply (ha_ex θ).choose_spec
    refine ⟨τ, hτ, ?_⟩
    simp [AffineMap.lineMap_apply, a, add_comm]
  -- For every θ, some scale k ≥ k₀ covers ≥ 1/(k*(k+1)) of the segment
  have hθ_scale : ∀ θ : ℝ, ∃ k : ℕ, k₀ ≤ k ∧
      ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1))) ≤
        volume {τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧ a θ + τ • uvec θ ∈ U k} := by
    intro θ
    let Z : Set ℝ := {τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧
      ∃ n : ℕ, (t n).Nonempty ∧ ediam (t n) = 0 ∧ a θ + τ • uvec θ ∈ t n}
    have hZ_count : Z.Countable := by
      have hsub : Z ⊆ ⋃ n : ℕ, {τ : ℝ | (t n).Nonempty ∧ ediam (t n) = 0 ∧ a θ + τ • uvec θ ∈ t n} := by
        intro τ ⟨_, n, hne, h0, hmem⟩; exact mem_iUnion.mpr ⟨n, hne, h0, hmem⟩
      refine (Set.countable_iUnion fun n => ?_).mono hsub
      refine Set.Subsingleton.countable ?_
      intro τ₁ ⟨_, h0, h1⟩ τ₂ ⟨_, _, h2⟩
      have heq : a θ + τ₁ • uvec θ = a θ + τ₂ • uvec θ :=
        edist_le_zero.mp ((Metric.edist_le_ediam_of_mem h1 h2).trans h0.le)
      have hsm : τ₁ • uvec θ = τ₂ • uvec θ := add_left_cancel heq
      have hne0 : uvec θ ≠ 0 := by intro hz; have := norm_uvec θ; simp [hz] at this
      exact smul_left_injective ℝ hne0 hsm
    have hZ_zero : volume Z = 0 := hZ_count.measure_zero volume
    have hcov : Icc (0 : ℝ) 1 ⊆ Z ∪ ⋃ k : ℕ,
        if k₀ ≤ k then {τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧ a θ + τ • uvec θ ∈ U k} else ∅ := by
      intro τ hτ
      obtain ⟨n, htn⟩ := mem_iUnion.mp (hSt (ha_sub θ τ hτ))
      have hne : (t n).Nonempty := ⟨a θ + τ • uvec θ, htn⟩
      by_cases h0 : ediam (t n) = 0
      · exact Or.inl ⟨hτ, n, hne, h0, htn⟩
      · right
        have hdpos : 0 < d n := ENNReal.toReal_pos h0 (hd_fin n)
        have hsc := hscale_spec n hdpos
        refine mem_iUnion.mpr ⟨scale n, ?_⟩
        rw [if_pos hsc.1]
        refine ⟨hτ, mem_iUnion₂.mpr ⟨n, ?_, hsub_ball n hne htn⟩⟩
        rw [Set.Finite.mem_toFinset]
        exact ⟨hne, hdpos, rfl⟩
    have hsum_ge1 : (1 : ℝ≥0∞) ≤ ∑' k : ℕ,
        if k₀ ≤ k then volume {τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧ a θ + τ • uvec θ ∈ U k} else 0 := by
      calc (1 : ℝ≥0∞) = volume (Icc (0 : ℝ) 1) := by rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
        _ ≤ volume (Z ∪ ⋃ k : ℕ,
            if k₀ ≤ k then {τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧ a θ + τ • uvec θ ∈ U k} else ∅) :=
            measure_mono hcov
        _ ≤ volume Z + volume (⋃ k : ℕ,
            if k₀ ≤ k then {τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧ a θ + τ • uvec θ ∈ U k} else ∅) :=
            measure_union_le _ _
        _ ≤ 0 + ∑' k : ℕ, volume (if k₀ ≤ k then {τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧ a θ + τ • uvec θ ∈ U k} else ∅) := by
            rw [hZ_zero]; exact add_le_add le_rfl (measure_iUnion_le _)
        _ = ∑' k : ℕ, if k₀ ≤ k then volume {τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧ a θ + τ • uvec θ ∈ U k} else 0 := by
            rw [zero_add]; congr 1; ext k; split_ifs <;> simp
    by_contra hno
    push Not at hno
    have hle_t : ∀ k : ℕ,
        (if k₀ ≤ k then volume {τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧ a θ + τ • uvec θ ∈ U k} else 0) ≤
        (if k₀ ≤ k then ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1))) else 0) := fun k => by
      split_ifs with hk
      · exact (hno k hk).le
      · exact le_rfl
    have h12 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) :=
      hsum_ge1.trans ((ENNReal.tsum_le_tsum hle_t).trans (tsum_inv_mul_succ_le k₀ hk₀_ge2))
    rw [← ENNReal.ofReal_one] at h12
    have hnum := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp h12
    norm_num at hnum
  -- Pigeonhole over scales k ≥ k₀ using outer-measure subadditivity on [0, π/2]
  let A : ℕ → Set ℝ := fun k =>
    {θ ∈ Icc (0 : ℝ) (Real.pi / 2) | k₀ ≤ k ∧
      ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1))) ≤
        volume {τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧ a θ + τ • uvec θ ∈ U k}}
  have hA_cov : Icc (0 : ℝ) (Real.pi / 2) ⊆ ⋃ k : ℕ, if k₀ ≤ k then A k else ∅ := by
    intro θ hθ
    obtain ⟨k, hk, hvol⟩ := hθ_scale θ
    refine mem_iUnion.mpr ⟨k, ?_⟩
    rw [if_pos hk]
    exact ⟨hθ, hk, hvol⟩
  have hk_ex : ∃ k : ℕ, k₀ ≤ k ∧ ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1))) ≤ volume (A k) := by
    by_contra hno
    push Not at hno
    have hle : ENNReal.ofReal (Real.pi / 2) ≤ ENNReal.ofReal (1 / 2) := by
      calc ENNReal.ofReal (Real.pi / 2)
          = volume (Icc (0 : ℝ) (Real.pi / 2)) := by rw [Real.volume_Icc, sub_zero]
        _ ≤ volume (⋃ k : ℕ, if k₀ ≤ k then A k else ∅) := measure_mono hA_cov
        _ ≤ ∑' k : ℕ, volume (if k₀ ≤ k then A k else ∅) := measure_iUnion_le _
        _ ≤ ∑' k : ℕ, if k₀ ≤ k then ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1))) else 0 := by
            refine ENNReal.tsum_le_tsum fun k => ?_
            split_ifs with hk
            · exact (hno k hk).le
            · simp
        _ ≤ ENNReal.ofReal (1 / 2) := tsum_inv_mul_succ_le k₀ hk₀_ge2
    have hnum := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hle
    linarith [Real.pi_gt_three]
  obtain ⟨k, hk_ge, hAk_vol⟩ := hk_ex
  have hk_ge2 : 2 ≤ k := le_trans hk₀_ge2 hk_ge
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set δ : ℝ := (2 : ℝ)⁻¹ ^ k
  have hδ_pos : 0 < δ := by positivity
  -- Partition [0, π/2] into M₀ = 2^(k+1) intervals of width δ (total length 2 > π/2)
  set M₀ : ℕ := 2 ^ (k + 1)
  have hM0_δ : (M₀ : ℝ) * δ = 2 := by
    simp only [M₀, δ, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_succ, inv_pow, mul_comm _ (2 : ℝ), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  let J : ℕ → Set ℝ := fun m => Icc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ)
  let Good : Finset ℕ := (Finset.range M₀).filter fun m => (A k ∩ J m).Nonempty
  have hAk_sub : A k ⊆ ⋃ m ∈ Good, J m := by
    intro θ hθ
    have hθ0 : 0 ≤ θ := hθ.1.1
    have hθ1 : θ ≤ Real.pi / 2 := hθ.1.2
    have hθ2 : θ < 2 := by linarith [Real.pi_lt_four]
    let m : ℕ := Nat.floor (θ / δ)
    have hm_le : (m : ℝ) ≤ θ / δ := Nat.floor_le (by positivity)
    have hm_lt : θ / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one (θ / δ)
    have hm_range : m < M₀ := by
      have hdiv : θ / δ < (M₀ : ℝ) := by
        rw [div_lt_iff₀ hδ_pos]; linarith [hM0_δ]
      exact_mod_cast lt_of_le_of_lt hm_le hdiv
    have hθJ : θ ∈ J m := by
      refine ⟨(le_div_iff₀ hδ_pos).mp hm_le, ((div_lt_iff₀ hδ_pos).mp hm_lt).le⟩
    refine mem_iUnion₂.mpr ⟨m, ?_, hθJ⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_range, ⟨θ, hθ, hθJ⟩⟩
  have hGood_card : 1 / (δ * (k : ℝ) * ((k : ℝ) + 1)) ≤ (Good.card : ℝ) := by
    have hvol_le : ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1))) ≤
        ENNReal.ofReal ((Good.card : ℝ) * δ) := by
      calc ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1)))
          ≤ volume (A k) := hAk_vol
        _ ≤ volume (⋃ m ∈ Good, J m) := measure_mono hAk_sub
        _ ≤ ∑ m ∈ Good, volume (J m) := measure_biUnion_finset_le _ _
        _ = ∑ _m ∈ Good, ENNReal.ofReal δ := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Real.volume_Icc]; congr 1; ring
        _ = ENNReal.ofReal ((Good.card : ℝ) * δ) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
    have hr := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le)).mp hvol_le
    rw [div_le_iff₀ (by positivity)]
    have hmul : 1 / ((k : ℝ) * ((k : ℝ) + 1)) * (δ * (k : ℝ) * ((k : ℝ) + 1)) = δ := by
      field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
    have h1 := mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1))
    have h2 : 1 / ((k : ℝ) * ((k : ℝ) + 1)) * ((k : ℝ) * ((k : ℝ) + 1)) = 1 := by
      field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
    rw [h2] at h1
    linarith
  -- Split Good by parity to get a well-separated subset Sdir
  let GoodE : Finset ℕ := Good.filter fun m => m % 2 = 0
  let GoodO : Finset ℕ := Good.filter fun m => m % 2 ≠ 0
  have hEO_card : GoodE.card + GoodO.card = Good.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext m; simp only [GoodE, GoodO, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro m h1 h2
      simp only [GoodE, GoodO, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  let Sdir : Finset ℕ := if GoodO.card ≤ GoodE.card then GoodE else GoodO
  have hSdir_sub : Sdir ⊆ Good := by
    dsimp only [Sdir]; split_ifs <;> exact Finset.filter_subset _ _
  have hSdir_parity : ∀ m₁ ∈ Sdir, ∀ m₂ ∈ Sdir, m₁ ≠ m₂ → 2 ≤ Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) := by
    intro m₁ hm1 m₂ hm2 hne
    dsimp only [Sdir] at hm1 hm2
    split_ifs at hm1 hm2
    · have p1 := (Finset.mem_filter.mp hm1).2
      have p2 := (Finset.mem_filter.mp hm2).2
      omega
    · have p1 := (Finset.mem_filter.mp hm1).2
      have p2 := (Finset.mem_filter.mp hm2).2
      omega
  have hSdir_card_ge : 1 / (2 * δ * (k : ℝ) * ((k : ℝ) + 1)) ≤ (Sdir.card : ℝ) := by
    have h2 : Good.card ≤ 2 * Sdir.card := by
      dsimp only [Sdir]; split_ifs <;> omega
    have h2r : (Good.card : ℝ) ≤ 2 * (Sdir.card : ℝ) := by exact_mod_cast h2
    have h1 : 1 / (δ * (k : ℝ) * ((k : ℝ) + 1)) ≤ 2 * (Sdir.card : ℝ) := hGood_card.trans h2r
    rw [div_le_iff₀ (by positivity)]
    have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < δ * (k : ℝ) * ((k : ℝ) + 1))).mp h1
    linarith
  have hSdir_card_le : (Sdir.card : ℝ) ≤ (M₀ : ℝ) := by
    have h1 : Sdir.card ≤ M₀ := by
      calc Sdir.card ≤ Good.card := Finset.card_le_card hSdir_sub
        _ ≤ (Finset.range M₀).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = M₀ := Finset.card_range M₀
    exact_mod_cast h1
  -- Pick one angle θ m ∈ A k ∩ J m for each m ∈ Sdir
  let θ : ℕ → ℝ := fun m => if h : (A k ∩ J m).Nonempty then h.choose else 0
  have hθ_mem : ∀ m ∈ Sdir, θ m ∈ A k ∧ θ m ∈ J m := fun m hm => by
    have hne : (A k ∩ J m).Nonempty := (Finset.mem_filter.mp (hSdir_sub hm)).2
    simp only [θ, dif_pos hne]
    exact hne.choose_spec
  -- Define enlarged ball union E_k and tubes T m
  let Ek : Set E2 := ⋃ n ∈ Ifin k, closedBall (xrep n) (2 * δ)
  have hEk_meas : MeasurableSet Ek :=
    Finset.measurableSet_biUnion (Ifin k) fun _ _ => isClosed_closedBall.measurableSet
  have hEk_vol_le : volume Ek ≤ ENNReal.ofReal (16 * δ ^ 2 * ((Ifin k).card : ℝ)) := by
    calc volume Ek
        ≤ ∑ n ∈ Ifin k, volume (closedBall (xrep n) (2 * δ)) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _n ∈ Ifin k, ENNReal.ofReal (4 * (2 * δ) ^ 2) :=
          Finset.sum_le_sum fun n _ => volume_closedBall_le (xrep n) (by linarith [hδ_pos])
      _ = ENNReal.ofReal (16 * δ ^ 2 * ((Ifin k).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast ((Ifin k).card),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
  have hEk_fin : volume Ek < ∞ := lt_of_le_of_lt hEk_vol_le ENNReal.ofReal_lt_top
  let T : ℕ → Set E2 := fun m => tube (a (θ m)) (θ m) δ
  -- Lower bound on ∑_{m ∈ Sdir} vol(T m ∩ Ek)
  have hT_inter_Ek : ∀ m ∈ Sdir,
      2 * δ / ((k : ℝ) * ((k : ℝ) + 1)) ≤ (volume (T m ∩ Ek)).toReal := fun m hm => by
    have hUE : ∀ τ ∈ Icc (0 : ℝ) 1, a (θ m) + τ • uvec (θ m) ∈ U k →
        ∀ σ ∈ Icc (-δ) δ, a (θ m) + τ • uvec (θ m) + σ • pvec (θ m) ∈ Ek := by
      intro τ _ hτU σ hσ
      obtain ⟨n, hnI, hnb⟩ := mem_iUnion₂.mp hτU
      refine mem_iUnion₂.mpr ⟨n, hnI, ?_⟩
      rw [mem_closedBall, dist_eq_norm] at hnb ⊢
      have hd_le_δ : d n ≤ δ := by
        have ⟨_, hdpos, hsc⟩ := (Set.Finite.mem_toFinset (hI_fin k)).mp hnI
        have h := (hscale_spec n hdpos).2.2
        rwa [hsc] at h
      have hσ_abs : |σ| ≤ δ := abs_le.mpr hσ
      calc ‖a (θ m) + τ • uvec (θ m) + σ • pvec (θ m) - xrep n‖
          = ‖(a (θ m) + τ • uvec (θ m) - xrep n) + σ • pvec (θ m)‖ := by congr 1; abel
        _ ≤ ‖a (θ m) + τ • uvec (θ m) - xrep n‖ + ‖σ • pvec (θ m)‖ := norm_add_le _ _
        _ ≤ d n + |σ| * ‖pvec (θ m)‖ := by rw [norm_smul, Real.norm_eq_abs]; linarith
        _ = d n + |σ| := by rw [norm_pvec, mul_one]
        _ ≤ 2 * δ := by linarith
    have hvol_ge : ENNReal.ofReal (2 * δ / ((k : ℝ) * ((k : ℝ) + 1))) ≤ volume (T m ∩ Ek) := by
      have hA := (hθ_mem m hm).1.2.2
      calc ENNReal.ofReal (2 * δ / ((k : ℝ) * ((k : ℝ) + 1)))
          = ENNReal.ofReal (2 * δ) * ENNReal.ofReal (1 / ((k : ℝ) * ((k : ℝ) + 1))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (2 * δ) * volume {τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧ a (θ m) + τ • uvec (θ m) ∈ U k} :=
            mul_le_mul' le_rfl hA
        _ ≤ volume (T m ∩ Ek) := volume_tube_inter_enlarged hδ_pos.le hUE
    have hfin : volume (T m ∩ Ek) ≠ ∞ :=
      ne_top_of_le_ne_top hEk_fin.ne (measure_mono inter_subset_right)
    have hto := ENNReal.toReal_mono hfin hvol_ge
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  have hsum_Ek_ge : 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) ≤
      ∑ m ∈ Sdir, (volume (T m ∩ Ek)).toReal := by
    calc 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2)
        = (1 / (2 * δ * (k : ℝ) * ((k : ℝ) + 1))) * (2 * δ / ((k : ℝ) * ((k : ℝ) + 1))) := by
          field_simp [hδ_pos.ne', hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
      _ ≤ (Sdir.card : ℝ) * (2 * δ / ((k : ℝ) * ((k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hSdir_card_ge (by positivity)
      _ = ∑ _m ∈ Sdir, (2 * δ / ((k : ℝ) * ((k : ℝ) + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Sdir, (volume (T m ∩ Ek)).toReal := Finset.sum_le_sum hT_inter_Ek
  -- Upper bound on pairwise tube overlaps
  have hpair_le : ∀ m₁ ∈ Sdir, ∀ m₂ ∈ Sdir, m₁ ≠ m₂ →
      (volume (T m₁ ∩ T m₂)).toReal ≤
        4 * Real.pi * δ / (Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) : ℝ) := by
    intro m₁ hm1 m₂ hm2 hne
    set dnat : ℕ := Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ))
    have hd_ge2 : 2 ≤ dnat := hSdir_parity m₁ hm1 m₂ hm2 hne
    have hd_pos : (0 : ℝ) < (dnat : ℝ) := by exact_mod_cast (by omega : 0 < dnat)
    have hJ1 := (hθ_mem m₁ hm1).2
    have hJ2 := (hθ_mem m₂ hm2).2
    have hA1 := (hθ_mem m₁ hm1).1.1
    have hA2 := (hθ_mem m₂ hm2).1.1
    have hdiff_le : |θ m₂ - θ m₁| ≤ Real.pi / 2 := by
      rw [abs_le]; constructor <;> linarith [hA1.1, hA1.2, hA2.1, hA2.2]
    have hdiff_ge : ((dnat : ℝ) / 2) * δ ≤ |θ m₂ - θ m₁| := by
      have hd_cast : (dnat : ℝ) = |(m₁ : ℝ) - (m₂ : ℝ)| := by
        have h1 : (dnat : ℤ) = |(m₁ : ℤ) - (m₂ : ℤ)| := Int.natCast_natAbs _
        have h2 : ((dnat : ℤ) : ℝ) = ((|(m₁ : ℤ) - (m₂ : ℤ)| : ℤ) : ℝ) := congrArg Int.cast h1
        simpa [Int.cast_abs] using h2
      have hge1 : ((dnat : ℝ) - 1) * δ ≤ |θ m₂ - θ m₁| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hm_lt : (m₁ : ℝ) < (m₂ : ℝ) := by exact_mod_cast hlt
          have h1 : ((m₂ : ℝ) - ((m₁ : ℝ) + 1)) * δ ≤ θ m₂ - θ m₁ := by
            linarith [hJ1.2, hJ2.1]
          have h2 : (dnat : ℝ) = (m₂ : ℝ) - (m₁ : ℝ) := by
            rw [hd_cast, abs_of_neg (sub_neg.mpr hm_lt)]; ring
          have h3 : 0 ≤ θ m₂ - θ m₁ := by
            have hm1 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast (by omega : m₁ + 1 ≤ m₂)
            nlinarith [hJ1.2, hJ2.1]
          rw [abs_of_nonneg h3, h2]; linarith
        · have hm_gt : (m₂ : ℝ) < (m₁ : ℝ) := by exact_mod_cast hgt
          have h1 : ((m₁ : ℝ) - ((m₂ : ℝ) + 1)) * δ ≤ θ m₁ - θ m₂ := by
            linarith [hJ2.2, hJ1.1]
          have h2 : (dnat : ℝ) = (m₁ : ℝ) - (m₂ : ℝ) := by
            rw [hd_cast, abs_of_pos (sub_pos.mpr hm_gt)]
          have h3 : 0 ≤ θ m₁ - θ m₂ := by
            have hm1 : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast (by omega : m₂ + 1 ≤ m₁)
            nlinarith [hJ2.2, hJ1.1]
          rw [abs_sub_comm, abs_of_nonneg h3, h2]; linarith
      have hd_half : (dnat : ℝ) / 2 ≤ (dnat : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (dnat : ℝ) := by exact_mod_cast hd_ge2
        linarith
      exact (mul_le_mul_of_nonneg_right hd_half hδ_pos.le).trans hge1
    have hsin_ge : (dnat : ℝ) * δ / Real.pi ≤ |Real.sin (θ m₂ - θ m₁)| := by
      have hsin_abs : |Real.sin (θ m₂ - θ m₁)| = Real.sin |θ m₂ - θ m₁| := by
        rcases le_total 0 (θ m₂ - θ m₁) with hle | hle
        · have hle_pi : θ m₂ - θ m₁ ≤ Real.pi := by linarith [(abs_le.mp hdiff_le).2, Real.pi_pos]
          rw [abs_of_nonneg hle, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hle hle_pi)]
        · have hle_pi : -(θ m₂ - θ m₁) ≤ Real.pi := by linarith [(abs_le.mp hdiff_le).1, Real.pi_pos]
          rw [abs_of_nonpos hle, ← abs_neg, ← Real.sin_neg,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle_pi)]
      rw [hsin_abs]
      have h1 := Real.mul_le_sin (abs_nonneg (θ m₂ - θ m₁)) hdiff_le
      have h2 : (dnat : ℝ) * δ / Real.pi ≤ 2 / Real.pi * |θ m₂ - θ m₁| := by
        have h3 := mul_le_mul_of_nonneg_left hdiff_ge (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
        refine (le_of_eq ?_).trans h3
        ring
      exact h2.trans h1
    have hsin_pos : 0 < |Real.sin (θ m₂ - θ m₁)| := lt_of_lt_of_le (by positivity) hsin_ge
    have hsin_ne : Real.sin (θ m₂ - θ m₁) ≠ 0 := abs_pos.mp hsin_pos
    have hvol := volume_tube_inter_le (a (θ m₁)) (a (θ m₂)) (θ m₁) (θ m₂) hδ_pos.le hsin_ne
    have hfin : volume (T m₁ ∩ T m₂) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    rw [ENNReal.toReal_ofReal (by positivity)] at hto
    refine hto.trans ?_
    have hdiv : 4 * δ ^ 2 / |Real.sin (θ m₂ - θ m₁)| ≤ 4 * δ ^ 2 / ((dnat : ℝ) * δ / Real.pi) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsin_ge
    refine hdiv.trans (le_of_eq ?_)
    field_simp [hδ_pos.ne', hd_pos.ne', Real.pi_pos.ne']
  -- Sum pairwise overlaps over m₂ ∈ Sdir for each fixed m₁ ∈ Sdir
  have hrow_le : ∀ m₁ ∈ Sdir,
      ∑ m₂ ∈ Sdir, (volume (T m₁ ∩ T m₂)).toReal ≤ 28 * ((k : ℝ) + 2) * δ := by
    intro m₁ hm1
    have hsplit : ∑ m₂ ∈ Sdir, (volume (T m₁ ∩ T m₂)).toReal =
        (volume (T m₁ ∩ T m₁)).toReal + ∑ m₂ ∈ Sdir.erase m₁, (volume (T m₁ ∩ T m₂)).toReal :=
      (Finset.add_sum_erase Sdir _ hm1).symm
    rw [hsplit, inter_self, volume_tube _ _ hδ_pos.le, ENNReal.toReal_ofReal (by positivity)]
    have hm1_lt : m₁ < M₀ := Finset.mem_range.mp (Finset.mem_filter.mp (hSdir_sub hm1)).1
    have hoff_le : ∑ m₂ ∈ Sdir.erase m₁, (volume (T m₁ ∩ T m₂)).toReal ≤
        2 * ∑ d ∈ Finset.Icc 1 M₀, 4 * Real.pi * δ / (d : ℝ) := by
      -- Partition Sdir.erase m₁ into m₂ < m₁ and m₂ > m₁; each embeds injectively into Icc 1 M₀
      let Slt := (Sdir.erase m₁).filter fun m₂ => m₂ < m₁
      let Sgt := (Sdir.erase m₁).filter fun m₂ => m₁ < m₂
      have hpart : Sdir.erase m₁ = Slt ∪ Sgt := by
        ext m₂; simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hne, hm2⟩
          rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inl ⟨⟨hne, hm2⟩, h⟩
          · exact Or.inr ⟨⟨hne, hm2⟩, h⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj : Disjoint Slt Sgt := by
        rw [Finset.disjoint_left]; intro m₂ h1 h2
        simp only [Slt, Sgt, Finset.mem_filter] at h1 h2; omega
      rw [hpart, Finset.sum_union hdisj]
      have hlt_le' : ∑ m₂ ∈ Slt, (volume (T m₁ ∩ T m₂)).toReal ≤
          ∑ d ∈ Finset.Icc 1 M₀, 4 * Real.pi * δ / (d : ℝ) := by
        calc ∑ m₂ ∈ Slt, (volume (T m₁ ∩ T m₂)).toReal
            ≤ ∑ m₂ ∈ Slt, 4 * Real.pi * δ / ((m₁ - m₂ : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun m₂ hm2 => ?_
              have hlt := (Finset.mem_filter.mp hm2).2
              have hm2' := Finset.mem_of_mem_erase (Finset.mem_filter.mp hm2).1
              have hne := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hm2).1).symm
              have hab : Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) = m₁ - m₂ := by omega
              simpa [hab] using hpair_le m₁ hm1 m₂ hm2' hne
          _ = ∑ d ∈ Slt.image (fun m₂ => m₁ - m₂), 4 * Real.pi * δ / (d : ℝ) := by
              rw [Finset.sum_image]
              intro a ha b hb hab
              dsimp only at hab
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              omega
          _ ≤ ∑ d ∈ Finset.Icc 1 M₀, 4 * Real.pi * δ / (d : ℝ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro d hd
              obtain ⟨m₂, hm2, rfl⟩ := Finset.mem_image.mp hd
              have hlt := (Finset.mem_filter.mp hm2).2
              rw [Finset.mem_Icc]; omega
      have hgt_le' : ∑ m₂ ∈ Sgt, (volume (T m₁ ∩ T m₂)).toReal ≤
          ∑ d ∈ Finset.Icc 1 M₀, 4 * Real.pi * δ / (d : ℝ) := by
        calc ∑ m₂ ∈ Sgt, (volume (T m₁ ∩ T m₂)).toReal
            ≤ ∑ m₂ ∈ Sgt, 4 * Real.pi * δ / ((m₂ - m₁ : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun m₂ hm2 => ?_
              have hgt := (Finset.mem_filter.mp hm2).2
              have hm2' := Finset.mem_of_mem_erase (Finset.mem_filter.mp hm2).1
              have hne := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hm2).1).symm
              have hab : Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) = m₂ - m₁ := by omega
              simpa [hab] using hpair_le m₁ hm1 m₂ hm2' hne
          _ = ∑ d ∈ Sgt.image (fun m₂ => m₂ - m₁), 4 * Real.pi * δ / (d : ℝ) := by
              rw [Finset.sum_image]
              intro a ha b hb hab
              dsimp only at hab
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              omega
          _ ≤ ∑ d ∈ Finset.Icc 1 M₀, 4 * Real.pi * δ / (d : ℝ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro d hd
              obtain ⟨m₂, hm2, rfl⟩ := Finset.mem_image.mp hd
              have hgt := (Finset.mem_filter.mp hm2).2
              have hm2_lt : m₂ < M₀ :=
                Finset.mem_range.mp (Finset.mem_filter.mp (hSdir_sub (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm2).1))).1
              rw [Finset.mem_Icc]; omega
      linarith
    have hharm : ∑ d ∈ Finset.Icc 1 M₀, 4 * Real.pi * δ / (d : ℝ) ≤ 4 * Real.pi * δ * ((k : ℝ) + 2) := by
      have heq : ∑ d ∈ Finset.Icc 1 M₀, 4 * Real.pi * δ / (d : ℝ) =
          (4 * Real.pi * δ) * ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      rw [heq]
      have h1 := sum_inv_two_pow_le (k + 1)
      push_cast at h1
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hk2r : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith
    have h1 : 2 * ∑ d ∈ Finset.Icc 1 M₀, 4 * Real.pi * δ / (d : ℝ) ≤ 26 * ((k : ℝ) + 2) * δ := by
      have hprod : 8 * Real.pi ≤ 26 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hprod (by positivity : (0 : ℝ) ≤ δ * ((k : ℝ) + 2))
      calc 2 * ∑ d ∈ Finset.Icc 1 M₀, 4 * Real.pi * δ / (d : ℝ)
          ≤ 2 * (4 * Real.pi * δ * ((k : ℝ) + 2)) := by linarith [hharm]
        _ = (8 * Real.pi) * (δ * ((k : ℝ) + 2)) := by ring
        _ ≤ 26 * (δ * ((k : ℝ) + 2)) := hmul
        _ = 26 * ((k : ℝ) + 2) * δ := by ring
    have h2 : 2 * δ ≤ 2 * ((k : ℝ) + 2) * δ := by
      have := mul_le_mul_of_nonneg_left hk2r (by positivity : (0 : ℝ) ≤ 2 * δ)
      linarith
    linarith [hoff_le, h1, h2]
  have hdouble_le : ∑ m₁ ∈ Sdir, ∑ m₂ ∈ Sdir, (volume (T m₁ ∩ T m₂)).toReal ≤
      60 * ((k : ℝ) + 2) := by
    calc ∑ m₁ ∈ Sdir, ∑ m₂ ∈ Sdir, (volume (T m₁ ∩ T m₂)).toReal
        ≤ ∑ _m₁ ∈ Sdir, 28 * ((k : ℝ) + 2) * δ := Finset.sum_le_sum hrow_le
      _ = (Sdir.card : ℝ) * (28 * ((k : ℝ) + 2) * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M₀ : ℝ) * (28 * ((k : ℝ) + 2) * δ) :=
          mul_le_mul_of_nonneg_right hSdir_card_le (by positivity)
      _ = 28 * ((k : ℝ) + 2) * ((M₀ : ℝ) * δ) := by ring
      _ = 56 * ((k : ℝ) + 2) := by rw [hM0_δ]; ring
      _ ≤ 60 * ((k : ℝ) + 2) := by linarith
  -- Apply Cauchy-Schwarz to get lower bound on vol(Ek)
  have hcs := tube_cauchy_schwarz Sdir T
    (fun m _ => measurableSet_tube _ _ _)
    (fun m _ => by rw [show T m = tube (a (θ m)) (θ m) δ from rfl, volume_tube _ _ hδ_pos.le]; exact ENNReal.ofReal_lt_top)
    hEk_meas hEk_fin
  have hEk_ge : 1 / (60 * ((k : ℝ) + 2) ^ 9) ≤ (volume Ek).toReal := by
    have hnum_ge : 1 / ((k : ℝ) ^ 4 * ((k : ℝ) + 1) ^ 4) ≤
        (∑ m ∈ Sdir, (volume (T m ∩ Ek)).toReal) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hsum_Ek_ge 2
      refine (le_of_eq ?_).trans h1
      rw [div_pow, one_pow, mul_pow, ← pow_mul, ← pow_mul]
    have hprod_le : (volume Ek).toReal * (∑ m₁ ∈ Sdir, ∑ m₂ ∈ Sdir, (volume (T m₁ ∩ T m₂)).toReal) ≤
        (volume Ek).toReal * (60 * ((k : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left hdouble_le ENNReal.toReal_nonneg
    have h1 : 1 / ((k : ℝ) ^ 4 * ((k : ℝ) + 1) ^ 4) ≤ (volume Ek).toReal * (60 * ((k : ℝ) + 2)) :=
      hnum_ge.trans (hcs.trans hprod_le)
    have h2 : 1 / (60 * ((k : ℝ) + 2) * (k : ℝ) ^ 4 * ((k : ℝ) + 1) ^ 4) ≤ (volume Ek).toReal := by
      rw [div_le_iff₀ (by positivity)]
      have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 4 * ((k : ℝ) + 1) ^ 4)).mp h1
      linarith
    have hden : 60 * ((k : ℝ) + 2) * (k : ℝ) ^ 4 * ((k : ℝ) + 1) ^ 4 ≤ 60 * ((k : ℝ) + 2) ^ 9 := by
      have hk_le : (k : ℝ) ≤ (k : ℝ) + 2 := by linarith
      have hk1_le : (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      have hp1 : (k : ℝ) ^ 4 ≤ ((k : ℝ) + 2) ^ 4 := pow_le_pow_left₀ (by positivity) hk_le 4
      have hp2 : ((k : ℝ) + 1) ^ 4 ≤ ((k : ℝ) + 2) ^ 4 := pow_le_pow_left₀ (by positivity) hk1_le 4
      have hmul : (k : ℝ) ^ 4 * ((k : ℝ) + 1) ^ 4 ≤ ((k : ℝ) + 2) ^ 8 := by
        have := mul_le_mul hp1 hp2 (by positivity) (by positivity)
        rwa [← pow_add] at this
      calc 60 * ((k : ℝ) + 2) * (k : ℝ) ^ 4 * ((k : ℝ) + 1) ^ 4
          = 60 * ((k : ℝ) + 2) * ((k : ℝ) ^ 4 * ((k : ℝ) + 1) ^ 4) := mul_assoc _ _ _
        _ ≤ 60 * ((k : ℝ) + 2) * ((k : ℝ) + 2) ^ 8 :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = 60 * ((k : ℝ) + 2) ^ 9 := by rw [mul_assoc, ← pow_succ']
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hden).trans h2
  -- Compare with upper bound vol(Ek) ≤ 16 δ² |Ifin k| and Hausdorff sum < ε
  have hEk_le_real : (volume Ek).toReal ≤ 16 * δ ^ 2 * ((Ifin k).card : ℝ) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEk_vol_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Nat.cast_nonneg _))] at h1
  have hsum_Ifin : ((Ifin k).card : ℝ) * (δ / 2) ^ (s : ℝ) < ε := by
    have hterm_ge : ∀ n ∈ Ifin k,
        ENNReal.ofReal ((δ / 2) ^ (s : ℝ)) ≤ ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s : ℝ) := by
      intro n hn
      have ⟨hne, hdpos, hsc⟩ := (Set.Finite.mem_toFinset (hI_fin k)).mp hn
      rw [ciSup_pos hne]
      have hgt : δ / 2 < d n := by
        have h1 : (2 : ℝ)⁻¹ ^ (k + 1) < d n := hsc ▸ (hscale_spec n hdpos).2.1
        refine (le_of_eq ?_).trans_lt h1
        simp only [δ, pow_succ]; ring
      have hof : ENNReal.ofReal (δ / 2) ≤ ediam (t n) := by
        rw [← ENNReal.ofReal_toReal (hd_fin n)]
        exact ENNReal.ofReal_le_ofReal hgt.le
      calc ENNReal.ofReal ((δ / 2) ^ (s : ℝ))
          = ENNReal.ofReal (δ / 2) ^ (s : ℝ) :=
            (ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le).symm
        _ ≤ ediam (t n) ^ (s : ℝ) := ENNReal.rpow_le_rpow hof hs0.le
    have hlt_enn : ENNReal.ofReal (((Ifin k).card : ℝ) * (δ / 2) ^ (s : ℝ)) < ENNReal.ofReal ε := by
      calc ENNReal.ofReal (((Ifin k).card : ℝ) * (δ / 2) ^ (s : ℝ))
          = ∑ _n ∈ Ifin k, ENNReal.ofReal ((δ / 2) ^ (s : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
        _ ≤ ∑ n ∈ Ifin k, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s : ℝ) := Finset.sum_le_sum hterm_ge
        _ ≤ ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s : ℝ) := ENNReal.sum_le_tsum (Ifin k)
        _ < ENNReal.ofReal ε := hsum_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).mp hlt_enn
  -- Combine: 2^{-s} / 960 ≤ (δ/2)^s * vol(Ek)/(16 δ²) ≤ |Ifin k| * (δ/2)^s < 2^{-s} / 1000
  have hcard_ge : 1 / (960 * δ ^ 2 * ((k : ℝ) + 2) ^ 9) ≤ ((Ifin k).card : ℝ) := by
    have h1 := hEk_ge.trans hEk_le_real
    rw [div_le_iff₀ (by positivity)]
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 60 * ((k : ℝ) + 2) ^ 9)).mp h1
    linarith
  have hpow_id : (δ / 2) ^ (s : ℝ) / δ ^ 2 = (2 : ℝ) ^ (-(s : ℝ)) * (2 : ℝ) ^ ((2 - (s : ℝ)) * (k : ℝ)) := by
    have hδ_eq : δ = (2 : ℝ) ^ (-(k : ℝ)) := by
      simp only [δ, inv_pow, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hδ2 : δ / 2 = (2 : ℝ) ^ (-(k : ℝ) - 1) := by
      rw [hδ_eq, div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
    rw [hδ2, hδ_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-(k : ℝ))) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  have hlower : (2 : ℝ) ^ (-(s : ℝ)) / 960 ≤ ((Ifin k).card : ℝ) * (δ / 2) ^ (s : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hcard_ge (by positivity : (0 : ℝ) ≤ (δ / 2) ^ (s : ℝ))
    refine (le_trans ?_ h1)
    set B : ℝ := ((k : ℝ) + 2) ^ 9
    have hB_pos : 0 < B := by positivity
    have hrw : 1 / (960 * δ ^ 2 * B) * (δ / 2) ^ (s : ℝ) =
        ((2 : ℝ) ^ (-(s : ℝ)) / 960) * ((2 : ℝ) ^ ((2 - (s : ℝ)) * (k : ℝ)) / B) := by
      calc 1 / (960 * δ ^ 2 * B) * (δ / 2) ^ (s : ℝ)
          = ((δ / 2) ^ (s : ℝ) / δ ^ 2) / (960 * B) := by
            field_simp [hδ_pos.ne', hB_pos.ne']
        _ = ((2 : ℝ) ^ (-(s : ℝ)) * (2 : ℝ) ^ ((2 - (s : ℝ)) * (k : ℝ))) / (960 * B) := by
            rw [hpow_id]
        _ = ((2 : ℝ) ^ (-(s : ℝ)) / 960) * ((2 : ℝ) ^ ((2 - (s : ℝ)) * (k : ℝ)) / B) :=
            mul_div_mul_comm _ _ _ _
    rw [hrw]
    have hge1 : 1 ≤ (2 : ℝ) ^ ((2 - (s : ℝ)) * (k : ℝ)) / B :=
      (one_le_div hB_pos).mpr (hk₀_bound k hk_ge)
    exact le_mul_of_one_le_right (by positivity) hge1
  have hcontra : (2 : ℝ) ^ (-(s : ℝ)) / 960 < (2 : ℝ) ^ (-(s : ℝ)) / 1000 :=
    lt_of_le_of_lt hlower hsum_Ifin
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ (-(s : ℝ)) := by positivity
  linarith

theorem kakeya_2d_main : Kakeya.KakeyaSetConjectureDim 2 := by
  intro S hS
  have hle : dimH S ≤ (2 : ℝ≥0∞) := by
    calc dimH S ≤ dimH (Set.univ : Set E2) := dimH_mono (subset_univ S)
      _ = (Module.finrank ℝ E2 : ℝ≥0∞) := Real.dimH_univ_eq_finrank E2
      _ = (2 : ℝ≥0∞) := by simp
  refine le_antisymm hle ?_
  refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp ht with ⟨s, hts, hs2⟩
  refine hts.le.trans ?_
  by_cases hs0 : (s : ℝ) = 0
  · have hsz : s = 0 := NNReal.coe_eq_zero.mp hs0
    rw [hsz]; exact bot_le
  · have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne s.coe_nonneg (Ne.symm hs0)
    have hs_lt2 : (s : ℝ) < 2 := by
      have : ((s : ℝ≥0) : ℝ≥0∞) < ((2 : ℝ≥0) : ℝ≥0∞) := by simpa using hs2
      exact_mod_cast ENNReal.coe_lt_coe.mp this
    exact le_dimH_of_hausdorffMeasure_ne_zero (hausdorffMeasure_ne_zero_of_isKakeya hS hs_pos hs_lt2)

end
end OMA.P_Kakeya_2d

theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1_H2_R2.H1 :=
  OMA.P_Kakeya_2d.kakeya_2d_main
