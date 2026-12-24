import OMAStatements.S_mo_272224
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

namespace Mathoverflow272224
def unitDisk : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
noncomputable def planarLaplacian
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  deriv (fun s : ℝ => deriv (fun r : ℝ => w (x + r • e₀)) s) 0 +
    deriv (fun s : ℝ => deriv (fun r : ℝ => w (x + r • e₁)) s) 0
def IsConformalLinearMap
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin 2), ‖L v‖ = c * ‖v‖
noncomputable def conformalScale
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖fderiv ℝ g x‖
noncomputable def conformalDensity
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖fderiv ℝ g x‖ ^ 2
def IsSmoothConformalMap
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (D : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ closure unitDisk ⊆ U ∧ ContDiffOn ℝ 2 g U) ∧
    Set.InjOn g (closure unitDisk) ∧
    g '' unitDisk = D ∧
    ∀ x ∈ closure unitDisk, IsConformalLinearMap (fderiv ℝ g x)
def IsEuclideanSimilarity
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (R : ℝ) (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (b : EuclideanSpace ℝ (Fin 2)),
    0 < R ∧ ∀ x ∈ closure unitDisk, g x = R • O x + b
noncomputable def quadraticConformalMap
    (R ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let x₀ : ℝ := inner ℝ x e₀
  let x₁ : ℝ := inner ℝ x e₁
  (R * x₀ + (ε / 2) * (x₀ ^ 2 - x₁ ^ 2)) • e₀ + (R * x₁ + ε * x₀ * x₁) • e₁
noncomputable def pascalLimaconMap
    (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let c : ℝ := (Real.sqrt (1 + 2 * α ^ 2))⁻¹
  quadraticConformalMap c (2 * c * α) x
def IsDirichletHeatSolution
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => u p.1 p.2) (closure Ω ×ˢ Set.Ioi 0) ∧
    (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun x => u x t) Ω) ∧
    (∀ x ∈ Ω, ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (fun s => u x s) t ∧
      HasDerivAt (fun s => u x s) (planarLaplacian (fun y => u y t) x) t) ∧
    (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t → u x t = 0) ∧
    Filter.Tendsto (fun t : ℝ => ∫ x in Ω, |u x t - f x|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
def HasContinuousFixedTimeIntertwiner
    (D : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : Prop :=
  ∃ F : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict D) →
        MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict unitDisk),
    Continuous F ∧
    ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, MeasureTheory.IntegrableOn f D MeasureTheory.volume →
      ∀ u v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
        IsDirichletHeatSolution D f u →
        IsDirichletHeatSolution unitDisk (f ∘ g) v →
        ∀ (u₂ : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict D))
          (v₂ : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict unitDisk)),
          (∀ᵐ x ∂MeasureTheory.volume.restrict D, u₂ x = u x t) →
          (∀ᵐ x ∂MeasureTheory.volume.restrict unitDisk, v₂ x = v x t) →
          F u₂ = v₂
noncomputable def diskGreenKernel (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Set.indicator (unitDisk ×ˢ unitDisk)
    (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      (1 / (4 * Real.pi)) * Real.log (1 + (1 - ‖p.1‖ ^ 2) * (1 - ‖p.2‖ ^ 2) / ‖p.1 - p.2‖ ^ 2))
    (x, y)
noncomputable def besselJ0 (s : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * (s / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)
noncomputable def diskFirstEigenvalue : ℝ :=
  sInf { z : ℝ | 0 < z ∧ besselJ0 z = 0 } ^ 2
section
open Set Filter Topology Metric MeasureTheory Function ContinuousLinearMap InnerProductSpace
 EuclideanSpace
private abbrev s1_E : Type := EuclideanSpace ℝ (Fin 2)
private abbrev s1_K : Set s1_E := closure unitDisk
variable {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {D : Set (EuclideanSpace ℝ (Fin
 2))}
private noncomputable def s1_e0 : s1_E := single 0 1
private noncomputable def s1_e1 : s1_E := single 1 1
private theorem s1_tn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr (by simp)
private theorem s1_ta : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
private theorem s1_dc (x : s1_E) : x = inner ℝ x s1_e0 • s1_e0 + inner ℝ x s1_e1 • s1_e1 := by
 ext i; fin_cases i <;> simp [s1_e0, s1_e1, inner_single_right]
private theorem s1_nq (x : s1_E) : ‖x‖ ^ 2 = inner ℝ x s1_e0 ^ 2 + inner ℝ x s1_e1 ^ 2 := by
 simp [s1_e0, s1_e1, ← real_inner_self_eq_norm_sq, inner_eq_star_dotProduct,
  -inner_self_eq_norm_sq_to_K]; ring
private theorem s1_ep : ‖s1_e0‖ = 1 ∧ ‖s1_e1‖ = 1 ∧ inner ℝ s1_e0 s1_e1 = 0 ∧ inner ℝ s1_e1 s1_e0 =
 0 := by refine ⟨by simp [s1_e0], by simp [s1_e1], ?_, ?_⟩ <;> simp [s1_e0, s1_e1,
          EuclideanSpace.inner_single_right]
private theorem s1_mc {x : s1_E} : x ∈ s1_K ↔ ‖x‖ ≤ 1 := by simp [s1_K, unitDisk, closure_ball]
private noncomputable def s1_C : s1_E ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨inner ℝ x s1_e0, inner ℝ x s1_e1⟩; invFun z := z.re • s1_e0 + z.im • s1_e1
  map_add' _ _ := by apply Complex.ext <;> simp [inner_add_left]
  map_smul' _ _ := by apply Complex.ext <;> simp [inner_smul_left]
  left_inv x := (s1_dc x).symm
  right_inv _ := by apply Complex.ext <;> simp [inner_add_left, inner_smul_left, s1_ep]
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    change ‖(⟨_, _⟩ : ℂ)‖ ^ 2 = _; rw [Complex.sq_norm, Complex.normSq_mk, s1_nq]; ring)
private theorem s1_ce : s1_C s1_e0 = 1 ∧ s1_C s1_e1 = .I := by
 constructor <;> apply Complex.ext <;> simp [s1_C, s1_ep]
private theorem s1_cb {x : s1_E} : s1_C x ∈ ball 0 1 ↔ x ∈ unitDisk := by simp [unitDisk]
private noncomputable def s1_R (w : ℂ) : ℂ →L[ℝ] ℂ := (smulRight (1 : ℂ →L[ℂ] ℂ) w).restrictScalars
 ℝ
private noncomputable def s1_J : s1_E ≃ₗᵢ[ℝ] s1_E := (s1_C.trans Complex.conjLIE).trans s1_C.symm
private noncomputable def s1_M (w : ℂ) : s1_E →L[ℝ] s1_E := s1_C.symm.toContinuousLinearMap.comp
 ((s1_R w).comp s1_C.toContinuousLinearMap)
private theorem s1_ma (w : ℂ) (v : s1_E) : s1_M w v = s1_C.symm (w * s1_C v) := by
 change s1_C.symm (s1_C v * w) = _; rw [mul_comm]
private theorem s1_mn (w : ℂ) (v : s1_E) : ‖s1_M w v‖ = ‖w‖ * ‖v‖ := by simp [s1_ma]
private theorem s1_dt (L : s1_E →L[ℝ] s1_E) : L.det = inner ℝ (L s1_e0) s1_e0 * inner ℝ (L s1_e1)
 s1_e1 - inner ℝ (L s1_e1) s1_e0 * inner ℝ (L s1_e0) s1_e1 := by
 change LinearMap.det (L : s1_E →ₗ[ℝ] s1_E) = _; rw [← LinearMap.det_toMatrix (basisFun (Fin 2)
  ℝ).toBasis, Matrix.det_fin_two]; simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
  s1_e0, s1_e1, EuclideanSpace.inner_single_right]
private theorem s1_isConformalLinearMap_iff (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ
 (Fin 2)) : IsConformalLinearMap L ↔ ∃ (c : ℝ) (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ
 (Fin 2)), 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin 2), L v = c • O v := by
 refine ⟨fun ⟨c, hc, hL⟩ => ?_, fun ⟨c, O, hc, hL⟩ => ⟨c, hc, fun v => by
  simp [hL v, norm_smul, abs_of_pos hc]⟩⟩; let T : s1_E →ₗ[ℝ] s1_E := c⁻¹ • L.toLinearMap; have hn :
  ∀ v : s1_E, ‖T v‖ = ‖v‖ := (fun v => by simp [T, norm_smul, abs_of_pos hc, hL v, hc.ne']); have hi
  : Injective T := (fun u v h => sub_eq_zero.mp (norm_eq_zero.mp ((hn (u - v)).symm.trans (by
  rw [map_sub, h, sub_self, norm_zero])))); exact ⟨c, { LinearEquiv.ofBijective T ⟨hi,
  LinearMap.injective_iff_surjective.mp hi⟩ with norm_map' := hn }, hc, fun v => (smul_inv_smul₀
  hc.ne' (L v)).symm⟩
private theorem s1_conformalLinear_norm {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin
 2)} {c : ℝ} (hc : 0 < c) (hL : ∀ v : EuclideanSpace ℝ (Fin 2), ‖L v‖ = c * ‖v‖) : ‖L‖ = c :=
 le_antisymm (L.opNorm_le_bound hc.le fun v => (hL v).le) (by
 simpa [hL s1_e0, s1_ep.1] using L.le_opNorm s1_e0)
private theorem s1_conformalLinear_inner {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin
 2)} {c : ℝ} (hL : ∀ v : EuclideanSpace ℝ (Fin 2), ‖L v‖ = c * ‖v‖) (u v : EuclideanSpace ℝ (Fin 2))
 : inner ℝ (L u) (L v) = c ^ 2 * inner ℝ u v := by
 have hs : ‖L (u + v)‖ ^ 2 = c ^ 2 * ‖u + v‖ ^ 2 := (by rw [hL]; ring); rw [map_add,
  norm_add_sq_real, norm_add_sq_real, hL u, hL v] at hs; linarith
private theorem s1_conformalLinear_dichotomy {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ
 (Fin 2)} {c : ℝ} (hL : ∀ v : EuclideanSpace ℝ (Fin 2), ‖L v‖ = c * ‖v‖) : ∃ α β : ℝ, α ^ 2 + β ^ 2
 = c ^ 2 ∧ ((L (EuclideanSpace.single 0 1) = α • EuclideanSpace.single 0 1 + β •
 EuclideanSpace.single 1 1 ∧ L (EuclideanSpace.single 1 1) = (-β) • EuclideanSpace.single 0 1 + α •
 EuclideanSpace.single 1 1 ∧ L.det = c ^ 2) ∨ (L (EuclideanSpace.single 0 1) = α •
 EuclideanSpace.single 0 1 + β • EuclideanSpace.single 1 1 ∧ L (EuclideanSpace.single 1 1) = β •
 EuclideanSpace.single 0 1 + (-α) • EuclideanSpace.single 1 1 ∧ L.det = -(c ^ 2))) := by
 let α : ℝ := inner ℝ (L s1_e0) s1_e0; let β : ℝ := inner ℝ (L s1_e0) s1_e1; let γ : ℝ := inner ℝ (L
  s1_e1) s1_e0; let δ : ℝ := inner ℝ (L s1_e1) s1_e1; have h0 : α ^ 2 + β ^ 2 = c ^ 2 := (by
  rw [← s1_nq, hL s1_e0, s1_ep.1, mul_one]); have h1 : γ ^ 2 + δ ^ 2 = c ^ 2 := (by
  rw [← s1_nq, hL s1_e1, s1_ep.2.1, mul_one]); have h2 : α * γ + β * δ = 0 := (show α * γ + β * δ =
  inner ℝ (L s1_e0) (L s1_e1) by
  simp [α, β, γ, δ, s1_e0, s1_e1, inner_eq_star_dotProduct, mul_comm]).trans
  (by rw [s1_conformalLinear_inner hL, s1_ep.2.2.1, mul_zero])
 have hq : (α * δ - γ * β) ^ 2 = (c ^ 2) ^ 2 := (by
  linear_combination (γ ^ 2 + δ ^ 2) * h0 + c ^ 2 * h1 - (α * γ + β * δ) * h2); exact ⟨α, β, h0,
  (sq_eq_sq_iff_eq_or_eq_neg.mp hq).imp (fun hp => (by
  have hs : (γ + β) ^ 2 + (δ - α) ^ 2 = 0 := (by linear_combination h0 + h1 - 2 * hp); exact ⟨s1_dc
   _, (show γ = -β by nlinarith) ▸ (show δ = α by nlinarith) ▸ s1_dc _, (s1_dt L).trans hp⟩)) fun hn
  => (by
  have hs : (γ - β) ^ 2 + (δ + α) ^ 2 = 0 := (by linear_combination h0 + h1 + 2 * hn); exact ⟨s1_dc
   _, (show γ = β by nlinarith) ▸ (show δ = -α by nlinarith) ▸ s1_dc _, (s1_dt L).trans hn⟩)⟩
private theorem s1_conformalLinear_abs_det {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin
 2)} {c : ℝ} (hL : ∀ v : EuclideanSpace ℝ (Fin 2), ‖L v‖ = c * ‖v‖) : |L.det| = c ^ 2 := by
 rcases (s1_conformalLinear_dichotomy hL).choose_spec.choose_spec.2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
  simp [h, abs_of_nonneg (sq_nonneg c)]
private theorem s1_cn {L : s1_E →L[ℝ] s1_E} (hL : IsConformalLinearMap L) (v : s1_E) : ‖L v‖ = ‖L‖ *
 ‖v‖ := by obtain ⟨_, hc, hv⟩ := hL; rw [s1_conformalLinear_norm hc hv, hv v]
private theorem s1_pd {L : s1_E →L[ℝ] s1_E} (hL : IsConformalLinearMap L) (hd : 0 < L.det) : L s1_e1
 = (-inner ℝ (L s1_e0) s1_e1) • s1_e0 + inner ℝ (L s1_e0) s1_e0 • s1_e1 := by
 rcases s1_conformalLinear_dichotomy (s1_cn hL) with ⟨α, β, _, ⟨h0, h1, _⟩ | ⟨_, _, hn⟩⟩
 · change L s1_e0 = α • s1_e0 + β • s1_e1 at h0; have hi : ∀ u v : ℝ, u = inner ℝ (L s1_e0) s1_e0 →
    v = inner ℝ (L s1_e0) s1_e1 → (-v) • s1_e0 + u • s1_e1 = (-inner ℝ (L s1_e0) s1_e1) • s1_e0 +
    inner ℝ (L s1_e0) s1_e0 • s1_e1 := (by rintro _ _ rfl rfl; rfl); exact h1.trans (hi α β (by
    simp [h0, inner_add_left, inner_smul_left, s1_ep]) (by
    simp [h0, inner_add_left, inner_smul_left, s1_ep]))
 · exfalso; linarith [sq_nonneg ‖L‖]
private theorem s1_gb (hg : IsSmoothConformalMap g D) : ContinuousOn g s1_K ∧ ∀ x ∈ s1_K, ContDiffAt
 ℝ 2 g x ∧ HasFDerivAt g (fderiv ℝ g x) x := by
 obtain ⟨_, uo, us, gu⟩ := hg.1; exact ⟨gu.continuousOn.mono us, fun x hx => ⟨gu.contDiffAt
  (uo.mem_nhds (us hx)), ((gu.contDiffAt (uo.mem_nhds (us hx))).differentiableAt (by
  norm_num)).hasFDerivAt⟩⟩
private theorem s1_kc : IsCompact s1_K := by
 rw [s1_K, unitDisk, closure_ball 0 one_ne_zero]; exact isCompact_closedBall 0 1
private theorem s1_lh (hg : IsSmoothConformalMap g D) {x : s1_E} (hx : x ∈ unitDisk) : ∃ φ :
 OpenPartialHomeomorph s1_E s1_E, (φ : s1_E → s1_E) = g ∧ φ '' (φ.source ∩ unitDisk) ∈ 𝓝 (g x) ∧
 ContDiffAt ℝ 2 φ.symm (g x) := by
 obtain ⟨cd, fd⟩ := (s1_gb hg).2 x (subset_closure hx); obtain ⟨c, O, hc, lo⟩ :=
  (s1_isConformalLinearMap_iff _).mp (hg.2.2.2 x (subset_closure hx)); have hf' : HasFDerivAt g
  ((O.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ _ c hc.ne')).toContinuousLinearEquiv : s1_E
  →L[ℝ] s1_E) x := fd.congr_fderiv (ext lo); have h2 : (2 : WithTop ℕ∞) ≠ 0 := (by norm_num); let φ
  : OpenPartialHomeomorph s1_E s1_E := cd.toOpenPartialHomeomorph g hf' h2; have he : (φ : s1_E →
  s1_E) = g := cd.toOpenPartialHomeomorph_coe hf' h2; exact ⟨φ, he,
  ((φ.isOpen_image_iff_of_subset_source inter_subset_left).mpr (φ.open_source.inter
  isOpen_ball)).mem_nhds ⟨x, ⟨cd.mem_toOpenPartialHomeomorph_source hf' h2, hx⟩, by rw [he]⟩,
  cd.to_localInverse hf' h2⟩
private theorem s1_isOpen_domain (hg : IsSmoothConformalMap g D) : IsOpen D := by
 refine (isOpen_iff_mem_nhds.mpr fun _ hy => ?_); obtain ⟨x, hx, rfl⟩ := hg.2.2.1 ▸ hy; obtain ⟨φ,
  hc, hn, _⟩ := s1_lh hg hx; exact mem_of_superset hn (hg.2.2.1 ▸ hc.symm ▸ image_mono
  inter_subset_right)
private theorem s1_closure_eq (hg : IsSmoothConformalMap g D) : closure D = g '' closure unitDisk :=
 Subset.antisymm (closure_minimal (hg.2.2.1 ▸ image_mono subset_closure)
 (s1_kc.image_of_continuousOn (s1_gb hg).1).isClosed) (hg.2.2.1 ▸ (s1_gb hg).1.image_closure)
private theorem s1_isCompact_closure (hg : IsSmoothConformalMap g D) : IsCompact (closure D) :=
 s1_closure_eq hg ▸ s1_kc.image_of_continuousOn (s1_gb hg).1
private theorem s1_frontier_eq (hg : IsSmoothConformalMap g D) : frontier D = g '' frontier unitDisk
 := by have ho : IsOpen unitDisk := isOpen_ball; rw [(s1_isOpen_domain hg).frontier_eq,
        ho.frontier_eq, s1_closure_eq hg, ← hg.2.2.1]; ext y; exact ⟨fun ⟨⟨x, hx, he⟩, hy⟩ => ⟨x,
        ⟨hx, fun h => hy ⟨x, h, he⟩⟩, he⟩, fun ⟨x, ⟨hx, hu⟩, he⟩ => ⟨⟨x, hx, he⟩, fun ⟨z, hz, hzy⟩
        => hu (hg.2.1 (subset_closure hz) hx (hzy.trans he.symm) ▸ hz)⟩⟩
private theorem s1_mapsTo_inv (hg : IsSmoothConformalMap g D) : ContinuousOn (invFunOn g (closure
 unitDisk)) (closure D) ∧ (∀ x ∈ closure unitDisk, invFunOn g (closure unitDisk) (g x) = x) ∧ (∀ y ∈
 closure D, invFunOn g (closure unitDisk) y ∈ closure unitDisk ∧ g (invFunOn g (closure unitDisk) y)
 = y) ∧ (∀ x ∈ unitDisk, invFunOn g unitDisk (g x) = x) ∧ (∀ y ∈ D, invFunOn g unitDisk y ∈ unitDisk
 ∧ g (invFunOn g unitDisk y) = y) ∧ (∀ y ∈ D, invFunOn g (closure unitDisk) y = invFunOn g unitDisk
 y) ∧ ContDiffOn ℝ 2 (invFunOn g unitDisk) D := by
 have hl : ∀ {A : Set s1_E}, A ⊆ s1_K → ∀ x ∈ A, invFunOn g A (g x) = x := (fun hA x hx => hg.2.1
  (hA (invFunOn_mem ⟨x, hx, rfl⟩)) (hA hx) (invFunOn_eq ⟨x, hx, rfl⟩)); have hr : ∀ {A B : Set
  s1_E}, g '' A = B → ∀ y ∈ B, invFunOn g A y ∈ A ∧ g (invFunOn g A y) = y := (fun {A _} hAB y hy =>
  let h : y ∈ g '' A := hAB.symm ▸ hy; ⟨invFunOn_mem h, invFunOn_eq h⟩); have ec : g '' s1_K =
  closure D := (s1_closure_eq hg).symm; have hb : BijOn g s1_K (closure D) := (s1_closure_eq
  hg).symm ▸ hg.2.1.bijOn_image; have cs : CompactSpace s1_K := isCompact_iff_compactSpace.mp s1_kc;
  let hom : s1_K ≃ₜ closure D := Continuous.homeoOfEquivCompactToT2 (f := hb.equiv) ((s1_gb
  hg).1.mapsToRestrict hb.mapsTo); have heq : (closure D).domRestrict (invFunOn g s1_K) =
  Subtype.val ∘ hom.symm := (funext fun p => (congr_arg (invFunOn g s1_K) (congr_arg Subtype.val
  (hb.equiv.apply_symm_apply p)).symm).trans (hl Subset.rfl _ (hom.symm p).2)); refine
  ⟨continuousOn_iff_continuous_domRestrict.mpr (heq ▸ continuous_subtype_val.comp
  hom.symm.continuous), hl Subset.rfl, hr ec, hl subset_closure, hr hg.2.2.1, fun y hy => hg.2.1 (hr
  ec y (subset_closure hy)).1 (subset_closure (hr hg.2.2.1 y hy).1) ((hr ec y (subset_closure
  hy)).2.trans (hr hg.2.2.1 y hy).2.symm), fun y hy => ?_⟩; obtain ⟨hx, gy⟩ := hr hg.2.2.1 y hy;
  obtain ⟨φ, hc, hn, sy⟩ := s1_lh hg hx; refine ((gy ▸ sy).congr_of_eventuallyEq (mem_of_superset
  (gy ▸ hn) ?_)).contDiffWithinAt; rintro _ ⟨w, hw, rfl⟩; exact (show invFunOn g unitDisk (φ w) = w
  from hc.symm ▸ hl subset_closure w hw.2).trans (φ.left_inv hw.1).symm
private theorem s1_continuousOn_scale (hg : IsSmoothConformalMap g D) : ContinuousOn (conformalScale
 g) (closure unitDisk) := by obtain ⟨_, uo, us, gu⟩ := hg.1; exact continuous_norm.comp_continuousOn
                              ((gu.continuousOn_fderiv_of_isOpen uo (by norm_num)).mono us)
private theorem s1_continuousOn_density (hg : IsSmoothConformalMap g D) : ContinuousOn
 (conformalDensity g) (closure unitDisk) := (s1_continuousOn_scale hg).pow 2
private theorem s1_scale_pos (hg : IsSmoothConformalMap g D) {x : EuclideanSpace ℝ (Fin 2)} (hx : x
 ∈ closure unitDisk) : 0 < conformalScale g x := by
 obtain ⟨_, hc, hL⟩ := hg.2.2.2 x hx; rwa [conformalScale, s1_conformalLinear_norm hc hL]
private theorem s1_density_pos (hg : IsSmoothConformalMap g D) {x : EuclideanSpace ℝ (Fin 2)} (hx :
 x ∈ closure unitDisk) : 0 < conformalDensity g x := sq_pos_of_pos (s1_scale_pos hg hx)
private theorem s1_d0 (hg : IsSmoothConformalMap g D) {x : s1_E} (hx : x ∈ s1_K) : conformalDensity
 g x = ‖fderiv ℝ g x s1_e0‖ ^ 2 := by
 rw [conformalDensity, s1_cn (hg.2.2.2 x hx) s1_e0, s1_ep.1, mul_one]
private theorem s1_density_bounds (hg : IsSmoothConformalMap g D) : ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ x ∈
 closure unitDisk, m ≤ conformalDensity g x ∧ conformalDensity g x ≤ M := by
 have hne : s1_K.Nonempty := ⟨0, s1_mc.mpr (by simp)⟩; obtain ⟨_, u, h1⟩ := s1_kc.exists_isMinOn hne
  (s1_continuousOn_density hg); obtain ⟨_, v, h2⟩ := s1_kc.exists_isMaxOn hne
  (s1_continuousOn_density hg); exact ⟨_, _, s1_density_pos hg u, h1 v, fun _ hx => ⟨h1 hx, h2 hx⟩⟩
private theorem s1_sg (hg : IsSmoothConformalMap g D) : (∀ x ∈ s1_K, 0 < (fderiv ℝ g x).det) ∨ (∀ x
 ∈ s1_K, (fderiv ℝ g x).det < 0) := by
 rcases hg.1 with ⟨U, uo, us, gu⟩; have hi : ∀ u v : s1_E, ContinuousOn (fun x => inner ℝ (fderiv ℝ
  g x u) v) s1_K := (fun _ _ => (((gu.continuousOn_fderiv_of_isOpen uo (by norm_num)).mono
  us).clm_apply continuousOn_const).inner continuousOn_const); have cd : ContinuousOn (fun x =>
  (fderiv ℝ g x).det) s1_K := ((((hi s1_e0 s1_e0).mul (hi s1_e1 s1_e1)).sub ((hi s1_e1 s1_e0).mul
  (hi s1_e0 s1_e1))).congr fun _ _ => s1_dt _); have hne : ∀ x ∈ s1_K, (fderiv ℝ g x).det ≠ 0 :=
  (fun x hx h0 => (s1_density_pos hg hx).ne' (by
  simpa [conformalDensity, h0, eq_comm] using s1_conformalLinear_abs_det (s1_cn (hg.2.2.2 x hx))));
  have hp : IsPreconnected s1_K := (by
  rw [s1_K, unitDisk, closure_ball 0 one_ne_zero]; exact (convex_closedBall 0 1).isPreconnected);
  have h0 : (0 : s1_E) ∈ s1_K := s1_mc.mpr (by simp); exact (lt_or_gt_of_ne (hne 0 h0)).elim (fun h
  => Or.inr fun x hx => lt_of_not_ge fun h' => (hp.intermediate_value h0 hx cd ⟨h.le, h'⟩).elim fun
  z hz => hne z hz.1 hz.2) fun h => Or.inl fun x hx => lt_of_not_ge fun h' => (hp.intermediate_value
  hx h0 cd ⟨h', h.le⟩).elim fun z hz => hne z hz.1 hz.2
private theorem s1_cc (hg : IsSmoothConformalMap g D) (hn : ∀ x ∈ s1_K, (fderiv ℝ g x).det < 0) :
 IsSmoothConformalMap (s1_J ∘ g) (s1_J '' D) ∧ (∀ x ∈ s1_K, 0 < (fderiv ℝ (s1_J ∘ g) x).det) ∧ ∀ x ∈
 s1_K, conformalDensity (s1_J ∘ g) =ᶠ[𝓝 x] conformalDensity g := by
 rcases hg.1 with ⟨U, uo, us, gu⟩; let J : s1_E →L[ℝ] s1_E := s1_J.toContinuousLinearMap; have fd :
  ∀ z ∈ U, fderiv ℝ (s1_J ∘ g) z = J.comp (fderiv ℝ g z) := (fun z hz => (s1_J.hasFDerivAt.comp z
  ((gu.contDiffAt (uo.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt).fderiv); have cd :
  J.det = -1 := (by
  have h0 : s1_J s1_e0 = s1_e0 := s1_C.injective (by simp [s1_J, s1_ce.1]); have h1 : s1_J s1_e1 =
   -s1_e1 := s1_C.injective (by simp [s1_J, s1_ce.2]); simpa [J, h0, h1, s1_ep] using s1_dt J);
  refine ⟨⟨⟨U, uo, us, s1_J.contDiff.comp_contDiffOn gu⟩, s1_J.injective.comp_injOn hg.2.1, by
  rw [image_comp, hg.2.2.1], fun x hx => (hg.2.2.2 x hx).imp fun c h => ⟨h.1, fun v => by
  simp [J, fd x (us hx), h.2 v]⟩⟩, fun x hx => by
  linarith [hn x hx, show (fderiv ℝ (s1_J ∘ g) x).det = -1 * (fderiv ℝ g x).det from cd ▸ (fd x (us
   hx) ▸ LinearMap.det_comp _ _)], fun x hx => mem_of_superset (uo.mem_nhds (us hx)) fun z hz =>
   congr_arg (· ^ 2) (by
   change ‖fderiv ℝ (s1_J ∘ g) z‖ = _; rw [fd z hz]; exact le_antisymm (opNorm_le_bound _
    (norm_nonneg _) fun v => by simp [J, (fderiv ℝ g z).le_opNorm v]) (opNorm_le_bound _
    (norm_nonneg _) fun v => by simpa [J] using (J.comp (fderiv ℝ g z)).le_opNorm v))⟩
private noncomputable def s1_G (f : s1_E → s1_E) (z : ℂ) : ℂ := s1_C (f (s1_C.symm z))
private noncomputable def s1_H (f : s1_E → s1_E) (z : ℂ) := s1_C (fderiv ℝ f (s1_C.symm z) s1_e0)
private theorem s1_hb (hg : IsSmoothConformalMap g D) (hp : ∀ x ∈ s1_K, 0 < (fderiv ℝ g x).det) : (∀
 z ∈ closedBall 0 1, HasDerivAt (s1_G g) (s1_H g z) z ∧ s1_H g z ≠ 0) ∧ ContDiffOn ℂ (⊤ : ℕ∞) (s1_G
 g) (ball 0 1) ∧ ContDiffOn ℂ (⊤ : ℕ∞) (s1_H g) (ball 0 1) ∧ ∃ V : Set ℂ, IsOpen V ∧ closedBall 0 1
 ⊆ V ∧ ContDiffOn ℝ 1 (s1_H g) V := by
 rcases hg.1 with ⟨U, uo, us, gu⟩; have cl : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → s1_C.symm z ∈
  s1_K := (fun hz => s1_mc.mpr ((s1_C.symm.norm_map _).trans_le (mem_closedBall_zero_iff.mp hz)));
  have hd : ∀ z ∈ closedBall 0 1, HasDerivAt (s1_G g) (s1_H g z) z ∧ s1_H g z ≠ 0 := (fun z hz => by
  have hx : s1_C.symm z ∈ s1_K := cl hz; have fn : ∀ h : ℂ, s1_C (fderiv ℝ g (s1_C.symm z)
   (s1_C.symm h)) = h * s1_H g z := (fun h => by
   change s1_C (fderiv ℝ g _ (h.re • s1_e0 + h.im • s1_e1)) = _; rw [map_add, map_smul, map_smul,
    s1_pd (hg.2.2.2 _ hx) (hp _ hx)]; simp only [map_add, map_smul, s1_ce]; exact Complex.ext (by
    simp [s1_H, s1_C]; ring) (by simp [s1_H, s1_C])); exact ⟨by
   simpa using (hasFDerivAt_iff_isLittleO_nhds_zero.mpr ((hasFDerivAt_iff_isLittleO_nhds_zero.mp
    (s1_C.hasFDerivAt.comp z (((s1_gb hg).2 _ hx).2.comp z s1_C.symm.hasFDerivAt))).congr_left fun h
    => congr_arg (s1_G g (z + h) - s1_G g z - ·) (by simpa using fn h)) : HasFDerivAt (s1_G g)
    (smulRight (1 : ℂ →L[ℂ] ℂ) (s1_H g z)) z).hasDerivAt, fun h0 => (s1_density_pos hg hx).ne' (by
   simp [s1_H] at h0; simp [s1_d0 hg hx, h0])⟩); have gt : ContDiffOn ℂ (⊤ : ℕ∞) (s1_G g) (ball 0 1)
  := DifferentiableOn.contDiffOn (fun z hz => (hd z (ball_subset_closedBall
  hz)).1.differentiableAt.differentiableWithinAt) isOpen_ball; exact ⟨hd, gt, (gt.deriv_of_isOpen
  isOpen_ball s1_ta).congr fun z hz => (hd z (ball_subset_closedBall hz)).1.deriv.symm, s1_C.symm
  ⁻¹' U, uo.preimage s1_C.symm.continuous, fun _ hz => us (cl hz), s1_C.contDiff.comp_contDiffOn
  (((gu.fderiv_of_isOpen uo (by norm_num)).comp s1_C.symm.contDiff.contDiffOn fun _ h =>
  h).clm_apply contDiffOn_const)⟩
private theorem s1_contDiff_top_unitDisk (hg : IsSmoothConformalMap g D) : ContDiffOn ℝ (⊤ : ℕ∞) g
 unitDisk := by have hs : ∀ {f : s1_E → s1_E} {Ω : Set s1_E}, IsSmoothConformalMap f Ω → (∀ x ∈
                 s1_K, 0 < (fderiv ℝ f x).det) → ContDiffOn ℝ (⊤ : ℕ∞) f unitDisk := (fun hf hp =>
                 (s1_C.symm.contDiff.comp_contDiffOn (((s1_hb hf hp).2.1.restrict_scalars ℝ).comp
                 s1_C.contDiff.contDiffOn fun _ => s1_cb.mpr)).congr fun _ _ => by simp [s1_G]);
                 exact (s1_sg hg).elim (hs hg) fun hn => (s1_J.symm.contDiff.comp_contDiffOn (hs
                 (s1_cc hg hn).1 (s1_cc hg hn).2.1)).congr fun _ _ => by simp
private theorem s1_contDiff_top_density (hg : IsSmoothConformalMap g D) : ContDiffOn ℝ (⊤ : ℕ∞)
 (conformalDensity g) unitDisk := by
 have hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ g x s1_e0) unitDisk :=
  ((s1_contDiff_top_unitDisk hg).fderiv_of_isOpen isOpen_ball s1_ta).clm_apply contDiffOn_const;
  exact (((hv.inner ℝ contDiffOn_const).pow 2).add ((hv.inner ℝ contDiffOn_const).pow 2)).congr fun
  _ hx => (s1_d0 hg (subset_closure hx)).trans (s1_nq _)
private theorem s1_jc (hg : IsSmoothConformalMap g D) : MeasurableSet unitDisk ∧ (∀ x ∈ unitDisk,
 HasFDerivWithinAt g (fderiv ℝ g x) unitDisk x) ∧ InjOn g unitDisk ∧ ∀ x ∈ unitDisk, |(fderiv ℝ g
 x).det| = conformalDensity g x := ⟨measurableSet_ball, fun x hx => ((s1_gb hg).2 x (subset_closure
 hx)).2.hasFDerivWithinAt, hg.2.1.mono subset_closure, fun x hx => s1_conformalLinear_abs_det (s1_cn
 (hg.2.2.2 x (subset_closure hx)))⟩
private theorem s1_lintegral_domain (hg : IsSmoothConformalMap g D) (F : EuclideanSpace ℝ (Fin 2) →
 ENNReal) : ∫⁻ y in D, F y = ∫⁻ x in unitDisk, ENNReal.ofReal (conformalDensity g x) * F (g x) := by
 obtain ⟨hm, hd, hi, hj⟩ := s1_jc hg; exact (hg.2.2.1 ▸
  lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm hd hi F).trans (setLIntegral_congr_fun
  hm fun x hx => by rw [hj x hx])
private theorem s1_integral_domain (hg : IsSmoothConformalMap g D) (F : EuclideanSpace ℝ (Fin 2) →
 ℝ) : ∫ y in D, F y = ∫ x in unitDisk, conformalDensity g x * F (g x) := by
 obtain ⟨hm, hd, hi, hj⟩ := s1_jc hg; exact (hg.2.2.1 ▸
  integral_image_eq_integral_abs_det_fderiv_smul volume hm hd hi F).trans (setIntegral_congr_fun hm
  fun x hx => by rw [hj x hx, smul_eq_mul])
private theorem s1_integrableOn_iff (hg : IsSmoothConformalMap g D) (F : EuclideanSpace ℝ (Fin 2) →
 ℝ) : IntegrableOn F D volume ↔ IntegrableOn (fun x => conformalDensity g x * F (g x)) unitDisk
 volume := by obtain ⟨hm, hd, hi, hj⟩ := s1_jc hg; exact (hg.2.2.1 ▸
               integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hd hi F).trans
               (integrableOn_congr_fun (fun x hx => by rw [hj x hx, smul_eq_mul]) hm)
private theorem s1_volume_unitDisk : volume unitDisk = ENNReal.ofReal Real.pi := by
 simp [unitDisk, volume_ball_fin_two]
private theorem s1_volume_domain (hg : IsSmoothConformalMap g D) : volume D = ENNReal.ofReal (∫ x in
 unitDisk, conformalDensity g x) := by
 rw [← setLIntegral_one D, s1_lintegral_domain hg, ofReal_integral_eq_lintegral_ofReal
  (((s1_continuousOn_density hg).integrableOn_compact s1_kc).mono_set subset_closure)
  ((ae_restrict_mem (measurableSet_ball : MeasurableSet unitDisk)).mono fun _ hx => (s1_density_pos
  hg (subset_closure hx)).le)]; simp
private theorem s1_rl (x v : s1_E) (s : ℝ) : HasDerivAt (fun r : ℝ => x + r • v) v s := by
 simpa using ((hasDerivAt_id s).smul_const v).const_add x
private theorem s1_ed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : s1_E → F} {x : s1_E}
 (hw : ContDiffAt ℝ 2 w x) : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ w z := (hw.eventually (by simp)).mono
 fun _ h => h.differentiableAt (by norm_num)
private theorem s1_f2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : s1_E → F} {x : s1_E}
 (hw : ContDiffAt ℝ 2 w x) (v : s1_E) : HasFDerivAt (fun z => fderiv ℝ w z v) ((apply ℝ F v).comp
 (fderiv ℝ (fderiv ℝ w) x)) x := (apply ℝ F v).hasFDerivAt.comp x ((hw.fderiv_right (by
 norm_num)).differentiableAt one_ne_zero).hasFDerivAt
private theorem s1_d2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : s1_E → F} {x v :
 s1_E} (hw : ContDiffAt ℝ 2 w x) {k : s1_E → F} {K : s1_E →L[ℝ] F} (he : (fun z => fderiv ℝ w z v)
 =ᶠ[𝓝 x] k) (hk : HasFDerivAt k K x) : fderiv ℝ (fderiv ℝ w) x v v = K v := by
 have h : fderiv ℝ (fun z => fderiv ℝ w z v) x v = fderiv ℝ k x v := congr_arg (fun L : s1_E →L[ℝ] F
  => L v) he.fderiv_eq; rwa [(s1_f2 hw v).fderiv, hk.fderiv] at h
private theorem s1_lc {u v : s1_E → ℝ} {x : s1_E} (h : u =ᶠ[𝓝 x] v) : planarLaplacian u x =
 planarLaplacian v x := by
 have hd : ∀ e : s1_E, deriv (fun s : ℝ => deriv (fun r : ℝ => u (x + r • e)) s) 0 = deriv (fun s :
  ℝ => deriv (fun r : ℝ => v (x + r • e)) s) 0 := (fun e => EventuallyEq.deriv_eq ((((by
  simpa using (s1_rl x e 0).continuousAt.tendsto : Tendsto (fun r : ℝ => x + r • e) (𝓝 0) (𝓝
   x))).eventually h.eventuallyEq_nhds).mono fun s hs => EventuallyEq.deriv_eq ((s1_rl x e
  s).continuousAt.tendsto.eventually hs))); exact congr_arg₂ (· + ·) (hd s1_e0) (hd s1_e1)
private theorem s1_lf {w : s1_E → ℝ} {x : s1_E} (hw : ContDiffAt ℝ 2 w x) : planarLaplacian w x =
 fderiv ℝ (fderiv ℝ w) x s1_e0 s1_e0 + fderiv ℝ (fderiv ℝ w) x s1_e1 s1_e1 := by
 have hd : ∀ v : s1_E, deriv (fun s : ℝ => deriv (fun r : ℝ => w (x + r • v)) s) 0 = fderiv ℝ
  (fderiv ℝ w) x v v := (fun v => by
  have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := (by
   simpa using (s1_rl x v 0).continuousAt.tendsto); have hf : HasFDerivAt (fun z => fderiv ℝ w z v)
   ((apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ w) x)) (x + (0 : ℝ) • v) := (by
   rw [zero_smul, add_zero]; exact s1_f2 hw v); have d2 : HasDerivAt ((fun z => fderiv ℝ w z v) ∘
   fun s : ℝ => x + s • v) (fderiv ℝ (fderiv ℝ w) x v v) 0 := (by
   simpa using hf.comp_hasDerivAt 0 (s1_rl x v 0)); exact (EventuallyEq.deriv_eq ((ht.eventually
   (s1_ed hw)).mono fun s hs => (hs.hasFDerivAt.comp_hasDerivAt s (s1_rl x v s)).deriv)).trans
   d2.deriv); exact congr_arg₂ (· + ·) (hd s1_e0) (hd s1_e1)
private theorem s1_hD {f : ℂ → ℂ} (hf : ContDiffOn ℂ (⊤ : ℕ∞) f (ball 0 1)) {z : ℂ} (hz : z ∈ ball 0
 1) : HasDerivAt f (deriv f z) z := ((hf.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
 s1_tn).hasDerivAt
private theorem s1_hC {f : ℂ → ℂ} (hf : ContDiffOn ℂ (⊤ : ℕ∞) f (ball 0 1)) {y : s1_E} (hy : y ∈
 unitDisk) : HasFDerivAt (fun u => f (s1_C u)) ((s1_R (deriv f (s1_C y))).comp
 s1_C.toContinuousLinearMap) y := ((s1_hD hf (s1_cb.mpr hy)).hasFDerivAt.restrictScalars ℝ).comp y
 s1_C.hasFDerivAt
private theorem s1_h2 {f : ℂ → ℂ} (hf : ContDiffOn ℂ (⊤ : ℕ∞) f (ball 0 1)) {x : s1_E} (hx : x ∈
 unitDisk) (v : s1_E) : HasFDerivAt (fun y => s1_C v * deriv f (s1_C y)) ((s1_R (s1_C v)).comp
 ((s1_R (deriv (deriv f) (s1_C x))).comp s1_C.toContinuousLinearMap)) x := ((s1_R (s1_C
 v)).hasFDerivAt.comp x (s1_hC (hf.deriv_of_isOpen isOpen_ball s1_ta) hx)).congr_of_eventuallyEq
 (Eventually.of_forall fun _ => mul_comm _ _)
private theorem s1_hc {f : ℂ → ℂ} (hd : ∀ w ∈ ball 0 1, HasDerivAt f 0 w) {z : ℂ} (hz : z ∈ ball 0
 1) : f z = f 0 := (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero (fun w hw => (hd w
 hw).differentiableAt.differentiableWithinAt) (fun w hw => by
 rw [fderivWithin_of_isOpen isOpen_ball hw, (hd w hw).hasFDerivAt.fderiv]; ext; simp) hz (by simp)
private theorem s1_di {L : s1_E →L[ℝ] s1_E} (hL : IsConformalLinearMap L) : ∃ α β : ℝ, α ^ 2 + β ^ 2
 = ‖L‖ ^ 2 ∧ L s1_e0 = α • s1_e0 + β • s1_e1 ∧ (L s1_e1 = (-β) • s1_e0 + α • s1_e1 ∨ L s1_e1 = β •
 s1_e0 + (-α) • s1_e1) := by
 obtain ⟨α, β, h, hd⟩ := s1_conformalLinear_dichotomy (s1_cn hL); exact ⟨α, β, h, hd.elim (fun p =>
  ⟨p.1, Or.inl p.2.1⟩) fun p => ⟨p.1, Or.inr p.2.1⟩⟩
private theorem s1_laplacian_comp (hg : IsSmoothConformalMap g D) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
 (hu : ContDiffOn ℝ 2 u D) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitDisk) : planarLaplacian (u ∘
 g) x = conformalDensity g x * planarLaplacian u (g x) := by
 have cu : ContDiffAt ℝ 2 u (g x) := hu.contDiffAt ((s1_isOpen_domain hg).mem_nhds (hg.2.2.1 ▸ ⟨x,
  hx, rfl⟩)); have cg : ContDiffAt ℝ 2 g x := ((s1_gb hg).2 x (subset_closure hx)).1; have ch : ∀ v
  : s1_E, fderiv ℝ (fderiv ℝ (u ∘ g)) x v v = fderiv ℝ u (g x) (fderiv ℝ (fderiv ℝ g) x v v) +
  fderiv ℝ (fderiv ℝ u) (g x) (fderiv ℝ g x v) (fderiv ℝ g x v) := (fun v => s1_d2 (cu.comp x cg)
  ((cg.continuousAt.eventually (s1_ed cu)).mp ((s1_ed cg).mono fun z h2 h1 => congr_arg (· v)
  (h1.hasFDerivAt.comp z h2.hasFDerivAt).fderiv)) ((((cu.fderiv_right (by
  norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp x ((s1_gb hg).2 x (subset_closure
  hx)).2).clm_apply (s1_f2 cg v))); have hs : ∀ {f : s1_E → s1_E} {Ω : Set s1_E},
  IsSmoothConformalMap f Ω → (∀ y ∈ s1_K, 0 < (fderiv ℝ f y).det) → fderiv ℝ (fderiv ℝ f) x s1_e0
  s1_e0 + fderiv ℝ (fderiv ℝ f) x s1_e1 s1_e1 = 0 := (fun {f _} hf hp => s1_C.injective (by
  have gt : ContDiffOn ℂ (⊤ : ℕ∞) (s1_G f) (ball 0 1) := (s1_hb hf hp).2.1; have hr : ∀ v : s1_E,
   fderiv ℝ (fderiv ℝ f) x v v = s1_C.symm (deriv (deriv (s1_G f)) (s1_C x) * s1_C v ^ 2) := (fun v
   => (s1_d2 ((s1_gb hf).2 x (subset_closure hx)).1 (mem_of_superset (isOpen_ball.mem_nhds hx) fun y
   hy => congr_arg (fun L : s1_E →L[ℝ] s1_E => L v) ((s1_C.symm.hasFDerivAt.comp y (s1_hC gt
   hy)).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [s1_G])).fderiv)
   (s1_C.symm.hasFDerivAt.comp x (s1_h2 gt hx v))).trans (congr_arg s1_C.symm (by
   change s1_C v * _ * _ = _; ring))); simp [hr s1_e0, hr s1_e1, s1_ce])); have g0 : fderiv ℝ
  (fderiv ℝ g) x s1_e0 s1_e0 + fderiv ℝ (fderiv ℝ g) x s1_e1 s1_e1 = 0 := (s1_sg hg).elim (hs hg)
  fun hn => by obtain ⟨hg', hp', _⟩ := s1_cc hg hn; have hL : HasFDerivAt (fun z =>
                s1_J.toContinuousLinearMap.comp (fderiv ℝ g z)) ((compL ℝ s1_E s1_E s1_E
                s1_J.toContinuousLinearMap).comp (fderiv ℝ (fderiv ℝ g) x)) x := (compL ℝ s1_E s1_E
                s1_E s1_J.toContinuousLinearMap).hasFDerivAt.comp x ((cg.fderiv_right (by
                norm_num)).differentiableAt one_ne_zero).hasFDerivAt; have ev : fderiv ℝ (s1_J ∘ g)
                =ᶠ[𝓝 x] fun z => s1_J.toContinuousLinearMap.comp (fderiv ℝ g z) := (s1_ed cg).mono
                fun z hz => (s1_J.hasFDerivAt.comp z hz.hasFDerivAt).fderiv
               have hc : ∀ v : s1_E, fderiv ℝ (fderiv ℝ (s1_J ∘ g)) x v v = s1_J (fderiv ℝ (fderiv ℝ
                g) x v v) := (fun _ => by rw [ev.fderiv_eq, hL.fderiv]; rfl); exact s1_J.injective
                (by rw [map_add, map_zero, ← hc s1_e0, ← hc s1_e1]; exact hs hg' hp')
 rw [s1_lf (cu.comp x cg), ch s1_e0, ch s1_e1, s1_lf cu]; let H : s1_E →L[ℝ] s1_E →L[ℝ] ℝ := fderiv
  ℝ (fderiv ℝ u) (g x); suffices hH : H (fderiv ℝ g x s1_e0) (fderiv ℝ g x s1_e0) + H (fderiv ℝ g x
  s1_e1) (fderiv ℝ g x s1_e1) = conformalDensity g x * (H s1_e0 s1_e0 + H s1_e1 s1_e1) by
  linarith [show (fderiv ℝ u (g x)) _ + (fderiv ℝ u (g x)) _ = (0 : ℝ) by
   rw [← map_add, g0, map_zero]]
 have he : ∀ u v : ℝ, H (u • s1_e0 + v • s1_e1) (u • s1_e0 + v • s1_e1) = u ^ 2 * H s1_e0 s1_e0 + u
  * v * (H s1_e0 s1_e1 + H s1_e1 s1_e0) + v ^ 2 * H s1_e1 s1_e1 := (fun _ _ => by
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
   smul_eq_mul]; ring); rcases s1_di (hg.2.2.2 x (subset_closure hx)) with ⟨α, β, ab, h0, h1 | h1⟩
  <;> simp only [h0, h1, he, conformalDensity, ← ab] <;> ring
private theorem s1_inv_density_laplacian_cont (hg : IsSmoothConformalMap g D) : ∃ q : EuclideanSpace
 ℝ (Fin 2) → ℝ, ContinuousOn q (closure unitDisk) ∧ ∀ x ∈ unitDisk, planarLaplacian (fun z =>
 (conformalDensity g z)⁻¹) x = q x := by
 have hs : ∀ {f : s1_E → s1_E} {Ω : Set s1_E}, IsSmoothConformalMap f Ω → (∀ x ∈ s1_K, 0 < (fderiv ℝ
  f x).det) → ∃ q : s1_E → ℝ, ContinuousOn q s1_K ∧ ∀ x ∈ unitDisk, planarLaplacian (fun z =>
  (conformalDensity f z)⁻¹) x = q x := fun {f _} hf hp => by
  obtain ⟨dG, _, t1, V, vo, vs, v1⟩ := s1_hb hf hp; have c2 : ContinuousOn (fun x => fderiv ℝ (s1_H
   f) (s1_C x) 1) s1_K := ((((v1.continuousOn_fderiv_of_isOpen vo le_rfl).clm_apply
   continuousOn_const).mono vs).comp s1_C.continuous.continuousOn fun _ hx =>
   mem_closedBall_zero_iff.mpr (s1_C.norm_map _ ▸ s1_mc.mp hx)); refine ⟨fun x => 4 * ‖fderiv ℝ
   (s1_H f) (s1_C x) 1‖ ^ 2 / conformalDensity f x ^ 2, (continuousOn_const.mul
   ((continuous_norm.comp_continuousOn c2).pow 2)).div ((s1_continuousOn_density hf).pow 2) fun _ hx
   => pow_ne_zero 2 (s1_density_pos hf hx).ne', fun x hx => ?_⟩; let p : ℂ → ℂ := (fun z => (s1_H f
   z)⁻¹); have pt : ContDiffOn ℂ (⊤ : ℕ∞) p (ball 0 1) := (t1.inv fun w hw => (dG w
   (ball_subset_closedBall hw)).2); have hne : (fun y => (conformalDensity f y)⁻¹) =ᶠ[𝓝 x] fun y =>
   inner ℝ (p (s1_C y)) (p (s1_C y)) := (mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy => by
   change (conformalDensity f y)⁻¹ = _; simp [p, s1_H, s1_d0 hf (subset_closure hy)])
  have pc : ContDiffAt ℝ 2 (fun y => p (s1_C y)) x := (((pt.restrict_scalars ℝ).of_le
   (WithTop.coe_le_coe.mpr le_top)).contDiffAt (isOpen_ball.mem_nhds (s1_cb.mpr hx))).comp x
   s1_C.contDiff.contDiffAt; have dr : ∀ v : s1_E, fderiv ℝ (fderiv ℝ (fun y => inner ℝ (p (s1_C y))
   (p (s1_C y)))) x v v = 2 * (inner ℝ (p (s1_C x)) (s1_C v ^ 2 * deriv (deriv p) (s1_C x)) + ‖s1_C
   v * deriv p (s1_C x)‖ ^ 2) := fun v => (s1_d2 (pc.inner ℝ pc) (mem_of_superset
   (isOpen_ball.mem_nhds hx) fun y hy => by
   refine (congr_arg (· v) ((s1_hC pt hy).inner ℝ (s1_hC pt hy)).fderiv).trans ?_; change inner ℝ (p
    (s1_C y)) (s1_C v * deriv p (s1_C y)) + inner ℝ (s1_C v * deriv p (s1_C y)) (p (s1_C y)) = _; rw
    [real_inner_comm (s1_C v * _), ← two_mul])
   (((s1_hC pt hx).inner ℝ (s1_h2 pt hx v)).const_mul 2)).trans (by
   change 2 * (inner ℝ (p (s1_C x)) (s1_C v * deriv (deriv p) (s1_C x) * s1_C v) + inner ℝ (s1_C v *
    deriv p (s1_C x)) (s1_C v * deriv p (s1_C x))) = _; rw [real_inner_self_eq_norm_sq, show s1_C v
    * deriv (deriv p) (s1_C x) * s1_C v = s1_C v ^ 2 * deriv (deriv p) (s1_C x) by ring])
  have s0 : planarLaplacian (fun z => (conformalDensity f z)⁻¹) x = 4 * ‖deriv p (s1_C x)‖ ^ 2 :=
   (by rw [s1_lc hne, s1_lf (pc.inner ℝ pc), dr s1_e0, dr s1_e1, s1_ce.1, s1_ce.2]; simp only
        [one_mul, one_pow, Complex.I_sq, neg_one_mul, norm_mul, Complex.norm_I, inner_neg_right];
        ring); have hz : s1_C x ∈ ball 0 1 := s1_cb.mpr hx; have hd1 : HasDerivAt (s1_H f) (deriv
   (s1_H f) (s1_C x)) (s1_C x) := s1_hD t1 hz; rw [s0, (hd1.fun_inv (dG _ (ball_subset_closedBall
   hz)).2).deriv, ← show fderiv ℝ (s1_H f) (s1_C x) 1 = deriv (s1_H f) (s1_C x) by
   simp [(hd1.hasFDerivAt.restrictScalars ℝ).fderiv], norm_div, norm_neg, norm_pow, div_pow, show
    ‖s1_H f (s1_C x)‖ ^ 2 = conformalDensity f x by
    simp [s1_H, s1_d0 hf (subset_closure hx)], ← mul_div_assoc]
 exact (s1_sg hg).elim (hs hg) fun hn => let c := s1_cc hg hn; (hs c.1 c.2.1).imp fun _ h => ⟨h.1,
  fun x hx => (s1_lc ((c.2.2 x (subset_closure hx)).symm.mono fun _ => congr_arg Inv.inv)).trans
  (h.2 x hx)⟩
private theorem s1_dp (hg : IsSmoothConformalMap g D) (hp : ∀ x ∈ s1_K, 0 < (fderiv ℝ g x).det) :
 ContinuousOn (fderiv ℝ fun x => ‖fderiv ℝ g x s1_e0‖ ^ 2) s1_K ∧ ∀ x ∈ s1_K, HasFDerivAt
 (conformalDensity g) (fderiv ℝ (fun y => ‖fderiv ℝ g y s1_e0‖ ^ 2) x) x := by
 rcases hg.1 with ⟨U, uo, us, gu⟩; let a : s1_E → s1_E := (fun x => fderiv ℝ g x s1_e0); let ρ₀ :
  s1_E → ℝ := (fun x => ‖a x‖ ^ 2); let w : s1_E → s1_E := (fun x => fderiv ℝ g x s1_e1 + inner ℝ (a
  x) s1_e1 • s1_e0 - inner ℝ (a x) s1_e0 • s1_e1); have f1 : ContDiffOn ℝ 1 (fderiv ℝ g) U :=
  gu.fderiv_of_isOpen uo (by norm_num); have hi : ∀ e : s1_E, ContDiffOn ℝ 1 (fun x => inner ℝ (a x)
  e) U := (fun _ => (f1.clm_apply contDiffOn_const).inner ℝ contDiffOn_const); have w1 : ContDiffOn
  ℝ 1 w U := ((f1.clm_apply contDiffOn_const).add ((hi s1_e1).smul contDiffOn_const)).sub ((hi
  s1_e0).smul contDiffOn_const); have r1 : ContDiffOn ℝ 1 ρ₀ U := ((((hi s1_e0).pow 2).add ((hi
  s1_e1).pow 2)).congr fun _ _ => s1_nq _); have lp : ∀ x : s1_E, |conformalScale g x - ‖a x‖| ≤ ‖w
  x‖ := fun x => by
  let Lc : s1_E →L[ℝ] s1_E := s1_M (s1_C (a x)); have h1 : Lc s1_e1 = (-inner ℝ (a x) s1_e1) • s1_e0
   + inner ℝ (a x) s1_e0 • s1_e1 := s1_C.injective (by
   simp only [Lc, s1_ma, s1_C.apply_symm_apply, map_add, map_smul, s1_ce]; apply Complex.ext <;>
    simp [s1_C]); have Lo : ‖Lc‖ = ‖a x‖ := le_antisymm (Lc.opNorm_le_bound (norm_nonneg _) fun _ =>
   by simp [Lc, s1_mn]) (by simpa [Lc, s1_mn, s1_ep.1] using Lc.le_opNorm s1_e0); refine Lo ▸
   (abs_norm_sub_norm_le (fderiv ℝ g x) Lc).trans ((fderiv ℝ g x - Lc).opNorm_le_bound (norm_nonneg
   _) fun v => ?_); rw [show (fderiv ℝ g x - Lc) v = inner ℝ v s1_e1 • w x by
   conv_lhs => rw [s1_dc v]
   simp only [FunLike.coe_sub, Pi.sub_apply, map_add, map_smul, h1, Lc, s1_ma, s1_ce.1, mul_one,
    s1_C.symm_apply_apply, a, w]; module, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (by simpa [s1_ep.2.1] using abs_real_inner_le_norm v s1_e1)
   (norm_nonneg _)
 have w0 : ∀ x ∈ s1_K, w x = 0 := (fun x hx => by
  simp only [w, s1_pd (hg.2.2.2 x hx) (hp x hx)]; module); refine ⟨(r1.continuousOn_fderiv_of_isOpen
  uo le_rfl).mono us, fun ζ hζ => ?_⟩; have wd : HasFDerivAt w (fderiv ℝ w ζ) ζ := ((w1.contDiffAt
  (uo.mem_nhds (us hζ))).differentiableAt one_ne_zero).hasFDerivAt; have sb : ∀ d : s1_E, ‖d‖ ≤ 4⁻¹
  → fderiv ℝ w ζ (d - (2⁻¹ : ℝ) • ζ) = 0 := (fun d hd => by
  let u : s1_E := d - (2⁻¹ : ℝ) • ζ; have hm : ∀ t ∈ Icc (0 : ℝ) 1, ζ + t • u ∈ s1_K := (fun t ⟨t0,
   t1⟩ => s1_mc.mpr ((show ζ + t • u = (1 - t / 2) • ζ + t • d by simp only [u]; module) ▸
   (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                                abs_of_nonneg (by linarith), abs_of_nonneg t0]; nlinarith [s1_mc.mp
                                hζ]))); have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
   uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩; have wz : HasFDerivAt w (fderiv ℝ w ζ) (ζ +
   (0 : ℝ) • u) := (by rwa [zero_smul, add_zero]); exact ((wz.comp_hasDerivAt 0 (s1_rl ζ u
   0)).hasDerivWithinAt.derivWithin hu).symm.trans (((hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1)
   (0 : s1_E)).congr (f₁ := w ∘ fun t : ℝ => ζ + t • u) (fun t ht => w0 _ (hm t ht)) (by
   simp [w0 ζ hζ])).derivWithin hu)); have fz : fderiv ℝ w ζ = 0 := ext fun v => by
  let s : ℝ := (4 * (‖v‖ + 1))⁻¹; have h0 : fderiv ℝ w ζ ((2⁻¹ : ℝ) • ζ) = 0 := neg_eq_zero.mp (by
   simpa using sb 0 (by norm_num)); exact (smul_eq_zero.mp (by
   simpa [map_sub, map_smul, h0] using sb (s • v) (by
   rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < s)]; exact (inv_mul_le_iff₀ (by
    positivity)).mpr (by linarith [norm_nonneg v])) :
   s • fderiv ℝ w ζ v = 0)).resolve_left (by positivity)
 let C : ℝ := 2 * (‖fderiv ℝ g ζ‖ + 1); have bd : ∀ᶠ x in 𝓝 ζ, ‖conformalDensity g x - ρ₀ x‖ ≤ C *
  ‖w x‖ := (((f1.continuousOn.continuousAt (uo.mem_nhds (us hζ))).norm.eventually (ge_mem_nhds
  (lt_add_one _))).mono fun x hx => by
  have nn : 0 ≤ conformalScale g x + ‖a x‖ := add_nonneg (norm_nonneg (fderiv ℝ g x)) (norm_nonneg
   _); rw [Real.norm_eq_abs, show conformalDensity g x - ρ₀ x = (conformalScale g x - ‖a x‖) *
   (conformalScale g x + ‖a x‖) by
   change conformalScale g x ^ 2 - ‖a x‖ ^ 2 = _; ring, abs_mul, abs_of_nonneg nn, mul_comm C];
   exact mul_le_mul (lp x) (by change ‖fderiv ℝ g x‖ + _ ≤ 2 * _; linarith [show ‖a x‖ ≤ ‖fderiv ℝ g
                                x‖ by simpa [a, s1_ep.1] using (fderiv ℝ g x).le_opNorm s1_e0]) nn
   (norm_nonneg _)); have wo : w =o[𝓝 ζ] fun x => x - ζ := (by
  have h0 : HasFDerivAt w 0 ζ := fz ▸ wd; simpa [w0 ζ hζ] using h0.isLittleO)
 exact hasFDerivAt_iff_isLittleO.mpr ((((Asymptotics.IsBigO.of_bound C bd).trans_isLittleO wo).add
  ((r1.contDiffAt (uo.mem_nhds (us hζ))).differentiableAt
  one_ne_zero).hasFDerivAt.isLittleO).congr_left fun _ => by rw [s1_d0 hg hζ]; ring)
private theorem s1_density_fderiv_cont (hg : IsSmoothConformalMap g D) : ∃ K : EuclideanSpace ℝ (Fin
 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ), ContinuousOn K (closure unitDisk) ∧ ∀ x ∈ closure
 unitDisk, HasFDerivAt (conformalDensity g) (K x) x := (s1_sg hg).elim (fun hp => ⟨_, (s1_dp hg
 hp).1, (s1_dp hg hp).2⟩) fun hn => by
 obtain ⟨g', p', ev⟩ := s1_cc hg hn; exact ⟨_, (s1_dp g' p').1, fun x hx => ((s1_dp g' p').2 x
  hx).congr_of_eventuallyEq (ev x hx).symm⟩
private theorem s1_inv_density_fderiv_cont (hg : IsSmoothConformalMap g D) : ∃ G : EuclideanSpace ℝ
 (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ), ContinuousOn G (closure unitDisk) ∧ ∀ x ∈ closure
 unitDisk, HasFDerivAt (fun z => (conformalDensity g z)⁻¹) (G x) x := by
 obtain ⟨K, kc, kd⟩ := s1_density_fderiv_cont hg; have hc : ContinuousOn (fun x =>
  -((conformalDensity g x ^ 2)⁻¹ • K x)) s1_K := ((((s1_continuousOn_density hg).pow 2).inv₀ fun _
  hx => pow_ne_zero 2 (s1_density_pos hg hx).ne').smul kc).neg; exact ⟨_, hc, fun x hx =>
  ((hasDerivAt_inv (s1_density_pos hg hx).ne').hasFDerivAt.comp x (kd x hx)).congr_fderiv (ext fun v
  => by change K x v * -_ = -(_ * K x v); ring)⟩
private theorem s1_sp (hg : IsSmoothConformalMap g D) (hp : ∀ x ∈ s1_K, 0 < (fderiv ℝ g x).det) (bd
 : ∀ ζ ∈ frontier unitDisk, fderiv ℝ (fun z => (conformalDensity g z)⁻¹) ζ ζ = 0) :
 IsEuclideanSimilarity g := by
 let G₁ : ℂ → ℂ := s1_H g; let G₂ : ℂ → ℂ := (fun z => fderiv ℝ G₁ z 1); obtain ⟨dG, _, t1, V, vo,
  vs, v1⟩ := s1_hb hg hp; have f1 : ContinuousOn (fderiv ℝ G₁) (closedBall 0 1) :=
  (v1.continuousOn_fderiv_of_isOpen vo le_rfl).mono vs; have d1 : ∀ z ∈ ball 0 1, ∀ w : ℂ, fderiv ℝ
  G₁ z w = deriv G₁ z * w := (fun z hz w => by
  have hd : HasDerivAt G₁ (deriv G₁ z) z := s1_hD t1 hz; rw [(hd.hasFDerivAt.restrictScalars
   ℝ).fderiv]; simp [mul_comm]); have e2 : ∀ z ∈ ball 0 1, G₂ z = deriv G₁ z := (fun z hz => by
  simpa using d1 z hz 1); let k : ℂ → ℂ := (fun z => z * G₂ z / G₁ z); have kc : ContinuousOn k
  (closedBall 0 1) := ((continuousOn_id.mul (f1.clm_apply continuousOn_const)).div
  (v1.continuousOn.mono vs) fun u hu => (dG u hu).2); have kd : DifferentiableOn ℂ k (ball 0 1) :=
  ((differentiableOn_id.mul (((t1.deriv_of_isOpen isOpen_ball s1_ta).differentiableOn s1_tn).congr
  e2)).div (t1.differentiableOn s1_tn) fun u hu => (dG u (ball_subset_closedBall hu)).2); have kb :
  ∀ ζ ∈ sphere 0 1, (k ζ).re = 0 := (fun ζ hζ => by
  let x : s1_E := s1_C.symm ζ; have xf : x ∈ frontier unitDisk := (by
   simpa [unitDisk, frontier_ball (0 : s1_E) one_ne_zero, x] using hζ); let ρ₀ : s1_E → ℝ := (fun y
   => inner ℝ (G₁ (s1_C y)) (G₁ (s1_C y))); have r0 : fderiv ℝ ρ₀ x x = 0 := (by
   have h1 : fderiv ℝ ((fun r : ℝ => r⁻¹) ∘ conformalDensity g) x x = 0 := bd x xf; rw
    [((hasDerivAt_inv (s1_density_pos hg xf.1).ne').hasFDerivAt.comp x ((s1_dp hg hp).2 x
    xf.1)).fderiv] at h1; exact (mul_eq_zero.mp (show fderiv ℝ ρ₀ x x * -(conformalDensity g x ^
    2)⁻¹ = 0 by
    rwa [show ρ₀ = fun y => ‖fderiv ℝ g y s1_e0‖ ^ 2 from funext fun _ => by
     simp [ρ₀, G₁, s1_H]])).resolve_right (by simp [(s1_density_pos hg xf.1).ne'])); have dz :
   HasFDerivAt G₁ (fderiv ℝ G₁ ζ) (s1_C x) := (s1_C.apply_symm_apply ζ).symm ▸ ((v1.contDiffAt
   (vo.mem_nhds (vs (sphere_subset_closedBall hζ)))).differentiableAt one_ne_zero).hasFDerivAt; have
   hd1 : HasFDerivAt (fun y => G₁ (s1_C y)) ((fderiv ℝ G₁ ζ).comp s1_C.toContinuousLinearMap) x :=
   dz.comp x s1_C.hasFDerivAt; have fq : fderiv ℝ G₁ ζ ζ = ζ * G₂ ζ := sub_eq_zero.mp
   (EqOn.of_subset_closure (g := fun _ => (0 : ℂ)) (fun u hu => sub_eq_zero.mpr (by
   rw [d1 u hu ζ]; change _ = ζ * G₂ u; rw [e2 u hu, mul_comm])) ((f1.clm_apply
   continuousOn_const).sub (continuousOn_const.mul (f1.clm_apply continuousOn_const)))
   continuousOn_const ball_subset_closedBall (by rw [closure_ball (0 : ℂ) one_ne_zero])
   (sphere_subset_closedBall hζ)); have hi : inner ℝ (G₁ ζ) (ζ * G₂ ζ) + inner ℝ (ζ * G₂ ζ) (G₁ ζ) =
   0 := (by have h : fderiv ℝ ρ₀ x x = inner ℝ (G₁ (s1_C x)) (fderiv ℝ G₁ ζ (s1_C x)) + inner ℝ
             (fderiv ℝ G₁ ζ (s1_C x)) (G₁ (s1_C x)) := (by rw [(hd1.inner ℝ hd1).fderiv]; rfl); rwa
             [r0, show s1_C x = ζ from s1_C.apply_symm_apply ζ, fq, eq_comm] at h); simp only
   [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hi; change (ζ * G₂ ζ / G₁
   ζ).re = 0; rw [Complex.div_re, ← add_div, show (ζ * G₂ ζ).re * (G₁ ζ).re + (ζ * G₂ ζ).im * (G₁
   ζ).im = 0 by simp only [Complex.mul_re]; linarith, zero_div]); have hre : ∀ w ∈ ball 0 1, ∀ σ :
  ℝ, σ * (k w).re ≤ 0 := fun w hw σ => by
  have hr : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw); have hb : ∀ n : ℕ, Real.exp ((n :
   ℝ) * (σ * (k w).re)) ≤ (1 - ‖w‖)⁻¹ := fun n => le_of_mul_le_mul_left (a := 2 * Real.pi) (by
   simpa [Complex.norm_exp, abs_of_pos Real.pi_pos, mul_assoc] using
    (DiffContOnCl.circleIntegral_sub_inv_smul (E := ℂ) ⟨(kd.const_mul ((n : ℝ) * σ : ℂ)).cexp,
    ((kc.const_mul _).cexp).mono closure_ball_subset_closedBall⟩ hw ▸
    circleIntegral.norm_integral_le_of_norm_le_const (E := ℂ) zero_le_one (fun ζ hζ => by
   have hs : ζ ∈ sphere 0 1 := (by simpa using hζ); simpa [Complex.norm_exp, kb ζ hs] using
    inv_anti₀ hr (by simpa [mem_sphere_zero_iff_norm.mp hs] using norm_sub_norm_le ζ w)) :
   ‖(2 * Real.pi * Complex.I : ℂ) • Complex.exp (((n : ℝ) * σ : ℂ) * k w)‖ ≤
   2 * Real.pi * 1 * (1 - ‖w‖)⁻¹)) (by positivity)
  refine (le_of_not_gt fun lt => ?_); obtain ⟨n, hn⟩ := exists_nat_gt (Real.log (1 - ‖w‖)⁻¹ / (σ *
   (k w).re)); exact not_lt_of_ge (hb n) (Real.exp_log (inv_pos.mpr hr) ▸ Real.exp_lt_exp.mpr
   ((div_lt_iff₀ lt).mp hn))
 have k0 : ∀ z ∈ ball 0 1, k z = 0 := fun z hz => (s1_hc (fun w hw => by
  have kw : HasDerivAt k (deriv k w) w := ((kd w hw).differentiableAt (isOpen_ball.mem_nhds
   hw)).hasDerivAt; have hd : ∀ c : ℂ, (c * deriv k w).re = 0 := fun c => by
   have ev : (fun u => (k u).re) =ᶠ[𝓝 w] fun _ => 0 := mem_of_superset (isOpen_ball.mem_nhds hw) fun
    u hu => le_antisymm (by simpa using hre u hu 1) (by linarith [hre u hu (-1)])
   have h1 : fderiv ℝ (Complex.reCLM ∘ k) w c = 0 := (by
    change fderiv ℝ (fun u => (k u).re) w c = 0; rw [ev.fderiv_eq]; simp); rwa
    [(Complex.reCLM.hasFDerivAt.comp w (kw.hasFDerivAt.restrictScalars ℝ)).fderiv] at h1
  exact kw.congr_deriv (Complex.ext (by simpa using hd 1) (by simpa using hd Complex.I)))
  hz).trans (by simp [k])
 have z2 : ∀ u ∈ ball 0 1, u ≠ 0 → deriv G₁ u = 0 := (fun u hu h0 => (e2 u hu).symm.trans
  ((mul_eq_zero.mp ((div_eq_zero_iff.mp (k0 u hu)).resolve_right (dG u (ball_subset_closedBall
  hu)).2)).resolve_left h0)); have c1 : ∀ z ∈ ball 0 1, G₁ z = G₁ 0 := (fun z hz => s1_hc (fun w hw
  => (s1_hD t1 hw).congr_deriv (by
  rcases eq_or_ne w 0 with rfl | h; exacts [tendsto_nhds_unique_of_eventuallyEq
   (((t1.deriv_of_isOpen isOpen_ball s1_ta).continuousOn.continuousAt (isOpen_ball.mem_nhds
   hw)).continuousWithinAt (s := {0}ᶜ)) tendsto_const_nhds (eventually_nhdsWithin_iff.mpr
   (mem_of_superset (isOpen_ball.mem_nhds hw) z2)), z2 w hw h])) hz); have gl : EqOn g (fun x =>
  s1_M (G₁ 0) x + g 0) unitDisk := (fun x hx => s1_C.injective (by
  have he : s1_G g (s1_C x) - G₁ 0 * s1_C x = s1_G g 0 - G₁ 0 * 0 := s1_hc (f := fun u => s1_G g u -
   G₁ 0 * u) (fun w hw => ((dG w (ball_subset_closedBall hw)).1.fun_sub ((hasDerivAt_id w).const_mul
   (G₁ 0))).congr_deriv (by rw [mul_one, sub_eq_zero]; exact c1 w hw)) (s1_cb.mpr hx); simp only
   [s1_G, s1_C.symm_apply_apply, map_zero, mul_zero, sub_zero] at he; rw [map_add, s1_ma,
   s1_C.apply_symm_apply, eq_add_of_sub_eq' he])); obtain ⟨R, O, r, lo⟩ :=
  (s1_isConformalLinearMap_iff (s1_M _)).mp ⟨‖G₁ 0‖, norm_pos_iff.mpr (dG 0 (by simp)).2, s1_mn (G₁
  0)⟩; exact ⟨R, O, g 0, r, fun x m => (gl.of_subset_closure (s1_gb hg).1 ((s1_M _).continuous.add
  continuous_const).continuousOn subset_closure rfl.subset m).trans (by rw [lo x])⟩
private theorem s1_similarity_of_zero_radial_deriv (hg : IsSmoothConformalMap g D) (hbdry : ∀ ζ ∈
 frontier unitDisk, fderiv ℝ (fun z => (conformalDensity g z)⁻¹) ζ ζ = 0) : IsEuclideanSimilarity g
 := (s1_sg hg).elim (fun hp => s1_sp hg hp hbdry) fun hn => by
 obtain ⟨hg', hp', ev⟩ := s1_cc hg hn; obtain ⟨R, O, b, hR, ge⟩ := s1_sp hg' hp' fun ζ hζ => by
  have he : (fun z => (conformalDensity (s1_J ∘ g) z)⁻¹) =ᶠ[𝓝 ζ] fun z => (conformalDensity g z)⁻¹
   := (ev ζ hζ.1).mono fun _ => congr_arg Inv.inv
  rw [he.fderiv_eq]; exact hbdry ζ hζ
 exact ⟨R, O.trans s1_J.symm, s1_J.symm b, hR, fun x hx => by
  simpa [map_add, map_smul] using congr_arg s1_J.symm (ge x hx)⟩
private theorem s1_sf (R : ℝ) (O : s1_E ≃ₗᵢ[ℝ] s1_E) (b x : s1_E) : fderiv ℝ (fun z => R • O z + b)
 x = R • O.toContinuousLinearMap := ((O.hasFDerivAt.const_smul R).add_const b).fderiv
private noncomputable def s1_Q (R ε : ℝ) (z : ℂ) : ℂ := R * z + ε / 2 * z ^ 2
private theorem s1_qC (R ε : ℝ) (x : s1_E) : s1_C (quadraticConformalMap R ε x) = s1_Q R ε (s1_C x)
 := by change s1_C ((R * inner ℝ x s1_e0 + ε / 2 * (inner ℝ x s1_e0 ^ 2 - inner ℝ x s1_e1 ^ 2)) •
        s1_e0 + (R * inner ℝ x s1_e1 + ε * inner ℝ x s1_e0 * inner ℝ x s1_e1) • s1_e1) = _; rw
        [map_add, map_smul, map_smul, s1_ce.1, s1_ce.2]; exact Complex.ext (by
        simp [s1_C, s1_Q, sq]) (by simp [s1_C, s1_Q, sq]; ring)
private theorem s1_qn (R ε : ℝ) (x v : s1_E) : ‖fderiv ℝ (quadraticConformalMap R ε) x v‖ = ‖(R : ℂ)
 + (ε : ℂ) * s1_C x‖ * ‖v‖ := by
 have hQ : HasDerivAt (s1_Q R ε) ((R : ℂ) + (ε : ℂ) * s1_C x) (s1_C x) := (((hasDerivAt_id (s1_C
  x)).const_mul (R : ℂ)).add ((hasDerivAt_pow 2 (s1_C x)).const_mul ((ε : ℂ) / 2))).congr_deriv (by
  ring); rw [show quadraticConformalMap R ε = s1_C.symm ∘ s1_Q R ε ∘ s1_C from funext fun _ =>
  s1_C.injective (by simp [s1_qC]), (s1_C.symm.hasFDerivAt.comp x ((hQ.hasFDerivAt.restrictScalars
  ℝ).comp x s1_C.hasFDerivAt)).fderiv]; exact s1_mn _ v
private theorem s1_qb {R ε : ℝ} (hε : |ε| < R) {x : s1_E} (hx : x ∈ s1_K) : R - |ε| ≤ ‖(R : ℂ) + (ε
 : ℂ) * s1_C x‖ ∧ ‖(R : ℂ) + (ε : ℂ) * s1_C x‖ ≤ R + |ε| := by
 have hR : ‖(R : ℂ)‖ = R := (by simp [abs_of_pos ((abs_nonneg ε).trans_lt hε)]); have h1 : ‖(ε : ℂ)
  * s1_C x‖ ≤ |ε| := (by simpa using mul_le_of_le_one_right (abs_nonneg ε) (s1_mc.mp hx)); have hlo
  : ‖(R : ℂ)‖ - ‖(ε : ℂ) * s1_C x‖ ≤ ‖(R : ℂ) + (ε : ℂ) * s1_C x‖ := (by
  simpa using norm_sub_norm_le (R : ℂ) (-((ε : ℂ) * s1_C x))); exact ⟨by linarith, by
  linarith [norm_add_le (R : ℂ) ((ε : ℂ) * s1_C x)]⟩
private theorem s1_quadratic_isSmoothConformal {R ε : ℝ} (hε : |ε| < R) : IsSmoothConformalMap
 (quadraticConformalMap R ε) (quadraticConformalMap R ε '' unitDisk) := by
 refine ⟨⟨univ, isOpen_univ, subset_univ _, (show quadraticConformalMap R ε = fun x => s1_C.symm
  (s1_Q R ε (s1_C x)) from funext fun _ => s1_C.injective (by simp [s1_qC])) ▸
  (s1_C.symm.contDiff.comp ((contDiff_const.mul s1_C.contDiff).add (contDiff_const.mul
  (s1_C.contDiff.pow 2)))).contDiffOn⟩, fun x hx y hy xy => ?_, rfl, fun x hx => ⟨_, by
  linarith [(s1_qb hε hx).1], s1_qn R ε x⟩⟩; have hz : (s1_C x - s1_C y) * ((R : ℂ) + (ε : ℂ) / 2 *
  (s1_C x + s1_C y)) = 0 := (by
  have h1 : s1_Q R ε (s1_C x) = s1_Q R ε (s1_C y) := (by simpa [s1_qC] using congr_arg s1_C xy);
   dsimp only [s1_Q] at h1; linear_combination h1); refine s1_C.injective (sub_eq_zero.mp
  ((mul_eq_zero.mp hz).resolve_right fun h0 => ?_))
 have hn : R = |ε| / 2 * ‖s1_C x + s1_C y‖ := (by
  simpa [abs_of_pos ((abs_nonneg ε).trans_lt hε)] using congr_arg norm (eq_neg_of_add_eq_zero_left
   h0)); nlinarith [abs_nonneg ε, (norm_add_le (s1_C x) (s1_C y)).trans (by
  simp only [s1_C.norm_map]; linarith [s1_mc.mp hx, s1_mc.mp hy] : ‖s1_C x‖ + ‖s1_C y‖ ≤ 2)]
private theorem s1_quadratic_not_similarity {R ε : ℝ} (hε0 : ε ≠ 0) : ¬ IsEuclideanSimilarity
 (quadraticConformalMap R ε) := fun ⟨R', O, b, hR', ge⟩ => by
 have hs : ∀ t : ℝ, |t| < 1 → (R + ε * t) ^ 2 = R' ^ 2 := fun t ht => by
  have ev : quadraticConformalMap R ε =ᶠ[𝓝 (t • s1_e0)] fun z => R' • O z + b := mem_of_superset
   (isOpen_ball.mem_nhds (by simpa [unitDisk, norm_smul, s1_ep.1] using ht)) fun z hz => ge z
   (subset_closure hz)
  have h1 : ‖fderiv ℝ (quadraticConformalMap R ε) (t • s1_e0) s1_e0‖ = |R + ε * t| := (by
   simpa [s1_qn, s1_ep.1, s1_ce.1, Complex.real_smul] using Complex.norm_real (R + ε * t)); rw
   [ev.fderiv_eq, s1_sf R' O b] at h1; simp [← sq_abs, ← h1, norm_smul, abs_of_pos hR', s1_ep.1]
 exact hε0 (by nlinarith [hs 0 (by norm_num), hs 2⁻¹ (by norm_num), hs (-2⁻¹) (by norm_num)])
private theorem s1_quadratic_area {R ε : ℝ} (hε : |ε| < R) : volume (quadraticConformalMap R ε ''
 unitDisk) = ENNReal.ofReal ((R ^ 2 + ε ^ 2 / 2) * Real.pi) := by
 have hg : IsSmoothConformalMap (quadraticConformalMap R ε) (quadraticConformalMap R ε '' unitDisk)
  := s1_quadratic_isSmoothConformal hε; have hi : ∀ {f : s1_E → ℝ}, Continuous f → IntegrableOn f
  unitDisk volume := (fun hf => (hf.continuousOn.integrableOn_compact s1_kc).mono_set
  subset_closure); have hc : Continuous fun x : s1_E => 2 * R * ε * inner ℝ x s1_e0 :=
  continuous_const.mul (continuous_id.inner continuous_const)
 have od : ∫ x in unitDisk, inner ℝ x s1_e0 = 0 := by
  have h : -(∫ x in unitDisk, inner ℝ x s1_e0) = ∫ x in unitDisk, inner ℝ x s1_e0 := by
   simpa [inner_neg_left, integral_neg, show Neg.neg ⁻¹' unitDisk = unitDisk by
    ext; simp [unitDisk]] using (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg s1_E).measurableEmbedding (fun x => inner ℝ x s1_e0) unitDisk
  linarith
 have ns : ∫ x in unitDisk, ‖x‖ ^ 2 = Real.pi / 2 := by
  let f : ℂ → ℝ := ((ball 0 1).indicator fun z => ‖z‖ ^ 2); have h1 : ∫ x in unitDisk, ‖x‖ ^ 2 = ∫ z
   : ℂ, f z := by rw [← s1_C.measurePreserving.integral_comp s1_C.toHomeomorph.measurableEmbedding,
                   ← integral_indicator (s := unitDisk) measurableSet_ball]; exact integral_congr_ae
                   (ae_of_all _ fun x => by by_cases hx : x ∈ unitDisk
                                            · simp [f, hx, indicator_of_mem (s1_cb.mpr hx)]
                                            · simp [f, hx, indicator_of_notMem (mt s1_cb.mp hx)])
  let S : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-Real.pi) Real.pi; have h2 : ∫ p in polarCoord.target, p.1
   • f (Complex.polarCoord.symm p) = ∫ p in S, (fun r : ℝ => r ^ 3) p.1 * (1 : ℝ) := by
   rw [polarCoord_target, ← (inter_eq_right.mpr (prod_mono Ioo_subset_Ioi_self Subset.rfl) : Ioi 0
    ×ˢ Ioo (-Real.pi) Real.pi ∩ S = S), ← setIntegral_indicator (measurableSet_Ioo.prod
    measurableSet_Ioo)]; refine (setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    fun p hp => ?_); have hm : Complex.polarCoord.symm p ∈ ball 0 1 ↔ p.1 < 1 := (by
    rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1]); by_cases hr : p.1 < 1
   · rw [indicator_of_mem (s := S) ⟨⟨hp.1, hr⟩, hp.2⟩]; simp only [smul_eq_mul, f, indicator_of_mem
      (hm.mpr hr), Complex.norm_polarCoord_symm, sq_abs]; ring
   · rw [indicator_of_notMem (s := S) fun h => hr h.1.2]; simp only [smul_eq_mul, f,
      indicator_of_notMem (mt hm.mp hr), mul_zero]
  rw [h1, ← Complex.integral_comp_polarCoord_symm f, h2, Measure.volume_eq_prod, ←
   Measure.prod_restrict, integral_prod_mul (fun r : ℝ => r ^ 3) fun _ : ℝ => (1 : ℝ), ←
   integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow,
   setIntegral_const, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by
   linarith [Real.pi_pos])]; norm_num; ring
 have hd : ∀ x ∈ unitDisk, conformalDensity (quadraticConformalMap R ε) x = (R ^ 2 + 2 * R * ε *
  inner ℝ x s1_e0) + ε ^ 2 * ‖x‖ ^ 2 := (fun x hx => by
  rw [s1_d0 hg (subset_closure hx), s1_qn, s1_ep.1, mul_one, Complex.sq_norm, Complex.normSq_apply,
   s1_nq]; simp [s1_C]; ring); have hm : MeasurableSet unitDisk := measurableSet_ball; rw
  [s1_volume_domain hg, setIntegral_congr_fun hm hd, integral_add (hi (continuous_const.fun_add hc))
  (hi (continuous_const.fun_mul (continuous_norm.fun_pow 2))), integral_add (hi continuous_const)
  (hi hc), setIntegral_const, Measure.real_def, s1_volume_unitDisk, ENNReal.toReal_ofReal
  Real.pi_pos.le, smul_eq_mul, integral_const_mul, od, mul_zero, add_zero, integral_const_mul, ns];
  congr 1; ring
private theorem s1_limacon_isSmoothConformal {α : ℝ} (hα0 : α ≠ 0) (hα : |α| < 1 / 2) :
 IsSmoothConformalMap (pascalLimaconMap α) (pascalLimaconMap α '' unitDisk) ∧ volume
 (pascalLimaconMap α '' unitDisk) = volume unitDisk ∧ ¬ IsEuclideanSimilarity (pascalLimaconMap α)
 := by let c : ℝ := (Real.sqrt (1 + 2 * α ^ 2))⁻¹; have h1 : 0 < 1 + 2 * α ^ 2 := (by positivity);
        have hc : 0 < c := (by positivity); have hε : |2 * c * α| < c := (by
        rw [abs_mul, abs_mul, Nat.abs_ofNat, abs_of_pos hc]; nlinarith); refine
        ⟨s1_quadratic_isSmoothConformal hε, ?_, s1_quadratic_not_similarity (mul_ne_zero (by
        positivity) hα0)⟩; change volume (quadraticConformalMap c (2 * c * α) '' unitDisk) = _; rw
        [s1_quadratic_area hε, s1_volume_unitDisk, show c ^ 2 + (2 * c * α) ^ 2 / 2 = c ^ 2 * (1 + 2
        * α ^ 2) by ring]; simp [c, inv_pow, Real.sq_sqrt h1.le, h1.ne']
end
section
open MeasureTheory Filter Topology Set Metric
private abbrev s2_P := EuclideanSpace ℝ (Fin 2)
private abbrev s2_D : Set s2_P := unitDisk
private abbrev s2_C : Set s2_P := closure unitDisk
private noncomputable abbrev s2_r (S : Set s2_P) : Measure s2_P := volume.restrict S
private noncomputable abbrev s2_m : Measure s2_P := volume.restrict unitDisk
private noncomputable abbrev s2_G := diskGreenKernel
private noncomputable abbrev s2_L := planarLaplacian
private noncomputable abbrev s2_e (i : Fin 2) : s2_P := EuclideanSpace.single i 1
private abbrev s2_mB {x : s2_P} {r : ℝ} : MeasurableSet (ball x r) := measurableSet_ball
private abbrev s2_oB {x : s2_P} {r : ℝ} : IsOpen (ball x r) := isOpen_ball
private abbrev s2_mI {a b : ℝ} : MeasurableSet (Ioo a b) := measurableSet_Ioo
private abbrev s2_sc {s : Set s2_P} : s ⊆ closure s := subset_closure
private abbrev s2_p0 : Real.pi ≠ 0 := Real.pi_ne_zero
private noncomputable def s2_polarVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1
private noncomputable abbrev s2_pv := s2_polarVec
private lemma s2_pvc : Continuous s2_pv :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
private noncomputable def s2_eq : (ℝ × ℝ) ≃ᵐ s2_P :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
private lemma s2_mp : MeasurePreserving s2_eq volume volume :=
  (volume_preserving_finTwoArrow ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
private lemma s2_nsq (x : s2_P) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]; simp
private lemma s2_inn (x y : s2_P) : inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma s2_npv (t : ℝ) : ‖s2_pv t‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), s2_nsq]; simp [s2_polarVec, Real.cos_sq_add_sin_sq]
private noncomputable def s2_z : s2_P →L[ℝ] ℂ :=
  (EuclideanSpace.proj 0).smulRight 1 + (EuclideanSpace.proj 1).smulRight Complex.I
private lemma s2_zn (x : s2_P) : ‖s2_z x‖ = ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (s2_z x)), ← Real.sqrt_sq (norm_nonneg x),
    ← Complex.normSq_eq_norm_sq, s2_nsq]; simp [Complex.normSq_apply, s2_z, sq]
private lemma s2_cls : s2_C = closedBall 0 1 := closure_ball 0 one_ne_zero
private lemma s2_kc : IsCompact s2_C := s2_cls ▸ isCompact_closedBall 0 1
private lemma s2_frt : frontier s2_D = sphere 0 1 := frontier_ball 0 one_ne_zero
private lemma s2_mc {x : s2_P} : x ∈ s2_C ↔ ‖x‖ ≤ 1 := by simp [s2_cls]
private lemma s2_mD {x : s2_P} : x ∈ s2_D ↔ ‖x‖ < 1 := by simp [unitDisk]
private lemma s2_vD : volume s2_D = ENNReal.ofReal Real.pi := by
  simp [unitDisk, EuclideanSpace.volume_ball, Real.sq_sqrt Real.pi_pos.le,
    Real.Gamma_add_one one_ne_zero]
private lemma s2_vf : volume s2_D < ⊤ := s2_vD ▸ ENNReal.ofReal_lt_top
private lemma s2_vr : volume.real s2_D = Real.pi := by simp [Measure.real, s2_vD, Real.pi_pos.le]
private lemma s2_fD : IsFiniteMeasure s2_m := ⟨by simp [s2_vf]⟩
private lemma s2_aen (x : s2_P) : ∀ᵐ y ∂s2_m, y ∈ s2_D ∧ x ≠ y :=
  (ae_restrict_mem s2_mB).and (ae_restrict_of_ae (ae_iff.mpr (by simp)))
private lemma s2_smp (x : s2_P) : MeasurePreserving (fun y : s2_P => x - y) volume volume := by
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
private lemma s2_lpb {f : s2_P → ℝ} (hm : AEStronglyMeasurable f s2_m) (B : ℝ)
    (hb : ∀ y ∈ s2_D, |f y| ≤ B) : MemLp f 2 s2_m :=
  let _ := s2_fD; MemLp.of_bound hm B ((ae_restrict_mem s2_mB).mono fun y h =>
    (Real.norm_eq_abs _).trans_le (hb y h))
private lemma s2_cbd {f : s2_P → ℝ} (hc : ContinuousOn f s2_C) :
    ∃ B ≥ 0, ∀ x ∈ s2_C, |f x| ≤ B := by
  obtain ⟨B, h⟩ := s2_kc.exists_bound_of_continuousOn hc
  exact ⟨max B 0, le_max_right _ _, fun x m => ((Real.norm_eq_abs _).symm.trans_le (h x m)).trans
    (le_max_left _ _)⟩
private lemma s2_ic {E : Type*} [NormedAddCommGroup E] {S : Set s2_P} {f : s2_P → E} {C : ℝ}
    (hS : MeasurableSet S) (hs : S ⊆ s2_D) (hm : AEStronglyMeasurable f (s2_r S))
    (hb : ∀ y ∈ S, ‖f y‖ ≤ C) : IntegrableOn f S :=
  (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono hs) s2_vf).ne)).mono' hm
    ((ae_restrict_mem hS).mono hb)
private lemma s2_sb2 {x : s2_P} (hx : x ∈ s2_C) : s2_D ⊆ ball x 2 := fun y hy =>
  mem_ball.mpr ((dist_eq_norm y x).trans_lt ((norm_sub_le y x).trans_lt
    (by linarith [s2_mc.mp hx, s2_mD.mp hy])))
private lemma s2_d2 {x y : s2_P} (hx : x ∈ s2_C) (hy : y ∈ s2_D) : ‖x - y‖ < 2 := by
  rw [norm_sub_rev, ← dist_eq_norm]; exact s2_sb2 hx hy
private lemma s2_asb {x w : s2_P} {r : ℝ} (h : ‖x - w‖ < r) :
    s2_D ∩ ball w (2 * r) ⊆ ball x (3 * r) := fun y hy => by
  rw [mem_ball, dist_eq_norm, show y - x = (y - w) - (x - w) by abel]
  exact (norm_sub_le _ _).trans_lt (by linarith [mem_ball.mp hy.2, dist_eq_norm y w])
private lemma s2_age {x w y : s2_P} {r : ℝ} (h : ‖x - w‖ < r) (hy : y ∉ ball w (2 * r)) :
    r ≤ ‖x - y‖ ∧ r ≤ ‖w - y‖ := by
  rw [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
  have t := norm_add_le (w - x) (x - y); rw [sub_add_sub_cancel, norm_sub_rev w x] at t
  exact ⟨by linarith, by linarith [norm_nonneg (x - w)]⟩
private lemma s2_pin {α : Type*} [Zero α] {R : ℝ} (f : s2_P → α) (g : ℝ → α → α)
    (h0 : ∀ r, g r 0 = 0) (q : ℝ × ℝ) : (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi).indicator
      (fun p => g p.1 ((ball 0 R).indicator f (s2_eq (polarCoord.symm p)))) q =
    (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun p => g p.1 (f (p.1 • s2_pv p.2))) q := by
  by_cases h1 : q ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  · have hq : 0 < q.1 := h1.1
    rw [indicator_of_mem h1, show s2_eq (polarCoord.symm q) = q.1 • s2_pv q.2 by
      ext i; fin_cases i <;> simp [s2_eq, polarCoord_symm_apply, s2_polarVec, mul_comm]]
    have b : q.1 • s2_pv q.2 ∈ ball (0 : s2_P) R ↔ q.1 < R := by
      simp [norm_smul, abs_of_pos hq, s2_npv]
    by_cases h2 : q.1 < R
    · have m : q ∈ Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hq, h2⟩, h1.2⟩
      rw [indicator_of_mem (b.mpr h2), indicator_of_mem m]
    · rw [indicator_of_notMem (mt b.mp h2), h0, indicator_of_notMem fun h => h2 h.1.2]
  · rw [indicator_of_notMem h1, indicator_of_notMem fun h => h1 ⟨h.1.1, h.2⟩]
private lemma s2_bpl {R : ℝ} {f : s2_P → ℝ} (hi : IntegrableOn
    (fun q : ℝ × ℝ => q.1 * f (q.1 • s2_pv q.2)) (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi)) :
    ∫ z in ball 0 R, f z = ∫ r in Ioo 0 R, ∫ t in Ioo (-Real.pi) Real.pi, r * f (r • s2_pv t) := by
  rw [← integral_indicator s2_mB, ← s2_mp.integral_comp s2_eq.measurableEmbedding,
    ← integral_comp_polarCoord_symm, polarCoord_target,
    ← integral_indicator (measurableSet_Ioi.prod s2_mI)]
  simp_rw [smul_eq_mul, s2_pin f (· * ·) mul_zero]
  rw [integral_indicator (s2_mI.prod s2_mI), Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod _ (by rwa [← Measure.volume_eq_prod ℝ ℝ])]
private lemma s2_rad (x : s2_P) {R : ℝ} {g : ℝ → ℝ} (hm : Measurable g)
    (hn : ∀ r ∈ Ioo 0 R, 0 ≤ g r) (hi : IntegrableOn (fun r => 2 * Real.pi * r * g r) (Ioo 0 R)) :
    IntegrableOn (fun y => g ‖x - y‖) (ball x R) ∧
      ∫ y in ball x R, g ‖x - y‖ = ∫ r in Ioo 0 R, 2 * Real.pi * r * g r := by
  have hl : ∫⁻ z in ball (0 : s2_P) R, ENNReal.ofReal (g ‖z‖) =
      ∫⁻ r in Ioo 0 R, ENNReal.ofReal (2 * Real.pi * r * g r) := by
    rw [← lintegral_indicator s2_mB, ← s2_mp.lintegral_comp_emb s2_eq.measurableEmbedding,
      ← lintegral_comp_polarCoord_symm, polarCoord_target,
      ← lintegral_indicator (measurableSet_Ioi.prod s2_mI)]
    simp_rw [smul_eq_mul, s2_pin (fun z => ENNReal.ofReal (g ‖z‖)) (ENNReal.ofReal · * ·)
      fun _ => mul_zero _]
    rw [lintegral_indicator (s2_mI.prod s2_mI), setLIntegral_congr_fun
      (g := fun q : ℝ × ℝ => ENNReal.ofReal (q.1 * g q.1)) (s2_mI.prod s2_mI) fun q h => by
        simp [norm_smul, abs_of_pos h.1.1, s2_npv, ENNReal.ofReal_mul h.1.1.le],
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add,
      ← two_mul]
    exact setLIntegral_congr_fun s2_mI fun r h => by
      rw [← ENNReal.ofReal_mul (mul_nonneg h.1.le (hn r h))]; congr 1; ring
  have ha : ∀ᵐ z ∂s2_r (ball 0 R), 0 ≤ g ‖z‖ :=
    ((ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ z : s2_P ∂volume, z ≠ 0)).and
      (ae_restrict_mem s2_mB)).mono fun z ⟨z0, b⟩ => hn _ ⟨norm_pos_iff.mpr z0, by simpa using b⟩
  have hr : ∀ᵐ r ∂volume.restrict (Ioo 0 R), 0 ≤ 2 * Real.pi * r * g r :=
    (ae_restrict_mem s2_mI).mono fun r h => mul_nonneg (mul_nonneg (by positivity) h.1.le) (hn r h)
  have h0 : IntegrableOn (fun z : s2_P => g ‖z‖) (ball 0 R) :=
    ⟨(hm.comp continuous_norm.measurable).aestronglyMeasurable, by
      rw [hasFiniteIntegral_def, lintegral_congr_ae (ha.mono fun _ => Real.enorm_eq_ofReal), hl,
        lintegral_congr_ae (hr.mono fun _ h => (Real.enorm_eq_ofReal h).symm)]; exact hi.2⟩
  have he := (Homeomorph.subLeft x).isClosedEmbedding.measurableEmbedding
  have hp : (x - ·) ⁻¹' ball 0 R = ball x R := by ext; simp [mem_ball, dist_eq_norm, norm_sub_rev]
  exact ⟨hp ▸ ((s2_smp x).integrableOn_comp_preimage he).mpr h0, by
    rw [← hp, (s2_smp x).setIntegral_preimage_emb he (fun z => g ‖z‖),
      integral_eq_lintegral_of_nonneg_ae ha h0.1, hl, ← integral_eq_lintegral_of_nonneg_ae hr hi.1]⟩
private lemma s2_ib (x : s2_P) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y => (Real.pi * ‖x - y‖)⁻¹) (ball x R) ∧
      ∫ y in ball x R, (Real.pi * ‖x - y‖)⁻¹ = 2 * R := by
  have e : EqOn (fun r : ℝ => 2 * Real.pi * r * (Real.pi * r)⁻¹) 2 (Ioo 0 R) := fun r h => by
    dsimp; field_simp [s2_p0, h.1.ne']
  obtain ⟨i, v⟩ := s2_rad x (g := fun r => (Real.pi * r)⁻¹) (by fun_prop)
    (fun _ h => inv_nonneg.mpr (mul_nonneg Real.pi_pos.le h.1.le))
    ((integrableOn_const (hs := by simp)).congr_fun e.symm s2_mI)
  exact ⟨i, by rw [v, setIntegral_congr_fun s2_mI e]; simp [max_eq_left hR.le, mul_comm]⟩
private noncomputable def s2_lT (R : ℝ) : ℝ :=
  R ^ 2 / (4 * Real.pi) * (Real.log (2 / R) ^ 2 + Real.log (2 / R) + 1 / 2)
private lemma s2_lT0 : Tendsto s2_lT (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have c : Continuous fun r : ℝ => r * Real.log (2 / r) :=
    ((continuous_id.mul (continuous_const (y := Real.log 2))).sub Real.continuous_mul_log).congr
      fun r => by by_cases h : r = 0; · simp [h]
                  · change r * _ - _ = _; rw [Real.log_div two_ne_zero h]; ring
  have h1 : Tendsto (fun r : ℝ => r * Real.log (2 / r)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using (c.continuousAt (x := 0)).continuousWithinAt.tendsto
  have hi : Tendsto (fun r : ℝ => r) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using ((tendsto_const_nhds (x := (4 * Real.pi)⁻¹)).mul
    (((h1.pow 2).add (hi.mul h1)).add ((hi.pow 2).div_const 2))).congr'
    (Eventually.of_forall fun r => by dsimp [s2_lT]; ring)
private lemma s2_lsb (x : s2_P) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y => ((1 / (2 * Real.pi)) * Real.log (2 / ‖x - y‖)) ^ 2) (ball x R) ∧
      ∫ y in ball x R, ((1 / (2 * Real.pi)) * Real.log (2 / ‖x - y‖)) ^ 2 = s2_lT R := by
  let g : ℝ → ℝ := fun r => ((1 / (2 * Real.pi)) * Real.log (2 / r)) ^ 2
  have hd : ∀ {r}, 0 < r → HasDerivAt s2_lT (2 * Real.pi * r * g r) r := fun {r} hr => by
    have l : HasDerivAt (fun s => Real.log (2 / s)) (-r⁻¹) r :=
      ((by simpa [div_eq_mul_inv] using (hasDerivAt_inv hr.ne').const_mul (2 : ℝ) :
        HasDerivAt (fun s => 2 / s) _ r).log (by positivity)).congr_deriv (by field_simp [hr.ne'])
    exact (((hasDerivAt_pow 2 r).div_const (4 * Real.pi)).mul
      ((((hasDerivAt_pow 2 _).comp r l).add l).add_const (1 / 2 : ℝ))).congr_deriv
      (by dsimp [g]; field_simp [s2_p0, hr.ne']; ring)
  have c0 : ContinuousWithinAt s2_lT (Ici 0) 0 := continuousWithinAt_Ioi_iff_Ici.mp
    (by simpa [ContinuousWithinAt, s2_lT] using s2_lT0)
  have ii := intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := s2_lT) (a := 0) (b := R)
    (by rw [uIcc_of_le hR.le]; exact fun r hr => (eq_or_lt_of_le hr.1).elim
          (fun e => e ▸ c0.mono Icc_subset_Ici_self) fun p => (hd
            p).continuousAt.continuousWithinAt)
    (fun _ h => hd (by simpa [hR.le] using h.1)) fun _ h =>
      mul_nonneg (mul_nonneg (by positivity) (by linarith [min_eq_left hR.le ▸ h.1])) (sq_nonneg _)
  obtain ⟨i, v⟩ := s2_rad x (g := g) (by fun_prop) (fun _ _ => sq_nonneg _)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mp ii)
  exact ⟨i, by rw [v, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR (fun _ h => hd h.1) ii s2_lT0
      (hd hR).continuousAt.continuousWithinAt.tendsto, sub_zero]⟩
private noncomputable def s2_greenPsi (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - 2 * inner ℝ x y + ‖x‖ ^ 2 * ‖y‖ ^ 2
private noncomputable abbrev s2_ψ := s2_greenPsi
private lemma s2_pzc (x y : s2_P) : ‖1 - star (s2_z y) * s2_z x‖ ^ 2 = s2_ψ x y := by
  rw [← Complex.normSq_eq_norm_sq]; simp [s2_ψ, s2_greenPsi, s2_inn, s2_nsq,
    Complex.normSq_apply, s2_z]; ring
private lemma s2_yc1 {y : s2_P} (h : y ∈ s2_C) : ‖y‖ ^ 2 ≤ 1 := by
  nlinarith [s2_mc.mp h, norm_nonneg y]
private lemma s2_alg {x y : s2_P} (h : x ≠ y) :
    1 + (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / ‖x - y‖ ^ 2 = s2_ψ x y / ‖x - y‖ ^ 2 := by
  rw [one_add_div (pow_ne_zero 2 (norm_sub_pos_iff.mpr h).ne')]; congr 1
  simp only [s2_ψ, s2_greenPsi, norm_sub_sq_real]; ring
private lemma s2_pd2 {x y : s2_P} (hx : x ∈ s2_C) (hy : y ∈ s2_C) : ‖x - y‖ ^ 2 ≤ s2_ψ x y := by
  have : s2_ψ x y - ‖x - y‖ ^ 2 = (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
    simp only [s2_ψ, s2_greenPsi, norm_sub_sq_real]; ring
  nlinarith [s2_yc1 hx, s2_yc1 hy]
private lemma s2_pcz {x y : s2_P} (hx : x ∈ s2_C) (hy : y ∈ s2_C) :
    1 - ‖x‖ * ‖y‖ ≤ ‖1 - star (s2_z y) * s2_z x‖ ∧ ‖1 - star (s2_z y) * s2_z x‖ ≤ 2 := by
  have n : ‖star (s2_z y) * s2_z x‖ = ‖x‖ * ‖y‖ := by simp [s2_zn, mul_comm]
  have m := mul_le_one₀ (s2_mc.mp hx) (norm_nonneg y) (s2_mc.mp hy)
  exact ⟨by linarith [norm_sub_norm_le 1 (star (s2_z y) * s2_z x), norm_one (α := ℂ)],
    (norm_sub_le _ _).trans (by rw [norm_one, n]; linarith)⟩
private lemma s2_pps {x y : s2_P} (hx : x ∈ s2_D) (hy : y ∈ s2_C) : 0 < s2_ψ x y := by
  have m := mul_le_of_le_one_right (norm_nonneg x) (s2_mc.mp hy)
  rw [← s2_pzc]; exact sq_pos_of_pos (lt_of_lt_of_le (by linarith [s2_mD.mp hx])
    (s2_pcz (s2_sc hx) hy).1)
private lemma s2_gm {x y : s2_P} (hx : x ∈ s2_D) (hy : y ∈ s2_D) : diskGreenKernel x y =
    (1 / (4 * Real.pi)) * Real.log (1 + (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / ‖x - y‖ ^ 2) :=
  indicator_of_mem (mk_mem_prod hx hy) _
private theorem s2_green_eq_zero_of_not_mem {x y : EuclideanSpace ℝ (Fin 2)}
    (h : x ∉ unitDisk ∨ y ∉ unitDisk) : diskGreenKernel x y = 0 := by
  exact indicator_of_notMem (fun p => h.elim (· p.1) (· p.2)) _
private abbrev s2_g0 := @s2_green_eq_zero_of_not_mem
private theorem s2_green_nonneg (x y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ diskGreenKernel x y := by
  by_cases h : x ∈ s2_D ∧ y ∈ s2_D
  · rw [s2_gm h.1 h.2]; exact mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (sub_nonneg.mpr (s2_yc1 (s2_sc h.1)))
        (sub_nonneg.mpr (s2_yc1 (s2_sc h.2)))) (sq_nonneg _))))
  · exact (s2_g0 (not_and_or.mp h)).ge
private theorem s2_green_symm (x y : EuclideanSpace ℝ (Fin 2)) :
    diskGreenKernel x y = diskGreenKernel y x := by
  by_cases h : x ∈ s2_D ∧ y ∈ s2_D
  · rw [s2_gm h.1 h.2, s2_gm h.2 h.1, norm_sub_rev, mul_comm (1 - ‖x‖ ^ 2)]
  · rw [s2_g0 (not_and_or.mp h), s2_g0 (not_and_or.mp h).symm]
private theorem s2_green_self (x : EuclideanSpace ℝ (Fin 2)) : diskGreenKernel x x = 0 := by
  by_cases h : x ∈ s2_D
  · simp [s2_gm h h]
  · exact s2_g0 (Or.inl h)
private theorem s2_green_measurable :
    Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      diskGreenKernel p.1 p.2) := by
  exact (by fun_prop : Measurable fun p : s2_P × s2_P => (1 / (4 * Real.pi)) *
    Real.log (1 + (1 - ‖p.1‖ ^ 2) * (1 - ‖p.2‖ ^ 2) / ‖p.1 - p.2‖ ^ 2)).indicator (s2_mB.prod s2_mB)
private theorem s2_green_eq_log_sub {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitDisk) (hy : y ∈ unitDisk) (hxy : x ≠ y) :
    diskGreenKernel x y = (1 / (2 * Real.pi)) *
      (Real.log (Real.sqrt (1 - 2 * inner ℝ x y + ‖x‖ ^ 2 * ‖y‖ ^ 2)) - Real.log ‖x - y‖) := by
  have p := s2_pps hx (s2_sc hy)
  rw [s2_gm hx hy, s2_alg hxy, ← s2_greenPsi, Real.log_div p.ne'
    (pow_ne_zero 2 (norm_sub_pos_iff.mpr hxy).ne'), Real.log_sqrt p.le, Real.log_pow]
  push_cast; ring
private lemma s2_gl4 {x y : s2_P} (hx : x ∈ s2_D) (hy : y ∈ s2_D) (h : x ≠ y) :
    s2_G x y = (4 * Real.pi)⁻¹ * (Real.log (s2_ψ x y) - Real.log (‖x - y‖ ^ 2)) := by
  rw [s2_G, s2_green_eq_log_sub hx hy h, ← s2_greenPsi, Real.log_sqrt (s2_pps hx (s2_sc hy)).le,
    Real.log_pow]; push_cast; ring
private theorem s2_green_le_log {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitDisk) (hy : y ∈ unitDisk) (hxy : x ≠ y) :
    diskGreenKernel x y ≤ (1 / (2 * Real.pi)) * Real.log (2 / ‖x - y‖) := by
  have b : Real.sqrt (s2_ψ x y) ≤ 2 := by
    rw [← s2_pzc, Real.sqrt_sq (norm_nonneg _)]; exact (s2_pcz (s2_sc hx) (s2_sc hy)).2
  rw [s2_green_eq_log_sub hx hy hxy, ← s2_greenPsi,
    Real.log_div two_ne_zero (norm_sub_pos_iff.mpr hxy).ne']
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (Real.log_le_log (Real.sqrt_pos.mpr (s2_pps hx (s2_sc hy))) b) _) (by positivity)
private lemma s2_g2l (x y : s2_P) :
    s2_G x y ^ 2 ≤ ((1 / (2 * Real.pi)) * Real.log (2 / ‖x - y‖)) ^ 2 := by
  by_cases h : x ∈ s2_D ∧ y ∈ s2_D
  · by_cases e : x = y; · simp [e, s2_green_self]
    · exact pow_le_pow_left₀ (s2_green_nonneg x y) (s2_green_le_log h.1 h.2 e) 2
  · simp [s2_g0 (not_and_or.mp h), sq_nonneg]
private theorem s2_green_sq_integrable (x : EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.IntegrableOn (fun y => diskGreenKernel x y ^ 2)
      unitDisk MeasureTheory.volume := by
  by_cases h : x ∈ s2_D
  · exact ((s2_lsb x two_pos).1.mono_set (s2_sb2 (s2_sc h))).mono'
      (s2_green_measurable.of_uncurry_left.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (s2_g2l x y))
  · simp [s2_g0 (Or.inl h)]
private theorem s2_green_sq_integral_le (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ y in unitDisk, diskGreenKernel x y ^ 2 ≤ 1 / (2 * Real.pi) := by
  by_cases h : x ∈ s2_D
  · obtain ⟨i, v⟩ := s2_lsb x two_pos; have s := s2_sb2 (s2_sc h)
    refine (setIntegral_mono (s2_green_sq_integrable x) (i.mono_set s) (s2_g2l x)).trans
      ((setIntegral_mono_set i (ae_of_all _ fun _ => sq_nonneg _) s.eventuallyLE).trans_eq ?_)
    rw [v, s2_lT, div_self two_ne_zero, Real.log_one]; ring
  · simp only [s2_g0 (Or.inl h), zero_pow two_ne_zero, integral_zero]; positivity
private lemma s2_iD {x : s2_P} (hx : x ∈ s2_C) : IntegrableOn (fun y => (Real.pi * ‖x - y‖)⁻¹) s2_D
  ∧
    ∫ y in s2_D, (Real.pi * ‖x - y‖)⁻¹ ≤ 4 := by
  obtain ⟨i, v⟩ := s2_ib x two_pos
  exact ⟨i.mono_set (s2_sb2 hx), (setIntegral_mono_set i (ae_of_all _ fun _ => by positivity)
    (s2_sb2 hx).eventuallyLE).trans_eq (by linarith)⟩
private lemma s2_spl {w : s2_P} (F : s2_P → s2_P → ℝ) (hn : ∀ x ∈ s2_C, ∀ y ∈ s2_D, 0 ≤ F x y)
    (hi : ∀ x ∈ s2_C, IntegrableOn (F x) s2_D)
    (hs : ∀ ε > 0, ∃ r > 0, ∀ x ∈ s2_C, ‖x - w‖ < r → ∫ y in s2_D ∩ ball w (2 * r), F x y < ε)
    (hb : ∀ r > 0, ∃ M, ∀ x ∈ s2_C, ‖x - w‖ < r → ∀ y ∈ s2_D \ ball w (2 * r), F x y ≤ M)
    (hp : ∀ y ∈ s2_D, w ≠ y → Tendsto (F · y) (nhdsWithin w s2_C) (nhds 0)) :
    Tendsto (fun x => ∫ y in s2_D, F x y) (nhdsWithin w s2_C) (nhds 0) :=
  Metric.tendsto_nhds.mpr fun ε hε => by
    obtain ⟨r, hr, rs⟩ := hs (ε / 2) (half_pos hε); obtain ⟨M, hM⟩ := hb r hr
    let B := s2_D \ ball w (2 * r); have mB : MeasurableSet B := s2_mB.diff s2_mB
    have hd : Tendsto (fun x => ∫ y in B, F x y) (nhdsWithin w s2_C) (nhds (∫ _ in B, (0 : ℝ))) :=
      tendsto_integral_filter_of_dominated_convergence (fun _ => M)
        (Eventually.mono self_mem_nhdsWithin fun x h => ((hi x h).mono_set sdiff_subset).1)
        (by filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds w hr)] with x h b
            exact (ae_restrict_mem mB).mono fun y m => (Real.norm_of_nonneg (hn x h y m.1)).trans_le
              (hM x h (by simpa [dist_eq_norm] using b) y m))
        (integrableOn_const (hs := ((measure_mono sdiff_subset).trans_lt s2_vf).ne))
        ((ae_restrict_mem mB).mono fun y m => hp y m.1 fun e => m.2 (by simp [e, hr]))
    rw [integral_zero] at hd
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds w hr),
      (Metric.tendsto_nhds.mp hd) (ε / 2) (half_pos hε)] with x xc xb hB
    have h1 : 0 ≤ ∫ y in s2_D ∩ ball w (2 * r), F x y :=
      setIntegral_nonneg (s2_mB.inter s2_mB) fun y m => hn x xc y m.1
    have h2 : 0 ≤ ∫ y in B, F x y := setIntegral_nonneg mB fun y m => hn x xc y m.1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h2] at hB
    rw [← inter_union_sdiff s2_D (ball w (2 * r)), setIntegral_union
      (disjoint_sdiff_self_right.mono_left inter_subset_right) mB
      ((hi x xc).mono_set inter_subset_left) ((hi x xc).mono_set sdiff_subset),
      Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg h1 h2)]
    linarith [rs x xc (by simpa [dist_eq_norm] using xb)]
private theorem s2_green_L2_tendsto {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ closure unitDisk) :
    Tendsto (fun x => ∫ y in unitDisk, (diskGreenKernel x y - diskGreenKernel x₀ y) ^ 2)
      (nhdsWithin x₀ (closure unitDisk)) (nhds 0) := by
  let F : s2_P → s2_P → ℝ := fun x y => (s2_G x y - s2_G x₀ y) ^ 2
  have fi : ∀ x ∈ s2_C, IntegrableOn (F x) s2_D := fun x _ =>
    (((s2_green_sq_integrable x).add (s2_green_sq_integrable x₀)).const_mul 2).mono'
      (((s2_green_measurable.of_uncurry_left.sub s2_green_measurable.of_uncurry_left).pow_const 2)
        |>.aestronglyMeasurable) (ae_of_all _ fun y => (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (by dsimp [F]; nlinarith [sq_nonneg (s2_G x y + s2_G x₀ y)]))
  refine s2_spl F (fun _ _ _ _ => sq_nonneg _) fi (fun ε hε => ?_) (fun r hr => ?_)
    fun y hy ne => ?_
  · have T : ∀ c > (0 : ℝ), Tendsto (fun r => s2_lT (c * r)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      fun c hc => s2_lT0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ((continuous_const_mul c).continuousAt (x := 0)).continuousWithinAt.tendsto)
        (Eventually.mono self_mem_nhdsWithin fun _ (h : 0 < _) => mul_pos hc h))
    have t0 : Tendsto (fun r => 2 * s2_lT (3 * r) + 2 * s2_lT (2 * r))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using ((T 3 (by norm_num)).const_mul 2).add ((T 2 two_pos).const_mul 2)
    obtain ⟨r, hr : 0 < r, rb : 2 * s2_lT (3 * r) + 2 * s2_lT (2 * r) < ε⟩ :=
      Filter.Eventually.exists
        (Filter.inter_mem self_mem_nhdsWithin (t0.eventually (gt_mem_nhds hε)))
    refine ⟨r, hr, fun x hx xx => ?_⟩; let A := s2_D ∩ ball x₀ (2 * r)
    have b : ∀ z R, 0 < R → A ⊆ ball z R → ∫ y in A, s2_G z y ^ 2 ≤ s2_lT R := fun z R hR s =>
      let ⟨i, v⟩ := s2_lsb z hR; (setIntegral_mono ((s2_green_sq_integrable z).mono_set
        inter_subset_left) (i.mono_set s) (s2_g2l z)).trans ((setIntegral_mono_set i
        (ae_of_all _ fun _ => sq_nonneg _) s.eventuallyLE).trans_eq v)
    have i1 := ((s2_green_sq_integrable x).mono_set (s := A) inter_subset_left).const_mul 2
    have i0 := ((s2_green_sq_integrable x₀).mono_set (s := A) inter_subset_left).const_mul 2
    linarith [(setIntegral_mono ((fi x hx).mono_set inter_subset_left) (i1.add i0) fun y =>
      (by dsimp [F]; nlinarith [sq_nonneg (s2_G x y + s2_G x₀ y)] : F x y ≤ _)).trans_eq
      ((integral_add i1 i0).trans (by rw [integral_const_mul, integral_const_mul])),
      b x (3 * r) (by positivity) (s2_asb xx), b x₀ (2 * r) (by positivity) inter_subset_right]
  · let C := (1 / (2 * Real.pi)) * max 0 (Real.log (2 / r))
    have g : ∀ z y, r ≤ ‖z - y‖ → s2_G z y ≤ C := fun z y h => by
      by_cases m : z ∈ s2_D ∧ y ∈ s2_D
      · exact (s2_green_le_log m.1 m.2 fun e => by simp [e] at h; linarith).trans
          (mul_le_mul_of_nonneg_left ((Real.log_le_log (div_pos two_pos (lt_of_lt_of_le hr h))
            (div_le_div_of_nonneg_left zero_le_two hr h)).trans (le_max_right _ _)) (by positivity))
      · rw [s2_G, s2_g0 (not_and_or.mp m)]; positivity
    exact ⟨C ^ 2, fun x _ xx y hy => (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [s2_green_nonneg x y, g x₀ y (s2_age xx hy.2).2],
        by linarith [s2_green_nonneg x₀ y, g x y (s2_age xx hy.2).1]⟩) 2)⟩
  · let q : s2_P → ℝ := fun x => 1 + (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / ‖x - y‖ ^ 2
    have d := pow_ne_zero 2 (norm_sub_pos_iff.mpr ne).ne'
    have hq : q x₀ ≠ 0 := by
      dsimp only [q]; rw [s2_alg ne]
      exact div_ne_zero (lt_of_lt_of_le (sq_pos_of_pos (norm_sub_pos_iff.mpr ne))
        (s2_pd2 hx₀ (s2_sc hy))).ne' d
    have e : EqOn (s2_G · y) (fun z => (1 / (4 * Real.pi)) * Real.log (q z)) s2_C := fun z hz =>
      (lt_or_eq_of_le (s2_mc.mp hz)).elim (fun h => s2_gm (s2_mD.mpr h) hy) fun h => by
        simp [q, h, s2_g0 (Or.inl (s2_mD.not.mpr h.not_lt))]
    have qc : ContinuousAt q x₀ := by dsimp [q]; fun_prop (disch := exact d)
    have lc : ContinuousWithinAt (s2_G · y) s2_C x₀ := ((continuousAt_const.mul
      ((Real.continuousAt_log hq).comp qc)).continuousWithinAt).congr e (e hx₀)
    have ft : ContinuousWithinAt (F · y) s2_C x₀ := (lc.sub continuousWithinAt_const).pow 2
    simpa [F] using ft.tendsto
private lemma s2_glp (x : s2_P) : MemLp (s2_G x) 2 s2_m :=
  (memLp_two_iff_integrable_sq s2_green_measurable.of_uncurry_left.aestronglyMeasurable).mpr
    (s2_green_sq_integrable x)
private lemma s2_cs {f g : s2_P → ℝ} (hf : MemLp f 2 s2_m) (hg : MemLp g 2 s2_m) :
    |∫ y in s2_D, f y * g y| ≤
      Real.sqrt (∫ y in s2_D, f y ^ 2) * Real.sqrt (∫ y in s2_D, g y ^ 2) :=
  (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans (by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := s2_m) Real.HolderConjugate.two_two
      (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _)
      (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hf.norm)
      (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hg.norm)
    simpa [abs_mul, Real.sqrt_eq_rpow] using h))
private noncomputable def s2_greenPot
    (H : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ y in unitDisk, diskGreenKernel x y * H y
private noncomputable abbrev s2_K := s2_greenPot
private lemma s2_Ksb {H : s2_P → ℝ} (hH : MemLp H 2 s2_m) (x z : s2_P) : |s2_K H x - s2_K H z| ≤
    Real.sqrt (∫ y in s2_D, (s2_G x y - s2_G z y) ^ 2) * Real.sqrt (∫ y in s2_D, H y ^ 2) := by
  have e := integral_sub ((s2_glp x).integrable_mul hH) ((s2_glp z).integrable_mul hH)
  simp only [Pi.mul_apply, ← sub_mul] at e
  exact (congrArg abs e.symm).trans_le (s2_cs ((s2_glp x).sub (s2_glp z)) hH)
private theorem s2_greenPot_cont_of_memLp {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : MeasureTheory.MemLp H 2 (MeasureTheory.volume.restrict unitDisk)) :
    ContinuousOn (s2_greenPot H) (closure unitDisk) ∧
      (∀ ζ ∈ frontier unitDisk, s2_greenPot H ζ = 0) ∧
      (∀ x ∈ closure unitDisk, |s2_greenPot H x| ≤
        Real.sqrt ((2 * Real.pi)⁻¹) * Real.sqrt (∫ y in unitDisk, H y ^ 2)) := by
  refine ⟨fun w hw => continuousWithinAt_iff.mpr fun ε hε => ?_, fun z hz => ?_, fun x _ =>
    (s2_cs (s2_glp x) hH).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      (by simpa [one_div] using s2_green_sq_integral_le x)) (Real.sqrt_nonneg _))⟩
  · have t : Tendsto (fun x => Real.sqrt (∫ y in s2_D, (s2_G x y - s2_G w y) ^ 2) *
        Real.sqrt (∫ y in s2_D, H y ^ 2)) (nhdsWithin w s2_C) (nhds 0) := by
      simpa using ((Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
        (s2_green_L2_tendsto hw)).mul_const _
    obtain ⟨d, hd, b⟩ := mem_nhdsWithin_iff.mp (t.eventually (gt_mem_nhds hε))
    exact ⟨d, hd, fun x h l => (Real.dist_eq _ _).trans_lt ((s2_Ksb hH x w).trans_lt (b ⟨l, h⟩))⟩
  · rw [s2_frt, mem_sphere_zero_iff_norm] at hz
    simp [s2_greenPot, s2_g0 (Or.inl (s2_mD.not.mpr hz.not_lt))]
private theorem s2_greenPot_equicont :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ H : EuclideanSpace ℝ (Fin 2) → ℝ,
        MeasureTheory.MemLp H 2 (MeasureTheory.volume.restrict unitDisk) →
        ∫ y in unitDisk, H y ^ 2 ≤ 1 →
        ∀ x₁ ∈ closure unitDisk, ∀ x₂ ∈ closure unitDisk, ‖x₁ - x₂‖ < δ →
          |s2_greenPot H x₁ - s2_greenPot H x₂| < ε := by
  intro ε hε
  have c : ∀ z : s2_C, ∃ r > 0, ∀ x ∈ s2_C, ‖x - z.1‖ < 2 * r →
      ∫ y in s2_D, (s2_G x y - s2_G z.1 y) ^ 2 < (ε / 2) ^ 2 := fun z => by
    obtain ⟨s, hs, b⟩ := mem_nhdsWithin_iff.mp ((s2_green_L2_tendsto z.2).eventually
      (gt_mem_nhds (sq_pos_of_pos (half_pos hε))))
    exact ⟨s / 2, half_pos hs, fun x h d => b ⟨by
      simpa [dist_eq_norm, mul_div_cancel₀ s two_ne_zero] using d, h⟩⟩
  let R : s2_C → ℝ := fun z => (c z).choose; have hR : ∀ z, 0 < R z := fun z => (c z).choose_spec.1
  obtain ⟨t, hs⟩ := s2_kc.elim_finite_subcover (fun z : s2_C => ball z.1 (R z)) (fun _ => s2_oB)
    fun z h => mem_iUnion.mpr ⟨⟨z, h⟩, mem_ball_self (hR _)⟩
  obtain ⟨w, hw, _⟩ := mem_iUnion₂.mp (hs (s2_mc.mpr (by simp : ‖(0 : s2_P)‖ ≤ 1)))
  refine ⟨t.inf' ⟨w, hw⟩ R, (Finset.lt_inf'_iff _).mpr fun z _ => hR z,
    fun H hH h1 x₁ m₁ x₂ m₂ d => ?_⟩
  obtain ⟨z, zt, xz⟩ := mem_iUnion₂.mp (hs m₁)
  have b : ∀ x ∈ s2_C, ‖x - z.1‖ < 2 * R z → |s2_K H x - s2_K H z.1| < ε / 2 := fun x h l =>
    (s2_Ksb hH x z.1).trans_lt ((mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.mpr h1)).trans_lt ((Real.sqrt_lt_sqrt (setIntegral_nonneg s2_mB
        fun _ _ => sq_nonneg _) ((c z).choose_spec.2 x h l)).trans_eq
        (Real.sqrt_sq (half_pos hε).le)))
  have l1 : ‖x₁ - z.1‖ < R z := by simpa [dist_eq_norm] using xz
  have l2 : ‖x₂ - z.1‖ < 2 * R z := by
    have := Finset.inf'_le R zt; have t' := norm_sub_le (x₁ - z.1) (x₁ - x₂)
    rw [sub_sub_sub_cancel_left] at t'; linarith
  linarith [abs_sub_le (s2_K H x₁) (s2_K H z.1) (s2_K H x₂), abs_sub_comm (s2_K H z.1) (s2_K H x₂),
    b x₁ m₁ (by linarith [hR z]), b x₂ m₂ l2]
private lemma s2_fdi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U S : Set s2_P} (hU : IsOpen U) {w : s2_P} (hw : w ∈ U) {F : s2_P → s2_P → E}
    {F' : s2_P → s2_P → s2_P →L[ℝ] E} {b : s2_P → ℝ}
    (fm : ∀ x ∈ U, AEStronglyMeasurable (F x) (s2_r S)) (fi : IntegrableOn (F w) S)
    (dm : AEStronglyMeasurable (F' w) (s2_r S)) (hb : ∀ᵐ y ∂s2_r S, ∀ x ∈ U, ‖F' x y‖ ≤ b y)
    (bi : IntegrableOn b S) (hd : ∀ᵐ y ∂s2_r S, ∀ x ∈ U, HasFDerivAt (F · y) (F' x y) x) :
    HasFDerivAt (fun x => ∫ y in S, F x y) (∫ y in S, F' w y) w := by
  obtain ⟨r, hr, rU⟩ := isOpen_iff.mp hU w hw
  have di : IntegrableOn (F' w) S := bi.mono' dm (hb.mono fun _ h => h w hw)
  have lp : ∀ᵐ y ∂s2_r S, ∀ x ∈ ball w r, ‖F x y - F w y - F' w y (x - w)‖ ≤ 2 * b y * ‖x - w‖ :=
    (hb.and hd).mono fun y ⟨yb, yd⟩ x hx => by
      have s := ((convex_ball w r).segment_subset (mem_ball_self hr) hx).trans rU
      simpa only [map_sub, show F x y - F' w y x - (F w y - F' w y w) =
        F x y - F w y - (F' w y x - F' w y w) by abel] using
        (convex_segment w x).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := fun z => F z y - F' w y z)
          (fun z m => ((yd z (s m)).sub (F' w y).hasFDerivAt).hasFDerivWithinAt)
          (fun z m => (norm_sub_le (F' z y) (F' w y)).trans (by linarith [yb z (s m), yb w hw]))
          (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  let ev : s2_P → (s2_P →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E
  have bn := ball_mem_nhds w hr
  have qt : Tendsto (fun x => ∫ y in S, ‖x - w‖⁻¹ * ‖F x y - F w y - F' w y (x - w)‖) (nhds w)
      (nhds (∫ _ in S, (0 : ℝ))) :=
    tendsto_integral_filter_of_dominated_convergence (2 * b ·)
      (Eventually.mono bn fun x h => (((fm x (rU h)).sub fi.1).sub
        ((ev (x - w)).continuous.comp_aestronglyMeasurable dm)).norm.const_mul _)
      (Eventually.mono bn fun x h => (lp.and hb).mono fun y ⟨l, yb⟩ => by
        rw [Real.norm_of_nonneg (by positivity)]
        by_cases e : x = w; · simp [e, (norm_nonneg _).trans (yb w hw)]
        · exact (inv_mul_le_iff₀ (norm_sub_pos_iff.mpr e)).mpr ((l x h).trans_eq (mul_comm _ _)))
      (bi.const_mul 2) (hd.mono fun _ h => hasFDerivAt_iff_tendsto.mp (h w hw))
  rw [integral_zero] at qt
  exact hasFDerivAt_iff_tendsto.mpr (squeeze_zero' (Eventually.of_forall fun _ => by positivity)
    (Eventually.mono bn fun x h => by
      have i1 : IntegrableOn (fun y => F' w y (x - w)) S := (ev (x - w)).integrable_comp di
      have fx : IntegrableOn (F x) S := (((((bi.const_mul 2).mul_const ‖x - w‖).mono'
        (((fm x (rU h)).sub fi.1).sub i1.1) (lp.mono fun _ l => l x h)).add i1).add fi).congr
        (ae_of_all _ fun _ => by dsimp; abel)
      have i2 : IntegrableOn (fun y => F x y - F w y) S := fx.sub fi
      rw [show (∫ y in S, F' w y) (x - w) = ∫ y in S, F' w y (x - w) from
          ((ev (x - w)).integral_comp_comm di).symm, ← integral_sub fx fi,
        ← integral_sub i2 i1]
      exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans_eq
        (integral_const_mul _ _).symm) qt)
private lemma s2_c1i {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U S : Set s2_P} (hU : IsOpen U) {F : s2_P → s2_P → E} {F' : s2_P → s2_P → s2_P →L[ℝ] E}
    {b : s2_P → ℝ} (fm : ∀ x ∈ U, AEStronglyMeasurable (F x) (s2_r S))
    (fi : ∀ x ∈ U, IntegrableOn (F x) S) (dm : ∀ x ∈ U, AEStronglyMeasurable (F' x) (s2_r S))
    (dc : ∀ᵐ y ∂s2_r S, ContinuousOn (F' · y) U) (hb : ∀ᵐ y ∂s2_r S, ∀ x ∈ U, ‖F' x y‖ ≤ b y)
    (bi : IntegrableOn b S) (hd : ∀ᵐ y ∂s2_r S, ∀ x ∈ U, HasFDerivAt (F · y) (F' x y) x) :
    (∀ x ∈ U, HasFDerivAt (fun x => ∫ y in S, F x y) (∫ y in S, F' x y) x) ∧
      ContDiffOn ℝ 1 (fun x => ∫ y in S, F x y) U := by
  have f := fun x h => s2_fdi hU h fm (fi x h) (dm x h) hb bi hd
  have gc : ContinuousOn (fun x => ∫ y in S, F' x y) U := fun w h =>
    tendsto_integral_filter_of_dominated_convergence b
      (Eventually.mono (nhdsWithin_le_nhds (hU.mem_nhds h)) dm)
      (Eventually.mono (nhdsWithin_le_nhds (hU.mem_nhds h)) fun x m => hb.mono fun _ g => g x m)
      bi (dc.mono fun _ g => g w h)
  exact ⟨f, (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).mpr
    ⟨fun x h => (f x h).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr (gc.congr fun x h => (f x h).fderiv)⟩⟩
private lemma s2_lfd {w : s2_P → ℝ} {w' : s2_P → s2_P →L[ℝ] ℝ} {L : s2_P →L[ℝ] s2_P →L[ℝ] ℝ}
    {x : s2_P} (h1 : ∀ᶠ z in nhds x, HasFDerivAt w (w' z) z) (h2 : HasFDerivAt w' L x) :
    s2_L w x = L (s2_e 0) (s2_e 0) + L (s2_e 1) (s2_e 1) := by
  have d : ∀ v, deriv (fun s => deriv (fun r : ℝ => w (x + r • v)) s) 0 = L v v := fun v => by
    have l : ∀ s : ℝ, HasDerivAt (fun r => x + r • v) v s := fun s => by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x
    have h1' : ∀ᶠ z in nhds (x + (0 : ℝ) • v), HasFDerivAt w (w' z) z := by simpa using h1
    exact (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0
      ((by simpa using h2 : HasFDerivAt w' L (x + (0 : ℝ) • v)).comp_hasDerivAt 0 (l 0)))
      |>.congr_of_eventuallyEq (((l 0).continuousAt.eventually h1').mono fun s h =>
        (h.comp_hasDerivAt s (l s)).deriv)).deriv
  simp only [s2_L, planarLaplacian, d]
private lemma s2_lns (a b : ℝ) (x : s2_P) : s2_L (fun z => a * ‖z‖ ^ 2 + b) x = 4 * a := by
  rw [s2_lfd (w' := fun z => (2 * a) • innerSL ℝ z) (Eventually.of_forall fun z =>
    (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul a).add_const b).congr_fderiv
      (by ext; simp only [smul_apply, smul_eq_mul]; ring))
    (((innerSL ℝ : s2_P →L[ℝ] s2_P →L[ℝ] ℝ).hasFDerivAt (x := x)).const_smul (2 * a))]
  have i : ∀ j, innerSL ℝ (s2_e j) (s2_e j) = 1 := fun j => by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]; simp
  simp only [smul_apply, i, smul_eq_mul]; ring
private lemma s2_c2d {w : s2_P → ℝ} {U : Set s2_P} {x : s2_P} (hU : IsOpen U)
    (hw : ContDiffOn ℝ 2 w U) (hx : x ∈ U) :
    HasFDerivAt w (fderiv ℝ w x) x ∧ HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) x :=
  have c := hw.contDiffAt (hU.mem_nhds hx)
  ⟨(c.differentiableAt two_ne_zero).hasFDerivAt,
   ((c.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt⟩
private lemma s2_lc2 {w : s2_P → ℝ} {U : Set s2_P} {x : s2_P} (hU : IsOpen U)
    (hw : ContDiffOn ℝ 2 w U) (hx : x ∈ U) : s2_L w x =
      fderiv ℝ (fderiv ℝ w) x (s2_e 0) (s2_e 0) + fderiv ℝ (fderiv ℝ w) x (s2_e 1) (s2_e 1) :=
  s2_lfd (Eventually.mono (hU.mem_nhds hx) fun _ h => (s2_c2d hU hw h).1) (s2_c2d hU hw hx).2
private lemma s2_ls2 {u v : s2_P → ℝ} {U : Set s2_P} {x : s2_P} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (hx : x ∈ U) :
    fderiv ℝ (fderiv ℝ (u - v)) x = fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x ∧
      s2_L (u - v) x = s2_L u x - s2_L v x := by
  have e := (((s2_c2d hU hu hx).2.sub (s2_c2d hU hv hx).2).congr_of_eventuallyEq (Eventually.mono
    (hU.mem_nhds hx) fun _ h => ((s2_c2d hU hu h).1.sub (s2_c2d hU hv h).1).fderiv)).fderiv
  exact ⟨e, by rw [s2_lc2 hU (w := u - v) (hu.sub hv) hx, s2_lc2 hU hu hx, s2_lc2 hU hv hx, e]
               simp only [sub_apply]; ring⟩
private lemma s2_lct {w : s2_P → ℝ} {U : Set s2_P} (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U) :
    ContinuousOn (s2_L w) U := by
  have h := (hw.fderiv_of_isOpen hU le_rfl).continuousOn_fderiv_of_isOpen hU le_rfl
  let e := fun i => (ContinuousLinearMap.apply ℝ ℝ (s2_e i)).comp
    (ContinuousLinearMap.apply ℝ (s2_P →L[ℝ] ℝ) (s2_e i))
  exact (((e 0).continuous.comp_continuousOn h).add
    ((e 1).continuous.comp_continuousOn h)).congr fun _ m => s2_lc2 hU hw m
private lemma s2_ni2 (f : s2_P → ℝ) (x : s2_P) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  let e : (s2_P [×1]→L[ℝ] ℝ) ≃ₗᵢ[ℝ] (s2_P →L[ℝ] ℝ) := continuousMultilinearCurryFin1 ℝ s2_P ℝ
  rw [← norm_fderiv_iteratedFDeriv (n := 1), show iteratedFDeriv ℝ 1 f = e.symm ∘ fderiv ℝ f from
    funext fun _ => ContinuousMultilinearMap.ext fun _ => by simp [e, iteratedFDeriv_one_apply],
    e.symm.comp_fderiv]
  let A := fderiv ℝ (fderiv ℝ f) x; let B := e.symm.toLinearIsometry.toContinuousLinearMap.comp A
  exact le_antisymm (ContinuousLinearMap.opNorm_le_bound B (norm_nonneg A) fun v => by
      simpa [B] using A.le_opNorm v)
    (ContinuousLinearMap.opNorm_le_bound A (norm_nonneg B) fun v => by
      have := B.le_opNorm v; rwa [show ‖B v‖ = ‖A v‖ from e.symm.norm_map _] at this)
private noncomputable def s2_L1 : ℂ →L[ℝ] s2_P →L[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • ((ContinuousLinearMap.compL ℝ s2_P ℂ ℝ) Complex.reCLM).comp
    (((ContinuousLinearMap.compL ℝ s2_P ℂ ℂ).flip s2_z).comp (ContinuousLinearMap.mul ℝ ℂ))
private lemma s2_L1a (w : ℂ) (h : s2_P) : s2_L1 w h = (2 * Real.pi)⁻¹ * (w * s2_z h).re := rfl
private lemma s2_L1n (w : ℂ) : ‖s2_L1 w‖ ≤ (2 * Real.pi)⁻¹ * ‖w‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => (Real.norm_eq_abs _).trans_le (by
    rw [s2_L1a, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq (by simp [s2_zn]))
      (by positivity))
private lemma s2_L1r (x y : s2_P) : s2_L1 (-star (s2_z y) / (1 - star (s2_z y) * s2_z x)) =
    (2 * Real.pi * s2_ψ x y)⁻¹ • innerSL ℝ (‖y‖ ^ 2 • x - y) := by
  ext h; rw [s2_L1a, div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, s2_pzc]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, s2_inn, s2_nsq, s2_z,
    PiLp.sub_apply, PiLp.smul_apply]; simp; ring
private lemma s2_hlq {U S : Set s2_P} (hU : IsOpen U) (hS : MeasurableSet S) (hs : S ⊆ s2_D)
    {a b : s2_P → ℂ} {g : s2_P → ℝ} {B ρ : ℝ} (ha : Continuous a) (hb : Continuous b)
    (hb1 : ∀ y ∈ S, ‖b y‖ ≤ 1) (gm : AEStronglyMeasurable g (s2_r S)) (hB : 0 ≤ B)
    (gb : ∀ y ∈ S, |g y| ≤ B) (hρ : 0 < ρ)
    (hf : ∀ x ∈ U, ∀ y ∈ S, ρ ≤ ‖a y + b y * s2_z x‖ ∧ ‖a y + b y * s2_z x‖ ≤ 2) :
    let f := fun x y => a y + b y * s2_z x
    let w := fun x => ∫ y in S, ((4 * Real.pi)⁻¹ * Real.log (‖f x y‖ ^ 2)) * g y
    (∀ x ∈ U, IntegrableOn (fun y => ((4 * Real.pi)⁻¹ * Real.log (‖f x y‖ ^ 2)) * g y) S) ∧
      (∀ x ∈ U, IntegrableOn (fun y => g y • s2_L1 (b y / f x y)) S) ∧
      (∀ x ∈ U, HasFDerivAt w (∫ y in S, g y • s2_L1 (b y / f x y)) x) ∧
      ContDiffOn ℝ 2 w U ∧ (∀ x ∈ U, s2_L w x = 0) ∧
      (∀ x ∈ U, ‖iteratedFDeriv ℝ 2 w x‖ ≤ (1 / 2) * B * ρ⁻¹ ^ 2) := by
  intro f w; have sf := (lt_of_le_of_lt (measure_mono hs) s2_vf).ne
  have nz : ∀ x ∈ U, ∀ y ∈ S, f x y ≠ 0 := fun x m y n =>
    norm_ne_zero_iff.mp (lt_of_lt_of_le hρ (hf x m y n).1).ne'
  have qb : ∀ x ∈ U, ∀ y ∈ S, ‖b y / f x y‖ ≤ ρ⁻¹ := fun x m y n => by
    rw [norm_div, ← one_div]; exact div_le_div₀ zero_le_one (hb1 y n) hρ (hf x m y n).1
  have qm : ∀ x, AEStronglyMeasurable (fun y => b y / f x y) (s2_r S) :=
    fun _ => (by dsimp [f]; fun_prop : Measurable _).aestronglyMeasurable
  have gm' := Complex.continuous_ofReal.comp_aestronglyMeasurable gm
  have fm : ∀ x ∈ U, AEStronglyMeasurable
      (fun y => ((4 * Real.pi)⁻¹ * Real.log (‖f x y‖ ^ 2)) * g y) (s2_r S) :=
    fun _ _ => (by dsimp [f]; fun_prop : Measurable _).aestronglyMeasurable.mul gm
  have fi : ∀ x ∈ U, IntegrableOn (fun y => ((4 * Real.pi)⁻¹ * Real.log (‖f x y‖ ^ 2)) * g y) S :=
    fun x m => s2_ic hS hs (fm x m) (C := (4 * Real.pi)⁻¹ * (|Real.log (ρ ^ 2)| + 4) * B)
      fun y n => by
        obtain ⟨l, u⟩ := hf x m y n
        have : |Real.log (‖f x y‖ ^ 2)| ≤ |Real.log (ρ ^ 2)| + 4 := abs_le.mpr
          ⟨by linarith [Real.log_le_log (sq_pos_of_pos hρ) (pow_le_pow_left₀ hρ.le l 2),
              neg_abs_le (Real.log (ρ ^ 2))], (Real.log_le_sub_one_of_pos
            (sq_pos_of_pos (lt_of_lt_of_le hρ l))).trans (by nlinarith [abs_nonneg (Real.log (ρ ^
              2))])⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left this (by positivity)) (gb y n)
          (abs_nonneg _) (by positivity)
  let q1 := fun x y => (g y : ℂ) * (b y / f x y)
  have i1 : ∀ x ∈ U, IntegrableOn (q1 x) S := fun x m => s2_ic hS hs (gm'.mul (qm x)) fun y n => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (gb y n) (qb x m y n) (norm_nonneg _) hB
  have k1 : ∀ x y, g y • s2_L1 (b y / f x y) = s2_L1 (q1 x y) := fun _ _ => by
    simp [q1, Complex.real_smul, ← map_smul]
  have d1 : ∀ x ∈ U, HasFDerivAt w (∫ y in S, g y • s2_L1 (b y / f x y)) x := fun x m =>
    s2_fdi (F' := fun z y => g y • s2_L1 (b y / f z y)) hU m fm (fi x m)
      ((s2_L1.integrable_comp (i1 x m)).1.congr (ae_of_all _ fun y =>
      (k1 x y).symm)) ((ae_restrict_mem hS).mono fun y n z o => by
        rw [k1 z y]; exact (s2_L1n _).trans ((mul_le_mul_of_nonneg_left (by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (gb y n) (qb z o y n) (norm_nonneg _) hB) (by positivity))))
      (integrableOn_const (hs := sf)) ((ae_restrict_mem hS).mono fun y n z o => by
        have p : 0 < ‖f z y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (nz z o y n))
        have af : HasFDerivAt (fun u => a y + b y * s2_z u) (b y • s2_z) z :=
          ((s2_z.hasFDerivAt (x := z)).const_smul (b y)).const_add (a y)
        have nd := (hasStrictFDerivAt_norm_sq (f z y)).hasFDerivAt.comp z af
        exact (((nd.log p.ne').const_mul (4 * Real.pi)⁻¹).mul_const (g y)).congr_fderiv (by
          ext h; simp only [smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
            innerSL_apply_apply, s2_L1a, Complex.inner, div_eq_mul_inv, Complex.inv_def,
            smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_eq_norm_sq]
          field_simp [s2_p0, p.ne']; ring))
  let sZ : ℂ →L[ℝ] s2_P →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℂ).flip s2_z
  let q2 := fun x y => -((g y : ℂ) * (b y / f x y) ^ 2)
  have m2 : ∀ x, AEStronglyMeasurable (q2 x) (s2_r S) := fun x => (gm'.mul ((qm x).pow 2)).neg
  have b2 : ∀ y ∈ S, ∀ x ∈ U, ‖q2 x y‖ ≤ B * ρ⁻¹ ^ 2 := fun y n x m => by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_mul (gb y n) (pow_le_pow_left₀ (norm_nonneg _) (qb x m y n) 2) (by positivity) hB
  have bi : IntegrableOn (fun _ : s2_P => B * ρ⁻¹ ^ 2) S := integrableOn_const (hs := sf)
  have zn : ∀ c : ℂ, ‖sZ c‖ ≤ ‖c‖ := fun c => ContinuousLinearMap.opNorm_le_bound _
    (norm_nonneg c) fun v => by simp [sZ, s2_zn]
  obtain ⟨d2, c1⟩ := s2_c1i hU (fun x _ => gm'.mul (qm x)) i1
    (fun x _ => sZ.continuous.comp_aestronglyMeasurable (m2 x))
    ((ae_restrict_mem hS).mono fun y n x m => (sZ.continuous.continuousAt.comp
      ((((((continuousAt_const.add (continuousAt_const.mul s2_z.continuous.continuousAt)).inv₀
        (nz x m y n)).const_mul (b y)).pow 2).const_mul (g y : ℂ)).neg)).continuousWithinAt)
    ((ae_restrict_mem hS).mono fun y n x m => (zn _).trans (b2 y n x m)) bi
    ((ae_restrict_mem hS).mono fun y n x m => by
      have id' : HasDerivAt (fun u : ℂ => a y + b y * u) (b y) (s2_z x) := by
        simpa using ((hasDerivAt_id (s2_z x)).const_mul (b y)).const_add (a y)
      have cd := (((hasDerivAt_inv (nz x m y n)).comp (s2_z x) id').const_mul (b y)).const_mul
        (g y : ℂ)
      have hd : HasFDerivAt _ (sZ (q2 x y)) x :=
        ((cd.hasFDerivAt.restrictScalars ℝ).comp x s2_z.hasFDerivAt).congr_fderiv
          (by ext; have h0 := nz x m y n; simp [sZ, q2, f, div_eq_mul_inv]; field_simp [h0])
      exact hd.congr_of_eventuallyEq (.of_forall fun _ => by
        dsimp only [Pi.mul_apply, q1, f, Function.comp_apply]; rw [div_eq_mul_inv]))
  have we : ∀ x ∈ U, (∫ y in S, g y • s2_L1 (b y / f x y)) = s2_L1 (∫ y in S, q1 x y) := fun x m =>
    (integral_congr_ae (ae_of_all _ (k1 x))).trans (s2_L1.integral_comp_comm (i1 x m))
  have wd : ∀ x ∈ U, HasFDerivAt (fun z => s2_L1 (∫ y in S, q1 z y))
      (s2_L1.comp (sZ (∫ y in S, q2 x y))) x := fun x m =>
    (sZ.integral_comp_comm (bi.mono' (m2 x) ((ae_restrict_mem hS).mono fun y n => b2 y n x m))) ▸
      s2_L1.hasFDerivAt.comp x (d2 x m)
  refine ⟨fi, fun x m => (s2_L1.integrable_comp (i1 x m)).congr
      (ae_of_all _ fun y => (k1 x y).symm), d1,
    (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hU).mpr
      ⟨fun x m => (d1 x m).differentiableAt.differentiableWithinAt, by simp,
        (s2_L1.contDiff.comp_contDiffOn c1).congr fun x m => (d1 x m).fderiv.trans (we x m)⟩,
    fun x m => ?_, fun x m => ?_⟩
  · rw [s2_lfd (Eventually.mono (hU.mem_nhds m) fun z o => we z o ▸ d1 z o) (wd x m)]
    simp [sZ, s2_L1a, show s2_z (s2_e 0) = 1 by simp [s2_z],
      show s2_z (s2_e 1) = Complex.I by simp [s2_z]]
  · rw [s2_ni2, ((wd x m).congr_of_eventuallyEq (Eventually.mono (hU.mem_nhds m) fun z o =>
      (d1 z o).fderiv.trans (we z o))).fderiv]
    have ib : ‖∫ y in S, q2 x y‖ ≤ Real.pi * (B * ρ⁻¹ ^ 2) :=
      (norm_integral_le_of_norm_le bi ((ae_restrict_mem hS).mono fun y n => b2 y n x m)).trans
        (by rw [setIntegral_const, smul_eq_mul]
            exact mul_le_mul_of_nonneg_right (s2_vr ▸ measureReal_mono hs s2_vf.ne) (by positivity))
    refine (ContinuousLinearMap.opNorm_le_bound _
      (show 0 ≤ (2 * Real.pi)⁻¹ * ‖∫ y in S, q2 x y‖ by positivity) fun v : s2_P =>
        (s2_L1n _).trans (by change _ * ‖(∫ y in S, q2 x y) • s2_z v‖ ≤ _
                             rw [norm_smul, s2_zn, mul_assoc])).trans
      ((mul_le_mul_of_nonneg_left ib (by positivity)).trans_eq (by field_simp [s2_p0]))
private lemma s2_rhl {U : Set s2_P} (hU : IsOpen U) {g : s2_P → ℝ} {B ρ : ℝ}
    (gm : AEStronglyMeasurable g s2_m) (hB : 0 ≤ B) (gb : ∀ y ∈ s2_D, |g y| ≤ B) (hρ : 0 < ρ)
    (hr : ∀ x ∈ U, ‖x‖ + ρ ≤ 1) :
    let u := fun x => ∫ y in s2_D, ((4 * Real.pi)⁻¹ * Real.log (s2_ψ x y)) * g y
    let K := fun x y => (2 * Real.pi * s2_ψ x y)⁻¹ • innerSL ℝ (‖y‖ ^ 2 • x - y)
    (∀ x ∈ U, IntegrableOn (fun y => ((4 * Real.pi)⁻¹ * Real.log (s2_ψ x y)) * g y) s2_D) ∧
      (∀ x ∈ U, IntegrableOn (fun y => g y • K x y) s2_D) ∧
      (∀ x ∈ U, HasFDerivAt u (∫ y in s2_D, g y • K x y) x) ∧ ContDiffOn ℝ 2 u U ∧
      (∀ x ∈ U, s2_L u x = 0) ∧ (∀ x ∈ U, ‖iteratedFDeriv ℝ 2 u x‖ ≤ (1 / 2) * B * ρ⁻¹ ^ 2) := by
  have o := s2_hlq hU s2_mB Subset.rfl (a := fun _ => 1) (b := fun y => -star (s2_z y))
    continuous_const (continuous_star.comp s2_z.continuous).neg
    (fun y h => by simp [s2_zn, (s2_mD.mp h).le]) gm hB gb hρ fun x m y n => by
      have c := s2_pcz (s2_mc.mpr (show ‖x‖ ≤ 1 by linarith [hr x m])) (s2_sc n)
      have mx : ‖x‖ * ‖y‖ ≤ ‖x‖ := mul_le_of_le_one_right (norm_nonneg x) (s2_mD.mp n).le
      simp only [neg_mul, ← sub_eq_add_neg]; exact ⟨by linarith [hr x m, c.1], c.2⟩
  dsimp only at o; simp_rw [neg_mul, ← sub_eq_add_neg, s2_pzc, s2_L1r] at o; exact o
private noncomputable def s2_greenGrad (x y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (2 * Real.pi * s2_greenPsi x y)⁻¹ • innerSL ℝ (‖y‖ ^ 2 • x - y) -
    (2 * Real.pi * ‖x - y‖ ^ 2)⁻¹ • innerSL ℝ (x - y)
private noncomputable abbrev s2_V := s2_greenGrad
private noncomputable abbrev s2_nK (x y : s2_P) : s2_P →L[ℝ] ℝ :=
  (2 * Real.pi * ‖x - y‖ ^ 2)⁻¹ • innerSL ℝ (x - y)
private lemma s2_Vz (x y : s2_P) : s2_V x y =
    s2_L1 (-star (s2_z y) / (1 - star (s2_z y) * s2_z x) - 1 / (s2_z x - s2_z y)) := by
  have d : s2_L1 (1 / (s2_z x - s2_z y)) = s2_nK x y := by
    ext h; rw [s2_L1a, div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, ← map_sub, s2_zn]
    have r1 : ∀ q, (s2_z q).re = q.ofLp 0 := fun q => by simp [s2_z]
    have r2 : ∀ q, (s2_z q).im = q.ofLp 1 := fun q => by simp [s2_z]
    simp only [s2_nK, smul_apply, innerSL_apply_apply, smul_eq_mul, s2_inn, PiLp.sub_apply,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, r1, r2]; ring
  rw [map_sub, s2_L1r, d]; rfl
private theorem s2_greenGrad_norm_le {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure unitDisk) (hy : y ∈ unitDisk) (hxy : x ≠ y) :
    ‖s2_greenGrad x y‖ ≤ (Real.pi * ‖x - y‖)⁻¹ := by
  have d := norm_sub_pos_iff.mpr hxy
  have p : ‖x - y‖ ≤ ‖1 - star (s2_z y) * s2_z x‖ := by
    nlinarith [s2_pzc x y ▸ s2_pd2 hx (s2_sc hy), norm_nonneg (1 - star (s2_z y) * s2_z x)]
  change ‖s2_V x y‖ ≤ _; rw [s2_Vz]
  have nb : ‖-star (s2_z y) / (1 - star (s2_z y) * s2_z x) - 1 / (s2_z x - s2_z y)‖ ≤
      2 * ‖x - y‖⁻¹ := (norm_sub_le _ _).trans (by
    rw [norm_div, norm_div, norm_neg, norm_star, s2_zn, norm_one, ← map_sub, s2_zn, one_div,
      two_mul]
    exact add_le_add ((div_le_div₀ zero_le_one (s2_mD.mp hy).le d p).trans_eq (one_div _)) le_rfl)
  exact (s2_L1n _).trans ((mul_le_mul_of_nonneg_left nb (by positivity)).trans_eq
    (by field_simp [s2_p0, d.ne']))
private lemma s2_gc {H : s2_P → ℝ} {B : ℝ} (hm : AEStronglyMeasurable H s2_m) (hB : 0 ≤ B)
    (hb : ∀ y ∈ s2_D, |H y| ≤ B) :
    (∀ x ∈ s2_C, IntegrableOn (fun y => H y • s2_V x y) s2_D) ∧
      ContinuousOn (fun x => ∫ y in s2_D, H y • s2_V x y) s2_C ∧
      (∀ x ∈ s2_C, ‖∫ y in s2_D, H y • s2_V x y‖ ≤ 4 * B) := by
  have bm : ∀ x ∈ s2_C, ∀ᵐ y ∂s2_m, ‖H y • s2_V x y‖ ≤ B * (Real.pi * ‖x - y‖)⁻¹ := fun x m =>
    (s2_aen x).mono fun y ⟨n, e⟩ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hb y n) (s2_greenGrad_norm_le m n e) (norm_nonneg _) hB
  have vm : ∀ x, AEStronglyMeasurable (s2_V x) s2_m := fun x =>
    (by fun_prop : Measurable fun y => s2_L1 (-star (s2_z y) / (1 - star (s2_z y) * s2_z x) -
      1 / (s2_z x - s2_z y))).aestronglyMeasurable.congr (ae_of_all _ fun y => (s2_Vz x y).symm)
  have vi : ∀ x ∈ s2_C, IntegrableOn (fun y => H y • s2_V x y) s2_D := fun x m =>
    ((s2_iD m).1.const_mul B).mono' (hm.smul (vm x)) (bm x m)
  refine ⟨vi, fun w hw => ?_, fun x m => (norm_integral_le_of_norm_le ((s2_iD m).1.const_mul B)
    (bm x m)).trans (by rw [integral_const_mul]; nlinarith [(s2_iD m).2])⟩
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let F := fun x y => ‖H y • (s2_V x y - s2_V w y)‖
  have fi : ∀ x ∈ s2_C, IntegrableOn (F x) s2_D := fun x m =>
    ((vi x m).sub (vi w hw)).norm.congr (ae_of_all _ fun _ => by simp [F, smul_sub])
  refine squeeze_zero_norm' (Eventually.mono self_mem_nhdsWithin fun x m => by
    rw [Real.norm_of_nonneg (norm_nonneg _), ← integral_sub (vi x m) (vi w hw)]
    simpa only [F, smul_sub] using norm_integral_le_integral_norm
      fun y => H y • s2_V x y - H y • s2_V w y)
    (s2_spl F (fun _ _ _ _ => norm_nonneg _) fi (fun ε hε => ?_) (fun r hr => ?_)
      fun y hy ne => ?_)
  · let r := ε / (12 * (B + 1)); refine ⟨r, by positivity, fun x m xx => ?_⟩
    let A := s2_D ∩ ball w (2 * r)
    have g : ∀ z ∈ s2_C, ∀ R > 0, A ⊆ ball z R → ∫ y in A, ‖H y • s2_V z y‖ ≤ 2 * B * R :=
      fun z o R hR s => let ⟨i, v⟩ := s2_ib z hR
        (integral_mono_ae ((vi z o).mono_set inter_subset_left).norm ((i.mono_set s).const_mul B)
          (ae_restrict_of_ae_restrict_of_subset inter_subset_left (bm z o))).trans
          (by rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left (setIntegral_mono_set i
            (ae_of_all _ fun _ => by positivity) s.eventuallyLE) hB).trans_eq (by rw [v]; ring))
    have i1 := ((vi x m).mono_set (s := A) inter_subset_left).norm
    have i0 := ((vi w hw).mono_set (s := A) inter_subset_left).norm
    have : 10 * B * r < ε := by
      dsimp [r]; rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]; nlinarith
    linarith [(setIntegral_mono ((fi x m).mono_set inter_subset_left) (i1.add i0) fun y => by
      dsimp only [F]; rw [smul_sub]; exact norm_sub_le _ _).trans_eq (integral_add i1 i0),
      g x m (3 * r) (by positivity) (s2_asb xx), g w hw (2 * r) (by positivity) inter_subset_right]
  · refine ⟨B * (2 * (Real.pi * r)⁻¹), fun x m xx y hy => ?_⟩
    have g : ∀ z ∈ s2_C, r ≤ ‖z - y‖ → ‖s2_V z y‖ ≤ (Real.pi * r)⁻¹ := fun z o h =>
      (s2_greenGrad_norm_le o hy.1 fun e => by simp [e] at h; linarith).trans
        (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left h Real.pi_pos.le))
    dsimp [F]; rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hb y hy.1) ((norm_sub_le _ _).trans
      (by linarith [g x m (s2_age xx hy.2).1, g w hw (s2_age xx hy.2).2])) (norm_nonneg _) hB
  · have d : s2_z w - s2_z y ≠ 0 := fun e =>
      ne (norm_sub_eq_zero_iff.mp (by rw [← s2_zn, map_sub, e, norm_zero]))
    have p : 1 - star (s2_z y) * s2_z w ≠ 0 := fun e => (norm_sub_pos_iff.mpr ne).not_ge (by
      have := s2_pzc w y; simp only [e, norm_zero, zero_pow two_ne_zero] at this
      nlinarith [s2_pd2 hw (s2_sc hy)])
    have vc : ContinuousAt (s2_V · y) w := by
      simp_rw [s2_Vz]; exact s2_L1.continuous.continuousAt.comp
        ((continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul
          s2_z.continuous.continuousAt)) p).sub
          (continuousAt_const.div (s2_z.continuous.continuousAt.sub continuousAt_const) d))
    have fc : ContinuousAt (F · y) w := ((vc.sub continuousAt_const).const_smul (H y)).norm
    simpa [F] using fc.continuousWithinAt.tendsto
set_option maxHeartbeats 800000 in
private lemma s2_nhd {H : s2_P → ℝ} {B : ℝ} (hm : AEStronglyMeasurable H s2_m) (hB : 0 ≤ B)
    (hb : ∀ y ∈ s2_D, |H y| ≤ B) {w : s2_P} (hw : w ∈ s2_D) :
    let u := fun x => ∫ y in s2_D, ((4 * Real.pi)⁻¹ * Real.log (‖x - y‖ ^ 2)) * H y
    IntegrableOn (fun y => ((4 * Real.pi)⁻¹ * Real.log (‖w - y‖ ^ 2)) * H y) s2_D ∧
      IntegrableOn (fun y => H y • s2_nK w y) s2_D ∧
      HasFDerivAt u (∫ y in s2_D, H y • s2_nK w y) w ∧ HasFDerivAt (s2_K H)
        (∫ y in s2_D, H y • s2_V w y) w := by
  obtain ⟨vi, vc, _⟩ := s2_gc hm hB hb
  let ρ := (1 - ‖w‖) / 2; have hρ : 0 < ρ := by dsimp [ρ]; linarith [s2_mD.mp hw]
  have zr : ∀ z ∈ ball w ρ, ‖z‖ + ρ ≤ 1 := fun z h => by
    have l : ‖z - w‖ < ρ := by simpa [dist_eq_norm] using h
    have t := (norm_add_le w (z - w)).trans_lt (add_lt_add_right l _); rw [add_sub_cancel] at t
    dsimp [ρ] at t ⊢; linarith
  have sb : ball w ρ ⊆ s2_D := fun z h => s2_mD.mpr (by linarith [zr z h])
  obtain ⟨ri, r1, rd, r2, _, _⟩ := s2_rhl s2_oB hm hB hb hρ zr
  let fn : ℝ → s2_P → s2_P → ℝ :=
    fun e x y => ((4 * Real.pi)⁻¹ * Real.log (‖x - y‖ ^ 2 + e ^ 2)) * H y
  let kn : ℝ → s2_P → s2_P → s2_P →L[ℝ] ℝ :=
    fun e x y => (2 * Real.pi * (‖x - y‖ ^ 2 + e ^ 2))⁻¹ • innerSL ℝ (x - y)
  let W : s2_P → s2_P →L[ℝ] ℝ := fun x => ∫ y in s2_D, H y • s2_nK x y
  have cm : ∀ c : ℝ, ∀ z : s2_P, Measurable fun y : s2_P =>
      (2 * Real.pi * (‖z - y‖ ^ 2 + c))⁻¹ • innerSL ℝ (z - y) := fun _ _ =>
    (continuous_const.mul (((continuous_const.sub continuous_id).norm.pow 2).add
      continuous_const)).measurable.inv.smul
      ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id)).measurable
  have ni : ∀ z ∈ s2_D, IntegrableOn (fun y => H y • s2_nK z y) s2_D := fun z m =>
    ((s2_iD (s2_sc m)).1.const_mul B).mono' (hm.smul ((cm 0 z).aestronglyMeasurable.congr
      (ae_of_all _ fun _ => by simp only [s2_nK, add_zero])))
      ((s2_aen z).mono fun y ⟨n, ne⟩ => by
        have d := norm_sub_pos_iff.mpr ne
        rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (by positivity),
          innerSL_apply_norm]
        refine mul_le_mul (hb y n) ?_ (by positivity) hB
        rw [show (2 * Real.pi * ‖z - y‖ ^ 2)⁻¹ * ‖z - y‖ = 2⁻¹ * (Real.pi * ‖z - y‖)⁻¹ by
          field_simp [s2_p0, d.ne']]
        linarith [inv_pos.mpr (mul_pos Real.pi_pos d)])
  have fm : ∀ e x, AEStronglyMeasurable (fn e x) s2_m :=
    fun e x => (by fun_prop : Measurable fun y =>
      (4 * Real.pi)⁻¹ * Real.log (‖x - y‖ ^ 2 + e ^ 2)).aestronglyMeasurable.mul hm
  have fb : ∀ {e z}, |e| < 1 → z ∈ s2_D →
      ∀ᵐ y ∂s2_m, ‖fn e z y‖ ≤ 2 * B * (Real.pi * ‖z - y‖)⁻¹ := fun {e z} he zd =>
    (s2_aen z).mono fun y ⟨n, ne⟩ => by
      have d := norm_sub_pos_iff.mpr ne; have d2 := s2_d2 (s2_sc zd) n
      have l1 := Real.log_le_log (sq_pos_of_pos d) (le_add_of_nonneg_right (sq_nonneg e))
      rw [Real.log_pow, Nat.cast_ofNat, ← neg_neg (Real.log _), ← Real.log_inv] at l1
      have a : |Real.log (‖z - y‖ ^ 2 + e ^ 2)| ≤ 8 * ‖z - y‖⁻¹ := abs_le.mpr
        ⟨by linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr d), inv_pos.mpr d],
          (Real.log_le_sub_one_of_pos (by positivity)).trans
            ((show ‖z - y‖ ^ 2 + e ^ 2 - 1 ≤ 4 by nlinarith [abs_lt.mp he]).trans
              ((le_mul_inv_iff₀ d).mpr (by linarith)))⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left a (by positivity)) (hb y n) (abs_nonneg _)
        (by positivity)).trans_eq (by field_simp [s2_p0, d.ne']; ring)
  have fl : ∀ {z}, z ∈ s2_D → IntegrableOn (fn 0 z) s2_D ∧
      Tendsto (fun e => ∫ y in s2_D, fn e z y) (nhdsWithin 0 (Ioi 0))
        (nhds (∫ y in s2_D, fn 0 z y)) := fun {z} zd =>
    let bi := (s2_iD (s2_sc zd)).1.const_mul (2 * B)
    ⟨bi.mono' (fm 0 z) (fb (by simp) zd), tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun e => fm e z) (Eventually.mono (nhdsWithin_le_nhds
        (ball_mem_nhds 0 one_pos)) fun _ h => fb (by simpa using h) zd) bi
      ((s2_aen z).mono fun y ⟨_, ne⟩ => ((((Real.continuousAt_log
        (by simpa using sub_ne_zero.mpr ne)).comp (continuousAt_const.add
        (continuousAt_id.pow 2))).const_mul _).mul
        continuousAt_const).continuousWithinAt.tendsto)⟩
  have nd : ∀ {e}, 0 < e → e < 1 → ∀ z ∈ s2_D, HasFDerivAt (fun x => ∫ y in s2_D, fn e x y)
      (∫ y in s2_D, H y • kn e z y) z ∧ ‖(∫ y in s2_D, H y • kn e z y) - W z‖ ≤ 2 * B * e :=
    fun {e} he e1 z hz => by
      have kb : ∀ y ∈ s2_D, ∀ x ∈ s2_D, ‖H y • kn e x y‖ ≤ B * (Real.pi * e)⁻¹ := fun y n x _ => by
        have q : (2 * Real.pi * (‖x - y‖ ^ 2 + e ^ 2))⁻¹ * ‖x - y‖ ≤ (Real.pi * e)⁻¹ := by
          have : 0 < 2 * Real.pi * (‖x - y‖ ^ 2 + e ^ 2) := by positivity
          rw [inv_mul_eq_div, ← one_div, div_le_div_iff₀ this (mul_pos Real.pi_pos he)]
          nlinarith [sq_nonneg (‖x - y‖ - e), Real.pi_pos]
        rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (by positivity),
          innerSL_apply_norm]; exact mul_le_mul (hb y n) q (by positivity) hB
      have km := hm.smul (cm (e ^ 2) z).aestronglyMeasurable
      refine ⟨s2_fdi s2_oB hz (fun x _ => fm e x)
        (((s2_iD (s2_sc hz)).1.const_mul (2 * B)).mono' (fm e z)
          (fb (by rwa [abs_of_pos he]) hz)) km ((ae_restrict_mem s2_mB).mono kb)
        (integrableOn_const (hs := s2_vf.ne)) ((ae_restrict_mem s2_mB).mono fun y _ x _ =>
          (((((((hasFDerivAt_id x).sub_const y).norm_sq).add_const (e ^ 2)).log
            (by positivity)).const_mul (4 * Real.pi)⁻¹).mul_const (H y)).congr_fderiv (by
              have : ‖x - y‖ ^ 2 + e ^ 2 ≠ 0 := by positivity
              ext; simp only [kn, smul_apply, innerSL_apply_apply, smul_eq_mul, id_eq,
                ContinuousLinearMap.comp_id]; field_simp [s2_p0]; ring)), ?_⟩
      let g : ℝ → ℝ := fun r => (2 * Real.pi)⁻¹ * (e ^ 2 / (r * (r ^ 2 + e ^ 2)))
      have re : EqOn (fun r => 2 * Real.pi * r * g r) (fun r => (1 + (r / e) ^ 2)⁻¹) (Ioo 0 2) :=
        fun r h => by have : r ^ 2 + e ^ 2 ≠ 0 := by positivity
                      dsimp [g]; field_simp [s2_p0, h.1.ne', he.ne']; ring
      have rc : Continuous fun r : ℝ => (1 + (r / e) ^ 2)⁻¹ :=
        (continuous_const.add ((continuous_id.div_const e).pow 2)).inv₀
          fun r => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg (r / e)))
      have gn : ∀ r, 0 < r → 0 ≤ g r := fun r h => mul_nonneg (by positivity)
        (div_nonneg (sq_nonneg e) (mul_nonneg h.le (add_nonneg (sq_nonneg r) (sq_nonneg e))))
      obtain ⟨bi, bv⟩ := s2_rad z (R := 2) (g := g) (by fun_prop : Measurable g)
        (fun r h => gn r h.1)
        ((rc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun re.symm s2_mI)
      have zc := s2_sc hz
      have ki : IntegrableOn (fun y => H y • kn e z y) s2_D :=
        s2_ic s2_mB Subset.rfl km fun y n => kb y n z hz
      rw [← integral_sub ki (ni z hz)]
      refine (norm_integral_le_of_norm_le ((bi.mono_set (s2_sb2 zc)).const_mul B)
        ((s2_aen z).mono fun y ⟨n, ne⟩ => ?_)).trans ?_
      · have d := norm_sub_pos_iff.mpr ne; have : ‖z - y‖ ^ 2 + e ^ 2 ≠ 0 := by positivity
        have hss : H y • kn e z y - H y • s2_nK z y = H y • (kn e z y - s2_nK z y) :=
          (smul_sub (H y) (kn e z y) (s2_nK z y)).symm
        change ‖H y • kn e z y - H y • s2_nK z y‖ ≤ _
        have hkp : 0 ≤ (2 * Real.pi)⁻¹ * (e ^ 2 / (‖z - y‖ ^ 2 * (‖z - y‖ ^ 2 + e ^ 2))) :=
          mul_nonneg (inv_nonneg.2 (mul_nonneg zero_le_two Real.pi_pos.le))
            (div_nonneg (sq_nonneg e) (by positivity))
        rw [hss, norm_smul, Real.norm_eq_abs, show kn e z y - s2_nK z y =
          (-(2 * Real.pi)⁻¹ * (e ^ 2 / (‖z - y‖ ^ 2 * (‖z - y‖ ^ 2 + e ^ 2)))) • innerSL ℝ (z - y)
            by
            ext; simp only [kn, s2_nK, sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
            field_simp [s2_p0, d.ne']; ring, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
          neg_mul, abs_neg, abs_of_nonneg hkp]
        exact (mul_le_mul_of_nonneg_right (hb y n) (mul_nonneg hkp d.le)).trans_eq
          (by dsimp [g]; field_simp [s2_p0, d.ne'])
      · rw [integral_const_mul, show 2 * B * e = B * (2 * e) by ring]
        refine mul_le_mul_of_nonneg_left ((setIntegral_mono_set bi
          (ae_of_all _ fun _ => by positivity)
            (s2_sb2 zc).eventuallyLE).trans ?_) hB
        rw [bv, setIntegral_congr_fun s2_mI re, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_two,
          intervalIntegral.integral_comp_div (f := fun u => (1 + u ^ 2)⁻¹) he.ne',
          integral_inv_one_add_sq, zero_div, Real.arctan_zero, sub_zero, smul_eq_mul]
        nlinarith [Real.arctan_lt_pi_div_two (2 / e), Real.pi_le_four]
  have w0 : w ∈ Metric.ball w ρ := Metric.mem_ball_self hρ
  have wc1 : ContinuousOn (fun z => ∫ y in s2_D,
      H y • ((2 * Real.pi * s2_ψ z y)⁻¹ • innerSL ℝ (‖y‖ ^ 2 • z - y))) (ball w ρ) :=
    ((r2.of_le one_le_two).continuousOn_fderiv_of_isOpen s2_oB le_rfl).congr
      fun z m => (rd z m).fderiv.symm
  have wc : ContinuousAt W w := ((wc1.sub ((vc.mono s2_sc).mono sb)).congr fun z m => by
    dsimp only [W, Pi.sub_apply]
    rw [← integral_sub (r1 z m) (vi z (s2_sc (sb m)))]
    exact integral_congr_ae (ae_of_all _ fun y => by
      dsimp only [s2_V, s2_greenGrad, s2_nK, s2_ψ]
      rw [← smul_sub, sub_sub_cancel])).continuousAt (s2_oB.mem_nhds w0)
  have df : HasFDerivAt (fun x => ∫ y in s2_D, fn 0 x y) (W w) w :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun c hc => by
      obtain ⟨d, hd, db⟩ := Metric.mem_nhds_iff.mp (wc.eventually (ball_mem_nhds _ hc))
      obtain ⟨r, hr, rD⟩ := isOpen_iff.mp s2_oB w hw
      have t0 : Tendsto (fun e : ℝ => e) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      filter_upwards [ball_mem_nhds (0 : s2_P) (lt_min hr hd)] with h hh
      rw [mem_ball_zero_iff, lt_min_iff] at hh
      have hw1 : w + h ∈ Metric.ball w r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh.1
      have hw2 : w + h ∈ Metric.ball w d := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh.2
      have s := ((convex_ball w r).segment_subset (Metric.mem_ball_self hr) hw1).trans rD
      have vt : Tendsto (fun e => (∫ y in s2_D, H y • kn e w y) h) (nhdsWithin 0 (Ioi 0))
          (nhds (W w h)) := tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm'
        (Eventually.mono (Ioo_mem_nhdsGT one_pos) fun e ⟨he, e1⟩ => (Real.norm_of_nonneg
          (norm_nonneg _)).trans_le (((_ - W w).le_opNorm h).trans
            (mul_le_mul_of_nonneg_right (nd he e1 w hw).2 (norm_nonneg h))))
        (by simpa using (t0.const_mul (2 * B)).mul_const ‖h‖))
      rw [Real.norm_eq_abs]
      exact le_of_tendsto_of_tendsto (((fl (s (right_mem_segment ℝ _ _))).2.sub (fl hw).2).sub
        vt).abs
        (by simpa using (tendsto_const_nhds (x := c).add (t0.const_mul (4 * B))).mul_const ‖h‖)
        (Eventually.mono (Ioo_mem_nhdsGT one_pos) fun e ⟨he, e1⟩ => by
          let Ve := fun z => ∫ y in s2_D, H y • kn e z y
          have hseg := (convex_segment w (w + h)).norm_image_sub_le_of_norm_hasFDerivWithin_le
            (f := fun z => (∫ y in s2_D, fn e z y) - Ve w z) (C := c + 4 * B * e)
            (fun z m => ((nd he e1 z (s m)).1.sub (Ve w).hasFDerivAt).hasFDerivWithinAt)
            (fun z m => by
              have hm2 := (convex_ball w d).segment_subset (Metric.mem_ball_self hd) hw2 m
              have l : ‖W z - W w‖ < c := by rw [← dist_eq_norm]; exact db hm2
              have hnt : ‖Ve z - Ve w‖ ≤ ‖Ve z - W z‖ + ‖W z - W w‖ + ‖W w - Ve w‖ := by
                rw [show Ve z - Ve w = (Ve z - W z) + (W z - W w) + (W w - Ve w) by abel]
                exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
              have hb1 : ‖Ve z - W z‖ ≤ 2 * B * e := (nd he e1 z (s m)).2
              have hb2 : ‖W w - Ve w‖ ≤ 2 * B * e :=
                (norm_sub_rev (W w) (Ve w)).trans_le (nd he e1 w hw).2
              change ‖Ve z - Ve w‖ ≤ c + 4 * B * e
              linarith)
            (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
          rw [Real.norm_eq_abs, add_sub_cancel_left, map_add] at hseg
          exact (le_of_eq (congrArg abs (by dsimp only [Ve]; ring))).trans hseg))
  have n0 : ∀ x, fn 0 x = fun y => ((4 * Real.pi)⁻¹ * Real.log (‖x - y‖ ^ 2)) * H y :=
    fun _ => by ext; simp [fn]
  simp only [n0] at fl df
  have hsd : HasFDerivAt (s2_K H) (∫ y in s2_D, H y • s2_V w y) w :=
    (((rd w w0).sub df).congr_of_eventuallyEq (Eventually.mono (s2_oB.mem_nhds w0) fun z m => by
      dsimp only [s2_K, s2_greenPot, Pi.sub_apply]
      rw [← integral_sub (ri z m) (fl (sb m)).1]
      exact integral_congr_ae ((s2_aen z).mono fun y ⟨n, ne⟩ => by
        change s2_G z y * H y = _; rw [s2_gl4 (sb m) n ne]; ring))).congr_fderiv
      ((integral_sub (r1 w w0) (ni w hw)).symm.trans (by simp_rw [← smul_sub]; rfl))
  exact ⟨(fl hw).1, ni w hw, df, hsd⟩
private theorem s2_greenPot_c1_of_bdd {H : EuclideanSpace ℝ (Fin 2) → ℝ} {B : ℝ}
    (hHm : AEStronglyMeasurable H (volume.restrict unitDisk)) (hB0 : 0 ≤ B)
    (hHb : ∀ y ∈ unitDisk, |H y| ≤ B) :
    let V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      fun x => ∫ y in unitDisk, H y • s2_greenGrad x y
    ContinuousOn V (closure unitDisk) ∧
      (∀ x ∈ closure unitDisk, ‖V x‖ ≤ 4 * B) ∧
      (∀ x ∈ unitDisk, HasFDerivAt (s2_greenPot H) (V x) x) ∧
      ContDiffOn ℝ 1 (s2_greenPot H) unitDisk ∧
      (∀ x ∈ closure unitDisk, |s2_greenPot H x| ≤ 4 * B * (1 - ‖x‖)) := by
  intro V; obtain ⟨_, vc, vb⟩ := s2_gc hHm hB0 hHb
  have d := fun x (h : x ∈ s2_D) => (s2_nhd hHm hB0 hHb h).2.2.2
  obtain ⟨uc, u0, _⟩ := s2_greenPot_cont_of_memLp (s2_lpb hHm B hHb)
  refine ⟨vc, vb, d, (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) s2_oB).mpr
    ⟨fun x h => (d x h).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr ((vc.mono s2_sc).congr fun x h => (d x h).fderiv)⟩, fun x m => ?_⟩
  have rd : ∀ q : s2_P, ‖q‖ = 1 → ‖x‖ • q = x → |s2_K H x| ≤ 4 * B * (1 - ‖x‖) := fun q q1 qx => by
    rcases lt_or_eq_of_le (s2_mc.mp m) with l | e
    · have cl : ∀ t ∈ Icc ‖x‖ 1, t • q ∈ s2_C := fun t h => s2_mc.mpr (by
        rw [norm_smul, Real.norm_of_nonneg ((norm_nonneg x).trans h.1), q1, mul_one]; exact h.2)
      simpa [u0 q (by simp [s2_frt, q1]), qx] using
        norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun t : ℝ => s2_K H (t • q))
          (uc.comp (continuous_id.smul continuous_const).continuousOn cl)
          (fun t h => by
            have hd := d (t • q) (s2_mD.mpr (by rw [norm_smul, Real.norm_of_nonneg
              ((norm_nonneg x).trans h.1), q1, mul_one]; exact h.2))
            have ld : HasDerivAt (fun s : ℝ => s • q) q t := by
              simpa using (hasDerivAt_id t).smul_const q
            exact (hd.comp_hasDerivAt t ld).hasDerivWithinAt)
          (fun t h => ((V _).le_opNorm q).trans
            (by rw [q1, mul_one]; exact vb _ (cl t ⟨h.1, h.2.le⟩))) 1 (right_mem_Icc.mpr l.le)
    · simp [e, u0 x (by simp [s2_frt, e])]
  by_cases h : x = 0; · exact rd (s2_e 0) (by simp) (by simp [h])
  · exact rd (‖x‖⁻¹ • x) (by simp [norm_smul, (norm_pos_iff.mpr h).ne'])
      (by simp [smul_smul, (norm_pos_iff.mpr h).ne'])
private noncomputable def s2_cb (t : ℝ) : ℝ := max 0 t ^ 2 / (max 0 t ^ 2 + max 0 (1 - t) ^ 2)
private lemma s2_cbp : ContDiff ℝ 1 s2_cb ∧ (∀ t, 0 ≤ s2_cb t ∧ s2_cb t ≤ 1) ∧
    (∀ t ≤ 0, s2_cb t = 0 ∧ deriv s2_cb t = 0) ∧ (∀ t, 1 ≤ t → s2_cb t = 1) ∧
    (∀ t, |deriv s2_cb t| ≤ 2) := by
  let q : ℝ → ℝ := fun t => max 0 t ^ 2
  have hq : ∀ t, HasDerivAt q (2 * max 0 t) t := fun t => by
    rcases lt_trichotomy t 0 with l | rfl | p
    · exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds l)
        fun s (h : s < 0) => by simp [q, max_eq_left h.le])).congr_deriv (by simp [l.le])
    · refine hasDerivAt_iff_tendsto.mpr (squeeze_zero (fun _ => by positivity) (fun s => ?_)
        (by simpa using continuous_abs.tendsto (0 : ℝ)))
      rcases le_or_gt s 0 with h | h
      · simp [q, max_eq_left h]
      · simp [q, max_eq_right h.le, abs_of_pos h, sq, h.ne']
    · exact ((hasDerivAt_pow 2 t).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds p)
        fun s (h : 0 < s) => by simp [q, h.le])).congr_deriv (by simp [p.le])
  have hD : ∀ t, 1 / 4 ≤ q t + q (1 - t) := fun t => by
    rcases le_total (1 / 2) t with h | h <;> nlinarith [le_max_right 0 t, le_max_right 0 (1 - t),
      sq_nonneg (max 0 t), sq_nonneg (max 0 (1 - t))]
  have hd : ∀ t, HasDerivAt s2_cb (2 * (max 0 t * q (1 - t) + q t * max 0 (1 - t)) /
      (q t + q (1 - t)) ^ 2) t := fun t => by
    have h1 : HasDerivAt (fun s => q (1 - s)) (-(2 * max 0 (1 - t))) t :=
      ((hq (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)).congr_deriv (by ring)
    have dt : 0 < q t + q (1 - t) := by linarith [hD t]
    have d0 : max 0 t ^ 2 + max 0 (1 - t) ^ 2 ≠ 0 := dt.ne'
    exact ((hq t).div ((hq t).add h1) d0).congr_deriv
      (by simp only [q, Pi.add_apply]; field_simp [d0]; ring)
  have m0 : Continuous fun t : ℝ => max 0 t := continuous_const.max continuous_id
  have m1 : Continuous fun t : ℝ => max 0 (1 - t) :=
    continuous_const.max (continuous_const.sub continuous_id)
  have dc : Continuous fun t => 2 * (max 0 t * q (1 - t) + q t * max 0 (1 - t)) /
      (q t + q (1 - t)) ^ 2 :=
    (continuous_const.mul ((m0.mul (m1.pow 2)).add ((m0.pow 2).mul m1))).div
      (((m0.pow 2).add (m1.pow 2)).pow 2) fun t => pow_ne_zero 2 (by linarith [hD t])
  exact ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,
      dc.congr fun t => (hd t).deriv.symm⟩,
    fun t => ⟨by dsimp [s2_cb]; positivity, div_le_one_of_le₀
      (by linarith [sq_nonneg (max 0 (1 - t))]) (by positivity)⟩,
    fun t h => ⟨by simp [s2_cb, max_eq_left h], by simp [(hd t).deriv, q, max_eq_left h]⟩,
    fun t h => by have p : 0 < max 0 t := by linarith [le_max_right 0 t]
                  simp [s2_cb, max_eq_left (sub_nonpos.mpr h), p.ne'],
    fun t => by
      rw [(hd t).deriv, abs_of_nonneg (by dsimp [q]; positivity),
        div_le_iff₀ (sq_pos_of_pos (by linarith [hD t]))]
      rcases le_or_gt t 0 with h | h
      · simp only [q, max_eq_left h, zero_mul, zero_pow two_ne_zero, add_zero, mul_zero]; positivity
      · rcases le_or_gt 1 t with g | g
        · simp only [q, max_eq_left (sub_nonpos.mpr g), zero_pow two_ne_zero, mul_zero, add_zero]
          positivity
        · simp only [q, max_eq_right h.le, max_eq_right (sub_nonneg.mpr g.le)]
          nlinarith [sq_nonneg ((2 * t - 1) * (t - 1 / 2)), sq_nonneg (2 * t - 1)]⟩
private lemma s2_nwt {u g : s2_P → ℝ} {w : s2_P} {r B M : ℝ} (hr : 0 < r) (hc : ContDiff ℝ 1 g)
    (hb : ∀ y, |g y| ≤ B) (hd : ∀ y, ‖fderiv ℝ g y‖ ≤ M) (sp : ∀ y, 5 / 2 * r ≤ ‖y - w‖ → g y = 0)
    (hu : ∀ x ∈ ball w r, HasFDerivAt u (∫ z in ball 0 (4 * r), g (x - z) • s2_nK z 0) x) :
    ContDiffOn ℝ 2 u (ball w r) ∧ (∀ x ∈ ball w r, s2_L u x = g x) ∧
      (∀ x ∈ ball w r, ‖iteratedFDeriv ℝ 2 u x‖ ≤ 4 * r * M) := by
  let K : s2_P → s2_P →L[ℝ] ℝ := fun z => s2_nK z 0; let S : Set s2_P := ball 0 (4 * r)
  have km : Measurable K := (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
    |>.measurable.inv.smul ((innerSL ℝ).continuous.comp (continuous_id.sub
      continuous_const)).measurable
  have kn : ∀ {z}, z ≠ 0 → ‖K z‖ = (2 * Real.pi * ‖z‖)⁻¹ := fun {z} h => by
    have n := norm_pos_iff.mpr h; dsimp only [K]
    rw [s2_nK, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity), innerSL_apply_norm]
    field_simp [s2_p0, n.ne']
  have kb : ∀ {z} (i), z ≠ 0 → |K z (s2_e i)| ≤ (2 * Real.pi * ‖z‖)⁻¹ := fun {z} i h => by
    simpa [kn h] using (K z).le_opNorm (s2_e i)
  obtain ⟨ii, iv⟩ := s2_ib 0 (show 0 < 4 * r by positivity)
  have hi : IntegrableOn (fun z : s2_P => (2 * Real.pi * ‖z‖)⁻¹) S :=
    (ii.const_mul 2⁻¹).congr (ae_of_all _ fun _ => by simp; ring)
  have ne : ∀ᵐ z ∂s2_r S, z ≠ 0 := ae_restrict_of_ae (ae_iff.mpr (by simp))
  have dc := hc.continuous_fderiv one_ne_zero
  let vi : Fin 2 → s2_P → ℝ := fun i x => ∫ z in S, g (x - z) * K z (s2_e i)
  let Fi : Fin 2 → s2_P → s2_P → s2_P →L[ℝ] ℝ := fun i x z => K z (s2_e i) • fderiv ℝ g (x - z)
  have ki : ∀ i, Measurable fun z => K z (s2_e i) :=
    fun i => (ContinuousLinearMap.apply ℝ ℝ (s2_e i)).continuous.measurable.comp km
  have m1 : ∀ i, ∀ x ∈ ball w r, AEStronglyMeasurable (fun z => g (x - z) * K z (s2_e i))
      (s2_r S) := fun i _ _ =>
    (hc.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (ki i).aestronglyMeasurable
  have m2 : ∀ i, ∀ x ∈ ball w r, AEStronglyMeasurable (Fi i x) (s2_r S) := fun i _ _ =>
    (ki i).aestronglyMeasurable.smul
      (dc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have b2 : ∀ i, ∀ᵐ z ∂s2_r S, ∀ x ∈ ball w r, ‖Fi i x z‖ ≤ M * (2 * Real.pi * ‖z‖)⁻¹ := fun i =>
    ne.mono fun _ h _ _ => by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hd _) (kb i h) (abs_nonneg _) ((norm_nonneg _).trans (hd 0))
  have vd : ∀ i, (∀ x ∈ ball w r, HasFDerivAt (vi i) (∫ z in S, Fi i x z) x) ∧
      ContDiffOn ℝ 1 (vi i) (ball w r) := fun i =>
    s2_c1i s2_oB (m1 i) (fun x m => (hi.const_mul B).mono' (m1 i x m) (ne.mono fun _ h => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hb _) (kb i h) (abs_nonneg _) ((abs_nonneg _).trans (hb 0)))) (m2 i)
      (ae_of_all _ fun z =>
        ((dc.comp (continuous_id.sub continuous_const)).const_smul (K z (s2_e i))).continuousOn)
      (b2 i) (hi.const_mul M) (ae_of_all _ fun z x _ => (((hc.differentiable one_ne_zero
        (x - z)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).mul_const
        (K z (s2_e i))).congr_fderiv (by ext; simp [Fi, mul_comm]))
  let pr : Fin 2 → s2_P →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let li : Fin 2 → ℝ →L[ℝ] s2_P →L[ℝ] ℝ :=
    fun i => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (pr i)
  have ve : ∀ x ∈ ball w r, ∫ z in S, g (x - z) • K z =
      vi 0 x • pr 0 + vi 1 x • pr 1 := fun x m => by
    have gi : IntegrableOn (fun z => g (x - z) • K z) S := (hi.const_mul B).mono'
      ((hc.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
        km.aestronglyMeasurable) (ne.mono fun _ h => by
        rw [norm_smul, Real.norm_eq_abs, kn h]
        exact mul_le_mul_of_nonneg_right (hb _) (by positivity))
    have ea : ∀ i, (∫ z in S, g (x - z) • K z) (s2_e i) = vi i x := fun i =>
      ((ContinuousLinearMap.apply ℝ ℝ (s2_e i)).integral_comp_comm gi).symm
    ext q; conv_lhs => arg 2; rw [show q = q.ofLp 0 • s2_e 0 + q.ofLp 1 • s2_e 1 from
      PiLp.ext fun i => by fin_cases i <;> simp [s2_e]]
    simp only [map_add, map_smul, smul_eq_mul, ea, add_apply, smul_apply]
    change q.ofLp 0 * vi 0 x + q.ofLp 1 * vi 1 x = vi 0 x * q.ofLp 0 + vi 1 x * q.ofLp 1; ring
  have wd : ∀ x ∈ ball w r, HasFDerivAt (fun y => vi 0 y • pr 0 + vi 1 y • pr 1)
      ((li 0).comp (∫ z in S, Fi 0 x z) + (li 1).comp (∫ z in S, Fi 1 x z)) x := fun x m =>
    ((li 0).hasFDerivAt.comp x ((vd 0).1 x m)).add ((li 1).hasFDerivAt.comp x ((vd 1).1 x m))
  have fi : ∀ i x, x ∈ ball w r → IntegrableOn (Fi i x) S := fun i x m =>
    (hi.const_mul M).mono' (m2 i x m) ((b2 i).mono fun _ h => h x m)
  have ap : ∀ i x, x ∈ ball w r → ∀ q, (∫ z in S, Fi i x z) q =
      ∫ z in S, K z (s2_e i) * fderiv ℝ g (x - z) q := fun i x m q =>
    ((ContinuousLinearMap.apply ℝ ℝ q).integral_comp_comm (fi i x m)).symm
  have ie : ∀ z i, K z (s2_e i) = (2 * Real.pi * ‖z‖ ^ 2)⁻¹ * z.ofLp i := fun z i => by
    simp [K, s2_nK, s2_e, EuclideanSpace.inner_single_right]
  refine ⟨(contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) s2_oB).mpr
    ⟨fun x h => (hu x h).differentiableAt.differentiableWithinAt, by simp,
      (((vd 0).2.smul contDiffOn_const).add ((vd 1).2.smul contDiffOn_const)).congr
        fun x h => (hu x h).fderiv.trans (ve x h)⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have ai : ∀ i, IntegrableOn (fun z => K z (s2_e i) * fderiv ℝ g (x - z) (s2_e i)) S :=
      fun i => (ContinuousLinearMap.apply ℝ ℝ (s2_e i)).integrable_comp (fi i x hx)
    rw [s2_lfd (Eventually.mono (s2_oB.mem_nhds hx) fun y m => ve y m ▸ hu y m) (wd x hx)]
    have pa : ∀ i (u : s2_P), pr i u = u.ofLp i := fun _ _ => rfl
    have oa : ∀ a : ℝ, (1 : ℝ →L[ℝ] ℝ) a = a := fun _ => rfl
    simp only [add_apply, ContinuousLinearMap.comp_apply, li, ContinuousLinearMap.smulRight_apply,
      oa, smul_apply, smul_eq_mul, pa, s2_e, PiLp.single_apply, ↓reduceIte, Fin.isValue,
      one_ne_zero, zero_ne_one, mul_one, mul_zero, add_zero, zero_add]
    rw [ap 0 x hx, ap 1 x hx, ← integral_add (ai 0) (ai 1)]
    have te : (∫ z in S, (K z (s2_e 0) * fderiv ℝ g (x - z) (s2_e 0) +
          K z (s2_e 1) * fderiv ℝ g (x - z) (s2_e 1))) =
        ∫ z in S, (2 * Real.pi * ‖z‖ ^ 2)⁻¹ * fderiv ℝ g (x - z) z :=
      setIntegral_congr_fun s2_mB fun z _ => by
        have fl : fderiv ℝ g (x - z) z = z.ofLp 0 * fderiv ℝ g (x - z) (s2_e 0) +
            z.ofLp 1 * fderiv ℝ g (x - z) (s2_e 1) := by
          conv_lhs => arg 2; rw [show z = z.ofLp 0 • s2_e 0 + z.ofLp 1 • s2_e 1 from
            PiLp.ext fun i => by fin_cases i <;> simp [s2_e]]
          simp only [map_add, map_smul, smul_eq_mul]
        rw [fl, ie z 0, ie z 1]; ring
    rw [te]
    let fp : ℝ × ℝ → ℝ := fun p => (2 * Real.pi)⁻¹ * fderiv ℝ g (x - p.1 • s2_pv p.2) (s2_pv p.2)
    have pc : Continuous fp := continuous_const.mul ((dc.comp (continuous_const.sub
      (continuous_fst.smul (s2_pvc.comp continuous_snd)))).clm_apply (s2_pvc.comp continuous_snd))
    have pi : IntegrableOn fp (Ioo 0 (4 * r) ×ˢ Ioo (-Real.pi) Real.pi) :=
      (pc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have pe : ∀ {s} (t), 0 < s → s * ((2 * Real.pi * ‖s • s2_pv t‖ ^ 2)⁻¹ *
        fderiv ℝ g (x - s • s2_pv t) (s • s2_pv t)) = fp (s, t) := fun t h => by
      simp only [norm_smul, Real.norm_of_nonneg h.le, s2_npv, mul_one, map_smul, smul_eq_mul, fp]
      field_simp [s2_p0, h.ne']
    have pi' := pi.congr_fun (fun p h => (pe p.2 h.1.1).symm) (s2_mI.prod s2_mI)
    rw [s2_bpl pi', integral_integral_swap (by rwa [Measure.prod_restrict]),
      setIntegral_congr_fun s2_mI (g := fun _ => (2 * Real.pi)⁻¹ * g x)
        (fun t _ => by
          have xw : ‖x - w‖ < r := by simpa [dist_eq_norm] using hx
          have : 5 / 2 * r ≤ ‖x - (4 * r) • s2_pv t - w‖ := by
            have := norm_sub_norm_le ((4 * r) • s2_pv t) (x - w)
            rw [norm_smul, Real.norm_of_nonneg (by linarith), s2_npv, mul_one] at this
            rw [show x - (4 * r) • s2_pv t - w = x - w - (4 * r) • s2_pv t by abel, norm_sub_rev]
            linarith
          rw [setIntegral_congr_fun s2_mI fun s h => pe t h.1, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun s => -(2 * Real.pi)⁻¹ * g (x - s • s2_pv t)) (f' := (fp ⟨·, t⟩))
              (fun s _ => (((hc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
                (by simpa using ((hasDerivAt_id s).smul_const (s2_pv t)).const_sub x)).const_mul
                (-(2 * Real.pi)⁻¹)).congr_deriv (by simp only [map_neg, fp]; ring))
              ((pc.comp (.prodMk_left t)).intervalIntegrable _ _)]
          simp [sp (x - (4 * r) • s2_pv t) this]),
      setIntegral_const, Real.volume_real_Ioo, sub_neg_eq_add, ← two_mul,
      max_eq_left (by linarith [Real.pi_pos]), smul_eq_mul]; field_simp [s2_p0]
  · rw [s2_ni2, ((wd x hx).congr_of_eventuallyEq (Eventually.mono (s2_oB.mem_nhds hx) fun y m =>
      (hu y m).fderiv.trans (ve y m))).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by linarith) ((norm_nonneg _).trans (hd 0))) fun q => ?_
    have qb : ∀ᵐ z ∂s2_r S, ‖fderiv ℝ g (x - z) q • K z‖ ≤ M * ‖q‖ * (2 * Real.pi * ‖z‖)⁻¹ :=
      ne.mono fun _ h => by
        rw [norm_smul, Real.norm_eq_abs, kn h]
        exact mul_le_mul_of_nonneg_right (((fderiv ℝ g _).le_opNorm q).trans
          (mul_le_mul_of_nonneg_right (hd _) (norm_nonneg q))) (by positivity)
    have qi : IntegrableOn (fun z => fderiv ℝ g (x - z) q • K z) S := (hi.const_mul (M * ‖q‖)).mono'
      (((ContinuousLinearMap.apply ℝ ℝ q).continuous.comp
        (dc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable.smul
        km.aestronglyMeasurable) qb
    have eq : ((li 0).comp (∫ z in S, Fi 0 x z) + (li 1).comp (∫ z in S, Fi 1 x z)) q =
        ∫ z in S, fderiv ℝ g (x - z) q • K z := by
      ext v; have ev : (∫ z in S, fderiv ℝ g (x - z) q • K z) v =
          ∫ z in S, fderiv ℝ g (x - z) q * K z v :=
        ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm qi).symm
      have pa : ∀ i (u : s2_P), pr i u = u.ofLp i := fun _ _ => rfl
      have oa : ∀ a : ℝ, (1 : ℝ →L[ℝ] ℝ) a = a := fun _ => rfl
      simp only [ev, add_apply, ContinuousLinearMap.comp_apply, li,
        ContinuousLinearMap.smulRight_apply, oa, smul_apply, smul_eq_mul, pa, ap 0 x hx, ap 1 x hx]
      have ji : ∀ i, IntegrableOn (fun z => K z (s2_e i) * fderiv ℝ g (x - z) q * v.ofLp i) S :=
        fun i => ((ContinuousLinearMap.apply ℝ ℝ q).integrable_comp (fi i x hx)).mul_const _
      rw [← integral_mul_const, ← integral_mul_const, ← integral_add (ji 0) (ji 1)]
      refine setIntegral_congr_fun s2_mB fun z _ => ?_
      rw [ie z 0, ie z 1]
      simp only [K, s2_nK, sub_zero, smul_apply, innerSL_apply_apply, smul_eq_mul, s2_inn]; ring
    rw [eq]; refine (norm_integral_le_of_norm_le (hi.const_mul (M * ‖q‖)) qb).trans_eq ?_
    rw [show (fun z : s2_P => M * ‖q‖ * (2 * Real.pi * ‖z‖)⁻¹) =
      fun z => M * ‖q‖ / 2 * (Real.pi * ‖(0 : s2_P) - z‖)⁻¹ by ext; simp [div_eq_mul_inv]; ring,
      integral_const_mul, iv]; ring
private lemma s2_c2l {H : s2_P → ℝ} {w : s2_P} {r B B₁ : ℝ} (hm : AEStronglyMeasurable H s2_m)
    (h1 : ContDiffOn ℝ 1 H (ball w (3 * r))) (hr : 0 < r) (r4 : r ≤ 1 / 4)
    (sb : closedBall w (3 * r) ⊆ s2_D) (hb : ∀ y ∈ s2_D, |H y| ≤ B)
    (b1 : ∀ y ∈ ball w (3 * r), ‖fderiv ℝ H y‖ ≤ B₁) :
    ContDiffOn ℝ 2 (s2_K H) (ball w r) ∧ (∀ x ∈ ball w r, -s2_L (s2_K H) x = H x) ∧
      (∀ x ∈ ball w r, ‖iteratedFDeriv ℝ 2 (s2_K H) x‖ ≤ 1000 * r⁻¹ ^ 2 * (B + B₁)) := by
  have w0 : w ∈ ball w (3 * r) := mem_ball_self (by positivity)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb w (sb (ball_subset_closedBall w0)))
  have h10 : 0 ≤ B₁ := (norm_nonneg _).trans (b1 w w0)
  obtain ⟨sc, sI, s0, s1, sd⟩ := s2_cbp
  let τ : s2_P → ℝ := fun y => (25 * r ^ 2 - 4 * ‖y - w‖ ^ 2) * (9 * r ^ 2)⁻¹
  let k : s2_P → ℝ := fun y => s2_cb (τ y)
  have kc : ContDiff ℝ 1 k := sc.comp ((contDiff_const.sub
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))).mul contDiff_const)
  have k1 : ∀ y ∈ closedBall w (2 * r), k y = 1 := fun y h => s1 _ ((le_mul_inv_iff₀
    (by positivity)).mpr (by have : ‖y - w‖ ≤ 2 * r := by simpa [dist_eq_norm] using h
                             nlinarith [norm_nonneg (y - w)]))
  have t0 : ∀ {y}, 5 / 2 * r ≤ ‖y - w‖ → τ y ≤ 0 := fun h => mul_nonpos_of_nonpos_of_nonneg
    (by linarith [pow_le_pow_left₀ (by positivity) h 2]) (by positivity)
  have kd : ∀ y, ‖fderiv ℝ k y‖ ≤ 5 / r := fun y => by
    have dk : HasFDerivAt k (deriv s2_cb (τ y) • ((-8 * (9 * r ^ 2)⁻¹) • innerSL ℝ (y - w))) y :=
      (sc.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt y
        ((((((hasFDerivAt_id y).sub_const w).norm_sq).const_mul 4).const_sub
          (25 * r ^ 2)).mul_const (9 * r ^ 2)⁻¹ |>.congr_fderiv (by ext; simp [smul_eq_mul]; ring))
    rw [dk.fderiv]; rcases lt_or_ge ‖y - w‖ (5 / 2 * r) with l | l
    · have c0 : 0 < 8 * (9 * r ^ 2)⁻¹ := by positivity
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, innerSL_apply_norm, neg_mul,
        abs_neg, abs_of_pos c0]
      exact ((mul_le_mul (sd _) (mul_le_mul_of_nonneg_left l.le c0.le) (by positivity)
        (by positivity)).trans_eq (show 2 * (8 * (9 * r ^ 2)⁻¹ * (5 / 2 * r)) = 40 / (9 * r) by
          field_simp [hr.ne']; ring)).trans (by rw [div_le_div_iff₀ (by positivity) hr]; linarith)
    · rw [(s0 _ (t0 l)).2, zero_smul, norm_zero]; positivity
  let g1 := fun y => k y * H y; let g2 := fun y => (1 - k y) * H y
  have sp : ∀ y, 5 / 2 * r ≤ ‖y - w‖ → g1 y = 0 := fun y h => by simp [g1, k, (s0 _ (t0 h)).1]
  have ho : ∀ {y}, y ∉ ball w (3 * r) → ∀ᶠ z in nhds y, g1 z = 0 := fun {y} h => by
    have l : 3 * r ≤ ‖y - w‖ := by simpa [mem_ball, dist_eq_norm] using h
    exact Eventually.mono ((isOpen_lt continuous_const
      (continuous_id.sub continuous_const).norm).mem_nhds (show 5 / 2 * r < ‖y - w‖ by linarith))
      fun _ (l : _ < _) => sp _ l.le
  have c1 : ContDiff ℝ 1 g1 := contDiff_iff_contDiffAt.mpr fun y => by
    by_cases h : y ∈ ball w (3 * r)
    · exact kc.contDiffAt.mul (h1.contDiffAt (s2_oB.mem_nhds h))
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (ho h)
  have gb1 : ∀ y, |g1 y| ≤ B := fun y => by
    by_cases h : y ∈ ball w (3 * r)
    · rw [abs_mul, abs_of_nonneg (sI _).1]; exact (mul_le_of_le_one_left (abs_nonneg _)
        (sI _).2).trans (hb y (sb (ball_subset_closedBall h)))
    · simp [(ho h).self_of_nhds, hB]
  have gd1 : ∀ y, ‖fderiv ℝ g1 y‖ ≤ (5 * B + B₁) / r := fun y => by
    by_cases h : y ∈ ball w (3 * r)
    · have dg : HasFDerivAt g1 (k y • fderiv ℝ H y + H y • fderiv ℝ k y) y :=
        (kc.differentiable one_ne_zero y).hasFDerivAt.mul
          ((h1.contDiffAt (s2_oB.mem_nhds h)).differentiableAt one_ne_zero).hasFDerivAt
      rw [dg.fderiv]
      refine (norm_add_le _ _).trans ?_
      have r1 : r ≤ 1 := by linarith
      have t1 : ‖k y • fderiv ℝ H y‖ ≤ B₁ / r := by
        rw [norm_smul, Real.norm_of_nonneg (sI _).1]
        exact ((mul_le_of_le_one_left (norm_nonneg _) (sI _).2).trans (b1 y h)).trans
          (le_div_self h10 hr r1)
      have t2 : ‖H y • fderiv ℝ k y‖ ≤ 5 * B / r := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hb y (sb (ball_subset_closedBall h))) (kd y) (norm_nonneg _)
          hB).trans_eq (by ring)
      linarith [add_div (5 * B) B₁ r]
    · rw [((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq (ho h)).fderiv, norm_zero]
      positivity
  have bs : ball w r ⊆ s2_D :=
    (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans sb)
  obtain ⟨ri, _, _, r2, rl, rb⟩ := s2_rhl (U := ball w r) s2_oB hm hB hb (by positivity)
    fun x hx => by
      by_cases h : x = 0; · simp [h]; linarith
      · have p := (norm_pos_iff.mpr h).ne'; have xw : ‖x - w‖ < r :=
        by simpa [dist_eq_norm] using hx
        have z := s2_mD.mp (@sb ((1 + 2 * r * ‖x‖⁻¹) • x) (by
          rw [mem_closedBall, dist_eq_norm, add_smul, one_smul, add_sub_right_comm]
          exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg (by positivity),
            mul_assoc, inv_mul_cancel₀ p, mul_one]; linarith)))
        rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, mul_assoc,
          inv_mul_cancel₀ p, mul_one] at z; linarith
  let S₂ := s2_D \ closedBall w (2 * r)
  have mS : MeasurableSet S₂ := s2_mB.diff measurableSet_closedBall
  have m2 : AEStronglyMeasurable g2 s2_m :=
    (continuous_const.sub kc.continuous).aestronglyMeasurable.mul hm
  have gb2 : ∀ y ∈ s2_D, |g2 y| ≤ B := fun y h => by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (sI _).2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 (sI _).1)).trans (hb y h)
  have ze : ∀ x y, ‖-s2_z y + 1 * s2_z x‖ = ‖x - y‖ := fun x y => by
    rw [← s2_zn (x - y), map_sub]; congr 1; ring
  obtain ⟨vi, _, _, v2, vl, vb⟩ := s2_hlq (U := ball w r) s2_oB mS sdiff_subset
    (a := fun y => -s2_z y) (b := fun _ => 1) s2_z.continuous.neg continuous_const
    (fun _ _ => by simp) (m2.mono_set sdiff_subset) hB (fun y h => gb2 y h.1) hr fun x hx y hy => by
      rw [ze]; have t := norm_sub_le (x - w) (x - y); rw [sub_sub_sub_cancel_left] at t
      have : 2 * r < ‖y - w‖ := not_le.mp (by simpa [dist_eq_norm] using hy.2)
      have xw : ‖x - w‖ < r := by simpa [dist_eq_norm] using hx
      exact ⟨by linarith, (s2_d2 (s2_sc (bs hx)) hy.1).le⟩
  let N := fun (g : s2_P → ℝ) x => ∫ y in s2_D, ((4 * Real.pi)⁻¹ * Real.log (‖x - y‖ ^ 2)) * g y
  have a1 := c1.continuous.aestronglyMeasurable (μ := s2_m)
  obtain ⟨u2, ul, ub⟩ := s2_nwt (u := N g1) hr c1 gb1 gd1 sp fun x hx =>
    ((s2_nhd a1 hB (fun y _ => gb1 y) (bs hx)).2.2.1).congr_fderiv (by
      have ie : (s2_D.indicator fun y => g1 y • s2_nK x y) =
          fun y => (fun z => g1 (x - z) • s2_nK z 0) (x - y) := funext fun y => by
          by_cases n : y ∈ s2_D; · simp [n, s2_nK]
          · have b3 : 3 * r ≤ ‖y - w‖ := le_of_not_gt fun q =>
              n (sb (by rw [mem_closedBall, dist_eq_norm]; exact q.le))
            have l : 5 / 2 * r ≤ ‖y - w‖ := by linarith
            simp only [indicator_of_notMem n, sp y l, zero_smul, sub_sub_cancel]
      have sc := (s2_smp x).integral_comp
        (Homeomorph.subLeft x).isClosedEmbedding.measurableEmbedding
        (fun z => g1 (x - z) • s2_nK z 0)
      have hfe : (fun z => g1 (x - z) • s2_nK z 0) =
          (ball (0 : s2_P) (4 * r)).indicator (fun z => g1 (x - z) • s2_nK z 0) :=
        funext fun z => by
        by_cases m : z ∈ ball (0 : s2_P) (4 * r); · simp [m]
        · have t := norm_sub_le (x - w) (x - z - w)
          rw [sub_sub_sub_cancel_right, sub_sub_cancel] at t
          have l4 := not_lt.mp (mem_ball_zero_iff.not.mp m)
          have xw : ‖x - w‖ < r := by simpa [dist_eq_norm] using hx
          have hnb : 5 / 2 * r ≤ ‖x - z - w‖ := by linarith
          simp [m, sp (x - z) hnb]
      exact (((integral_indicator s2_mB).symm.trans (congrArg (integral volume) ie)).trans
        sc).trans ((congrArg (integral volume) hfe).trans (integral_indicator s2_mB)))
  let uR := fun x => ∫ y in s2_D, ((4 * Real.pi)⁻¹ * Real.log (s2_ψ x y)) * H y
  let vN := fun x => ∫ y in S₂, ((4 * Real.pi)⁻¹ * Real.log (‖-s2_z y + 1 * s2_z x‖ ^ 2)) * g2 y
  have de : EqOn (s2_K H) (uR - vN - N g1) (ball w r) := fun x hx => by
    let fv := fun y => ((4 * Real.pi)⁻¹ * Real.log (‖x - y‖ ^ 2)) * g2 y
    have fe : S₂.indicator fv = s2_D.indicator fv := funext fun y => by
      by_cases n : y ∈ s2_D
      · by_cases c : y ∈ closedBall w (2 * r); · simp [S₂, n, c, fv, g2, k1 y c]
        · simp [show y ∈ S₂ from ⟨n, c⟩, n]
      · simp [n, show y ∉ S₂ from fun h => n h.1]
    have vi' : IntegrableOn fv S₂ := by simpa only [fv, ze] using vi x hx
    have fi : IntegrableOn fv s2_D := (integrable_indicator_iff s2_mB).mp
      (fe ▸ (integrable_indicator_iff mS).mpr vi')
    have ve : vN x = ∫ y in s2_D, fv y := by
      simp_rw [vN, ze]; exact ((integral_indicator mS).symm.trans
        (congrArg _ fe)).trans (integral_indicator s2_mB)
    change s2_K H x = uR x - vN x - N g1 x
    have rfi : IntegrableOn (fun y => ((4 * Real.pi)⁻¹ * Real.log (s2_ψ x y)) * H y - fv y)
        s2_D := (ri x hx).sub fi
    rw [ve, ← integral_sub (ri x hx) fi,
      ← integral_sub rfi (s2_nhd a1 hB (fun y _ => gb1 y) (bs hx)).1]
    exact integral_congr_ae ((s2_aen x).mono fun y ⟨n, ne⟩ => by
      dsimp only [fv, g1, g2, Pi.sub_apply]
      change s2_G x y * H y = _; rw [s2_gl4 (bs hx) n ne]; ring)
  have r2' : ContDiffOn ℝ 2 uR (ball w r) := r2; have v2' : ContDiffOn ℝ 2 vN (ball w r) := v2
  have q2 : ContDiffOn ℝ 2 (uR - vN - N g1) (ball w r) := (r2'.sub v2').sub u2
  have f2 : ∀ {x}, x ∈ ball w r →
      fderiv ℝ (fderiv ℝ (s2_K H)) x = fderiv ℝ (fderiv ℝ (uR - vN - N g1)) x := fun m =>
    ((s2_c2d s2_oB q2 m).2.congr_of_eventuallyEq (Eventually.mono (s2_oB.mem_nhds m) fun _ o =>
      ((s2_c2d s2_oB q2 o).1.congr_of_eventuallyEq
        (Eventually.mono (s2_oB.mem_nhds o) de)).fderiv)).fderiv
  refine ⟨q2.congr de, fun x m => ?_, fun x m => ?_⟩
  · have e1 : s2_L uR x = 0 := rl x m; have e2 : s2_L vN x = 0 := vl x m
    have gk : g1 x = H x := by
      simp [g1, k1 x (ball_subset_closedBall (ball_subset_ball (by linarith) m))]
    rw [s2_lc2 s2_oB (q2.congr de) m, f2 m, ← s2_lc2 s2_oB q2 m,
      (s2_ls2 (u := uR - vN) (v := N g1) s2_oB (r2'.sub v2') u2 m).2,
      (s2_ls2 (u := uR) (v := vN) s2_oB r2' v2' m).2, e1, e2, ul x m, gk]; ring
  · rw [s2_ni2, f2 m, (s2_ls2 (u := uR - vN) (v := N g1) s2_oB (r2'.sub v2') u2 m).1,
      (s2_ls2 (u := uR) (v := vN) s2_oB r2' v2' m).1]
    have : (4 : ℝ) ≤ r⁻¹ := by rw [le_inv_comm₀ (by norm_num) hr]; linarith
    have q1 : ‖fderiv ℝ (fderiv ℝ uR) x‖ ≤ (1 / 2) * B * r⁻¹ ^ 2 := s2_ni2 uR x ▸ rb x m
    have q2' : ‖fderiv ℝ (fderiv ℝ vN) x‖ ≤ (1 / 2) * B * r⁻¹ ^ 2 := s2_ni2 vN x ▸ vb x m
    have q3 : ‖fderiv ℝ (fderiv ℝ (N g1)) x‖ ≤ 20 * B + 4 * B₁ :=
      (s2_ni2 (N g1) x ▸ ub x m).trans_eq (by field_simp [hr.ne']; ring)
    have r2l : (16 : ℝ) ≤ r⁻¹ ^ 2 := by nlinarith
    have n1 := norm_sub_le (fderiv ℝ (fderiv ℝ uR) x - fderiv ℝ (fderiv ℝ vN) x)
      (fderiv ℝ (fderiv ℝ (N g1)) x)
    have n2 := norm_sub_le (fderiv ℝ (fderiv ℝ uR) x) (fderiv ℝ (fderiv ℝ vN) x); nlinarith
private theorem s2_greenPot_c2_poisson {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hHc : ContinuousOn H (closure unitDisk)) (hH1 : ContDiffOn ℝ 1 H unitDisk) :
    ContDiffOn ℝ 2 (s2_greenPot H) unitDisk ∧
      (∀ x ∈ unitDisk, -planarLaplacian (s2_greenPot H) x = H x) ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (r B B₁ : ℝ),
        0 < r → r ≤ 1 / 4 → Metric.closedBall x₀ (3 * r) ⊆ unitDisk →
        (∀ y ∈ unitDisk, |H y| ≤ B) →
        (∀ y ∈ Metric.ball x₀ (3 * r), ‖fderiv ℝ H y‖ ≤ B₁) →
        ∀ x ∈ Metric.ball x₀ r,
          ‖iteratedFDeriv ℝ 2 (s2_greenPot H) x‖ ≤ 1000 * r⁻¹ ^ 2 * (B + B₁)) := by
  have hm := (hHc.mono s2_sc).aestronglyMeasurable (μ := volume) s2_mB
  obtain ⟨B, _, hB⟩ := s2_cbd hHc
  have lc : ∀ x ∈ s2_D, ContDiffOn ℝ 2 (s2_K H) (ball x (min (1 / 4) ((1 - ‖x‖) / 4))) ∧
      -s2_L (s2_K H) x = H x := fun x hx => by
    let r := min (1 / 4) ((1 - ‖x‖) / 4)
    have hr : 0 < r := lt_min (by positivity) (by linarith [s2_mD.mp hx])
    have cb : closedBall x (3 * r) ⊆ s2_D := fun y h => s2_mD.mpr (by
      have l : ‖y - x‖ ≤ 3 * r := by simpa [dist_eq_norm] using h
      have t := (norm_add_le x (y - x)).trans (add_le_add_right l _); rw [add_sub_cancel] at t
      linarith [min_le_right (1 / 4) ((1 - ‖x‖) / 4)])
    obtain ⟨B₁, b1⟩ := (isCompact_closedBall x (3 * r)).exists_bound_of_continuousOn
      ((hH1.continuousOn_fderiv_of_isOpen s2_oB le_rfl).mono cb)
    have o := s2_c2l hm (hH1.mono (ball_subset_closedBall.trans cb)) hr (min_le_left _ _) cb
      (fun y h => hB y (s2_sc h)) fun y h => b1 y (ball_subset_closedBall h)
    exact ⟨o.1, o.2.1 x (mem_ball_self hr)⟩
  exact ⟨contDiffOn_of_locally_contDiffOn fun x h => ⟨_, s2_oB, mem_ball_self
      (lt_min (by positivity) (by linarith [s2_mD.mp h])), (lc x h).1.mono inter_subset_right⟩,
    fun x h => (lc x h).2, fun _ _ _ _ hr r4 s b b1 =>
      (s2_c2l hm (hH1.mono (ball_subset_closedBall.trans s)) hr r4 s b b1).2.2⟩
private lemma s2_dvb {u v : s2_P → ℝ} {U : Set s2_P} {r : ℝ} (hr : 0 < r) (hU : IsOpen U)
    (sb : closedBall 0 r ⊆ U) (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) :
    ∫ x in ball 0 r, (u x * s2_L v x + (fderiv ℝ u x (s2_e 0) * fderiv ℝ v x (s2_e 0) +
      fderiv ℝ u x (s2_e 1) * fderiv ℝ v x (s2_e 1))) =
      ∫ t in (-Real.pi)..Real.pi, r * (u (r • s2_pv t) * fderiv ℝ v (r • s2_pv t) (s2_pv t)) := by
  let ev : Fin 2 → (s2_P →L[ℝ] ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.apply ℝ ℝ (s2_e i)
  let F : Fin 2 → s2_P → ℝ := fun i x => u x * fderiv ℝ v x (s2_e i)
  let F' : Fin 2 → s2_P → s2_P →L[ℝ] ℝ := fun i x =>
    fderiv ℝ v x (s2_e i) • fderiv ℝ u x + u x • (ev i).comp (fderiv ℝ (fderiv ℝ v) x)
  have fd : ∀ i, ∀ x ∈ U, HasFDerivAt (F i) (F' i x) x := fun i x m =>
    ((s2_c2d hU hu m).1.mul ((ev i).hasFDerivAt.comp x (s2_c2d hU hv m).2)).congr_fderiv
      (by ext; simp [F', ev, smul_eq_mul]; ring)
  let G := fun x => u x * s2_L v x +
    (fderiv ℝ u x (s2_e 0) * fderiv ℝ v x (s2_e 0) + fderiv ℝ u x (s2_e 1) * fderiv ℝ v x (s2_e 1))
  have du := (hu.of_le one_le_two).continuousOn_fderiv_of_isOpen hU le_rfl
  have dv := (hv.of_le one_le_two).continuousOn_fderiv_of_isOpen hU le_rfl
  have fc : ∀ i, ContinuousOn (F i) U := fun i =>
    hu.continuousOn.mul ((ev i).continuous.comp_continuousOn dv)
  have gc : ContinuousOn G U := (hu.continuousOn.mul (s2_lct hU hv)).add
    ((((ev 0).continuous.comp_continuousOn du).mul ((ev 0).continuous.comp_continuousOn dv)).add
      (((ev 1).continuous.comp_continuousOn du).mul ((ev 1).continuous.comp_continuousOn dv)))
  let Φ : ℝ × ℝ → s2_P := fun p => p.1 • s2_pv p.2
  let Φ' : ℝ × ℝ → ℝ × ℝ →L[ℝ] s2_P := fun p =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (s2_pv p.2) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (p.1 • (-Real.sin p.2 • s2_e 0 + Real.cos p.2 • s2_e 1))
  have pd : ∀ p : ℝ × ℝ, HasFDerivAt Φ (Φ' p) p := fun p => by
    have sd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
    have vd : HasFDerivAt (fun q : ℝ × ℝ => s2_pv q.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (-Real.sin p.2 • s2_e 0 + Real.cos p.2 • s2_e 1)) p :=
      ((((Real.hasDerivAt_cos p.2).smul_const (s2_e 0)).add
        ((Real.hasDerivAt_sin p.2).smul_const (s2_e 1))).hasFDerivAt.comp p sd).congr_fderiv
        (ContinuousLinearMap.ext fun _ => PiLp.ext fun i => by fin_cases i <;> simp)
    have fd : HasFDerivAt Φ _ p := hasFDerivAt_fst.smul vd
    exact fd.congr_fderiv (ContinuousLinearMap.ext fun _ =>
      PiLp.ext fun i => by dsimp only [Φ']; fin_cases i <;> simp [s2_pv, s2_polarVec] <;> ring)
  let Q := uIcc 0 r ×ˢ uIcc (-Real.pi) Real.pi
  have pm : ∀ p ∈ Q, Φ p ∈ U := fun p h => sb (by
    have m : p.1 ∈ Icc 0 r := uIcc_of_le hr.le ▸ h.1
    simp [Φ, mem_closedBall, norm_smul, abs_of_nonneg m.1, s2_npv, m.2])
  let f : ℝ × ℝ → ℝ := fun p => p.1 * (Real.cos p.2 * F 0 (Φ p) + Real.sin p.2 * F 1 (Φ p))
  let g : ℝ × ℝ → ℝ := fun p => -Real.sin p.2 * F 0 (Φ p) + Real.cos p.2 * F 1 (Φ p)
  have dv' : ∀ {p}, Φ p ∈ U → HasFDerivAt f (fderiv ℝ f p) p ∧ HasFDerivAt g (fderiv ℝ g p) p ∧
      fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1) = p.1 * G (Φ p) := fun {p} m => by
    have dc := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have ds := (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have d0 := (fd 0 _ m).comp p (pd p); have d1 := (fd 1 _ m).comp p (pd p)
    have df := hasFDerivAt_fst.mul ((dc.mul d0).add (ds.mul d1))
    have dg := (ds.neg.mul d0).add (dc.mul d1)
    have df' : HasFDerivAt f _ p := df; have dg' : HasFDerivAt g _ p := dg
    refine ⟨df'.fderiv ▸ df', dg'.fderiv ▸ dg', ?_⟩; rw [df'.fderiv, dg'.fderiv]
    have e0 : Φ' p (1, 0) = Real.cos p.2 • s2_e 0 + Real.sin p.2 • s2_e 1 := by
      simp [Φ', s2_polarVec]
    have e1 : Φ' p (0, 1) = (-p.1 * Real.sin p.2) • s2_e 0 + (p.1 * Real.cos p.2) • s2_e 1 := by
      simp [Φ', smul_add, smul_smul, neg_mul]
    have eG : F' 0 (Φ p) (s2_e 0) + F' 1 (Φ p) (s2_e 1) = G (Φ p) := by
      simp [F', G, ev, s2_lc2 hU hv m]; ring
    simp only [add_apply, smul_apply, neg_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Function.comp_apply, e0, e1,
      map_add, map_smul, smul_eq_mul, ← eG]
    linear_combination p.1 * (F' 0 (Φ p) (s2_e 0) + F' 1 (Φ p) (s2_e 1)) *
      Real.cos_sq_add_sin_sq p.2
  have pc : Continuous Φ := continuous_fst.smul (s2_pvc.comp continuous_snd)
  have c0 := (fc 0).comp pc.continuousOn pm; have c1 := (fc 1).comp pc.continuousOn pm
  have cc : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2) Q :=
    (Real.continuous_cos.comp continuous_snd).continuousOn
  have cs : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2) Q :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  have gi : IntegrableOn (fun p : ℝ × ℝ => p.1 * G (Φ p)) Q := (continuousOn_fst.mul
    (gc.comp pc.continuousOn pm)).integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have qs : Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi ⊆ Q := by
    simp only [Q, uIcc_of_le hr.le, uIcc_of_le (neg_le_self Real.pi_pos.le)]
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have mo : ∀ {p : ℝ × ℝ}, p ∈ Ioo (min 0 r) (max 0 r) ×ˢ
      Ioo (min (-Real.pi) Real.pi) (max (-Real.pi) Real.pi) → Φ p ∈ U := fun h =>
    pm _ (qs ⟨by simpa [hr.le] using h.1, by simpa [Real.pi_pos.le] using h.2⟩)
  have eq := integral2_divergence_prod_of_hasFDerivAt f g (fderiv ℝ f) (fderiv ℝ g) 0 (-Real.pi)
    r Real.pi (continuousOn_fst.mul ((cc.mul c0).add (cs.mul c1))) ((cs.neg.mul c0).add (cc.mul c1))
    (fun _ h => (dv' (mo h)).1) (fun _ h => (dv' (mo h)).2.1) (gi.congr_fun
      (fun _ h => ((dv' (pm _ h)).2.2).symm) (measurableSet_uIcc.prod measurableSet_uIcc))
  simp only [show ∀ s, g (s, Real.pi) = g (s, -Real.pi) from fun _ => by simp [g, Φ, s2_polarVec],
    sub_self, zero_add, f, zero_mul, intervalIntegral.integral_zero, sub_zero] at eq
  simp_rw [show ∀ t, u (r • s2_pv t) * fderiv ℝ v (r • s2_pv t) (s2_pv t) =
    Real.cos t * F 0 (r • s2_pv t) + Real.sin t * F 1 (r • s2_pv t) from fun _ => by
      simp [F, s2_polarVec, map_add, map_smul]; ring]
  rw [s2_bpl (gi.mono_set qs), ← eq, intervalIntegral.integral_of_le hr.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun s2_mI fun s hs => ?_
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun s2_mI fun t ht => ((dv' (pm (s, t) (qs ⟨hs, ht⟩))).2.2).symm
private theorem s2_green_second_ball {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {r : ℝ} (hr : 0 < r) (hU : IsOpen U)
    (hsub : Metric.closedBall 0 r ⊆ U) (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) :
    ∫ x in Metric.ball 0 r, (u x * planarLaplacian v x - v x * planarLaplacian u x) =
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (u (r • s2_polarVec θ) * fderiv ℝ v (r • s2_polarVec θ) (s2_polarVec θ) -
          v (r • s2_polarVec θ) * fderiv ℝ u (r • s2_polarVec θ) (s2_polarVec θ)) := by
  have hi : ∀ {a b : s2_P → ℝ}, ContDiffOn ℝ 2 a U → ContDiffOn ℝ 2 b U →
      IntegrableOn (fun x => a x * s2_L b x + (fderiv ℝ a x (s2_e 0) * fderiv ℝ b x (s2_e 0) +
        fderiv ℝ a x (s2_e 1) * fderiv ℝ b x (s2_e 1))) (ball 0 r) ∧
      IntervalIntegrable (fun t => a (r • s2_pv t) * fderiv ℝ b (r • s2_pv t) (s2_pv t))
        volume (-Real.pi) Real.pi := fun ha hb => by
    have da := (ha.of_le one_le_two).continuousOn_fderiv_of_isOpen hU le_rfl
    have db := (hb.of_le one_le_two).continuousOn_fderiv_of_isOpen hU le_rfl
    let e := fun i => ContinuousLinearMap.apply ℝ ℝ (s2_e i)
    have rc : ContinuousOn (fun t => r • s2_pv t) univ := (s2_pvc.const_smul r).continuousOn
    have m : MapsTo (r • s2_pv ·) univ U :=
      fun _ _ => hsub (by simp [norm_smul, abs_of_pos hr, s2_npv])
    exact ⟨(((ha.continuousOn.mul (s2_lct hU hb)).add
      ((((e 0).continuous.comp_continuousOn da).mul ((e 0).continuous.comp_continuousOn db)).add
        (((e 1).continuous.comp_continuousOn da).mul ((e 1).continuous.comp_continuousOn db)))).mono
      hsub).integrableOn_compact (isCompact_closedBall 0 r) |>.mono_set ball_subset_closedBall,
      (continuousOn_univ.mp ((ha.continuousOn.comp rc m).mul
        ((db.comp rc m).clm_apply s2_pvc.continuousOn))).intervalIntegrable _ _⟩
  rw [(integral_congr_ae (ae_of_all _ fun _ => by ring)).trans
    (integral_sub (hi hu hv).1 (hi hv hu).1), s2_dvb hr hU hsub hu hv, s2_dvb hr hU hsub hv hu]
  simp_rw [intervalIntegral.integral_const_mul, ← mul_sub]
  rw [← intervalIntegral.integral_sub (hi hu hv).2 (hi hv hu).2]
  have pr : Function.Periodic (fun t => u (r • s2_pv t) * fderiv ℝ v (r • s2_pv t) (s2_pv t) -
      v (r • s2_pv t) * fderiv ℝ u (r • s2_pv t) (s2_pv t)) (2 * Real.pi) := fun t => by
    have : s2_pv (t + 2 * Real.pi) = s2_pv t := by simp [s2_pv, s2_polarVec]
    dsimp only; rw [this]
  have e := pr.intervalIntegral_add_eq (-Real.pi) 0
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at e; exact congrArg (r * ·) e
private theorem s2_green_second_disk {u v : EuclideanSpace ℝ (Fin 2) → ℝ} {B : ℝ}
    (huc : ContinuousOn u (closure unitDisk)) (hvc : ContinuousOn v (closure unitDisk))
    (hu2 : ContDiffOn ℝ 2 u unitDisk) (hv2 : ContDiffOn ℝ 2 v unitDisk)
    (hu0 : ∀ ζ ∈ frontier unitDisk, u ζ = 0) (hv0 : ∀ ζ ∈ frontier unitDisk, v ζ = 0)
    (hdu : ∀ x ∈ unitDisk, ‖fderiv ℝ u x‖ ≤ B) (hdv : ∀ x ∈ unitDisk, ‖fderiv ℝ v x‖ ≤ B)
    (hlu : ∀ x ∈ unitDisk, |planarLaplacian u x| ≤ B)
    (hlv : ∀ x ∈ unitDisk, |planarLaplacian v x| ≤ B) :
    (∫ x in unitDisk, u x * planarLaplacian v x = ∫ x in unitDisk, v x * planarLaplacian u x) ∧
      (∫ x in unitDisk, u x * (-planarLaplacian v x) =
        ∫ x in unitDisk,
          (fderiv ℝ u x (EuclideanSpace.single 0 1) * fderiv ℝ v x (EuclideanSpace.single 0 1) +
            fderiv ℝ u x (EuclideanSpace.single 1 1) *
              fderiv ℝ v x (EuclideanSpace.single 1 1))) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hdu 0 (s2_mD.mpr (by simp)))
  have h1 : ∀ {u v}, ContinuousOn u s2_C → ContDiffOn ℝ 2 u s2_D → ContDiffOn ℝ 2 v s2_D →
      (∀ z ∈ frontier s2_D, u z = 0) → (∀ x ∈ s2_D, ‖fderiv ℝ u x‖ ≤ B) →
      (∀ x ∈ s2_D, ‖fderiv ℝ v x‖ ≤ B) → (∀ x ∈ s2_D, |s2_L v x| ≤ B) →
      ∫ x in s2_D, u x * (-s2_L v x) = ∫ x in s2_D,
        (fderiv ℝ u x (s2_e 0) * fderiv ℝ v x (s2_e 0) +
          fderiv ℝ u x (s2_e 1) * fderiv ℝ v x (s2_e 1)) := fun {u v} uc u2 v2 u0 du dv lv => by
    obtain ⟨M, hM, mb⟩ := s2_cbd uc
    let G := fun x => u x * s2_L v x + (fderiv ℝ u x (s2_e 0) * fderiv ℝ v x (s2_e 0) +
      fderiv ℝ u x (s2_e 1) * fderiv ℝ v x (s2_e 1))
    let e := fun i => ContinuousLinearMap.apply ℝ ℝ (s2_e i)
    have cu := (u2.of_le one_le_two).continuousOn_fderiv_of_isOpen s2_oB le_rfl
    have cv := (v2.of_le one_le_two).continuousOn_fderiv_of_isOpen s2_oB le_rfl
    have m1 := ((uc.mono s2_sc).mul (s2_lct s2_oB v2)).aestronglyMeasurable (μ := volume) s2_mB
    have gm := m1.add (((((e 0).continuous.comp_continuousOn cu).mul
      ((e 0).continuous.comp_continuousOn cv)).add (((e 1).continuous.comp_continuousOn cu).mul
      ((e 1).continuous.comp_continuousOn cv))).aestronglyMeasurable s2_mB)
    have b1 : ∀ x ∈ s2_D, ‖u x * s2_L v x‖ ≤ M * B := fun x m => (Real.norm_eq_abs _).trans_le
      ((abs_mul _ _).trans_le (mul_le_mul (mb x (s2_sc m)) (lv x m) (abs_nonneg _) hM))
    have gb : ∀ x ∈ s2_D, ‖G x‖ ≤ M * B + 2 * B ^ 2 := fun x m => by
      have b : ∀ {w}, (∀ y ∈ s2_D, ‖fderiv ℝ w y‖ ≤ B) → ∀ i, |fderiv ℝ w x (s2_e i)| ≤ B :=
        fun hw i => (Real.norm_eq_abs _).symm.trans_le (((fderiv ℝ _ x).le_opNorm _).trans
          (by simp [hw x m]))
      refine (norm_add_le _ _).trans (add_le_add (b1 x m) ((Real.norm_eq_abs _).trans_le
        ((abs_add_le _ _).trans ?_))); rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul (b du 0) (b dv 0) (abs_nonneg _) hB,
        mul_le_mul (b du 1) (b dv 1) (abs_nonneg _) hB]
    let fl := nhdsWithin (1 : ℝ) (Iio 1)
    have _ : fl.NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Iio]; exact (le_rfl : (1 : ℝ) ≤ 1))
    have tl : Tendsto (fun r => ∫ x in ball 0 r, G x) fl (nhds (∫ x in s2_D, G x)) :=
      (tendsto_integral_filter_of_dominated_convergence (fun _ => M * B + 2 * B ^ 2)
        (Eventually.of_forall fun _ => gm.indicator s2_mB)
        (Eventually.of_forall fun _ => (ae_restrict_mem s2_mB).mono fun x m =>
          (norm_indicator_le_norm_self G x).trans (gb x m)) (integrableOn_const (hs := s2_vf.ne))
        ((ae_restrict_mem s2_mB).mono fun x m => tendsto_const_nhds.congr'
          (Eventually.mono (nhdsWithin_le_nhds (Ioi_mem_nhds (s2_mD.mp m))) fun _ (h : ‖x‖ < _) =>
            (indicator_of_mem (mem_ball_zero_iff.mpr h) G).symm))).congr'
        (Eventually.mono self_mem_nhdsWithin fun r (h : r < 1) => by
          change (∫ x in s2_D, (ball 0 r).indicator G x) = ∫ x in ball 0 r, G x
          rw [setIntegral_indicator (s2_mB (r := r)),
            show s2_D ∩ ball 0 r = ball 0 r from inter_eq_self_of_subset_right
              (ball_subset_ball h.le)])
    have t0 : Tendsto (fun r => ∫ x in ball 0 r, G x) fl (nhds 0) :=
      Metric.tendsto_nhds.mpr fun ε hε => by
        let η := ε / (2 * Real.pi * (B + 1))
        obtain ⟨d, hd, du'⟩ := uniformContinuousOn_iff.mp
          (s2_kc.uniformContinuousOn_of_continuous uc) η (by positivity)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (Ioi_mem_nhds (max_lt one_pos (sub_lt_self 1 hd)))] with r (r1 : r < 1) (rl : _ < r)
        obtain ⟨r0, rd⟩ := max_lt_iff.mp rl
        rw [s2_dvb r0 s2_oB (closedBall_subset_ball r1) u2 v2, Real.dist_eq, sub_zero,
          ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η * B)
          fun t _ => ?_).trans_lt ?_
        · have m : r • s2_pv t ∈ s2_D := s2_mD.mpr (by simp [norm_smul, abs_of_pos r0, s2_npv, r1])
          have ub := (du' _ (s2_sc m) (s2_pv t) (s2_mc.mpr (s2_npv t).le) (by
            rw [dist_eq_norm, show r • s2_pv t - s2_pv t = (r - 1) • s2_pv t by
              rw [sub_smul r 1, one_smul], norm_smul, s2_npv, mul_one, Real.norm_eq_abs,
              abs_of_neg (sub_neg.mpr r1)]; linarith)).le
          rw [Real.dist_eq, u0 (s2_pv t) (by rw [s2_frt, mem_sphere_zero_iff_norm, s2_npv]),
            sub_zero] at ub
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos r0]
          exact (mul_le_of_le_one_left (by positivity) r1.le).trans (mul_le_mul ub
            ((Real.norm_eq_abs _).symm.trans_le (((fderiv ℝ v _).le_opNorm _).trans
              (by rw [s2_npv, mul_one]; exact dv _ m))) (abs_nonneg _) (by positivity))
        · rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity), show η * B * (2 * Real.pi) =
            ε * B / (B + 1) by dsimp [η]; field_simp [s2_p0], div_lt_iff₀ (by positivity)]; linarith
    have s : (∫ x in s2_D, G x) - ∫ x in s2_D, u x * s2_L v x =
        ∫ x in s2_D, (G x - u x * s2_L v x) :=
      (integral_sub (s2_ic s2_mB Subset.rfl gm gb) (s2_ic s2_mB Subset.rfl m1 b1)).symm
    rw [tendsto_nhds_unique tl t0, zero_sub] at s; simp_rw [mul_neg, integral_neg]
    exact s.trans (setIntegral_congr_fun s2_mB fun _ _ => add_sub_cancel_left _ _)
  have a := h1 huc hu2 hv2 hu0 hdu hdv hlv; have b := h1 hvc hv2 hu2 hv0 hdv hdu hlu
  simp_rw [mul_neg, integral_neg] at a b
  exact ⟨by linarith [integral_congr_ae (μ := s2_m) (ae_of_all _ fun x => (by ring :
    fderiv ℝ u x (s2_e 0) * fderiv ℝ v x (s2_e 0) + fderiv ℝ u x (s2_e 1) * fderiv ℝ v x (s2_e 1) =
    fderiv ℝ v x (s2_e 0) * fderiv ℝ u x (s2_e 0) +
      fderiv ℝ v x (s2_e 1) * fderiv ℝ u x (s2_e 1)))],
    by simp_rw [mul_neg, integral_neg]; exact a⟩
private theorem s2_harmonic_eq_zero {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hwc : ContinuousOn w (closure unitDisk)) (hw2 : ContDiffOn ℝ 2 w unitDisk)
    (hlap : ∀ x ∈ unitDisk, planarLaplacian w x = 0)
    (hw0 : ∀ ζ ∈ frontier unitDisk, w ζ = 0) :
    ∀ x ∈ closure unitDisk, w x = 0 := by
  have le : ∀ {w}, ContinuousOn w s2_C → ContDiffOn ℝ 2 w s2_D → (∀ x ∈ s2_D, s2_L w x = 0) →
      (∀ z ∈ frontier s2_D, w z = 0) → ∀ x ∈ s2_C, w x ≤ 0 := fun {w} wc w2 lp w0 y hy => by
    by_contra h; let ε := w y / 2; have hε : 0 < ε := half_pos (not_le.mp h)
    let p : s2_P → ℝ := fun x => ε * ‖x‖ ^ 2 + -ε
    have pc : ContDiff ℝ 2 p := (contDiff_const.mul (contDiff_norm_sq ℝ)).add contDiff_const
    let q := fun x => w x + p x; have q2 := w2.add pc.contDiffOn
    obtain ⟨x, hx, mx⟩ := s2_kc.exists_isMaxOn ⟨y, hy⟩ (wc.add pc.continuous.continuousOn)
    have q0 : 0 < q x := lt_of_lt_of_le (by dsimp [q, p, ε]; nlinarith [s2_yc1 hy]) (mx hy)
    have xd : x ∈ s2_D := s2_mD.mpr (lt_of_le_of_ne (s2_mc.mp hx) fun e => by
      simp [q, p, e, w0 x (by simp [s2_frt, e])] at q0)
    have d2 : ∀ i, fderiv ℝ (fderiv ℝ q) x (s2_e i) (s2_e i) ≤ 0 := fun i => by
      let d := 1 - ‖x‖; have hd : 0 < d := by linarith [s2_mD.mp xd]
      have m : ∀ {r}, |r| < d → x + r • s2_e i ∈ s2_D := fun l => s2_mD.mpr
        ((norm_add_le _ _).trans_lt (by simp [norm_smul]; linarith))
      have l1 : ∀ s : ℝ, HasDerivAt (fun r => x + r • s2_e i) (s2_e i) s := fun s => by
        simpa using ((hasDerivAt_id s).smul_const (s2_e i)).const_add x
      let g : ℝ → ℝ := fun r => q (x + r • s2_e i)
      have gd : ∀ {r}, |r| < d → HasDerivAt g (fderiv ℝ q (x + r • s2_e i) (s2_e i)) r :=
        fun {r} l => by
          have dq := (s2_c2d s2_oB q2 (m l)).1; exact dq.comp_hasDerivAt r (l1 r)
      have g0 : fderiv ℝ q x (s2_e i) = 0 := IsLocalMax.hasDerivAt_eq_zero
        (show IsLocalMax g 0 from Eventually.mono (ball_mem_nhds 0 hd) fun r l => by
          have : q (x + r • s2_e i) ≤ q x := mx (s2_sc (m (by simpa using l)))
          simpa [g] using this) (by simpa using gd (r := 0) (by simpa using hd))
      have sd := hasDerivAt_iff_tendsto_slope.mp (((ContinuousLinearMap.apply ℝ ℝ (s2_e i))
        |>.hasFDerivAt.comp_hasDerivAt 0 ((by simpa using (s2_c2d s2_oB q2 xd).2 :
          HasFDerivAt (fderiv ℝ q) _ (x + (0 : ℝ) • s2_e i)).comp_hasDerivAt 0 (l1 0))))
      by_contra pos; obtain ⟨η, hη, b⟩ := mem_nhdsWithin_iff.mp
        (sd.eventually (lt_mem_nhds (not_le.mp pos)))
      let t := min d η / 2; have ht : 0 < t := half_pos (lt_min hd hη)
      have td : t < d := (half_lt_self (lt_min hd hη)).trans_le (min_le_left _ _)
      have tη : t < η := (half_lt_self (lt_min hd hη)).trans_le (min_le_right _ _)
      obtain ⟨s, hs, mv⟩ := exists_hasDerivAt_eq_slope g (fun r =>
        fderiv ℝ q (x + r • s2_e i) (s2_e i)) ht (fun r l =>
          (gd (by rw [abs_of_nonneg l.1]; linarith [l.2])).continuousAt.continuousWithinAt)
        fun r l => gd (by rw [abs_of_pos l.1]; linarith [l.2])
      have k := b ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2],
        hs.1.ne'⟩
      simp only [Function.comp_def, ContinuousLinearMap.apply_apply, slope_def_field, zero_smul,
        add_zero, g0, sub_zero] at k
      change 0 < fderiv ℝ q (x + s • s2_e i) (s2_e i) / s at k
      rw [lt_div_iff₀ hs.1, zero_mul, mv, sub_zero, lt_div_iff₀ ht, zero_mul] at k
      have le : q (x + t • s2_e i) ≤ q x := mx (s2_sc (m (by rwa [abs_of_pos ht])))
      have gt : g t ≤ g 0 := by simpa [g] using le
      linarith
    have s := (s2_ls2 s2_oB (u := q) q2 w2 xd).2
    rw [show q - w = p by ext; simp [q], lp x xd, sub_zero, s2_lns, s2_lc2 s2_oB q2 xd] at s
    linarith [d2 0, d2 1]
  refine fun x m => le_antisymm (le hwc hw2 hlap hw0 x m) (neg_nonpos.mp (le hwc.neg hw2.neg
    (fun y h => ?_) (fun z h => by simp [hw0 z h]) x m))
  have z := (s2_ls2 s2_oB (contDiffOn_const (c := (0 : ℝ))) hw2 h).2
  rwa [show ((fun _ : s2_P => (0 : ℝ)) - w) = -w from funext fun _ => zero_sub _,
    show s2_L w y = 0 from hlap y h,
    show s2_L (fun _ => (0 : ℝ)) y = 0 by simp [s2_L, planarLaplacian], sub_zero] at z
private theorem s2_green_repr_c1 {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφc : ContinuousOn φ (closure unitDisk)) (hφ2 : ContDiffOn ℝ 2 φ unitDisk)
    (hφ0 : ∀ ζ ∈ frontier unitDisk, φ ζ = 0)
    (hΔc : ContinuousOn (planarLaplacian φ) (closure unitDisk))
    (hΔ1 : ContDiffOn ℝ 1 (planarLaplacian φ) unitDisk) :
    ∀ x ∈ closure unitDisk, φ x = s2_greenPot (fun y => -planarLaplacian φ y) x := by
  obtain ⟨B, _, hB⟩ := s2_cbd hΔc.neg
  obtain ⟨uc, u0, _⟩ := s2_greenPot_cont_of_memLp (s2_lpb
    ((hΔc.neg.mono s2_sc).aestronglyMeasurable s2_mB) B fun y h => hB y (s2_sc h))
  obtain ⟨u2, ul, _⟩ := s2_greenPot_c2_poisson hΔc.neg hΔ1.neg
  exact fun x m => sub_eq_zero.mp (s2_harmonic_eq_zero (hφc.sub uc) (hφ2.sub u2)
    (fun y h => (s2_ls2 s2_oB hφ2 u2 h).2.trans (by have := ul y h; dsimp at this; linarith))
    (fun z h => by simp [hφ0 z h, u0 z h]) x m)
private lemma s2_tlp {f : s2_P → ℝ} (h : ContinuousOn f s2_C) :
    MemLp f 2 s2_m ∧ ∃ B ≥ 0, ∀ x ∈ s2_D, |f x| ≤ B :=
  let ⟨B, h0, b⟩ := s2_cbd h
  ⟨s2_lpb ((h.mono s2_sc).aestronglyMeasurable s2_mB) B fun x m => b x (s2_sc m), B, h0,
    fun x m => b x (s2_sc m)⟩
private lemma s2_Klp {f : s2_P → ℝ} (h : MemLp f 2 s2_m) : MemLp (s2_K f) 2 s2_m :=
  (s2_tlp (s2_greenPot_cont_of_memLp h).1).1
private theorem s2_greenPot_fubini {H₁ H₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH₁ : MeasureTheory.MemLp H₁ 2 (MeasureTheory.volume.restrict unitDisk))
    (hH₂ : MeasureTheory.MemLp H₂ 2 (MeasureTheory.volume.restrict unitDisk)) :
    MeasureTheory.IntegrableOn (fun x => s2_greenPot H₁ x * H₂ x) unitDisk MeasureTheory.volume ∧
      ∫ x in unitDisk, s2_greenPot H₁ x * H₂ x =
        ∫ y in unitDisk, H₁ y * s2_greenPot H₂ y := by
  have pi : Integrable (fun p : s2_P × s2_P => s2_G p.1 p.2 * (H₁ p.2 * H₂ p.1)) (s2_m.prod s2_m) :=
    (integrable_prod_iff (s2_green_measurable.aestronglyMeasurable.mul
      (hH₁.1.comp_snd.mul hH₂.1.comp_fst))).mpr
      ⟨ae_of_all _ fun x => (((s2_glp x).integrable_mul hH₁.norm).mul_const |H₂ x|).mono'
        (s2_green_measurable.of_uncurry_left.aestronglyMeasurable.mul (hH₁.1.mul_const (H₂ x)))
        (ae_of_all _ fun y => by
          dsimp; simp only [abs_mul, abs_of_nonneg (s2_green_nonneg x y), mul_assoc]; exact le_rfl),
       ((s2_Klp hH₁.norm).integrable_mul hH₂.norm).congr (ae_of_all _ fun x => by
        dsimp [s2_K, s2_greenPot]; rw [← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun y => by
          simp only [abs_mul, abs_of_nonneg (s2_green_nonneg x y), mul_assoc]))⟩
  exact ⟨(s2_Klp hH₁).integrable_mul hH₂, (integral_congr_ae (ae_of_all _ fun x => by
      dsimp [s2_greenPot]; rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun _ => by ring))).trans
    ((integral_integral_swap (f := fun x y => s2_G x y * (H₁ y * H₂ x)) pi).trans
      (integral_congr_ae (ae_of_all _ fun y => by
        dsimp [s2_greenPot]; rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => by
          dsimp only; rw [s2_G, s2_green_symm x y]; ring))))⟩
private lemma s2_e2 {f : s2_P → ℝ} {c : ℝ} (hf : MemLp f 2 s2_m) (hc : 0 ≤ c) :
    eLpNorm f 2 s2_m ≤ ENNReal.ofReal c ↔ ∫ x in s2_D, f x ^ 2 ≤ c ^ 2 := by
  have eq : ENNReal.ofReal (∫ x in s2_D, f x ^ 2) = eLpNorm f 2 s2_m ^ (2 : ℝ) := by
    rw [ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq hf.1).mp hf)
      (ae_of_all _ fun _ => sq_nonneg _), eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero
      (by simp), ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero,
      ENNReal.rpow_one]
    exact lintegral_congr fun x => by rw [Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
  have cr : ENNReal.ofReal c ^ (2 : ℝ) = ENNReal.ofReal (c ^ 2) := by
    rw [← Real.rpow_two, ENNReal.ofReal_rpow_of_nonneg hc zero_le_two]
  rw [← ENNReal.rpow_le_rpow_iff (z := 2) two_pos, ← eq, cr,
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg c)]
private lemma s2_app {H : s2_P → ℝ} (hH : MemLp H 2 s2_m) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : s2_P → ℝ, ContDiff ℝ 2 f ∧ (∃ r < (1 : ℝ), ∀ x, r ≤ ‖x‖ → f x = 0) ∧
      ∫ x in s2_D, (f x - H x) ^ 2 < ε := by
  obtain ⟨w, we, wc, r, hr, ws⟩ := MemLp.induction_dense (by simp)
    (fun w => Continuous w ∧ ∃ r < (1 : ℝ), ∀ x, r ≤ ‖x‖ → w x = 0)
    (fun c s sm _ d hd => by
      let t : ENNReal := min d 1 / (ENNReal.ofReal |c| + 1)
      have t0 : t ≠ 0 := ENNReal.div_ne_zero.mpr ⟨(lt_min hd.bot_lt one_pos).ne',
        (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩).ne⟩
      have q0 : t ^ 2 / 2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨pow_ne_zero 2 t0, by simp⟩
      have am : MeasurableSet (s ∩ s2_D) := sm.inter s2_mB
      have af : volume (s ∩ s2_D) ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt s2_vf).ne
      obtain ⟨K, KA, Kc, AK⟩ := am.exists_isCompact_sdiff_lt af q0
      have Kr : ∃ r < (1 : ℝ), K ⊆ ball 0 r := by
        by_cases n : K.Nonempty
        · obtain ⟨z, hz, zm⟩ := Kc.exists_isMaxOn n continuous_norm.continuousOn
          have z1 := s2_mD.mp (KA hz).2
          exact ⟨(1 + ‖z‖) / 2, by linarith, fun x m =>
            mem_ball_zero_iff.mpr (by have : ‖x‖ ≤ ‖z‖ := zm m; linarith)⟩
        · exact ⟨0, one_pos, by simp [not_nonempty_iff_eq_empty.mp n]⟩
      obtain ⟨r, hr, Kb⟩ := Kr
      obtain ⟨V, KV, Vo, _, VK⟩ := Kc.measurableSet.exists_isOpen_sdiff_lt
        ((measure_mono KA).trans_lt (lt_top_iff_ne_top.mpr af)).ne q0
      obtain ⟨u, uK, uU, _, uI⟩ := exists_continuous_one_zero_of_isCompact Kc
        (Vo.inter s2_oB).isClosed_compl (disjoint_compl_right_iff_subset.mpr (subset_inter KV Kb))
      let E := (s ∩ s2_D) \ K ∪ V \ K
      have Em : MeasurableSet E :=
        (am.diff Kc.measurableSet).union (Vo.measurableSet.diff Kc.measurableSet)
      refine ⟨fun x => c * u x, ((eLpNorm_mono_ae ((ae_restrict_mem s2_mB).mono fun x xd => ?_) :
          _ ≤ eLpNorm (E.indicator fun _ => |c|) 2 s2_m).trans ?_).trans (min_le_left d 1),
        continuous_const.mul u.continuous, r, hr, fun x h => by
          have : u x = 0 := uU fun m => (mem_ball_zero_iff.mp m.2).not_ge h
          simp [this]⟩
      · have en : 0 ≤ E.indicator (fun _ => |c|) x := indicator_nonneg (fun _ _ => abs_nonneg c) x
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg en]; dsimp only [Pi.sub_apply]
        by_cases mK : x ∈ K; · simp [uK mK, (KA mK).1, en]
        · by_cases ms : x ∈ s
          · rw [indicator_of_mem (s := E) (Or.inl ⟨⟨ms, xd⟩, mK⟩), indicator_of_mem ms,
              show c * u x - c = c * (u x - 1) by ring, abs_mul,
              abs_of_nonpos (sub_nonpos.mpr (uI x).2)]
            exact mul_le_of_le_one_right (abs_nonneg c) (by linarith [(uI x).1])
          · by_cases mV : x ∈ V
            · rw [indicator_of_mem (s := E) (Or.inr ⟨mV, mK⟩), indicator_of_notMem ms, sub_zero,
                abs_mul, abs_of_nonneg (uI x).1]
              exact mul_le_of_le_one_right (abs_nonneg c) (uI x).2
            · simp [ms, uU fun h => mV h.1, en]
      · have mE : s2_m E ≤ t ^ 2 := ((Measure.restrict_apply_le _ _).trans
          ((measure_union_le _ _).trans (add_le_add AK.le VK.le))).trans_eq
          (by rw [← two_mul, mul_comm]; exact ENNReal.div_mul_cancel two_ne_zero (by simp))
        rw [eLpNorm_indicator_const Em two_ne_zero (by simp), Real.enorm_eq_ofReal_abs, abs_abs,
          ENNReal.toReal_ofNat]
        refine (mul_le_mul_right (ENNReal.rpow_le_rpow mE (by positivity)) _).trans ?_
        rw [← ENNReal.rpow_natCast t 2, ← ENNReal.rpow_mul, Nat.cast_ofNat,
          mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
        dsimp only [t]; rw [mul_comm, ENNReal.div_eq_inv_mul, mul_comm _ (min d 1), mul_assoc]
        exact mul_le_of_le_one_right zero_le (by
          rw [← ENNReal.div_eq_inv_mul]; exact ENNReal.div_le_of_le_mul (by simp)))
    (fun f g ⟨cf, rf, hf, sf⟩ ⟨cg, rg, hg, sg⟩ => ⟨cf.add cg, max rf rg, max_lt hf hg,
      fun x h => by simp [sf x ((le_max_left _ _).trans h), sg x ((le_max_right _ _).trans h)]⟩)
    (fun _ h => h.1.aestronglyMeasurable) hH
    (ε := ENNReal.ofReal (Real.sqrt (ε / 4))) (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let bp : ℕ → ℕ → ℝ → ℝ := fun n i u => (n.choose i : ℝ) * u ^ i * (1 - u) ^ (n - i)
  have bs : ∀ n u, ∑ i ∈ Finset.range (n + 1), bp n i u = 1 := fun n u => by
    simpa [bp, mul_assoc, mul_left_comm, mul_comm] using (add_pow u (1 - u) n).symm
  have b1 : ∀ n u, ∑ i ∈ Finset.range (n + 1), (i : ℝ) * bp n i u = n * u := fun n u => by
    cases n with | zero => simp | succ m =>
      rw [Finset.sum_range_succ', CharP.cast_eq_zero, zero_mul, add_zero]
      push_cast; rw [show ((m : ℝ) + 1) * u =
        ((m : ℝ) + 1) * u * ∑ i ∈ Finset.range (m + 1), bp m i u by rw [bs, mul_one],
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have c : ((i + 1 : ℝ)) * ((m + 1).choose (i + 1) : ℝ) = (m + 1 : ℝ) * (m.choose i : ℝ) := by
        exact_mod_cast (mul_comm _ _).trans (Nat.add_one_mul_choose_eq m i).symm
      simp only [bp, Nat.succ_sub_succ_eq_sub, pow_succ, ← mul_assoc, c]; ring
  have b2 : ∀ n u, ∑ i ∈ Finset.range (n + 1), ((i : ℝ) - n * u) ^ 2 * bp n i u =
      n * u * (1 - u) := fun n u => by
    have f : ∑ i ∈ Finset.range (n + 1), (i : ℝ) * (i - 1) * bp n i u = n * (n - 1) * u ^ 2 := by
      rcases n with _ | _ | m; · simp
      · simp [Finset.sum_range_succ]
      · rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [CharP.cast_eq_zero, zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one,
          add_sub_cancel_right]
        rw [show ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1) * u ^ 2 =
          ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1) * u ^ 2 * ∑ i ∈ Finset.range (m + 1), bp m i u by
            rw [bs, mul_one], Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have c1 : ((i + 2 : ℝ)) * ((m + 2).choose (i + 2) : ℝ) =
            (m + 2 : ℝ) * ((m + 1).choose (i + 1) : ℝ) := by
          exact_mod_cast (mul_comm _ _).trans (Nat.add_one_mul_choose_eq (m + 1) (i + 1)).symm
        have c2 : ((i + 1 : ℝ)) * ((m + 1).choose (i + 1) : ℝ) =
            (m + 1 : ℝ) * (m.choose i : ℝ) := by
          exact_mod_cast (mul_comm _ _).trans (Nat.add_one_mul_choose_eq m i).symm
        simp only [bp, Nat.succ_sub_succ_eq_sub, pow_succ]
        linear_combination u ^ (i + 2) * (1 - u) ^ (m - i) * ((i + 1 : ℝ) * c1 + (m + 2 : ℝ) * c2)
    have e : ∑ i ∈ Finset.range (n + 1), ((i : ℝ) - n * u) ^ 2 * bp n i u =
        (∑ i ∈ Finset.range (n + 1), (i : ℝ) * (i - 1) * bp n i u) +
          (1 - 2 * n * u) * (∑ i ∈ Finset.range (n + 1), (i : ℝ) * bp n i u) +
          (n * u) ^ 2 * ∑ i ∈ Finset.range (n + 1), bp n i u := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e, f, b1, bs]; ring
  let τ := Real.sqrt (ε / 32); let K2 : Set s2_P := closedBall 0 2
  obtain ⟨δ, hδ, wu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : s2_P) 2).uniformContinuousOn_of_continuous wc.continuousOn)
    (τ / 2) (by positivity)
  obtain ⟨M, bM⟩ := (isCompact_closedBall (0 : s2_P) 2).exists_bound_of_continuousOn wc.continuousOn
  have hM : 0 ≤ M := (norm_nonneg _).trans (bM 0 (by simp))
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (32 * M / (δ ^ 2 * τ)))
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hn.le)
  let pt : ℕ → ℕ → s2_P := fun i j =>
    (2 * (i : ℝ) / n - 1) • s2_e 0 + (2 * (j : ℝ) / n - 1) • s2_e 1
  let cr : Fin 2 → s2_P → ℝ := fun k x => (x.ofLp k + 1) / 2
  let g : s2_P → ℝ := fun x => ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    bp n i (cr 0 x) * bp n j (cr 1 x) * w (pt i j)
  have g2 : ContDiff ℝ 2 g := ContDiff.sum fun i _ => ContDiff.sum fun j _ => by
    have cc : ∀ k, ContDiff ℝ 2 (cr k) := fun k =>
      (((EuclideanSpace.proj k : s2_P →L[ℝ] ℝ).contDiff).add contDiff_const).div_const 2
    exact (((contDiff_const.mul ((cc 0).pow i)).mul ((contDiff_const.sub (cc 0)).pow (n - i))).mul
      ((contDiff_const.mul ((cc 1).pow j)).mul ((contDiff_const.sub (cc 1)).pow (n - j)))).mul
      contDiff_const
  have gwb : ∀ x ∈ s2_D, |g x - w x| ≤ τ := fun x xd => by
    have uI : ∀ k, 0 ≤ cr k x ∧ cr k x ≤ 1 := fun k => by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x k).trans (s2_mD.mp xd).le
      rw [abs_le] at this; constructor <;> dsimp [cr] <;> linarith
    have bn : ∀ k i, 0 ≤ bp n i (cr k x) := fun k i =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (uI k).1 _))
        (pow_nonneg (sub_nonneg.mpr (uI k).2) _)
    have se : g x - w x = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        bp n i (cr 0 x) * bp n j (cr 1 x) * (w (pt i j) - w x) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, bs, mul_one,
        one_mul]; rfl
    have sb : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1),
        |bp n i (cr 0 x) * bp n j (cr 1 x) * (w (pt i j) - w x)| ≤
          bp n i (cr 0 x) * bp n j (cr 1 x) * (τ / 2 + 2 * M / δ ^ 2 * ‖pt i j - x‖ ^ 2) :=
      fun i hi j hj => by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (bn 0 i) (bn 1 j))]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (bn 0 i) (bn 1 j))
            have pm : pt i j ∈ K2 := mem_closedBall_zero_iff.mpr (by
              have il : (i : ℝ) ≤ n := by exact_mod_cast Finset.mem_range_succ_iff.mp hi
              have jl : (j : ℝ) ≤ n := by exact_mod_cast Finset.mem_range_succ_iff.mp hj
              have b0 : ∀ k : ℕ, (k : ℝ) ≤ n → |2 * (k : ℝ) / n - 1| ≤ 1 := fun k hk => abs_le.mpr
                ⟨by linarith [show 0 ≤ 2 * (k : ℝ) / n by positivity],
                 by rw [sub_le_iff_le_add, div_le_iff₀ n0]; linarith⟩
              refine (norm_add_le _ _).trans ?_
              simp only [norm_smul, Real.norm_eq_abs, s2_e]
              rw [PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one]
              linarith [b0 i il, b0 j jl])
            have xm : x ∈ K2 := mem_closedBall_zero_iff.mpr (by linarith [s2_mD.mp xd])
            rcases lt_or_ge ‖pt i j - x‖ δ with l | l
            · have w1 := (wu _ pm x xm (by rwa [dist_eq_norm])).le; rw [Real.dist_eq] at w1
              linarith [show 0 ≤ 2 * M / δ ^ 2 * ‖pt i j - x‖ ^ 2 by positivity]
            · have : 2 * M ≤ 2 * M / δ ^ 2 * ‖pt i j - x‖ ^ 2 := by
                rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le l 2) (by positivity)
              linarith [Real.norm_eq_abs _ ▸ bM _ pm, Real.norm_eq_abs _ ▸ bM x xm,
                abs_sub (w (pt i j)) (w x), show 0 < τ by positivity]
    rw [se]; refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => sb i hi j hj))).trans ?_
    have dn : ∀ i j, ‖pt i j - x‖ ^ 2 =
        4 / n ^ 2 * (((i : ℝ) - n * cr 0 x) ^ 2 + ((j : ℝ) - n * cr 1 x) ^ 2) := fun i j => by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs,
        pt, cr, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, s2_e,
        PiLp.single_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        mul_one, mul_zero, add_zero, zero_add]; field_simp [n0.ne']; ring
    simp_rw [dn]
    have sv : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        bp n i (cr 0 x) * bp n j (cr 1 x) *
          (τ / 2 + 2 * M / δ ^ 2 * (4 / n ^ 2 *
            (((i : ℝ) - n * cr 0 x) ^ 2 + ((j : ℝ) - n * cr 1 x) ^ 2)))) =
        τ / 2 + 8 * M / (δ ^ 2 * n) * (cr 0 x * (1 - cr 0 x) + cr 1 x * (1 - cr 1 x)) := by
      have t1 : ∀ k, ∑ i ∈ Finset.range (n + 1), bp n i (cr k x) * ((i : ℝ) - n * cr k x) ^ 2 =
          n * cr k x * (1 - cr k x) := fun k => by simp_rw [mul_comm (bp n _ _)]; exact b2 n _
      simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
      have r1 : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          bp n i (cr 0 x) * bp n j (cr 1 x) * (τ / 2)) = τ / 2 := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, bs, one_mul]
      have r2 : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          bp n i (cr 0 x) * bp n j (cr 1 x) * (2 * M / δ ^ 2) * (4 / n ^ 2) *
            ((i : ℝ) - n * cr 0 x) ^ 2) = 8 * M / (δ ^ 2 * n) * (cr 0 x * (1 - cr 0 x)) := by
        have : ∀ i, (∑ j ∈ Finset.range (n + 1), bp n i (cr 0 x) * bp n j (cr 1 x) *
            (2 * M / δ ^ 2) * (4 / n ^ 2) * ((i : ℝ) - n * cr 0 x) ^ 2) =
            8 * M / (δ ^ 2 * n ^ 2) * (bp n i (cr 0 x) * ((i : ℝ) - n * cr 0 x) ^ 2) := fun i => by
          rw [← mul_one (8 * M / _ * _), ← bs n (cr 1 x), Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [this, ← Finset.mul_sum, t1 0]; field_simp [n0.ne', hδ.ne']
      have r3 : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          bp n i (cr 0 x) * bp n j (cr 1 x) * (2 * M / δ ^ 2) * (4 / n ^ 2) *
            ((j : ℝ) - n * cr 1 x) ^ 2) = 8 * M / (δ ^ 2 * n) * (cr 1 x * (1 - cr 1 x)) := by
        have : ∀ i, (∑ j ∈ Finset.range (n + 1), bp n i (cr 0 x) * bp n j (cr 1 x) *
            (2 * M / δ ^ 2) * (4 / n ^ 2) * ((j : ℝ) - n * cr 1 x) ^ 2) =
            8 * M / (δ ^ 2 * n ^ 2) * (n * cr 1 x * (1 - cr 1 x)) * bp n i (cr 0 x) := fun i => by
          rw [← t1 1, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [this, ← Finset.mul_sum, bs]; field_simp [n0.ne', hδ.ne']
      rw [r1, r2, r3]; ring
    rw [sv]; have q : cr 0 x * (1 - cr 0 x) + cr 1 x * (1 - cr 1 x) ≤ 2 := by
      nlinarith [uI 0, uI 1]
    have nb : 16 * M / (δ ^ 2 * n) ≤ τ / 2 := by
      have : 32 * M / (δ ^ 2 * τ) ≤ n := ((le_max_right _ _).trans hn.le)
      have hτ : 0 < τ := by positivity
      rw [div_le_iff₀ (by positivity)] at this
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    linarith [mul_le_mul_of_nonneg_left q (show 0 ≤ 8 * M / (δ ^ 2 * n) by positivity),
      show 8 * M / (δ ^ 2 * n) * 2 = 16 * M / (δ ^ 2 * n) by ring]
  let a := max (1 / 2) r; let b := (1 + a) / 2
  have ha : 1 / 2 ≤ a ∧ a < 1 := ⟨le_max_left _ _, max_lt (by norm_num) hr⟩
  have ba : 0 < b ^ 2 - a ^ 2 := by dsimp [b]; nlinarith
  let k : s2_P → ℝ := fun x => Real.smoothTransition ((b ^ 2 - ‖x‖ ^ 2) / (b ^ 2 - a ^ 2))
  have f2 : ContDiff ℝ 2 (fun x => k x * g x) := (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const _)).mul g2
  have fb : ∀ x ∈ s2_D, (k x * g x - w x) ^ 2 ≤ ε / 32 := fun x xd => by
    have gw := gwb x xd
    have kw : |k x * g x - w x| ≤ τ := by
      rcases le_or_gt ‖x‖ a with l | l
      · rwa [show k x = 1 from Real.smoothTransition.one_of_one_le
          ((one_le_div ba).mpr (by nlinarith [norm_nonneg x])), one_mul]
      · have w0 : w x = 0 := ws x ((le_max_right _ _).trans l.le)
        simp only [w0, sub_zero] at gw ⊢
        rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans gw
    exact (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) kw 2).trans_eq
      (Real.sq_sqrt (by positivity)))
  have i1 := (memLp_two_iff_integrable_sq (f2.continuous.sub wc).aestronglyMeasurable).mp
    (s2_tlp (f2.continuous.sub wc).continuousOn).1
  have wl := (s2_tlp wc.continuousOn).1
  have i2 := (memLp_two_iff_integrable_sq (wl.sub hH).1).mp (wl.sub hH)
  have i0 := (memLp_two_iff_integrable_sq ((s2_tlp f2.continuous.continuousOn).1.sub hH).1).mp
    ((s2_tlp f2.continuous.continuousOn).1.sub hH)
  have b1 : ∫ x in s2_D, (k x * g x - w x) ^ 2 ≤ Real.pi * (ε / 32) :=
    (setIntegral_mono_on i1 (integrableOn_const (hs := s2_vf.ne)) s2_mB fb).trans_eq
      (by rw [setIntegral_const, s2_vr, smul_eq_mul])
  have b2 : ∫ x in s2_D, (w x - H x) ^ 2 ≤ ε / 4 :=
    (setIntegral_congr_fun s2_mB fun _ _ => sub_sq_comm _ _).trans_le
      (((s2_e2 (hH.sub wl) (Real.sqrt_nonneg _)).mp we).trans_eq (Real.sq_sqrt (by positivity)))
  refine ⟨fun x => k x * g x, f2, ⟨b, by dsimp [b]; linarith, fun x h => by
    dsimp only; rw [show k x = 0 from Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [show 0 < b by dsimp [b]; linarith]) ba.le),
      zero_mul]⟩, ?_⟩
  have j1 : IntegrableOn (fun x => 2 * (k x * g x - w x) ^ 2) s2_D := i1.const_mul 2
  have j2 : IntegrableOn (fun x => 2 * (w x - H x) ^ 2) s2_D := i2.const_mul 2
  have b0 : ∫ x in s2_D, (k x * g x - H x) ^ 2 ≤
      2 * (∫ x in s2_D, (k x * g x - w x) ^ 2) + 2 * ∫ x in s2_D, (w x - H x) ^ 2 :=
    (setIntegral_mono i0 (j1.add j2) fun x => by
      dsimp only [Pi.add_apply, Pi.sub_apply]
      nlinarith [sq_nonneg ((k x * g x - w x) - (w x - H x))]).trans_eq
      ((integral_add j1 j2).trans (by rw [integral_const_mul, integral_const_mul]))
  linarith [mul_le_mul_of_nonneg_right Real.pi_le_four (show 0 ≤ ε / 32 by positivity)]
private lemma s2_ort {f : s2_P → ℝ} (hf : MemLp f 2 s2_m) (ho : ∀ g : s2_P → ℝ, ContDiff ℝ 2 g →
    (∃ r < (1 : ℝ), ∀ x, r ≤ ‖x‖ → g x = 0) → ∫ x in s2_D, f x * g x = 0) :
    ∫ x in s2_D, f x ^ 2 = 0 :=
  le_antisymm (le_of_forall_pos_le_add fun ε hε => by
    let S := Real.sqrt (∫ x in s2_D, f x ^ 2)
    obtain ⟨g, hg, hr, he⟩ := s2_app hf (sq_pos_of_pos (show 0 < ε / (S + 1) by positivity))
    have gl := (s2_tlp hg.continuous.continuousOn).1
    have i1 : IntegrableOn (fun x => f x ^ 2) s2_D := (memLp_two_iff_integrable_sq hf.1).mp hf
    have i2 : IntegrableOn (fun x => f x * g x) s2_D := hf.integrable_mul gl
    rw [zero_add, show ∫ x in s2_D, f x ^ 2 = ∫ x in s2_D, f x * (f x - g x) by
      simp_rw [mul_sub, ← sq]; rw [integral_sub i1 i2, ho g hg hr, sub_zero]]
    exact (le_abs_self _).trans ((s2_cs hf (hf.sub gl)).trans ((mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt ((setIntegral_congr_fun s2_mB fun _ _ => sub_sq_comm _ _).trans_le he.le))
        |>.trans_eq (Real.sqrt_sq (by positivity))) (Real.sqrt_nonneg _)).trans
      (by change S * _ ≤ ε; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith [show 0 ≤ S by positivity])))) (setIntegral_nonneg s2_mB fun _ _ => sq_nonneg _)
private lemma s2_Kc2 {g : s2_P → ℝ} (hg : ContDiff ℝ 2 g) : MemLp g 2 s2_m ∧
    ContinuousOn (s2_K g) s2_C ∧ ContDiffOn ℝ 2 (s2_K g) s2_D ∧
    (∀ z ∈ frontier s2_D, s2_K g z = 0) ∧ (∀ x ∈ s2_D, -s2_L (s2_K g) x = g x) ∧
    ∃ M, ∀ x ∈ s2_D, ‖fderiv ℝ (s2_K g) x‖ ≤ M ∧ |s2_L (s2_K g) x| ≤ M := by
  obtain ⟨l, B, h0, b⟩ := s2_tlp hg.continuous.continuousOn
  obtain ⟨c, z, _⟩ := s2_greenPot_cont_of_memLp l
  obtain ⟨_, vb, vd, _, _⟩ := s2_greenPot_c1_of_bdd l.1 h0 b
  obtain ⟨c2, lp, _⟩ := s2_greenPot_c2_poisson hg.continuous.continuousOn
    (hg.of_le one_le_two).contDiffOn
  exact ⟨l, c, c2, z, lp, 4 * B, fun x m => ⟨by rw [(vd x m).fderiv]; exact vb x (s2_sc m),
    by rw [← abs_neg, lp x m]; linarith [b x m]⟩⟩
private theorem s2_green_repr {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφc : ContinuousOn φ (closure unitDisk)) (hφ2 : ContDiffOn ℝ 2 φ unitDisk)
    (hφ0 : ∀ ζ ∈ frontier unitDisk, φ ζ = 0)
    (hφb : ∃ B : ℝ, ∀ x ∈ unitDisk, ‖fderiv ℝ φ x‖ ≤ B ∧ |planarLaplacian φ x| ≤ B) :
    ∀ x ∈ closure unitDisk, φ x = s2_greenPot (fun y => -planarLaplacian φ y) x := by
  obtain ⟨B, hB⟩ := hφb; let f : s2_P → ℝ := fun y => -s2_L φ y
  have fl : MemLp f 2 s2_m := s2_lpb ((s2_lct s2_oB hφ2).neg.aestronglyMeasurable s2_mB) B
    fun y h => by simpa [f] using (hB y h).2
  obtain ⟨uc, u0, _⟩ := s2_greenPot_cont_of_memLp fl; have wl := (s2_tlp (hφc.sub uc)).1
  have hz := s2_ort wl fun g hg _ => by
    obtain ⟨gl, vc, v2, v0, vl, M, vm⟩ := s2_Kc2 hg
    have gs := (s2_green_second_disk (B := max B M) hφc vc hφ2 v2 hφ0 v0
      (fun x h => (hB x h).1.trans (le_max_left _ _))
      (fun x h => (vm x h).1.trans (le_max_right _ _))
      (fun x h => (hB x h).2.trans (le_max_left _ _))
      (fun x h => (vm x h).2.trans (le_max_right _ _))).1
    have i1 : IntegrableOn (fun x => φ x * g x) s2_D := (s2_tlp hφc).1.integrable_mul gl
    have i2 : IntegrableOn (fun x => s2_K f x * g x) s2_D := (s2_Klp fl).integrable_mul gl
    have e1 : (∫ x in s2_D, (φ - s2_K f) x * g x) =
        (∫ x in s2_D, φ x * g x) - ∫ x in s2_D, s2_K f x * g x := by
      simp_rw [Pi.sub_apply, sub_mul]; exact integral_sub i1 i2
    have e2 : (∫ x in s2_D, φ x * g x) = -(∫ x in s2_D, φ x * s2_L (s2_K g) x) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun s2_mB fun x h => by rw [← vl x h]; ring
    rw [e1, e2, gs, (s2_greenPot_fubini fl gl).2, ← integral_neg]
    exact sub_eq_zero.mpr (setIntegral_congr_fun s2_mB fun _ _ => by dsimp [f]; ring)
  have ha := (ae_restrict_iff' s2_mB).mp ((integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ => sq_nonneg _) ((memLp_two_iff_integrable_sq wl.1).mp wl)).mp hz)
  exact fun x m => (lt_or_eq_of_le (s2_mc.mp m)).elim (fun l => of_not_not fun ne =>
    ((((hφc.sub uc).mono s2_sc).isOpen_inter_preimage s2_oB isOpen_compl_singleton).measure_pos
      volume ⟨x, s2_mD.mpr l, sub_ne_zero.mpr ne⟩).ne' (measure_mono_null
      (show s2_D ∩ (φ - s2_K f) ⁻¹' {0}ᶜ ⊆ {y | ¬(y ∈ s2_D → (φ - s2_K f) y ^ 2 = 0)} from
        fun _ ⟨n, e⟩ h => pow_ne_zero 2 e (h n)) (ae_iff.mp ha))) fun e =>
    have bf : x ∈ frontier s2_D := by simp [s2_frt, e]
    (hφ0 x bf).trans (u0 x bf).symm
private theorem s2_greenPot_inner_nonneg {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : MeasureTheory.MemLp H 2 (MeasureTheory.volume.restrict unitDisk)) :
    0 ≤ ∫ x in unitDisk, s2_greenPot H x * H x := by
  have qb : ∀ {f g}, MemLp f 2 s2_m → MemLp g 2 s2_m → |∫ x in s2_D, s2_K f x * g x| ≤
      Real.sqrt (∫ x in s2_D, f x ^ 2) * Real.sqrt (∫ x in s2_D, g x ^ 2) := fun {f _} hf hg =>
    let c := (Real.sqrt (2 * Real.pi)⁻¹ * Real.sqrt (∫ x in s2_D, f x ^ 2)) ^ 2
    (s2_cs (s2_Klp hf) hg).trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt
      ((integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (integrableOn_const (C := c) (hs := s2_vf.ne)) ((ae_restrict_mem s2_mB).mono fun x h =>
          sq_abs (s2_K f x) ▸ pow_le_pow_left₀ (abs_nonneg _)
            ((s2_greenPot_cont_of_memLp hf).2.2 x (s2_sc h)) 2)).trans
        (by rw [setIntegral_const, smul_eq_mul, show volume.real s2_D = Real.pi from s2_vr]
            dsimp only [c]
            rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc]
            exact mul_le_of_le_one_left (sq_nonneg _) (by field_simp [s2_p0]; norm_num)))).trans_eq
      (Real.sqrt_sq (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))
  change 0 ≤ ∫ x in s2_D, s2_K H x * H x; refine le_of_forall_pos_le_add fun ε hε => ?_
  let S := Real.sqrt (∫ x in s2_D, H x ^ 2); let r := min 1 (ε / (2 * S + 2))
  have hr : 0 < r := lt_min one_pos (by positivity)
  obtain ⟨g, hg, _, he⟩ := s2_app hH (sq_pos_of_pos hr)
  obtain ⟨gl, uc, u2, u0, ul, M, um⟩ := s2_Kc2 hg
  have nn : 0 ≤ ∫ x in s2_D, s2_K g x * g x := by
    have ge : (∫ x in s2_D, s2_K g x * g x) = ∫ x in s2_D, s2_K g x * (-s2_L (s2_K g) x) :=
      setIntegral_congr_fun s2_mB fun x h => by rw [ul x h]
    rw [ge,
      (s2_green_second_disk uc uc u2 u2 u0 u0 (fun x h => (um x h).1)
        (fun x h => (um x h).1) (fun x h => (um x h).2) (fun x h => (um x h).2)).2]
    exact setIntegral_nonneg s2_mB fun _ _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  let d : s2_P → ℝ := g - H; have dl : MemLp d 2 s2_m := gl.sub hH
  have fi : ∀ {a b}, MemLp a 2 s2_m → MemLp b 2 s2_m →
      IntegrableOn (fun x => s2_K a x * b x) s2_D := fun ha hb => (s2_greenPot_fubini ha hb).1
  have df : (∫ x in s2_D, s2_K g x * g x) - ∫ x in s2_D, s2_K H x * H x =
      (∫ x in s2_D, s2_K d x * d x) + 2 * ∫ x in s2_D, s2_K d x * H x := by
    have sy : (∫ x in s2_D, s2_K H x * d x) = ∫ x in s2_D, s2_K d x * H x :=
      (s2_greenPot_fubini hH dl).2.trans (integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _))
    have pt : (∫ x in s2_D, (s2_K g x * g x - s2_K H x * H x)) =
        ∫ x in s2_D, ((s2_K d x * d x + s2_K d x * H x) + s2_K H x * d x) :=
      setIntegral_congr_fun s2_mB fun x _ => by
        have : s2_K d x = s2_K g x - s2_K H x := by
          simp only [s2_K, s2_greenPot, d, Pi.sub_apply, mul_sub]
          exact integral_sub ((s2_glp x).integrable_mul gl) ((s2_glp x).integrable_mul hH)
        simp only [this, d, Pi.sub_apply]; ring
    have s1 := integral_sub (fi gl gl) (fi hH hH)
    have s2 := integral_add ((fi dl dl).add (fi dl hH)) (fi hH dl)
    have s3 := integral_add (fi dl dl) (fi dl hH)
    dsimp only [Pi.add_apply, d] at s1 s2 s3 sy pt; linarith
  have db := (Real.sqrt_le_sqrt he.le).trans_eq (Real.sqrt_sq hr.le)
  have q1 : ∫ x in s2_D, s2_K d x * d x ≤ r := ((le_abs_self _).trans (qb dl dl)).trans
    ((mul_le_mul db db (Real.sqrt_nonneg _) hr.le).trans (mul_le_of_le_one_left hr.le
      (min_le_left _ _)))
  have q2 : ∫ x in s2_D, s2_K d x * H x ≤ r * S := ((le_abs_self _).trans (qb dl hH)).trans
    (mul_le_mul_of_nonneg_right db (Real.sqrt_nonneg _))
  have q3 : r * (2 * S + 2) ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (2 * S + 2)))
    (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
  linarith
private theorem s2_greenPot_injective {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : MeasureTheory.MemLp H 2 (MeasureTheory.volume.restrict unitDisk))
    (hz : ∀ᵐ x ∂MeasureTheory.volume.restrict unitDisk, s2_greenPot H x = 0) :
    H =ᵐ[MeasureTheory.volume.restrict unitDisk] 0 := by
  refine ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq hH.1).mp hH)).mp (s2_ort hH fun g hg ⟨r, hr, hs⟩ => ?_)).mono
    fun _ => sq_eq_zero_iff.mp
  obtain ⟨B₁, b1⟩ := s2_kc.exists_bound_of_continuousOn
    (hg.continuous_fderiv two_ne_zero).continuousOn
  have lc : ContinuousOn (s2_L g) s2_C := (s2_lct isOpen_univ hg.contDiffOn).mono (subset_univ _)
  obtain ⟨B₂, _, b2⟩ := s2_cbd lc
  have rp := s2_green_repr hg.continuous.continuousOn hg.contDiffOn
    (fun z h => hs z (by rw [s2_frt, mem_sphere_zero_iff_norm] at h; linarith))
    ⟨max B₁ B₂, fun x h => ⟨(b1 x (s2_sc h)).trans (le_max_left _ _),
      (b2 x (s2_sc h)).trans (le_max_right _ _)⟩⟩
  have ml : MemLp (fun y => -s2_L g y) 2 s2_m := (s2_tlp lc.neg).1
  have ge : (∫ x in s2_D, H x * g x) = ∫ x in s2_D, H x * s2_K (fun y => -s2_L g y) x :=
    setIntegral_congr_fun s2_mB fun x h => by rw [rp x (s2_sc h)]
  rw [ge, ← (s2_greenPot_fubini hH ml).2]
  exact integral_eq_zero_of_ae (hz.mono fun _ h => by simp [h])
end
section
open MeasureTheory Filter Topology
private noncomputable def s3_besselJ1 (s : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * (s / 2) ^ (2 * k + 1) /
    ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))
private noncomputable def s3_t (m k : ℕ) (u : ℝ) : ℝ :=
  (-1) ^ k * u ^ k / (k.factorial * (k + m).factorial)
private noncomputable def s3_a (m : ℕ) (u : ℝ) : ℝ := ∑' k, s3_t m k u
private theorem s3_nt (m k : ℕ) {u R : ℝ} (h : |u| ≤ R) : ‖s3_t m k u‖ ≤ R ^ k / k.factorial := by
  have : 0 ≤ R := (abs_nonneg u).trans h
  have h1 : (0 : ℝ) < k.factorial := Nat.cast_pos.2 k.factorial_pos
  have h2 : (1 : ℝ) ≤ (k + m).factorial := Nat.one_le_cast.2 (Nat.factorial_pos _)
  rw [s3_t, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow, abs_of_pos (mul_pos h1 (by linarith))]
  exact (by gcongr : |u| ^ k / _ ≤ R ^ k / (k.factorial * 1)).trans_eq (by rw [mul_one])
private theorem s3_st (m : ℕ) (u : ℝ) : Summable (s3_t m · u) :=
  .of_norm_bounded (Real.summable_pow_div_factorial |u|) fun k => s3_nt m k le_rfl
private theorem s3_ct (m k : ℕ) : Continuous (s3_t m k) := by unfold s3_t; fun_prop
private theorem s3_ca (m : ℕ) : Continuous (s3_a m) := continuous_iff_continuousAt.2 fun u =>
  (((tendstoUniformlyOn_tsum_nat (s := Metric.ball (0 : ℝ) (|u| + 1))
  (Real.summable_pow_div_factorial (|u| + 1)) fun k _ hy => s3_nt m k (by simpa using hy : _ <
  _).le).continuousOn (.of_forall fun _ => continuousOn_finsetSum _ fun _ _ => (s3_ct _
  _).continuousOn)).continuousAt (Metric.isOpen_ball.mem_nhds (by simp)))
private theorem s3_da (m : ℕ) (u : ℝ) : HasDerivAt (s3_a m) (-s3_a (m + 1) u) u := by
  have hp (v : ℝ) : s3_a m v = s3_t m 0 0 + ∫ t in (0 : ℝ)..v, -s3_a (m + 1) t := by
    have hi : Tendsto (fun N => ∫ t in (0 : ℝ)..v, ∑ k ∈ Finset.range N, -s3_t (m + 1) k t) atTop (𝓝
      (∫ t in (0 : ℝ)..v, -s3_a (m + 1) t)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ∑' k : ℕ, |v| ^ k
      / k.factorial) (.of_forall fun _ => (continuous_finsetSum _ fun _ _ => (s3_ct _
      _).neg).aestronglyMeasurable) (.of_forall fun _ => ae_of_all _ fun t ht => (norm_sum_le _
      _).trans ((Finset.sum_le_sum fun k _ => (norm_neg _).trans_le (s3_nt _ k (by
            have ⟨h1, h2⟩ := Set.uIoc_subset_uIcc ht
            exact abs_le.2 ⟨by linarith [le_min (neg_nonpos.2 (abs_nonneg v)) (neg_abs_le v)],
              by linarith [max_le (abs_nonneg v) (le_abs_self v)]⟩))).trans
            ((Real.summable_pow_div_factorial |v|).sum_le_tsum _ fun _ _ => by positivity)))
        intervalIntegrable_const (ae_of_all _ fun t _ => by
          simpa [s3_a, tsum_neg] using (s3_st (m + 1) t).hasSum.neg.tendsto_sum_nat)
    have hft (N) : (∫ t in (0 : ℝ)..v, ∑ k ∈ Finset.range N, -s3_t (m + 1) k t) =
        ∑ k ∈ Finset.range N, s3_t m (k + 1) v := by
      rw [intervalIntegral.integral_finsetSum (f := fun k t => -s3_t (m + 1) k t)
        fun k _ => (s3_ct (m + 1) k).neg.intervalIntegrable 0 v]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hd (y : ℝ) : HasDerivAt (s3_t m (k + 1)) (-s3_t (m + 1) k y) y := by
        have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        refine (((hasDerivAt_pow (k + 1) y).const_mul ((-1) ^ (k + 1))).div_const _).congr_deriv ?_
        simp only [s3_t, Nat.add_sub_cancel, pow_succ, Nat.factorial_succ,
          show k + 1 + m = k + (m + 1) by omega, Nat.cast_mul]; field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
        ((s3_ct _ _).neg.intervalIntegrable 0 v)]; simp [s3_t]
    rw [tendsto_nhds_unique (hi.congr hft) ((summable_nat_add_iff 1).2 (s3_st m
      v)).hasSum.tendsto_sum_nat, s3_a, (s3_st m v).tsum_eq_zero_add]; simp [s3_t]
  have hc := (s3_ca (m + 1)).neg
  simpa using (funext hp : s3_a m = _) ▸ (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 u) (hc.stronglyMeasurableAtFilter volume (𝓝 u))
    hc.continuousAt).const_add (s3_t m 0 0)
private theorem s3_cda (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (s3_a m) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing m with
  | zero => exact contDiff_zero.2 (s3_ca m)
  | succ n ih =>
    refine (contDiff_succ_iff_deriv (n := (n : ℕ∞))).2
      ⟨fun u => (s3_da m u).differentiableAt, by simp, ?_⟩
    exact (show deriv (s3_a m) = fun u => -s3_a (m + 1) u from
      funext fun u => (s3_da m u).deriv) ▸ (ih (m + 1)).neg
private theorem s3_rec (u : ℝ) : s3_a 1 u - u * s3_a 2 u = s3_a 0 u := by
  rw [s3_a, (s3_st 1 u).tsum_eq_zero_add, s3_a, ← tsum_mul_left, s3_a, (s3_st 0 u).tsum_eq_zero_add,
    add_sub_assoc, ← ((summable_nat_add_iff 1).2 (s3_st 1 u)).tsum_sub ((s3_st 2 u).mul_left u),
    show s3_t 1 0 u = 1 by simp [s3_t], show s3_t 0 0 u = 1 by simp [s3_t]]
  refine congrArg (1 + ·) (tsum_congr fun k => ?_)
  have : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_pos.ne'
  simp only [s3_t, add_zero, show k + 1 + 1 = k + 1 + 1 from rfl, Nat.factorial_succ, pow_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp; ring
private theorem s3_j0 (s : ℝ) : besselJ0 s = s3_a 0 ((s / 2) ^ 2) :=
  tsum_congr fun _ => by simp only [s3_t, add_zero, pow_mul, sq]
private theorem s3_j1 (s : ℝ) : s3_besselJ1 s = s / 2 * s3_a 1 ((s / 2) ^ 2) := by
  rw [s3_besselJ1, s3_a, ← tsum_mul_left]
  exact tsum_congr fun _ => by simp only [s3_t, pow_succ, pow_mul]; ring
private theorem s3_besselJ0_zero : besselJ0 0 = 1 := by
  rw [s3_j0, zero_div, zero_pow two_ne_zero, s3_a, (s3_st 0 0).tsum_eq_zero_add]; simp [s3_t]
private theorem s3_j0c : ContDiff ℝ (⊤ : ℕ∞) besselJ0 :=
  (funext s3_j0 : besselJ0 = _) ▸ (s3_cda 0).comp ((contDiff_id.div_const 2).pow 2)
private theorem s3_lap_nsq {f f₁ f₂ : ℝ → ℝ} (hf₁ : ∀ u, HasDerivAt f (f₁ u) u) (hf₂ : ∀ u,
  HasDerivAt f₁ (f₂ u) u) (c x : EuclideanSpace ℝ (Fin 2)) : planarLaplacian (fun z => f (‖z - c‖ ^
  2)) x =
      4 * f₁ (‖x - c‖ ^ 2) + 4 * ‖x - c‖ ^ 2 * f₂ (‖x - c‖ ^ 2) := by
  have hd (i : Fin 2) : deriv (fun s : ℝ => deriv (fun r : ℝ => f (‖x + r • EuclideanSpace.single i
    (1 : ℝ) - c‖ ^ 2)) s) 0 = 2 * f₁ (‖x - c‖ ^ 2) +
          4 * inner ℝ (x - c) (EuclideanSpace.single i (1 : ℝ)) ^ 2 * f₂ (‖x - c‖ ^ 2) := by
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
    let a : ℝ := inner ℝ (x - c) e
    let q (r : ℝ) := ‖x - c‖ ^ 2 + 2 * a * r + r ^ 2
    have hq (r) : ‖x + r • e - c‖ ^ 2 = q r := by
      rw [show x + r • e - c = x - c + r • e by abel, norm_add_sq_real, real_inner_smul_right,
        norm_smul, show ‖e‖ = 1 by simp [e], mul_one, Real.norm_eq_abs, sq_abs]; ring
    have hqd (r) : HasDerivAt q (2 * a + 2 * r) r := ((((hasDerivAt_id' r).const_mul _).const_add
      _).add (hasDerivAt_pow 2 r)).congr_deriv (by push_cast; ring)
    have h1 (s) : deriv (fun r : ℝ => f (‖x + r • e - c‖ ^ 2)) s = f₁ (q s) * (2 * a + 2 * s) := by
      simp_rw [hq]; exact ((hf₁ _).comp s (hqd s)).deriv
    have hd2 : HasDerivAt (fun s => f₁ (q s) * (2 * a + 2 * s)) _ 0 :=
      ((hf₂ (q 0)).comp 0 (hqd 0)).mul (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add (2 * a))
    change deriv (fun s : ℝ => deriv (fun r : ℝ => f (‖x + r • e - c‖ ^ 2)) s) 0 = _
    simp_rw [h1]; rw [hd2.deriv]
    simp only [Function.comp_apply, show q 0 = ‖x - c‖ ^ 2 by simp [q], a, e]; ring
  have hs : inner ℝ (x - c) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ^ 2 +
      inner ℝ (x - c) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ^ 2 = ‖x - c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [EuclideanSpace.inner_single_right]
  rw [planarLaplacian, hd 0, hd 1]; linear_combination 4 * f₂ (‖x - c‖ ^ 2) * hs
private theorem s3_lap_cmul (c : ℝ) (w : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin
  2)) :
    planarLaplacian (fun y => c * w y) x = c * planarLaplacian w x := by
  have hd (e : EuclideanSpace ℝ (Fin 2)) : deriv (fun s : ℝ => deriv (fun r : ℝ => c * w (x + r •
    e)) s) 0 =
        c * deriv (fun s : ℝ => deriv (fun r : ℝ => w (x + r • e)) s) 0 := by
    rw [show (fun s : ℝ => deriv (fun r : ℝ => c * w (x + r • e)) s) = fun s => c * deriv (fun r : ℝ
      => w (x + r • e)) s from funext fun _ => deriv_const_mul_field c]; exact deriv_const_mul_field
      c
  simp only [planarLaplacian, hd, mul_add]
private noncomputable def s3_radMode (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  besselJ0 (lam * ‖x‖)
private theorem s3_rm_aux (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    s3_radMode lam x = s3_a 0 (lam ^ 2 / 4 * ‖x‖ ^ 2) := by
  rw [s3_radMode, s3_j0]; congr 1; ring
private theorem s3_radMode_contDiff (lam : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (s3_radMode lam) :=
  (funext (s3_rm_aux lam) : s3_radMode lam = _) ▸
    (s3_cda 0).comp (contDiff_const.mul (contDiff_norm_sq ℝ))
private theorem s3_radMode_zero (lam : ℝ) : s3_radMode lam 0 = 1 := by
  rw [s3_radMode, norm_zero, mul_zero, s3_besselJ0_zero]
private theorem s3_radMode_laplacian (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarLaplacian (s3_radMode lam) x = -(lam ^ 2) * s3_radMode lam x := by
  let c := lam ^ 2 / 4
  have hd (m : ℕ) (u : ℝ) : HasDerivAt (fun v => s3_a m (c * v)) (-c * s3_a (m + 1) (c * u)) u :=
    (HasDerivAt.comp u (s3_da m (c * u)) ((hasDerivAt_id' u).const_mul c)).congr_deriv (by ring)
  have h2 (u : ℝ) : HasDerivAt (fun v => -c * s3_a 1 (c * v)) (c ^ 2 * s3_a 2 (c * u)) u :=
    ((hd 1 u).const_mul (-c)).congr_deriv (by ring)
  rw [show s3_radMode lam = fun z => s3_a 0 (c * ‖z - 0‖ ^ 2) from
      funext fun z => by simp [c, s3_rm_aux], s3_lap_nsq (hd 0) h2 0 x]; simp only [sub_zero]
  rw [← s3_rec (c * ‖x‖ ^ 2)]; simp only [c]; ring
private theorem s3_radMode_fderiv_frontier (lam : ℝ) {ζ : EuclideanSpace ℝ (Fin 2)} (hζ : ζ ∈
  frontier unitDisk) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (s3_radMode lam) ζ v = -(lam * s3_besselJ1 lam) * inner ℝ ζ v := by
  have hn : ‖ζ‖ = 1 := by simpa [unitDisk, frontier_ball (0 : EuclideanSpace ℝ (Fin 2))] using hζ
  have hfd : HasFDerivAt (s3_radMode lam)
      ((-s3_a 1 (lam ^ 2 / 4 * ‖ζ‖ ^ 2)) • ((lam ^ 2 / 4) • (2 • innerSL ℝ ζ))) ζ := by
    rw [show s3_radMode lam = fun z => s3_a 0 (lam ^ 2 / 4 * ‖z‖ ^ 2) from funext (s3_rm_aux lam)]
    exact (s3_da 0 _).comp_hasFDerivAt ζ ((hasStrictFDerivAt_norm_sq ζ).hasFDerivAt.const_mul _)
  rw [hfd.fderiv, hn, s3_j1, show lam ^ 2 / 4 * 1 ^ 2 = (lam / 2) ^ 2 by ring]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
private theorem s3_alt (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    let c := fun j : ℕ => u ^ (j + 1) / ((j + 1).factorial * (j + 1 + m).factorial : ℝ)
    Antitone c ∧ Tendsto (fun n => ∑ j ∈ Finset.range n, (-1) ^ j * c j) atTop
      (𝓝 (s3_t m 0 u - s3_a m u)) := by
  refine ⟨antitone_nat_of_succ_le fun j => ?_, ?_⟩
  · have hle : u ≤ ((j + 2 : ℕ) : ℝ) * (j + 2 + m : ℕ) :=
      hu4.trans (by exact_mod_cast show 4 ≤ (j + 2) * (j + 2 + m) by nlinarith)
    have h1 : (j + 1 + 1).factorial = (j + 2) * (j + 1).factorial := Nat.factorial_succ _
    have h2 : (j + 1 + 1 + m).factorial = (j + 2 + m) * (j + 1 + m).factorial := by
      rw [show j + 1 + 1 + m = j + 1 + m + 1 by omega, Nat.factorial_succ]
    rw [pow_succ, h1, h2, Nat.cast_mul, Nat.cast_mul, show u ^ (j + 1) * u / ((j + 2 : ℕ) * (j +
      1).factorial * ((j + 2 + m : ℕ) * (j + 1 + m).factorial)) = u ^ (j + 1) / ((j + 1).factorial *
      (j + 1 + m).factorial) *
        (u / ((j + 2 : ℕ) * (j + 2 + m : ℕ))) by ring]
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hle (by positivity))
  · have he : -(∑' j, s3_t m (j + 1) u) = s3_t m 0 u - s3_a m u := by
      rw [s3_a, (s3_st m u).tsum_eq_zero_add]; ring
    exact he ▸ (((summable_nat_add_iff 1).2 (s3_st m u)).hasSum.neg.tendsto_sum_nat.congr
      fun n => Finset.sum_congr rfl fun j _ => by simp only [s3_t, pow_succ]; ring)
private theorem s3_j0_pos2 {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) : 0 < besselJ0 s := by
  have hu : (s / 2) ^ 2 ≤ 1 := by nlinarith
  have ⟨ha, ht⟩ := s3_alt 0 (sq_nonneg (s / 2)) (by linarith)
  have hle := ha.tendsto_le_alternating_series ht 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, s3_t, Nat.factorial] at hle
  rw [s3_j0]; norm_num at hle
  rcases eq_or_lt_of_le (sq_nonneg (s / 2)) with he | hp
  · rw [← he] at hle ⊢; linarith
  · nlinarith [mul_pos (sq_pos_of_pos hp) (show 0 < (1 : ℝ) / 4 - (s / 2) ^ 2 / 36 by linarith)]
private noncomputable def s3_j01 : ℝ := sInf { z : ℝ | 0 < z ∧ besselJ0 z = 0 }
private theorem s3_j01_mem : (2 < s3_j01 ∧ s3_j01 < 3) ∧ besselJ0 s3_j01 = 0 := by
  let S := { z : ℝ | 0 < z ∧ besselJ0 z = 0 }
  have h2 : 0 < besselJ0 2 := s3_j0_pos2 zero_le_two le_rfl
  have h3 : besselJ0 3 < 0 := by
    have ⟨ha, ht⟩ := s3_alt 0 (u := (3 / 2) ^ 2) (by positivity) (by norm_num)
    have hle := ha.alternating_series_le_tendsto ht 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, s3_t, Nat.factorial] at hle
    rw [s3_j0]; norm_num at hle; linarith
  obtain ⟨z, hzI, hzz⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 3)
    s3_j0c.continuous.continuousOn ⟨h3.le, h2.le⟩
  have hzS : z ∈ S := ⟨by linarith [hzI.1], hzz⟩
  have hlb : ∀ w ∈ S, 2 ≤ w := fun w hw => not_lt.1 fun h => (s3_j0_pos2 hw.1.le h.le).ne' hw.2
  have hb : BddBelow S := ⟨2, hlb⟩
  have hm : s3_j01 ∈ { w : ℝ | 2 ≤ w ∧ besselJ0 w = 0 } := closure_minimal (t := { w : ℝ | 2 ≤ w ∧
    besselJ0 w = 0 }) (fun w hw => ⟨hlb w hw, hw.2⟩) (isClosed_Ici.inter (isClosed_eq
    s3_j0c.continuous continuous_const)) (csInf_mem_closure (⟨z, hzS⟩ : S.Nonempty) hb)
  exact ⟨⟨hm.1.lt_of_ne fun e => h2.ne' (e ▸ hm.2),
    (csInf_le hb hzS).trans_lt (hzI.2.lt_of_ne fun e => h3.ne (e ▸ hzz))⟩, hm.2⟩
private theorem s3_j01_bounds : 2 < s3_j01 ∧ s3_j01 < 3 := s3_j01_mem.1
private theorem s3_besselJ0_j01 : besselJ0 s3_j01 = 0 := s3_j01_mem.2
private theorem s3_diskFirstEigenvalue_eq : diskFirstEigenvalue = s3_j01 ^ 2 := rfl
private theorem s3_radMode_L2_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < ∫ x in unitDisk, s3_radMode lam x ^ 2 := by
  have hc : Continuous fun x => s3_radMode lam x ^ 2 := (s3_radMode_contDiff lam).continuous.pow 2
  rw [unitDisk, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    ((hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    Metric.ball_subset_closedBall)]
  exact (hc.isOpen_support.inter Metric.isOpen_ball).measure_pos volume ⟨0,
    by simp [s3_radMode_zero],
    by rw [Metric.mem_ball, dist_self, ← div_self hlam.ne']; exact div_pos hlam hlam⟩
private noncomputable def s3_groundState (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.sqrt (∫ y in unitDisk, s3_radMode s3_j01 y ^ 2))⁻¹ * s3_radMode s3_j01 x
private theorem s3_groundState_contDiff : ContDiff ℝ (⊤ : ℕ∞) s3_groundState :=
  contDiff_const.mul (s3_radMode_contDiff s3_j01)
private theorem s3_groundState_frontier : ∀ ζ ∈ frontier unitDisk, s3_groundState ζ = 0 :=
  fun ζ hζ => by
    have hn : ‖ζ‖ = 1 := by simpa [unitDisk, frontier_ball (0 : EuclideanSpace ℝ (Fin 2))] using hζ
    rw [s3_groundState, s3_radMode, hn, mul_one, s3_besselJ0_j01, mul_zero]
private theorem s3_groundState_laplacian :
    ∀ x : EuclideanSpace ℝ (Fin 2),
      planarLaplacian s3_groundState x = -diskFirstEigenvalue * s3_groundState x := fun x => by
  rw [show s3_groundState = fun y => _ * s3_radMode s3_j01 y from rfl, s3_lap_cmul,
    s3_radMode_laplacian, s3_diskFirstEigenvalue_eq]; ring
private theorem s3_groundState_fderiv_frontier :
    ∃ a : ℝ, a < 0 ∧ ∀ ζ ∈ frontier unitDisk, ∀ v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ s3_groundState ζ v = a * inner ℝ ζ v := by
  have hb := s3_j01_bounds
  have hj : 0 < s3_j01 := by linarith
  have hu : (s3_j01 / 2) ^ 2 ≤ 9 / 4 := by nlinarith
  have ⟨ha, ht⟩ := s3_alt 1 (sq_nonneg (s3_j01 / 2)) (by linarith)
  have hle := ha.tendsto_le_alternating_series ht 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, s3_t, Nat.factorial] at hle
  norm_num at hle
  have hj1 : 0 < s3_besselJ1 s3_j01 := by
    rw [s3_j1]; exact mul_pos (by linarith) (by
      nlinarith [sq_nonneg (1 - (s3_j01 / 2) ^ 2 / 4),
        mul_nonneg (sq_nonneg ((s3_j01 / 2) ^ 2)) (sub_nonneg.2 hu)])
  let c := (√(∫ y in unitDisk, s3_radMode s3_j01 y ^ 2))⁻¹
  have hc : 0 < c := inv_pos.2 (Real.sqrt_pos.2 (s3_radMode_L2_pos hj))
  refine ⟨-(c * (s3_j01 * s3_besselJ1 s3_j01)), neg_lt_zero.2 (by positivity), fun ζ hζ v => ?_⟩
  rw [show fderiv ℝ s3_groundState ζ = c • fderiv ℝ (s3_radMode s3_j01) ζ from fderiv_const_mul
    ((s3_radMode_contDiff s3_j01).differentiable (by simp) ζ) c, smul_apply, smul_eq_mul,
    s3_radMode_fderiv_frontier s3_j01 hζ v]; ring
end
section
open MeasureTheory Filter Topology BoundedContinuousFunction
private structure s4_GreenAPI : Prop where
  nonneg : ∀ x y : EuclideanSpace ℝ (Fin 2), 0 ≤ diskGreenKernel x y
  symm : ∀ x y : EuclideanSpace ℝ (Fin 2), diskGreenKernel x y = diskGreenKernel y x
  slice_meas : ∀ x : EuclideanSpace ℝ (Fin 2),
    AEStronglyMeasurable (fun y => diskGreenKernel x y) (volume.restrict unitDisk)
  sq_int : ∀ x : EuclideanSpace ℝ (Fin 2),
    IntegrableOn (fun y => diskGreenKernel x y ^ 2) unitDisk volume
  sq_le : ∀ x : EuclideanSpace ℝ (Fin 2),
    ∫ y in unitDisk, diskGreenKernel x y ^ 2 ≤ 1 / (2 * Real.pi)
  pot_cont : ∀ H : EuclideanSpace ℝ (Fin 2) → ℝ, MemLp H 2 (volume.restrict unitDisk) →
    ContinuousOn (fun x => ∫ y in unitDisk, diskGreenKernel x y * H y) (closure unitDisk) ∧
    (∀ ζ ∈ frontier unitDisk, (∫ y in unitDisk, diskGreenKernel ζ y * H y) = 0) ∧
    (∀ x ∈ closure unitDisk,
      |∫ y in unitDisk, diskGreenKernel x y * H y| ≤
        Real.sqrt ((2 * Real.pi)⁻¹) * Real.sqrt (∫ y in unitDisk, H y ^ 2))
  pot_equi : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ H : EuclideanSpace ℝ (Fin 2) → ℝ, MemLp H 2 (volume.restrict unitDisk) →
      ∫ y in unitDisk, H y ^ 2 ≤ 1 →
      ∀ x₁ ∈ closure unitDisk, ∀ x₂ ∈ closure unitDisk, ‖x₁ - x₂‖ < δ →
        |(∫ y in unitDisk, diskGreenKernel x₁ y * H y) -
          (∫ y in unitDisk, diskGreenKernel x₂ y * H y)| < ε
  pot_c1 : ∀ (H : EuclideanSpace ℝ (Fin 2) → ℝ) (B : ℝ),
    AEStronglyMeasurable H (volume.restrict unitDisk) → 0 ≤ B →
    (∀ y ∈ unitDisk, |H y| ≤ B) →
    ContDiffOn ℝ 1 (fun x => ∫ y in unitDisk, diskGreenKernel x y * H y) unitDisk ∧
    (∀ x ∈ unitDisk, ‖fderiv ℝ (fun z => ∫ y in unitDisk, diskGreenKernel z y * H y) x‖ ≤ 4 * B) ∧
    (∀ x ∈ closure unitDisk,
      |∫ y in unitDisk, diskGreenKernel x y * H y| ≤ 4 * B * (1 - ‖x‖))
  pot_c2 : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ H : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContinuousOn H (closure unitDisk) → ContDiffOn ℝ 1 H unitDisk →
    ContDiffOn ℝ 2 (fun x => ∫ y in unitDisk, diskGreenKernel x y * H y) unitDisk ∧
    (∀ x ∈ unitDisk,
      -planarLaplacian (fun z => ∫ y in unitDisk, diskGreenKernel z y * H y) x = H x) ∧
    (∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (r B B₁ : ℝ),
      0 < r → r ≤ 1 / 4 → Metric.closedBall x₀ (3 * r) ⊆ unitDisk →
      0 ≤ B → 0 ≤ B₁ → (∀ y ∈ unitDisk, |H y| ≤ B) →
      (∀ y ∈ Metric.ball x₀ (3 * r), ‖fderiv ℝ H y‖ ≤ B₁) →
      ∀ x ∈ Metric.ball x₀ r,
        ‖iteratedFDeriv ℝ 2 (fun z => ∫ y in unitDisk, diskGreenKernel z y * H y) x‖ ≤
          C₂ * r⁻¹ ^ 2 * (B + B₁))
  pot_symm : ∀ H₁ H₂ : EuclideanSpace ℝ (Fin 2) → ℝ,
    MemLp H₁ 2 (volume.restrict unitDisk) → MemLp H₂ 2 (volume.restrict unitDisk) →
    ∫ x in unitDisk, (∫ y in unitDisk, diskGreenKernel x y * H₁ y) * H₂ x =
      ∫ x in unitDisk, H₁ x * (∫ y in unitDisk, diskGreenKernel x y * H₂ y)
  pot_nonneg : ∀ H : EuclideanSpace ℝ (Fin 2) → ℝ, MemLp H 2 (volume.restrict unitDisk) →
    0 ≤ ∫ x in unitDisk, (∫ y in unitDisk, diskGreenKernel x y * H y) * H x
  pot_inj : ∀ H : EuclideanSpace ℝ (Fin 2) → ℝ, MemLp H 2 (volume.restrict unitDisk) →
    (∀ᵐ x ∂volume.restrict unitDisk, (∫ y in unitDisk, diskGreenKernel x y * H y) = 0) →
    H =ᵐ[volume.restrict unitDisk] 0
  green_ball : ∀ (r : ℝ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ),
    0 < r → r < 1 → ContDiffOn ℝ 2 u unitDisk → ContDiffOn ℝ 2 v unitDisk →
    ∫ x in Metric.ball 0 r, (u x * planarLaplacian v x - v x * planarLaplacian u x) =
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        let eθ : EuclideanSpace ℝ (Fin 2) :=
          Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1
        u (r • eθ) * fderiv ℝ v (r • eθ) eθ - v (r • eθ) * fderiv ℝ u (r • eθ) eθ
  green_disk : ∀ (u v : EuclideanSpace ℝ (Fin 2) → ℝ) (B : ℝ),
    ContinuousOn u (closure unitDisk) → ContinuousOn v (closure unitDisk) →
    ContDiffOn ℝ 2 u unitDisk → ContDiffOn ℝ 2 v unitDisk →
    (∀ ζ ∈ frontier unitDisk, u ζ = 0) → (∀ ζ ∈ frontier unitDisk, v ζ = 0) →
    (∀ x ∈ unitDisk, ‖fderiv ℝ u x‖ ≤ B ∧ ‖fderiv ℝ v x‖ ≤ B ∧
      |planarLaplacian u x| ≤ B ∧ |planarLaplacian v x| ≤ B) →
    ∫ x in unitDisk, u x * planarLaplacian v x = ∫ x in unitDisk, v x * planarLaplacian u x
  green_repr : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (B : ℝ),
    ContinuousOn φ (closure unitDisk) → ContDiffOn ℝ 2 φ unitDisk →
    (∀ ζ ∈ frontier unitDisk, φ ζ = 0) →
    ContinuousOn (planarLaplacian φ) (closure unitDisk) →
    ContDiffOn ℝ 1 (planarLaplacian φ) unitDisk →
    (∀ x ∈ unitDisk, ‖fderiv ℝ φ x‖ ≤ B ∧ |planarLaplacian φ x| ≤ B) →
    ∀ x ∈ unitDisk, φ x = ∫ y in unitDisk, diskGreenKernel x y * (-planarLaplacian φ y)
private structure s4_WeightData (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop where
  cont : ContinuousOn ρ (closure unitDisk)
  c1 : ContDiffOn ℝ 1 ρ unitDisk
  bounds : ∃ m M B₁ : ℝ, 0 < m ∧ m ≤ M ∧ 0 ≤ B₁ ∧
    (∀ x ∈ closure unitDisk, m ≤ ρ x ∧ ρ x ≤ M) ∧
    (∀ x ∈ unitDisk, ‖fderiv ℝ ρ x‖ ≤ B₁)
private theorem s4_cl : closure unitDisk = Metric.closedBall 0 1 :=
  closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero
private theorem s4_cpt : IsCompact (closure unitDisk) := s4_cl ▸ isCompact_closedBall 0 1
private theorem s4_ud : ∀ᵐ x ∂volume.restrict unitDisk, x ∈ unitDisk :=
  ae_restrict_mem measurableSet_ball
private theorem s4_ae : ∀ᵐ x ∂volume.restrict unitDisk, x ∈ closure unitDisk :=
  s4_ud.mono fun _ h => subset_closure h
private theorem s4_vol : volume.real unitDisk = Real.pi := by
  simp [unitDisk, measureReal_def, EuclideanSpace.volume_ball, Real.Gamma_add_one one_ne_zero,
    Real.pi_nonneg]
private theorem s4_aem {f : EuclideanSpace ℝ (Fin 2) → ℝ} (h : ContinuousOn f (closure unitDisk)) :
    AEStronglyMeasurable f (volume.restrict unitDisk) :=
  (h.mono subset_closure).aestronglyMeasurable measurableSet_ball
private theorem s4_ic {f : EuclideanSpace ℝ (Fin 2) → ℝ} (h : ContinuousOn f (closure unitDisk)) :
    IntegrableOn f unitDisk := (h.integrableOn_compact s4_cpt).mono_set subset_closure
private theorem s4_l2c {f : EuclideanSpace ℝ (Fin 2) → ℝ} (h : ContinuousOn f (closure unitDisk)) :
    MemLp f 2 (volume.restrict unitDisk) :=
  have : Fact (volume unitDisk < ⊤) := ⟨measure_ball_lt_top⟩
  let ⟨C, b⟩ := s4_cpt.exists_bound_of_continuousOn h; .of_bound (s4_aem h) C (s4_ae.mono b)
private theorem s4_l2_sq (u : Lp ℝ 2 (volume.restrict unitDisk)) :
    ∫ x in unitDisk, (u x) ^ 2 = ‖u‖ ^ 2 := by
  simpa [real_inner_self_eq_norm_sq, sq] using (L2.inner_def (𝕜 := ℝ) u u).symm
private theorem s4_sm {ρ g : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hc : ContinuousOn ρ (closure unitDisk)) (hM : ∀ x ∈ closure unitDisk, 0 ≤ ρ x ∧ ρ x ≤ M)
    (hg : MemLp g 2 (volume.restrict unitDisk)) :
    MemLp (fun x => √(ρ x) * g x) 2 (volume.restrict unitDisk) ∧
    ∫ x in unitDisk, (√(ρ x) * g x) ^ 2 ≤ M * ∫ x in unitDisk, g x ^ 2 := by
  have hm := (s4_aem (Real.continuous_sqrt.comp_continuousOn hc)).mul hg.1
  have ha : ∀ᵐ x ∂volume.restrict unitDisk, (√(ρ x) * g x) ^ 2 ≤ M * g x ^ 2 := s4_ae.mono
    fun x h => by simpa [mul_pow, Real.sq_sqrt (hM x h).1] using
      mul_le_mul_of_nonneg_right (hM x h).2 (sq_nonneg _)
  have hi := (hg.integrable_sq.const_mul M).mono' (hm.pow 2)
    (ha.mono fun _ h => (Real.norm_of_nonneg (sq_nonneg _)).trans_le h)
  exact ⟨(memLp_two_iff_integrable_sq hm).2 hi,
    integral_const_mul M _ ▸ integral_mono_ae hi (hg.integrable_sq.const_mul M) ha⟩
private theorem s4_wM {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : s4_WeightData ρ) :
    ∃ M ≥ 0, ∀ x ∈ closure unitDisk, 0 ≤ ρ x ∧ ρ x ≤ M :=
  let ⟨_, M, _, m, h, _, b, _⟩ := hρ.bounds
  ⟨M, m.le.trans h, fun x k => ⟨m.le.trans (b x k).1, (b x k).2⟩⟩
private theorem s4_im {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {C : ℝ} (hf : IntegrableOn f unitDisk)
    (hg : ContinuousOn g (closure unitDisk)) (hb : ∀ x ∈ closure unitDisk, |g x| ≤ C) :
    IntegrableOn (fun y => f y * g y) unitDisk ∧
    ∫ y in unitDisk, |f y * g y| ≤ C * ∫ y in unitDisk, |f y| := by
  have ha : ∀ᵐ y ∂volume.restrict unitDisk, |f y * g y| ≤ C * |f y| := s4_ae.mono fun y h => by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hb y h) (abs_nonneg _)
  have hi := (hf.norm.const_mul C).mono' (hf.1.mul (s4_aem hg)) ha
  exact ⟨hi, integral_const_mul C _ ▸ integral_mono_ae hi.norm (hf.norm.const_mul C) ha⟩
private theorem s4_cb_sub {z : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (h : ‖z‖ + R < 1) :
    Metric.closedBall z R ⊆ unitDisk := fun y k => mem_ball_zero_iff.2
  (by linarith [norm_sub_norm_le y z, Metric.mem_closedBall.1 k, dist_eq_norm y z])
private theorem s4_sqc {M : ℝ} (h : 0 ≤ M) : (√(2 * Real.pi)⁻¹ * √M) ^ 2 = (2 * Real.pi)⁻¹ * M := by
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h]
private noncomputable def s4_rawOp (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : Lp ℝ 2 (volume.restrict unitDisk)) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (ρ x) * ∫ y in unitDisk, diskGreenKernel x y * (Real.sqrt (ρ y) * u y)
private theorem s4_rc (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hc : ContinuousOn ρ (closure unitDisk)) (h0 : 0 ≤ M)
    (hM : ∀ x ∈ closure unitDisk, 0 ≤ ρ x ∧ ρ x ≤ M) (u : Lp ℝ 2 (volume.restrict unitDisk)) :
    ContinuousOn (s4_rawOp ρ u) (closure unitDisk) ∧
    ∀ x ∈ closure unitDisk, |s4_rawOp ρ u x| ≤ M * √(2 * Real.pi)⁻¹ * ‖u‖ := by
  open Real in
  obtain ⟨hm, hq⟩ := s4_sm hc hM (Lp.memLp u); obtain ⟨h1, -, h2⟩ := hG.pot_cont _ hm
  refine ⟨(continuous_sqrt.comp_continuousOn hc).mul h1, fun x hx => ?_⟩
  rw [s4_rawOp, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have q := (sqrt_le_sqrt (s4_l2_sq u ▸ hq)).trans_eq (by rw [sqrt_mul h0, sqrt_sq (norm_nonneg u)])
  exact (mul_le_mul (sqrt_le_sqrt (hM x hx).2) ((h2 x hx).trans
    (mul_le_mul_of_nonneg_left q (by positivity))) (abs_nonneg _) (by positivity)).trans_eq
    (by linear_combination √(2 * π)⁻¹ * ‖u‖ * mul_self_sqrt h0)
private noncomputable def s4_greenToFun (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (u : Lp ℝ 2 (volume.restrict unitDisk)) :
    Lp ℝ 2 (volume.restrict unitDisk) :=
  (s4_l2c (s4_rc hG hρ.cont (s4_wM hρ).choose_spec.1 (s4_wM hρ).choose_spec.2 u).1).toLp _
private theorem s4_greenToFun_add (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (u v : Lp ℝ 2 (volume.restrict unitDisk)) :
    s4_greenToFun hG hρ (u + v) = s4_greenToFun hG hρ u + s4_greenToFun hG hρ v := by
  obtain ⟨_, -, hM⟩ := s4_wM hρ; refine Lp.ext_iff.2 ?_
  have cf w : s4_greenToFun hG hρ w =ᵐ[volume.restrict unitDisk] s4_rawOp ρ w := MemLp.coeFn_toLp _
  filter_upwards [cf u, cf v, cf (u + v),
    Lp.coeFn_add (s4_greenToFun hG hρ u) (s4_greenToFun hG hρ v)] with x a b c d
  have g := (memLp_two_iff_integrable_sq (hG.slice_meas x)).2 (hG.sq_int x)
  rw [c, d, Pi.add_apply, a, b, s4_rawOp, s4_rawOp, s4_rawOp, ← mul_add]
  exact congr_arg (√(ρ x) * ·) ((integral_congr_ae ((Lp.coeFn_add u v).mono fun _ h => by
    rw [h, Pi.add_apply]; ring)).trans (integral_add
      (g.integrable_mul (s4_sm hρ.cont hM (Lp.memLp u)).1)
      (g.integrable_mul (s4_sm hρ.cont hM (Lp.memLp v)).1)))
private theorem s4_greenToFun_smul (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (c : ℝ) (u : Lp ℝ 2 (volume.restrict unitDisk)) :
    s4_greenToFun hG hρ (c • u) = c • s4_greenToFun hG hρ u := Lp.ext_iff.2 <| by
  have cf w : s4_greenToFun hG hρ w =ᵐ[volume.restrict unitDisk] s4_rawOp ρ w := MemLp.coeFn_toLp _
  filter_upwards [cf u, cf (c • u), Lp.coeFn_smul c (s4_greenToFun hG hρ u)] with x a b d
  rw [b, d, Pi.smul_apply, smul_eq_mul, a, s4_rawOp, s4_rawOp, mul_left_comm c]
  exact congr_arg (√(ρ x) * ·) (integral_const_mul c _ ▸ integral_congr_ae
    ((Lp.coeFn_smul c u).mono fun _ h => by dsimp; rw [h, Pi.smul_apply, smul_eq_mul]; ring))
private theorem s4_l2_le {w : Lp ℝ 2 (volume.restrict unitDisk)} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂volume.restrict unitDisk, |w x| ≤ C) : ‖w‖ ≤ √(volume.real unitDisk) * C :=
  le_of_sq_le_sq (by rw [← s4_l2_sq, mul_pow, Real.sq_sqrt measureReal_nonneg]; exact
    (integral_mono_ae (Lp.memLp w).integrable_sq (integrableOn_const measure_ball_lt_top.ne)
      (hb.mono fun _ h => sq_le_sq.2 (by rwa [abs_of_nonneg hC]))).trans_eq (setIntegral_const _))
    (by positivity)
private theorem s4_greenToFun_exists_bound (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) :
    ∃ K : ℝ, ∀ u : Lp ℝ 2 (volume.restrict unitDisk), ‖s4_greenToFun hG hρ u‖ ≤ K * ‖u‖ :=
  let ⟨M, h0, hM⟩ := s4_wM hρ
  ⟨√(volume.real unitDisk) * (M * √(2 * Real.pi)⁻¹), fun u => mul_assoc _ _ ‖u‖ ▸
    s4_l2_le (by positivity) (by
      filter_upwards [s4_ae, (MemLp.coeFn_toLp _ : s4_greenToFun hG hρ u =ᵐ[_] s4_rawOp ρ u)]
        with x k h using h ▸ (s4_rc hG hρ.cont h0 hM u).2 x k)⟩
private noncomputable def s4_greenCLM (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) :
    Lp ℝ 2 (volume.restrict unitDisk) →L[ℝ] Lp ℝ 2 (volume.restrict unitDisk) :=
  LinearMap.mkContinuous
    { toFun := s4_greenToFun hG hρ
      map_add' := s4_greenToFun_add hG hρ
      map_smul' := fun c u => by simpa using s4_greenToFun_smul hG hρ c u }
    (s4_greenToFun_exists_bound hG hρ).choose (s4_greenToFun_exists_bound hG hρ).choose_spec
private theorem s4_greenCLM_coeFn (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (u : Lp ℝ 2 (volume.restrict unitDisk)) :
    ∀ᵐ x ∂volume.restrict unitDisk, s4_greenCLM hG hρ u x = s4_rawOp ρ u x :=
  MemLp.coeFn_toLp (s4_l2c (s4_rc hG hρ.cont (s4_wM hρ).choose_spec.1 (s4_wM hρ).choose_spec.2 u).1)
private theorem s4_g_in (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : s4_WeightData ρ)
    (u v : Lp ℝ 2 (volume.restrict unitDisk)) : inner ℝ (s4_greenCLM hG hρ u) v =
      ∫ x in unitDisk, (∫ y in unitDisk, diskGreenKernel x y * (√(ρ y) * u y)) * (√(ρ x) * v x) :=
  (L2.inner_def _ _).trans <| integral_congr_ae <| (s4_greenCLM_coeFn hG hρ u).mono fun _ h => by
    simp [h, s4_rawOp]; ring
private theorem s4_g_sym (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) : (s4_greenCLM hG hρ).IsSymmetric := fun u v => by
  obtain ⟨_, -, hM⟩ := s4_wM hρ
  change inner ℝ (s4_greenCLM hG hρ u) v = inner ℝ u (s4_greenCLM hG hρ v)
  rw [s4_g_in, real_inner_comm (s4_greenCLM hG hρ v), s4_g_in,
    hG.pot_symm _ _ (s4_sm hρ.cont hM (Lp.memLp u)).1 (s4_sm hρ.cont hM (Lp.memLp v)).1]
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)
private theorem s4_g_cpt (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) : IsCompactOperator (s4_greenCLM hG hρ) := by
  open Metric Set Real in
  obtain ⟨_, M, _, hm, hM1, -, hb, -⟩ := hρ.bounds; have Mp := hm.trans_le hM1
  have hM x (h : x ∈ closure unitDisk) : 0 ≤ ρ x ∧ ρ x ≤ M := ⟨hm.le.trans (hb x h).1, (hb x h).2⟩
  have : CompactSpace (closure unitDisk) := isCompact_iff_compactSpace.1 s4_cpt
  let F (u : Lp ℝ 2 (volume.restrict unitDisk)) : closure unitDisk →ᵇ ℝ := mkOfCompact
    ⟨fun x => s4_rawOp ρ u x.1,
      (s4_rc hG hρ.cont Mp.le hM u).1.comp_continuous continuous_subtype_val Subtype.prop⟩
  let A := F '' closedBall 0 1; let K := √(2 * π)⁻¹ * √M + 1; have sp := sqrt_pos.2 Mp
  have uc := uniformContinuousOn_iff.1
    (s4_cpt.uniformContinuousOn_of_continuous (continuous_sqrt.comp_continuousOn hρ.cont))
  have hA : IsCompact (closure A) := arzela_ascoli (Icc (-(M * √(2 * π)⁻¹)) (M * √(2 * π)⁻¹))
    isCompact_Icc A (fun _ x ⟨u, hu, h⟩ => h ▸ abs_le.1 (((s4_rc hG hρ.cont Mp.le hM u).2 x.1
      x.2).trans (mul_le_of_le_one_right (by positivity) (by simpa using hu)))) fun z =>
    equicontinuousAt_iff.2 fun e he => by
      obtain ⟨d1, p1, h1⟩ := uc (e / (2 * K)) (div_pos he (by positivity))
      obtain ⟨d2, p2, h2⟩ := hG.pot_equi (e / (2 * M)) (div_pos he (by positivity))
      refine ⟨min d1 d2, lt_min p1 p2, fun x (hx : dist x.1 z.1 < _) ⟨_, u, hu, hf⟩ => ?_⟩
      subst hf; obtain ⟨sm, q0⟩ := s4_sm hρ.cont hM (Lp.memLp u)
      have u1 : ‖u‖ ≤ 1 := by simpa using hu
      have hq : ∫ y in unitDisk, (√(ρ y) * u y) ^ 2 ≤ M :=
        (s4_l2_sq u ▸ q0).trans (mul_le_of_le_one_right Mp.le (by nlinarith [norm_nonneg u]))
      let P w := ∫ y in unitDisk, diskGreenKernel w y * (√(ρ y) * u y)
      have ps w : (√M)⁻¹ * P w =
          ∫ y in unitDisk, diskGreenKernel w y * ((√M)⁻¹ * (√(ρ y) * u y)) := by
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ => by dsimp; ring)
      have h3 := h2 _ (sm.const_mul _) (by
        rw [show (fun y => ((√M)⁻¹ * (√(ρ y) * u y)) ^ 2) = fun y => M⁻¹ * (√(ρ y) * u y) ^ 2 from
          funext fun _ => by simp [mul_pow, sq_sqrt Mp.le], integral_const_mul]
        exact (inv_mul_le_iff₀ Mp).2 (by linarith)) x.1 x.2 z.1 z.2
        (dist_eq_norm x.1 z.1 ▸ hx.trans_le (min_le_right _ _))
      rw [← ps, ← ps, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 sp), inv_mul_lt_iff₀ sp] at h3
      have hp : √(ρ x.1) * |P x.1 - P z.1| < e / 2 :=
        (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (hM x.1 x.2).2) (abs_nonneg _)).trans_lt
          ((mul_lt_mul_of_pos_left h3 sp).trans_eq
            (by rw [← mul_assoc, mul_self_sqrt Mp.le]; field_simp))
      have p0 : |P z.1| ≤ K := (((hG.pot_cont _ sm).2.2 z.1 z.2).trans (mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt hq) (by positivity))).trans (by dsimp [K]; linarith)
      have sx : |√(ρ x.1) - √(ρ z.1)| < e / (2 * K) := by
        simpa [Real.dist_eq] using h1 x.1 x.2 z.1 z.2 (hx.trans_le (min_le_left _ _))
      have hs : |√(ρ x.1) - √(ρ z.1)| * |P z.1| < e / 2 :=
        (mul_le_mul_of_nonneg_left p0 (abs_nonneg _)).trans_lt
          ((mul_lt_mul_of_pos_right sx (by positivity : 0 < K)).trans_eq
            (by field_simp [show K ≠ 0 by positivity]))
      change dist (s4_rawOp ρ u z.1) (s4_rawOp ρ u x.1) < e
      rw [dist_comm, Real.dist_eq, s4_rawOp, s4_rawOp, show √(ρ x.1) * P x.1 - √(ρ z.1) * P z.1 =
        √(ρ x.1) * (P x.1 - P z.1) + (√(ρ x.1) - √(ρ z.1)) * P z.1 by ring]
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _)]; linarith
  let r (x : EuclideanSpace ℝ (Fin 2)) : closure unitDisk := ⟨(max 1 ‖x‖)⁻¹ • x, s4_cl.symm ▸
    mem_closedBall_zero_iff.2 (by
      have q : 0 ≤ max 1 ‖x‖ := zero_le_one.trans (le_max_left _ _)
      rw [norm_smul, norm_of_nonneg (inv_nonneg.2 q)]
      exact inv_mul_le_one_of_le₀ (le_max_right _ _) q)⟩
  have rc : Continuous r := .subtype_mk (((continuous_const.max continuous_norm).inv₀
    fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne').smul continuous_id) _
  have em (f : closure unitDisk →ᵇ ℝ) := s4_l2c (f.continuous.comp rc).continuousOn
  let E (f : closure unitDisk →ᵇ ℝ) : Lp ℝ 2 (volume.restrict unitDisk) := (em f).toLp _
  have el : LipschitzWith ⟨_, sqrt_nonneg _⟩ E := .of_dist_le_mul fun g f => by
    rw [dist_eq_norm, dist_eq_norm]; refine s4_l2_le (norm_nonneg (g - f)) ?_
    filter_upwards [Lp.coeFn_sub (E g) (E f), (em g).coeFn_toLp, (em f).coeFn_toLp] with x a b c
      using by rw [a, Pi.sub_apply, b, c]; exact (g - f).norm_coe_le_norm (r x)
  refine ⟨_, hA.image el.continuous, mem_of_superset (closedBall_mem_nhds 0 one_pos) fun u hu =>
    ⟨F u, subset_closure ⟨u, hu, rfl⟩, Lp.ext_iff.2 ?_⟩⟩
  filter_upwards [(em (F u)).coeFn_toLp, s4_greenCLM_coeFn hG hρ u, s4_ud] with x a b hx
  rw [a, b]; exact congr_arg (s4_rawOp ρ u) (by simp [r, max_eq_left (mem_ball_zero_iff.1 hx).le])
private theorem s4_g_pos (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) {v : ℝ}
    (hv : Module.End.HasEigenvalue (s4_greenCLM hG hρ).toLinearMap v) : 0 < v := by
  obtain ⟨m, _, _, hm, -, -, hb, -⟩ := hρ.bounds
  have sp x (h : x ∈ closure unitDisk) := (Real.sqrt_pos.2 (hm.trans_le (hb x h).1)).ne'
  obtain ⟨u, hu, u0⟩ := hv.exists_hasEigenvector; rw [Module.End.mem_genEigenspace_one] at hu
  have sm := (s4_sm hρ.cont (fun x h => ⟨hm.le.trans (hb x h).1, (hb x h).2⟩) (Lp.memLp u)).1
  have z0 := Lp.coeFn_zero ℝ 2 (volume.restrict unitDisk)
  refine (nonneg_of_mul_nonneg_left (by
    have h : 0 ≤ inner ℝ ((s4_greenCLM hG hρ).toLinearMap u) u :=
      (s4_g_in hG hρ u u).symm ▸ hG.pot_nonneg _ sm
    rwa [hu, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h)
    (sq_pos_of_pos (norm_pos_iff.2 u0))).lt_of_ne' fun h0 => u0 <| Lp.ext_iff.2 <| by
      have hz : s4_greenCLM hG hρ u = 0 := by simpa [h0] using hu
      filter_upwards [hG.pot_inj _ sm (by
        filter_upwards [s4_greenCLM_coeFn hG hρ u, hz ▸ z0, s4_ae] with x a b k using
          (mul_eq_zero.1 (by simpa [a, s4_rawOp] using b)).resolve_left (sp x k)), z0, s4_ae]
        with x a b k using b.symm ▸ (mul_eq_zero.1 a).resolve_left (sp x k)
private def s4_EigIdx (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) : Type :=
  Σ ν : { ν : ℝ // Module.End.HasEigenvalue (s4_greenCLM hG hρ).toLinearMap ν },
    Fin (Module.finrank ℝ (Module.End.eigenspace (s4_greenCLM hG hρ).toLinearMap ν.1))
private noncomputable def s4_eigBasis (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) :
    HilbertBasis (s4_EigIdx hG hρ) ℝ (Lp ℝ 2 (volume.restrict unitDisk)) := by
  let T := s4_greenCLM hG hρ; have Tc := s4_g_cpt hG hρ; have Ts := s4_g_sym hG hρ
  have fd a (h : Module.End.HasEigenvalue T.toLinearMap a) :
      FiniteDimensional ℝ (Module.End.eigenspace T.toLinearMap a) :=
    ContinuousLinearMap.finite_dimensional_eigenspace Tc a (s4_g_pos hG hρ h).ne'
  let f (i : s4_EigIdx hG hρ) : Lp ℝ 2 (volume.restrict unitDisk) :=
    have := fd i.1.1 i.1.2
    (stdOrthonormalBasis ℝ (Module.End.eigenspace T.toLinearMap i.1.1) i.2).1
  have ho : Orthonormal ℝ f := ⟨fun ⟨v, j⟩ => by
    have := fd v.1 v.2; exact (stdOrthonormalBasis ℝ _).orthonormal.1 j,
    fun ⟨v, j⟩ ⟨w, k⟩ ne => by
      have := fd v.1 v.2; have := fd w.1 w.2
      by_cases h : v = w
      · subst h; exact (stdOrthonormalBasis ℝ _).orthonormal.2 fun e => ne (congr_arg _ e)
      · exact Ts.orthogonalFamily_eigenspaces (fun e => h (Subtype.ext e))
          (stdOrthonormalBasis ℝ _ j) (stdOrthonormalBasis ℝ _ k)⟩
  refine HilbertBasis.mkOfOrthogonalEqBot ho ?_; rw [Submodule.eq_bot_iff]; intro w hw
  suffices w ∈ (⨆ a : ℝ, Module.End.eigenspace T.toLinearMap a)ᗮ by
    rwa [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot Tc Ts,
      Submodule.mem_bot] at this
  refine (Submodule.mem_orthogonal _ _).2 fun u hu => Submodule.iSup_induction _
    (motive := fun z => inner ℝ z w = 0) hu (fun a z hz => ?_) (inner_zero_left w)
    fun _ _ p q => by rw [inner_add_left, p, q, add_zero]
  rcases eq_or_ne z 0 with rfl | h0
  · simp
  · let v : { v : ℝ // Module.End.HasEigenvalue T.toLinearMap v } :=
      ⟨a, Module.End.hasEigenvalue_of_hasEigenvector ⟨hz, h0⟩⟩
    have := fd v.1 v.2; let bv := stdOrthonormalBasis ℝ (Module.End.eigenspace T.toLinearMap v.1)
    refine (Submodule.mem_orthogonal _ _).1 hw z ?_
    rw [show z = ∑ j, bv.repr ⟨z, hz⟩ j • f ⟨v, j⟩ by
      simpa [f, bv, AddSubmonoidClass.coe_finsetSum] using
        congr_arg Subtype.val (bv.sum_repr ⟨z, hz⟩).symm]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨v, j⟩, rfl⟩)
private noncomputable def s4_eigVal (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (i : s4_EigIdx hG hρ) : ℝ := (i.1.1)⁻¹
private noncomputable def s4_eigMode (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (i : s4_EigIdx hG hρ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  s4_eigVal hG hρ i *
    ∫ y in unitDisk, diskGreenKernel x y * (Real.sqrt (ρ y) * s4_eigBasis hG hρ i y)
private theorem s4_eigVal_pos (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (i : s4_EigIdx hG hρ) : 0 < s4_eigVal hG hρ i :=
  inv_pos.2 (s4_g_pos hG hρ i.1.2)
private theorem s4_eigMode_ae (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (i : s4_EigIdx hG hρ) : ∀ᵐ x ∂volume.restrict unitDisk,
      Real.sqrt (ρ x) * s4_eigMode hG hρ i x = s4_eigBasis hG hρ i x := by
  have fd (k : s4_EigIdx hG hρ) := ContinuousLinearMap.finite_dimensional_eigenspace
    (s4_g_cpt hG hρ) k.1.1 (s4_g_pos hG hρ k.1.2).ne'
  have hc : ⇑(s4_eigBasis hG hρ) = fun k => (@stdOrthonormalBasis ℝ _ _ _ _ (fd k) k.2).1 := by
    unfold s4_eigBasis; exact HilbertBasis.coe_mkOfOrthogonalEqBot _ _
  have he : s4_greenCLM hG hρ (s4_eigBasis hG hρ i) = i.1.1 • s4_eigBasis hG hρ i :=
    Module.End.mem_eigenspace_iff.1 (congr_fun hc i ▸ Subtype.prop _)
  filter_upwards [s4_greenCLM_coeFn hG hρ (s4_eigBasis hG hρ i),
    he ▸ Lp.coeFn_smul i.1.1 (s4_eigBasis hG hρ i)] with x a b
  rw [s4_eigMode, s4_eigVal, mul_left_comm, ← s4_rawOp, ← a, b, Pi.smul_apply, smul_eq_mul,
    inv_mul_cancel_left₀ (s4_g_pos hG hρ i.1.2).ne']
private theorem s4_mm (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : s4_WeightData ρ)
    (i j : s4_EigIdx hG hρ) : (fun x => ρ x * s4_eigMode hG hρ i x * s4_eigMode hG hρ j x)
      =ᵐ[volume.restrict unitDisk] fun x => s4_eigBasis hG hρ i x * s4_eigBasis hG hρ j x := by
  obtain ⟨_, -, hM⟩ := s4_wM hρ
  filter_upwards [s4_eigMode_ae hG hρ i, s4_eigMode_ae hG hρ j, s4_ae] with x a b k
  rw [← a, ← b, mul_mul_mul_comm, ← sq, Real.sq_sqrt (hM x k).1, mul_assoc]
private theorem s4_eigVal_inv_sq_summable (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) {M : ℝ} (hM0 : 0 ≤ M)
    (hρM : ∀ x ∈ closure unitDisk, 0 ≤ ρ x ∧ ρ x ≤ M) :
    (∀ (s : Finset (s4_EigIdx hG hρ)) (x : EuclideanSpace ℝ (Fin 2)), x ∈ closure unitDisk →
      ∑ i ∈ s, (s4_eigVal hG hρ i)⁻¹ ^ 2 * s4_eigMode hG hρ i x ^ 2 ≤ M / (2 * Real.pi)) ∧
    Summable (fun i : s4_EigIdx hG hρ => (s4_eigVal hG hρ i)⁻¹ ^ 2) ∧
    ∑' i : s4_EigIdx hG hρ, (s4_eigVal hG hρ i)⁻¹ ^ 2 ≤ M ^ 2 / 2 := by
  open Real Finset in
  let b := s4_eigBasis hG hρ; let l := s4_eigVal hG hρ; let f := s4_eigMode hG hρ
  have hp s x (_ : x ∈ closure unitDisk) : ∑ i ∈ s, (l i)⁻¹ ^ 2 * f i x ^ 2 ≤ M / (2 * π) := by
    obtain ⟨hm, hq⟩ := s4_sm hρ.cont hρM
      ((memLp_two_iff_integrable_sq (hG.slice_meas x)).2 (hG.sq_int x))
    rw [← sum_congr rfl fun i _ => show ‖inner ℝ (b i) (hm.toLp _)‖ ^ 2 =
        (l i)⁻¹ ^ 2 * f i x ^ 2 by
      rw [real_inner_comm, norm_eq_abs, sq_abs, show inner ℝ (hm.toLp _) (b i) = (l i)⁻¹ * f i x by
        dsimp [f, l]; rw [s4_eigMode, inv_mul_cancel_left₀ (s4_eigVal_pos hG hρ i).ne',
          L2.inner_def]
        exact integral_congr_ae (hm.coeFn_toLp.mono fun _ h => by simp [h]; ring), mul_pow]]
    have h1 : ‖hm.toLp _‖ ^ 2 = ∫ y in unitDisk, (√(ρ y) * diskGreenKernel x y) ^ 2 :=
      (s4_l2_sq _).symm.trans (integral_congr_ae (hm.coeFn_toLp.mono fun _ h => by dsimp; rw [h]))
    exact (b.orthonormal.sum_inner_products_le _).trans ((h1 ▸ hq).trans
      ((mul_le_mul_of_nonneg_left (hG.sq_le x) hM0).trans_eq (mul_one_div M _)))
  have hf s : ∑ i ∈ s, (l i)⁻¹ ^ 2 ≤ M ^ 2 / 2 := by
    have ha i : (fun x => ρ x * f i x ^ 2) =ᵐ[volume.restrict unitDisk] fun x => (b i x) ^ 2 :=
      (s4_mm hG hρ i i).mono fun _ h => by simpa [sq, mul_assoc] using h
    have hi i (_ : i ∈ s) : IntegrableOn (fun x => (l i)⁻¹ ^ 2 * (ρ x * f i x ^ 2)) unitDisk :=
      ((Lp.memLp (b i)).integrable_sq.congr (ha i).symm).const_mul _
    rw [sum_congr rfl fun i _ => show (l i)⁻¹ ^ 2 = ∫ x in unitDisk,
        (l i)⁻¹ ^ 2 * (ρ x * f i x ^ 2) by
      rw [integral_const_mul, integral_congr_ae (ha i), s4_l2_sq, b.orthonormal.1 i]; ring,
      ← integral_finsetSum s hi]
    refine (integral_mono_ae (integrable_finsetSum s hi) (integrableOn_const measure_ball_lt_top.ne
      (C := M ^ 2 / (2 * π))) (s4_ae.mono fun x hx => ?_)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, s4_vol]; field_simp [pi_ne_zero])
    dsimp; simp_rw [← mul_left_comm (ρ x), ← mul_sum]
    exact (mul_le_mul (hρM x hx).2 (hp s x hx) (sum_nonneg fun _ _ => by positivity)
      hM0).trans_eq (by ring)
  have hs := summable_of_sum_le (fun _ => sq_nonneg _) hf
  exact ⟨hp, hs, hs.tsum_le_of_sum_le hf⟩
private theorem s4_mpot (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : s4_WeightData ρ)
    (i : s4_EigIdx hG hρ) : s4_eigMode hG hρ i = fun x =>
      ∫ y in unitDisk, diskGreenKernel x y * (s4_eigVal hG hρ i * ρ y * s4_eigMode hG hρ i y) := by
  obtain ⟨_, -, hM⟩ := s4_wM hρ; ext x; rw [s4_eigMode, ← integral_const_mul]
  refine integral_congr_ae ?_; filter_upwards [s4_eigMode_ae hG hρ i, s4_ae] with y h k
  have e : ρ y * s4_eigMode hG hρ i y = √(ρ y) * s4_eigBasis hG hρ i y := by
    rw [← h, ← mul_assoc, Real.mul_self_sqrt (hM y k).1]
  rw [← e]; ring
private theorem s4_eigMode_reg (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) {M B₁ : ℝ} (hM0 : 0 ≤ M) (hB₁ : 0 ≤ B₁)
    (hρM : ∀ x ∈ closure unitDisk, 0 ≤ ρ x ∧ ρ x ≤ M)
    (hρ1 : ∀ x ∈ unitDisk, ‖fderiv ℝ ρ x‖ ≤ B₁) (i : s4_EigIdx hG hρ) :
    let μ : ℝ := s4_eigVal hG hρ i
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := s4_eigMode hG hρ i
    ContinuousOn f (closure unitDisk) ∧ (∀ ζ ∈ frontier unitDisk, f ζ = 0) ∧
    (∀ x ∈ closure unitDisk, |f x| ≤ Real.sqrt ((2 * Real.pi)⁻¹) * Real.sqrt M * μ) ∧
    ContDiffOn ℝ 1 f unitDisk ∧
    (∀ x ∈ unitDisk, ‖fderiv ℝ f x‖ ≤ 4 * M * Real.sqrt ((2 * Real.pi)⁻¹) * Real.sqrt M * μ ^ 2) ∧
    (∀ x ∈ closure unitDisk,
      |f x| ≤ 4 * M * Real.sqrt ((2 * Real.pi)⁻¹) * Real.sqrt M * μ ^ 2 * (1 - ‖x‖)) ∧
    ContDiffOn ℝ 2 f unitDisk ∧ (∀ x ∈ unitDisk, -planarLaplacian f x = μ * ρ x * f x) := by
  have _ := hM0; have _ := hB₁; have _ := hρ1; intro l f; have hl := s4_eigVal_pos hG hρ i
  obtain ⟨hm, hq⟩ := s4_sm hρ.cont hρM (Lp.memLp (s4_eigBasis hG hρ i))
  rw [s4_l2_sq, (s4_eigBasis hG hρ).orthonormal.1 i, one_pow, mul_one] at hq
  obtain ⟨c0, b0, s0⟩ := hG.pot_cont _ hm
  have fc : ContinuousOn f (closure unitDisk) := continuousOn_const.mul c0
  have fs x (h : x ∈ closure unitDisk) : |f x| ≤ √(2 * Real.pi)⁻¹ * √M * l := by
    change |l * _| ≤ _; rw [abs_mul, abs_of_pos hl, mul_comm _ l]
    exact mul_le_mul_of_nonneg_left ((s0 x h).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by positivity))) hl.le
  let H y := l * ρ y * f y; let B := M * √(2 * Real.pi)⁻¹ * √M * l ^ 2
  have Hc : ContinuousOn H (closure unitDisk) := (continuousOn_const.mul hρ.cont).mul fc
  obtain ⟨c1, gr, lp⟩ := hG.pot_c1 H B (s4_aem Hc) (by positivity) fun y hy => by
    have c := subset_closure hy; dsimp [H]
    rw [abs_mul, abs_mul, abs_of_pos hl, abs_of_nonneg (hρM y c).1]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hρM y c).2 hl.le) (fs y c) (abs_nonneg _)
      (by positivity)).trans_eq (by dsimp [B]; ring)
  have he : f = fun x => ∫ y in unitDisk, diskGreenKernel x y * H y := s4_mpot hG hρ i
  obtain ⟨c2, hp, -⟩ := hG.pot_c2.choose_spec.2 H Hc ((contDiffOn_const.mul hρ.c1).mul (he ▸ c1))
  rw [← he] at c1 gr c2 hp; exact ⟨fc, fun z h => by simp [f, s4_eigMode, b0 z h], fs, c1,
    fun x h => by simpa [B, mul_assoc] using gr x h,
    fun x h => congr_fun he x ▸ by simpa [B, mul_assoc] using lp x h, c2, hp⟩
private theorem s4_eigVal_pow_exp_summable (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (k : ℕ) {t : ℝ} (ht : 0 < t) : Summable (fun i : s4_EigIdx hG hρ =>
      s4_eigVal hG hρ i ^ k * Real.exp (-t * s4_eigVal hG hρ i)) := by
  obtain ⟨_, h0, hM⟩ := s4_wM hρ; let m := k + 2
  refine .of_nonneg_of_le (fun i => by have := s4_eigVal_pos hG hρ i; positivity) (fun i => ?_)
    ((s4_eigVal_inv_sq_summable hG hρ h0 hM).2.1.mul_left ((m.factorial : ℝ) * t⁻¹ ^ m))
  have hl := s4_eigVal_pos hG hρ i
  have hf := inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp _ (mul_pos ht hl).le m)
  rw [← Real.exp_neg, ← neg_mul, inv_div] at hf
  exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq
    (by simp only [m, div_eq_mul_inv, mul_pow, mul_inv, inv_pow, pow_add]; field_simp)
private noncomputable def s4_wHeatKer (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑' i : s4_EigIdx hG hρ,
    Real.exp (-t * s4_eigVal hG hρ i) * s4_eigMode hG hρ i x * s4_eigMode hG hρ i y
private noncomputable def s4_wCoeff (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (f₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (i : s4_EigIdx hG hρ) : ℝ :=
  ∫ y in unitDisk, ρ y * f₀ y * s4_eigMode hG hρ i y
private noncomputable def s4_wHeatSol (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (f₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ∑' i : s4_EigIdx hG hρ,
    Real.exp (-t * s4_eigVal hG hρ i) * s4_wCoeff hG hρ f₀ i * s4_eigMode hG hρ i x
private theorem s4_wCoeff_bound (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) {M B₁ : ℝ} (hM0 : 0 ≤ M) (hB₁ : 0 ≤ B₁)
    (hρM : ∀ x ∈ closure unitDisk, 0 ≤ ρ x ∧ ρ x ≤ M) (hρ1 : ∀ x ∈ unitDisk, ‖fderiv ℝ ρ x‖ ≤ B₁)
    {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hf₀ : IntegrableOn (fun y => ρ y * f₀ y) unitDisk volume)
    (i : s4_EigIdx hG hρ) : |s4_wCoeff hG hρ f₀ i| ≤ Real.sqrt ((2 * Real.pi)⁻¹) * Real.sqrt M *
      (∫ y in unitDisk, |ρ y * f₀ y|) * s4_eigVal hG hρ i := by
  obtain ⟨c, -, s, -⟩ := s4_eigMode_reg hG hρ hM0 hB₁ hρM hρ1 i
  exact abs_integral_le_integral_abs.trans ((s4_im hf₀ c s).2.trans_eq (by ring))
private theorem s4_eigIdx_countable (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) : Countable (s4_EigIdx hG hρ) :=
  let ⟨_, h0, hM⟩ := s4_wM hρ
  Set.countable_univ_iff.1 ((s4_eigVal_inv_sq_summable hG hρ h0 hM).2.1.countable_support.mono
    fun i _ => pow_ne_zero 2 (inv_ne_zero (s4_eigVal_pos hG hρ i).ne'))
private theorem s4_wHeatKer_properties (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      s4_wHeatKer hG hρ q.1 q.2.1 q.2.2) (Set.Ioi 0 ×ˢ (closure unitDisk ×ˢ closure unitDisk)) ∧
    (∀ t : ℝ, 0 < t → ∀ x ∈ closure unitDisk, ∀ y ∈ closure unitDisk,
      s4_wHeatKer hG hρ t x y = s4_wHeatKer hG hρ t y x) ∧
    (∀ t : ℝ, 0 < t → ∀ ζ ∈ frontier unitDisk, ∀ y ∈ closure unitDisk,
      s4_wHeatKer hG hρ t ζ y = 0) ∧
    (∀ (t : ℝ), 0 < t → ∀ x ∈ closure unitDisk, ∀ (f₀ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IntegrableOn (fun y => ρ y * f₀ y) unitDisk volume → s4_wHeatSol hG hρ f₀ x t =
        ∫ y in unitDisk, s4_wHeatKer hG hρ t x y * (ρ y * f₀ y)) := by
  open Set Real in
  obtain ⟨_, M, B, hm, hM, hB, hb, h1⟩ := hρ.bounds; have h0 := hm.le.trans hM
  have rg := s4_eigMode_reg hG hρ h0 hB (fun x h => ⟨hm.le.trans (hb x h).1, (hb x h).2⟩) h1
  let l := s4_eigVal hG hρ; let f := s4_eigMode hG hρ; let K := (2 * π)⁻¹ * M
  have hp i {x y} (hx : x ∈ closure unitDisk) (hy : y ∈ closure unitDisk) :
      |f i x| * |f i y| ≤ K * l i ^ 2 :=
    (mul_le_mul ((rg i).2.2.1 x hx) ((rg i).2.2.1 y hy) (abs_nonneg _)
      (mul_nonneg (by positivity) (s4_eigVal_pos hG hρ i).le)).trans_eq
      (by linear_combination l i ^ 2 * s4_sqc h0)
  refine ⟨fun ⟨s, x, y⟩ ⟨(hs : 0 < s), hx, hy⟩ => (continuousOn_tsum (s := Ici (s / 2) ×ˢ
    closure unitDisk ×ˢ closure unitDisk) (f := fun i (q : ℝ × _ × _) =>
      exp (-q.1 * l i) * f i q.2.1 * f i q.2.2) (fun i =>
      ((continuous_fst.neg.mul continuous_const).rexp.continuousOn.mul
        ((rg i).1.comp (continuous_fst.comp continuous_snd).continuousOn fun _ h => h.2.1)).mul
        ((rg i).1.comp (continuous_snd.comp continuous_snd).continuousOn fun _ h => h.2.2))
    ((s4_eigVal_pow_exp_summable hG hρ 2 (half_pos hs)).mul_left K) (fun i q hq => by
      rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), mul_assoc]
      exact (mul_le_mul (exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hq.1)
        (s4_eigVal_pos hG hρ i).le)) (hp i hq.2.1 hq.2.2) (by positivity)
        (exp_pos _).le).trans_eq (by ring)) (s, x, y) ⟨(half_lt_self hs).le, hx, hy⟩
    ).mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Ioi (s / 2) ×ˢ univ, isOpen_Ioi.prod isOpen_univ,
      ⟨half_lt_self hs, trivial⟩, fun _ h => ⟨(show s / 2 < _ from h.1.1).le, h.2.2⟩⟩),
    fun _ _ _ _ _ _ => tsum_congr fun _ => by ring,
    fun _ _ z hz _ _ => by simp [s4_wHeatKer, fun i => (rg i).2.1 z hz], fun t ht x hx g hg => ?_⟩
  have := s4_eigIdx_countable hG hρ
  have gi i := s4_im hg (g := fun y => exp (-t * l i) * f i x * f i y)
    (continuousOn_const.mul (rg i).1) (C := K * (l i ^ 2 * exp (-t * l i))) fun y hy => by
      rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hp i hx hy) (exp_pos _).le).trans_eq (by ring)
  refine (tsum_congr fun i => ?_).trans ((integral_tsum_of_summable_integral_norm
    (fun i => (gi i).1) (.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun i => (gi i).2.trans_eq (by ring)) ((s4_eigVal_pow_exp_summable hG hρ 2 ht).mul_left
        (K * ∫ y in unitDisk, |ρ y * g y|)))).trans (integral_congr_ae (.of_forall fun _ => by
          dsimp [s4_wHeatKer, l, f]; rw [← tsum_mul_right]; exact tsum_congr fun _ => by ring)))
  rw [show (fun y => ρ y * g y * (exp (-t * l i) * f i x * f i y)) =
    fun y => exp (-t * l i) * f i x * (ρ y * g y * f i y) from funext fun _ => by ring,
    integral_const_mul, ← s4_wCoeff]; ring
private theorem s4_cy (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : s4_WeightData ρ)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (ht : 0 < t) (hx : x ∈ closure unitDisk) :
    ContinuousOn (s4_wHeatKer hG hρ t x) (closure unitDisk) :=
  (s4_wHeatKer_properties hG hρ).1.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
    fun _ h => ⟨ht, hx, h⟩
private theorem s4_fd_tsum {ι E : Type*} [Countable ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → E → ℝ} {f' : ι → E → E →L[ℝ] ℝ} {u : ι → ℝ} {s : Set E} {x : E} (hs : s ∈ 𝓝 x)
    (hu : Summable u) (h0 : Summable (f · x)) (hd : ∀ i, ∀ y ∈ s, HasFDerivAt (f i) (f' i y) y)
    (hb : ∀ i, ∀ y ∈ s, ‖f' i y‖ ≤ u i) :
    Summable (f' · x) ∧ HasFDerivAt (fun y => ∑' i, f i y) (∑' i, f' i x) x := by
  let _ : MeasurableSpace ι := ⊤; have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  obtain ⟨r, hr, rs⟩ := Metric.mem_nhds_iff.1 hs; have hx := rs (Metric.mem_ball_self hr)
  have u0 i : 0 ≤ u i := (norm_nonneg _).trans (hb i x hx)
  have s1 : Summable (f' · x) := .of_norm_bounded hu fun i => hb i x hx
  let d y i := f i y - f i x - f' i x (y - x); let q y i := ‖y - x‖⁻¹ * ‖d y i‖
  have mv {y} (hy : y ∈ Metric.ball x r) i : ‖d y i‖ ≤ 2 * u i * ‖y - x‖ := by
    have h := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => f i z - f' i x z) (fun z k => ((hd i z (rs k)).sub
        (f' i x).hasFDerivAt).hasFDerivWithinAt) (C := 2 * u i) (fun z k => (norm_sub_le _ _).trans
        (by linarith [hb i z (rs k), hb i x hx])) (Metric.mem_ball_self hr) hy
    rwa [show f i y - f' i x y - (f i x - f' i x x) = d y i by dsimp [d]; rw [map_sub]; ring] at h
  have qb {y} (hy : y ∈ Metric.ball x r) i : ‖q y i‖ ≤ 2 * u i := by
    rw [Real.norm_of_nonneg (by positivity)]
    rcases eq_or_lt_of_le (norm_nonneg (y - x)) with h | h
    · simp [q, ← h, u0 i]
    · exact (inv_mul_le_iff₀ h).2 ((mv hy i).trans_eq (mul_comm _ _))
  have lm := tendsto_integral_filter_of_dominated_convergence (l := 𝓝 x) (μ := .count) (F := q)
    (f := 0) _ (.of_forall fun _ => (measurable_of_countable _).aestronglyMeasurable)
    (by filter_upwards [Metric.ball_mem_nhds x hr] with _ h using .of_forall (qb h))
    (integrable_count_iff.2 ((hu.mul_left 2).congr fun i => (Real.norm_of_nonneg
      (by linarith [u0 i])).symm)) (.of_forall fun i => hasFDerivAt_iff_tendsto.1 (hd i x hx))
  rw [Pi.zero_def, integral_zero] at lm
  refine ⟨s1, hasFDerivAt_iff_tendsto.2 (squeeze_zero_norm' ?_ lm)⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have sr : Summable fun i => ‖d y i‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (mv hy) ((hu.mul_left 2).mul_right _)
  have mp := (ContinuousLinearMap.apply ℝ ℝ (y - x)).hasSum s1.hasSum
  have sy : Summable (f · y) :=
    ((sr.of_norm.add h0).add mp.summable).congr fun _ => by dsimp [d]; ring
  rw [Real.norm_of_nonneg (by positivity), integral_countable (integrable_count_iff.2
    ((sr.mul_left _).congr fun _ => (Real.norm_of_nonneg (by positivity)).symm)),
    ← sy.tsum_sub h0, show (∑' i, f' i x) (y - x) = _ from mp.tsum_eq.symm,
    ← (sy.sub h0).tsum_sub mp.summable]
  simpa [q, d, measureReal_def, tsum_mul_left] using
    mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm sr) (inv_nonneg.2 (norm_nonneg _))
private theorem s4_lap_fd {w : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hw : ContDiffAt ℝ 2 w x) : planarLaplacian w x = ∑ a : Fin 2,
      fderiv ℝ (fun z => fderiv ℝ w z (EuclideanSpace.single a 1)) x
        (EuclideanSpace.single a 1) := by
  have hd (a : Fin 2) : let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single a 1
      deriv (fun s : ℝ => deriv (fun r : ℝ => w (x + r • v)) s) 0 =
        fderiv ℝ (fun z => fderiv ℝ w z v) x v := by
    intro v; have hl s : HasDerivAt (fun r : ℝ => x + r • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x
    have w1 : {z | DifferentiableAt ℝ w z} ∈ 𝓝 (x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact (hw.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num)
    have h0 : HasFDerivAt (fun z => fderiv ℝ w z v) (fderiv ℝ (fun z => fderiv ℝ w z v) x)
        (x + (0 : ℝ) • v) := by
      simpa using (((hw.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt
        one_ne_zero).clm_apply (differentiableAt_const v)).hasFDerivAt
    have h3 : HasDerivAt ((fun z => fderiv ℝ w z v) ∘ fun r : ℝ => x + r • v) _ 0 :=
      h0.comp_hasDerivAt 0 (hl 0)
    exact (h3.congr_of_eventuallyEq (mem_of_superset ((hl 0).continuousAt.preimage_mem_nhds w1)
      fun s (h : DifferentiableAt ℝ w _) => (h.hasFDerivAt.comp_hasDerivAt s (hl s)).deriv)).deriv
  simp only [planarLaplacian, Fin.sum_univ_two, hd]
private theorem s4_c2l {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) (a : Fin 2) :
    let g (r : ℝ) := u (x + r • EuclideanSpace.single a 1)
    ContDiffAt ℝ 2 g 0 ∧ DifferentiableAt ℝ (deriv g) 0 := by
  have c : ContDiffAt ℝ 2 (fun r : ℝ => u (x + r • EuclideanSpace.single a 1)) 0 :=
    ContDiffAt.comp (g := u) 0 (by simpa using hu)
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  exact ⟨c, ((c.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (1 : ℝ))⟩
private theorem s4_lap_sub {u v : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    planarLaplacian (fun y => u y - v y) x = planarLaplacian u x - planarLaplacian v x := by
  have d (a : Fin 2) : deriv (fun s => deriv (fun r : ℝ => u (x + r • EuclideanSpace.single a 1) -
      v (x + r • EuclideanSpace.single a 1)) s) 0 =
      deriv (deriv fun r : ℝ => u (x + r • EuclideanSpace.single a 1)) 0 -
      deriv (deriv fun r : ℝ => v (x + r • EuclideanSpace.single a 1)) 0 := by
    obtain ⟨p, p1⟩ := s4_c2l hu a; obtain ⟨q, q1⟩ := s4_c2l hv a
    have e {g : ℝ → ℝ} (h : ContDiffAt ℝ 2 g 0) :=
      (h.eventually (by simp)).mono fun _ k => k.differentiableAt (by norm_num)
    exact (Filter.EventuallyEq.deriv_eq (by
      filter_upwards [e p, e q] with _ a b using deriv_sub a b)).trans (deriv_sub p1 q1)
  dsimp only [planarLaplacian]; linarith [d 0, d 1]
private theorem s4_md2 (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : s4_WeightData ρ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitDisk) : ∃ r D, 0 < r ∧ 0 ≤ D ∧
      Metric.ball x r ⊆ unitDisk ∧ ∀ i, ∀ y ∈ Metric.ball x r, ∀ a : Fin 2,
      ‖fderiv ℝ (fun w => fderiv ℝ (s4_eigMode hG hρ i) w (EuclideanSpace.single a 1)) y‖ ≤
        D * (s4_eigVal hG hρ i ^ 2 + s4_eigVal hG hρ i ^ 3) := by
  open Metric Real in
  obtain ⟨_, M, B, hm, hM1, hB, hb, h1⟩ := hρ.bounds; obtain ⟨C, hC, p2⟩ := hG.pot_c2
  have h0 := hm.le.trans hM1; let r := min (1 / 8) ((1 - ‖x‖) / 4)
  have hM z (h : z ∈ closure unitDisk) : 0 ≤ ρ z ∧ ρ z ≤ M := ⟨hm.le.trans (hb z h).1, (hb z h).2⟩
  have hr : 0 < r := lt_min (by norm_num) (div_pos (sub_pos.2 (mem_ball_zero_iff.1 hx)) four_pos)
  have hs : closedBall x (3 * r) ⊆ unitDisk :=
    s4_cb_sub (by linarith [min_le_right (1 / 8) ((1 - ‖x‖) / 4), mem_ball_zero_iff.1 hx])
  let A := √(2 * π)⁻¹ * √M; let D := C * r⁻¹ ^ 2 * (M + B + 4 * M ^ 2) * A
  refine ⟨r, D, hr, by positivity, fun _ h => hs (ball_subset_closedBall
    (ball_subset_ball (by linarith) h)), fun i y hy a => ?_⟩
  let l := s4_eigVal hG hρ i; let f := s4_eigMode hG hρ i; have hl := s4_eigVal_pos hG hρ i
  let q := l ^ 2 + l ^ 3; obtain ⟨fc, -, fs, f1, fg, -, c2, -⟩ := s4_eigMode_reg hG hρ h0 hB hM h1 i
  have it := (p2 (fun z => l * (ρ z * f z)) (continuousOn_const.mul (hρ.cont.mul fc))
    (contDiffOn_const.mul (hρ.c1.mul f1))).2.2 x r (M * A * q) ((B + 4 * M ^ 2) * A * q) hr
    ((min_le_left _ _).trans (by norm_num)) hs (by positivity) (by positivity) (fun w hw => by
      have c := subset_closure hw; rw [abs_mul, abs_mul, abs_of_pos hl, abs_of_nonneg (hM w c).1]
      have h2 : l * (M * (A * l)) ≤ M * A * q := by
        have : 0 ≤ M * A * l ^ 3 := by positivity
        dsimp only [q]; linarith [show l * (M * (A * l)) = M * A * l ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (hM w c).2 (fs w c) (abs_nonneg _) h0)
        hl.le).trans h2)
    (fun w hw => by
      have u := hs (ball_subset_closedBall hw); have c := subset_closure u
      have nb := isOpen_ball.mem_nhds u
      have hd : HasFDerivAt (fun z => l * (ρ z * f z))
          (l • (ρ w • fderiv ℝ f w + f w • fderiv ℝ ρ w)) w :=
        (((hρ.c1.differentiableOn one_ne_zero w u).differentiableAt nb).hasFDerivAt.mul
          ((f1.differentiableOn one_ne_zero w u).differentiableAt nb).hasFDerivAt).const_mul l
      rw [hd.fderiv, norm_smul, norm_of_nonneg hl.le]
      have p := mul_le_mul (hM w c).2 (show ‖fderiv ℝ f w‖ ≤ 4 * M * A * l ^ 2 by
        simpa only [A, l, mul_assoc] using fg w u) (norm_nonneg _) h0
      have s := mul_le_mul (show |f w| ≤ A * l from fs w c) (h1 w u) (norm_nonneg _) (by positivity)
      have g : ‖ρ w • fderiv ℝ f w + f w • fderiv ℝ ρ w‖ ≤
          M * (4 * M * A * l ^ 2) + A * l * B := (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, norm_of_nonneg (hM w c).1, norm_eq_abs]; linarith)
      exact (mul_le_mul_of_nonneg_left g hl.le).trans (by
        have : 0 ≤ B * A * l ^ 3 + 4 * M ^ 2 * A * l ^ 2 := by positivity
        dsimp only [q]; linarith)) y hy
  rw [show (fun z => ∫ w in unitDisk, diskGreenKernel z w * (l * (ρ w * f w))) = f by
    simpa only [mul_assoc] using (s4_mpot hG hρ i).symm, ← norm_iteratedFDeriv_fderiv,
    norm_iteratedFDeriv_one] at it
  have yu := hs (ball_subset_closedBall (ball_subset_ball (by linarith) hy))
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single a 1
  have ec : fderiv ℝ (fun w => fderiv ℝ f w v) y =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) y) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y (((c2.contDiffAt
      (isOpen_ball.mem_nhds yu)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt).fderiv
  rw [ec]; refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_).trans
    (it.trans_eq (by dsimp only [D]; ring))
  exact mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun g => (one_mul ‖g‖).symm ▸ (g.le_opNorm v).trans_eq (by simp [v, PiLp.norm_single 2]))
set_option maxHeartbeats 800000 in
private theorem s4_pde_c2 (hG : s4_GreenAPI) {ρ f₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (cb : ∀ i, |s4_wCoeff hG hρ f₀ i| ≤ C * s4_eigVal hG hρ i)
    (d1 : ∀ {x}, x ∈ unitDisk →
      Summable (fun i => (Real.exp (-t * s4_eigVal hG hρ i) * s4_wCoeff hG hρ f₀ i) •
        fderiv ℝ (s4_eigMode hG hρ i) x) ∧
      HasFDerivAt (s4_wHeatSol hG hρ f₀ · t) (∑' i, (Real.exp (-t * s4_eigVal hG hρ i) *
        s4_wCoeff hG hρ f₀ i) • fderiv ℝ (s4_eigMode hG hρ i) x) x) :
    ContDiffOn ℝ 2 (s4_wHeatSol hG hρ f₀ · t) unitDisk ∧
    ∀ x ∈ unitDisk, planarLaplacian (s4_wHeatSol hG hρ f₀ · t) x =
      ∑' i, Real.exp (-t * s4_eigVal hG hρ i) * s4_wCoeff hG hρ f₀ i *
        (-s4_eigVal hG hρ i * ρ x * s4_eigMode hG hρ i x) := by
  open Metric Real in
  have := s4_eigIdx_countable hG hρ; obtain ⟨_, _, _, m, h, b, r0, r1⟩ := hρ.bounds
  have rg := s4_eigMode_reg hG hρ (m.le.trans h) b
    (fun x k => ⟨m.le.trans (r0 x k).1, (r0 x k).2⟩) r1
  let l := s4_eigVal hG hρ; let f := s4_eigMode hG hρ; let u w := s4_wHeatSol hG hρ f₀ w t
  let e i := exp (-t * l i) * s4_wCoeff hG hρ f₀ i
  let v (a : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single a 1
  let ap a := ContinuousLinearMap.apply ℝ ℝ (v a)
  have lc {z} (hz : z ∈ unitDisk) (a : Fin 2) : ∃ r > 0,
      ContDiffOn ℝ 1 (fun w => fderiv ℝ u w (v a)) (ball z r) ∧
      Summable (fun i => e i * fderiv ℝ (fun w => fderiv ℝ (f i) w (v a)) z (v a)) ∧
      fderiv ℝ (fun w => fderiv ℝ u w (v a)) z (v a) =
        ∑' i, e i * fderiv ℝ (fun w => fderiv ℝ (f i) w (v a)) z (v a) := by
    obtain ⟨r, D, hr, -, hs, d2⟩ := s4_md2 hG hρ hz
    have ub i y (hy : y ∈ ball z r) : ‖e i • fderiv ℝ (fun w => fderiv ℝ (f i) w (v a)) y‖ ≤
        C * D * (l i ^ 3 * exp (-t * l i) + l i ^ 4 * exp (-t * l i)) := by
      rw [norm_smul, norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (cb i) (d2 i y hy a) (norm_nonneg _)
        (mul_nonneg hC (s4_eigVal_pos hG hρ i).le)) (exp_pos _).le).trans_eq (by ring)
    have u2 := ((s4_eigVal_pow_exp_summable hG hρ 3 ht).add
      (s4_eigVal_pow_exp_summable hG hρ 4 ht)).mul_left (C * D)
    have gi i : ContDiffOn ℝ 1 (fun w => fderiv ℝ (f i) w (v a)) unitDisk :=
      ((rg i).2.2.2.2.2.2.1.fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply contDiffOn_const
    have hd {y} (hy : y ∈ ball z r) :
        Summable (fun i => e i • fderiv ℝ (fun w => fderiv ℝ (f i) w (v a)) y) ∧
        HasFDerivAt (fun w => fderiv ℝ u w (v a))
          (∑' i, e i • fderiv ℝ (fun w => fderiv ℝ (f i) w (v a)) y) y := by
      obtain ⟨s1, f1⟩ := s4_fd_tsum (isOpen_ball.mem_nhds hy) u2
        (((ap a).hasSum (d1 (hs hy)).1.hasSum).summable :
          Summable fun i => e i * fderiv ℝ (f i) y (v a)) (fun i w hw =>
          (((gi i).differentiableOn one_ne_zero w (hs hw)).differentiableAt
            (isOpen_ball.mem_nhds (hs hw))).hasFDerivAt.const_mul _) ub
      refine ⟨s1, f1.congr_of_eventuallyEq ?_⟩
      filter_upwards [isOpen_ball.mem_nhds hy] with w k
      rw [(d1 (hs k)).2.fderiv]; exact ((ap a).hasSum (d1 (hs k)).1.hasSum).tsum_eq.symm
    obtain ⟨sz, fz⟩ := hd (mem_ball_self hr); have hz1 := (ap a).hasSum sz.hasSum
    have ct : ContinuousOn (fun y => ∑' i, e i • fderiv ℝ (fun w => fderiv ℝ (f i) w (v a)) y)
        (ball z r) := continuousOn_tsum (fun i => (continuousOn_const (c := e i)).smul
          (((gi i).fderiv_of_isOpen (m := 0) isOpen_ball (by simp)).continuousOn.mono hs)) u2 ub
    exact ⟨r, hr, (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_ball).2
      ⟨fun _ k => (hd k).2.differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.2 (ct.congr fun _ k => (hd k).2.fderiv)⟩, hz1.summable,
      by rw [fz.fderiv]; exact hz1.tsum_eq.symm⟩
  have ca : ContDiffOn ℝ 2 u unitDisk := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num]
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_ball).2
      ⟨fun _ k => (d1 k).2.differentiableAt.differentiableWithinAt, by simp, fun z hz => ?_⟩
    obtain ⟨r0, p0, c0, -⟩ := lc hz 0; obtain ⟨r1, p1, c1, -⟩ := lc hz 1
    have h2 : ContDiffOn ℝ 1 (fun w => fderiv ℝ u w (v 0) • innerSL ℝ (v 0) +
        fderiv ℝ u w (v 1) • innerSL ℝ (v 1)) (ball z (min r0 r1)) :=
      ((c0.mono (ball_subset_ball (min_le_left _ _))).smul contDiffOn_const).add
        ((c1.mono (ball_subset_ball (min_le_right _ _))).smul contDiffOn_const)
    refine ((h2.congr fun w _ => ?_).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self (lt_min p0 p1)))).contDiffWithinAt
    ext q; conv_lhs => rw [show q = q 0 • v 0 + q 1 • v 1 by ext j; fin_cases j <;> simp [v]]
    simp [v, map_add, map_smul, innerSL_apply_apply, EuclideanSpace.inner_single_left, mul_comm]
  refine ⟨ca, fun x hx => ?_⟩
  obtain ⟨-, -, -, s0, e0⟩ := lc hx 0; obtain ⟨-, -, -, s1, e1⟩ := lc hx 1
  rw [s4_lap_fd (ca.contDiffAt (isOpen_ball.mem_nhds hx)), Fin.sum_univ_two, e0, e1,
    ← s0.tsum_add s1]; refine tsum_congr fun i => ?_
  have lf := s4_lap_fd ((rg i).2.2.2.2.2.2.1.contDiffAt (isOpen_ball.mem_nhds hx))
  rw [Fin.sum_univ_two] at lf; rw [← mul_add, ← lf,
    show planarLaplacian (f i) x = -l i * ρ x * f i x by linarith [(rg i).2.2.2.2.2.2.2 x hx]]
set_option maxHeartbeats 800000 in
private theorem s4_wHeatSol_spatial_pde (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₀ : IntegrableOn (fun y => ρ y * f₀ y) unitDisk volume) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => s4_wHeatSol hG hρ f₀ p.1 p.2)
      (closure unitDisk ×ˢ Set.Ioi 0) ∧
    (∀ t : ℝ, 0 < t → ∀ ζ ∈ frontier unitDisk, s4_wHeatSol hG hρ f₀ ζ t = 0) ∧
    (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun x => s4_wHeatSol hG hρ f₀ x t) unitDisk) ∧
    (∀ x ∈ unitDisk, ∀ t : ℝ, 0 < t → HasDerivAt (fun s => s4_wHeatSol hG hρ f₀ x s)
      ((ρ x)⁻¹ * planarLaplacian (fun z => s4_wHeatSol hG hρ f₀ z t) x) t) ∧
    (∀ t : ℝ, 0 < t → ∃ B : ℝ, 0 ≤ B ∧
      (∀ x ∈ unitDisk, ‖fderiv ℝ (fun z => s4_wHeatSol hG hρ f₀ z t) x‖ ≤ B) ∧
      (∀ x ∈ closure unitDisk, |s4_wHeatSol hG hρ f₀ x t| ≤ B * (1 - ‖x‖))) := by
  open Metric Set Real in
  have := s4_eigIdx_countable hG hρ
  obtain ⟨m, M, B, hm, hM1, hB, hb, h1⟩ := hρ.bounds; have h0 := hm.le.trans hM1
  have hM x (h : x ∈ closure unitDisk) : 0 ≤ ρ x ∧ ρ x ≤ M := ⟨hm.le.trans (hb x h).1, (hb x h).2⟩
  have rg := s4_eigMode_reg hG hρ h0 hB hM h1; have ps := s4_eigVal_pow_exp_summable hG hρ
  let l := s4_eigVal hG hρ; let f := s4_eigMode hG hρ; let c := s4_wCoeff hG hρ f₀
  let e i s := exp (-s * l i) * c i; let A := √(2 * π)⁻¹ * √M
  obtain ⟨L, hL, cb⟩ : ∃ L ≥ 0, ∀ i, |c i| ≤ A * L * l i :=
    ⟨_, integral_nonneg fun _ => abs_nonneg _, s4_wCoeff_bound hG hρ h0 hB hM h1 hf₀⟩
  set K := (2 * π)⁻¹ * M * L with hK
  have hK0 : 0 ≤ K := by positivity
  clear_value K
  have eb {i s r q C} {k : ℕ} (hs : r ≤ s) (hC : 0 ≤ C) (q0 : 0 ≤ q) (hq : q ≤ C * A * l i ^ k) :
      |e i s| * q ≤ C * K * (l i ^ (k + 1) * exp (-r * l i)) := by
    have hl := s4_eigVal_pos hG hρ i; rw [abs_mul, abs_of_pos (exp_pos _), mul_assoc]
    exact (mul_le_mul (exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hs) hl.le))
      (mul_le_mul (cb i) hq q0 (by positivity)) (by positivity) (exp_pos _).le).trans_eq
      (by rw [hK]; linear_combination C * L * (l i ^ (k + 1) * exp (-r * l i)) * s4_sqc h0)
  have b0 {i s r x} (hs : r ≤ s) (hx : x ∈ closure unitDisk) :
      ‖e i s * f i x‖ ≤ K * (l i ^ 2 * exp (-r * l i)) := by
    rw [norm_eq_abs, abs_mul]
    simpa using eb (k := 1) hs zero_le_one (abs_nonneg _) (by simpa [A, l] using (rg i).2.2.1 x hx)
  have s0 {t x} (ht : 0 < t) (hx : x ∈ closure unitDisk) : Summable fun i => e i t * f i x :=
    .of_norm_bounded ((ps 2 ht).mul_left K) fun _ => b0 le_rfl hx
  have b1 {t} i x (hx : x ∈ unitDisk) :
      ‖e i t • fderiv ℝ (f i) x‖ ≤ 4 * M * K * (l i ^ 3 * exp (-t * l i)) := by
    rw [norm_smul, norm_eq_abs]; exact eb (k := 2) le_rfl (by positivity) (norm_nonneg _)
      (by simpa [A, l, mul_assoc] using (rg i).2.2.2.2.1 x hx)
  have d1 {t x} (ht : 0 < t) (hx : x ∈ unitDisk) := s4_fd_tsum (isOpen_ball.mem_nhds hx)
    ((ps 3 ht).mul_left (4 * M * K)) (s0 ht (subset_closure hx)) (fun i y hy =>
      (((rg i).2.2.2.1.differentiableOn one_ne_zero y hy).differentiableAt
        (isOpen_ball.mem_nhds hy)).hasFDerivAt.const_mul _) b1
  have c2 {t} (ht : 0 < t) := s4_pde_c2 hG hρ ht (by positivity : 0 ≤ A * L) cb (d1 ht)
  refine ⟨fun ⟨x, s⟩ ⟨hx, (hs : 0 < s)⟩ => ?_,
    fun _ _ z hz => by simp [s4_wHeatSol, fun i => (rg i).2.1 z hz], fun _ ht => (c2 ht).1,
    fun x hx t ht => ?_, fun t ht => ?_⟩
  · have hc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => s4_wHeatSol hG hρ f₀ p.1 p.2)
        (closure unitDisk ×ˢ Ici (s / 2)) := continuousOn_tsum
      (fun i => ((continuous_snd.neg.mul continuous_const).rexp.continuousOn.mul
        continuousOn_const).mul ((rg i).1.comp continuous_fst.continuousOn fun _ h => h.1))
      ((ps 2 (half_pos hs)).mul_left K) fun _ _ h => b0 h.2 h.1
    exact (hc (x, s) ⟨hx, (half_lt_self hs).le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
      ⟨univ ×ˢ Ioi (s / 2), isOpen_univ.prod isOpen_Ioi, ⟨trivial, half_lt_self hs⟩,
        fun _ h => ⟨h.2.1, (show s / 2 < _ from h.1.2).le⟩⟩)
  · obtain ⟨sd, fd⟩ := s4_fd_tsum (s := Ioi (t / 2)) (isOpen_Ioi.mem_nhds (half_lt_self ht))
      ((ps 3 (half_pos ht)).mul_left K) (s0 ht (subset_closure hx)) (fun i s _ =>
        (((((hasDerivAt_id s).neg.mul_const (l i)).exp.mul_const (c i)).mul_const
          (f i x)).congr_deriv
            (show _ = -l i * e i s * f i x by dsimp only [e, Pi.neg_apply, id_eq]; ring)
          ).hasFDerivAt) fun i s (hs : t / 2 < s) => by
        have hl := s4_eigVal_pos hG hρ i
        rw [ContinuousLinearMap.norm_toSpanSingleton, norm_eq_abs,
          show -l i * e i s * f i x = e i s * (-l i * f i x) by ring, abs_mul]
        refine (eb (k := 2) (C := 1) hs.le zero_le_one (abs_nonneg _) ?_).trans_eq (by ring)
        rw [abs_mul, abs_neg, abs_of_pos hl, one_mul, sq]
        exact (mul_le_mul_of_nonneg_left ((rg i).2.2.1 x (subset_closure hx)) hl.le).trans_eq
          (by dsimp only [A, l]; ring)
    have h2 : (∑' i, ContinuousLinearMap.toSpanSingleton ℝ (-l i * e i t * f i x)) 1 =
        ∑' i, -l i * e i t * f i x := by
      simpa using ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasSum sd.hasSum).tsum_eq.symm
    refine fd.hasDerivAt.congr_deriv (h2.trans ?_)
    rw [(c2 ht).2 x hx, ← tsum_mul_left]; exact tsum_congr fun i => by
      rw [show e i t * (-l i * ρ x * f i x) = ρ x * (-l i * e i t * f i x) by ring,
        inv_mul_cancel_left₀ (hm.trans_le (hb x (subset_closure hx)).1).ne']
  · have hu := (ps 3 ht).mul_left (4 * M * K)
    have tl {α : Type} [NormedAddCommGroup α] [CompleteSpace α] {g : s4_EigIdx hG hρ → α} {w}
        (hw : Summable w) (h : ∀ i, ‖g i‖ ≤ w i) : ‖∑' i, g i‖ ≤ ∑' i, w i :=
      have s := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hw
      (norm_tsum_le_tsum_norm s).trans (s.tsum_le_tsum h hw)
    refine ⟨∑' i, 4 * M * K * (l i ^ 3 * exp (-t * l i)), tsum_nonneg fun i =>
      mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (s4_eigVal_pos hG hρ i).le 3)
        (exp_pos _).le), fun x hx => by
        dsimp only [s4_wHeatSol]; rw [(d1 ht hx).2.fderiv]; exact tl hu fun i => b1 i x hx,
      fun x hx => ?_⟩
    have x1 : 0 ≤ 1 - ‖x‖ := sub_nonneg.2 (mem_closedBall_zero_iff.1 (s4_cl ▸ hx))
    rw [s4_wHeatSol, ← Real.norm_eq_abs, ← tsum_mul_right]
    refine tl (hu.mul_right (1 - ‖x‖)) fun i => ?_; rw [Real.norm_eq_abs, abs_mul]
    exact (eb (k := 2) (C := 4 * M * (1 - ‖x‖)) le_rfl (by positivity) (abs_nonneg _)
      (((rg i).2.2.2.2.2.1 x hx).trans_eq (by dsimp only [A, l]; ring))).trans_eq (by ring)
private theorem s4_uc (hG : s4_GreenAPI) {ρ f : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : s4_WeightData ρ)
    (hf : IntegrableOn (fun y => ρ y * f y) unitDisk) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (s4_wHeatSol hG hρ f · t) (closure unitDisk) :=
  (s4_wHeatSol_spatial_pde hG hρ hf).1.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ h => ⟨h, ht⟩
private theorem s4_cft (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : s4_WeightData ρ)
    {a : s4_EigIdx hG hρ → ℝ} (ha : Summable fun j => |a j|) (i : s4_EigIdx hG hρ) :
    s4_wCoeff hG hρ (fun y => ∑' j, a j * s4_eigMode hG hρ j y) i = a i := by
  have := s4_eigIdx_countable hG hρ; let b := s4_eigBasis hG hρ
  let g j y := a j * (ρ y * s4_eigMode hG hρ j y * s4_eigMode hG hρ i y)
  have ij j : ∫ y in unitDisk, g j y = a j * inner ℝ (b i) (b j) := by
    rw [L2.inner_def, ← integral_const_mul]; exact integral_congr_ae ((s4_mm hG hρ j i).mono
      fun _ h => by dsimp only [g] at h ⊢; rw [h, RCLike.inner_apply, conj_trivial])
  refine (integral_congr_ae (.of_forall fun _ => by
    simp only [← tsum_mul_left, ← tsum_mul_right]; congr 1; ext; ring)).trans
    ((integral_tsum_of_summable_integral_norm (fun j =>
      (((Lp.memLp (b j)).integrable_mul (Lp.memLp (b i))).const_mul (a j)).congr
        ((s4_mm hG hρ j i).symm.mono fun _ => congr_arg (a j * ·)))
      (.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun j => by
        have pj := (Lp.memLp (b j)).integrable_sq; have pi := (Lp.memLp (b i)).integrable_sq
        have cs : ∫ y in unitDisk, |ρ y * s4_eigMode hG hρ j y * s4_eigMode hG hρ i y| ≤ 1 :=
          (integral_congr_ae ((s4_mm hG hρ j i).mono fun _ => congr_arg abs)).trans_le
            ((integral_mono_ae ((Lp.memLp (b j)).integrable_mul (Lp.memLp (b i))).abs
              ((pj.add pi).div_const 2) (.of_forall fun y => by
                dsimp; nlinarith [sq_nonneg (|b j y| - |b i y|), sq_abs (b j y), sq_abs (b i y),
                  abs_mul (b j y) (b i y)])).trans_eq (by
              change (∫ y in unitDisk, ((b j y) ^ 2 + (b i y) ^ 2) / 2) = 1
              rw [integral_div, integral_add pj pi, s4_l2_sq, s4_l2_sq, b.orthonormal.1 j,
                b.orthonormal.1 i]; norm_num))
        rw [show (fun y => ‖g j y‖) = fun y =>
          |a j| * |ρ y * s4_eigMode hG hρ j y * s4_eigMode hG hρ i y| from funext fun _ => by
          simp [g, abs_mul], integral_const_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) cs) ha)).symm.trans ?_)
  rw [tsum_eq_single i fun j h => by rw [ij j, b.orthonormal.2 h.symm, mul_zero], ij i,
    real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
private theorem s4_wCoeff_wHeatSol (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₀ : IntegrableOn (fun y => ρ y * f₀ y) unitDisk volume) {t : ℝ} (ht : 0 < t)
    (i : s4_EigIdx hG hρ) : s4_wCoeff hG hρ (fun y => s4_wHeatSol hG hρ f₀ y t) i =
      Real.exp (-t * s4_eigVal hG hρ i) * s4_wCoeff hG hρ f₀ i := by
  obtain ⟨_, M, B, hm, hM, hB, hb, h1⟩ := hρ.bounds
  refine s4_cft hG hρ (.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
    ((s4_eigVal_pow_exp_summable hG hρ 1 ht).mul_left
      (√(2 * Real.pi)⁻¹ * √M * ∫ y in unitDisk, |ρ y * f₀ y|))) i
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (s4_wCoeff_bound hG hρ (hm.le.trans hM) hB
    (fun z h => ⟨hm.le.trans (hb z h).1, (hb z h).2⟩) h1 hf₀ j) (Real.exp_pos _).le).trans_eq
    (by ring)
private theorem s4_wHeatSol_L2_parseval (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₀ : MemLp f₀ 2 (volume.restrict unitDisk)) :
    IntegrableOn (fun y => ρ y * f₀ y) unitDisk volume ∧
    Summable (fun i : s4_EigIdx hG hρ => s4_wCoeff hG hρ f₀ i ^ 2) ∧
    (∑' i : s4_EigIdx hG hρ, s4_wCoeff hG hρ f₀ i ^ 2 = ∫ x in unitDisk, ρ x * f₀ x ^ 2) ∧
    (∀ t : ℝ, 0 < t → ∫ x in unitDisk, ρ x * s4_wHeatSol hG hρ f₀ x t ^ 2 =
      ∑' i : s4_EigIdx hG hρ, Real.exp (-2 * t * s4_eigVal hG hρ i) * s4_wCoeff hG hρ f₀ i ^ 2) ∧
    (∀ t : ℝ, 0 < t → ∫ x in unitDisk, ρ x * (s4_wHeatSol hG hρ f₀ x t - f₀ x) ^ 2 =
      ∑' i : s4_EigIdx hG hρ,
        (Real.exp (-t * s4_eigVal hG hρ i) - 1) ^ 2 * s4_wCoeff hG hρ f₀ i ^ 2) := by
  obtain ⟨_, M, B, hm, hM1, hB, hb, h1⟩ := hρ.bounds
  have hM z (h : z ∈ closure unitDisk) : 0 ≤ ρ z ∧ ρ z ≤ M := ⟨hm.le.trans (hb z h).1, (hb z h).2⟩
  have ri {g} (hg : MemLp g 2 (volume.restrict unitDisk)) :
      IntegrableOn (fun y => ρ y * g y) unitDisk :=
    ((s4_l2c (Real.continuous_sqrt.comp_continuousOn hρ.cont)).integrable_mul
      (s4_sm hρ.cont hM hg).1).congr (s4_ae.mono fun y h => by
        dsimp; rw [← mul_assoc, Real.mul_self_sqrt (hM y h).1])
  have ps {g} (hg : MemLp g 2 (volume.restrict unitDisk)) :
      HasSum (fun i => s4_wCoeff hG hρ g i ^ 2) (∫ x in unitDisk, ρ x * g x ^ 2) := by
    have m := (s4_sm hρ.cont hM hg).1
    have p := (s4_eigBasis hG hρ).hasSum_inner_mul_inner (m.toLp _) (m.toLp _)
    rw [real_inner_self_eq_norm_sq, ← s4_l2_sq, integral_congr_ae (by
      filter_upwards [m.coeFn_toLp, s4_ae] with x h k
      rw [h, mul_pow, Real.sq_sqrt (hM x k).1])] at p
    exact p.congr_fun fun i => by
      rw [real_inner_comm, ← sq, show inner ℝ _ (m.toLp _) = s4_wCoeff hG hρ g i from
        (L2.inner_def _ _).trans (integral_congr_ae (by
          filter_upwards [m.coeFn_toLp, s4_eigMode_ae hG hρ i, s4_ae] with y a b k
          simp only [a, ← b, RCLike.inner_apply, conj_trivial]
          rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hM y k).1, mul_assoc]))]
  have ut {t} (ht : 0 < t) := s4_l2c (s4_uc hG hρ (ri hf₀) ht)
  refine ⟨ri hf₀, (ps hf₀).summable, (ps hf₀).tsum_eq,
    fun t ht => (ps (ut ht)).tsum_eq.symm.trans (tsum_congr fun i => by
      rw [s4_wCoeff_wHeatSol hG hρ (ri hf₀) ht i, mul_pow, ← Real.exp_nat_mul]; congr 2; ring),
    fun t ht => (ps ((ut ht).sub hf₀)).tsum_eq.symm.trans (tsum_congr fun i => ?_)⟩
  obtain ⟨fc, -, fs, -⟩ := s4_eigMode_reg hG hρ (hm.le.trans hM1) hB hM h1 i
  change s4_wCoeff hG hρ (fun y => s4_wHeatSol hG hρ f₀ y t - f₀ y) i ^ 2 = _
  rw [s4_wCoeff, show (fun y => ρ y * (s4_wHeatSol hG hρ f₀ y t - f₀ y) * s4_eigMode hG hρ i y) =
    fun y => ρ y * s4_wHeatSol hG hρ f₀ y t * s4_eigMode hG hρ i y -
      ρ y * f₀ y * s4_eigMode hG hρ i y from funext fun _ => by ring,
    integral_sub (s4_im (ri (ut ht)) fc fs).1 (s4_im (ri hf₀) fc fs).1, ← s4_wCoeff, ← s4_wCoeff,
    s4_wCoeff_wHeatSol hG hρ (ri hf₀) ht i]; ring
private theorem s4_wHeatSol_L2_init_tendsto (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₀ : MemLp f₀ 2 (volume.restrict unitDisk)) :
    Tendsto (fun t : ℝ => ∫ x in unitDisk, ρ x * (s4_wHeatSol hG hρ f₀ x t - f₀ x) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  open Real in
  have := s4_eigIdx_countable hG hρ; obtain ⟨-, hs, -, -, hd⟩ := s4_wHeatSol_L2_parseval hG hρ hf₀
  let _ : MeasurableSpace (s4_EigIdx hG hρ) := ⊤
  have : MeasurableSingletonClass (s4_EigIdx hG hρ) := ⟨fun _ => trivial⟩
  let q (t : ℝ) i := (exp (-t * s4_eigVal hG hρ i) - 1) ^ 2 * s4_wCoeff hG hρ f₀ i ^ 2
  have hb {t} (ht : 0 < t) i : ‖q t i‖ ≤ s4_wCoeff hG hρ f₀ i ^ 2 := by
    have e1 := exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht.le)
      (s4_eigVal_pos hG hρ i).le)
    rw [norm_of_nonneg (by positivity)]; exact mul_le_of_le_one_left (sq_nonneg _)
      (by rw [sq_le_one_iff_abs_le_one]
          exact abs_le.2 ⟨by linarith [exp_pos (-t * s4_eigVal hG hρ i)], by linarith⟩)
  have hl := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ)) (μ := .count)
    (F := q) (f := fun _ => (0 : ℝ)) _
    (.of_forall fun _ => (measurable_of_countable _).aestronglyMeasurable)
    (by filter_upwards [self_mem_nhdsWithin] with t (h : 0 < t) using .of_forall (hb h))
    (integrable_count_iff.2 (hs.congr fun _ => (norm_of_nonneg (sq_nonneg _)).symm))
    (.of_forall fun i => by
      have c : Continuous (q · i) := (((continuous_id.neg.mul continuous_const).rexp.sub
        continuous_const).pow 2).mul continuous_const
      simpa [q] using (c.tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [integral_zero] at hl
  refine hl.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [hd t ht, integral_countable (integrable_count_iff.2
    (.of_nonneg_of_le (fun _ => norm_nonneg _) (hb ht) hs))]; simp [q, measureReal_def]
private theorem s4_wHeatSol_backward_unique (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₀ : IntegrableOn (fun y => ρ y * f₀ y) unitDisk volume) {t : ℝ} (ht : 0 < t)
    (hzero : ∀ᵐ x ∂volume.restrict unitDisk, s4_wHeatSol hG hρ f₀ x t = 0) :
    ∀ i : s4_EigIdx hG hρ, s4_wCoeff hG hρ f₀ i = 0 := fun i =>
  (mul_eq_zero.1 ((s4_wCoeff_wHeatSol hG hρ hf₀ ht i).symm.trans ((integral_congr_ae
    (hzero.mono fun _ h => by simp [h])).trans (integral_zero _ _)))).resolve_left
    (Real.exp_pos _).ne'
private theorem s4_pm {S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {T M : ℝ} (hT : 0 < T) (hS : IsCompact S)
    (sT : ∀ p ∈ S, p.2 ∈ Set.Icc 0 T) (hc : ContinuousOn (fun p => u p.1 p.2) S)
    (hi : ∀ x, (x, 0) ∈ S → u x 0 ≤ M)
    (hp : ∀ x t, (x, t) ∈ S → 0 < t → u x t ≤ M ∨
      (∀ᶠ h in 𝓝 0, h < 0 → (x, t + h) ∈ S) ∧
      (∀ a : Fin 2, ∀ᶠ r in 𝓝 (0 : ℝ), (x + r • EuclideanSpace.single a 1, t) ∈ S) ∧
      ContDiffAt ℝ 2 (u · t) x ∧ ∃ d k, 0 ≤ k ∧ HasDerivAt (u x) d t ∧
      d ≤ k * planarLaplacian (u · t) x)
    {z : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hz : (z, s) ∈ S) : u z s ≤ M :=
  le_of_forall_pos_lt_add fun q hq => by
  let e := q / (T + 1); have he : 0 < e := div_pos hq (by positivity)
  suffices u z s - M - e * s ≤ 0 by
    have : e * s < q := (div_mul_eq_mul_div q (T + 1) s).trans_lt
      ((div_lt_iff₀ (by positivity)).2 (by nlinarith [(sT _ hz).2]))
    linarith
  let w (p : EuclideanSpace ℝ (Fin 2) × ℝ) := u p.1 p.2 - M - e * p.2
  obtain ⟨⟨x, t⟩, ht, hm⟩ := hS.exists_isMaxOn (f := w) ⟨(z, s), hz⟩
    ((hc.sub continuousOn_const).sub (continuousOn_const.mul continuous_snd.continuousOn))
  have hl : w (z, s) ≤ w (x, t) := hm hz
  rcases eq_or_lt_of_le (sT _ ht).1 with rfl | tp
  · exact hl.trans (by dsimp [w]; linarith [hi x ht])
  · rcases hp x t ht tp with hb | ⟨nt, nx, c2, d, k, k0, dt, dl⟩
    · exact hl.trans (by dsimp [w]; linarith [mul_pos he tp])
    · exfalso
      have d0 : 0 ≤ d - e := ge_of_tendsto ((dt.sub_const M).sub
        (((hasDerivAt_id t).const_mul e).congr_deriv (mul_one e))).tendsto_slope_zero_left
        (eventually_nhdsWithin_iff.2 (nt.mono fun h nh (n : h < 0) =>
          have m1 : w (x, t + h) ≤ w (x, t) := hm (nh n)
          mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 n.le) (sub_nonpos.2 m1)))
      have h2 (a : Fin 2) : deriv (fun s : ℝ => deriv (fun r : ℝ =>
          u (x + r • EuclideanSpace.single a 1) t) s) 0 ≤ 0 := not_lt.1 fun h => by
        let g (r : ℝ) := u (x + r • EuclideanSpace.single a (1 : ℝ)) t
        obtain ⟨hg, gd⟩ := s4_c2l c2 a
        have lm : IsLocalMax g 0 := (nx a).mono fun r nr => by
          have m1 : w (x + r • EuclideanSpace.single a 1, t) ≤ w (x, t) := hm nr
          dsimp [w, g] at m1 ⊢; rw [zero_smul, add_zero]; linarith
        obtain ⟨r, hr, rp⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
          ((gd.hasDerivAt.tendsto_slope_zero_right.eventually (lt_mem_nhds h)).and
            (eventually_nhdsWithin_iff.2 ((lm.and ((hg.eventually (by simp)).mono fun _ o =>
              o.differentiableAt (by norm_num))).mono fun _ o _ => o))))
        have sp {y} (p : 0 < y) (o : y ≤ r / 2) :=
          rp (by rw [Real.dist_eq, sub_zero, abs_of_pos p]; linarith) p
        have sm := strictMonoOn_of_deriv_pos (convex_Icc 0 (r / 2)) (fun y hy =>
          (eq_or_lt_of_le hy.1).elim (fun o => o ▸ (hg.differentiableAt
            (by norm_num)).continuousAt.continuousWithinAt)
            fun o => (sp o hy.2).2.2.continuousAt.continuousWithinAt) fun y hy => by
          rw [interior_Icc] at hy; have p := (sp hy.1 hy.2.le).1
          rw [zero_add, lm.deriv_eq_zero, sub_zero, smul_eq_mul] at p
          exact pos_of_mul_pos_right p (inv_nonneg.2 hy.1.le)
        exact (sm ⟨le_rfl, (half_pos hr).le⟩ ⟨(half_pos hr).le, le_rfl⟩ (half_pos hr)).not_ge
          (sp (half_pos hr) le_rfl).2.1
      dsimp only [planarLaplacian] at dl
      linarith [mul_nonpos_of_nonneg_of_nonpos k0 (add_nonpos (h2 0) (h2 1))]
private theorem s4_parabolic_max {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {T M₀ : ℝ} (hT : 0 < T) (hρ : ∀ x ∈ unitDisk, 0 < ρ x)
    (hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => u p.1 p.2)
      (closure unitDisk ×ˢ Set.Icc 0 T))
    (hpde : ∀ x ∈ unitDisk, ∀ t ∈ Set.Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x ∧
      ∃ d : ℝ, HasDerivAt (fun s => u x s) d t ∧ d ≤ (ρ x)⁻¹ * planarLaplacian (fun y => u y t) x)
    (hinit : ∀ x ∈ closure unitDisk, u x 0 ≤ M₀)
    (hbdry : ∀ ζ ∈ frontier unitDisk, ∀ t ∈ Set.Icc 0 T, u ζ t ≤ M₀) :
    ∀ x ∈ closure unitDisk, ∀ t ∈ Set.Icc 0 T, u x t ≤ M₀ := fun z hz s hs =>
  s4_pm hT (s4_cpt.prod isCompact_Icc) (fun _ h => h.2) hcont (fun x h => hinit x h.1)
    (fun x t h tp => by
      by_cases hb : x ∈ frontier unitDisk
      · exact .inl (hbdry x hb t h.2)
      · have xi : x ∈ unitDisk := by simpa [unitDisk, Metric.isOpen_ball.interior_eq] using
          (not_not.1 fun k => hb ⟨h.1, k⟩ : x ∈ interior unitDisk)
        obtain ⟨c2, d, dt, dl⟩ := hpde x xi t ⟨tp, h.2.2⟩
        have oa (a : Fin 2) : IsOpen {r : ℝ | x + r • EuclideanSpace.single a 1 ∈ unitDisk} :=
          Metric.isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
        exact .inr ⟨mem_of_superset (Ioi_mem_nhds (neg_lt_zero.2 tp)) fun y (k : -t < y)
          (n : y < 0) => ⟨h.1, by linarith, by linarith [h.2.2]⟩, fun a => mem_of_superset
          ((oa a).mem_nhds (by simpa using xi)) fun _ k =>
          ⟨subset_closure k, h.2⟩, c2, d, _, inv_nonneg.2 (hρ x xi).le, dt, dl⟩) ⟨hz, hs⟩
private theorem s4_pmax2 {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (hρ : ∀ x ∈ unitDisk, 0 < ρ x)
    (hc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => u p.1 p.2)
      (closure unitDisk ×ˢ Set.Icc 0 T))
    (hp : ∀ x ∈ unitDisk, ∀ t ∈ Set.Ioc 0 T, ContDiffAt ℝ 2 (u · t) x ∧
      HasDerivAt (u x) ((ρ x)⁻¹ * planarLaplacian (u · t) x) t)
    (hi : ∀ x ∈ closure unitDisk, |u x 0| ≤ B)
    (hb : ∀ z ∈ frontier unitDisk, ∀ t ∈ Set.Icc 0 T, u z t = 0)
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hx : x ∈ closure unitDisk) (ht : t ∈ Set.Icc 0 T) :
    |u x t| ≤ B := by
  have sd (a : ℝ) (ha : ∀ z ∈ closure unitDisk, a * u z 0 ≤ B) : a * u x t ≤ B :=
    s4_parabolic_max (u := fun z s => a * u z s) hT hρ (continuousOn_const.mul hc)
      (fun z hz s hs => ⟨contDiffAt_const.mul (hp z hz s hs).1, _, (hp z hz s hs).2.const_mul a,
        by simp only [planarLaplacian, deriv_const_mul_field]; linarith⟩)
      ha (fun z hz s hs => by simpa [hb z hz s hs] using hB) x hx t ht
  exact abs_le.2 ⟨by linarith [sd (-1) fun z h => by linarith [(abs_le.1 (hi z h)).1]],
    by linarith [sd 1 fun z h => by linarith [(abs_le.1 (hi z h)).2]]⟩
private noncomputable def s4_bump (z : EuclideanSpace ℝ (Fin 2)) (r R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition ((R ^ 2 - ‖x - z‖ ^ 2) / (R ^ 2 - r ^ 2))
private theorem s4_sn (n : WithTop ℕ∞) (z : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) => ‖x - z‖ ^ 2) :=
  (show (fun x => ‖x - z‖ ^ 2) = fun x => inner ℝ (x - z) (x - z) from
    funext fun _ => (real_inner_self_eq_norm_sq _).symm) ▸
    (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
private theorem s4_bump_props (z : EuclideanSpace ℝ (Fin 2)) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ContDiff ℝ (⊤ : ℕ∞) (s4_bump z r R) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ s4_bump z r R x ∧ s4_bump z r R x ≤ 1) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), ‖x - z‖ ≤ r → s4_bump z r R x = 1) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), R ≤ ‖x - z‖ → s4_bump z r R x = 0) :=
  have p : 0 < R ^ 2 - r ^ 2 := by nlinarith
  ⟨Real.smoothTransition.contDiff.comp ((contDiff_const.sub (s4_sn _ z)).div_const _),
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x h => Real.smoothTransition.one_of_one_le ((one_le_div p).2
      (by nlinarith [norm_nonneg (x - z)])),
    fun _ h => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) p.le)⟩
private theorem s4_bts {z : EuclideanSpace ℝ (Fin 2)} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hs : ‖z‖ + R < 1) : tsupport (s4_bump z r R) ⊆ unitDisk :=
  (closure_minimal (fun _ (h : _ ≠ 0) => Metric.mem_closedBall.2 (dist_eq_norm _ z ▸ (not_le.1
    fun k => h ((s4_bump_props z hr hR).2.2.2 _ k)).le))
    Metric.isClosed_closedBall).trans (s4_cb_sub hs)
private theorem s4_z0 {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hc : ContinuousOn f (closure unitDisk))
    (hn : ∀ x ∈ closure unitDisk, 0 ≤ f x) (hi : ∫ x in unitDisk, f x = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitDisk) : f x = 0 :=
  Measure.eqOn_open_of_ae_eq ((integral_eq_zero_iff_of_nonneg_ae (s4_ae.mono hn) (s4_ic hc)).1 hi)
    Metric.isOpen_ball (hc.mono subset_closure) continuousOn_const hx
private theorem s4_approx0 {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContinuousOn g (closure unitDisk)) (hbd : ∀ z ∈ frontier unitDisk, g z = 0) {e : ℝ}
    (he : 0 < e) : ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      tsupport f ⊆ unitDisk ∧ ∀ x ∈ closure unitDisk, |f x - g x| ≤ e := by
  open Metric Set Finset in
  obtain ⟨d0, p0, uc⟩ :=
    uniformContinuousOn_iff.1 (s4_cpt.uniformContinuousOn_of_continuous hg) e he
  let d := min (d0 / 3) (1 / 4); have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have dl : d ≤ 1 / 4 := min_le_right _ _; have dd : d ≤ d0 / 3 := min_le_left _ _
  have bs {x} (hx : x ∈ closure unitDisk) (h : 1 - 5 / 2 * d ≤ ‖x‖) : |g x| ≤ e := by
    have x1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 (s4_cl ▸ hx); have xp : 0 < ‖x‖ := by linarith
    have zf : ‖x‖⁻¹ • x ∈ frontier unitDisk := by
      simp [unitDisk, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, norm_smul,
        inv_mul_cancel₀ xp.ne']
    simpa [hbd _ zf, Real.dist_eq] using (uc x hx _ zf.1 (by
      rw [dist_eq_norm, show x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x by simp [sub_smul], norm_smul,
        Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 ((one_le_inv₀ xp).2 x1)),
        show -(1 - ‖x‖⁻¹) * ‖x‖ = 1 - ‖x‖ by field_simp; ring]; linarith)).le
  have bp z := s4_bump_props z (by positivity : 0 < d / 4) (by linarith : d / 4 < d / 2)
  have cp := s4_bump_props 0 (by linarith : 0 < 1 - d) (by linarith : 1 - d < 1 - d / 2)
  obtain ⟨F, fc⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    (1 - d / 2)).elim_finite_subcover (ball · (d / 4)) (fun _ => isOpen_ball)
    fun z _ => mem_iUnion.2 ⟨z, mem_ball_self (by positivity)⟩
  let q z := if ‖z‖ ≤ 1 - 2 * d then g z else 0
  let S x := ∑ z ∈ F, s4_bump z (d / 4) (d / 2) x
  let N x := ∑ z ∈ F, q z * s4_bump z (d / 4) (d / 2) x
  let D x := 1 - s4_bump 0 (1 - d) (1 - d / 2) x + S x
  have s1 {x} (h : ‖x‖ ≤ 1 - d / 2) : 1 ≤ S x :=
    let ⟨z, hz, xz⟩ := mem_iUnion₂.1 (fc (mem_closedBall_zero_iff.2 h))
    ((bp z).2.2.1 x (mem_ball.1 xz).le).symm.trans_le
      (single_le_sum (fun w _ => ((bp w).2.1 x).1) hz)
  have d1 x : 1 ≤ D x := if h : ‖x‖ ≤ 1 - d / 2 then by linarith [(cp.2.1 x).2, s1 h]
    else by simp only [D, cp.2.2.2 x (by simpa using (not_le.1 h).le)]; linarith
      [sum_nonneg fun z (_ : z ∈ F) => ((bp z).2.1 x).1]
  have n0 {x} (h : 1 - 3 / 2 * d ≤ ‖x‖) : N x = 0 := sum_eq_zero fun z _ =>
    if hz : ‖z‖ ≤ 1 - 2 * d then by simp [(bp z).2.2.2 x (by linarith [norm_sub_norm_le x z])]
    else by simp [q, hz]
  refine ⟨fun x => N x / D x, (ContDiff.sum fun _ _ => contDiff_const.mul (bp _).1).div
    ((contDiff_const.sub cp.1).add (.sum fun _ _ => (bp _).1))
    (fun x => (zero_lt_one.trans_le (d1 x)).ne'), (closure_minimal (fun x (k : _ ≠ 0) =>
      mem_closedBall_zero_iff.2 (not_lt.1 fun (h : 1 - 3 / 2 * d < ‖x‖) => k (by simp [n0 h.le])))
      isClosed_closedBall).trans (s4_cb_sub (by simp; linarith)), fun x hx => ?_⟩
  by_cases xr : ‖x‖ ≤ 1 - d
  · have sp : 0 < S x := zero_lt_one.trans_le (s1 (by linarith))
    rw [show N x / D x - g x = (∑ z ∈ F, (q z - g x) * s4_bump z (d / 4) (d / 2) x) / S x by
      simp only [D, N, S, cp.2.2.1 x (by simpa using xr), sub_self, zero_add, div_sub' sp.ne',
        sum_mul, ← sum_sub_distrib]
      exact congr_arg (· / _) (sum_congr rfl fun _ _ => by ring),
      abs_div, abs_of_pos sp, div_le_iff₀ sp, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    by_cases xz : ‖x - z‖ < d / 2
    · rw [abs_mul, abs_of_nonneg ((bp z).2.1 x).1]
      refine mul_le_mul_of_nonneg_right ?_ ((bp z).2.1 x).1
      by_cases hz : ‖z‖ ≤ 1 - 2 * d
      · simpa [q, hz, Real.dist_eq] using (uc z (s4_cl.symm ▸ mem_closedBall_zero_iff.2
          (by linarith)) x hx (by rw [dist_eq_norm, norm_sub_rev]; linarith)).le
      · simpa [q, hz] using bs hx (by linarith [norm_sub_norm_le z x, norm_sub_rev x z])
    · simp [(bp z).2.2.2 x (not_lt.1 xz)]
  · simpa [n0 (by linarith : 1 - 3 / 2 * d ≤ ‖x‖)] using bs hx (by linarith)
private theorem s4_wOp_smooth_cpt (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (hρ_inf : ContDiffOn ℝ (⊤ : ℕ∞) ρ unitDisk)
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hsupp : tsupport η ⊆ unitDisk) : ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ tsupport ψ ⊆ unitDisk ∧
      (∀ x ∈ unitDisk, ψ x = -(ρ x)⁻¹ * planarLaplacian η x) ∧
      ∀ i : s4_EigIdx hG hρ, s4_wCoeff hG hρ ψ i = s4_eigVal hG hρ i * s4_wCoeff hG hρ η i := by
  open Metric in
  obtain ⟨m, M, B, hm, hM1, hB, hb, h1⟩ := hρ.bounds; have h0 := hm.le.trans hM1
  have rp x (h : x ∈ unitDisk) := (hm.trans_le (hb x (subset_closure h)).1).ne'
  have hM x (h : x ∈ closure unitDisk) : 0 ≤ ρ x ∧ ρ x ≤ M := ⟨hm.le.trans (hb x h).1, (hb x h).2⟩
  have ht : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞) := by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤)
  have hl : planarLaplacian η = fun x => ∑ a : Fin 2,
      fderiv ℝ (fun z => fderiv ℝ η z (EuclideanSpace.single a 1)) x (EuclideanSpace.single a 1) :=
    funext fun _ => s4_lap_fd (hη.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  have lc : ContDiff ℝ (⊤ : ℕ∞) (planarLaplacian η) := hl ▸ .sum fun _ _ =>
    (((hη.fderiv_right ht).clm_apply contDiff_const).fderiv_right ht).clm_apply contDiff_const
  have oc := (isClosed_tsupport η).isOpen_compl
  have l0 {x} (hx : x ∉ tsupport η) : planarLaplacian η x = 0 := by
    have e1 (a : Fin 2) : (fun z => fderiv ℝ η z (EuclideanSpace.single a 1)) =ᶠ[𝓝 x] 0 :=
      mem_of_superset (oc.mem_nhds hx) fun z hz => by simp [Filter.EventuallyEq.fderiv_eq
        (mem_of_superset (oc.mem_nhds hz) fun _ => image_eq_zero_of_notMem_tsupport)]
    rw [hl]; exact Finset.sum_eq_zero fun a _ => by simp [(e1 a).fderiv_eq]
  let g x := if ‖x‖ < 1 then -(ρ x)⁻¹ * planarLaplacian η x else 0
  refine ⟨g, contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ unitDisk
    · exact ((((hρ_inf x hx).contDiffAt (isOpen_ball.mem_nhds hx)).inv (rp x hx)).neg.mul
        lc.contDiffAt).congr_of_eventuallyEq (mem_of_superset (isOpen_ball.mem_nhds hx)
          fun _ h => by simp [g, mem_ball_zero_iff.1 h])
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (mem_of_superset
        (oc.mem_nhds fun h => hx (hsupp h)) fun _ h => by simp [g, l0 h]),
    (closure_minimal (fun _ (k : _ ≠ 0) => not_not.1 fun h => k (by simp [g, l0 h]))
      (isClosed_tsupport η)).trans hsupp,
    fun _ h => by simp [g, mem_ball_zero_iff.1 h], fun i => ?_⟩
  obtain ⟨fc, fb, fs, -, fg, -, f2, fp⟩ := s4_eigMode_reg hG hρ h0 hB hM h1 i
  have lp := s4_eigVal_pos hG hρ i
  obtain ⟨G, hG1⟩ := s4_cpt.exists_bound_of_continuousOn
    (hη.fderiv_right ht).continuous.continuousOn
  obtain ⟨L, hL1⟩ := s4_cpt.exists_bound_of_continuousOn lc.continuous.continuousOn
  let C := 4 * M * √(2 * Real.pi)⁻¹ * √M * s4_eigVal hG hρ i ^ 2
  have gd := hG.green_disk η _ (C + |G| + |L|) hη.continuous.continuousOn fc
    (hη.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)) f2 (fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h =>
        hz.2 (by simpa [unitDisk, isOpen_ball.interior_eq] using hsupp h)) fb fun x hx => by
    have c := subset_closure hx; have c0 : 0 ≤ C := by positivity
    refine ⟨by linarith [hG1 x c, le_abs_self G, abs_nonneg L],
      (fg x hx).trans (by linarith [abs_nonneg G, abs_nonneg L]),
      by have hLx : |planarLaplacian η x| ≤ L := by simpa [Real.norm_eq_abs] using hL1 x c
         linarith [abs_nonneg G, le_abs_self L], ?_⟩
    rw [show planarLaplacian (s4_eigMode hG hρ i) x = -(s4_eigVal hG hρ i * ρ x *
      s4_eigMode hG hρ i x) by linarith [fp x hx], abs_neg, abs_mul, abs_mul, abs_of_pos lp,
      abs_of_nonneg (hM x c).1]
    have p : 0 ≤ M * √(2 * Real.pi)⁻¹ * √M * s4_eigVal hG hρ i ^ 2 := by positivity
    have q := (mul_le_mul (mul_le_mul_of_nonneg_left (hM x c).2 lp.le) (fs x c) (abs_nonneg _)
      (by positivity)).trans (show _ ≤ C by dsimp only [C]; linarith)
    linarith [abs_nonneg G, abs_nonneg L]
  have i1 : ∫ x in unitDisk, η x * planarLaplacian (s4_eigMode hG hρ i) x =
      -s4_eigVal hG hρ i * s4_wCoeff hG hρ η i := by
    rw [s4_wCoeff, ← integral_const_mul]; exact integral_congr_ae (s4_ud.mono fun x h => by
      dsimp; linarith [congr_arg (η x * ·) (fp x h)])
  have i2 : ∫ x in unitDisk, s4_eigMode hG hρ i x * planarLaplacian η x = -s4_wCoeff hG hρ g i := by
    rw [s4_wCoeff, ← integral_neg]; exact integral_congr_ae (s4_ud.mono fun x h => by
      dsimp; simp only [g, if_pos (mem_ball_zero_iff.1 h)]; field_simp [rp x h])
  linarith
private theorem s4_wHeatSol_smooth_cpt (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (hρ_inf : ContDiffOn ℝ (⊤ : ℕ∞) ρ unitDisk)
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hsupp : tsupport η ⊆ unitDisk) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => s4_wHeatSol hG hρ η p.1 p.2)
      (closure unitDisk ×ˢ Set.Ici 0) ∧
    (∀ x ∈ closure unitDisk, s4_wHeatSol hG hρ η x 0 = η x) ∧
    (∀ ζ ∈ frontier unitDisk, ∀ t : ℝ, 0 ≤ t → s4_wHeatSol hG hρ η ζ t = 0) ∧
    ((∀ x ∈ closure unitDisk, 0 ≤ η x) →
      ∀ x ∈ closure unitDisk, ∀ t : ℝ, 0 ≤ t → 0 ≤ s4_wHeatSol hG hρ η x t) ∧
    (∀ B : ℝ, 0 ≤ B → (∀ x ∈ closure unitDisk, |η x| ≤ B) →
      ∀ x ∈ closure unitDisk, ∀ t : ℝ, 0 ≤ t → |s4_wHeatSol hG hρ η x t| ≤ B) := by
  open Set Real Metric in
  have := s4_eigIdx_countable hG hρ
  obtain ⟨m, M, B, hm, hM1, hB, hb, h1⟩ := hρ.bounds; have h0 := hm.le.trans hM1
  have rp x (h : x ∈ unitDisk) := hm.trans_le (hb x (subset_closure h)).1
  have hM x (h : x ∈ closure unitDisk) : 0 ≤ ρ x ∧ ρ x ≤ M := ⟨hm.le.trans (hb x h).1, (hb x h).2⟩
  have rg := s4_eigMode_reg hG hρ h0 hB hM h1
  obtain ⟨g1, c1, s1, -, e1⟩ := s4_wOp_smooth_cpt hG hρ hρ_inf hη hsupp
  obtain ⟨g2, c2, -, -, e2⟩ := s4_wOp_smooth_cpt hG hρ hρ_inf c1 s1; let A := √(2 * π)⁻¹ * √M
  have ce i : s4_wCoeff hG hρ η i = (s4_eigVal hG hρ i)⁻¹ ^ 2 * s4_wCoeff hG hρ g2 i := by
    have := (s4_eigVal_pos hG hρ i).ne'; rw [e2 i, e1 i]; field_simp
  have hw : Summable fun i => (s4_eigVal hG hρ i)⁻¹ ^ 2 + s4_wCoeff hG hρ g2 i ^ 2 :=
    (s4_eigVal_inv_sq_summable hG hρ h0 hM).2.1.add
      (s4_wHeatSol_L2_parseval hG hρ (s4_l2c c2.continuous.continuousOn)).2.1
  have wb i : (s4_eigVal hG hρ i)⁻¹ * |s4_wCoeff hG hρ g2 i| ≤
      ((s4_eigVal hG hρ i)⁻¹ ^ 2 + s4_wCoeff hG hρ g2 i ^ 2) / 2 := by
    nlinarith [sq_nonneg ((s4_eigVal hG hρ i)⁻¹ - |s4_wCoeff hG hρ g2 i|),
      sq_abs (s4_wCoeff hG hρ g2 i)]
  have hc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => s4_wHeatSol hG hρ η p.1 p.2)
      (closure unitDisk ×ˢ Ici 0) := continuousOn_tsum
    (fun i => ((continuous_snd.neg.mul continuous_const).rexp.continuousOn.mul
      continuousOn_const).mul ((rg i).1.comp continuous_fst.continuousOn fun _ h => h.1))
    (hw.mul_left (A / 2)) fun i p hp => by
      have hl := s4_eigVal_pos hG hρ i; have hA : 0 ≤ A := by positivity
      rw [norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (exp_pos _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 hp.2) hl.le))).trans ?_
      rw [ce i, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), mul_assoc]
      have q : (s4_eigVal hG hρ i)⁻¹ ^ 2 * (|s4_wCoeff hG hρ g2 i| * (A * s4_eigVal hG hρ i)) =
          A * ((s4_eigVal hG hρ i)⁻¹ * |s4_wCoeff hG hρ g2 i|) := by field_simp [hl.ne']
      exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((rg i).2.2.1 p.1 hp.1)
        (abs_nonneg _)) (sq_nonneg _)).trans_eq q).trans (by nlinarith [wb i])
  have bd z (hz : z ∈ frontier unitDisk) t (_ : 0 ≤ t) : s4_wHeatSol hG hρ η z t = 0 := by
    simp [s4_wHeatSol, fun i => (rg i).2.1 z hz]
  have a0 x (hx : x ∈ closure unitDisk) : s4_wHeatSol hG hρ η x 0 = η x := by
    by_cases xi : x ∈ unitDisk
    · have v0 : ContinuousOn (s4_wHeatSol hG hρ η · 0) (closure unitDisk) := hc.comp
        (continuous_id.prodMk continuous_const).continuousOn fun _ h => ⟨h, le_refl (0 : ℝ)⟩
      have dc := v0.sub hη.continuous.continuousOn
      have cd i : s4_wCoeff hG hρ (fun z => s4_wHeatSol hG hρ η z 0 - η z) i = 0 := by
        have cv : s4_wCoeff hG hρ (s4_wHeatSol hG hρ η · 0) i = s4_wCoeff hG hρ η i := by
          simpa [s4_wHeatSol] using s4_cft hG hρ (.of_nonneg_of_le (fun _ => abs_nonneg _)
            (fun j => by
              have hl := s4_eigVal_pos hG hρ j
              rw [show s4_wCoeff hG hρ η j = (s4_eigVal hG hρ j)⁻¹ * s4_wCoeff hG hρ g1 j by
                rw [e1 j]; field_simp, abs_mul, abs_of_pos (inv_pos.2 hl)]
              nlinarith [sq_nonneg ((s4_eigVal hG hρ j)⁻¹ - |s4_wCoeff hG hρ g1 j|),
                sq_abs (s4_wCoeff hG hρ g1 j)]) ((s4_eigVal_inv_sq_summable hG hρ h0 hM).2.1.add
              (s4_wHeatSol_L2_parseval hG hρ (s4_l2c c1.continuous.continuousOn)).2.1)) i
        have j1 : IntegrableOn (fun y => ρ y * s4_wHeatSol hG hρ η y 0 * s4_eigMode hG hρ i y)
            unitDisk := s4_ic ((hρ.cont.mul v0).mul (rg i).1)
        have j2 : IntegrableOn (fun y => ρ y * η y * s4_eigMode hG hρ i y) unitDisk :=
          s4_ic ((hρ.cont.mul hη.continuous.continuousOn).mul (rg i).1)
        rw [s4_wCoeff, show (fun y => ρ y * (s4_wHeatSol hG hρ η y 0 - η y) *
          s4_eigMode hG hρ i y) = fun y => ρ y * s4_wHeatSol hG hρ η y 0 * s4_eigMode hG hρ i y -
            ρ y * η y * s4_eigMode hG hρ i y from funext fun _ => by ring,
          integral_sub j1 j2, ← s4_wCoeff, ← s4_wCoeff, cv, sub_self]
      have i0 : ∫ z in unitDisk, ρ z * (s4_wHeatSol hG hρ η z 0 - η z) ^ 2 = 0 :=
        (s4_wHeatSol_L2_parseval hG hρ (f₀ := fun z => s4_wHeatSol hG hρ η z 0 - η z)
          (s4_l2c dc)).2.2.1.symm.trans
          ((tsum_congr fun i => by rw [cd i, zero_pow two_ne_zero]).trans tsum_zero)
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 (s4_z0 (hρ.cont.mul (dc.pow 2))
        (fun z h => mul_nonneg (hM z h).1 (sq_nonneg _)) i0 xi)).resolve_left (rp x xi).ne'))
    · rw [bd x ⟨hx, by rwa [unitDisk, isOpen_ball.interior_eq]⟩ 0 le_rfl,
        image_eq_zero_of_notMem_tsupport fun h => xi (hsupp h)]
  obtain ⟨-, -, u2, up, -⟩ := s4_wHeatSol_spatial_pde hG hρ
    (s4_wHeatSol_L2_parseval hG hρ (s4_l2c hη.continuous.continuousOn)).1
  have pd z (hz : z ∈ unitDisk) s (hs : 0 < s) :=
    (⟨(u2 s hs z hz).contDiffAt (isOpen_ball.mem_nhds hz), up z hz s hs⟩ : ContDiffAt _ _ _ _ ∧ _)
  exact ⟨hc, a0, bd, fun nn x hx t ht => by
    have := s4_parabolic_max (u := fun z s => (-1) * s4_wHeatSol hG hρ η z s) (T := t + 1)
      (M₀ := 0) (by linarith) rp ((continuousOn_const.mul hc).mono
        (prod_mono_right Icc_subset_Ici_self))
      (fun z hz s hs => ⟨contDiffAt_const.mul (pd z hz s hs.1).1, _, (pd z hz s hs.1).2.const_mul _,
        by simp only [planarLaplacian, deriv_const_mul_field]; linarith⟩)
      (fun z h => by simpa [a0 z h] using nn z h) (fun z hz s hs => by simp [bd z hz s hs.1])
      x hx t ⟨ht, by linarith⟩
    linarith, fun D hD hB x hx t ht => s4_pmax2 (T := t + 1) (by linarith) hD rp
    (hc.mono (prod_mono_right Icc_subset_Ici_self)) (fun z hz s hs => pd z hz s hs.1)
    (fun z h => by simpa [a0 z h] using hB z h) (fun z hz s hs => bd z hz s hs.1)
    hx ⟨ht, by linarith⟩⟩
private theorem s4_wHeatKer_markov (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (hρ_inf : ContDiffOn ℝ (⊤ : ℕ∞) ρ unitDisk) :
    (∀ t : ℝ, 0 < t → ∀ x ∈ closure unitDisk, ∀ y ∈ closure unitDisk,
      0 ≤ s4_wHeatKer hG hρ t x y) ∧
    (∀ t : ℝ, 0 < t → ∀ x ∈ closure unitDisk,
      ∫ y in unitDisk, s4_wHeatKer hG hρ t x y * ρ y ≤ 1) ∧
    (∀ t : ℝ, 0 < t → ∀ y ∈ closure unitDisk,
      ∫ x in unitDisk, ρ x * s4_wHeatKer hG hρ t x y ≤ 1) := by
  open Metric in
  obtain ⟨m, _, _, hm, _, _, hb, _⟩ := hρ.bounds
  obtain ⟨-, ks, -, kr⟩ := s4_wHeatKer_properties hG hρ
  have nn t (ht : 0 < t) x (hx : x ∈ closure unitDisk) y (hy : y ∈ closure unitDisk) :
      0 ≤ s4_wHeatKer hG hρ t x y := by
    obtain ⟨zn, zm, zt⟩ := mem_closure_iff_seq_limit.1 hy
    refine ge_of_tendsto ((s4_cy hG hρ ht hx y hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ zt
        (.of_forall fun n => subset_closure (zm n)))) (.of_forall fun n => not_lt.1 fun lt => ?_)
    let w := zn n; have hw := zm n; replace lt : s4_wHeatKer hG hρ t x w < 0 := lt
    let c := s4_wHeatKer hG hρ t x w / 2; have cn : c < 0 := by dsimp only [c]; linarith
    obtain ⟨d0, p0, dp⟩ := Metric.eventually_nhds_iff.1 (((s4_cy hG hρ ht hx w
      (subset_closure hw)).continuousAt (mem_of_superset (isOpen_ball.mem_nhds hw) subset_closure)
      ).eventually (gt_mem_nhds (show s4_wHeatKer hG hρ t x w < c by dsimp only [c]; linarith)))
    let d := min (d0 / 2) ((1 - ‖w‖) / 2)
    have hd : 0 < d := lt_min (half_pos p0) (half_pos (sub_pos.2 (mem_ball_zero_iff.1 hw)))
    have bp := s4_bump_props w (half_pos hd) (half_lt_self hd)
    have fc := hρ.cont.mul bp.1.continuous.continuousOn
    have fn z (hz : z ∈ closure unitDisk) : 0 ≤ ρ z * s4_bump w (d / 2) d z :=
      mul_nonneg (hm.le.trans (hb z hz).1) (bp.2.1 z).1
    have sb : 0 ≤ ∫ z in unitDisk, s4_wHeatKer hG hρ t x z * (ρ z * s4_bump w (d / 2) d z) :=
      kr t ht x hx _ (s4_ic fc) ▸ (s4_wHeatSol_smooth_cpt hG hρ hρ_inf bp.1 (s4_bts (half_pos hd)
        (half_lt_self hd) (by
          linarith [min_le_right (d0 / 2) ((1 - ‖w‖) / 2), mem_ball_zero_iff.1 hw]))).2.2.2.1
        (fun z _ => (bp.2.1 z).1) x hx t ht.le
    have h0 : 0 ≤ c * ∫ z in unitDisk, ρ z * s4_bump w (d / 2) d z := sb.trans
      ((integral_mono_ae (s4_ic ((s4_cy hG hρ ht hx).mul fc)) ((s4_ic fc).const_mul c)
        (s4_ae.mono fun z hz => if h : dist z w < d then mul_le_mul_of_nonneg_right
          (dp (h.trans ((min_le_left _ _).trans_lt (half_lt_self p0)))).le (fn z hz)
        else by simp [bp.2.2.2 z (dist_eq_norm z w ▸ not_lt.1 h)])).trans_eq
        (integral_const_mul c _))
    have fw : ρ w * s4_bump w (d / 2) d w = 0 := s4_z0 fc fn
      (le_antisymm (nonpos_of_mul_nonneg_right h0 cn) (integral_nonneg_of_ae (s4_ae.mono fn))) hw
    rw [bp.2.2.1 w (by simp; positivity), mul_one] at fw
    exact (hm.trans_le (hb w (subset_closure hw)).1).ne' fw
  have s1 t (ht : 0 < t) x (hx : x ∈ closure unitDisk) :
      ∫ y in unitDisk, s4_wHeatKer hG hρ t x y * ρ y ≤ 1 := by
    let r (n : ℕ) : ℝ := 1 - ((n : ℝ) + 2)⁻¹; let R n := (1 + r n) / 2
    have hr n : 0 < r n ∧ r n < R n ∧ R n < 1 := by
      have : r n < 1 := sub_lt_self 1 (by positivity)
      exact ⟨sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith [n.cast_nonneg (α := ℝ)])),
        by dsimp [R]; linarith, by dsimp [R]; linarith⟩
    have bn n := s4_bump_props 0 (hr n).1 (hr n).2.1
    have hi := s4_ic ((s4_cy hG hρ ht hx).mul hρ.cont)
    refine le_of_tendsto (tendsto_integral_of_dominated_convergence
      (F := fun n y => s4_wHeatKer hG hρ t x y * (ρ y * s4_bump 0 (r n) (R n) y)) _
      (fun n => (hi.1.mul (bn n).1.continuous.aestronglyMeasurable).congr
        (.of_forall fun _ => mul_assoc _ _ _)) hi (fun n => s4_ae.mono fun y hy => by
          have w := mul_nonneg (nn t ht x hx y hy) (hm.le.trans (hb y hy).1)
          change ‖s4_wHeatKer hG hρ t x y * (ρ y * s4_bump 0 (r n) (R n) y)‖ ≤ _
          rw [← mul_assoc, Real.norm_of_nonneg (mul_nonneg w ((bn n).2.1 y).1)]
          exact mul_le_of_le_one_right w ((bn n).2.1 y).2) (s4_ud.mono fun y hy =>
        let ⟨N, hN⟩ := exists_nat_gt (1 - ‖y‖)⁻¹
        tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => by
          have : ((n : ℝ) + 2)⁻¹ < 1 - ‖y‖ := (inv_lt_comm₀ (by positivity)
            (sub_pos.2 (mem_ball_zero_iff.1 hy))).2
            (hN.trans_le (by exact_mod_cast hn.trans (n.le_add_right 2) : (N : ℝ) ≤ (n : ℝ) + 2))
          dsimp; rw [(bn n).2.2.1 y (by rw [sub_zero]; dsimp [r]; linarith), mul_one]⟩)))
      (.of_forall fun n => ?_)
    rw [← kr t ht x hx _ (s4_ic (hρ.cont.mul (bn n).1.continuous.continuousOn))]
    exact (abs_le.1 ((s4_wHeatSol_smooth_cpt hG hρ hρ_inf (bn n).1 (s4_bts (hr n).1 (hr n).2.1
      (by simpa using (hr n).2.2))).2.2.2.2 1 zero_le_one
      (fun z _ => (abs_of_nonneg ((bn n).2.1 z).1).trans_le ((bn n).2.1 z).2) x hx t ht.le)).2
  exact ⟨nn, s1, fun t ht y hy => (integral_congr_ae (s4_ae.mono fun x hx => by
    rw [ks t ht x hx y hy, mul_comm])).trans_le (s1 t ht y hy)⟩
private theorem s4_ki (hG : s4_GreenAPI) {ρ g : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : s4_WeightData ρ)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (ht : 0 < t) (hx : x ∈ closure unitDisk)
    (hg : IntegrableOn g unitDisk) :
    IntegrableOn (fun y => s4_wHeatKer hG hρ t x y * g y) unitDisk :=
  let ⟨_, b⟩ := s4_cpt.exists_bound_of_continuousOn (s4_cy hG hρ ht hx)
  (s4_im hg (s4_cy hG hρ ht hx) b).1.congr (.of_forall fun _ => mul_comm _ _)
private theorem s4_ub (hG : s4_GreenAPI) {ρ f : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : s4_WeightData ρ)
    (hi : ContDiffOn ℝ (⊤ : ℕ∞) ρ unitDisk) (hf : IntegrableOn (fun y => ρ y * f y) unitDisk)
    {t B : ℝ} (ht : 0 < t) (hB : 0 ≤ B) (fB : ∀ᵐ y ∂volume.restrict unitDisk, |f y| ≤ B)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure unitDisk) : |s4_wHeatSol hG hρ f x t| ≤ B := by
  obtain ⟨_, -, hM⟩ := s4_wM hρ; obtain ⟨kn, ky, -⟩ := s4_wHeatKer_markov hG hρ hi
  rw [(s4_wHeatKer_properties hG hρ).2.2.2 t ht x hx f hf]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (s4_ki hG hρ ht hx hf).abs
    ((s4_ic ((s4_cy hG hρ ht hx).mul hρ.cont)).const_mul B) (by
      filter_upwards [fB, s4_ae] with y a b; have w := mul_nonneg (kn t ht x hx y b) (hM y b).1
      dsimp; rw [abs_mul, abs_mul, abs_of_nonneg (kn t ht x hx y b), abs_of_nonneg (hM y b).1,
        ← mul_assoc, mul_comm B]; exact mul_le_mul_of_nonneg_left a w)).trans ?_)
  rw [integral_const_mul]; exact mul_le_of_le_one_right hB (ky t ht x hx)
private theorem s4_kf (hG : s4_GreenAPI) {ρ g h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (hi : ContDiffOn ℝ (⊤ : ℕ∞) ρ unitDisk) (hg : IntegrableOn g unitDisk)
    (gn : 0 ≤ᵐ[volume.restrict unitDisk] g) (hh : IntegrableOn (fun x => ρ x * h x) unitDisk)
    {t : ℝ} (ht : 0 < t)
    (hl : ∀ x ∈ unitDisk, h x ≤ ∫ y in unitDisk, s4_wHeatKer hG hρ t x y * g y) :
    ∫ x in unitDisk, ρ x * h x ≤ ∫ y in unitDisk, g y := by
  obtain ⟨_, -, hM⟩ := s4_wM hρ
  have kc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      ρ p.1 * s4_wHeatKer hG hρ t p.1 p.2) (closure unitDisk ×ˢ closure unitDisk) :=
    (hρ.cont.comp continuous_fst.continuousOn fun _ p => p.1).mul
      ((s4_wHeatKer_properties hG hρ).1.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ p => ⟨ht, p.1, p.2⟩)
  obtain ⟨C, hC⟩ := (s4_cpt.prod s4_cpt).exists_bound_of_continuousOn kc
  have sm : AEStronglyMeasurable (fun p : _ × _ => ρ p.1 * s4_wHeatKer hG hρ t p.1 p.2)
      ((volume.restrict unitDisk).prod (volume.restrict unitDisk)) := by
    rw [Measure.prod_restrict]; exact (kc.mono (Set.prod_mono subset_closure
      subset_closure)).aestronglyMeasurable (measurableSet_ball.prod measurableSet_ball)
  have hp : Integrable (fun p : _ × _ => ρ p.1 * s4_wHeatKer hG hρ t p.1 p.2 * g p.2) _ :=
    ((integrableOn_const measure_ball_lt_top.ne (C := C)).mul_prod hg).mono'
      (sm.mul hg.1.comp_snd) (by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae s4_ae,
          Measure.quasiMeasurePreserving_snd.ae (s4_ae.and gn)] with p a ⟨b, c⟩
        rw [norm_mul, Real.norm_of_nonneg c]; exact mul_le_mul_of_nonneg_right (hC p ⟨a, b⟩) c)
  refine (integral_mono_ae hh hp.integral_prod_left (s4_ud.mono fun x hx =>
    (mul_le_mul_of_nonneg_left (hl x hx) (hM x (subset_closure hx)).1).trans_eq
      (by simp_rw [← integral_const_mul, mul_assoc]))).trans ((integral_integral_swap hp).trans_le
    (integral_mono_ae hp.integral_prod_right hg ?_))
  filter_upwards [s4_ae, gn] with y hy gy; rw [integral_mul_const]
  exact mul_le_of_le_one_left gy ((s4_wHeatKer_markov hG hρ hi).2.2 t ht y hy)
private theorem s4_tr {ρ f : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : s4_WeightData ρ)
    (hf : IntegrableOn (fun y => ρ y * f y) unitDisk) {e : ℝ} (he : 0 < e) :
    ∃ g, MemLp g 2 (volume.restrict unitDisk) ∧ ∫ y in unitDisk, |ρ y * (f y - g y)| < e := by
  obtain ⟨m, _, _, hm, _, _, hb, _⟩ := hρ.bounds
  have fm : AEStronglyMeasurable f (volume.restrict unitDisk) :=
    ((s4_aem (hρ.cont.inv₀ fun y h => (hm.trans_le (hb y h).1).ne')).mul hf.1).congr
      (s4_ae.mono fun y h => inv_mul_cancel_left₀ (hm.trans_le (hb y h).1).ne' _)
  let cl (n : ℕ) y := max (-(n : ℝ)) (min n (f y))
  have sm n : AEStronglyMeasurable (cl n) _ :=
    aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf fm)
  have cb (n : ℕ) y : |cl n y| ≤ n ∧ |f y - cl n y| ≤ |f y| := by
    have := n.cast_nonneg (α := ℝ); have := le_abs_self (f y); have := neg_le_abs (f y)
    simp only [cl, max_def, min_def]; split_ifs <;>
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have lm := tendsto_integral_of_dominated_convergence (F := fun n y => |ρ y * (f y - cl n y)|)
    (f := fun _ => (0 : ℝ)) (fun y => |ρ y * f y|)
    (fun n => ((s4_aem hρ.cont).mul (fm.sub (sm n))).norm) hf.abs (fun n => s4_ae.mono fun y h => by
      have r0 := hm.le.trans (hb y h).1
      simp only [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg r0]
      exact mul_le_mul_of_nonneg_left (cb n y).2 r0) (.of_forall fun y =>
      let ⟨N, hN⟩ := exists_nat_gt |f y|
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n k => by
        obtain ⟨p, q⟩ := abs_le.1 (hN.le.trans (by exact_mod_cast k : (N : ℝ) ≤ n))
        simp [cl, min_eq_right q, max_eq_right p]⟩))
  rw [integral_zero] at lm; obtain ⟨N, hN⟩ := (lm.eventually (gt_mem_nhds he)).exists
  have : Fact (volume unitDisk < ⊤) := ⟨measure_ball_lt_top⟩
  exact ⟨cl N, .of_bound (sm N) N (.of_forall fun y => (Real.norm_eq_abs _).trans_le (cb N y).1),
    hN⟩
private theorem s4_wHeatSol_L1_le (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (hρ_inf : ContDiffOn ℝ (⊤ : ℕ∞) ρ unitDisk)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hv : IntegrableOn (fun y => ρ y * v y) unitDisk volume) {t : ℝ} (ht : 0 < t) :
    ∫ x in unitDisk, ρ x * |s4_wHeatSol hG hρ v x t| ≤ ∫ y in unitDisk, |ρ y * v y| := by
  have kr := (s4_wHeatKer_properties hG hρ).2.2.2
  have kn := (s4_wHeatKer_markov hG hρ hρ_inf).1
  exact s4_kf hG hρ hρ_inf hv.abs (.of_forall fun _ => abs_nonneg _)
    (h := fun x => |s4_wHeatSol hG hρ v x t|) (s4_ic (hρ.cont.mul (s4_uc hG hρ hv ht).abs)) ht
    fun x hx => kr t ht x (subset_closure hx) v hv ▸ abs_integral_le_integral_abs.trans
      (integral_congr_ae (s4_ae.mono fun y k => by
        rw [abs_mul, abs_of_nonneg (kn t ht x (subset_closure hx) y k)])).le

private theorem s4_L1_from_L2 {ρ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {M e : ℝ}
    (hρc : ContinuousOn ρ (closure unitDisk))
    (rM : ∀ z ∈ closure unitDisk, 0 ≤ ρ z ∧ ρ z ≤ M)
    (huc : ContinuousOn u (closure unitDisk))
    (hm2 : MemLp g 2 (volume.restrict unitDisk))
    (hgi : IntegrableOn (fun y => ρ y * g y) unitDisk volume)
    {a : ℝ} (ha : 0 < a) (hp2 : Real.pi * (a * M) < e / 6)
    (hl2 : ∫ x in unitDisk, ρ x * (u x - g x) ^ 2 < a * (e / 6)) :
    IntegrableOn (fun x => ρ x * |u x - g x|) unitDisk volume ∧
      ∫ x in unitDisk, ρ x * |u x - g x| < e / 3 := by
  have hri : IntegrableOn (fun x => ρ x * |u x - g x|) unitDisk volume :=
    ((s4_ic (hρc.mul huc)).sub hgi).abs.congr (s4_ae.mono fun x k => by
      dsimp only [Pi.sub_apply, Pi.mul_apply]; rw [← mul_sub, abs_mul, abs_of_nonneg (rM x k).1])
  have hi2 : IntegrableOn (fun x => ρ x * (u x - g x) ^ 2) unitDisk volume :=
    (s4_sm hρc rM ((s4_l2c huc).sub hm2)).1.integrable_sq.congr (s4_ae.mono fun x k => by
      dsimp only [Pi.sub_apply, Pi.pow_apply]; rw [mul_pow, Real.sq_sqrt (rM x k).1])
  have hic : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) => a * M) unitDisk volume :=
    integrableOn_const measure_ball_lt_top.ne
  refine ⟨hri, ?_⟩
  have hle : ∫ x in unitDisk, ρ x * |u x - g x| ≤
      ∫ x in unitDisk, (a⁻¹ * (ρ x * (u x - g x) ^ 2) + a * M) :=
    integral_mono_ae hri ((hi2.const_mul a⁻¹).add hic) (s4_ae.mono fun x k => by
      dsimp only [Pi.add_apply]
      set w : ℝ := u x - g x
      have q : a * |w| ≤ w ^ 2 + a ^ 2 := by nlinarith [sq_nonneg (|w| - a), sq_abs w]
      have b : |w| ≤ a⁻¹ * w ^ 2 + a := by
        have h1 := mul_le_mul_of_nonneg_left q (inv_nonneg.2 ha.le)
        rwa [inv_mul_cancel_left₀ ha.ne', mul_add, sq a, inv_mul_cancel_left₀ ha.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left b (rM x k).1
      have h3 := mul_le_mul_of_nonneg_left (rM x k).2 ha.le
      linarith [show ρ x * (a⁻¹ * w ^ 2 + a) = a⁻¹ * (ρ x * w ^ 2) + a * ρ x by ring])
  rw [integral_add (hi2.const_mul a⁻¹) hic, integral_const_mul, setIntegral_const, smul_eq_mul,
    s4_vol] at hle
  have hlt : a⁻¹ * ∫ x in unitDisk, ρ x * (u x - g x) ^ 2 < e / 6 :=
    (mul_lt_mul_of_pos_left hl2 (inv_pos.2 ha)).trans_eq (inv_mul_cancel_left₀ ha.ne' (e / 6))
  linarith

private theorem s4_L1_three_split {ρ u u1 u2 f₀ g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρc : ContinuousOn ρ (closure unitDisk))
    (r0 : ∀ z ∈ closure unitDisk, 0 ≤ ρ z)
    (huc : ContinuousOn u (closure unitDisk))
    (hu1c : ContinuousOn u1 (closure unitDisk))
    (hf₀ : IntegrableOn (fun y => ρ y * f₀ y) unitDisk volume)
    (hdi : IntegrableOn (fun y => ρ y * (f₀ y - g y)) unitDisk volume)
    (hri2 : IntegrableOn (fun x => ρ x * |u2 x - g x|) unitDisk volume)
    (had : ∀ x ∈ closure unitDisk, u x = u1 x + u2 x) :
    ∫ x in unitDisk, ρ x * |u x - f₀ x| ≤
      (∫ x in unitDisk, ρ x * |u1 x|) + (∫ x in unitDisk, ρ x * |u2 x - g x|) +
        (∫ x in unitDisk, |ρ x * (f₀ x - g x)|) := by
  have hri : IntegrableOn (fun x => ρ x * |u x - f₀ x|) unitDisk volume :=
    ((s4_ic (hρc.mul huc)).sub hf₀).abs.congr (s4_ae.mono fun x k => by
      dsimp only [Pi.sub_apply, Pi.mul_apply]; rw [← mul_sub, abs_mul, abs_of_nonneg (r0 x k)])
  have hia : IntegrableOn (fun x => ρ x * |u1 x|) unitDisk volume :=
    s4_ic (hρc.mul hu1c.abs)
  have htr :=
    integral_mono_ae hri ((hia.add hri2).add hdi.abs) (s4_ae.mono fun x k => by
      dsimp only [Pi.add_apply]
      rw [had x k, abs_mul, abs_of_nonneg (r0 x k)]
      have h3 : |u1 x + u2 x - f₀ x| ≤ |u1 x| + |u2 x - g x| + |f₀ x - g x| := by
        simpa only [show u1 x + (u2 x - g x) + (g x - f₀ x) = u1 x + u2 x - f₀ x by ring,
          abs_sub_comm (g x)] using abs_add_three (u1 x) (u2 x - g x) (g x - f₀ x)
      exact (mul_le_mul_of_nonneg_left h3 (r0 x k)).trans_eq (by ring))
  have hadd1 := integral_add (hia.add hri2) hdi.abs
  have hadd2 := integral_add hia hri2
  exact htr.trans_eq (hadd1.trans (congrArg (· + ∫ x in unitDisk, |ρ x * (f₀ x - g x)|) hadd2))

private theorem s4_wHeatSol_L1_init (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (hρ_inf : ContDiffOn ℝ (⊤ : ℕ∞) ρ unitDisk)
    {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₀ : IntegrableOn (fun y => ρ y * f₀ y) unitDisk volume) :
    Tendsto (fun t : ℝ => ∫ x in unitDisk, ρ x * |s4_wHeatSol hG hρ f₀ x t - f₀ x|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨m, M, _, hm, hM1, _, hb, _⟩ := hρ.bounds
  have M0 : 0 ≤ M := hm.le.trans hM1
  have rM z (h : z ∈ closure unitDisk) : 0 ≤ ρ z ∧ ρ z ≤ M := ⟨hm.le.trans (hb z h).1, (hb z h).2⟩
  have kr := (s4_wHeatKer_properties hG hρ).2.2.2
  refine Metric.tendsto_nhdsWithin_nhds.2 fun e he => ?_
  obtain ⟨g, m2, N3⟩ := s4_tr hρ hf₀ (div_pos he (by norm_num : (0 : ℝ) < 3))
  have ci := (s4_wHeatSol_L2_parseval hG hρ m2).1
  have di : IntegrableOn (fun y => ρ y * (f₀ y - g y)) unitDisk volume :=
    (hf₀.sub ci).congr (.of_forall fun y => by dsimp only [Pi.sub_apply]; ring)
  have hden : 0 < 6 * (M * Real.pi + 1) := by linarith [mul_nonneg M0 Real.pi_pos.le]
  let a : ℝ := e / (6 * (M * Real.pi + 1))
  have ha : 0 < a := div_pos he hden
  have hp2 : Real.pi * (a * M) < e / 6 := by
    dsimp only [a]
    rw [show Real.pi * (e / (6 * (M * Real.pi + 1)) * M) =
        e * (M * Real.pi) / (6 * (M * Real.pi + 1)) by ring,
      div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 6)]
    nlinarith [mul_nonneg M0 Real.pi_pos.le]
  obtain ⟨d, hd, dp⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    ((s4_wHeatSol_L2_init_tendsto hG hρ m2).eventually
      (gt_mem_nhds (mul_pos ha (div_pos he (by norm_num : (0 : ℝ) < 6))))))
  refine ⟨d, hd, fun {t} (ht : 0 < t) td => ?_⟩
  obtain ⟨hri2, hm1⟩ := s4_L1_from_L2 hρ.cont rM (s4_uc hG hρ ci ht) m2 ci ha hp2 (dp td ht)
  have htr := s4_L1_three_split hρ.cont (fun z hz => (rM z hz).1)
    (s4_uc hG hρ hf₀ ht) (s4_uc hG hρ di ht) hf₀ di hri2 fun x k => by
      rw [kr t ht x k f₀ hf₀, kr t ht x k _ di, kr t ht x k _ ci,
        ← integral_add (s4_ki hG hρ ht k di) (s4_ki hG hρ ht k ci)]
      exact setIntegral_congr_fun measurableSet_ball fun y _ => by ring
  have hnn : 0 ≤ ∫ x in unitDisk, ρ x * |s4_wHeatSol hG hρ f₀ x t - f₀ x| :=
    setIntegral_nonneg measurableSet_ball fun x hx =>
      mul_nonneg (rM x (subset_closure hx)).1 (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith [s4_wHeatSol_L1_le hG hρ hρ_inf di ht]

private theorem s4_wHeatSol_L1_wellposed (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (hρ_inf : ContDiffOn ℝ (⊤ : ℕ∞) ρ unitDisk)
    {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₀ : IntegrableOn (fun y => ρ y * f₀ y) unitDisk volume) :
    (∀ t : ℝ, 0 < t → ∫ x in unitDisk, ρ x * |s4_wHeatSol hG hρ f₀ x t| ≤
      ∫ y in unitDisk, |ρ y * f₀ y|) ∧
    Tendsto (fun t : ℝ => ∫ x in unitDisk, ρ x * |s4_wHeatSol hG hρ f₀ x t - f₀ x|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    ((∀ᵐ y ∂volume.restrict unitDisk, 0 ≤ f₀ y) →
      ∀ t : ℝ, 0 < t → ∀ x ∈ closure unitDisk, 0 ≤ s4_wHeatSol hG hρ f₀ x t) ∧
    (∀ t : ℝ, 0 < t → (∀ᵐ x ∂volume.restrict unitDisk, s4_wHeatSol hG hρ f₀ x t = 0) →
      ∀ᵐ y ∂volume.restrict unitDisk, f₀ y = 0) := by
  obtain ⟨m, _, _, hm, -, -, hb, _⟩ := hρ.bounds
  have r0 z (h : z ∈ closure unitDisk) : 0 ≤ ρ z := hm.le.trans (hb z h).1
  have kr := (s4_wHeatKer_properties hG hρ).2.2.2
  have kn := (s4_wHeatKer_markov hG hρ hρ_inf).1
  have ini := s4_wHeatSol_L1_init hG hρ hρ_inf hf₀
  refine ⟨fun _ ht => s4_wHeatSol_L1_le hG hρ hρ_inf hf₀ ht, ini,
    fun nn t ht x hx => kr t ht x hx f₀ hf₀ ▸ integral_nonneg_of_ae (by
      filter_upwards [nn, s4_ae] with y a b using
        mul_nonneg (kn t ht x hx y b) (mul_nonneg (r0 y b) a)),
    fun t ht hz => ?_⟩
  have c0 := s4_wHeatSol_backward_unique hG hρ hf₀ ht hz
  have i0 : ∫ x in unitDisk, |ρ x * f₀ x| = 0 := (integral_congr_ae (s4_ae.mono fun x k => by
    rw [abs_mul, abs_of_nonneg (r0 x k)])).trans
    (tendsto_nhds_unique tendsto_const_nhds (ini.congr fun _ =>
      setIntegral_congr_fun measurableSet_ball fun _ _ => by
        simp only [s4_wHeatSol, c0, mul_zero, zero_mul, tsum_zero, zero_sub, abs_neg]))
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => abs_nonneg _) hf₀.abs).1
    i0, s4_ae] with y a b using
    (mul_eq_zero.1 (abs_eq_zero.1 a)).resolve_left (hm.trans_le (hb y b).1).ne'
private theorem s4_wHeatSol_unique (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) (hρ_inf : ContDiffOn ℝ (⊤ : ℕ∞) ρ unitDisk)
    {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hf₀ : IntegrableOn (fun y => ρ y * f₀ y) unitDisk volume)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hwc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => w p.1 p.2)
      (closure unitDisk ×ˢ Set.Ioi 0))
    (hw2 : ∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun x => w x t) unitDisk)
    (hwpde : ∀ x ∈ unitDisk, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => w x s) ((ρ x)⁻¹ * planarLaplacian (fun y => w y t) x) t)
    (hwbd : ∀ ζ ∈ frontier unitDisk, ∀ t : ℝ, 0 < t → w ζ t = 0)
    (hw0 : Tendsto (fun t : ℝ => ∫ x in unitDisk, ρ x * |w x t - f₀ x|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∀ x ∈ closure unitDisk, ∀ t : ℝ, 0 < t → w x t = s4_wHeatSol hG hρ f₀ x t := by
  obtain ⟨m, _, _, hm, _, _, hb, _⟩ := hρ.bounds
  have rp z (h : z ∈ unitDisk) := hm.trans_le (hb z (subset_closure h)).1
  have r0 z (h : z ∈ closure unitDisk) := hm.le.trans (hb z h).1
  obtain ⟨uc, ub, u2, up, -⟩ := s4_wHeatSol_spatial_pde hG hρ hf₀
  obtain ⟨kc, -, -, kr⟩ := s4_wHeatKer_properties hG hρ
  let d x t := w x t - s4_wHeatSol hG hρ f₀ x t; have dc := hwc.sub uc
  have ds {s} (hs : 0 < s) : ContinuousOn (d · s) (closure unitDisk) :=
    dc.comp (continuous_id.prodMk continuous_const).continuousOn fun _ h => ⟨h, hs⟩
  have db z (hz : z ∈ frontier unitDisk) t (ht : 0 < t) : d z t = 0 := by
    simp [d, hwbd z hz t ht, ub t ht z hz]
  have sm {s T x} (hs : 0 < s) (sT : s < T) (hx : x ∈ closure unitDisk) :
      d x T = s4_wHeatSol hG hρ (d · s) x (T - s) := by
    have dt := sub_pos.2 sT; refine eq_of_abs_sub_nonpos (le_of_forall_pos_lt_add fun e he => ?_)
    obtain ⟨f, fc, fs, fa⟩ :=
      s4_approx0 (ds hs) (fun z h => db z h s hs) (by positivity : 0 < e / 3)
    obtain ⟨vc, v0, vb, -⟩ := s4_wHeatSol_smooth_cpt hG hρ hρ_inf fc fs
    have fi : IntegrableOn (fun y => ρ y * f y) unitDisk :=
      s4_ic (hρ.cont.mul fc.continuous.continuousOn)
    have di : IntegrableOn (fun y => ρ y * d y s) unitDisk := s4_ic (hρ.cont.mul (ds hs))
    obtain ⟨-, -, v2, vp, -⟩ := s4_wHeatSol_spatial_pde hG hρ fi
    have h1 : |d x T - s4_wHeatSol hG hρ f x (T - s)| ≤ e / 3 := by
      simpa only [add_sub_cancel] using s4_pmax2 (ρ := ρ)
        (u := fun z r => d z (s + r) - s4_wHeatSol hG hρ f z r) (B := e / 3) dt (by positivity) rp
        ((dc.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)).continuousOn
        fun _ h => ⟨h.1, add_pos_of_pos_of_nonneg hs h.2.1⟩).sub
        (vc.mono (Set.prod_mono_right Set.Icc_subset_Ici_self))) (fun z hz r hr => by
          have sp := add_pos hs hr.1; have nb := Metric.isOpen_ball.mem_nhds hz
          have q1 := (hw2 _ sp z hz).contDiffAt nb; have q2 := (u2 _ sp z hz).contDiffAt nb
          have p2 := (v2 r hr.1 z hz).contDiffAt nb; refine ⟨(q1.sub q2).sub p2, ?_⟩
          rw [s4_lap_sub (q1.sub q2) p2, show planarLaplacian (fun y => w y (s + r) -
            s4_wHeatSol hG hρ f₀ y (s + r)) z = _ from s4_lap_sub q1 q2, mul_sub, mul_sub]
          exact ((HasDerivAt.comp (h₂ := d z) r ((hwpde z hz _ sp).sub (up z hz _ sp))
            ((hasDerivAt_id r).const_add s)).congr_deriv (mul_one _)).sub (vp z hz r hr.1))
        (fun z h => by simpa [v0 z h, abs_sub_comm] using fa z h)
        (fun z hz r hr => by simp [db z hz _ (add_pos_of_pos_of_nonneg hs hr.1), vb z hz r hr.1])
        hx ⟨dt.le, le_rfl⟩
    have sb : IntegrableOn (fun y => ρ y * (f y - d y s)) unitDisk :=
      s4_ic (hρ.cont.mul (fc.continuous.continuousOn.sub (ds hs)))
    have h2 : |s4_wHeatSol hG hρ f x (T - s) - s4_wHeatSol hG hρ (d · s) x (T - s)| ≤ e / 3 := by
      rw [kr _ dt x hx f fi, kr _ dt x hx _ di, ← integral_sub (s4_ki hG hρ dt hx fi)
        (s4_ki hG hρ dt hx di), ← show s4_wHeatSol hG hρ (fun y => f y - d y s) x (T - s) = _ from
        (kr _ dt x hx _ sb).trans (integral_congr_ae (.of_forall fun _ => by dsimp; ring))]
      exact s4_ub hG hρ hρ_inf sb dt (by positivity) (s4_ae.mono fa) hx
    linarith [abs_sub_le (d x T) (s4_wHeatSol hG hρ f x (T - s))
      (s4_wHeatSol hG hρ (d · s) x (T - s))]
  intro x hx T hT
  refine sub_eq_zero.1 (eq_of_abs_sub_nonpos (le_of_forall_pos_lt_add fun e he => ?_))
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod s4_cpt).exists_bound_of_continuousOn
    (f := fun q : ℝ × _ => s4_wHeatKer hG hρ q.1 x q.2)
    (kc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      fun _ h => ⟨(half_pos hT).trans_le h.1.1, hx, h.2⟩)
  have K0 : 0 ≤ K := (norm_nonneg _).trans
    (hK (T, 0) ⟨⟨(half_lt_self hT).le, le_rfl⟩, subset_closure (Metric.mem_ball_self one_pos)⟩)
  have tl : Tendsto (fun s => K * ((∫ y in unitDisk, ρ y * |w y s - f₀ y|) +
      ∫ y in unitDisk, ρ y * |s4_wHeatSol hG hρ f₀ y s - f₀ y|)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hw0.add (s4_wHeatSol_L1_wellposed hG hρ hρ_inf hf₀).2.1).const_mul K
  obtain ⟨s, lt, sT⟩ := ((tl.eventually (gt_mem_nhds he)).and (Ioo_mem_nhdsGT (half_pos hT))).exists
  have ri {v : _ → ℝ → ℝ} (hv : ContinuousOn (fun p : _ × ℝ => v p.1 p.2)
      (closure unitDisk ×ˢ Set.Ioi 0)) : IntegrableOn (fun y => ρ y * |v y s - f₀ y|) unitDisk :=
    ((s4_ic (hρ.cont.mul (hv.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ h => ⟨h, sT.1⟩))).sub hf₀).abs.congr (s4_ae.mono fun y k => by
        dsimp; rw [← mul_sub, abs_mul, abs_of_nonneg (r0 y k)])
  have dt : 0 < T - s := by linarith [sT.2, half_lt_self hT]
  have di := s4_ic (hρ.cont.mul (ds sT.1))
  rw [sub_zero, zero_add, show w x T - _ = d x T from rfl, sm sT.1 (sub_pos.1 dt) hx,
    kr _ dt x hx _ di]
  refine (abs_integral_le_integral_abs.trans ((integral_congr_ae (.of_forall fun _ => by
    dsimp; rw [mul_comm])).trans_le (s4_im di (s4_cy hG hρ dt hx) fun y k =>
      hK (T - s, y) ⟨⟨by linarith [sT.2], by linarith [sT.1]⟩, k⟩).2)).trans_lt
    ((mul_le_mul_of_nonneg_left ?_ K0).trans_lt lt)
  rw [← integral_add (ri hwc) (ri uc)]
  exact integral_mono_ae di.abs ((ri hwc).add (ri uc)) (s4_ae.mono fun y k => by
    dsimp [d]; rw [abs_mul, abs_of_nonneg (r0 y k), ← mul_add]
    exact mul_le_mul_of_nonneg_left ((abs_sub_le _ (f₀ y) _).trans_eq
      (by rw [abs_sub_comm (f₀ y)])) (r0 y k))
end
section
open MeasureTheory Filter Topology
private theorem s5_z0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitDisk := by simp [unitDisk]
private theorem s5_kcl : IsCompact (closure unitDisk) :=
  closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero ▸ isCompact_closedBall 0 1
private theorem s5_dlt : volume unitDisk < ⊤ := s1_volume_unitDisk ▸ ENNReal.ofReal_lt_top
private theorem s5_icl {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f (closure unitDisk)) :
    IntegrableOn f unitDisk volume :=
  (ContinuousOn.integrableOn_compact s5_kcl hf).mono_set subset_closure
private theorem s5_mcl {f : EuclideanSpace ℝ (Fin 2) → ℝ} (q : ENNReal)
    (hf : ContinuousOn f (closure unitDisk)) : MemLp f q (volume.restrict unitDisk) := by
  have : Fact (volume unitDisk < ⊤) := ⟨s5_dlt⟩
  obtain ⟨xm, -, hxm⟩ := s5_kcl.exists_isMaxOn ⟨0, subset_closure s5_z0⟩
    hf.norm
  exact MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable measurableSet_ball) ‖f xm‖
    (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact hxm (subset_closure hx))
private theorem s5_lap_congr {u v : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (h : u =ᶠ[𝓝 x] v) : planarLaplacian u x = planarLaplacian v x := by
  have hc : ∀ e : EuclideanSpace ℝ (Fin 2),
      deriv (fun s : ℝ => deriv (fun r : ℝ => u (x + r • e)) s) 0 =
        deriv (fun s : ℝ => deriv (fun r : ℝ => v (x + r • e)) s) 0 := fun e => by
    obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1 h
    by_cases he : e = 0
    · simp [he]
    · have hr : 0 < δ / (2 * ‖e‖) := div_pos hδ (mul_pos two_pos (norm_pos_iff.2 he))
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with s hs
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Metric.ball_mem_nhds s hr] with r hr'
      refine hδp (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hs' : |s| < δ / (2 * ‖e‖) := by simpa [Real.dist_eq] using hs
        have hr'' : |r - s| < δ / (2 * ‖e‖) := by simpa [Real.dist_eq] using hr'
        have : |r| < δ / ‖e‖ := by
          have := abs_add_le (r - s) s; rw [sub_add_cancel] at this
          linarith [show δ / (2 * ‖e‖) + δ / (2 * ‖e‖) = δ / ‖e‖ by ring]
        exact (lt_div_iff₀ (norm_pos_iff.2 he)).1 this)
  simp only [planarLaplacian, hc]
private theorem s5_eq0_of_ae {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f (closure Ω))
    (hae : ∀ᵐ x ∂volume.restrict Ω, f x = 0) : ∀ x ∈ closure Ω, f x = 0 := by
  have hin : ∀ x ∈ Ω, f x = 0 := fun x hx => by
    by_contra hne
    have hca := ((hf.norm x (subset_closure hx)).continuousAt
      (Filter.mem_of_superset (hΩ.mem_nhds hx) subset_closure)).eventually
      (lt_mem_nhds (norm_pos_iff.2 hne))
    obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1 hca
    obtain ⟨δ', hδ', hsub⟩ := Metric.isOpen_iff.1 hΩ x hx
    have hr : 0 < min δ δ' := lt_min hδ hδ'
    have hn : (volume.restrict Ω) (Metric.ball x (min δ δ')) = 0 :=
      measure_mono_null (fun z hz (h0 : f z = 0) =>
        (hδp ((Metric.mem_ball.1 hz).trans_le (min_le_left _ _))).ne' (by simp [h0])) hae
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_eq_self_of_subset_left
      ((Metric.ball_subset_ball (min_le_right _ _)).trans hsub)] at hn
    exact (Metric.measure_ball_pos volume x hr).ne' hn
  intro x hx
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 hx
  exact tendsto_nhds_unique ((hf x hx).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hl
      (Eventually.of_forall fun n => subset_closure (hu n))))
    (by simpa only [Function.comp_def, hin _ (hu _)] using tendsto_const_nhds)
private theorem s5_G : s4_GreenAPI where
  nonneg := s2_green_nonneg
  symm := s2_green_symm
  slice_meas _ := (s2_green_measurable.comp (continuous_const.prodMk
    continuous_id).measurable).aestronglyMeasurable
  sq_int := s2_green_sq_integrable
  sq_le := s2_green_sq_integral_le
  pot_cont _ hH := s2_greenPot_cont_of_memLp hH
  pot_equi := s2_greenPot_equicont
  pot_c1 H B hHm hB0 hHb := by
    obtain ⟨-, hVb, hdf, hc1, hbd⟩ := s2_greenPot_c1_of_bdd hHm hB0 hHb
    exact ⟨hc1, fun x hx => (hdf x hx).fderiv.symm ▸ hVb x (subset_closure hx), hbd⟩
  pot_c2 := ⟨1000, by norm_num, fun H hHc hH1 => by
    obtain ⟨hc2, hp, hb⟩ := s2_greenPot_c2_poisson hHc hH1
    exact ⟨hc2, hp, fun x₀ r B B₁ hr hr4 hcb _ _ => hb x₀ r B B₁ hr hr4 hcb⟩⟩
  pot_symm _ _ h1 h2 := (s2_greenPot_fubini h1 h2).2
  pot_nonneg _ := s2_greenPot_inner_nonneg
  pot_inj _ := s2_greenPot_injective
  green_ball _ _ _ hr hr1 hu hv := s2_green_second_ball hr Metric.isOpen_ball
    (fun _ hx => Metric.mem_ball.2 ((Metric.mem_closedBall.1 hx).trans_lt hr1)) hu hv
  green_disk _ _ _ huc hvc hu2 hv2 hu0 hv0 hb := (s2_green_second_disk huc hvc hu2 hv2 hu0 hv0
    (fun x hx => (hb x hx).1) (fun x hx => (hb x hx).2.1)
    (fun x hx => (hb x hx).2.2.1) (fun x hx => (hb x hx).2.2.2)).1
  green_repr _ _ hφc hφ2 hφ0 hΔc hΔ1 _ x hx :=
    s2_green_repr_c1 hφc hφ2 hφ0 hΔc hΔ1 x (subset_closure hx)
private theorem s5_wt {D : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg : IsSmoothConformalMap g D) : s4_WeightData (conformalDensity g) := by
  obtain ⟨m, M, hm, hmM, hmb⟩ := s1_density_bounds hg
  obtain ⟨K, hKc, hKd⟩ := s1_density_fderiv_cont hg
  obtain ⟨x₀, -, hx₀⟩ := s5_kcl.exists_isMaxOn
    ⟨0, subset_closure s5_z0⟩ hKc.norm
  exact ⟨s1_continuousOn_density hg,
    (s1_contDiff_top_density hg).of_le (WithTop.coe_le_coe.2 le_top),
    m, M, ‖K x₀‖, hm, hmM, norm_nonneg _, hmb, fun x hx => by
      rw [(hKd x (subset_closure hx)).fderiv]; exact hx₀ (subset_closure hx)⟩
private theorem s5_wt1 : s4_WeightData (fun _ => (1 : ℝ)) :=
  ⟨continuousOn_const, contDiffOn_const, 1, 1, 0, one_pos, le_rfl, le_rfl,
    fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ _ => by simp⟩
private noncomputable def s5_inv (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  Function.invFunOn g (closure unitDisk)
private noncomputable def s5_domSol (D : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hg : IsSmoothConformalMap g D) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  s4_wHeatSol s5_G (s5_wt hg) (f ∘ g) (s5_inv g y) t
private noncomputable def s5_diskKer (t : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  s4_wHeatKer s5_G s5_wt1 t x y
private noncomputable def s5_diskSol (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  s4_wHeatSol s5_G s5_wt1 h x t
private theorem s5_inv_in {D : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : IsSmoothConformalMap g D)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ D) : s5_inv g y ∈ unitDisk ∧ g (s5_inv g y) = y := by
  obtain ⟨-, -, -, -, hd, he, -⟩ := s1_mapsTo_inv hg
  simpa only [s5_inv, he y hy] using hd y hy
private theorem s5_inv_fr {D : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : IsSmoothConformalMap g D)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ frontier D) : s5_inv g y ∈ frontier unitDisk := by
  obtain ⟨x, hx, rfl⟩ := (s1_frontier_eq hg ▸ hy : y ∈ g '' frontier unitDisk)
  simpa only [s5_inv, (s1_mapsTo_inv hg).2.1 x hx.1] using hx
private theorem s5_lap_inv {D : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : IsSmoothConformalMap g D)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : ContDiffOn ℝ 2 w unitDisk)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ D) :
    planarLaplacian (fun z => w (s5_inv g z)) y =
      (conformalDensity g (s5_inv g y))⁻¹ * planarLaplacian w (s5_inv g y) := by
  obtain ⟨-, hlg, -, -, hinvD, heq, hc2i⟩ := s1_mapsTo_inv hg
  have hc2 : ContDiffOn ℝ 2 (fun z => w (s5_inv g z)) D :=
    (hw.comp hc2i fun z hz => (hinvD z hz).1).congr fun z hz => congrArg w (heq z hz)
  obtain ⟨hx, hgy⟩ := s5_inv_in hg hy
  have h1 := s1_laplacian_comp hg hc2 hx
  rw [s5_lap_congr (show ((fun z => w (s5_inv g z)) ∘ g) =ᶠ[𝓝 (s5_inv g y)] w by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
    exact congrArg w (hlg z (subset_closure hz))), hgy] at h1
  rw [h1, inv_mul_cancel_left₀ (s1_density_pos hg (subset_closure hx)).ne']
private theorem s5_domSol_isSol {D : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : IsSmoothConformalMap g D)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IntegrableOn f D volume) :
    IsDirichletHeatSolution D f (s5_domSol D g hg f) := by
  obtain ⟨hcinv, hlg, hcl, -, hinvD, heq, hc2i⟩ := s1_mapsTo_inv hg
  have hρf := (s1_integrableOn_iff hg f).1 hf
  obtain ⟨huc, hub, huc2, hup, -⟩ := s4_wHeatSol_spatial_pde s5_G (s5_wt hg) hρf
  refine ⟨huc.comp (hcinv.prodMap continuousOn_id) fun p hp => ⟨(hcl p.1 hp.1).1, hp.2⟩,
    fun t ht => ((huc2 t ht).comp hc2i fun z hz => (hinvD z hz).1).congr
      fun z hz => congrArg (fun x => s4_wHeatSol s5_G (s5_wt hg) (f ∘ g) x t) (heq z hz),
    fun y hy t ht => ?_, fun y hy t ht => hub t ht _ (s5_inv_fr hg hy),
    ((s4_wHeatSol_L1_wellposed s5_G (s5_wt hg) (s1_contDiff_top_density hg) hρf).2.1).congr
      fun t => by
        rw [s1_integral_domain hg (fun y => |s5_domSol D g hg f y t - f y|)]
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        dsimp only [s5_domSol, s5_inv]; rw [hlg x (subset_closure hx)]; rfl⟩
  have hd := (hup _ (s5_inv_in hg hy).1 t ht).congr_deriv (s5_lap_inv hg (huc2 t ht) hy).symm
  exact ⟨hd.differentiableAt, hd⟩
private theorem s5_diskSol_isSol {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IntegrableOn h unitDisk volume) : IsDirichletHeatSolution unitDisk h (s5_diskSol h) := by
  have hi : IntegrableOn (fun x => (1 : ℝ) * h x) unitDisk volume := by
    simpa only [one_mul] using hh
  obtain ⟨huc, hub, huc2, hup, -⟩ := s4_wHeatSol_spatial_pde s5_G s5_wt1 hi
  refine ⟨huc, huc2, fun x hx t ht => ?_, fun ζ hζ t ht => hub t ht ζ hζ, by
    simpa only [one_mul, s5_diskSol] using
      (s4_wHeatSol_L1_wellposed s5_G s5_wt1 contDiffOn_const hi).2.1⟩
  have hd := (hup x hx t ht).congr_deriv (by rw [inv_one, one_mul])
  exact ⟨hd.differentiableAt, hd⟩
private theorem s5_diskSol_ker {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IntegrableOn h unitDisk volume) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure unitDisk) :
    s5_diskSol h x t = ∫ y in unitDisk, s5_diskKer t x y * h y := by
  simpa only [s5_diskSol, s5_diskKer, one_mul] using
    (s4_wHeatKer_properties s5_G s5_wt1).2.2.2 t ht x hx h (by simpa only [one_mul] using hh)
private theorem s5_eigMode_inner {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : s4_WeightData ρ)
    (i j : s4_EigIdx s5_G hρ) :
    s4_wCoeff s5_G hρ (s4_eigMode s5_G hρ i) j =
      inner ℝ (s4_eigBasis s5_G hρ i) (s4_eigBasis s5_G hρ j) := by
  obtain ⟨m, _, _, hm, _, _, hb, _⟩ := hρ.bounds
  rw [MeasureTheory.L2.inner_def]; dsimp only [s4_wCoeff]; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, s4_eigMode_ae s5_G hρ i,
    s4_eigMode_ae s5_G hρ j] with z hz hi hj
  simp only [RCLike.inner_apply, conj_trivial]
  calc ρ z * s4_eigMode s5_G hρ i z * s4_eigMode s5_G hρ j z
      = (Real.sqrt (ρ z) * Real.sqrt (ρ z)) *
          s4_eigMode s5_G hρ i z * s4_eigMode s5_G hρ j z := by
        rw [Real.mul_self_sqrt (hm.le.trans (hb z (subset_closure hz)).1)]
    _ = (Real.sqrt (ρ z) * s4_eigMode s5_G hρ j z) *
          (Real.sqrt (ρ z) * s4_eigMode s5_G hρ i z) := by ring
    _ = _ := by rw [hi, hj]
private theorem s5_eigMode_sol {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : s4_WeightData ρ)
    (i : s4_EigIdx s5_G hρ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    s4_wHeatSol s5_G hρ (s4_eigMode s5_G hρ i) x t =
      Real.exp (-t * s4_eigVal s5_G hρ i) * s4_eigMode s5_G hρ i x := by
  dsimp only [s4_wHeatSol]
  rw [tsum_eq_single i fun j hji => by
      rw [s5_eigMode_inner hρ i j, (s4_eigBasis s5_G hρ).orthonormal.2 hji.symm, mul_zero,
        zero_mul],
    s5_eigMode_inner hρ i i, real_inner_self_eq_norm_sq, (s4_eigBasis s5_G hρ).orthonormal.1 i,
    one_pow, mul_one]
private theorem s5_exp_mode_sol {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : s4_WeightData ρ)
    (hρi : ContDiffOn ℝ (⊤ : ℕ∞) ρ unitDisk) {μ : ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφc : ContinuousOn φ (closure unitDisk)) (hφ2 : ContDiffOn ℝ 2 φ unitDisk)
    (hφ0 : ∀ ζ ∈ frontier unitDisk, φ ζ = 0)
    (hpde : ∀ x ∈ unitDisk, -planarLaplacian φ x = μ * ρ x * φ x) :
    ∀ x ∈ closure unitDisk, ∀ t : ℝ, 0 < t →
      Real.exp (-t * μ) * φ x = s4_wHeatSol s5_G hρ φ x t := by
  obtain ⟨m, _, _, hm, _, _, hb, _⟩ := hρ.bounds
  refine s4_wHeatSol_unique s5_G hρ hρi (s5_icl (hρ.cont.mul hφc))
    (((Real.continuous_exp.comp (continuous_snd.neg.mul continuous_const)).continuousOn).mul
      (hφc.comp continuous_fst.continuousOn fun _ h => h.1))
    (fun _ _ => contDiffOn_const.mul hφ2)
    (fun x hx t _ => ?_) (fun ζ hζ _ _ => by rw [hφ0 ζ hζ, mul_zero]) ?_
  · have hρne : ρ x ≠ 0 := (lt_of_lt_of_le hm (hb x (subset_closure hx)).1).ne'
    have hlp : (ρ x)⁻¹ * planarLaplacian (fun z => Real.exp (-t * μ) * φ z) x =
        -μ * Real.exp (-t * μ) * φ x := by
      simp only [planarLaplacian, deriv_const_mul_field]
      have := neg_eq_iff_eq_neg.1 (hpde x hx)
      dsimp only [planarLaplacian] at this; rw [← mul_add, this]; field_simp
    rw [hlp]
    have h1 : HasDerivAt (fun s : ℝ => -s * μ) (-μ) t := by
      simpa using (hasDerivAt_id t).neg.mul_const μ
    exact ((HasDerivAt.comp (h₂ := Real.exp) t (Real.hasDerivAt_exp (-t * μ)) h1).mul_const
      (φ x)).congr_deriv (by ring)
  · have hc : Continuous fun t : ℝ =>
        |Real.exp (-t * μ) - 1| * ∫ x in unitDisk, ρ x * |φ x| :=
      ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).sub
        continuous_const).abs.mul continuous_const
    have h0 : Tendsto (fun t : ℝ => |Real.exp (-t * μ) - 1| * ∫ x in unitDisk, ρ x * |φ x|)
        (𝓝 0) (𝓝 0) := by simpa using hc.tendsto 0
    refine (h0.mono_left nhdsWithin_le_nhds).congr fun t => ?_
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    rw [show Real.exp (-t * μ) * φ x - φ x = (Real.exp (-t * μ) - 1) * φ x by ring, abs_mul]; ring
end
section
open MeasureTheory Filter Topology
private theorem s5_radial_fderiv_of_hopf {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hφc : ContinuousOn φ (closure unitDisk)) (hφ0 : ∀ ζ ∈ frontier unitDisk, φ ζ = 0)
    (hLc : ContinuousOn L (closure unitDisk)) (hLd : ∀ x ∈ unitDisk, HasFDerivAt φ (L x) x)
    {ζ : EuclideanSpace ℝ (Fin 2)} (hζ : ζ ∈ frontier unitDisk)
    (hhopf : ∀ d : ℝ, Tendsto (fun r : ℝ => (φ (r • ζ) - 0) / (r - 1)) (𝓝[<] 1) (𝓝 d) → d < 0) :
    L ζ ζ < 0 ∧ ∀ v : EuclideanSpace ℝ (Fin 2), L ζ v = L ζ ζ * inner ℝ ζ v := by
  have hζ1 : ‖ζ‖ = 1 := by
    simpa [unitDisk, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] using hζ
  have hneg : L ζ ζ < 0 := hhopf (L ζ ζ) (Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => by
    obtain ⟨η, hη, hηp⟩ := Metric.tendsto_nhdsWithin_nhds.1
      ((((ContinuousLinearMap.apply ℝ ℝ ζ).continuous.comp_continuousOn hLc) ζ hζ.1).tendsto) ε hε
    refine ⟨min η 1, lt_min hη one_pos, fun r hr hdist => ?_⟩
    have hr1 : r < 1 := hr
    have hlt : 1 - r < min η 1 := by
      simpa [Real.dist_eq, abs_of_neg (sub_neg.2 hr1)] using hdist
    have hr0 : 0 < r := by have h1 : min η 1 ≤ 1 := min_le_right η 1; linarith
    have hgc : ContinuousOn (fun u : ℝ => φ (u • ζ)) (Set.Icc r 1) := hφc.comp
      (continuous_id.smul (continuous_const (y := ζ))).continuousOn fun u hu => by
        rw [unitDisk, closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
          Metric.mem_closedBall, dist_zero_right, norm_smul, hζ1, mul_one, Real.norm_eq_abs,
          abs_of_pos (lt_of_lt_of_le hr0 hu.1)]; exact hu.2
    obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => φ (u • ζ))
      (fun u => L (u • ζ) ζ) hr1 hgc fun u hu => by
        have hin : u • ζ ∈ unitDisk := by
          rw [unitDisk, Metric.mem_ball, dist_zero_right, norm_smul, hζ1, mul_one,
            Real.norm_eq_abs, abs_of_pos (hr0.trans hu.1)]; exact hu.2
        exact (hLd _ hin).comp_hasDerivAt u (by simpa using (hasDerivAt_id u).smul_const ζ)
    have hcm : c • ζ ∈ closure unitDisk := by
      rw [unitDisk, closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
        Metric.mem_closedBall, dist_zero_right, norm_smul, hζ1, mul_one, Real.norm_eq_abs,
        abs_of_pos (hr0.trans hc.1)]; exact hc.2.le
    have hcd : dist (c • ζ) ζ < η := by
      rw [dist_eq_norm, show c • ζ - ζ = (c - 1) • ζ by module, norm_smul, hζ1, mul_one,
        Real.norm_eq_abs, abs_of_neg (sub_neg.2 hc.2)]
      linarith [hc.1, hlt.trans_le (min_le_left η 1)]
    have hslope : (φ (r • ζ) - 0) / (r - 1) = L (c • ζ) ζ := by
      rw [hmvt, one_smul, hφ0 ζ hζ]
      have h1 : 1 - r ≠ 0 := sub_ne_zero.2 hr1.ne'
      have h2 : r - 1 ≠ 0 := sub_ne_zero.2 hr1.ne
      field_simp; ring
    rw [hslope]; exact hηp hcm hcd)
  refine ⟨hneg, fun v => ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let τ : EuclideanSpace ℝ (Fin 2) := (-ζ 1) • e₀ + (ζ 0) • e₁
  have hζsq : ζ 0 ^ 2 + ζ 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hζ1
    rwa [one_pow, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at this
  have hτ0 : L ζ τ = 0 := by
    by_contra hne
    have hε : 0 < |L ζ τ| / 2 := half_pos (abs_pos.2 hne)
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ => Real.cos θ • ζ + Real.sin θ • τ
    let γ' : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ => (-Real.sin θ) • ζ + Real.cos θ • τ
    have hγ1 : ∀ θ : ℝ, ‖γ θ‖ = 1 := fun θ => by
      have : ‖γ θ‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Fin.sum_univ_two]
        simp only [γ, τ, e₀, e₁, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
          smul_eq_mul, Real.norm_eq_abs, sq_abs, Fin.isValue, one_ne_zero, ↓reduceIte,
          zero_ne_one, mul_one, mul_zero, add_zero, zero_add]
        nlinarith [Real.cos_sq_add_sin_sq θ, hζsq]
      nlinarith [norm_nonneg (γ θ)]
    have hF : ContinuousOn (fun p : ℝ × ℝ => L (p.1 • γ p.2) (p.1 • γ' p.2))
        (Set.Icc 0 1 ×ˢ Set.Icc (-1) 1) := by
      have h1 : Continuous (fun p : ℝ × ℝ => p.1 • γ p.2) :=
        continuous_fst.smul ((Real.continuous_cos.comp continuous_snd).smul continuous_const |>.add
          ((Real.continuous_sin.comp continuous_snd).smul continuous_const))
      have h2 : Continuous (fun p : ℝ × ℝ => p.1 • γ' p.2) :=
        continuous_fst.smul ((Real.continuous_sin.neg.comp continuous_snd).smul
          continuous_const |>.add ((Real.continuous_cos.comp continuous_snd).smul continuous_const))
      exact isBoundedBilinearMap_apply.continuous.comp_continuousOn
        ((hLc.comp h1.continuousOn fun p hp => by
          rw [unitDisk, closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
            Metric.mem_closedBall, dist_zero_right, norm_smul, hγ1, mul_one, Real.norm_eq_abs,
            abs_of_nonneg hp.1.1]
          exact hp.1.2).prodMk h2.continuousOn)
    have hF0 : L ((1 : ℝ) • γ 0) ((1 : ℝ) • γ' 0) = L ζ τ := by simp [γ, γ']
    obtain ⟨δ, hδ, hδp⟩ := Metric.tendsto_nhdsWithin_nhds.1
      ((hF (1, 0) ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩).tendsto) _ hε
    let θ₀ : ℝ := min (1 / 2) (δ / 2)
    have hθ₀ : 0 < θ₀ := lt_min (by norm_num) (half_pos hδ)
    have hre : ∀ r ∈ Set.Ioo (max (1 / 2) (1 - δ / 2)) 1,
        |L ζ τ| / 2 * θ₀ ≤ |φ (r • γ θ₀) - φ (r • γ 0)| := fun r hr => by
      have h1 : r < 1 := hr.2
      have hrp : 0 < r := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hr.1.le)
      let h : ℝ → ℝ := fun θ => φ (r • γ θ)
      have hγrc : Continuous (fun θ : ℝ => r • γ θ) := by dsimp only [γ]; fun_prop
      have hhc : ContinuousOn h (Set.Icc 0 θ₀) := hφc.comp
        hγrc.continuousOn fun θ _ =>
          subset_closure (by
            rw [unitDisk, Metric.mem_ball, dist_zero_right, norm_smul, hγ1, mul_one,
              Real.norm_eq_abs, abs_of_pos hrp]; exact h1)
      have hhd : ∀ θ ∈ Set.Ioo 0 θ₀, HasDerivAt h (L (r • γ θ) (r • γ' θ)) θ := fun θ _ => by
        have hin : r • γ θ ∈ unitDisk := by
          rw [unitDisk, Metric.mem_ball, dist_zero_right, norm_smul, hγ1, mul_one,
            Real.norm_eq_abs, abs_of_pos hrp]; exact h1
        have ha : HasDerivAt (fun u => r • γ u) (r • γ' θ) θ :=
          (((Real.hasDerivAt_cos θ).smul_const ζ).add
            ((Real.hasDerivAt_sin θ).smul_const τ)).const_smul r
        exact (hLd _ hin).comp_hasDerivAt θ ha
      obtain ⟨θ, hθ, hmvt⟩ := exists_hasDerivAt_eq_slope h _ hθ₀ hhc hhd
      have hcl : |L (r • γ θ) (r • γ' θ) - L ζ τ| < |L ζ τ| / 2 := by
        have hrt : (r, θ) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 :=
          ⟨⟨hrp.le, h1.le⟩, by linarith [hθ.1],
            hθ.2.le.trans ((min_le_left _ _).trans (by norm_num))⟩
        have hds : dist (r, θ) (1, 0) < δ := by
          rw [Prod.dist_eq]
          refine max_lt ?_ ?_
          · rw [Real.dist_eq, abs_of_neg (by linarith)]
            linarith [(le_max_right (1 / 2 : ℝ) (1 - δ / 2)).trans hr.1.le]
          · rw [Real.dist_eq, sub_zero, abs_of_pos hθ.1]
            exact hθ.2.trans ((min_le_right _ _).trans_lt (half_lt_self hδ))
        simpa only [Real.dist_eq, hF0] using hδp hrt hds
      have hlo : |L ζ τ| / 2 ≤ |L (r • γ θ) (r • γ' θ)| := by
        have := abs_sub_abs_le_abs_sub (L ζ τ) (L (r • γ θ) (r • γ' θ))
        rw [abs_sub_comm] at this; linarith
      rw [hmvt, sub_zero, abs_div, abs_of_pos hθ₀, le_div_iff₀ hθ₀] at hlo; exact hlo
    have hfr : ∀ θ : ℝ, φ (γ θ) = 0 := fun θ => hφ0 _ (by
      rw [unitDisk, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]; simp [hγ1 θ])
    have hlim : Tendsto (fun r : ℝ => |φ (r • γ θ₀) - φ (r • γ 0)|)
        (𝓝[<] 1) (𝓝 0) := by
      have hc : ∀ θ : ℝ, Tendsto (fun r : ℝ => φ (r • γ θ)) (𝓝[<] 1) (𝓝 0) := fun θ => by
        have h1 : Tendsto (fun r : ℝ => r • γ θ) (𝓝[<] 1) (𝓝[closure unitDisk] (γ θ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by
              have hrc : Continuous (fun r : ℝ => r • γ θ) := by fun_prop
              simpa only [one_smul] using (hrc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds)
            (by filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr
                exact subset_closure (by
                  rw [unitDisk, Metric.mem_ball, dist_zero_right, norm_smul, hγ1, mul_one,
                    Real.norm_eq_abs, abs_of_pos hr.1]; exact hr.2))
        have h0γ : φ (γ θ) = 0 := hfr θ
        exact h0γ ▸ (hφc (γ θ) (by
          rw [unitDisk, closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
          simp [hγ1 θ])).tendsto.comp h1
      simpa using ((hc θ₀).sub (hc 0)).abs
    have hle := ge_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsLT (max_lt (by norm_num : (1 / 2 : ℝ) < 1)
        (by linarith : 1 - δ / 2 < 1))] with r hr; exact hre r hr)
    nlinarith
  have hdec : v = inner ℝ ζ v • ζ + inner ℝ τ v • τ := by
    have hsq : ζ.ofLp 0 ^ 2 + ζ.ofLp 1 ^ 2 = 1 := hζsq
    ext i; fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two, τ,
        e₀, e₁, PiLp.single_apply, Fin.zero_eta, Fin.isValue, one_ne_zero, ↓reduceIte,
        zero_ne_one, mul_one, mul_zero, add_zero, neg_mul]
      linear_combination -v.ofLp 0 * hsq
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two, τ,
        e₀, e₁, PiLp.single_apply, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
        zero_ne_one, mul_one, mul_zero, add_zero, zero_add, neg_mul]
      linear_combination -v.ofLp 1 * hsq
  conv_lhs => rw [hdec]
  rw [map_add, map_smul, map_smul, hτ0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, mul_comm]
set_option maxHeartbeats 800000 in
private theorem s5_heat_series_eq (hG : s4_GreenAPI) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : s4_WeightData ρ) {M s K₀ : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    (hρM : ∀ x ∈ closure unitDisk, 0 ≤ ρ x ∧ ρ x ≤ M)
    {B₁ : ℝ} (hB₁ : 0 ≤ B₁) (hρ1 : ∀ x ∈ unitDisk, ‖fderiv ℝ ρ x‖ ≤ B₁)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψc : ContinuousOn ψ (closure unitDisk))
    (hbd : ∀ i : s4_EigIdx hG hρ, ∀ x ∈ closure unitDisk,
      ‖s4_wCoeff hG hρ ψ i * s4_eigMode hG hρ i x‖ ≤
        K₀ * (s4_eigVal hG hρ i ^ 3 * Real.exp (-s * s4_eigVal hG hρ i))) :
    ∀ x ∈ closure unitDisk,
      ψ x = ∑' i : s4_EigIdx hG hρ, s4_wCoeff hG hρ ψ i * s4_eigMode hG hρ i x := by
  have hsum : Summable (fun i : s4_EigIdx hG hρ =>
      K₀ * (s4_eigVal hG hρ i ^ 3 * Real.exp (-s * s4_eigVal hG hρ i))) :=
    (s4_eigVal_pow_exp_summable hG hρ 3 hs).mul_left K₀
  let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
    ∑' i : s4_EigIdx hG hρ, s4_wCoeff hG hρ ψ i * s4_eigMode hG hρ i x
  have hSc : ContinuousOn S (closure unitDisk) :=
    continuousOn_tsum (fun i => continuousOn_const.mul
      (s4_eigMode_reg hG hρ hM hB₁ hρM hρ1 i).1) hsum hbd
  have hsc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      s4_wHeatSol hG hρ ψ p.1 p.2) (closure unitDisk ×ˢ Set.Ici (0 : ℝ)) :=
    continuousOn_tsum (fun i => ((Real.continuous_exp.comp
      (continuous_snd.neg.mul continuous_const)).continuousOn.mul continuousOn_const).mul
      ((s4_eigMode_reg hG hρ hM hB₁ hρM hρ1 i).1.comp continuous_fst.continuousOn
        fun _ hp => hp.1)) hsum fun i p hp => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
        have he : Real.exp (-p.2 * s4_eigVal hG hρ i) ≤ 1 :=
          Real.exp_le_one_iff.2 (by
            nlinarith [show (0 : ℝ) ≤ p.2 from hp.2, s4_eigVal_pos hG hρ i])
        exact (mul_le_mul_of_nonneg_right he (by positivity)).trans
          (by simpa [Real.norm_eq_abs, abs_mul] using hbd i p.1 hp.1)
  have hs0 : ∀ x ∈ closure unitDisk, s4_wHeatSol hG hρ ψ x 0 = S x := fun _ _ => by
    simp [s4_wHeatSol, S]
  have htend : Tendsto (fun t : ℝ => ∫ x in unitDisk, ρ x * (s4_wHeatSol hG hρ ψ x t - S x) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    refine Filter.tendsto_iff_seq_tendsto.2 fun u hu => ?_
    have hu0 := tendsto_nhdsWithin_iff.1 hu
    have huc := s5_kcl.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    obtain ⟨q, -, hq⟩ := huc.exists_isMaxOn ⟨(0, 0), subset_closure s5_z0, le_rfl, zero_le_one⟩
      (hsc.mono (Set.prod_mono_right Set.Icc_subset_Ici_self)).abs
    obtain ⟨xs, -, hxs⟩ := s5_kcl.exists_isMaxOn ⟨0, subset_closure s5_z0⟩ hSc.abs
    let B₀ : ℝ := M * (|s4_wHeatSol hG hρ ψ q.1 q.2| + |S xs|) ^ 2
    have hev1 : ∀ᶠ n in atTop, u n ∈ Set.Icc (0 : ℝ) 1 :=
      (hu0.2.mono fun _ (h : 0 < _) => h.le).and (hu0.1.eventually (Iic_mem_nhds one_pos))
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (F := fun n x => ρ x * (s4_wHeatSol hG hρ ψ x (u n) - S x) ^ 2)
      (f := fun _ => (0 : ℝ)) (fun _ => B₀)
      (hu0.2.mono fun n (hn : 0 < u n) => by
        have hslice : ContinuousOn (fun x => s4_wHeatSol hG hρ ψ x (u n)) (closure unitDisk) :=
          hsc.comp (continuous_id.prodMk (continuous_const (y := u n))).continuousOn
            fun x hx => ⟨hx, Set.mem_Ici.2 hn.le⟩
        have hfn : ContinuousOn (fun x => ρ x * (s4_wHeatSol hG hρ ψ x (u n) - S x) ^ 2)
            (closure unitDisk) := hρ.cont.mul ((hslice.sub hSc).pow 2)
        exact (hfn.mono subset_closure).aestronglyMeasurable measurableSet_ball)
      (hev1.mono fun n hn => by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        have hxc := subset_closure hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρM x hxc).1 (sq_nonneg _))]
        refine mul_le_mul (hρM x hxc).2 ?_ (sq_nonneg _) hM
        have hqm : |s4_wHeatSol hG hρ ψ x (u n)| ≤ |s4_wHeatSol hG hρ ψ q.1 q.2| :=
          hq (show (x, u n) ∈ closure unitDisk ×ˢ Set.Icc (0 : ℝ) 1 from ⟨hxc, hn⟩)
        have h1 : |s4_wHeatSol hG hρ ψ x (u n) - S x| ≤
            |s4_wHeatSol hG hρ ψ q.1 q.2| + |S xs| :=
          (abs_sub _ _).trans (add_le_add hqm (hxs hxc))
        have hsq : ∀ a b : ℝ, |a| ≤ b → a ^ 2 ≤ b ^ 2 := fun a b hab =>
          sq_le_sq.2 (by rwa [abs_of_nonneg ((abs_nonneg a).trans hab)])
        exact hsq _ _ h1)
      (integrableOn_const s5_dlt.ne)
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          have hxc := subset_closure hx
          have hc : Tendsto (fun n => s4_wHeatSol hG hρ ψ x (u n)) atTop (𝓝 (S x)) := by
            rw [← hs0 x hxc]
            exact (hsc (x, 0) ⟨hxc, Set.mem_Ici.2 le_rfl⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (tendsto_const_nhds.prodMk_nhds hu0.1)
                (hu0.2.mono fun _ (h : 0 < _) => ⟨hxc, Set.mem_Ici.2 h.le⟩))
          simpa using ((hc.sub (tendsto_const_nhds (x := S x))).pow 2).const_mul (ρ x))
    rw [integral_zero] at hdom; exact hdom
  have hl2 := s4_wHeatSol_L2_init_tendsto hG hρ (s5_mcl 2 hψc)
  have h0 : ∫ x in unitDisk, ρ x * (ψ x - S x) ^ 2 = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (setIntegral_nonneg measurableSet_ball fun x hx =>
        mul_nonneg (hρM x (subset_closure hx)).1 (sq_nonneg _))
    rw [zero_add]
    obtain ⟨t, ht⟩ := (((hl2.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).and
      (htend.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))).and self_mem_nhdsWithin
      ).exists
    have htp : 0 < t := ht.2
    have huc : ContinuousOn (fun x => s4_wHeatSol hG hρ ψ x t) (closure unitDisk) :=
      hsc.comp (continuous_id.prodMk (continuous_const (y := t))).continuousOn
        fun x hx => ⟨hx, Set.mem_Ici.2 htp.le⟩
    have hi1 : IntegrableOn (fun x => 2 * (ρ x * (s4_wHeatSol hG hρ ψ x t - ψ x) ^ 2))
        unitDisk volume :=
      (s5_icl (hρ.cont.mul ((huc.sub hψc).pow 2))).const_mul 2
    have hi2 : IntegrableOn (fun x => 2 * (ρ x * (s4_wHeatSol hG hρ ψ x t - S x) ^ 2))
        unitDisk volume :=
      (s5_icl (hρ.cont.mul ((huc.sub hSc).pow 2))).const_mul 2
    have hpw : ∀ (rx a b c : ℝ), 0 ≤ rx →
        rx * (b - c) ^ 2 ≤ 2 * (rx * (a - b) ^ 2) + 2 * (rx * (a - c) ^ 2) :=
      fun rx a b c hrx => by nlinarith [sq_nonneg ((a - b) + (a - c))]
    calc ∫ x in unitDisk, ρ x * (ψ x - S x) ^ 2
        ≤ ∫ x in unitDisk, (2 * (ρ x * (s4_wHeatSol hG hρ ψ x t - ψ x) ^ 2) +
            2 * (ρ x * (s4_wHeatSol hG hρ ψ x t - S x) ^ 2)) :=
          setIntegral_mono_on (s5_icl (hρ.cont.mul ((hψc.sub hSc).pow 2))) (hi1.add hi2)
            measurableSet_ball fun x hx => hpw _ _ _ _ (hρM x (subset_closure hx)).1
      _ ≤ ε := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
          linarith [ht.1.1, ht.1.2]
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact mul_nonneg (hρM x (subset_closure hx)).1 (sq_nonneg _))
    (s5_icl (hρ.cont.mul ((hψc.sub hSc).pow 2)))).1 h0
  intro x hx
  have hpos : 0 < ρ x := by
    obtain ⟨m, _, _, hm, -, -, hb, -⟩ := hρ.bounds
    exact lt_of_lt_of_le hm (hb x hx).1
  have hz := s5_eq0_of_ae (f := fun z => ρ z * (ψ z - S z) ^ 2) Metric.isOpen_ball
    (hρ.cont.mul ((hψc.sub hSc).pow 2)) (by filter_upwards [hae] with z hz; exact hz) x hx
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 hz).resolve_left hpos.ne'))

set_option maxHeartbeats 800000 in
private theorem s5_sim_of_decay {D : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : IsSmoothConformalMap g D)
    {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) {φ h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφc : ContinuousOn φ (closure unitDisk)) (hφ2 : ContDiffOn ℝ 2 φ unitDisk)
    (hφ0 : ∀ ζ ∈ frontier unitDisk, φ ζ = 0)
    (hhc : ContinuousOn h (closure unitDisk)) (hh1 : ContDiffOn ℝ 1 h unitDisk)
    (hh0 : ∀ ζ ∈ frontier unitDisk, h ζ = 0)
    (hlap : ∀ x ∈ unitDisk, planarLaplacian φ x = h x)
    (hhopf : ∀ ζ ∈ frontier unitDisk, ∀ d : ℝ,
      Tendsto (fun r : ℝ => (φ (r • ζ) - 0) / (r - 1)) (𝓝[<] 1) (𝓝 d) → d < 0)
    (hdec : ∀ i : s4_EigIdx s5_G (s5_wt hg),
      |∫ x in unitDisk, s4_eigMode s5_G (s5_wt hg) i x * φ x| ≤
        C * s4_eigVal s5_G (s5_wt hg) i * Real.exp (-s * s4_eigVal s5_G (s5_wt hg) i)) :
    IsEuclideanSimilarity g := by
  let ρ := conformalDensity g
  let hρ := s5_wt hg
  obtain ⟨m, M, B₁, hm, hmM, hB₁, hb, hρ1⟩ := hρ.bounds
  have hM : 0 ≤ M := hm.le.trans hmM
  have hρM : ∀ x ∈ closure unitDisk, 0 ≤ ρ x ∧ ρ x ≤ M :=
    fun x hx => ⟨hm.le.trans (hb x hx).1, (hb x hx).2⟩
  obtain ⟨xh, -, hxh⟩ := s5_kcl.exists_isMaxOn ⟨0, subset_closure s5_z0⟩ hhc.abs
  have hrep : ∀ x ∈ closure unitDisk, φ x = s2_greenPot (fun y => -h y) x := by
    have hhnc : ContinuousOn (fun y => -h y) (closure unitDisk) := hhc.neg
    have hhn1 : ContDiffOn ℝ 1 (fun y => -h y) unitDisk := hh1.neg
    have hgc := s2_greenPot_cont_of_memLp (s5_mcl 2 hhnc)
    have hgp := s2_greenPot_c2_poisson hhnc hhn1
    have hwc : ContinuousOn (fun x => φ x - s2_greenPot (fun y => -h y) x) (closure unitDisk) :=
      hφc.sub hgc.1
    have hw2 : ContDiffOn ℝ 2 (fun x => φ x - s2_greenPot (fun y => -h y) x) unitDisk :=
      hφ2.sub hgp.1
    have hw0 := s2_harmonic_eq_zero hwc hw2 (fun x hx => by
      have hp := hgp.2.1 x hx
      let q := s2_greenPot (fun y => -h y)
      have hq2 : ContDiffOn ℝ 2 q unitDisk := hgp.1
      have hsub : ∀ e : EuclideanSpace ℝ (Fin 2),
          deriv (fun t : ℝ => deriv (fun u : ℝ => φ (x + u • e) - q (x + u • e)) t) 0 =
            deriv (fun t : ℝ => deriv (fun u : ℝ => φ (x + u • e)) t) 0 -
              deriv (fun t : ℝ => deriv (fun u : ℝ => q (x + u • e)) t) 0 := fun e => by
        have ha : ContDiff ℝ 2 (fun u : ℝ => x + u • e) :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        have c1 : ContDiffAt ℝ 2 (fun u : ℝ => φ (x + u • e)) 0 :=
          (by simpa only [zero_smul, add_zero] using
            (hφ2 x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx) :
            ContDiffAt ℝ 2 φ (x + (0 : ℝ) • e)).comp 0 ha.contDiffAt
        have hqa : ContDiffAt ℝ 2 q (x + (0 : ℝ) • e) := by
          simpa only [zero_smul, add_zero] using
            (hq2 x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx)
        have c2 : ContDiffAt ℝ 2 (fun u : ℝ => q (x + u • e)) 0 :=
          ContDiffAt.comp (g := q) (f := fun u : ℝ => x + u • e) (0 : ℝ) hqa ha.contDiffAt
        have dd1 : DifferentiableAt ℝ (deriv fun u : ℝ => φ (x + u • e)) 0 :=
          (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
            (c1.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero)
        have dd2 : DifferentiableAt ℝ (deriv fun u : ℝ => q (x + u • e)) 0 :=
          (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
            (c2.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero)
        have hev : (fun t : ℝ => deriv (fun u : ℝ => φ (x + u • e) - q (x + u • e)) t) =ᶠ[𝓝 (0 : ℝ)]
            fun t : ℝ => deriv (fun u => φ (x + u • e)) t - deriv (fun u => q (x + u • e)) t := by
          filter_upwards [c1.eventually (by simp), c2.eventually (by simp)] with t ht1 ht2
          exact deriv_sub (ht1.differentiableAt (by norm_num))
            (ht2.differentiableAt (by norm_num))
        have hds : HasDerivAt (fun t : ℝ =>
            deriv (fun u : ℝ => φ (x + u • e)) t - deriv (fun u : ℝ => q (x + u • e)) t)
            (deriv (fun t : ℝ => deriv (fun u : ℝ => φ (x + u • e)) t) 0 -
              deriv (fun t : ℝ => deriv (fun u : ℝ => q (x + u • e)) t) 0) (0 : ℝ) :=
          dd1.hasDerivAt.sub dd2.hasDerivAt
        rw [hev.deriv_eq, hds.deriv]
      have hlp := hlap x hx
      dsimp only [planarLaplacian, q] at hlp hp ⊢
      rw [hsub _, hsub _]; linarith)
      (fun ζ hζ => by
        have hq0 : s2_greenPot (fun y => -h y) ζ = 0 := hgc.2.1 ζ hζ
        rw [hφ0 ζ hζ, hq0, sub_self])
    exact fun x hx => sub_eq_zero.1 (hw0 x hx)
  obtain ⟨hLc, hLb, hLd, -, -⟩ := s2_greenPot_c1_of_bdd (H := fun y => -h y) (B := |h xh|)
    ((hhc.neg.mono subset_closure).aestronglyMeasurable measurableSet_ball) (abs_nonneg _)
    (fun y hy => by rw [abs_neg]; exact hxh (subset_closure hy))
  set L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun x => ∫ y in unitDisk, (-h y) • s2_greenGrad x y
  have hφd : ∀ x ∈ unitDisk, HasFDerivAt φ (L x) x := fun x hx =>
    (hLd x hx).congr_of_eventuallyEq (by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
      exact hrep z (subset_closure hz))
  obtain ⟨q, hqc, hql⟩ := s1_inv_density_laplacian_cont hg
  obtain ⟨G, hGc, hGd⟩ := s1_inv_density_fderiv_cont hg
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let r : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => (ρ x)⁻¹
  have hrc : ContinuousOn r (closure unitDisk) :=
    (s1_continuousOn_density hg).inv₀ fun x hx => (s1_density_pos hg hx).ne'
  have hr2 : ContDiffOn ℝ 2 r unitDisk :=
    ((s1_contDiff_top_density hg).of_le (WithTop.coe_le_coe.2 le_top)).inv
      fun x hx => (s1_density_pos hg (subset_closure hx)).ne'
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
    -r x * (q x * φ x + 2 * (G x e₀ * L x e₀ + G x e₁ * L x e₁) + r x * h x)
  have hψc : ContinuousOn ψ (closure unitDisk) :=
    hrc.neg.mul (((hqc.mul hφc).add (continuousOn_const.mul
      ((((ContinuousLinearMap.apply ℝ ℝ e₀).continuous.comp_continuousOn hGc).mul
        ((ContinuousLinearMap.apply ℝ ℝ e₀).continuous.comp_continuousOn hLc)).add
      (((ContinuousLinearMap.apply ℝ ℝ e₁).continuous.comp_continuousOn hGc).mul
        ((ContinuousLinearMap.apply ℝ ℝ e₁).continuous.comp_continuousOn hLc))))).add
      (hrc.mul hhc))
  have hleib : ∀ x ∈ unitDisk, planarLaplacian (fun z => r z * φ z) x =
      q x * φ x + 2 * (G x e₀ * L x e₀ + G x e₁ * L x e₁) + r x * h x := fun x hx => by
    have hdir : ∀ e : EuclideanSpace ℝ (Fin 2),
        deriv (fun t : ℝ => deriv (fun u : ℝ => r (x + u • e) * φ (x + u • e)) t) 0 =
          deriv (fun t : ℝ => deriv (fun u : ℝ => r (x + u • e)) t) 0 * φ x +
          2 * (G x e * L x e) +
          r x * deriv (fun t : ℝ => deriv (fun u : ℝ => φ (x + u • e)) t) 0 := fun e => by
      have ha : ContDiff ℝ 2 (fun u : ℝ => x + u • e) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have k1 : ContDiffAt ℝ 2 (fun u : ℝ => r (x + u • e)) 0 :=
        ContDiffAt.comp (g := r) 0
          (by simpa using (hr2 x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx)) ha.contDiffAt
      have k2 : ContDiffAt ℝ 2 (fun u : ℝ => φ (x + u • e)) 0 :=
        (by simpa using (hφ2 x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx) :
          ContDiffAt ℝ 2 φ (x + (0 : ℝ) • e)).comp 0 ha.contDiffAt
      have hda : HasDerivAt (fun u : ℝ => x + u • e) e 0 := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
      have hr0 : HasFDerivAt r (G x) (x + (0 : ℝ) • e) := by
        simpa only [zero_smul, add_zero] using hGd x (subset_closure hx)
      have hφ0' : HasFDerivAt φ (L x) (x + (0 : ℝ) • e) := by
        simpa only [zero_smul, add_zero] using hφd x hx
      have d1 : HasDerivAt (fun u : ℝ => r (x + u • e)) (G x e) 0 := by
        change HasDerivAt (r ∘ fun u : ℝ => x + u • e) (G x e) 0
        exact hr0.comp_hasDerivAt (0 : ℝ) hda
      have d2 : HasDerivAt (fun u : ℝ => φ (x + u • e)) (L x e) 0 := by
        change HasDerivAt (φ ∘ fun u : ℝ => x + u • e) (L x e) 0
        exact hφ0'.comp_hasDerivAt (0 : ℝ) hda
      have dd1 : DifferentiableAt ℝ (deriv fun u : ℝ => r (x + u • e)) 0 :=
        (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
          (k1.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero)
      have dd2 : DifferentiableAt ℝ (deriv fun u : ℝ => φ (x + u • e)) 0 :=
        (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
          (k2.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero)
      have hev : (fun t : ℝ => deriv (fun u : ℝ => r (x + u • e) * φ (x + u • e)) t) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => deriv (fun u : ℝ => r (x + u • e)) t * φ (x + t • e) +
            r (x + t • e) * deriv (fun u : ℝ => φ (x + u • e)) t := by
        filter_upwards [k1.eventually (by simp), k2.eventually (by simp)] with t ht1 ht2
        have h1d : HasDerivAt (fun u : ℝ => r (x + u • e))
            (deriv (fun u : ℝ => r (x + u • e)) t) t :=
          (ht1.differentiableAt (by norm_num)).hasDerivAt
        have h2d : HasDerivAt (fun u : ℝ => φ (x + u • e))
            (deriv (fun u : ℝ => φ (x + u • e)) t) t :=
          (ht2.differentiableAt (by norm_num)).hasDerivAt
        exact (h1d.mul h2d).deriv
      have hdsum : HasDerivAt (fun t : ℝ =>
          deriv (fun u : ℝ => r (x + u • e)) t * φ (x + t • e) +
            r (x + t • e) * deriv (fun u : ℝ => φ (x + u • e)) t)
          (deriv (fun t : ℝ => deriv (fun u : ℝ => r (x + u • e)) t) 0 * φ (x + (0 : ℝ) • e) +
            deriv (fun u : ℝ => r (x + u • e)) 0 * L x e +
            (G x e * deriv (fun u : ℝ => φ (x + u • e)) 0 +
              r (x + (0 : ℝ) • e) * deriv (fun t : ℝ => deriv (fun u : ℝ => φ (x + u • e)) t) 0))
          (0 : ℝ) :=
        (dd1.hasDerivAt.mul d2).add (d1.mul dd2.hasDerivAt)
      rw [hev.deriv_eq, hdsum.deriv, d1.deriv, d2.deriv, zero_smul, add_zero]; ring
    change deriv (fun s => deriv (fun u => r (x + u • e₀) * φ (x + u • e₀)) s) 0 +
      deriv (fun s => deriv (fun u => r (x + u • e₁) * φ (x + u • e₁)) s) 0 = _
    rw [hdir e₀, hdir e₁]
    have h1 := hql x hx; have h2 := hlap x hx
    dsimp only [planarLaplacian, e₀, e₁, r, ρ] at h1 h2 ⊢
    rw [← h1, ← h2]; ring
  have hcψ : ∀ i : s4_EigIdx s5_G hρ,
      s4_wCoeff s5_G hρ ψ i =
        s4_eigVal s5_G hρ i * ∫ x in unitDisk, s4_eigMode s5_G hρ i x * φ x := fun i => by
    obtain ⟨hfc, hfb, hfs, -, hfg, -, hfc2, hfp⟩ := s4_eigMode_reg s5_G hρ hM hB₁ hρM hρ1 i
    obtain ⟨x1, -, hx1⟩ := s5_kcl.exists_isMaxOn ⟨0, subset_closure s5_z0⟩
      ((hφc.abs.mul hGc.norm).add (hrc.abs.mul hLc.norm))
    obtain ⟨x2, -, hx2⟩ := s5_kcl.exists_isMaxOn ⟨0, subset_closure s5_z0⟩
      ((s1_continuousOn_density hg).mul hψc).abs
    let C₀ : ℝ := 4 * M * Real.sqrt ((2 * Real.pi)⁻¹) * Real.sqrt M * s4_eigVal s5_G hρ i ^ 2
    have hC0 : 0 ≤ C₀ := by dsimp [C₀]; positivity
    let B : ℝ := max (max (|φ x1| * ‖G x1‖ + |r x1| * ‖L x1‖) |ρ x2 * ψ x2|) C₀
    have hgr := (s2_green_second_disk (u := fun z => r z * φ z) (B := B)
      (hrc.mul hφc) hfc (hr2.mul hφ2) hfc2
      (fun ζ hζ => by rw [hφ0 ζ hζ, mul_zero]) hfb
      (fun x hx => by
        have hd : HasFDerivAt (fun z => r z * φ z) (r x • L x + φ x • G x) x :=
          (hGd x (subset_closure hx)).mul (hφd x hx)
        rw [hd.fderiv]
        refine ((norm_add_le _ _).trans ?_).trans ((le_max_left _ _).trans (le_max_left _ _))
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_comm]
        exact hx1 (subset_closure hx))
      (fun x hx => (hfg x hx).trans (le_max_right _ _))
      (fun x hx => by
        have hlp : planarLaplacian (fun z => r z * φ z) x = -(ρ x * ψ x) := by
          rw [hleib x hx]; dsimp only [ψ, r, ρ]
          have hne : conformalDensity g x ≠ 0 := (s1_density_pos hg (subset_closure hx)).ne'
          field_simp
        rw [hlp, abs_neg]
        exact (hx2 (subset_closure hx)).trans ((le_max_right _ _).trans (le_max_left _ _)))
      (fun x hx => by
        rw [neg_eq_iff_eq_neg.1 (hfp x hx), abs_neg, abs_mul, abs_mul,
          abs_of_pos (s4_eigVal_pos s5_G hρ i), abs_of_nonneg (hρM x (subset_closure hx)).1]
        have h2 := mul_le_mul (hρM x (subset_closure hx)).2 (hfs x (subset_closure hx))
          (abs_nonneg _) hM
        have h3 := mul_le_mul_of_nonneg_left h2 (s4_eigVal_pos s5_G hρ i).le
        exact (show s4_eigVal s5_G hρ i * ρ x * |s4_eigMode s5_G hρ i x| ≤ C₀ by
          dsimp [C₀] at hC0 ⊢; linarith).trans (le_max_right _ _))).1
    dsimp only [s4_wCoeff]
    calc ∫ x in unitDisk, ρ x * ψ x * s4_eigMode s5_G hρ i x
        = -(∫ x in unitDisk, r x * φ x * planarLaplacian (s4_eigMode s5_G hρ i) x) := by
          rw [hgr, ← integral_neg]; refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
          rw [hleib x hx]; dsimp only [ψ, r, ρ]
          have hne : conformalDensity g x ≠ 0 := (s1_density_pos hg (subset_closure hx)).ne'
          field_simp
      _ = _ := by
          rw [← integral_neg, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
          rw [neg_eq_iff_eq_neg.1 (hfp x hx)]; dsimp only [r, ρ]
          have hne : conformalDensity g x ≠ 0 := (s1_density_pos hg (subset_closure hx)).ne'
          field_simp
  let K₀ : ℝ := C * (Real.sqrt ((2 * Real.pi)⁻¹) * Real.sqrt M)
  have hbd : ∀ i : s4_EigIdx s5_G hρ, ∀ x ∈ closure unitDisk,
      ‖s4_wCoeff s5_G hρ ψ i * s4_eigMode s5_G hρ i x‖ ≤
        K₀ * (s4_eigVal s5_G hρ i ^ 3 * Real.exp (-s * s4_eigVal s5_G hρ i)) := fun i x hx => by
    have hfs := (s4_eigMode_reg s5_G hρ hM hB₁ hρM hρ1 i).2.2.1 x hx
    have hμ := (s4_eigVal_pos s5_G hρ i).le
    rw [Real.norm_eq_abs, abs_mul, hcψ i, abs_mul, abs_of_nonneg hμ]
    calc s4_eigVal s5_G hρ i * |∫ z in unitDisk, s4_eigMode s5_G hρ i z * φ z| *
          |s4_eigMode s5_G hρ i x|
        ≤ s4_eigVal s5_G hρ i * (C * s4_eigVal s5_G hρ i *
            Real.exp (-s * s4_eigVal s5_G hρ i)) *
          (Real.sqrt ((2 * Real.pi)⁻¹) * Real.sqrt M * s4_eigVal s5_G hρ i) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hdec i) hμ) hfs (abs_nonneg _) (by positivity)
      _ = _ := by dsimp [K₀]; ring
  have hS0 : ∀ ζ ∈ frontier unitDisk,
      (∑' i : s4_EigIdx s5_G hρ, s4_wCoeff s5_G hρ ψ i * s4_eigMode s5_G hρ i ζ) = 0 :=
    fun ζ hζ => by
      simp only [(s4_eigMode_reg s5_G hρ hM hB₁ hρM hρ1 _).2.1 ζ hζ, mul_zero, tsum_zero]
  have hSψ := s5_heat_series_eq s5_G hρ hs hM hρM hB₁ hρ1 hψc hbd
  refine s1_similarity_of_zero_radial_deriv hg fun ζ hζ => ?_
  obtain ⟨ha, hLv⟩ := s5_radial_fderiv_of_hopf hφc hφ0 hLc hφd hζ (hhopf ζ hζ)
  have hψ0 : ψ ζ = 0 := (hSψ ζ hζ.1).trans (hS0 ζ hζ)
  dsimp only [ψ] at hψ0
  rw [hφ0 ζ hζ, hh0 ζ hζ, mul_zero, mul_zero, zero_add, add_zero, hLv e₀, hLv e₁] at hψ0
  have hdec : ζ = inner ℝ ζ e₀ • e₀ + inner ℝ ζ e₁ • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have hGζ : G ζ ζ = inner ℝ ζ e₀ * G ζ e₀ + inner ℝ ζ e₁ * G ζ e₁ := by
    conv_lhs => arg 2; rw [hdec]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hpr : (-2 * r ζ * L ζ ζ) * G ζ ζ = 0 := by rw [hGζ]; linarith
  have hne : -2 * r ζ * L ζ ζ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (inv_pos.2 (s1_density_pos hg hζ.1)).ne') ha.ne
  rw [(hGd ζ hζ.1).fderiv]; exact (mul_eq_zero.1 hpr).resolve_left hne
private theorem s5_ell_decay {D : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : IsSmoothConformalMap g D)
    {s : ℝ} (hs : 0 < s) {ℓ : C(closure D, ℝ) → ℝ} (hℓ : ContinuousAt ℓ 0)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφc : ContinuousOn φ (closure unitDisk))
    (hact : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, IntegrableOn f D volume →
      ∀ w : C(closure D, ℝ), (∀ y : closure D, w y = s5_domSol D g hg f y.1 s) →
        ℓ w = ∫ x in unitDisk, f (g x) * φ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : s4_EigIdx s5_G (s5_wt hg),
      |∫ x in unitDisk, s4_eigMode s5_G (s5_wt hg) i x * φ x| ≤
        C * s4_eigVal s5_G (s5_wt hg) i * Real.exp (-s * s4_eigVal s5_G (s5_wt hg) i) := by
  have _ := hs; have _ := hφc
  have : CompactSpace (closure D) :=
    isCompact_iff_compactSpace.1 (s1_isCompact_closure hg)
  have hℓ0 : ℓ 0 = 0 := by
    simpa [s5_domSol, s4_wHeatSol, s4_wCoeff] using
      hact 0 integrableOn_zero 0 fun _ => by simp [s5_domSol, s4_wHeatSol, s4_wCoeff]
  obtain ⟨δ, hδ, hδp⟩ := Metric.continuousAt_iff.1 hℓ 1 one_pos
  let hρ := s5_wt hg
  obtain ⟨m, M, B₁, hm, hmM, hB₁, hb, hρ1⟩ := hρ.bounds
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hρM : ∀ x ∈ closure unitDisk, 0 ≤ conformalDensity g x ∧ conformalDensity g x ≤ M :=
    fun x hx => ⟨hm.le.trans (hb x hx).1, (hb x hx).2⟩
  obtain ⟨hcinv, hlg, hcl, -⟩ := s1_mapsTo_inv hg
  let C₀ : ℝ := Real.sqrt ((2 * Real.pi)⁻¹) * Real.sqrt M
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨2 * C₀ / δ, by positivity, fun i => ?_⟩
  obtain ⟨hfc, -, hfs, -⟩ := s4_eigMode_reg s5_G hρ hM.le hB₁ hρM hρ1 i
  have hμ := s4_eigVal_pos s5_G hρ i
  let α : ℝ := (δ / 2) * (C₀ * s4_eigVal s5_G hρ i)⁻¹ * Real.exp (s * s4_eigVal s5_G hρ i)
  have hα : 0 < α := by positivity
  have hmI : Set.MapsTo (s5_inv g) (closure D) (closure unitDisk) :=
    fun y hy => (hcl y hy).1
  have hcinv' : ContinuousOn (s5_inv g) (closure D) := hcinv
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => α * s4_eigMode s5_G hρ i (s5_inv g y)
  have hfcD : ContinuousOn f (closure D) := continuousOn_const.mul (hfc.comp hcinv' hmI)
  have hfi : IntegrableOn f D volume :=
    (ContinuousOn.integrableOn_compact (s1_isCompact_closure hg) hfcD).mono_set subset_closure
  have hfg : ∀ x ∈ closure unitDisk, f (g x) = α * s4_eigMode s5_G hρ i x := fun x hx => by
    dsimp only [f, s5_inv]; rw [hlg x hx]
  have hsol : ∀ y ∈ closure D, s5_domSol D g hg f y s =
      Real.exp (-s * s4_eigVal s5_G hρ i) * f y := fun y _ => by
    rw [s5_domSol, show s4_wHeatSol s5_G hρ (f ∘ g) (s5_inv g y) s =
        α * s4_wHeatSol s5_G hρ (s4_eigMode s5_G hρ i) (s5_inv g y) s by
      dsimp only [s4_wHeatSol]; rw [← tsum_mul_left]; refine tsum_congr fun j => ?_
      have hc : s4_wCoeff s5_G hρ (f ∘ g) j = α * s4_wCoeff s5_G hρ (s4_eigMode s5_G hρ i) j := by
        dsimp only [s4_wCoeff]; rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        dsimp only [Function.comp_apply]; rw [hfg x (subset_closure hx)]; ring
      rw [hc]; ring, s5_eigMode_sol hρ i (s5_inv g y) s]; dsimp only [f]; ring
  have hwcont : ContinuousOn (fun y => s5_domSol D g hg f y s) (closure D) :=
    (continuousOn_const.mul hfcD).congr fun y hy => hsol y hy
  let w : C(closure D, ℝ) := ⟨fun y => s5_domSol D g hg f y.1 s,
    hwcont.comp_continuous continuous_subtype_val fun y => y.2⟩
  have hwn : dist w 0 < δ := by
    rw [dist_zero_right]
    refine lt_of_le_of_lt
      ((ContinuousMap.norm_le _ (half_pos hδ).le).2 fun y => ?_) (half_lt_self hδ)
    rw [Real.norm_eq_abs]; dsimp only [w, ContinuousMap.coe_mk]
    rw [hsol y.1 y.2]; dsimp only [f]
    rw [← mul_assoc, mul_comm (Real.exp _) α, abs_mul, abs_mul, abs_of_pos hα,
      abs_of_pos (Real.exp_pos _)]
    have he : α * Real.exp (-s * s4_eigVal s5_G hρ i) =
        (δ / 2) * (C₀ * s4_eigVal s5_G hρ i)⁻¹ := by
      dsimp only [α]; rw [mul_assoc, ← Real.exp_add]; simp
    rw [he]
    calc (δ / 2) * (C₀ * s4_eigVal s5_G hρ i)⁻¹ * |s4_eigMode s5_G hρ i (s5_inv g y.1)|
        ≤ (δ / 2) * (C₀ * s4_eigVal s5_G hρ i)⁻¹ * (C₀ * s4_eigVal s5_G hρ i) :=
          mul_le_mul_of_nonneg_left (hfs _ (hcl y.1 y.2).1) (by positivity)
      _ = δ / 2 := by field_simp
  have h1 : |ℓ w| < 1 := by simpa [Real.dist_eq, hℓ0] using hδp hwn
  have h2 : ℓ w = α * ∫ x in unitDisk, s4_eigMode s5_G hρ i x * φ x := by
    rw [hact f hfi w fun _ => rfl, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_ball fun x hx => by
      rw [hfg x (subset_closure hx)]; ring
  rw [h2, abs_mul, abs_of_pos hα] at h1
  calc |∫ x in unitDisk, s4_eigMode s5_G hρ i x * φ x|
      ≤ α⁻¹ := by simpa only [mul_one] using (le_inv_mul_iff₀ hα).2 h1.le
    _ = (2 * C₀ / δ) * s4_eigVal s5_G hρ i * Real.exp (-s * s4_eigVal s5_G hρ i) := by
        dsimp only [α]; rw [mul_inv, mul_inv, ← Real.exp_neg, inv_inv]; field_simp
end
section
open MeasureTheory Filter Topology
private theorem s5_emb_exists
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg : IsSmoothConformalMap g D) [CompactSpace (closure D)] :
    ∃ emb : C(closure D, ℝ) → Lp ℝ 2 (volume.restrict D),
      emb 0 = 0 ∧ ContinuousAt emb 0 ∧
      ∀ w : C(closure D, ℝ),
        ∀ᵐ y ∂volume.restrict D,
          ∃ hy : y ∈ closure D, (emb w : EuclideanSpace ℝ (Fin 2) → ℝ) y = w ⟨y, hy⟩ := by
  have : Fact (volume D < ⊤) := ⟨s1_volume_domain hg ▸ ENNReal.ofReal_lt_top⟩
  classical
  let wf : C(closure D, ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun w y => if hy : y ∈ closure D then w ⟨y, hy⟩ else 0
  have hwb : ∀ w : C(closure D, ℝ), ∀ᵐ y ∂volume.restrict D, ‖wf w y‖ ≤ ‖w‖ := fun w => by
    filter_upwards [ae_restrict_mem (s1_isOpen_domain hg).measurableSet] with y hy
    simpa only [wf, dif_pos (subset_closure hy)] using
      w.norm_coe_le_norm ⟨y, subset_closure hy⟩
  have hwm : ∀ w : C(closure D, ℝ), MemLp (wf w) 2 (volume.restrict D) := fun w => by
    have hco : ContinuousOn (wf w) (closure D) :=
      continuousOn_iff_continuous_domRestrict.2
        (w.continuous.congr fun z => by dsimp only [Set.domRestrict, wf]; rw [dif_pos z.2])
    exact MemLp.of_bound
      ((hco.mono subset_closure).aestronglyMeasurable (s1_isOpen_domain hg).measurableSet)
      ‖w‖ (hwb w)
  refine ⟨fun w => (hwm w).toLp (wf w), ?_, ?_, fun w => ?_⟩
  · exact Lp.ext_iff.2 (by
      filter_upwards [(hwm 0).coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.restrict D)] with y h1 h2
      rw [h1, h2]; dsimp only [wf]; split_ifs <;> rfl)
  · refine Metric.continuousAt_iff.2 fun ε hε => ?_
    let c : ℝ := Real.sqrt (volume.real D) + 1
    have hc : 0 < c := by positivity
    refine ⟨ε / c, div_pos hε hc, fun w hw => ?_⟩
    rw [dist_zero_right] at hw
    have he0 : (hwm 0).toLp (wf 0) = 0 := Lp.ext_iff.2 (by
      filter_upwards [(hwm 0).coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.restrict D)] with y h1 h2
      rw [h1, h2]; dsimp only [wf]; split_ifs <;> rfl)
    rw [he0, dist_zero_right]
    have hfin : (volume.restrict D) Set.univ ≠ ⊤ := by
      rw [Measure.restrict_apply_univ]; exact (Fact.out : volume D < ⊤).ne
    have hnt : (volume.restrict D) Set.univ ^ (2 : ENNReal).toReal⁻¹ *
        ENNReal.ofReal ‖w‖ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin)
        ENNReal.ofReal_ne_top
    have hle : ‖(hwm w).toLp (wf w)‖ ≤ Real.sqrt (volume.real D) * ‖w‖ := by
      rw [Lp.norm_toLp (wf w) (hwm w)]
      refine (ENNReal.toReal_mono hnt (eLpNorm_le_of_ae_bound (hwb w))).trans ?_
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Measure.restrict_apply_univ,
        ← Measure.real_def, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (norm_nonneg w),
        Real.sqrt_eq_rpow, one_div]
    calc ‖(hwm w).toLp (wf w)‖ ≤ Real.sqrt (volume.real D) * ‖w‖ := hle
      _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) (norm_nonneg w)
      _ < c * (ε / c) := mul_lt_mul_of_pos_left hw hc
      _ = ε := mul_div_cancel₀ ε hc.ne'
  · filter_upwards [ae_restrict_mem (s1_isOpen_domain hg).measurableSet,
      (hwm w).coeFn_toLp] with y hy h1
    refine ⟨subset_closure hy, ?_⟩
    rw [h1]; dsimp only [wf]; rw [dif_pos (subset_closure hy)]

private theorem s5_icomp
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg : IsSmoothConformalMap g D) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IntegrableOn f D volume) :
    IntegrableOn (f ∘ g) unitDisk volume := by
  have hρf := (s1_integrableOn_iff hg f).1 hf
  rcases (s5_wt hg).bounds with ⟨m, _, _, hm, _, _, hb, _⟩
  refine (hρf.norm.const_mul m⁻¹).mono' ?_ ?_
  · have hci : ContinuousOn (fun x => (conformalDensity g x)⁻¹) (closure unitDisk) :=
      (s1_continuousOn_density hg).inv₀ fun x hx => ne_of_gt (s1_density_pos hg hx)
    exact (((hci.mono subset_closure).aestronglyMeasurable measurableSet_ball).mul
      hρf.aestronglyMeasurable).congr
      ((ae_restrict_mem measurableSet_ball).mono fun x hx => by
        dsimp only [Pi.mul_apply, Function.comp_apply]
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (s1_density_pos hg (subset_closure hx))),
          one_mul])
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hmx : m ≤ conformalDensity g x := (hb x (subset_closure hx)).1
    have hpos : 0 < conformalDensity g x := lt_of_lt_of_le hm hmx
    dsimp only [Function.comp_apply]
    rw [norm_mul, Real.norm_of_nonneg hpos.le, ← mul_assoc]
    calc ‖f (g x)‖ = 1 * ‖f (g x)‖ := (one_mul _).symm
      _ ≤ (m⁻¹ * conformalDensity g x) * ‖f (g x)‖ :=
          mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hm).2 (by linarith)) (norm_nonneg _)

private theorem s5_diskKer_one_cont_sym :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      s5_diskKer 1 p.1 p.2) (closure unitDisk ×ˢ closure unitDisk) ∧
    (∀ x ∈ unitDisk, ∀ y ∈ unitDisk, s5_diskKer 1 x y = s5_diskKer 1 y x) := by
  have hsc2 : Continuous
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ((1 : ℝ), p)) :=
    continuous_const.prodMk continuous_id
  refine ⟨(s4_wHeatKer_properties s5_G s5_wt1).1.comp hsc2.continuousOn
      fun p hp => Set.mk_mem_prod (Set.mem_Ioi.2 one_pos) hp,
    fun x hx y hy => (s4_wHeatKer_properties s5_G s5_wt1).2.1 1 one_pos x
      (subset_closure hx) y (subset_closure hy)⟩

private theorem s5_groundState_mode1 :
    ∀ y ∈ closure unitDisk,
      s5_diskSol s3_groundState y 1 = Real.exp (-diskFirstEigenvalue) * s3_groundState y :=
  fun y hy => by
    have hφd := s3_groundState_contDiff
    have h1 := (s5_exp_mode_sol s5_wt1 contDiffOn_const hφd.continuous.continuousOn
      (hφd.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)) s3_groundState_frontier
      (fun z _ => by rw [s3_groundState_laplacian z]; ring) y hy 1 one_pos).symm
    simpa only [s5_diskSol, neg_one_mul] using h1

private theorem s5_kernel_fubini {k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hkc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => k p.1 p.2)
      (closure unitDisk ×ˢ closure unitDisk))
    (hks : ∀ x ∈ unitDisk, ∀ y ∈ unitDisk, k x y = k y x)
    {h φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : IntegrableOn h unitDisk volume)
    (hφ : ContinuousOn φ (closure unitDisk)) :
    ∫ x in unitDisk, (∫ y in unitDisk, k x y * h y) * φ x =
      ∫ y in unitDisk, h y * (∫ x in unitDisk, k y x * φ x) := by
  obtain ⟨p0, hp0⟩ := (s5_kcl.prod s5_kcl).exists_isMaxOn
    (⟨(0, 0), subset_closure s5_z0, subset_closure s5_z0⟩) hkc.norm
  let K : ℝ := ‖k p0.1 p0.2‖
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      k p.1 p.2 * (h p.2 * φ p.1))
      ((volume.restrict unitDisk).prod (volume.restrict unitDisk)) := by
    refine (((s5_icl hφ.norm).const_mul K).mul_prod hh.norm).mono' ?_ ?_
    · have hkm : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => k p.1 p.2)
          ((volume.restrict unitDisk).prod (volume.restrict unitDisk)) := by
        rw [Measure.prod_restrict]
        exact (hkc.mono (Set.prod_mono subset_closure subset_closure)).aestronglyMeasurable
          (measurableSet_ball.prod measurableSet_ball)
      have hhm : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => h p.2)
          ((volume.restrict unitDisk).prod (volume.restrict unitDisk)) :=
        hh.aestronglyMeasurable.comp_snd
      have hφm : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => φ p.1)
          ((volume.restrict unitDisk).prod (volume.restrict unitDisk)) :=
        ((hφ.mono subset_closure).aestronglyMeasurable measurableSet_ball).comp_fst
      exact hkm.mul (hhm.mul hφm)
    · have hmem : ∀ᵐ p ∂(volume.restrict unitDisk).prod (volume.restrict unitDisk),
          p ∈ unitDisk ×ˢ unitDisk := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)
      filter_upwards [hmem] with ⟨x, y⟩ ⟨hx, hy⟩
      have hkb : ‖k x y‖ ≤ K := hp0.2 ⟨subset_closure hx, subset_closure hy⟩
      rw [norm_mul, norm_mul]
      calc ‖k x y‖ * (‖h y‖ * ‖φ x‖)
          ≤ K * (‖h y‖ * ‖φ x‖) := mul_le_mul_of_nonneg_right hkb (by positivity)
        _ = K * ‖φ x‖ * ‖h y‖ := by ring
  calc ∫ x in unitDisk, (∫ y in unitDisk, k x y * h y) * φ x
      = ∫ x in unitDisk, ∫ y in unitDisk, k x y * (h y * φ x) :=
        setIntegral_congr_fun measurableSet_ball fun x _ => by
          rw [← integral_mul_const]
          exact setIntegral_congr_fun measurableSet_ball fun y _ => by ring
    _ = ∫ y in unitDisk, ∫ x in unitDisk, k x y * (h y * φ x) :=
        integral_integral_swap hprod
    _ = ∫ y in unitDisk, h y * (∫ x in unitDisk, k y x * φ x) :=
        setIntegral_congr_fun measurableSet_ball fun y hy => by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_ball fun x hx => by
            rw [hks x hx y hy]; ring

private theorem s5_diskSol_groundState_sym {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IntegrableOn h unitDisk volume) :
    ∫ x in unitDisk, s5_diskSol h x 1 * s3_groundState x =
      Real.exp (-diskFirstEigenvalue) * ∫ x in unitDisk, h x * s3_groundState x := by
  have hφc : ContinuousOn s3_groundState (closure unitDisk) :=
    s3_groundState_contDiff.continuous.continuousOn
  obtain ⟨hkc, hks⟩ := s5_diskKer_one_cont_sym
  calc ∫ x in unitDisk, s5_diskSol h x 1 * s3_groundState x
      = ∫ x in unitDisk, (∫ y in unitDisk, s5_diskKer 1 x y * h y) * s3_groundState x :=
        setIntegral_congr_fun measurableSet_ball fun x hx => by
          rw [s5_diskSol_ker hh one_pos (subset_closure hx)]
    _ = ∫ y in unitDisk, h y * (∫ x in unitDisk, s5_diskKer 1 y x * s3_groundState x) :=
        s5_kernel_fubini hkc hks hh hφc
    _ = Real.exp (-diskFirstEigenvalue) * ∫ y in unitDisk, h y * s3_groundState y := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
        rw [← s5_diskSol_ker (s5_icl hφc) one_pos (subset_closure hy),
          s5_groundState_mode1 y (subset_closure hy)]; ring

private theorem s5_fixed_to_sim
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg : IsSmoothConformalMap g D) (h : HasContinuousFixedTimeIntertwiner D g 1) :
    IsEuclideanSimilarity g := by
  obtain ⟨F, hFc, hF⟩ := h
  have : CompactSpace (closure D) :=
    isCompact_iff_compactSpace.1 (s1_isCompact_closure hg)
  obtain ⟨emb, he0, hemb, heae⟩ := s5_emb_exists hg
  have hφd := s3_groundState_contDiff
  have hφm : MemLp s3_groundState 2 (volume.restrict unitDisk) :=
    s5_mcl 2 hφd.continuous.continuousOn
  let q₀ : Lp ℝ 2 (volume.restrict unitDisk) := hφm.toLp s3_groundState
  let ℓ : C(closure D, ℝ) → ℝ := fun w =>
    Real.exp diskFirstEigenvalue * inner ℝ q₀ (F (emb w))
  have hℓc : ContinuousAt ℓ 0 := by
    have hFc0 : ContinuousAt F (emb 0) := he0.symm ▸ hFc.continuousAt
    exact continuousAt_const.mul (continuousAt_const.inner (hFc0.comp hemb))
  have hact : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, IntegrableOn f D volume →
      ∀ w : C(closure D, ℝ), (∀ y : closure D, w y = s5_domSol D g hg f y.1 1) →
        ℓ w = ∫ x in unitDisk, f (g x) * s3_groundState x := by
    intro f hf w hw
    have hfg : IntegrableOn (f ∘ g) unitDisk volume := s5_icomp hg hf
    have hu := s5_domSol_isSol hg hf
    have hv := s5_diskSol_isSol hfg
    have hsc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => (x, (1 : ℝ))) :=
      continuous_id.prodMk continuous_const
    have hv₂m : MemLp (fun x => s5_diskSol (f ∘ g) x 1) 2 (volume.restrict unitDisk) :=
      s5_mcl 2 (hv.1.comp hsc1.continuousOn
        fun x hx => Set.mk_mem_prod hx (Set.mem_Ioi.2 one_pos))
    let qv : Lp ℝ 2 (volume.restrict unitDisk) := hv₂m.toLp (fun x => s5_diskSol (f ∘ g) x 1)
    have hfe : F (emb w) = qv := hF f hf _ _ hu hv (emb w) qv
      (by filter_upwards [heae w] with y ⟨hy, h1⟩; rw [h1, hw ⟨y, hy⟩])
      hv₂m.coeFn_toLp
    have hinner : inner ℝ q₀ qv =
        ∫ x in unitDisk, s5_diskSol (f ∘ g) x 1 * s3_groundState x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφm.coeFn_toLp, hv₂m.coeFn_toLp] with x h1 h2
      dsimp only [q₀, qv]; simp [h1, h2]
    have hsym := s5_diskSol_groundState_sym hfg
    calc ℓ w = Real.exp diskFirstEigenvalue * inner ℝ q₀ qv :=
          congrArg (fun z => Real.exp diskFirstEigenvalue * inner ℝ q₀ z) hfe
      _ = Real.exp diskFirstEigenvalue *
            ∫ x in unitDisk, s5_diskSol (f ∘ g) x 1 * s3_groundState x :=
          congrArg (fun r => Real.exp diskFirstEigenvalue * r) hinner
      _ = Real.exp diskFirstEigenvalue *
            (Real.exp (-diskFirstEigenvalue) * ∫ x in unitDisk, f (g x) * s3_groundState x) :=
          congrArg (fun r => Real.exp diskFirstEigenvalue * r) hsym
      _ = ∫ x in unitDisk, f (g x) * s3_groundState x := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  obtain ⟨C, hC, hdec⟩ := s5_ell_decay hg one_pos hℓc hφd.continuous.continuousOn hact
  obtain ⟨a, ha, hfr⟩ := s3_groundState_fderiv_frontier
  refine s5_sim_of_decay hg one_pos hC hφd.continuous.continuousOn
    (hφd.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)) s3_groundState_frontier
    (continuous_const.mul hφd.continuous).continuousOn
    ((contDiff_const.mul hφd).contDiffOn.of_le (WithTop.coe_le_coe.2 le_top))
    (fun ζ hζ => by simp [s3_groundState_frontier ζ hζ])
    (fun x _ => s3_groundState_laplacian x) (fun ζ hζ d hd => ?_) hdec
  have hζ1 : ‖ζ‖ = 1 := by
    simpa [unitDisk, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] using hζ
  have hd0 : HasDerivAt (fun r : ℝ => s3_groundState (r • ζ)) a 1 := by
    have hφ1 : ContDiff ℝ 1 s3_groundState := hφd.of_le (WithTop.coe_le_coe.2 le_top)
    have h1 := HasFDerivAt.comp_hasDerivAt (1 : ℝ)
      (by simpa only [one_smul] using (hφ1.differentiable one_ne_zero ζ).hasFDerivAt)
      ((hasDerivAt_id' (1 : ℝ)).smul_const ζ)
    rw [Function.comp_def] at h1
    refine h1.congr_deriv ?_
    rw [one_smul, hfr ζ hζ ζ, real_inner_self_eq_norm_sq, hζ1]; ring
  have hsl : Tendsto (fun r : ℝ => (s3_groundState (r • ζ) - 0) / (r - 1)) (𝓝[<] 1) (𝓝 a) := by
    have h0 := hd0.hasDerivWithinAt (s := Set.Iio 1)
    rw [hasDerivWithinAt_iff_tendsto_slope,
      Set.sdiff_singleton_eq_self (fun h : (1 : ℝ) ∈ Set.Iio 1 => lt_irrefl (1 : ℝ) h)] at h0
    refine h0.congr' (eventually_of_mem self_mem_nhdsWithin fun r (_ : r < 1) => ?_)
    simp only [slope_def_field, one_smul, s3_groundState_frontier ζ hζ]
  rwa [tendsto_nhds_unique hd hsl]
theorem mathoverflow_272224_disproof :
    ¬ (∀ t : ℝ, 0 < t →
      ∀ (D : Set (EuclideanSpace ℝ (Fin 2)))
        (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        IsSmoothConformalMap g D →
        volume D = volume unitDisk →
        HasContinuousFixedTimeIntertwiner D g t) := by
  intro hall
  obtain ⟨hg, hvol, hns⟩ := s1_limacon_isSmoothConformal
    (α := 1 / 4) (by norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num)
  exact hns (s5_fixed_to_sim hg (hall 1 one_pos _ _ hg hvol))
end
end Mathoverflow272224

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272224.main) :=
  Mathoverflow272224.mathoverflow_272224_disproof
