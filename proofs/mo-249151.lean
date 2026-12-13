import OMAStatements.S_mo_249151
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A nonzero covector cannot achieve a maximum in the interior. This gives a
canonical unit normal for a strictly convex indicatrix. Linear changes of
variables transform both the support problem and its body volume. Finally
the Riemannian case is the pullback of the Euclidean one in each fiber.
-/

namespace FinslerMean

open OMA.S_mo_249151 Metric Set MeasureTheory Filter
open scoped Topology Classical InnerProductSpace

variable {n : ℕ} {f : Vec n → ℝ} {p : Covec n}

private lemma inside (hf : Gauge f) {v : Vec n} (hv : f v < 1) :
    v ∈ interior (body f) := by
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset ((isOpen_lt hf.1 continuous_const).mem_nhds hv)
    (fun x (h : f x < 1) => show f x ≤ 1 from h.le)

private lemma pos_measure {s : Set (Vec n)} (hi : (interior s).Nonempty) (hc : IsCompact s) :
    0 < volume.real s := by
  apply ENNReal.toReal_pos _ hc.measure_lt_top.ne
  exact ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)).ne'

private lemma ball_pos (n : ℕ) : 0 < volume.real (closedBall (0 : Vec n) 1) := by
  apply pos_measure _ (isCompact_closedBall _ _)
  exact ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩

private lemma not_inside (hp : p ≠ 0) {v : Vec n} (hs : Supports f p v) :
    v ∉ interior (body f) := by
  intro hi
  have hm : IsMaxOn p (body f) v := isMaxOn_iff.mpr hs.2
  have hzero := (hm.isLocalMax (mem_interior_iff_mem_nhds.mp hi)).fderiv_eq_zero
  exact hp (p.fderiv.symm.trans hzero)

private lemma unique (hf : Gauge f) (hp : p ≠ 0) {v w : Vec n}
    (hv : Supports f p v) (hw : Supports f p w) : v = w := by
  by_contra hne
  have hi := hf.2.2.2.2 hv.1 hw.1 hne (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  apply not_inside hp _ hi
  refine ⟨interior_subset hi, ?_⟩
  intro z hz
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith [hv.2 z hz, hw.2 z hz]

private lemma selected (hf : Gauge f) (hp : p ≠ 0) : Supports f p (normal f p) := by
  have hz : (0 : Vec n) ∈ body f := by
    change f 0 ≤ 1
    rw [hf.2.1]
    exact zero_le_one
  obtain ⟨v, hv, hm⟩ := hf.2.2.2.1.exists_isMaxOn ⟨0, hz⟩ p.continuous.continuousOn
  have h : p ≠ 0 ∧ ∃ v, Supports f p v := ⟨hp, v, hv, isMaxOn_iff.mp hm⟩
  rw [normal, dif_pos h]
  exact h.2.choose_spec

private lemma zero_normal (f : Vec n → ℝ) : normal f 0 = 0 := by
  simp [normal]

private lemma first (n : ℕ) (f : Vec n → ℝ) (hf : Gauge f) :
    0 < density f ∧ ∀ p : Covec n, p ≠ 0 → f (normal f p) = 1 ∧
      ∀ v, Supports f p v ↔ v = normal f p := by
  have hi : (0 : Vec n) ∈ interior (body f) := inside hf (by rw [hf.2.1]; exact zero_lt_one)
  refine ⟨div_pos (ball_pos n) (pos_measure ⟨0, hi⟩ hf.2.2.2.1), ?_⟩
  intro p hp
  have hs := selected hf hp
  exact ⟨le_antisymm hs.1 (le_of_not_gt (fun h => not_inside hp hs (inside hf h))),
    fun _ => ⟨fun h => unique hf hp h hs, fun h => h.symm ▸ hs⟩⟩

private lemma pull_gauge (hf : Gauge f) (A : Frame n) : Gauge (f ∘ A) := by
  refine ⟨hf.1.comp A.continuous, by simp [hf.2.1], ?_, ?_, ?_⟩
  · intro t ht v
    simp only [Function.comp_apply, map_smul, hf.2.2.1 t ht]
  · exact A.toHomeomorph.isCompact_preimage.mpr hf.2.2.2.1
  · exact hf.2.2.2.2.linear_preimage A.toLinearEquiv.toLinearMap A.continuous A.injective

private lemma pull_density (f : Vec n → ℝ) (A : Frame n) :
    density (f ∘ A) = |LinearMap.det A.toLinearEquiv.toLinearMap| * density f := by
  have hm : volume.real (body (f ∘ A)) =
      |LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹ * volume.real (body f) := by
    have hd := A.toLinearEquiv.isUnit_det'.ne_zero
    have he := Measure.addHaar_preimage_linearMap volume hd (body f)
    change volume (body (f ∘ A)) = _ at he
    rw [Measure.real_def, he, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_inv, Measure.real_def]
  rw [density, density, hm, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
  ring

private lemma pull_normal (hf : Gauge f) (A : Frame n) (p : Covec n) :
    A (normal (f ∘ A) (p.comp A.toContinuousLinearMap)) = normal f p := by
  by_cases hp : p = 0
  · simp [hp, zero_normal]
  have hn : p.comp A.toContinuousLinearMap ≠ 0 := by
    intro he
    apply hp
    ext x
    obtain ⟨y, rfl⟩ := A.surjective x
    exact DFunLike.congr_fun he y
  have hs := selected (pull_gauge hf A) hn
  refine unique hf hp ⟨hs.1, ?_⟩ (selected hf hp)
  intro w hw
  obtain ⟨y, rfl⟩ := A.surjective w
  exact hs.2 y hw

private lemma norm_body (n : ℕ) : body (fun v : Vec n => ‖v‖) = closedBall (0 : Vec n) 1 := by
  ext v
  exact mem_closedBall_zero_iff.symm

private lemma norm_gauge (n : ℕ) : Gauge (fun v : Vec n => ‖v‖) := by
  refine ⟨continuous_norm, norm_zero, ?_, ?_, ?_⟩
  · intro t ht v
    change ‖t • v‖ = t * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg ht]
  · rw [norm_body]
    exact isCompact_closedBall _ _
  · rw [norm_body]
    exact strictConvex_closedBall ℝ _ _

private lemma norm_normal (p : Covec n) :
    normal (fun v : Vec n => ‖v‖) p =
      let z := (InnerProductSpace.toDual ℝ (Vec n)).symm p
      ‖z‖⁻¹ • z := by
  by_cases hp : p = 0
  · simp [hp, zero_normal]
  let z := (InnerProductSpace.toDual ℝ (Vec n)).symm p
  have hz : z ≠ 0 := by
    intro he
    apply hp
    exact (InnerProductSpace.toDual ℝ (Vec n)).symm.injective (he.trans (map_zero _).symm)
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have he (w : Vec n) : p w = ⟪z,w⟫_ℝ := InnerProductSpace.toDual_symm_apply.symm
  apply unique (norm_gauge n) hp (selected (norm_gauge n) hp)
  constructor
  · change ‖‖z‖⁻¹ • z‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  · intro w hw
    change p w ≤ p (‖z‖⁻¹ • z)
    rw [he w, he, real_inner_smul_right, real_inner_self_eq_norm_mul_norm,
      ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm z w).trans
      (mul_le_of_le_one_right hn.le hw))

private lemma r_density (L : Frame n) : density (rNorm L) = rDensity L := by
  have h1 : density (fun v : Vec n => ‖v‖) = 1 := by
    rw [density, norm_body, div_self (ball_pos n).ne']
  let A := L.toLinearEquiv.toLinearMap
  have hs : A.normDet ^ 2 = LinearMap.det (A.adjoint ∘ₗ A) := by
    simpa using A.normDet_sq
  change density ((fun v : Vec n => ‖v‖) ∘ L) = Real.sqrt (LinearMap.det (A.adjoint ∘ₗ A))
  rw [pull_density, h1, mul_one, ← hs, LinearMap.normDet_eq_abs_det,
    Real.sqrt_sq (abs_nonneg _)]

private lemma r_normal (L : Frame n) (p : Covec n) : normal (rNorm L) p = rNormal L p := by
  let q := p.comp L.symm.toContinuousLinearMap
  have hq : q.comp L.toContinuousLinearMap = p := by
    ext v
    change p (L.symm (L v)) = p v
    rw [L.symm_apply_apply]
  have he := pull_normal (norm_gauge n) L q
  rw [hq, norm_normal] at he
  apply L.injective
  rw [rNormal, L.apply_symm_apply]
  exact he

private lemma mean (n : ℕ) (_hn : 2 ≤ n) (F : Vec n → Vec n → ℝ) (L : Vec n → Frame n)
    (ρ : Vec n → ℝ) (x : Vec n) (h : ∀ᶠ y in 𝓝 x, F y = rNorm (L y)) :
    meanF F ρ x = meanR L ρ x := by
  have hflux : (fun y => density (F y) • normal (F y) (fderiv ℝ ρ y)) =ᶠ[𝓝 x]
      (fun y => rDensity (L y) • rNormal (L y) (fderiv ℝ ρ y)) := by
    filter_upwards [h] with y hy
    rw [hy, r_density, r_normal]
  have hx : F x = rNorm (L x) := h.self_of_nhds
  rw [meanF, meanR, divergence, divergence, hflux.fderiv_eq, hx, r_density]

end FinslerMean

open FinslerMean in
theorem OMA.solution : type_of% @OMA.S_mo_249151.main := by
  exact ⟨first, fun _ f A hf => ⟨pull_gauge hf A, pull_density f A, pull_normal hf A⟩,
    fun n L => ⟨pull_gauge (norm_gauge n) L, r_density L, r_normal L⟩, mean⟩
