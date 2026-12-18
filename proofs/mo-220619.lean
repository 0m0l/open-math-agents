import OMAStatements.S_mo_220619

/-!
# MO 220619: odd spheres have embeddings with the tangential fixed-point property

The embedding is e(t, a) = (a + A(t) u, η(c - t) a, η(t - d) a) in three blocks, where
η(s) = exp(-1/s) for s > 0, c = -3/4, d = -1/2, and A is a flat cutoff with A' ≤ 1/4.
It is a smooth embedding, and its tangent directions at x and at the reflection
σ(t, a) = (t, -a) agree. A Stokes argument on a cube shows σ is not homotopic to the
identity on S^(2n+1). Two normalized straight-line homotopies then show that every
continuous f has a point x with f x = x or f x = σ x, which gives the property.
-/

-- ===== reflection is not homotopic to the identity =====

section
open Metric
open scoped unitInterval
namespace SphereCoincidence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev S (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

omit [NormedSpace ℝ E] in
private lemma norm_one (x : S E) : ‖(x : E)‖ = 1 := by
  exact mem_sphere_zero_iff_norm.mp x.property

private def antipose {X : Type*} [TopologicalSpace X] (f : C(X, S E)) : C(X, S E) where
  toFun x := -(f x)
  continuous_toFun := continuous_neg.comp f.continuous

private theorem avoid_homotopy {X : Type*} [TopologicalSpace X] (g f : C(X, S E))
    (h : ∀ x, g x ≠ f x) : g.Homotopic (antipose f) := by
  let w (p : unitInterval × X) : E :=
    (1 - (p.1 : ℝ)) • (g p.2 : E) - (p.1 : ℝ) • (f p.2 : E)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hn (p : unitInterval × X) : w p ≠ 0 := by
    intro hz
    have he := sub_eq_zero.mp hz
    change (1 - (p.1 : ℝ)) • (g p.2 : E) = (p.1 : ℝ) • (f p.2 : E) at he
    have ht := congrArg norm he
    simp only [norm_smul, Real.norm_eq_abs, norm_one, mul_one,
      abs_of_nonneg (sub_nonneg.mpr p.1.property.2), abs_of_nonneg p.1.property.1] at ht
    have ht' : (p.1 : ℝ) = 1 / 2 := by linarith
    rw [ht'] at he
    have htwice := congrArg (fun x : E => (2:ℝ) • x) he
    simp only [smul_smul] at htwice
    norm_num at htwice
    exact h p.2 (Subtype.ext htwice)
  refine ⟨{ toFun := fun p => ⟨NormedSpace.normalize (w p), ?_⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · simpa [mem_sphere, dist_zero_right] using NormedSpace.norm_normalize (hn _)
  · exact (((hw.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (hn p))).smul hw)).subtype_mk _
  · intro x
    apply Subtype.ext
    simp [w, NormedSpace.normalize_eq_self_of_norm_eq_one (norm_one (g x))]
  · intro x
    apply Subtype.ext
    simp [w, antipose, NormedSpace.normalize_eq_self_of_norm_eq_one (norm_one (f x))]

theorem coincidence_of_not_homotopic (twist f : C(S E, S E))
    (htwist : ¬ (ContinuousMap.id (S E)).Homotopic twist) :
    ∃ x, f x = x ∨ f x = twist x := by
  by_contra! h
  apply htwist
  exact (avoid_homotopy (ContinuousMap.id _) f (fun x => (h x).1.symm)).trans
    (avoid_homotopy twist f (fun x => (h x).2.symm)).symm

end SphereCoincidence

open scoped EuclideanSpace
namespace SphereCoincidence

abbrev Ambient (m : ℕ) := EuclideanSpace ℝ (Fin (m+1))
abbrev UnitSphere (m : ℕ) := Metric.sphere (0 : Ambient m) 1
noncomputable def axis (m : ℕ) : Ambient m := EuclideanSpace.single 0 1
noncomputable def twistLinear (m : ℕ) : Ambient m ≃ₗᵢ[ℝ] Ambient m :=
  (Submodule.span ℝ {axis m}).reflection

noncomputable def twistSphere (m : ℕ) : C(UnitSphere m, UnitSphere m) where
  toFun x := ⟨twistLinear m (x : Ambient m), mem_sphere_zero_iff_norm.mpr <|
    (twistLinear m).norm_map _ |>.trans (mem_sphere_zero_iff_norm.mp x.property)⟩
  continuous_toFun := by fun_prop

theorem twist_det (n : ℕ) : LinearMap.det (twistLinear (2*n+1)).toLinearMap = -1 := by
  have hv : axis (2*n+1) ≠ 0 := by simp [axis]
  rw [twistLinear, Submodule.det_reflection, Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2*n+1) hv]
  simp [pow_succ, pow_mul]

end SphereCoincidence
namespace SphereCoincidence

theorem twist_apply (m : ℕ) (x : Ambient m) (i : Fin (m+1)) :
    twistLinear m x i = if i = 0 then x i else -x i := by
  rw [twistLinear, Submodule.reflection_singleton_apply]
  by_cases hi : i = 0
  · subst i
    simp [axis, EuclideanSpace.inner_single_left,
      PiLp.sub_apply, two_smul, PiLp.add_apply]
  · simp [axis, hi, PiLp.sub_apply,
      two_smul, PiLp.add_apply]

theorem oddSphere_coincidence (n : ℕ)
    (hTwist : ¬ (ContinuousMap.id (UnitSphere (2*n+1))).Homotopic (twistSphere (2*n+1)))
    (f : UnitSphere (2*n+1) → UnitSphere (2*n+1)) (hf : Continuous f) :
    ∃ x, f x = x ∨ f x = twistSphere (2*n+1) x :=
  coincidence_of_not_homotopic (twistSphere (2*n+1)) ⟨f, hf⟩ hTwist

end SphereCoincidence
end

section
open Set MeasureTheory
open scoped BigOperators

namespace OddSphereBox

abbrev Coord (n : ℕ) := Fin n → ℝ
abbrev Form (n : ℕ) := Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ
def axis {n : ℕ} (i : Fin n) : Coord n := Pi.single i 1

variable {n : ℕ}

noncomputable def component (α : Form n) (i : Fin (n+1)) (x : Coord (n+1)) : ℝ :=
  ((-1 : ℤ)^i.val) • α x (i.removeNth axis)

noncomputable def faceIntegral (α : Form n) (a b : Coord (n+1)) (i : Fin (n+1))
    (height : ℝ) : ℝ :=
  ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), component α i (i.insertNth height y)

private theorem evalDiff {α : Form n} {x : Coord (n+1)}
    (h : DifferentiableAt ℝ α x) (i : Fin (n+1)) :
    DifferentiableAt ℝ (fun y => α y (i.removeNth axis)) x :=
  (ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth axis)).differentiableAt.comp x h

theorem componentDiff {α : Form n} {x : Coord (n+1)}
    (h : DifferentiableAt ℝ α x) (i : Fin (n+1)) :
    DifferentiableAt ℝ (component α i) x :=
  (evalDiff h i).const_smul ((-1 : ℤ)^i.val)

theorem extDeriv_eq_divergence {α : Form n} {x : Coord (n+1)}
    (h : DifferentiableAt ℝ α x) :
    extDeriv α x axis = ∑ i, fderiv ℝ (component α i) x (axis i) := by
  rw [extDeriv_apply h]
  apply Finset.sum_congr rfl
  intro i _
  exact (congrArg (fun L : Coord (n+1) →L[ℝ] ℝ => L (axis i))
    (((evalDiff h i).hasFDerivAt.const_smul ((-1 : ℤ)^i.val)).fderiv)).symm

theorem box_stokes (α : Form n) (a b : Coord (n+1)) (hab : a ≤ b)
    (hd : Differentiable ℝ α) (hi : IntegrableOn (fun x => extDeriv α x axis) (Icc a b)) :
    (∫ x in Icc a b, extDeriv α x axis) =
      ∑ i, (faceIntegral α a b i (b i) - faceIntegral α a b i (a i)) := by
  simp_rw [extDeriv_eq_divergence (hd _)] at hi ⊢
  exact integral_divergence_of_hasFDerivAt_off_countable' a b hab (component α)
    (fun i x => fderiv ℝ (component α i) x) ∅ countable_empty
    (fun i => (show Differentiable ℝ (component α i) from fun x => componentDiff (hd x) i).continuous.continuousOn)
    (fun x _ i => (componentDiff (hd x) i).hasFDerivAt) hi

theorem closed_box_flux (α : Form n) (a b : Coord (n+1)) (hab : a ≤ b)
    (hd : Differentiable ℝ α) (hc : ∀ x ∈ Icc a b, extDeriv α x axis = 0) :
    ∑ i, (faceIntegral α a b i (b i) - faceIntegral α a b i (a i)) = 0 := by
  have he : Set.EqOn (fun x => extDeriv α x axis) (fun _ => (0 : ℝ)) (Icc a b) := hc
  have hae := MeasureTheory.ae_restrict_mem (μ := volume) (s := Icc a b) measurableSet_Icc
  have he' : (fun x => extDeriv α x axis) =ᵐ[volume.restrict (Icc a b)] (fun _ => 0) :=
    hae.mono he
  rw [← box_stokes α a b hab hd ((integrable_zero _ _ _).congr he'.symm),
    integral_congr_ae he', integral_zero]

theorem time_face_eq (α : Form n) (a b : Coord (n+1)) (hab : a ≤ b)
    (hd : Differentiable ℝ α) (hc : ∀ x ∈ Icc a b, extDeriv α x axis = 0)
    (hs : ∀ i : Fin (n+1), i ≠ 0 →
      faceIntegral α a b i (b i) = faceIntegral α a b i (a i)) :
    faceIntegral α a b 0 (b 0) = faceIntegral α a b 0 (a 0) := by
  have H := closed_box_flux α a b hab hd hc
  rw [Finset.sum_eq_single (0 : Fin (n+1)) (fun i _ hi => sub_eq_zero.mpr (hs i hi))
    (by simp)] at H
  exact sub_eq_zero.mp H

end OddSphereBox
end

section
open Set MeasureTheory
namespace OddSphereBox

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev TopForm (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E → E [⋀^Fin n]→L[ℝ] ℝ

noncomputable def pull (ω : TopForm n E) (G : Coord (n+1) → E) : Form n :=
  fun x => (ω (G x)).compContinuousLinearMap (fderiv ℝ G x)

theorem top_closed [FiniteDimensional ℝ E] (dimE : Module.finrank ℝ E = n) (ω : TopForm n E) (y : E) : extDeriv ω y = 0 := by
  ext v
  apply (extDeriv ω y).toAlternatingMap.map_linearDependent
  intro h
  have hn := h.fintype_card_le_finrank
  simp [dimE] at hn

theorem pull_closed [FiniteDimensional ℝ E] (dimE : Module.finrank ℝ E = n) (ω : TopForm n E) (G : Coord (n+1) → E)
    (hω : Differentiable ℝ ω) (hG : ContDiff ℝ 2 G) (x : Coord (n+1)) :
    extDeriv (pull ω G) x = 0 := by
  unfold pull
  rw [extDeriv_pullback (hω _) hG.contDiffAt (by simp), top_closed dimE]
  rfl

theorem pull_diff (ω : TopForm n E) (G : Coord (n+1) → E)
    (hω : Differentiable ℝ ω) (hG : ContDiff ℝ 2 G) : Differentiable ℝ (pull ω G) := by
  intro x
  apply DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap
  · exact (hω _).comp x (hG.differentiable (by decide) x)
  · exact ((hG.fderiv_right (m := 1) (by norm_num)).differentiable (by decide)) x

theorem pull_face_zero (ω : TopForm n E) (G : Coord (n+1) → E)
    (a b : Coord (n+1)) (i : Fin (n+1)) (h : ℝ)
    (hz : ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove), ω (G (i.insertNth h y)) = 0) :
    faceIntegral (pull ω G) a b i h = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  simp [component, pull, hz y hy, ContinuousAlternatingMap.compContinuousLinearMap_apply]

theorem pull_time_face_eq [FiniteDimensional ℝ E] (dimE : Module.finrank ℝ E = n)
    (ω : TopForm n E) (G : Coord (n+1) → E)
    (hω : Differentiable ℝ ω) (hG : ContDiff ℝ 2 G)
    (a b : Coord (n+1)) (hab : a ≤ b)
    (hs : ∀ i : Fin (n+1), i ≠ 0 → ∀ h ∈ ({a i, b i} : Set ℝ),
      ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove), ω (G (i.insertNth h y)) = 0) :
    faceIntegral (pull ω G) a b 0 (b 0) = faceIntegral (pull ω G) a b 0 (a 0) := by
  apply time_face_eq _ _ _ hab (pull_diff ω G hω hG)
  · intro x _
    simp [pull_closed dimE ω G hω hG]
  · intro i hi
    rw [pull_face_zero ω G a b i _ (hs i hi _ (by simp)),
      pull_face_zero ω G a b i _ (hs i hi _ (by simp))]

end OddSphereBox
end

section
noncomputable section
open scoped ContDiff
namespace CubeCylinder

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def correct (P : ℝ × X → V) (a b : X → V) (z : ℝ × X) : V :=
  P z + (1 - z.1) • (a z.2 - P (0, z.2)) + z.1 • (b z.2 - P (1, z.2))

@[simp] theorem correct_zero (P : ℝ × X → V) (a b : X → V) (x : X) :
    correct P a b (0, x) = a x := by simp [correct]

@[simp] theorem correct_one (P : ℝ × X → V) (a b : X → V) (x : X) :
    correct P a b (1, x) = b x := by simp [correct]

theorem correct_error (P F : ℝ × X → V) (a b : X → V) (t : ℝ) (x : X) (ε : ℝ)
    (ht : t ∈ Set.Icc 0 1) (h : ‖P (t,x) - F (t,x)‖ ≤ ε)
    (h₀ : ‖a x - P (0,x)‖ ≤ ε) (h₁ : ‖b x - P (1,x)‖ ≤ ε) :
    ‖correct P a b (t,x) - F (t,x)‖ ≤ 2 * ε := by
  have heq : correct P a b (t,x) - F (t,x) =
      (P (t,x) - F (t,x)) + (1-t) • (a x - P (0,x)) + t • (b x - P (1,x)) := by
    unfold correct
    dsimp
    abel
  rw [heq]
  calc
    _ ≤ (‖P (t,x)-F (t,x)‖ + ‖(1-t) • (a x-P (0,x))‖) + ‖t • (b x-P (1,x))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ε + (1-t) * ε + t * ε := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
        abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact add_le_add (add_le_add h (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht.2)))
        (mul_le_mul_of_nonneg_left h₁ ht.1)
    _ = _ := by ring

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem smoothCylinder (F : ℝ × X → V) (hF : Continuous F)
    (a b : X →L[ℝ] V) (h₀ : ∀ x, F (0,x) = a x) (h₁ : ∀ x, F (1,x) = b x) :
    ∃ G : ℝ × X → V, ContDiff ℝ ∞ G ∧
      (∀ x, G (0,x) = a x) ∧ (∀ x, G (1,x) = b x) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x, ‖G (t,x) - F (t,x)‖ ≤ 1/4) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x, 1 ≤ ‖F (t,x)‖ → 1/2 < ‖G (t,x)‖) := by
  obtain ⟨P,hP,happrox,-⟩ := hF.exists_contDiff_approx ⊤
    (ε := fun _ => (1/8:ℝ)) continuous_const (by intro; norm_num)
  have hdist (z : ℝ × X) : ‖P z - F z‖ ≤ 1/8 := by
    simpa [dist_eq_norm] using (happrox z).le
  have herr (t : ℝ) (ht : t ∈ Set.Icc 0 1) (x : X) :
      ‖correct P a b (t,x) - F (t,x)‖ ≤ 1/4 := by
    have e := correct_error P F a b t x (1/8) ht (hdist _)
      (by rw [← h₀ x, norm_sub_rev]; exact hdist _) (by rw [← h₁ x, norm_sub_rev]; exact hdist _)
    linarith
  refine ⟨correct P a b, ?_, correct_zero P a b, correct_one P a b, herr, ?_⟩
  · unfold correct
    fun_prop
  · intro t ht x hx
    have h := norm_sub_norm_le (F (t,x)) (correct P a b (t,x))
    rw [norm_sub_rev] at h
    linarith [herr t ht x]

end CubeCylinder
end
noncomputable section
open Set Metric
namespace CubeCylinder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := sphere (0:E) 1
abbrev Time := Icc (0:ℝ) 1
def clip : ℝ → Time := projIcc 0 1 zero_le_one

def direction (x : E) (hx : x ≠ 0) : UnitSphere E :=
  ⟨NormedSpace.normalize x, by simpa [mem_sphere, dist_zero_right] using NormedSpace.norm_normalize hx⟩

def radial (H : Time × UnitSphere E → UnitSphere E) (z : ℝ × E) : E :=
  by classical exact if hx : z.2 = 0 then 0 else ‖z.2‖ • (H (clip z.1, direction z.2 hx) : E)

theorem radial_norm (H : Time × UnitSphere E → UnitSphere E) (z : ℝ × E) :
    ‖radial H z‖ = ‖z.2‖ := by
  unfold radial
  split_ifs with hx
  · simp [hx]
  · have h := (H (clip z.1, direction z.2 hx)).property
    simp only [mem_sphere, dist_zero_right] at h
    simp [norm_smul, h]

theorem radial_continuous (H : Time × UnitSphere E → UnitSphere E) (hH : Continuous H) :
    Continuous (radial H) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z.2 = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro y hy
    have hzero : radial H z = 0 := by simp [radial, hz]
    rw [hzero, dist_zero_right, radial_norm]
    exact lt_of_le_of_lt (by simpa [hz] using (show dist y.2 z.2 ≤ dist y z from le_max_right _ _)) hy
  · let U : Set (ℝ × E) := {y | y.2 ≠ 0}
    have ho : IsOpen U := isOpen_ne_fun continuous_snd continuous_const
    apply ContinuousWithinAt.continuousAt (s := U) _ (ho.mem_nhds hz)
    suffices h : ContinuousOn (radial H) U from h z hz
    rw [continuousOn_iff_continuous_domRestrict]
    let dir : U → UnitSphere E := fun y => direction y.val.2 y.property
    have hd : Continuous dir := by
      apply Continuous.subtype_mk
      exact (((continuous_snd.comp continuous_subtype_val).norm.inv₀
        (fun y => norm_ne_zero_iff.mpr y.property)).smul (continuous_snd.comp continuous_subtype_val))
    have hc : Continuous (fun y : U => clip y.val.1) :=
      continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)
    have hp := (continuous_subtype_val.comp (hH.comp (hc.prodMk hd)))
    exact ((continuous_snd.comp continuous_subtype_val).norm.smul hp).congr
      (fun y => by have hy : y.val.2 ≠ 0 := y.property; simp [radial, hy, dir, Function.comp_def])

theorem radial_end (H : Time × UnitSphere E → UnitSphere E) (s : ℝ)
    (L : E →L[ℝ] E) (h : ∀ u, (H (clip s,u) : E) = L u) (x : E) :
    radial H (s,x) = L x := by
  by_cases hx : x = 0
  · simp [radial, hx]
  · simp only [radial, dif_neg hx, h, direction]
    rw [← L.map_smul, NormedSpace.norm_smul_normalize]
end CubeCylinder
end

noncomputable section
open scoped ContDiff
namespace CubeCylinder
abbrev Coord (n : ℕ) := Fin n → ℝ
abbrev Euclid (n : ℕ) := EuclideanSpace ℝ (Fin n)

def spatial {n : ℕ} (z : Coord (n+1)) : Euclid n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm (fun i => z i.succ)

theorem spatial_smooth {n : ℕ} : ContDiff ℝ ∞ (@spatial n) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp
  exact contDiff_pi.mpr (fun i => contDiff_apply ℝ ℝ i.succ)

theorem smoothBox {n : ℕ} (H : Time × UnitSphere (Euclid n) → UnitSphere (Euclid n))
    (hH : Continuous H) (a b : Euclid n →L[ℝ] Euclid n)
    (ha : ∀ u, (H (clip 0,u) : Euclid n) = a u)
    (hb : ∀ u, (H (clip 1,u) : Euclid n) = b u) :
    ∃ G : Coord (n+1) → Euclid n, ContDiff ℝ ∞ G ∧
      (∀ z, z 0 = 0 → G z = a (spatial z)) ∧
      (∀ z, z 0 = 1 → G z = b (spatial z)) ∧
      (∀ z, z 0 ∈ Set.Icc (0:ℝ) 1 → ‖G z - radial H (z 0, spatial z)‖ ≤ 1/4) ∧
      (∀ z, z 0 ∈ Set.Icc (0:ℝ) 1 → ∀ i : Fin n, |z i.succ| = 1 → 1/2 < ‖G z‖) := by
  obtain ⟨g, hg, h₀, h₁, he, hs⟩ := smoothCylinder (radial H) (radial_continuous H hH)
    a b (radial_end H 0 a ha) (radial_end H 1 b hb)
  refine ⟨fun z => g (z 0, spatial z), hg.comp ((contDiff_apply ℝ ℝ (0 : Fin (n+1))).prodMk spatial_smooth),
    fun z hz => by simp [hz, h₀], fun z hz => by simp [hz, h₁], fun z hz => he _ hz _, ?_⟩
  intro z ht i hi
  apply hs _ ht
  rw [radial_norm]
  have h := PiLp.norm_apply_le (spatial z) i
  change |z i.succ| ≤ ‖spatial z‖ at h
  simpa [hi] using h

end CubeCylinder
end
end

section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ContDiff
namespace CubeDensity

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Coord (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

/-- Positive on the quarter-radius ball, with closed support strictly inside radius one half. -/
def density (x : E n) : ℝ := expNegInvGlue (1/16 - ‖x‖^2)

theorem smooth : ContDiff ℝ ∞ (@density n) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem nonnegative (x : E n) : 0 ≤ density x := expNegInvGlue.nonneg _

theorem positive_zero : 0 < density (0 : E n) := by
  apply expNegInvGlue.pos_of_pos
  norm_num

theorem radial {x y : E n} (h : ‖x‖ = ‖y‖) : density x = density y := by simp [density,h]

theorem invariant (σ : E n ≃ₗᵢ[ℝ] E n) (x : E n) : density (σ x) = density x :=
  radial (σ.norm_map x)

theorem zero_of_quarter_le {x : E n} (hx : 1/4 ≤ ‖x‖) : density x = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ ‖x‖ + 1/4 by positivity)]

theorem closed_support : tsupport (@density n) ⊆ ball 0 (1/2) := by
  have h : Function.support (@density n) ⊆ closedBall 0 (1/4) := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra! h
    exact hx (zero_of_quarter_le h.le)
  exact (closure_minimal h isClosed_closedBall).trans (closedBall_subset_ball (by norm_num))

abbrev spaceEquiv (n : ℕ) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

def cube (n : ℕ) : Set (Coord n) := Icc (fun _ => -1) (fun _ => 1)

/-- Volume here is product Lebesgue measure in the exact coordinates of the time-face integral. -/
theorem cube_integral_pos (n : ℕ) :
    0 < ∫ y in cube n, density (spaceEquiv n y) := by
  let f : Coord n → ℝ := fun y => density (spaceEquiv n y)
  have hf : Continuous f := smooth.continuous.comp (spaceEquiv n).continuous
  have h0 : f 0 ≠ 0 := by simpa [f] using (positive_zero (n := n)).ne'
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (μ := (volume : Measure (Coord n))) (s := cube n) (f := f) (ae_of_all _ fun _ => nonnegative _) (hf.continuousOn.integrableOn_compact isCompact_Icc)).2
  apply Measure.measure_pos_of_mem_nhds (volume : Measure (Coord n)) (x := (0 : Coord n))
  apply inter_mem (hf.continuousAt.eventually_ne h0)
  exact pi_Icc_mem_nhds (fun _ => by norm_num) (fun _ => by norm_num)

abbrev frame (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

/-- Constant determinant form for the ordered standard orthonormal basis. -/
def determinantForm (n : ℕ) : E n [⋀^Fin n]→L[ℝ] ℝ :=
  (frame n).toBasis.det.mkContinuous 1 (by
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
    intro v
    have h := (frame n).toBasis.orientation.abs_volumeForm_apply_le v
    rw [(frame n).toBasis.orientation.volumeForm_robust (frame n) rfl] at h
    simpa [Real.norm_eq_abs] using h)

theorem determinantForm_apply (v : Fin n → E n) :
    determinantForm n v = (frame n).toBasis.det v := rfl

def form (x : E n) : E n [⋀^Fin n]→L[ℝ] ℝ := density x • determinantForm n

theorem form_smooth : ContDiff ℝ ∞ (@form n) := smooth.smul contDiff_const

theorem form_closed (x : E n) : extDeriv (@form n) x = 0 :=
  OddSphereBox.top_closed (by simp) _ x

theorem form_vanish {x : E n} (h : 1/2 ≤ ‖x‖) : form x = 0 := by
  simp [form, zero_of_quarter_le (by linarith : 1/4 ≤ ‖x‖)]

theorem form_frame (x : E n) : form x (frame n) = density x := by
  change density x * (frame n).toBasis.det (frame n).toBasis = density x
  rw [Module.Basis.det_self, mul_one]

theorem form_isometry_frame (σ : E n ≃ₗᵢ[ℝ] E n) (x : E n) :
    form (σ x) (fun i => σ (frame n i)) = density x * LinearMap.det σ.toLinearMap := by
  change density (σ x) * (frame n).toBasis.det (σ.toLinearMap ∘ (frame n).toBasis) = _
  rw [invariant, Module.Basis.det_comp, Module.Basis.det_self, mul_one]

end CubeDensity
end
end

section
noncomputable section
open OddSphereBox CubeCylinder MeasureTheory Set
namespace OddSphereTimeFace

variable {n : ℕ}
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev X (n : ℕ) := Fin n → ℝ

def basis (n : ℕ) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

def vol (n : ℕ) : V n [⋀^Fin n]→L[ℝ] ℝ where
  __ := (basis n).det
  cont := by
    change Continuous (fun v : Fin n → V n => Matrix.det (fun i j => v j i))
    fun_prop

def density (φ : V n → ℝ) : TopForm n (V n) := fun x => φ x • vol n

theorem density_diff (φ : V n → ℝ) (hφ : Differentiable ℝ φ) :
    Differentiable ℝ (density φ) := hφ.smul (differentiable_const _)

def liftCoord (n : ℕ) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

def spaceMap (n : ℕ) : X (n+1) →L[ℝ] V n :=
  (liftCoord n).toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin n => ContinuousLinearMap.proj j.succ)

theorem spaceMap_axis (j : Fin n) : spaceMap n (OddSphereBox.axis j.succ) = basis n j := by
  ext i
  change (OddSphereBox.axis j.succ) i.succ = (EuclideanSpace.basisFun (Fin n) ℝ j) i
  simp [OddSphereBox.axis, EuclideanSpace.basisFun_apply, Pi.single_apply, PiLp.single_apply]

theorem endpoint_deriv (G : X (n+1) → V n) (hG : Differentiable ℝ G)
    (L : V n →L[ℝ] V n) (h : ℝ)
    (hend : ∀ z, z 0 = h → G z = L (CubeCylinder.spatial z))
    (z : X (n+1)) (hz : z 0 = h) (j : Fin n) :
    fderiv ℝ G z (OddSphereBox.axis j.succ) = L (basis n j) := by
  let v := @OddSphereBox.axis (n+1) j.succ
  have eqline : (fun t : ℝ => G (z + t • v)) =
      fun t : ℝ => (L.comp (spaceMap n)) (z + t • v) := by
    funext t
    apply hend
    simp [v, OddSphereBox.axis, hz]
  have h₁ := (hG z).hasFDerivAt.hasLineDerivAt v
  have h₂ := (L.comp (spaceMap n)).hasFDerivAt.hasLineDerivAt (x := z) v
  change HasDerivAt (fun t : ℝ => G (z + t • v)) _ 0 at h₁
  rw [eqline] at h₁
  have H := h₁.unique h₂
  simpa [v, spaceMap_axis] using H

theorem component_endpoint (φ : V n → ℝ) (G : X (n+1) → V n) (hG : Differentiable ℝ G)
    (L : V n →L[ℝ] V n) (h : ℝ)
    (hend : ∀ z, z 0 = h → G z = L (CubeCylinder.spatial z))
    (y : X n) :
    component (pull (density φ) G) 0 ((0 : Fin (n+1)).insertNth h y) =
      φ (L (liftCoord n y)) * LinearMap.det L.toLinearMap := by
  let z : X (n+1) := (0 : Fin (n+1)).insertNth h y
  have hz : z 0 = h := by simp [z]
  have hy : CubeCylinder.spatial z = liftCoord n y := by
    ext i
    change z i.succ = y i
    simp [z, Fin.insertNth_zero']
  have hb : ((fderiv ℝ G z) ∘ ((0 : Fin (n+1)).removeNth OddSphereBox.axis)) =
      (L.toLinearMap ∘ (basis n)) := by
    funext j
    simpa [Fin.removeNth_zero, Fin.tail] using endpoint_deriv G hG L h hend z hz j
  change ((-1 : ℤ)^((0 : Fin (n+1)).val)) •
    (φ (G z) * (basis n).det ((fderiv ℝ G z) ∘ ((0 : Fin (n+1)).removeNth OddSphereBox.axis))) = _
  rw [hb, (basis n).det_comp L.toLinearMap, (basis n).det_self, hend z hz, hy]
  simp

theorem component_id (φ : V n → ℝ) (G : X (n+1) → V n) (hG : Differentiable ℝ G)
    (h₀ : ∀ z, z 0 = 0 → G z = CubeCylinder.spatial z) (y : X n) :
    component (pull (density φ) G) 0 ((0 : Fin (n+1)).insertNth 0 y) = φ (liftCoord n y) := by
  simpa using component_endpoint φ G hG (ContinuousLinearMap.id ℝ _) 0 h₀ y

theorem component_twist (k : ℕ) (φ : V ((2*k+1)+1) → ℝ)
    (G : X (((2*k+1)+1)+1) → V ((2*k+1)+1)) (hG : Differentiable ℝ G)
    (h₁ : ∀ z, z 0 = 1 → G z = SphereCoincidence.twistLinear (2*k+1) (CubeCylinder.spatial z))
    (hφ : ∀ x, φ (SphereCoincidence.twistLinear (2*k+1) x) = φ x)
    (y : X ((2*k+1)+1)) :
    component (pull (density φ) G) 0 ((0 : Fin (((2*k+1)+1)+1)).insertNth 1 y) =
      -φ (liftCoord _ y) := by
  rw [component_endpoint φ G hG (SphereCoincidence.twistLinear (2*k+1)).toContinuousLinearEquiv.toContinuousLinearMap 1 h₁ y]
  change φ (SphereCoincidence.twistLinear (2*k+1) _) * LinearMap.det (SphereCoincidence.twistLinear (2*k+1)).toLinearMap = _
  rw [SphereCoincidence.twist_det, hφ, mul_neg_one]

end OddSphereTimeFace
end
end

section
noncomputable section
open MeasureTheory Set OddSphereBox
namespace OddSphereTimeFace

variable {n : ℕ}

theorem integral_endpoint (φ : V n → ℝ) (G : X (n+1) → V n) (hG : Differentiable ℝ G)
    (L : V n →L[ℝ] V n) (h : ℝ)
    (hend : ∀ z, z 0 = h → G z = L (CubeCylinder.spatial z))
    (a b : X (n+1)) :
    faceIntegral (pull (density φ) G) a b 0 h =
      (∫ y in Icc (fun i => a i.succ) (fun i => b i.succ), φ (L (liftCoord n y))) *
        LinearMap.det L.toLinearMap := by
  unfold faceIntegral
  simp_rw [component_endpoint φ G hG L h hend]
  simpa [Function.comp_def] using
    (integral_mul_const (LinearMap.det L.toLinearMap)
      (fun y : X n => φ (L (liftCoord n y))) (μ := volume.restrict
        (Icc (fun i => a i.succ) (fun i => b i.succ))))

theorem integral_id (φ : V n → ℝ) (G : X (n+1) → V n) (hG : Differentiable ℝ G)
    (h₀ : ∀ z, z 0 = 0 → G z = CubeCylinder.spatial z) (a b : X (n+1)) :
    faceIntegral (pull (density φ) G) a b 0 0 =
      ∫ y in Icc (fun i => a i.succ) (fun i => b i.succ), φ (liftCoord n y) := by
  unfold faceIntegral
  simp_rw [component_id φ G hG h₀]
  simp [Function.comp_def]

theorem integral_twist (k : ℕ) (φ : V ((2*k+1)+1) → ℝ)
    (G : X (((2*k+1)+1)+1) → V ((2*k+1)+1)) (hG : Differentiable ℝ G)
    (h₁ : ∀ z, z 0 = 1 → G z = SphereCoincidence.twistLinear (2*k+1) (CubeCylinder.spatial z))
    (hφ : ∀ x, φ (SphereCoincidence.twistLinear (2*k+1) x) = φ x)
    (a b : X (((2*k+1)+1)+1)) :
    faceIntegral (pull (density φ) G) a b 0 1 =
      -(∫ y in Icc (fun i => a i.succ) (fun i => b i.succ), φ (liftCoord _ y)) := by
  unfold faceIntegral
  simp_rw [component_twist k φ G hG h₁ hφ]
  simp [Function.comp_def, integral_neg]

end OddSphereTimeFace
end
end

section
noncomputable section
open OddSphereBox OddSphereTimeFace MeasureTheory Set
namespace CubeSignedFaces

theorem density_eq {n : ℕ} : (@CubeDensity.form n) = density (@CubeDensity.density n) := by
  funext x
  ext v
  rfl

theorem face_id {n : ℕ} (G : X (n+1) → V n) (hG : Differentiable ℝ G)
    (h₀ : ∀ z, z 0 = 0 → G z = CubeCylinder.spatial z) (a b : X (n+1)) :
    faceIntegral (pull CubeDensity.form G) a b 0 0 =
      ∫ y in Icc (fun i => a i.succ) (fun i => b i.succ),
        CubeDensity.density (CubeDensity.spaceEquiv n y) := by
  rw [density_eq]
  exact integral_id _ G hG h₀ a b

theorem face_twist (k : ℕ) (G : X (((2*k+1)+1)+1) → V ((2*k+1)+1))
    (hG : Differentiable ℝ G)
    (h₁ : ∀ z, z 0 = 1 → G z = SphereCoincidence.twistLinear (2*k+1) (CubeCylinder.spatial z))
    (a b : X (((2*k+1)+1)+1)) :
    faceIntegral (pull CubeDensity.form G) a b 0 1 =
      -(∫ y in Icc (fun i => a i.succ) (fun i => b i.succ),
        CubeDensity.density (CubeDensity.spaceEquiv _ y)) := by
  rw [density_eq]
  exact integral_twist k _ G hG h₁ (CubeDensity.invariant _) a b

/-- The positive density integral makes the two endpoint fluxes unequal. -/
theorem endpoints_ne (k : ℕ) (G : X (((2*k+1)+1)+1) → V ((2*k+1)+1))
    (hG : Differentiable ℝ G)
    (h₀ : ∀ z, z 0 = 0 → G z = CubeCylinder.spatial z)
    (h₁ : ∀ z, z 0 = 1 → G z = SphereCoincidence.twistLinear (2*k+1) (CubeCylinder.spatial z))
    (a b : X (((2*k+1)+1)+1))
    (ha : ∀ i : Fin ((2*k+1)+1), a i.succ = -1) (hb : ∀ i : Fin ((2*k+1)+1), b i.succ = 1) :
    faceIntegral (pull CubeDensity.form G) a b 0 1 ≠
      faceIntegral (pull CubeDensity.form G) a b 0 0 := by
  rw [face_twist k G hG h₁, face_id G hG h₀, funext ha, funext hb]
  have hpos := CubeDensity.cube_integral_pos ((2*k+1)+1)
  change 0 < ∫ y in Icc (fun _ => (-1:ℝ)) (fun _ => (1:ℝ)),
    CubeDensity.density (CubeDensity.spaceEquiv ((2*k+1)+1) y) at hpos
  linarith


end CubeSignedFaces
end
end

section
open Set MeasureTheory SphereCoincidence OddSphereBox
open scoped ContDiff

namespace OddSphereIntegration

abbrev k (n : ℕ) := (2*n+1)+1
def lo (d : ℕ) : Coord (d+1) := Fin.cons 0 (fun _ => -1)
def hi (d : ℕ) : Coord (d+1) := fun _ => 1

/-- The bump worker supplies the form, its support bound, and the positive mass. -/
structure Density (d : ℕ) where
  form : TopForm d (CubeCylinder.Euclid d)
  diff : Differentiable ℝ form
  outside : ∀ x, 1/2 < ‖x‖ → form x = 0
  mass : ℝ
  positive : 0 < mass

/-- The endpoint identities refer to the very same density and mass. -/
def EndValues (n : ℕ) (D : Density (k n)) : Prop :=
  ∀ (G : Coord (k n+1) → Ambient (2*n+1)), ContDiff ℝ ∞ G →
    (∀ z, z 0 = 0 → G z = CubeCylinder.spatial z) →
    (∀ z, z 0 = 1 → G z = twistLinear (2*n+1) (CubeCylinder.spatial z)) →
    faceIntegral (pull D.form G) (lo (k n)) (hi (k n)) 0 0 = D.mass ∧
    faceIntegral (pull D.form G) (lo (k n)) (hi (k n)) 0 1 = -D.mass

theorem obstruction (n : ℕ) (D : Density (k n)) (eval : EndValues n D) :
    ¬ (ContinuousMap.id (UnitSphere (2*n+1))).Homotopic (twistSphere (2*n+1)) := by
  rintro ⟨H⟩
  have c0 : CubeCylinder.clip 0 = 0 := Subtype.ext (by simp [CubeCylinder.clip])
  have c1 : CubeCylinder.clip 1 = 1 := Subtype.ext (by simp [CubeCylinder.clip])
  obtain ⟨G, hG, h0, h1, _, hs⟩ := CubeCylinder.smoothBox H H.continuous
    (ContinuousLinearMap.id ℝ _) (twistLinear (2*n+1)).toContinuousLinearEquiv.toContinuousLinearMap
    (fun u => by rw [c0]; exact congrArg Subtype.val (H.apply_zero u))
    (fun u => by rw [c1]; exact congrArg Subtype.val (H.apply_one u))
  obtain ⟨bottom, top⟩ := eval G hG h0 h1
  have hab : lo (k n) ≤ hi (k n) := by
    intro i
    refine Fin.cases (by norm_num [lo, hi]) (fun j => ?_) i
    norm_num [lo, hi]
  have eqn := pull_time_face_eq (by simp [CubeCylinder.Euclid]) D.form G D.diff
    (hG.of_le (by decide)) _ _ hab (by
      intro i hne s hmem y hy
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hne
      apply D.outside
      refine hs _ ?_ j ?_
      · have h := hy
        have hz := And.intro (h.1 0) (h.2 0)
        have iz : Fin.insertNth (α := fun _ => ℝ) j.succ s y 0 = y 0 := by
          simpa only [Fin.succ_succAbove_zero] using
            (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j.succ s y 0)
        rw [iz]
        simpa [lo, hi, Function.comp_def] using hz
      · rcases hmem with h | h
        · simp [h, lo]
        · have h' : s = hi (k n) j.succ := h
          simp [h', hi])
  change faceIntegral _ _ _ 0 1 = faceIntegral _ _ _ 0 0 at eqn
  rw [top, bottom] at eqn
  linarith [D.positive]

end OddSphereIntegration
end

section
open Set MeasureTheory

namespace OddSphereIntegration

private noncomputable def bump (d : ℕ) : Density d where
  form := CubeDensity.form
  diff := CubeDensity.form_smooth.differentiable (by simp)
  outside := fun _ hx => CubeDensity.form_vanish hx.le
  mass := ∫ y in CubeDensity.cube d, CubeDensity.density (CubeDensity.spaceEquiv d y)
  positive := CubeDensity.cube_integral_pos d

private theorem bumpEnds (n : ℕ) : EndValues n (bump (k n)) := by
  intro G hG h0 h1
  have hd := hG.differentiable (by simp)
  constructor
  · simpa [bump, lo, hi, CubeDensity.cube] using
      CubeSignedFaces.face_id G hd h0 (lo (k n)) (hi (k n))
  · simpa [bump, lo, hi, CubeDensity.cube] using
      CubeSignedFaces.face_twist n G hd h1
        (lo (k n)) (hi (k n))

theorem noTwist (n : ℕ) :
    ¬ (ContinuousMap.id (SphereCoincidence.UnitSphere (2*n+1))).Homotopic
      (SphereCoincidence.twistSphere (2*n+1)) :=
  obstruction n (bump (k n)) (bumpEnds n)

end OddSphereIntegration
end


-- ===== embedding geometry =====
-- ===== from OddSphereBand.lean (Codex, checked privately) =====

namespace OddSphereBand

abbrev Band := Set.Icc (-3 / 4 : ℝ) (-1 / 2)
noncomputable def radius (t : ℝ) := Real.sqrt (1 - t ^ 2)

private theorem radius_data {t : ℝ} (ht : t ∈ Band) :
    1 / 2 < radius t ∧ radius t ≤ 1 ∧ (radius t)^2 = 1 - t^2 := by
  obtain ⟨hl, hu⟩ := ht
  have hs : t^2 ≤ (3/4 : ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ t + 3/4 by linarith) (show 0 ≤ 3/4 - t by linarith)]
  have hsq := Real.sq_sqrt (show 0 ≤ 1 - t^2 by nlinarith)
  have hn := Real.sqrt_nonneg (1 - t^2)
  unfold radius
  refine ⟨?_, ?_, hsq⟩
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1/2 + Real.sqrt (1-t^2) by linarith)]
  · nlinarith [sq_nonneg t, sq_nonneg (Real.sqrt (1-t^2) - 1)]

theorem radius_growth {s t : ℝ} (hs : s ∈ Band) (ht : t ∈ Band) (hlt : s < t) :
    radius s + (t-s)/4 < radius t := by
  obtain ⟨_, hb, hss⟩ := radius_data hs
  obtain ⟨hp, _, htt⟩ := radius_data ht
  obtain ⟨sl, su⟩ := hs
  obtain ⟨tl, tu⟩ := ht
  by_contra! h
  have hsum : 0 ≤ radius s + (t-s)/4 + radius t := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hsum,
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hlt.le),
    mul_nonneg (show 0 ≤ 1 - (t-s) by linarith) (sub_nonneg.mpr hlt.le),
    mul_nonneg (show 0 ≤ -(s+t)-1 by linarith) (sub_nonneg.mpr hlt.le)]

variable {E : Type*} [NormedAddCommGroup E] {C : ℝ → E}

/-- Strict nesting of the spherical slices; the coordinate is the translated point. -/
theorem slice_lt {s t : ℝ} (hs : s ∈ Band) (ht : t ∈ Band) (hlt : s < t)
    (hC : ∀ s ∈ Band, ∀ t ∈ Band, ‖C s - C t‖ ≤ |t-s|/4)
    {a : E} (ha : ‖a‖ = radius s) : ‖(a + C s) - C t‖ < radius t := by
  rw [add_sub_assoc]
  apply lt_of_le_of_lt (norm_add_le _ _)
  have hd := hC s hs t ht
  rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)] at hd
  rw [ha]
  exact lt_of_le_of_lt (add_le_add_right hd _) (radius_growth hs ht hlt)

/-- Equality of two band images recovers both source coordinates. -/
theorem slice_injective {s t : ℝ} (hs : s ∈ Band) (ht : t ∈ Band)
    (hC : ∀ s ∈ Band, ∀ t ∈ Band, ‖C s - C t‖ ≤ |t-s|/4)
    {a b : E} (ha : ‖a‖ = radius s) (hb : ‖b‖ = radius t)
    (he : a + C s = b + C t) : s = t ∧ a = b := by
  have st : s = t := by
    rcases lt_trichotomy s t with h | h | h
    · have hh := slice_lt hs ht h hC ha
      rw [he, add_sub_cancel_right, hb] at hh
      exact (lt_irrefl _ hh).elim
    · exact h
    · have hh := slice_lt ht hs h hC hb
      rw [← he, add_sub_cancel_right, ha] at hh
      exact (lt_irrefl _ hh).elim
  subst t
  exact ⟨rfl, add_right_cancel he⟩

/-- Both endpoint centers (the pole images) lie strictly inside every slice. -/
theorem center_inside {p t : ℝ} (hp : p ∈ Band) (ht : t ∈ Band)
    (hC : ∀ s ∈ Band, ∀ t ∈ Band, ‖C s - C t‖ ≤ |t-s|/4) :
    ‖C p - C t‖ < radius t := by
  have hd := hC p hp t ht
  have hr := (radius_data ht).1
  obtain ⟨pl, pu⟩ := hp
  obtain ⟨tl, tu⟩ := ht
  have hx : |t-p| ≤ 1/4 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

theorem exclude_poles {t : ℝ} (ht : t ∈ Band)
    (hC : ∀ s ∈ Band, ∀ t ∈ Band, ‖C s - C t‖ ≤ |t-s|/4)
    {a : E} (ha : ‖a‖ = radius t) :
    a + C t ≠ C (-3/4) ∧ a + C t ≠ C (-1/2) := by
  have hx : ∀ p ∈ Band, a + C t ≠ C p := by
    intro p hp he
    have hh := center_inside hp ht hC
    rw [← he, add_sub_cancel_right, ha] at hh
    exact lt_irrefl _ hh
  exact ⟨hx _ (by constructor <;> norm_num), hx _ (by constructor <;> norm_num)⟩

end OddSphereBand

-- ===== from CutoffGeometry.lean (Codex, checked privately) =====

open scoped Manifold ContDiff
open MeasureTheory
open OMA.S_mo_220619

namespace OddSphereGeometry

noncomputable section

abbrev Vec (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev c : ℝ := -3/4
abbrev d : ℝ := -1/2

def speed (s : ℝ) : ℝ := expNegInvGlue (s-c) * expNegInvGlue (d-s) / 4
def shift (t : ℝ) : ℝ := ∫ s in c..t, speed s

theorem speed_smooth : ContDiff ℝ ∞ speed := by
  unfold speed
  fun_prop

theorem shift_hasDerivAt (t : ℝ) : HasDerivAt shift (speed t) t := by
  have h := speed_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem shift_smooth : ContDiff ℝ ∞ shift := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (shift_hasDerivAt t).differentiableAt, ?_⟩
  rw [show deriv shift = speed from funext fun t => (shift_hasDerivAt t).deriv]
  exact speed_smooth

theorem eta_hasDerivAt (s : ℝ) :
    HasDerivAt expNegInvGlue ((s⁻¹)^2 * expNegInvGlue s) s := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 s

/-- Blocks 0, 1, and 2 are packed by finProdFinEquiv. Coordinate zero in the
source is the height, and coordinate j.succ belongs to the horizontal vector. -/
def component {m : ℕ} (u : Vec m) (k : Fin 3) (j : Fin m) (x : Vec (m+1)) : ℝ :=
  if k = 0 then x j.succ + shift (x 0) * u j
  else if k = 1 then expNegInvGlue (c - x 0) * x j.succ
  else expNegInvGlue (x 0 - d) * x j.succ

def ambient {m : ℕ} (u : Vec m) (x : Vec (m+1)) : Vec (3*m) :=
  WithLp.toLp 2 fun i => component u (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 x

def embeddingMap {m : ℕ} (u : Vec m) (x : Sphere m) : Vec (3*m) := ambient u x.val

theorem component_smooth {m : ℕ} (u : Vec m) (k : Fin 3) (j : Fin m) :
    ContDiff ℝ ∞ (component u k j) := by
  have hshift : ContDiff ℝ ∞ shift := shift_smooth
  unfold component
  split_ifs <;> fun_prop

theorem ambient_smooth {m : ℕ} (u : Vec m) : ContDiff ℝ ∞ (ambient u) := by
  apply contDiff_euclidean.mpr
  intro i
  exact component_smooth u _ _

local instance fact_rank (m : ℕ) : Fact (Module.finrank ℝ (Vec (m+1)) = m+1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem embeddingMap_smooth {m : ℕ} (u : Vec m) :
    ContMDiff (𝓡 m) (𝓡 (3*m)) ∞ (embeddingMap u) :=
  (ambient_smooth u).contMDiff.comp contMDiff_coe_sphere

theorem embeddingMap_mfderiv {m : ℕ} (u : Vec m) (x : Sphere m) :
    mfderiv (𝓡 m) (𝓡 (3*m)) (embeddingMap u) x =
      (fderiv ℝ (ambient u) x.val).comp (mfderiv (𝓡 m) (𝓡 (m+1)) Subtype.val x) := by
  have hf : MDifferentiableAt (𝓡 m) (𝓡 (m+1)) (Subtype.val : Sphere m → Vec (m+1)) x :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) x
  have hg : MDifferentiableAt (𝓡 (m+1)) (𝓡 (3*m)) (ambient u) x.val :=
    (ambient_smooth u).contMDiff.mdifferentiable (by simp) _
  have h := mfderiv_comp x hg hf
  rw [mfderiv_eq_fderiv] at h
  exact h

abbrev coord {m : ℕ} (i : Fin m) : Vec m →L[ℝ] ℝ := PiLp.proj 2 _ i

def componentD {m : ℕ} (u : Vec m) (k : Fin 3) (j : Fin m)
    (x : Vec (m+1)) : Vec (m+1) →L[ℝ] ℝ :=
  let t := x 0
  let a := x j.succ
  if k = 0 then coord j.succ + (u j) • (speed t • coord 0)
  else if k = 1 then
    expNegInvGlue (c-t) • coord j.succ +
      a • (((c-t)⁻¹ ^ 2 * expNegInvGlue (c-t)) • (-coord 0))
  else
    expNegInvGlue (t-d) • coord j.succ +
      a • (((t-d)⁻¹ ^ 2 * expNegInvGlue (t-d)) • coord 0)

theorem component_hasFDerivAt {m : ℕ} (u : Vec m) (k : Fin 3) (j : Fin m)
    (x : Vec (m+1)) : HasFDerivAt (component u k j) (componentD u k j x) x := by
  have ht : HasFDerivAt (fun y : Vec (m+1) => y 0) (coord 0) x := (coord 0).hasFDerivAt
  have ha : HasFDerivAt (fun y : Vec (m+1) => y j.succ) (coord j.succ) x :=
    (coord j.succ).hasFDerivAt
  unfold component componentD
  split_ifs
  · exact ha.add (((shift_hasDerivAt _).comp_hasFDerivAt x ht).mul_const (u j))
  · exact ((eta_hasDerivAt _).comp_hasFDerivAt x (ht.const_sub c)).mul ha
  · exact ((eta_hasDerivAt _).comp_hasFDerivAt x (ht.sub_const d)).mul ha

theorem ambient_fderiv_block {m : ℕ} (u : Vec m) (k : Fin 3) (j : Fin m)
    (x v : Vec (m+1)) :
    (fderiv ℝ (ambient u) x v) (finProdFinEquiv (k,j)) = componentD u k j x v := by
  have hh := (coord (finProdFinEquiv (k,j))).hasFDerivAt.comp x
    ((ambient_smooth u).differentiable (by simp) x).hasFDerivAt
  have heq : (coord (finProdFinEquiv (k,j))) ∘ ambient u = component u k j := by
    funext y
    change component u _ _ y = _
    simp
  rw [heq] at hh
  exact congrArg (fun L : Vec (m+1) →L[ℝ] ℝ => L v)
    (hh.unique (component_hasFDerivAt u k j x))

theorem eta_le_one (s : ℝ) : expNegInvGlue s ≤ 1 := by
  rcases le_or_gt s 0 with hs | hs
  · simp [expNegInvGlue.zero_of_nonpos hs]
  · simp [expNegInvGlue, not_le.mpr hs, Real.exp_le_one_iff, hs.le]

theorem speed_bounds (s : ℝ) : 0 ≤ speed s ∧ speed s ≤ 1 / 4 := by
  have h₁ := expNegInvGlue.nonneg (s-c)
  have h₂ := expNegInvGlue.nonneg (d-s)
  have h₃ := mul_le_mul (eta_le_one (s-c)) (eta_le_one (d-s)) h₂ zero_le_one
  unfold speed
  exact ⟨div_nonneg (mul_nonneg h₁ h₂) (by norm_num), div_le_div_of_nonneg_right (by simpa only [one_mul] using h₃) (by norm_num)⟩

theorem shift_lipschitz (s t : ℝ) : |shift s - shift t| ≤ |t-s| / 4 := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (shift_hasDerivAt y).differentiableAt)
    (C := 1/4) (fun y _ => by rw [(shift_hasDerivAt y).deriv, Real.norm_eq_abs,
      abs_of_nonneg (speed_bounds y).1]; exact (speed_bounds y).2)
    (Set.mem_univ t) (Set.mem_univ s)
  simpa [Real.norm_eq_abs, abs_sub_comm t s, div_eq_mul_inv, mul_comm] using h

theorem shift_right_pos : 0 < shift d := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (speed_smooth.continuous.intervalIntegrable _ _)
  · intro x hx
    exact div_pos (mul_pos (expNegInvGlue.pos_of_pos (sub_pos.mpr hx.1))
      (expNegInvGlue.pos_of_pos (sub_pos.mpr hx.2))) (by norm_num)
  · norm_num [c,d]

theorem shift_left {t : ℝ} (h : t ≤ c) : shift t = 0 := by
  unfold shift
  calc
    _ = ∫ _s in c..t, (0 : ℝ) := intervalIntegral.integral_congr (fun s hs => by
      rw [Set.uIcc_of_ge h] at hs
      simp [speed, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs.2)])
    _ = 0 := by simp

theorem shift_right {t : ℝ} (h : d ≤ t) : shift t = shift d := by
  have hzero : (∫ s in d..t, speed s) = 0 := by
    calc
      _ = ∫ _s in d..t, (0 : ℝ) := intervalIntegral.integral_congr (fun s hs => by
        rw [Set.uIcc_of_le h] at hs
        simp [speed, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs.1)])
      _ = 0 := by simp
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (speed_smooth.continuous.intervalIntegrable (μ := volume) c d)
    (speed_smooth.continuous.intervalIntegrable (μ := volume) d t)
  simpa [shift, hzero] using ha.symm

theorem center_bound {m : ℕ} (u : Vec m) (hu : ‖u‖ = 1) (s t : ℝ) :
    ‖shift s • u - shift t • u‖ ≤ |t-s| / 4 := by
  rw [← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
  exact shift_lipschitz s t

/-- The last two blocks of the ambient derivative vanish throughout the closed band. -/
theorem ambient_tag_zero {m : ℕ} (u : Vec m) (x v : Vec (m+1))
    (h : x 0 ∈ Set.Icc c d) {k : Fin 3} (hk : k ≠ 0) (j : Fin m) :
    (fderiv ℝ (ambient u) x v) (finProdFinEquiv (k,j)) = 0 := by
  rw [ambient_fderiv_block]
  have hl := expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h.1)
  have hr := expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h.2)
  by_cases h1 : k = 1 <;> simp [componentD, hk, h1, hl, hr]

theorem tangentDirection_band {m : ℕ} (u : Vec m) (x : Sphere m)
    (h : x.val 0 ∈ Set.Icc c d) {y : Vec (3*m)}
    (hy : y ∈ tangentDirection (embeddingMap u) x) {k : Fin 3} (hk : k ≠ 0) (j : Fin m) :
    y (finProdFinEquiv (k,j)) = 0 := by
  obtain ⟨v, rfl⟩ := hy
  have heq := congrArg (fun L : TangentSpace (𝓡 m) x →L[ℝ] Vec (3*m) =>
    (coord (finProdFinEquiv (k,j))) (L v)) (embeddingMap_mfderiv u x)
  exact heq.trans (ambient_tag_zero u x.val _ h hk j)

/-- Inclusion of the first horizontal block in the packed Euclidean target. -/
def insertFirst (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] Vec (3*m) where
  toFun w := WithLp.toLp 2 fun i =>
    if (finProdFinEquiv.symm i : Fin 3 × Fin m).1 = 0 then w (finProdFinEquiv.symm i).2 else 0
  map_add' v w := by ext i; simp; split <;> simp_all
  map_smul' s v := by ext i; simp

theorem tangentDirection_eq_first_of_injective {m : ℕ} (u : Vec m) (x : Sphere m)
    (hx : x.val 0 ∈ Set.Icc c d)
    (hi : Function.Injective (mfderiv (𝓡 m) (𝓡 (3*m)) (embeddingMap u) x)) :
    tangentDirection (embeddingMap u) x = (insertFirst m).range := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro y hy
    refine ⟨fun j => y (finProdFinEquiv (0,j)), ?_⟩
    ext i
    obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    change (if (finProdFinEquiv.symm (finProdFinEquiv (k,j)) : Fin 3 × Fin m).1 = 0 then
      y (finProdFinEquiv (0,(finProdFinEquiv.symm (finProdFinEquiv (k,j)) : Fin 3 × Fin m).2))
      else 0) = y (finProdFinEquiv (k,j))
    simp only [Equiv.symm_apply_apply]
    split_ifs with hk
    · subst k; rfl
    · exact (tangentDirection_band u x hx hy hk j).symm
  · let L : TangentSpace (𝓡 m) x →L[ℝ] Vec (3*m) := mfderiv (𝓡 m) (𝓡 (3*m)) (embeddingMap u) x
    change Module.finrank ℝ (insertFirst m).range ≤ Module.finrank ℝ L.toLinearMap.range
    have hr := LinearMap.finrank_range_of_inj (f := L.toLinearMap) hi
    apply le_trans _ hr.ge
    change Module.finrank ℝ (insertFirst m).range ≤ Module.finrank ℝ (Vec m)
    simpa using (LinearMap.finrank_range_le (insertFirst m))

end
end OddSphereGeometry

-- ===== from EmbeddingGeometry.lean (Codex, checked privately) =====

open scoped Manifold ContDiff InnerProductSpace
open Metric OMA.S_mo_220619

namespace OddSphereGeometry
noncomputable section

theorem speed_zero_left {t : ℝ} (ht : t ≤ c) : speed t = 0 := by
  simp [speed, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr ht)]

theorem speed_zero_right {t : ℝ} (ht : d ≤ t) : speed t = 0 := by
  simp [speed, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr ht)]

theorem coefficient_ne_zero {t a : ℝ} (ht : t ≠ 0) (ha : |a| ≤ 1) :
    t - speed t * a ≠ 0 := by
  by_cases hl : t ≤ c
  · simpa [speed_zero_left hl] using ht
  by_cases hr : d ≤ t
  · simpa [speed_zero_right hr] using ht
  have h := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 (speed_bounds t).1
  have hs := (speed_bounds t).2
  change ¬ (-1/2 : ℝ) ≤ t at hr
  linarith

theorem ambient_kernel_eq_zero {m : ℕ} (i : Fin m) (x : Sphere m) (v : Vec (m+1))
    (horth : inner ℝ x.val v = 0)
    (hker : fderiv ℝ (ambient (EuclideanSpace.single i 1)) x.val v = 0) : v = 0 := by
  have hcomp (k : Fin 3) (j : Fin m) :
      componentD (EuclideanSpace.single i 1) k j x.val v = 0 := by
    rw [← ambient_fderiv_block, hker]
    rfl
  have hzero (j : Fin m) (hj : j ≠ i) : v j.succ = 0 := by
    simpa [componentD, coord, EuclideanSpace.single_apply, Ne.symm hj, hj] using hcomp 0 j
  have hi : v i.succ + speed (x.val 0) * v 0 = 0 := by
    simpa [componentD, coord] using hcomp 0 i
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v i.succ • EuclideanSpace.single i.succ 1 := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [PiLp.add_apply]
    · by_cases hji : j = i
      · subst j; simp [PiLp.add_apply]
      · simp [PiLp.add_apply, hji, hzero j hji]
  have horth' := horth
  rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right] at horth'
  simp only [starRingEnd_apply, star_trivial, one_mul] at horth'
  have htau : v 0 = 0 := by
    by_cases ht : x.val 0 = 0
    · have hs0 : speed (x.val 0) = 0 := speed_zero_right (by rw [ht]; norm_num [d])
      have hvi : v i.succ = 0 := by simpa [hs0] using hi
      have hvj (j : Fin m) : v j.succ = 0 := by
        by_cases h : j = i
        · simpa [h] using hvi
        · exact hzero j h
      by_contra hτ
      have hxj (j : Fin m) : x.val j.succ = 0 := by
        have h := hcomp 2 j
        simp [componentD, coord, ht, hvj, hτ, d] at h
        exact h.resolve_right (by norm_num)
      have hxx : x.val = 0 := by
        ext j
        exact Fin.cases ht hxj j
      exact (ne_zero_of_mem_unit_sphere x) hxx
    · have ha : |x.val i.succ| ≤ 1 := by
        simpa [mem_sphere_zero_iff_norm.mp x.property, Real.norm_eq_abs] using
          (PiLp.norm_apply_le x.val i.succ)
      exact (mul_eq_zero.mp (show (x.val 0 - speed (x.val 0) * x.val i.succ) * v 0 = 0 by
        linear_combination horth' - x.val i.succ * hi)).resolve_left (coefficient_ne_zero ht ha)
  rw [htau, mul_zero, add_zero] at hi
  simpa [htau, hi] using hv

theorem embeddingMap_immersive {m : ℕ} (i : Fin m) (x : Sphere m) :
    Function.Injective (mfderiv (𝓡 m) (𝓡 (3*m)) (embeddingMap (EuclideanSpace.single i 1)) x) := by
  let : Fact (Module.finrank ℝ (Vec (m+1)) = m+1) := ⟨finrank_euclideanSpace_fin⟩
  let inc : TangentSpace (𝓡 m) x →L[ℝ] Vec (m+1) := mfderiv (𝓡 m) (𝓡 (m+1)) Subtype.val x
  let L : TangentSpace (𝓡 m) x →L[ℝ] Vec (3*m) := mfderiv (𝓡 m) (𝓡 (3*m)) (embeddingMap (EuclideanSpace.single i 1)) x
  change Function.Injective L
  apply (injective_iff_map_eq_zero L).mpr
  intro w hw
  have hv : inc w ∈ (ℝ ∙ x.val)ᗮ := by
    rw [← range_mfderiv_coe_sphere (n := m) x]
    exact ⟨w,rfl⟩
  have heq := congrArg (fun f : TangentSpace (𝓡 m) x →L[ℝ] Vec (3*m) => f w)
    (embeddingMap_mfderiv (EuclideanSpace.single i 1) x)
  have hzero := ambient_kernel_eq_zero i x (inc w)
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv) (heq.symm.trans hw)
  apply mfderiv_coe_sphere_injective (n := m) x
  exact hzero.trans (map_zero inc).symm

end
end OddSphereGeometry

open scoped Manifold ContDiff InnerProductSpace
open OMA.S_mo_220619 SphereCoincidence

namespace OddSphereGeometry
noncomputable section

local instance outerRank (m : ℕ) : Fact (Module.finrank ℝ (Vec (m+1)) = m+1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem mem_tangentDirection_iff {m : ℕ} (u : Vec m) (x : Sphere m) (y : Vec (3*m)) :
    y ∈ tangentDirection (embeddingMap u) x ↔
      ∃ v : Vec (m+1), inner ℝ x.val v = 0 ∧ fderiv ℝ (ambient u) x.val v = y := by
  have hr := range_mfderiv_coe_sphere (n := m) x
  constructor
  · rintro ⟨w,rfl⟩
    let v : Vec (m+1) := mfderiv (𝓡 m) (𝓡 (m+1)) Subtype.val x w
    have hv : v ∈ (ℝ ∙ x.val)ᗮ := by rw [← hr]; exact ⟨w,rfl⟩
    refine ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv, ?_⟩
    change _ = mfderiv (𝓡 m) (𝓡 (3*m)) (embeddingMap u) x w
    rw [embeddingMap_mfderiv]; rfl
  · rintro ⟨v,hv,rfl⟩
    have hv' := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv
    rw [← hr] at hv'
    obtain ⟨w,rfl⟩ := hv'
    refine ⟨w, ?_⟩
    change mfderiv (𝓡 m) (𝓡 (3*m)) (embeddingMap u) x w = _
    rw [embeddingMap_mfderiv]; rfl

theorem outer_component_reflect {m : ℕ} (u : Vec m) (x v : Vec (m+1))
    (hs : speed (x 0) = 0) (k : Fin 3) (j : Fin m) :
    componentD u k j (twistLinear m x) (-(twistLinear m v)) = componentD u k j x v := by
  unfold componentD
  split_ifs <;> simp [coord, PiLp.neg_apply, twist_apply, hs, mul_comm]

theorem tangent_outer_le {m : ℕ} (u : Vec m) (x : Sphere m) (hs : speed (x.val 0) = 0) :
    tangentDirection (embeddingMap u) x ≤ tangentDirection (embeddingMap u) (twistSphere m x) := by
  intro y hy
  obtain ⟨v,hv,rfl⟩ := (mem_tangentDirection_iff u x y).mp hy
  apply (mem_tangentDirection_iff u (twistSphere m x) _).mpr
  refine ⟨-(twistLinear m v), ?_, ?_⟩
  · change inner ℝ (twistLinear m x.val) (-(twistLinear m v)) = 0
    rw [inner_neg_right, LinearIsometryEquiv.inner_map_map, hv, neg_zero]
  · ext i
    obtain ⟨⟨k,j⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin m ≃ Fin (3*m)).surjective i
    rw [ambient_fderiv_block, ambient_fderiv_block]
    exact outer_component_reflect u x.val v hs k j

theorem tangent_outer_eq {m : ℕ} (u : Vec m) (x : Sphere m) (hs : speed (x.val 0) = 0) :
    tangentDirection (embeddingMap u) x = tangentDirection (embeddingMap u) (twistSphere m x) := by
  apply le_antisymm (tangent_outer_le u x hs)
  have hss : speed ((twistSphere m x).val 0) = 0 := by
    change speed (twistLinear m x.val 0) = 0
    simpa [twist_apply] using hs
  have hr : twistSphere m (twistSphere m x) = x := by
    apply Subtype.ext
    ext i
    change twistLinear m (twistLinear m x.val) i = x.val i
    by_cases h : i = 0 <;> simp [twist_apply, h]
  simpa only [hr] using tangent_outer_le u (twistSphere m x) hss

theorem tangentDirection_twist {m : ℕ} (i : Fin m) (x : Sphere m) :
    tangentDirection (embeddingMap (EuclideanSpace.single i 1)) x =
      tangentDirection (embeddingMap (EuclideanSpace.single i 1)) (twistSphere m x) := by
  have hheight : (twistSphere m x).val 0 = x.val 0 := by
    change twistLinear m x.val 0 = x.val 0
    simp [twist_apply]
  by_cases hx : x.val 0 ∈ Set.Icc c d
  · rw [tangentDirection_eq_first_of_injective _ x hx (embeddingMap_immersive i x),
      tangentDirection_eq_first_of_injective _ (twistSphere m x) (by simpa only [hheight] using hx)
        (embeddingMap_immersive i _)]
  · apply tangent_outer_eq
    by_cases ht : x.val 0 < c
    · exact speed_zero_left ht.le
    · exact speed_zero_right (le_of_not_ge fun hd => hx ⟨le_of_not_gt ht,hd⟩)

theorem tfpp_of_not_homotopic (n : ℕ)
    (h : ¬ (ContinuousMap.id (UnitSphere (2*n+1))).Homotopic (twistSphere (2*n+1))) :
    TangentialFixedPointProperty (embeddingMap (EuclideanSpace.single (0 : Fin (2*n+1)) 1)) := by
  intro f hf
  obtain ⟨x,hx|hx⟩ := oddSphere_coincidence n h f hf
  · exact ⟨x, by rw [hx]⟩
  · exact ⟨x, by rw [hx]; exact tangentDirection_twist 0 x⟩

end
end OddSphereGeometry

open scoped Manifold ContDiff
open OMA.S_mo_220619 OddSphereBand
namespace OddSphereGeometry
noncomputable section

def horizontal {m : ℕ} (x : Sphere m) : Vec m := WithLp.toLp 2 fun j => x.val j.succ
abbrev height {m : ℕ} (x : Sphere m) : ℝ := x.val 0

theorem sphere_squares {m : ℕ} (x : Sphere m) : height x ^ 2 + ‖horizontal x‖^2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x.val
  rw [mem_sphere_zero_iff_norm.mp x.property, one_pow, Fin.sum_univ_succ] at h
  rw [EuclideanSpace.real_norm_sq_eq]
  exact h.symm

theorem horizontal_radius {m : ℕ} (x : Sphere m) : ‖horizontal x‖ = radius (height x) := by
  rw [radius, ← eq_sub_iff_add_eq'.mpr (sphere_squares x), Real.sqrt_sq (norm_nonneg _)]

theorem sphere_ext {m : ℕ} {x y : Sphere m} (ht : height x = height y)
    (ha : horizontal x = horizontal y) : x = y := by
  apply Subtype.ext
  ext j
  exact Fin.cases ht (fun j => congrArg (fun a : Vec m => a j) ha) j

def blocks {m : ℕ} (u : Vec m) (x : Sphere m) : Fin 3 → Vec m := fun k =>
  if k = 0 then horizontal x + shift (height x) • u
  else if k = 1 then expNegInvGlue (c-height x) • horizontal x
  else expNegInvGlue (height x-d) • horizontal x

theorem block_eq {m : ℕ} (u : Vec m) {x y : Sphere m}
    (h : embeddingMap u x = embeddingMap u y) (k : Fin 3) : blocks u x k = blocks u y k := by
  ext j
  have heq := congrArg (fun z : Vec (3*m) => z (finProdFinEquiv (k,j))) h
  change component u _ _ x.val = component u _ _ y.val at heq
  simp only [Equiv.symm_apply_apply] at heq
  by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;>
    simpa [blocks,component,horizontal,h0,h1,PiLp.add_apply] using heq

theorem eta_injective_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (he : expNegInvGlue s = expNegInvGlue t) : s = t := by
  simpa [expNegInvGlue, not_le.mpr hs, not_le.mpr ht] using he

theorem active_tag_injective {m : ℕ} (u : Vec m) {x y : Sphere m}
    (first : horizontal x + shift (height x) • u = horizontal y + shift (height y) • u)
    (tag : ℝ → ℝ) (constant : ℝ)
    (hshift : ∀ t : ℝ, 0 < tag t → shift t = constant)
    (hrec : ∀ {s t : ℝ}, 0 < tag s → 0 < tag t → tag s = tag t → s = t)
    (hnonneg : ∀ t, 0 ≤ tag t)
    (htags : tag (height x) • horizontal x = tag (height y) • horizontal y)
    (hn : tag (height x) • horizontal x ≠ 0) : x = y := by
  obtain ⟨hs,ha⟩ := smul_ne_zero_iff.mp hn
  obtain ⟨ht,_⟩ := smul_ne_zero_iff.mp (htags ▸ hn : tag (height y) • horizontal y ≠ 0)
  have hsp := lt_of_le_of_ne (hnonneg _) hs.symm
  have htp := lt_of_le_of_ne (hnonneg _) ht.symm
  rw [hshift _ hsp,hshift _ htp] at first
  have hab := add_right_cancel first
  rw [← hab] at htags
  exact sphere_ext (hrec hsp htp (smul_left_injective ℝ ha htags)) hab

theorem inactive_cases {m : ℕ} (x : Sphere m)
    (hl : expNegInvGlue (c-height x) • horizontal x = 0)
    (hr : expNegInvGlue (height x-d) • horizontal x = 0) :
    height x ∈ Band ∨ (height x = -1 ∧ horizontal x = 0) ∨ (height x = 1 ∧ horizontal x = 0) := by
  by_cases ha : horizontal x = 0
  · have hsq := sphere_squares x
    rw [ha, norm_zero] at hsq
    have h : height x = -1 ∨ height x = 1 := by
      rcases le_or_gt (height x) 0 with h | h
      · left; nlinarith
      · right; nlinarith
    exact Or.inr (h.imp (fun h => ⟨h,ha⟩) (fun h => ⟨h,ha⟩))
  · left
    exact ⟨sub_nonpos.mp (expNegInvGlue.zero_iff_nonpos.mp ((smul_eq_zero.mp hl).resolve_right ha)),
      sub_nonpos.mp (expNegInvGlue.zero_iff_nonpos.mp ((smul_eq_zero.mp hr).resolve_right ha))⟩

theorem inactive_injective {m : ℕ} (u : Vec m) (hu : ‖u‖ = 1) {x y : Sphere m}
    (first : horizontal x + shift (height x) • u = horizontal y + shift (height y) • u)
    (hx : height x ∈ Band ∨ (height x = -1 ∧ horizontal x = 0) ∨ (height x = 1 ∧ horizontal x = 0))
    (hy : height y ∈ Band ∨ (height y = -1 ∧ horizontal y = 0) ∨ (height y = 1 ∧ horizontal y = 0)) :
    x = y := by
  have hc : ∀ s ∈ Band, ∀ t ∈ Band, ‖shift s • u - shift t • u‖ ≤ |t-s|/4 :=
    fun s _ t _ => center_bound u hu s t
  have hleft : shift (-1) = shift c := by rw [shift_left (by norm_num [c]), shift_left le_rfl]
  have hright : shift 1 = shift d := shift_right (by norm_num [d])
  have hdiff : shift c • u ≠ shift d • u := by
    intro he
    have hne : u ≠ 0 := by intro he; simp [he] at hu
    have hs := smul_left_injective ℝ hne he
    rw [shift_left le_rfl] at hs
    exact shift_right_pos.ne hs
  have hband (z : Sphere m) (hz : height z ∈ Band) :
      horizontal z + shift (height z) • u ≠ shift c • u ∧
      horizontal z + shift (height z) • u ≠ shift d • u :=
    exclude_poles hz hc (horizontal_radius z)
  rcases hx with hx | ⟨hx,ha⟩ | ⟨hx,ha⟩ <;> rcases hy with hy | ⟨hy,hb⟩ | ⟨hy,hb⟩
  · obtain ⟨ht,ha⟩ := slice_injective hx hy hc (horizontal_radius x) (horizontal_radius y) first
    exact sphere_ext ht ha
  · exact False.elim ((hband x hx).1 (by simpa [hb,hy,hleft] using first))
  · exact False.elim ((hband x hx).2 (by simpa [hb,hy,hright] using first))
  · exact False.elim ((hband y hy).1 (by simpa [ha,hx,hleft] using first.symm))
  · exact sphere_ext (hx.trans hy.symm) (ha.trans hb.symm)
  · exact False.elim (hdiff (by simpa [hx,hy,ha,hb,hleft,hright] using first))
  · exact False.elim ((hband y hy).2 (by simpa [ha,hx,hright] using first.symm))
  · exact False.elim (hdiff (by simpa [hx,hy,ha,hb,hleft,hright] using first.symm))
  · exact sphere_ext (hx.trans hy.symm) (ha.trans hb.symm)

theorem embeddingMap_injective {m : ℕ} (u : Vec m) (hu : ‖u‖ = 1) :
    Function.Injective (embeddingMap u) := by
  intro x y he
  have hf := block_eq u he 0
  have hl := block_eq u he 1
  have hr := block_eq u he 2
  simp [blocks] at hf hl hr
  by_cases hleft : expNegInvGlue (c-height x) • horizontal x = 0
  · by_cases hright : expNegInvGlue (height x-d) • horizontal x = 0
    · exact inactive_injective u hu hf (inactive_cases x hleft hright)
        (inactive_cases y (hl.symm.trans hleft) (hr.symm.trans hright))
    · refine active_tag_injective u hf (fun t => expNegInvGlue (t-d)) (shift d) ?_ ?_
        (fun t => expNegInvGlue.nonneg _) hr hright
      · intro t ht
        exact shift_right (le_of_not_gt (fun h => ht.ne' (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h.le))))
      · intro s t hs ht he
        have hp (x : ℝ) (h : 0 < expNegInvGlue x) := lt_of_not_ge (fun hx => h.ne' (expNegInvGlue.zero_of_nonpos hx))
        linarith [eta_injective_pos (hp _ hs) (hp _ ht) he]
  · refine active_tag_injective u hf (fun t => expNegInvGlue (c-t)) 0 ?_ ?_
      (fun t => expNegInvGlue.nonneg _) hl hleft
    · intro t ht
      exact shift_left (le_of_not_gt (fun h => ht.ne' (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h.le))))
    · intro s t hs ht he
      have hp (x : ℝ) (h : 0 < expNegInvGlue x) := lt_of_not_ge (fun hx => h.ne' (expNegInvGlue.zero_of_nonpos hx))
      linarith [eta_injective_pos (hp _ hs) (hp _ ht) he]

theorem embeddingMap_topological {m : ℕ} (u : Vec m) (hu : ‖u‖ = 1) :
    Topology.IsEmbedding (embeddingMap u) :=
  ((embeddingMap_smooth u).continuous.isClosedEmbedding (embeddingMap_injective u hu)).isEmbedding

/-- The explicit geometry discharges all three clauses of the merged embedding predicate. -/
theorem smoothEmbedding_unit {m : ℕ} (i : Fin m) :
    SmoothEmbedding (embeddingMap (EuclideanSpace.single i 1)) :=
  ⟨embeddingMap_smooth _, embeddingMap_topological _ (by simp), embeddingMap_immersive i⟩

/-- The only remaining input for this dimension is the orientation obstruction. -/
theorem oddSphere_of_twist (n : ℕ)
    (h : ¬ (ContinuousMap.id (SphereCoincidence.UnitSphere (2*n+1))).Homotopic
      (SphereCoincidence.twistSphere (2*n+1))) :
    ∃ N : ℕ, ∃ e : Sphere (2*n+1) → EuclideanSpace ℝ (Fin N),
      SmoothEmbedding e ∧ TangentialFixedPointProperty e :=
  ⟨3*(2*n+1), embeddingMap (EuclideanSpace.single 0 1), smoothEmbedding_unit 0,
    tfpp_of_not_homotopic n h⟩

end
end OddSphereGeometry



-- ===== the theorem =====
theorem OMA.solution : type_of% @OMA.S_mo_220619.main := fun n =>
  OddSphereGeometry.oddSphere_of_twist n (OddSphereIntegration.noTwist n)
