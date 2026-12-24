import OMAStatements.S_wp_yau_s_conjecture_on_the_first_eigenvalue
import Mathlib

/-!
# The spectral gap on the orthogonal complement of the coordinates

Work on the image in the ambient vector space with its intrinsic area measure.
The neighborhood equality in each parametrization says that the chart covers
the germ of the whole subset, excluding extra sheets or boundary points.

The sphere equation gives a nonzero coordinate eigenfunction. For a putative
smaller positive eigenvalue, testing against constants and coordinates forces
all these moments to vanish. Only on that subspace do we need a lower bound
for the quadratic form.
-/

namespace OMA.R_wp_yau_s_conjecture_on_the_first_eigenvalue_R1

open OMA.S_wp_yau_s_conjecture_on_the_first_eigenvalue
open MeasureTheory Topology
open scoped Manifold ContDiff

/-- Integration against constants and coordinates, and positivity of the
squared norm. Here g is the nonnegative Laplacian of f on the image. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ S : Set (Coordinates (n + 2)), IsCompact S →
    ∀ f g : Coordinates (n + 2) → ℝ, (∃ x ∈ S, f x ≠ 0) →
      (∀ x ∈ S, ∃ (p : Coordinates n → Coordinates (n + 2)) (z : Coordinates n),
        p z = x ∧ Filter.map p (𝓝 z) = 𝓝[S] x ∧ ContDiffAt ℝ ∞ p z ∧
        Function.Injective (fderiv ℝ p z) ∧ ContDiffAt ℝ ∞ (f ∘ p) z ∧
        laplaceInCoordinates p (f ∘ p) z = g x ∧
        ∀ i, laplaceInCoordinates p (fun y => p y i) z = (n : ℝ) * x i) →
      let μ := (Measure.hausdorffMeasure (n : ℝ)).restrict S
      0 < (∫ x, f x * f x ∂μ) ∧ (∫ x, g x ∂μ) = 0 ∧
        ∀ i, (∫ x, g x * x i ∂μ) = (n : ℝ) * ∫ x, f x * x i ∂μ

/-- The sharp quadratic form estimate restricted to functions orthogonal
to the constants and every ambient linear function. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ S : Set (Coordinates (n + 2)), IsCompact S → IsConnected S →
    (∀ x ∈ S, ‖x‖ = 1) → ∀ f g : Coordinates (n + 2) → ℝ,
      (∀ x ∈ S, ∃ (p : Coordinates n → Coordinates (n + 2)) (z : Coordinates n),
        p z = x ∧ Filter.map p (𝓝 z) = 𝓝[S] x ∧ ContDiffAt ℝ ∞ p z ∧
        Function.Injective (fderiv ℝ p z) ∧ ContDiffAt ℝ ∞ (f ∘ p) z ∧
        laplaceInCoordinates p (f ∘ p) z = g x ∧
        ∀ i, laplaceInCoordinates p (fun y => p y i) z = (n : ℝ) * x i) →
      let μ := (Measure.hausdorffMeasure (n : ℝ)).restrict S
      (∫ x, f x ∂μ) = 0 → (∀ i, (∫ x, f x * x i ∂μ) = 0) →
      (n : ℝ) * (∫ x, f x * f x ∂μ) ≤ ∫ x, g x * f x ∂μ

lemma smooth_chart {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : M → F}
    (hu : ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, F) ∞ u) (q : M) :
    let c := chartAt (Coordinates n) q
    ContDiffAt ℝ ∞ (u ∘ c.symm) (c q) := by
  have h := contMDiffAt_iff_source.mp (hu q)
  simp only [modelWithCornersSelf_coe, Set.range_id, contMDiffWithinAt_univ] at h
  exact h.contDiffAt

lemma coordinate_mode {n : ℕ} {M : Type*} [TopologicalSpace M] [Nonempty M]
    [ChartedSpace (Coordinates n) M] {e : M → Coordinates (n + 2)} (hn : 0 < n)
    (he : ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates (n + 2)) ∞ e)
    (hm : IsMinimalInUnitSphere (n := n) e) :
    (n : ℝ) ∈ positiveEigenvalues (n := n) e := by
  obtain ⟨q⟩ := ‹Nonempty M›
  have hq : e q ≠ 0 := by
    intro h
    have h' := hm.1 q
    rw [h, norm_zero] at h'
    exact zero_ne_one h'
  obtain ⟨i, hi⟩ : ∃ i, e q i ≠ 0 := by
    by_contra! h
    exact hq (PiLp.ext h)
  refine ⟨by exact_mod_cast hn, fun x => e x i, ?_, ?_, hm.2 i⟩
  · exact (EuclideanSpace.proj i).contMDiff.comp he
  · exact fun h => hi (congrFun h q)

theorem main : H1 → H2 → type_of% @OMA.S_wp_yau_s_conjecture_on_the_first_eigenvalue.main := by
  intro green gap n hn M _ _ _ _ _ _ _ e he hemb hrank hm
  refine ⟨coordinate_mode hn he hm, ?_⟩
  rintro ev ⟨hev, u, hu, hne, huev⟩
  by_contra! hsmall
  let S := Set.range e
  let f : Coordinates (n + 2) → ℝ := u ∘ Function.invFun e
  have fe (q : M) : f (e q) = u q := congrArg u (Function.leftInverse_invFun hemb.injective q)
  have nonzero : ∃ x ∈ S, f x ≠ 0 := by
    by_contra! hz
    exact hne (funext fun q => (fe q).symm.trans (hz (e q) ⟨q, rfl⟩))
  have chart : ∀ x ∈ S, ∃ (p : Coordinates n → Coordinates (n + 2)) (z : Coordinates n),
      p z = x ∧ Filter.map p (𝓝 z) = 𝓝[S] x ∧ ContDiffAt ℝ ∞ p z ∧
      Function.Injective (fderiv ℝ p z) ∧ ContDiffAt ℝ ∞ (f ∘ p) z ∧
      laplaceInCoordinates p (f ∘ p) z = ev * f x ∧
      ∀ i, laplaceInCoordinates p (fun y => p y i) z = (n : ℝ) * x i := by
    rintro _ ⟨q, rfl⟩
    let c := chartAt (Coordinates n) q
    have hc : c.symm (c q) = q := c.left_inv (mem_chart_source _ q)
    refine ⟨e ∘ c.symm, c q, congrArg e hc, ?_, smooth_chart he q, hrank q, ?_⟩
    · rw [← Filter.map_map, c.symm.map_nhds_eq (mem_chart_target _ q), hc]
      exact hemb.map_nhds_eq q
    · have hcomp : f ∘ (e ∘ c.symm) = u ∘ c.symm := funext fun y => fe (c.symm y)
      rw [hcomp, fe]
      exact ⟨smooth_chart hu q, huev q, fun i => hm.2 i q⟩
  have compact : IsCompact S := isCompact_range hemb.continuous
  let μ := (Measure.hausdorffMeasure (n : ℝ)).restrict S
  obtain ⟨hpos, hmean, hmom⟩ := green n hn S compact f (fun x => ev * f x) nonzero chart
  rw [integral_const_mul] at hmean
  have mean : (∫ x, f x ∂μ) = 0 := (mul_eq_zero.mp hmean).resolve_left hev.ne'
  have moments : ∀ i, (∫ x, f x * x i ∂μ) = 0 := by
    intro i
    have h := hmom i
    simp only [mul_assoc, integral_const_mul] at h
    exact (mul_eq_zero.mp (show (ev - n) * (∫ x, f x * x i ∂μ) = 0 by
      rw [sub_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hsmall.ne)
  have hs : ∀ x ∈ S, ‖x‖ = 1 := by
    rintro _ ⟨q, rfl⟩
    exact hm.1 q
  have bound := gap n hn S compact (isConnected_range hemb.continuous) hs
    f (fun x => ev * f x) chart mean moments
  simp only [mul_assoc, integral_const_mul] at bound
  exact hsmall.not_ge ((mul_le_mul_iff_left₀ hpos).mp bound)

end OMA.R_wp_yau_s_conjecture_on_the_first_eigenvalue_R1
