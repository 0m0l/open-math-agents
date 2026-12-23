import OMAStatements.S_arxiv_2310_14002
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.T5
import Mathlib.Topology.Subpath
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.LinearCombination

-- Problem: A note on compact homogeneous manifolds with Bismut parallel torsion
-- Credit: @tangodelta217

/-! ## Uniqueness of the metric complex connection with totally alternating torsion -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

variable {n : ℕ}

theorem J_J (x : Coordinates n) : J (J x) = -x := by
  simp [J, smul_smul]

theorem J_add (x y : Coordinates n) : J (x + y) = J x + J y := smul_add _ _ _

theorem J_sub (x y : Coordinates n) : J (x - y) = J x - J y := smul_sub _ _ _

def Herm (b : BilinearForm n) : Prop :=
  ∀ u v : Coordinates n, b u v = b v u ∧ b (J u) (J v) = b u v ∧ (u ≠ 0 → 0 < b u u)

theorem Herm.symm {b : BilinearForm n} (hb : Herm b) (u v : Coordinates n) :
    b u v = b v u := (hb u v).1

theorem Herm.skew {b : BilinearForm n} (hb : Herm b) (u v : Coordinates n) :
    b (J u) v = - b (J v) u := by
  have h := (hb u (J v)).2.1
  rw [J_J, map_neg, hb.symm u (J v)] at h
  linarith

theorem bismut_unique {U : Set (Coordinates n)} {g : Coordinates n → BilinearForm n}
    {Γ Δ : Connection n} (hΓ : IsBismutConnection U g Γ) (hΔ : IsBismutConnection U g Δ)
    {z : Coordinates n} (hz : z ∈ U) (hg : Herm (g z)) : Γ z = Δ z := by
  let r := fun x y w => g z (Γ z x y - Δ z x y) w
  have skew (x y w : Coordinates n) : r x y w = -r x w y := by
    simp only [r, map_sub, sub_apply]
    have a := (hΓ.2 z hz x y w).1
    have b := (hΔ.2 z hz x y w).1
    rw [hg.symm y _] at a b
    linarith
  have cyc (x y w : Coordinates n) : r x y w = r y w x := by
    have c (a b d : Coordinates n) :
        r a b d - r b a d = r b d a - r d b a := by
      have m := (hΓ.2 z hz a b d).2.2
      have t := (hΔ.2 z hz a b d).2.2
      simp only [r, map_sub, sub_apply] at m t ⊢
      linarith
    have h := c y w x
    rw [skew w y x, skew x w y] at h
    linarith
  have jj (x y w : Coordinates n) : r x (J y) (J w) = r x y w := by
    dsimp [r]
    rw [(hΓ.2 z hz x y w).2.1, (hΔ.2 z hz x y w).2.1, ← J_sub, (hg _ w).2.1]
  have zero (x y w : Coordinates n) : r x y w = 0 := by
    have a := jj (J y) w (J x)
    rw [J_J] at a
    have b := cyc x (J y) (J w)
    have d := cyc (J y) w (J x)
    have e := cyc w (J x) (J y)
    have f : r (J y) (J w) (-x) = -r (J y) (J w) x := map_neg _ _
    linarith [jj x y w, jj w x y, cyc w x y]
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  by_contra h
  exact (hg _ x).2.2 (sub_ne_zero.mpr h) |>.ne' (zero x y _)

end Bismut
end

/-! ## Mixed derivatives of maps holomorphic on a neighbourhood -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open Metric
section Holomorphic

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {x : E}

omit [CompleteSpace F] in
theorem line_deriv {v : E} {t : ℂ} (h : DifferentiableAt ℂ f (x + t • v)) :
    HasDerivAt (fun s : ℂ => f (x + s • v)) (fderiv ℂ f (x + t • v) v) t := by
  have q : HasDerivAt (fun s : ℂ => x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact h.hasFDerivAt.comp_hasDerivAt t q

theorem on_rect {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} {p : X → Y → Prop}
    (h : ∀ᶠ z : X × Y in 𝓝 (x,y), p z.1 z.2) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ V, p a b := by
  rw [nhds_prod_eq] at h
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp h
  exact ⟨U, hU, V, hV, fun a ha b hb => hUV (show (a,b) ∈ U ×ˢ V from ⟨ha,hb⟩)⟩

/-- Continuity of a complex directional derivative follows from the one-variable
Weierstrass theorem, applied to nearby parallel lines. -/
theorem continuous_direction (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) (v : E) :
    ContinuousAt (fun y => fderiv ℂ f y v) x := by
  have q : ContinuousAt (fun z : E × ℂ => z.1 + z.2 • v) (x, 0) := by fun_prop
  have hq : Tendsto (fun z : E × ℂ => z.1 + z.2 • v) (𝓝 (x, 0)) (𝓝 x) := by
    simpa using q.tendsto
  obtain ⟨U,hU,V,hV,m⟩ := on_rect (p := fun y t => DifferentiableAt ℂ f (y + t • v))
    (hq.eventually h)
  obtain ⟨r, hr, hVr⟩ := Metric.mem_nhds_iff.mp hV
  let L : E → ℂ → F := fun y t => f (y + t • v)
  have conv : TendstoLocallyUniformlyOn L (L x) (𝓝 x) (ball 0 r) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε t ht
    have d : ContinuousAt (fun z : E × ℂ => dist (L x z.2) (L z.1 z.2)) (x,t) := by
      have dc := (m x (mem_of_mem_nhds hU) t (hVr ht)).continuousAt
      exact (dc.comp (f := fun z : E × ℂ => x + z.2 • v) (x := (x,t)) (by fun_prop)).dist (dc.comp (f := fun z : E × ℂ => z.1 + z.2 • v) (x := (x,t)) (by fun_prop))
    obtain ⟨P,hP,T,hT,b⟩ := on_rect (p := fun y s => dist (L x s) (L y s) < ε)
      (d.eventually (gt_mem_nhds (by simpa using hε)))
    exact ⟨T, mem_nhdsWithin_of_mem_nhds hT, (eventually_mem_set.mpr hP).mono b⟩
  have diff : ∀ᶠ y in 𝓝 x, DifferentiableOn ℂ (L y) (ball 0 r) := by
    filter_upwards [hU] with y hy t ht
    exact (line_deriv (m y hy t (hVr ht))).differentiableAt.differentiableWithinAt
  have dc := (conv.deriv diff isOpen_ball).tendsto_at (mem_ball_self hr)
  have eq (y : E) (hy : y ∈ U) : deriv (L y) 0 = fderiv ℂ f y v := by
    have e : deriv (L y) 0 = fderiv ℂ f (y + (0 : ℂ) • v) v :=
      (line_deriv (m y hy 0 (mem_of_mem_nhds hV))).deriv
    simpa using e
  rw [eq x (mem_of_mem_nhds hU)] at dc
  exact dc.congr' (by filter_upwards [hU] with y hy using eq y hy)

omit [CompleteSpace F] in
theorem line_secants {g g' : ℂ → F} {r ε : ℝ} (hr : 0 < r)
    (hg : ∀ s ∈ ball (0:ℂ) r, HasDerivAt g (g' s) s)
    (hb : ∀ s ∈ ball (0:ℂ) r, dist (g' s) (g' 0) < ε / 2)
    {t : ℂ} (ht : t ∈ ball (0:ℂ) r) (ht' : t ≠ 0) (hε : 0 < ε) :
    dist (g' 0) (t⁻¹ • (g t - g 0)) < ε := by
  let G (s : ℂ) := g s - s • g' 0
  have gD (s : ℂ) (hs : s ∈ ball (0:ℂ) r) :
      HasDerivWithinAt G (g' s - g' 0) (ball (0:ℂ) r) s := by
    exact ((hg s hs).sub (by simpa using (hasDerivAt_id' s).smul_const (g' 0))).hasDerivWithinAt
  have b := (convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le gD
    (C := ε / 2) (fun s hs => by simpa [dist_eq_norm] using (hb s hs).le) (mem_ball_self hr) ht
  simp only [G, zero_smul, sub_zero] at b
  rw [dist_comm, dist_eq_norm, ← inv_smul_smul₀ ht' (g' 0), ← smul_sub, norm_smul, norm_inv,
    inv_mul_lt_iff₀ (norm_pos_iff.mpr ht')]
  rw [sub_right_comm]
  exact b.trans_lt (by rw [mul_comm ‖t‖]; exact mul_lt_mul_of_pos_right (by linarith) (norm_pos_iff.mpr ht'))

/-- Mixed directional derivatives of a holomorphic map exist and commute.
Both applications of the Weierstrass theorem are one-dimensional. -/
theorem mixed_complex (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) (u v : E) :
    ∃ b : F,
      HasDerivAt (fun t : ℂ => fderiv ℂ f (x + t • u) v) b 0 ∧
      HasDerivAt (fun t : ℂ => fderiv ℂ f (x + t • v) u) b 0 := by
  let G (s t : ℂ) := x + t • u + s • v
  have hG : Continuous (Function.uncurry G) := by unfold G Function.uncurry; fun_prop
  have h0 : G 0 0 = x := by simp [G]
  have hn : Tendsto (Function.uncurry G) (𝓝 (0,0)) (𝓝 x) := by
    rw [← h0]; exact hG.continuousAt
  obtain ⟨U, hU, V, hV, m⟩ := on_rect
    (p := fun s t => ∀ᶠ y in 𝓝 (G s t), DifferentiableAt ℂ f y)
    (hn.eventually h.eventually_nhds)
  obtain ⟨r, hr, hVr⟩ := Metric.mem_nhds_iff.mp hV
  let Q : ℂ → ℂ → F := fun s t => s⁻¹ • (f (G s t) - f (G 0 t))
  let D : ℂ → F := fun t => fderiv ℂ f (x + t • u) v
  have conv : TendstoLocallyUniformlyOn Q D (𝓝[≠] 0) (ball 0 r) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε t ht
    let d (s a : ℂ) := fderiv ℂ f (G s a) v
    have hc := continuous_direction (m 0 (mem_of_mem_nhds hU) t (hVr ht)) v
    have cont : ContinuousAt (fun z : ℂ × ℂ => dist (d z.1 z.2) (d 0 z.2)) (0,t) :=
      (hc.comp (f := Function.uncurry G) (x := (0,t)) hG.continuousAt).dist
        (hc.comp (f := fun z : ℂ × ℂ => G 0 z.2) (x := (0,t)) (by unfold G; fun_prop))
    have ea : ∀ᶠ z : ℂ × ℂ in 𝓝 (0,t), dist (d z.1 z.2) (d 0 z.2) < ε / 2 :=
      cont.eventually (gt_mem_nhds (by simpa using half_pos hε))
    obtain ⟨P,hP,T,hT,b⟩ := on_rect (p := fun s a => dist (d s a) (d 0 a) < ε / 2) ea
    obtain ⟨δ, hδ, hδP⟩ := Metric.mem_nhds_iff.mp (inter_mem hP hU)
    refine ⟨T ∩ V, mem_nhdsWithin_of_mem_nhds (inter_mem hT
      (mem_of_superset (isOpen_ball.mem_nhds ht) hVr)), ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hδ),
      self_mem_nhdsWithin] with s hs hs' a ha
    have e : d 0 a = D a := by simp [d, G, D]
    rw [← e]
    exact line_secants (g := fun w => f (G w a)) (g' := fun w => d w a) hδ
      (fun w hw => line_deriv (m w (hδP hw).2 a ha.2).self_of_nhds)
      (fun w hw => b w (hδP hw).1 a ha.1) hs hs' hε
  have derivG (s : ℂ) (hs : s ∈ U) (t : ℂ) (ht : t ∈ V) :
      HasDerivAt (fun a : ℂ => f (G s a)) (fderiv ℂ f (G s t) u) t := by
    have q : HasDerivAt (fun a : ℂ => G s a) u t := by
      simpa [G] using (((hasDerivAt_id' t).smul_const u).const_add x).add_const (s • v)
    exact (m s hs t ht).self_of_nhds.hasFDerivAt.comp_hasDerivAt t q
  have diff : ∀ᶠ s in 𝓝[≠] 0, DifferentiableOn ℂ (Q s) (ball 0 r) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU] with s hs t ht
    exact (((derivG s hs t (hVr ht)).sub
      (derivG 0 (mem_of_mem_nhds hU) t (hVr ht))).const_smul s⁻¹).differentiableAt.differentiableWithinAt
  refine ⟨deriv D 0, ((conv.differentiableOn diff isOpen_ball).differentiableAt
    (ball_mem_nhds _ hr)).hasDerivAt, ?_⟩
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply ((conv.deriv diff isOpen_ball).tendsto_at (mem_ball_self hr)).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU] with s hs
  have eq := (((derivG s hs 0 (mem_of_mem_nhds hV)).sub
    (derivG 0 (mem_of_mem_nhds hU) 0 (mem_of_mem_nhds hV))).const_smul s⁻¹).deriv
  simpa only [Q, G, Function.comp_apply, zero_smul, add_zero, zero_add] using! eq

end Holomorphic

end Bismut
end

/-! ## Derivatives of maps in overlapping charts -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

universe u v w
variable {n k l : ℕ}
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    {P : Type v} [TopologicalSpace P] [ChartedSpace (Coordinates k) P]
    {Q : Type w} [TopologicalSpace Q] [ChartedSpace (Coordinates l) Q]

abbrev ch (n : ℕ) {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] (x : M) := chartAt (Coordinates n) x

def localMap (x : M) (a : P) (f : M → P) : Coordinates n → Coordinates k :=
  ch k a ∘ f ∘ (ch n x).symm

theorem mf_at {f : M → P} {x : M} (h : MDifferentiableAt (ComplexModel n) (ComplexModel k) f x) :
    (mfderiv (ComplexModel n) (ComplexModel k) f x : Coordinates n →L[ℂ] Coordinates k) =
      fderiv ℂ (localMap (n := n) (k := k) x (f x) f) (ch n x x) := by
  rw [h.mfderiv]
  change fderivWithin ℂ (localMap (n := n) (k := k) x (f x) f) (range (id : Coordinates n → Coordinates n)) (ch n x x) = _
  rw [range_id, fderivWithin_univ]

theorem localMap_mdiff {f : M → P} {x : M} (hf : ContinuousAt f x)
    (h : DifferentiableAt ℂ (localMap (n := n) (k := k) x (f x) f) (ch n x x)) :
    MDifferentiableAt (ComplexModel n) (ComplexModel k) f x := by
  refine (mdifferentiableAt_iff ..).2 ⟨hf, ?_⟩
  exact h.differentiableWithinAt

theorem localMap_apply {x y : M} (hy : y ∈ (ch n x).source) (a : P) (f : M → P) :
    localMap (n := n) (k := k) x a f (ch n x y) = ch k a (f y) := by
  simp only [localMap, Function.comp_apply, (ch n x).left_inv hy]

theorem localMap_near {x : M} {a : P} {f : M → P} {y : M}
    (hy : y ∈ (ch n x).source) (hf : ContinuousAt f y) (ha : f y ∈ (ch k a).source) :
    ∀ᶠ z in 𝓝 (ch n x y), z ∈ (ch n x).target ∧ f ((ch n x).symm z) ∈ (ch k a).source := by
  have t := (ch n x).open_target.mem_nhds ((ch n x).map_source hy)
  have c := (ch n x).continuousAt_symm ((ch n x).map_source hy)
  have h : Tendsto (ch n x).symm (𝓝 (ch n x y)) (𝓝 y) := by
    simpa only [(ch n x).left_inv hy] using c.tendsto
  exact (eventually_mem_set.mpr t).and
    ((hf.tendsto.comp h).eventually (eventually_mem_set.mpr ((ch k a).open_source.mem_nhds ha)))

variable [IsManifold (ComplexModel n) ω M] [IsManifold (ComplexModel k) ω P]
    [IsManifold (ComplexModel l) ω Q]

theorem local_diff {x y : M} {a : P} {f : M → P}
    (h : MDifferentiable (ComplexModel n) (ComplexModel k) f)
    (hy : y ∈ (ch n x).source) (ha : f y ∈ (ch k a).source) :
    DifferentiableAt ℂ (localMap (n := n) (k := k) x a f) (ch n x y) := by
  have hx := ((mdifferentiableAt_iff_of_mem_source (I := ComplexModel n) (I' := ComplexModel k) (f := f) hy ha).1 (h y)).2
  change DifferentiableWithinAt ℂ (localMap (n := n) (k := k) x a f)
    (range (id : Coordinates n → Coordinates n)) (ch n x y) at hx
  rwa [range_id, differentiableWithinAt_univ] at hx

theorem near_diff {x : M} {f : M → P}
    (h : MDifferentiable (ComplexModel n) (ComplexModel k) f) :
    ∀ᶠ z in 𝓝 (ch n x x), DifferentiableAt ℂ (localMap (n := n) (k := k) x (f x) f) z := by
  filter_upwards [localMap_near (n := n) (k := k) (x := x) (a := f x) (f := f) (mem_chart_source _ x)
    (h x).continuousAt (mem_chart_source (Coordinates k) (f x))] with z hz
  have d := local_diff h ((ch n x).map_target hz.1) hz.2
  rwa [(ch n x).right_inv hz.1] at d

theorem compare_differentials {x y : M} {a : P} {f : M → P}
    (h : MDifferentiable (ComplexModel n) (ComplexModel k) f)
    (hy : y ∈ (ch n x).source) (ha : f y ∈ (ch k a).source) (p : Coordinates n) :
    transitionDerivative a (f y) (f y) (fderiv ℂ (localMap (n := n) (k := k) x a f) (ch n x y) p) =
      mfderiv (ComplexModel n) (ComplexModel k) f y (transitionDerivative x y y p) := by
  have idM : MDifferentiable (ComplexModel n) (ComplexModel n) (id : M → M) := mdifferentiable_id
  have idP : MDifferentiable (ComplexModel k) (ComplexModel k) (id : P → P) := mdifferentiable_id
  have Dm := local_diff idM hy (mem_chart_source (Coordinates n) y)
  have Dp := local_diff idP ha (mem_chart_source (Coordinates k) (f y))
  have Df := local_diff h hy ha
  have Dy := local_diff h (mem_chart_source (Coordinates n) y) (mem_chart_source (Coordinates k) (f y))
  have c : localMap (n := k) (k := k) a (f y) id ∘ localMap (n := n) (k := k) x a f =ᶠ[𝓝 (ch n x y)]
      localMap (n := n) (k := k) y (f y) f ∘ localMap (n := n) (k := n) x y id := by
    filter_upwards [localMap_near hy (h y).continuousAt ha,
      localMap_near hy (idM y).continuousAt (mem_chart_source (Coordinates n) y)] with z hz ht
    simp only [localMap, Function.comp_apply, id_eq, (ch k a).left_inv hz.2,
      (ch n y).left_inv (show (ch n x).symm z ∈ (ch n y).source from ht.2)]
  have ds := c.fderiv_eq (𝕜 := ℂ)
  have hp := localMap_apply (k := k) hy a f
  have hm := localMap_apply (k := n) hy y (id : M → M)
  rw [← hp] at Dp
  rw [show ch n y y = localMap (n := n) (k := n) x y id (ch n x y) from hm.symm] at Dy
  rw [fderiv_comp _ Dp Df, fderiv_comp _ Dy Dm, hp, hm] at ds
  rw [mf_at (h y)]
  change (fderiv ℝ (localMap (n := k) (k := k) a (f y) id) (ch k a (f y))) _ =
    (fderiv ℂ (localMap (n := n) (k := k) y (f y) f) (ch n y y)) (fderiv ℝ (localMap (n := n) (k := n) x y id) (ch n x y) p)
  rw [(local_diff idP ha (mem_chart_source (Coordinates k) (f y))).fderiv_restrictScalars ℝ,
      Dm.fderiv_restrictScalars ℝ]
  exact DFunLike.congr_fun ds p

theorem metric_in_coordinates {x y : M} {a : P} {f : M → P} {g : MetricData k P}
    (hg : IsHermitianMetric g)
    (h : MDifferentiable (ComplexModel n) (ComplexModel k) f)
    (hy : y ∈ (ch n x).source) (ha : f y ∈ (ch k a).source) (p q : Coordinates n) :
    g a (ch k a (f y)) (fderiv ℂ (localMap (n := n) (k := k) x a f) (ch n x y) p)
      (fderiv ℂ (localMap (n := n) (k := k) x a f) (ch n x y) q) =
      atPoint g (f y) (mfderiv (ComplexModel n) (ComplexModel k) f y
          (transitionDerivative x y y p))
        (mfderiv (ComplexModel n) (ComplexModel k) f y (transitionDerivative x y y q)) := by
  rw [hg.2 a (f y) (f y) ha (mem_chart_source _ _), compare_differentials h hy ha,
      compare_differentials h hy ha]
  rfl

end Bismut
end

/-! ## A positive-dimensional Kähler factor forces a nonzero kernel of dω -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

variable {n k l : ℕ}

theorem mixed_real {f : Coordinates n → Coordinates k} {x : Coordinates n}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) (u v : Coordinates n) :
    ∃ b : Coordinates k,
      HasDerivAt (fun t : ℝ => fderiv ℂ f (x + t • u) v) b 0 ∧
      HasDerivAt (fun t : ℝ => fderiv ℂ f (x + t • v) u) b 0 := by
  have real {g : ℂ → Coordinates k} {b : Coordinates k} (hg : HasDerivAt g b 0) :
      HasDerivAt (fun t : ℝ => g ↑t) b 0 := by
    have d := ((hg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0
      Complex.ofRealCLM.hasDerivAt (by simp))
    simpa [Function.comp_def] using d
  obtain ⟨b, hv, hu⟩ := mixed_complex h u v
  exact ⟨b, by simpa using real hv, by simpa using real hu⟩

theorem directional_real {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (h : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (by simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x) (by simp)

theorem form_deriv {g : Coordinates k → BilinearForm k} {x : Coordinates k}
    (h : DifferentiableAt ℝ g x) (u v w : Coordinates k) :
    fderiv ℝ (fun y => fundamentalForm g y v w) x u =
    fderiv ℝ g x u (J v) w := by
  unfold fundamentalForm
  rw [fderiv_clm_apply (h.clm_apply (differentiableAt_const _)) (differentiableAt_const _),
      fderiv_clm_apply h (differentiableAt_const _)]
  simp

def pullForm (g : Coordinates k → BilinearForm k) (f : Coordinates n → Coordinates k)
    (x u v w : Coordinates n) (t : ℝ) : ℝ :=
  let y := x + t • u
  fundamentalForm g (f y) (fderiv ℂ f y v) (fderiv ℂ f y w)

theorem pullForm_deriv {f : Coordinates n → Coordinates k} {x : Coordinates n}
    {g : Coordinates k → BilinearForm k}
    (hg : DifferentiableAt ℝ g (f x)) (h : DifferentiableAt ℂ f x)
    {u v w : Coordinates n} {a b : Coordinates k}
    (da : HasDerivAt (fun t : ℝ => fderiv ℂ f (x + t • u) v) a 0)
    (db : HasDerivAt (fun t : ℝ => fderiv ℂ f (x + t • u) w) b 0) :
    HasDerivAt (pullForm g f x u v w)
      (fderiv ℝ g (f x) (fderiv ℂ f x u) (J (fderiv ℂ f x v)) (fderiv ℂ f x w) +
       g (f x) (J a) (fderiv ℂ f x w) + g (f x) (J (fderiv ℂ f x v)) b) 0 := by
  have dg := directional_real (E := Coordinates n) (F := BilinearForm k) (f := g ∘ f)
    (x := x) (hg.comp x (h.restrictScalars ℝ)) u
  rw [fderiv_comp _ hg (h.restrictScalars ℝ), h.fderiv_restrictScalars ℝ] at dg
  have d := (dg.clm_apply (da.const_smul Complex.I)).clm_apply db
  simpa [Function.comp_def, pullForm, fundamentalForm, J, add_apply] using! d

theorem pullForm_three {f : Coordinates n → Coordinates k} {x : Coordinates n}
    {g : Coordinates k → BilinearForm k}
    (hg : DifferentiableAt ℝ g (f x)) (hs : Herm (g (f x)))
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) (u v w : Coordinates n) :
    ∃ a b c : ℝ,
      HasDerivAt (pullForm g f x u v w) a 0 ∧
      HasDerivAt (pullForm g f x v u w) b 0 ∧
      HasDerivAt (pullForm g f x w u v) c 0 ∧
      a - b + c = exteriorDerivative g (f x) (fderiv ℂ f x u)
        (fderiv ℂ f x v) (fderiv ℂ f x w) := by
  obtain ⟨s,hs₁,hs₂⟩ := mixed_real h u v
  obtain ⟨t,ht₁,ht₂⟩ := mixed_real h u w
  obtain ⟨r,hr₁,hr₂⟩ := mixed_real h v w
  refine ⟨_,_,_, pullForm_deriv hg h.self_of_nhds hs₁ ht₁,
    pullForm_deriv hg h.self_of_nhds hs₂ hr₁, pullForm_deriv hg h.self_of_nhds ht₂ hr₂, ?_⟩
  simp only [exteriorDerivative, form_deriv hg]
  rw [hs.skew t (fderiv ℂ f x v)]
  ring

theorem pull_add {f : Coordinates n → Coordinates k} {r : Coordinates n → Coordinates l}
    {x : Coordinates n} {g : Coordinates n → BilinearForm n}
    {a : Coordinates k → BilinearForm k} {b : Coordinates l → BilinearForm l}
    (dg : DifferentiableAt ℝ g x) (da : DifferentiableAt ℝ a (f x))
    (db : DifferentiableAt ℝ b (r x)) (sa : Herm (a (f x))) (sb : Herm (b (r x)))
    (df : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y)
    (dr : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ r y)
    (met : ∀ᶠ y in 𝓝 x, ∀ u v : Coordinates n, g y u v =
      a (f y) (fderiv ℂ f y u) (fderiv ℂ f y v) +
      b (r y) (fderiv ℂ r y u) (fderiv ℂ r y v)) (u v w : Coordinates n) :
    exteriorDerivative g x u v w =
      exteriorDerivative a (f x) (fderiv ℂ f x u) (fderiv ℂ f x v) (fderiv ℂ f x w) +
      exteriorDerivative b (r x) (fderiv ℂ r x u) (fderiv ℂ r x v) (fderiv ℂ r x w) := by
  have one {p q : ℝ} {i j m : Coordinates n}
      (pa : HasDerivAt (pullForm a f x i j m) p 0) (pb : HasDerivAt (pullForm b r x i j m) q 0) :
      fderiv ℝ (fun y => fundamentalForm g y j m) x i = p + q := by
    have d : DifferentiableAt ℝ (fun y => fundamentalForm g y j m) x :=
      (dg.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
    apply (directional_real d i).unique
    apply (pa.add pb).congr_of_eventuallyEq
    have c : Tendsto (fun t : ℝ => x + t • i) (𝓝 0) (𝓝 x) := by
      simpa using (show ContinuousAt (fun t : ℝ => x + t • i) 0 by fun_prop).tendsto
    filter_upwards [c.eventually met] with t ht
    simpa [fundamentalForm, pullForm, J] using ht (J j) m
  obtain ⟨p,q,s,ha,hb,hc,he⟩ := pullForm_three da sa df u v w
  obtain ⟨p',q',s',ha',hb',hc',he'⟩ := pullForm_three db sb dr u v w
  rw [← he, ← he', exteriorDerivative, one ha ha', one hb hb', one hc hc']
  ring

end Bismut
end

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (ComplexModel n) ω M]

omit [IsManifold (ComplexModel n) ω M] in
theorem metric_diff {g : MetricData n M} (h : IsHermitianMetric g) (x : M) :
    DifferentiableAt ℝ (g x) (ch n x x) :=
  ((h.1 x).1.contDiffAt (chart_target_mem_nhds _ _)).differentiableAt (by simp)

theorem no_factor {g : MetricData n M} (hg : IsHermitianMetric g) (x : M)
    (inj : ∀ u : Coordinates n, (∀ v w : Coordinates n,
      exteriorDerivative (g x) (ch n x x) u v w = 0) → u = 0) :
    ¬ HasKahlerFactor.{u,v} g := by
  rintro ⟨k, l, hk, hkl, P, Q, topP, topQ, cP, cQ, _, _, _, _, mP, mQ, a, b, e,
    ha, hb, ka, he, _, hmet⟩
  let f : M → P := fun y => (e y).1
  let r : M → Q := fun y => (e y).2
  have hf : MDifferentiable (ComplexModel n) (ComplexModel k) f := he.fst
  have hr : MDifferentiable (ComplexModel n) (ComplexModel l) r := he.snd
  let F := localMap (n := n) (k := k) x (f x) f
  let R := localMap (n := n) (k := l) x (r x) r
  let z := ch n x x
  have hz : x ∈ (ch n x).source := mem_chart_source _ _
  have ep : F z = ch k (f x) (f x) := localMap_apply hz _ _
  have eq : R z = ch l (r x) (r x) := localMap_apply hz _ _
  have met : ∀ᶠ t in 𝓝 z, ∀ u v : Coordinates n, g x t u v =
      a (f x) (F t) (fderiv ℂ F t u) (fderiv ℂ F t v) +
      b (r x) (R t) (fderiv ℂ R t u) (fderiv ℂ R t v) := by
    filter_upwards [localMap_near hz (hf x).continuousAt (mem_chart_source (Coordinates k) (f x)),
      localMap_near hz (hr x).continuousAt (mem_chart_source (Coordinates l) (r x))] with t ht ht' u v
    let y := (ch n x).symm t
    have hy : y ∈ (ch n x).source := (ch n x).map_target ht.1
    have et : ch n x y = t := (ch n x).right_inv ht.1
    rw [← et]
    dsimp only [F, R]
    rw [localMap_apply hy, localMap_apply hy, metric_in_coordinates ha hf hy ht.2,
      metric_in_coordinates hb hr hy ht'.2, hg.2 x y y hy (mem_chart_source _ _)]
    exact hmet y _ _
  have dn (u v w : Coordinates n) := pull_add
    (f := F) (r := R) (a := a (f x)) (b := b (r x)) (x := z) (metric_diff hg x)
    (by rw [ep]; exact metric_diff ha _) (by rw [eq]; exact metric_diff hb _)
    (by rw [ep]; exact (ha.1 _).2 _ (mem_chart_target _ _))
    (by rw [eq]; exact (hb.1 _).2 _ (mem_chart_target _ _))
    (near_diff hf) (near_diff hr) met u v w
  have lo : l < n := by omega
  have rank : Module.finrank ℂ (Coordinates l) < Module.finrank ℂ (Coordinates n) := by
    simpa [Coordinates, Module.finrank_pi] using lo
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (fderiv ℂ R z).toLinearMap) rank)
  have heq : fderiv ℂ R z u = 0 := hu
  apply hne
  apply inj u
  intro v w
  have t := dn u v w
  rw [ep, eq, heq, ka _ _ (mem_chart_target _ _)] at t
  simpa only [zero_add, exteriorDerivative, form_deriv (metric_diff hb (r x)),
    map_zero, J, smul_zero, zero_apply, sub_zero, add_zero] using t

end Bismut
end

/-! ## Real calculus and moving complex frames -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped ENat
section Differential

variable {E F G H L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {z : E}

abbrev D (f : E → F) (z p : E) := fderiv ℝ f z p

theorem dF {f : E → F} (h : ContDiffAt ℝ ∞ f z) : DifferentiableAt ℝ f z :=
  h.differentiableAt (by simp)

theorem cF {f : E → F} (h : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (fderiv ℝ f) z :=
  h.fderiv_right (by simp)

theorem d_const (v : F) : DifferentiableAt ℝ (fun _ : E => v) z := differentiableAt_const _

theorem d_congr {f g : E → F} (h : f =ᶠ[𝓝 z] g) (p : E) : D f z p = D g z p := by
  exact DFunLike.congr_fun h.fderiv_eq p

theorem d_add {f g : E → F} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (p : E) : D (fun y => f y + g y) z p = D f z p + D g z p := by
  exact DFunLike.congr_fun (fderiv_add hf hg) p

theorem d_sub {f g : E → F} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (p : E) : D (fun y => f y - g y) z p = D f z p - D g z p := by
  exact DFunLike.congr_fun (fderiv_sub hf hg) p

theorem d_ap {a : E → F →L[ℝ] G} {f : E → F}
    (ha : DifferentiableAt ℝ a z) (hf : DifferentiableAt ℝ f z) (p : E) :
    D (fun y => a y (f y)) z p = a z (D f z p) + (D a z p) (f z) :=
  DFunLike.congr_fun (fderiv_clm_apply ha hf) p

theorem d_val {a : E → F →L[ℝ] G} (ha : DifferentiableAt ℝ a z) (v : F) (p : E) :
    D (fun y => a y v) z p = (D a z p) v := by
  rw [d_ap ha (d_const v)]; simp [D]

theorem d_lin (a : F →L[ℝ] G) {f : E → F} (hf : DifferentiableAt ℝ f z) (p : E) :
    D (fun y => a (f y)) z p = a (D f z p) :=
  DFunLike.congr_fun (a.hasFDerivAt.comp z hf.hasFDerivAt).fderiv p

theorem d_bilin (a : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (p : E) :
    D (fun y => a (f y) (g y)) z p =
      a (f z) (D g z p) + a (D f z p) (g z) := by
  have b : DifferentiableAt ℝ (fun y => a (f y)) z := a.differentiableAt.comp z hf
  rw [d_ap b hg, d_lin a hf]

theorem d_trilin (a : F →L[ℝ] G →L[ℝ] H →L[ℝ] L)
    {f : E → F} {g : E → G} {h : E → H}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hh : DifferentiableAt ℝ h z) (p : E) :
    D (fun y => a (f y) (g y) (h y)) z p =
      a (f z) (g z) (D h z p) + (a (f z) (D g z p) (h z) + a (D f z p) (g z) (h z)) := by
  have b : DifferentiableAt ℝ (fun y => a (f y) (g y)) z :=
    (a.differentiableAt.comp z hf).clm_apply hg
  rw [d_ap b hh, d_bilin a hf hg]
  rfl

theorem d_symm {f : E → F} (hf : ContDiffAt ℝ ∞ f z) (p q : E) :
    D (fun y => D f y q) z p = D (fun y => D f y p) z q := by
  unfold D
  have d := dF (cF hf)
  rw [fderiv_clm_apply d (d_const q), fderiv_clm_apply d (d_const p)]
  simp only [fderiv_const_apply, add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hf.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) p q

end Differential
end Bismut
end

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

abbrev V := Coordinates 5
abbrev EndV := V →L[ℝ] V
abbrev Form2 := V →L[ℝ] EndV
abbrev Form3 := V →L[ℝ] Form2

/-- The structure equations of a moving complex coframe, written as identities of
vector-valued forms on an open coordinate domain. -/
structure Frame where
  θ : V → EndV
  A : V → Form2
  b : BilinearForm 5
  T : Form2
  R : Form3
  hθ : ContDiff ℝ ∞ θ
  hA : ContDiff ℝ ∞ A
  inv : ∀ z, (θ z).IsInvertible
  jθ : ∀ z u, θ z (J u) = J (θ z u)
  jb : Herm b
  jA : ∀ z p u, A z p (J u) = J (A z p u)
  skew : ∀ z p u v, b (A z p u) v + b u (A z p v) = 0
  alt : ∀ u v w, b (T u v) w = b (T v w) u
  dt : ∀ z u v, D θ z u v - D θ z v u + A z u (θ z v) - A z v (θ z u) =
    T (θ z u) (θ z v)
  dr : ∀ z u v w, D A z u v w - D A z v u w + A z u (A z v w) - A z v (A z u w) =
    R (θ z u) (θ z v) w
  preserve : ∀ z p u v, A z p (T u v) = T (A z p u) v + T u (A z p v)

namespace Frame

variable (s : Frame)

def g (z : V) : BilinearForm 5 :=
  ((ContinuousLinearMap.compL ℝ V V ℝ).flip (s.θ z)).comp (s.b.comp (s.θ z))

theorem g_apply (z u v : V) : s.g z u v = s.b (s.θ z u) (s.θ z v) := rfl

def Γ : Connection 5 := fun z =>
  ((ContinuousLinearMap.compL ℝ V V V) (s.θ z).inverse).comp
    (fderiv ℝ s.θ z + ((ContinuousLinearMap.compL ℝ V V V).flip (s.θ z)).comp (s.A z))

theorem eqΓ (z u v : V) :
    s.θ z (s.Γ z u v) = D s.θ z u v + s.A z u (s.θ z v) :=
  (s.inv z).self_apply_inverse _

theorem inj (z : V) : Function.Injective (s.θ z) :=
  (s.inv z).injective

theorem onto (z : V) : Function.Surjective (s.θ z) :=
  (s.inv z).surjective

theorem smooth_g : ContDiff ℝ ∞ s.g := by
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_clm_apply_iff.mpr
  intro v
  exact (s.b.contDiff.comp (s.hθ.clm_apply contDiff_const)).clm_apply
    (s.hθ.clm_apply contDiff_const)

theorem smooth_Γ : ContDiff ℝ ∞ s.Γ := by
  have iv : ContDiff ℝ ∞ (fun z => (s.θ z).inverse) := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    have ih : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (s.θ z) := by
      obtain ⟨e,he⟩ := s.inv z
      first | rw [he] | rw [← he]
      exact contDiffAt_map_inverse e
    exact ih.comp z s.hθ.contDiffAt
  have dh : ContDiff ℝ ∞ (fderiv ℝ s.θ) :=
    contDiff_iff_contDiffAt.mpr fun _ => cF s.hθ.contDiffAt
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_clm_apply_iff.mpr
  intro v
  exact iv.clm_apply (((dh.clm_apply contDiff_const).clm_apply contDiff_const).add
    ((s.hA.clm_apply contDiff_const).clm_apply (s.hθ.clm_apply contDiff_const)))

theorem herm (z : V) : Herm (s.g z) := by
  intro u v
  have h := s.jb (s.θ z u) (s.θ z v)
  refine ⟨h.1, ?_, fun hu => (s.jb (s.θ z u) (s.θ z u)).2.2 ?_⟩
  · rw [g_apply, s.jθ, s.jθ]; exact h.2.1
  · intro e
    exact hu (s.inj z (e.trans (map_zero _).symm))

theorem tors (z u v : V) : s.θ z (torsion s.Γ z u v) = s.T (s.θ z u) (s.θ z v) := by
  rw [torsion, map_sub, eqΓ, eqΓ, ← s.dt z u v]
  abel

theorem jΓ (z u v : V) : s.Γ z u (J v) = J (s.Γ z u v) := by
  apply s.inj z
  rw [eqΓ, s.jθ, s.jA, s.jθ, eqΓ, J_add]
  have h : (fun y => s.θ y (J v)) = Complex.I • (fun y => s.θ y v) :=
    funext fun y => s.jθ y v
  have e := dF (z := z) s.hθ.contDiffAt
  have d := DFunLike.congr_fun (fderiv_const_smul (e.clm_apply (d_const v)) Complex.I) u
  have h' : D (fun y => s.θ y (J v)) z u = J (D (fun y => s.θ y v) z u) := by
    rw [h]; exact d
  rw [d_val e, d_val e] at h'
  rw [h']

theorem bismut (U : Set V) : IsBismutConnection U s.g s.Γ := by
  refine ⟨s.smooth_Γ.contDiffOn, fun z _ u v w => ⟨?_, s.jΓ z u v, ?_⟩⟩
  · have e := dF (z := z) s.hθ.contDiffAt
    change D (fun y => s.b (s.θ y v) (s.θ y w)) z u = _
    rw [d_bilin s.b (e.clm_apply (d_const v)) (e.clm_apply (d_const w)), d_val e,
      d_val e, g_apply, g_apply, eqΓ, eqΓ, map_add, add_apply, map_add]
    linarith [s.skew z u (s.θ z v) (s.θ z w)]
  · change s.g z (torsion s.Γ z u v) w = s.g z (torsion s.Γ z v w) u
    rw [g_apply, g_apply, tors, tors, s.alt]

end Frame
end Bismut
end

/-! ## Parallel tensors and the derivative of the fundamental form -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

namespace Frame
variable (s : Frame)

theorem pt (U : Set V) : ParallelTorsion U s.Γ := by
  intro z _ p u v
  have e := dF (z := z) s.hθ.contDiffAt
  have c := dF (z := z) s.smooth_Γ.contDiffAt
  have dt : DifferentiableAt ℝ (fun y => torsion s.Γ y u v) z :=
    ((c.clm_apply (d_const u)).clm_apply (d_const v)).sub
      ((c.clm_apply (d_const v)).clm_apply (d_const u))
  have a := d_congr (z := z) (Eventually.of_forall (fun y => s.tors y u v)) p
  rw [d_ap e dt, d_bilin s.T (e.clm_apply (d_const u)) (e.clm_apply (d_const v)),
    d_val e, d_val e] at a
  apply s.inj z
  change s.θ z (D (fun y => torsion s.Γ y u v) z p + s.Γ z p (torsion s.Γ z u v)) = _
  rw [map_add, eqΓ, ← add_assoc, a, tors, s.preserve, map_add, tors, tors, eqΓ, eqΓ]
  simp only [map_add, add_apply]
  abel

theorem dcov (z u v w : V) :
    s.θ z (D (fun y => s.Γ y v w) z u + s.Γ z u (s.Γ z v w)) =
      D (fun y => D s.θ y v) z u w + (s.A z v (D s.θ z u w) + D s.A z u v (s.θ z w)) +
      s.A z u (D s.θ z v w + s.A z v (s.θ z w)) := by
  have e := dF (z := z) s.hθ.contDiffAt
  have c := dF (z := z) s.smooth_Γ.contDiffAt
  have r := dF (z := z) s.hA.contDiffAt
  have t := (dF (z := z) (cF s.hθ.contDiffAt)).clm_apply (d_const v)
  have a := d_congr (z := z) (Eventually.of_forall (fun y => s.eqΓ y v w)) u
  rw [d_ap e ((c.clm_apply (d_const v)).clm_apply (d_const w)), d_add (t.clm_apply (d_const w))
      ((r.clm_apply (d_const v)).clm_apply (e.clm_apply (d_const w))),
    d_val t, d_ap (r.clm_apply (d_const v)) (e.clm_apply (d_const w)),
    d_val r, d_val e] at a
  rw [map_add, eqΓ, ← add_assoc, a, eqΓ]

theorem curv (z u v w : V) :
    s.θ z (curvature s.Γ z u v w) = s.R (s.θ z u) (s.θ z v) (s.θ z w) := by
  have c : curvature s.Γ z u v w =
      (D (fun y => s.Γ y v w) z u + s.Γ z u (s.Γ z v w)) -
      (D (fun y => s.Γ y u w) z v + s.Γ z v (s.Γ z u w)) := by
    unfold curvature D; abel
  rw [c, map_sub, dcov, dcov, d_symm (z := z) s.hθ.contDiffAt u v, ← s.dr z u v]
  simp only [map_add]
  abel

theorem curvature_diff (z u v w : V) :
    DifferentiableAt ℝ (fun y => curvature s.Γ y u v w) z := by
  have c := s.smooth_Γ.contDiffAt (x := z)
  have ca (p q : V) : ContDiffAt ℝ ∞ (fun y => s.Γ y p q) z :=
    (c.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have b (p q r : V) : DifferentiableAt ℝ (fun y => s.Γ y p (s.Γ y q r)) z :=
    ((dF c).clm_apply (d_const p)).clm_apply (dF (ca q r))
  have d (p q r : V) : DifferentiableAt ℝ (fun y => D (fun x => s.Γ x q r) y p) z :=
    (dF (cF (ca q r))).clm_apply (d_const p)
  exact (((d u v w).sub (d v u w)).add (b u v w)).sub (b v u w)

theorem transport_R {U : Set V} (h : ParallelCurvature U s.Γ) {z : V} (hz : z ∈ U)
    (p x y t : V) : s.A z p (s.R x y t) =
       s.R (s.A z p x) y t + s.R x (s.A z p y) t + s.R x y (s.A z p t) := by
  obtain ⟨u,rfl⟩ := s.onto z x
  obtain ⟨v,rfl⟩ := s.onto z y
  obtain ⟨w,rfl⟩ := s.onto z t
  have e := dF (z := z) s.hθ.contDiffAt
  have a := d_congr (z := z) (Eventually.of_forall (fun y => s.curv y u v w)) p
  rw [d_ap e (s.curvature_diff z u v w),
    d_trilin s.R (e.clm_apply (d_const u)) (e.clm_apply (d_const v)) (e.clm_apply (d_const w)),
    d_val e, d_val e, d_val e] at a
  have m := congrArg (s.θ z) (h z hz p u v w)
  change s.θ z (D (fun y => curvature s.Γ y u v w) z p + _) = _ at m
  rw [map_add, eqΓ, ← add_assoc, a, curv, map_add, map_add, curv, curv, curv,
    eqΓ, eqΓ, eqΓ] at m
  simp only [map_add, add_apply] at m
  apply add_left_cancel (a := s.R (s.θ z u) (s.θ z v) (D s.θ z p w) +
    (s.R (s.θ z u) (D s.θ z p v) (s.θ z w) +
      s.R (D s.θ z p u) (s.θ z v) (s.θ z w)))
  rw [m]
  abel

theorem parallel_of_other {U : Set V} (hU : IsOpen U) {Γ' : Connection 5}
    (h : IsBismutConnection U s.g Γ') (hc : ParallelCurvature U Γ') :
    ParallelCurvature U s.Γ := by
  have same (z : V) (hz : z ∈ U) : Γ' z = s.Γ z :=
    bismut_unique h (s.bismut U) hz (s.herm z)
  have eq (z : V) (hz : z ∈ U) (x y : V) :
      fderiv ℝ (fun t => Γ' t x y) z = fderiv ℝ (fun t => s.Γ t x y) z := by
    apply EventuallyEq.fderiv_eq
    filter_upwards [hU.mem_nhds hz] with t ht using by rw [same t ht]
  have r (z : V) (hz : z ∈ U) (u v w : V) :
      curvature Γ' z u v w = curvature s.Γ z u v w := by
    rw [curvature, eq z hz, eq z hz, same z hz]
    rfl
  intro z hz p u v w
  have cr : fderiv ℝ (fun t => curvature Γ' t u v w) z =
      fderiv ℝ (fun t => curvature s.Γ t u v w) z := by
    apply EventuallyEq.fderiv_eq
    filter_upwards [hU.mem_nhds hz] with t ht using r t ht u v w
  have hp := hc z hz p u v w
  rw [cr, same z hz, r z hz, r z hz, r z hz, r z hz] at hp
  exact hp

theorem dext (z u v w : V) :
    exteriorDerivative s.g z u v w =
      s.b (J (s.T (s.θ z u) (s.θ z v))) (s.θ z w) -
      s.b (J (s.T (s.θ z u) (s.θ z w))) (s.θ z v) +
      s.b (J (s.T (s.θ z v) (s.θ z w))) (s.θ z u) := by
  have d (p x y : V) : fderiv ℝ (fun t => fundamentalForm s.g t x y) z p =
      s.g z (J (s.Γ z p x)) y - s.g z (J (s.Γ z p y)) x := by
    unfold fundamentalForm
    rw [((s.bismut univ).2 z (mem_univ _) p (J x) y).1, jΓ,
      (s.herm z).skew x (s.Γ z p y), sub_eq_add_neg]
  have e (x y t : V) :
      s.b (J (s.T (s.θ z x) (s.θ z y))) (s.θ z t) =
       s.g z (J (s.Γ z x y)) t - s.g z (J (s.Γ z y x)) t := by
    rw [← tors, ← s.jθ, ← g_apply, torsion, J_sub, map_sub, sub_apply]
  rw [exteriorDerivative, d, d, d, e, e, e]
  ring

end Frame
end Bismut
end

/-! ## The tangent model and invariant inner product -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev L := M3 × M2

section Linear
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
def rlin (f : E → F) (h : ∀ (c : ℝ) (x y : E), f (c • x + y) = c • f x + f y) :
    E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap {
    toFun := f
    map_add' x y := by simpa using h 1 x y
    map_smul' c x := by
      have z : f 0 = 0 := by
        have a := h 1 0 0
        simp at a
        exact a
      simpa [z] using h c x 0 }

def rbil (f : E → F → G)
    (h : ∀ (c : ℝ) (x y : E) (z : F), f (c • x + y) z = c • f x z + f y z)
    (k : ∀ (c : ℝ) (x : E) (y z : F), f x (c • y + z) = c • f x y + f x z) :
    E →L[ℝ] F →L[ℝ] G :=
  rlin (fun x => rlin (f x) (fun c => k c x))
    (fun c x y => ContinuousLinearMap.ext fun z => h c x y z)

end Linear

@[simp] theorem conj_two : conj (2 : ℂ) = 2 := by
  rw [← one_add_one_eq_two, map_add, map_one]

def pair3 (x y : V) : ℂ :=
  conj (x 0) * y 0 + 2 * conj (x 1) * y 1 + conj (x 2) * y 2

def pair1 (x y : V) : ℂ := conj (x 3) * y 3

def pair5 (x y : V) : ℂ := pair3 x y + pair1 x y + conj (x 4) * y 4

def metric : BilinearForm 5 := rbil (fun x y : V => (pair5 x y).re)
  (by
    intro c x y z
    simp [pair5, pair3, pair1, Complex.real_smul, smul_eq_mul]
    ring)
  (by
    intro c x y z
    simp [pair5, pair3, pair1, Complex.real_smul, smul_eq_mul]
    ring)

theorem metric_apply (x y : V) : metric x y = (pair5 x y).re := rfl

theorem metric_herm : Herm metric := by
  intro x y
  simp only [metric_apply]
  refine ⟨?_, ?_, ?_⟩
  · have eq : pair5 x y = conj (pair5 y x) := by
      norm_num [pair5, pair3, pair1]; ring
    rw [eq, Complex.conj_re]
  · have eq : pair5 (J x) (J y) = pair5 x y := by
      simp only [pair5, pair3, pair1, J, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I]
      calc
        _ = -(Complex.I*Complex.I) * pair5 x y := by unfold pair5 pair1 pair3; ring
        _ = pair5 x y := by simp
    rw [eq]
  · intro hx
    have norm (z : ℂ) : (conj z * z).re = Complex.normSq z := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    have t : (pair5 x x).re = Complex.normSq (x 0) + 2 * Complex.normSq (x 1) +
        Complex.normSq (x 2) + Complex.normSq (x 3) + Complex.normSq (x 4) := by
      simp only [pair5, pair3, pair1, Complex.add_re, mul_assoc, norm]
      simp [norm]
    rw [t]
    have v (i : Fin 5) := Complex.normSq_nonneg (x i)
    by_contra! h
    apply hx
    funext i
    change x i = 0
    rw [← Complex.normSq_eq_zero]
    fin_cases i <;> linarith! only [h, v 0,v 1,v 2,v 3,v 4]

end Bismut
end

/-! ## Projection of the Lie algebra and the connection form -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator

@[simp] theorem eval2_0 (a b : ℂ) : ![a,b] 0 = a := rfl
@[simp] theorem eval2_1 (a b : ℂ) : ![a,b] 1 = b := rfl
@[simp] theorem eval3_0 (a b c : ℂ) : ![a,b,c] 0 = a := rfl
@[simp] theorem eval3_1 (a b c : ℂ) : ![a,b,c] 1 = b := rfl
@[simp] theorem eval3_2 (a b c : ℂ) : ![a,b,c] 2 = c := rfl
@[simp] theorem eval4_0 (a b c d : ℂ) : ![a,b,c,d] 0 = a := rfl
@[simp] theorem eval4_1 (a b c d : ℂ) : ![a,b,c,d] 1 = b := rfl
@[simp] theorem eval4_2 (a b c d : ℂ) : ![a,b,c,d] 2 = c := rfl
@[simp] theorem eval4_3 (a b c d : ℂ) : ![a,b,c,d] 3 = d := rfl
@[simp] theorem eval5_0 (a b c d e : ℂ) : ![a,b,c,d,e] 0 = a := rfl
@[simp] theorem eval5_1 (a b c d e : ℂ) : ![a,b,c,d,e] 1 = b := rfl
@[simp] theorem eval5_2 (a b c d e : ℂ) : ![a,b,c,d,e] 2 = c := rfl
@[simp] theorem eval5_3 (a b c d e : ℂ) : ![a,b,c,d,e] 3 = d := rfl
@[simp] theorem eval5_4 (a b c d e : ℂ) : ![a,b,c,d,e] 4 = e := rfl

def skewL (a : L) : Prop := a.1ᴴ = -a.1 ∧ a.2ᴴ = -a.2
def π₀ (a : L) : V :=
  ![a.1 1 0, a.1 2 0, a.1 2 1, a.2 1 0, a.1 0 0 - a.1 2 2 + Complex.I * a.2 0 0]

def πL : L →L[ℝ] V := rlin π₀ (by
  intro c x y
  funext i
  fin_cases i <;> simp [π₀, Complex.real_smul]
  ring)

theorem πL_apply (a : L) : πL a = π₀ a := rfl

def lam₀ (a : L) (x : V) : V :=
  ![(a.1 0 0 + a.1 1 1 - 2 * a.1 2 2) * x 0 - conj (a.1 2 1) * x 1,
    (a.1 0 0 - a.1 2 2) * x 1 + (a.1 2 1 * x 0 - a.1 1 0 * x 2) / 2,
    (2 * a.1 0 0 - a.1 2 2 - a.1 1 1) * x 2 + conj (a.1 1 0) * x 1,
    (a.2 0 0 + a.2 1 1) * x 3, 0]

def Λ : L →L[ℝ] EndV := rbil lam₀
  (by
    intro c x y z
    funext i
    fin_cases i <;> simp [lam₀, Complex.real_smul] <;> ring)
  (by
    intro c x y z
    funext i
    fin_cases i <;> simp [lam₀, Complex.real_smul] <;> ring)

theorem Λ_apply (a : L) (x : V) : Λ a x = lam₀ a x := rfl

theorem Λ_J (a : L) (x : V) : Λ a (J x) = J (Λ a x) := by
  funext i
  fin_cases i <;> simp [Λ_apply, lam₀, J] <;> ring

def lift₀ (x : V) : L :=
  (!![Complex.I * (x 4).im, -conj (x 0), -conj (x 1);
      x 0, 0, -conj (x 2);
      x 1, x 2, 0],
   !![-Complex.I * (x 4).re, -conj (x 3); x 3, 0])

def liftL : V →L[ℝ] L := rlin lift₀ (by
  intro c x y
  apply Prod.ext
  · ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [lift₀, Complex.real_smul] <;> ring
  · ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [lift₀, Complex.real_smul] <;> ring)

theorem liftL_apply (x : V) : liftL x = lift₀ x := rfl

theorem lift_right (x : V) : πL (liftL x) = x := by
  funext i
  fin_cases i <;> simp [πL_apply, π₀, liftL_apply, lift₀]
  apply Complex.ext <;> simp

theorem lift_skew (x : V) : skewL (liftL x) := by
  constructor
  · ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [liftL_apply, lift₀]
  · ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [liftL_apply, lift₀]

theorem skewL.three {a : L} (h : skewL a) (i j : Fin 3) : conj (a.1 j i) = -a.1 i j :=
  congrArg (fun m => m i j) h.1

theorem skewL.two {a : L} (h : skewL a) (i j : Fin 2) : conj (a.2 j i) = -a.2 i j :=
  congrArg (fun m => m i j) h.2

theorem Λ_skew3 {a : L} (ha : skewL a) (x y : V) :
    pair3 (Λ a x) y + pair3 x (Λ a y) = 0 := by
  simp [pair3, Λ_apply, lam₀, ha.three 0 0, ha.three 1 1, ha.three 2 2]
  ring

theorem Λ_skew1 {a : L} (ha : skewL a) (x y : V) :
    pair1 (Λ a x) y + pair1 x (Λ a y) = 0 := by
  simp [pair1, Λ_apply, lam₀, ha.two 0 0, ha.two 1 1]
  ring

theorem Λ_skew {a : L} (ha : skewL a) (x y : V) :
    metric (Λ a x) y + metric x (Λ a y) = 0 := by
  have s : pair5 (Λ a x) y + pair5 x (Λ a y) = 0 := by
    have e : Λ a x 4 = 0 := rfl
    have d : Λ a y 4 = 0 := rfl
    simp only [pair5,e,d,map_zero,zero_mul,mul_zero,add_zero]
    rw [add_add_add_comm, Λ_skew3 ha, Λ_skew1 ha, add_zero]
  simpa only [metric_apply, Complex.add_re, Complex.zero_re] using congrArg Complex.re s

end Bismut
end

/-! ## The constant torsion and injectivity of contraction with dω -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator

def vert (c : ℂ) : V := ![0,0,0,0,c]

def rot (c : ℂ) (x : V) : V :=
  ![2 * Complex.I * c.im * x 0, 2 * Complex.I * c.im * x 1,
    2 * Complex.I * c.im * x 2, -2 * Complex.I * c.re * x 3, 0]

def area (x y : V) : ℂ :=
  2 * Complex.I * (pair3 x y).im - 2 * (pair1 x y).im

def tor₀ (x y : V) : V := rot (x 4) y - rot (y 4) x + vert (area x y)

theorem area_fst (c : ℝ) (x y z : V) : area (c • x + y) z = c • area x z + area y z := by
  apply Complex.ext <;> simp [area, pair3, pair1, Complex.real_smul] <;> ring

theorem area_snd (c : ℝ) (x y z : V) : area x (c • y + z) = c • area x y + area x z := by
  apply Complex.ext <;> simp [area, pair3, pair1, Complex.real_smul] <;> ring

def Tor : Form2 := rbil tor₀
  (by
    intro c x y z
    funext i
    fin_cases i <;> simp [tor₀, rot, vert, area_fst, Complex.real_smul] <;> ring)
  (by
    intro c x y z
    funext i
    fin_cases i <;> simp [tor₀, rot, vert, area_snd, Complex.real_smul] <;> ring)

theorem Tor_apply (x y : V) : Tor x y = tor₀ x y := rfl

theorem area_flip (x y : V) : area y x = -area x y := by
  have a : pair3 y x = conj (pair3 x y) := by norm_num [pair3]; ring
  have b : pair1 y x = conj (pair1 x y) := by simp [pair1]; ring
  rw [area, area, a, b]; simp; ring

theorem lamrot (a : L) (c : ℂ) (x : V) : Λ a (rot c x) = rot c (Λ a x) := by
  funext i
  fin_cases i <;> simp [Λ_apply, lam₀, rot] <;> ring

theorem lamvert (a : L) (c : ℂ) : Λ a (vert c) = 0 := by
  funext i
  fin_cases i <;> simp [Λ_apply, lam₀, vert]

theorem lamtor {a : L} (ha : skewL a) (x y : V) :
    Λ a (Tor x y) = Tor (Λ a x) y + Tor x (Λ a y) := by
  have h : area (Λ a x) y + area x (Λ a y) = 0 := by
    rw [area, area, sub_add_sub_comm, ← mul_add, ← mul_add, ← Complex.ofReal_add,
      ← Complex.ofReal_add, ← Complex.add_im, ← Complex.add_im, Λ_skew3 ha, Λ_skew1 ha]
    simp
  have h' : vert (area (Λ a x) y) + vert (area x (Λ a y)) = 0 := by
    funext i
    fin_cases i <;> simp [vert, h]
  have r (v : V) : rot 0 v = 0 := by funext i; fin_cases i <;> simp [rot]
  have e (v : V) : Λ a v 4 = 0 := rfl
  simp only [Tor_apply, tor₀, map_add, map_sub, lamrot, lamvert, e, r, add_zero, zero_sub, sub_zero]
  rw [add_add_add_comm, h', add_zero, add_comm, sub_eq_add_neg]

theorem metric_rot (c : ℂ) (x y : V) :
    metric (rot c x) y = metric (vert (area x y)) (vert c) := by
  have p : pair5 (rot c x) y =
      (-2 * Complex.I * c.im) * pair3 x y + 2 * Complex.I * c.re * pair1 x y := by
    norm_num [pair5, rot, pair3, pair1]; ring
  rw [metric_apply, p, metric_apply]
  simp [pair5, pair3, pair1, vert, area]
  ring

theorem metric_vert (d : ℂ) (x : V) : metric (vert d) x = metric (vert d) (vert (x 4)) := by
  simp [metric_apply, pair5, pair3, pair1, vert]

theorem alt_Tor (x y z : V) : metric (Tor x y) z = metric (Tor y z) x := by
  have v (t : ℂ) : vert (-t) = -vert t := by funext i; fin_cases i <;> simp [vert]
  simp only [Tor_apply, tor₀, map_add, add_apply, map_sub, sub_apply, metric_rot]
  rw [area_flip x z, area_flip x y, v, v, map_neg, map_neg, neg_apply, neg_apply, metric_vert (area x y) z, metric_vert (area y z) x]
  ring

theorem Jrot_symm (c : ℂ) (x y : V) :
    metric (J (rot c x)) y = metric (J (rot c y)) x := by
  have d (u v : V) : pair5 (J (rot c u)) v =
      -2 * c.im * pair3 u v + 2 * c.re * pair1 u v := by
    norm_num [pair5, rot, pair3, pair1, J]
    ring_nf
    simp [Complex.I_sq]
    ring
  have a : pair3 y x = conj (pair3 x y) := by norm_num [pair3]; ring
  have b : pair1 y x = conj (pair1 x y) := by simp [pair1]; ring
  rw [metric_apply, metric_apply, d, d, a, b]
  simp

def ext3 (x y z : V) : ℝ :=
  metric (J (Tor x y)) z - metric (J (Tor x z)) y + metric (J (Tor y z)) x

theorem ext3_eq (x y z : V) :
    ext3 x y z =
      metric (J (vert (area x y))) z - metric (J (vert (area x z))) y +
      metric (J (vert (area y z))) x := by
  simp only [ext3, Tor_apply, tor₀, J_add, J_sub, map_add, map_sub, add_apply, sub_apply]
  rw [Jrot_symm (x 4) y z, Jrot_symm (y 4) x z, Jrot_symm (z 4) x y]
  ring

theorem ext3_inj (x : V) (h : ∀ y z : V, ext3 x y z = 0) : x = 0 := by
  have v (c : ℂ) (y : V) : metric (J (vert c)) y =
      (-c.im * (y 4).re + c.re * (y 4).im) := by
    simp [metric_apply, pair5, pair3, pair1, vert, J]
    ring
  have e (y z : V) := h y z
  simp only [ext3_eq, v] at e
  have rx : (x 4).re = 0 := by
    have d := e ![1,0,0,0,0] ![Complex.I,0,0,0,0]
    norm_num [area,pair3,pair1] at d
    linarith
  have ix : (x 4).im = 0 := by
    have d := e ![0,0,0,1,0] ![0,0,0,Complex.I,0]
    norm_num [area,pair3,pair1] at d
    linarith
  have vx : x 4 = 0 := Complex.ext rx ix
  have d := e (J x) (vert (1 + Complex.I))
  have a : pair3 x (J x) = Complex.I * pair3 x x := by
    simp [J, pair3]; ring
  have b : pair1 x (J x) = Complex.I * pair1 x x := by
    simp [J, pair1]; ring
  have vv : J x 4 = 0 := by simp [J, vx]
  simp [vv, vert, vx, area, a, b] at d
  by_contra hn
  have bnd := (metric_herm x x).2.2 hn
  rw [metric_apply, pair5, vx] at bnd
  simp only [map_zero, zero_mul, add_zero, Complex.add_re] at bnd
  linarith

end Bismut
end

/-! ## The curvature tensor and an explicit obstruction to parallelism -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator

theorem skewL.three' {a : L} (h : skewL a) (i j : Fin 3) : a.1 i j = -conj (a.1 j i) := by
  rw [h.three, neg_neg]

theorem skewL.two' {a : L} (h : skewL a) (i j : Fin 2) : a.2 i j = -conj (a.2 j i) := by
  rw [h.two, neg_neg]

theorem skewL.d3 {a : L} (h : skewL a) (i : Fin 3) : (a.1 i i).re = 0 := by
  have t := congrArg Complex.re (h.three i i)
  simp only [Complex.conj_re, Complex.neg_re] at t
  linarith

theorem skewL.d2 {a : L} (h : skewL a) (i : Fin 2) : (a.2 i i).re = 0 := by
  have t := congrArg Complex.re (h.two i i)
  simp only [Complex.conj_re, Complex.neg_re] at t
  linarith

theorem skewL.pi_im {a : L} (h : skewL a) :
    Complex.I * ((πL a 4).im : ℂ) = a.1 0 0 - a.1 2 2 := by
  apply Complex.ext <;> simp [πL_apply, π₀, h.d3, h.d2]

theorem skewL.pi_re {a : L} (h : skewL a) :
    Complex.I * ((πL a 4).re : ℂ) = -a.2 0 0 := by
  apply Complex.ext <;> simp [πL_apply, π₀, h.d3, h.d2]

def om (a b : L) : EndV :=
  Λ (b * a - a * b) + (Λ a).comp (Λ b) - (Λ b).comp (Λ a)

theorem om_apply (a b : L) (x : V) :
    om a b x = Λ (b * a - a * b) x + Λ a (Λ b x) - Λ b (Λ a x) := rfl

theorem om_left (c : ℝ) (a b d : L) : om (c • a + b) d = c • om a d + om b d := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [om_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, map_sub, map_add,
    map_smul, add_apply, sub_apply, smul_apply, smul_add, smul_sub]
  abel

theorem om_right (c : ℝ) (a b d : L) : om a (c • b + d) = c • om a b + om a d := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [om_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, map_sub, map_add,
    map_smul, add_apply, sub_apply, smul_apply, smul_add, smul_sub]
  abel

def Ω : L →L[ℝ] L →L[ℝ] EndV := rbil om om_left om_right

theorem Ω_apply (a b : L) (x : V) :
    Ω a b x = Λ (b * a - a * b) x + Λ a (Λ b x) - Λ b (Λ a x) := rfl

theorem Ω_flip (a b : L) : Ω a b = -Ω b a := by
  apply ContinuousLinearMap.ext
  intro x
  rw [neg_apply, Ω_apply, Ω_apply, map_sub, map_sub, sub_apply, sub_apply]
  abel

def Curv : Form3 := rbil (fun x y : V => Ω (liftL x) (liftL y))
  (by intro c x y z; simp only [map_add, map_smul, add_apply, smul_apply])
  (by intro c x y z; simp only [map_add, map_smul])

theorem Curv_apply (x y z : V) : Curv x y z = Ω (liftL x) (liftL y) z := rfl

theorem skewL.sub {a b : L} (ha : skewL a) (hb : skewL b) : skewL (a - b) := by
  constructor
  · simp [ha.1,hb.1,sub_eq_add_neg,add_comm]
  · simp [ha.2,hb.2,sub_eq_add_neg,add_comm]

set_option maxHeartbeats 1000000 in
theorem Ω_kernel {a b : L} (ha : skewL a) (_hb : skewL b) (h : πL a = 0) : Ω a b = 0 := by
  have x : a.1 1 0 = 0 := congrFun h 0
  have y : a.1 2 0 = 0 := congrFun h 1
  have z : a.1 2 1 = 0 := congrFun h 2
  have t : a.2 1 0 = 0 := congrFun h 3
  have e : a.1 0 0 = a.1 2 2 := sub_eq_zero.mp (by rw [← ha.pi_im, h]; simp)
  have f : a.2 0 0 = 0 := neg_eq_zero.mp (by rw [← ha.pi_re, h]; simp)
  apply ContinuousLinearMap.ext
  intro u
  funext i
  rw [Ω_apply, zero_apply]
  fin_cases i <;>
    simp [Λ_apply, lam₀, Matrix.mul_apply, Fin.sum_univ_succ, ha.three' 0 1, ha.three' 0 2,
      ha.three' 1 2, ha.two' 0 1, x,y,z,t,e,f, ha.three 1 1,ha.three 2 2] <;> ring

theorem Ω_descends {a b : L} (ha : skewL a) (hb : skewL b) : Ω a b = Curv (πL a) (πL b) := by
  have m (a b : L) (ha : skewL a) (hb : skewL b) : Ω a b = Ω (liftL (πL a)) b := by
    have d := Ω_kernel (ha.sub (lift_skew (πL a))) hb
      (by rw [map_sub, lift_right, sub_self])
    rw [map_sub, sub_apply, sub_eq_zero] at d
    exact d
  rw [m a b ha hb, Ω_flip, m b _ hb (lift_skew _), ← Ω_flip]
  rfl

@[simp] theorem lift00 (x : V) : (liftL x).1 0 0 = Complex.I * (x 4).im := rfl
@[simp] theorem lift01 (x : V) : (liftL x).1 0 1 = -conj (x 0) := rfl
@[simp] theorem lift02 (x : V) : (liftL x).1 0 2 = -conj (x 1) := rfl
@[simp] theorem lift10 (x : V) : (liftL x).1 1 0 = x 0 := rfl
@[simp] theorem lift11 (x : V) : (liftL x).1 1 1 = 0 := rfl
@[simp] theorem lift12 (x : V) : (liftL x).1 1 2 = -conj (x 2) := rfl
@[simp] theorem lift20 (x : V) : (liftL x).1 2 0 = x 1 := rfl
@[simp] theorem lift21 (x : V) : (liftL x).1 2 1 = x 2 := rfl
@[simp] theorem lift22 (x : V) : (liftL x).1 2 2 = 0 := rfl

def X : V := ![1,0,0,0,0]
def Y : V := ![0,1,0,0,0]
def Z : V := ![0,0,1,0,0]

set_option maxHeartbeats 1000000 in
theorem curvature_witness {a : L} (h : πL a = X) :
    Λ a (Curv X Y X) ≠ Curv (Λ a X) Y X + Curv X (Λ a Y) X + Curv X Y (Λ a X) := by
  have ha : a.1 1 0 = 1 := congrFun h 0
  have hb : a.1 2 1 = 0 := congrFun h 2
  intro e
  have d := congrFun e 2
  simp [Curv_apply, Ω_apply, Λ_apply, lam₀, Matrix.mul_apply,
    Fin.sum_univ_succ, X, Y, ha, hb] at d
  norm_num at d

end Bismut
end

/-! ## The Maurer–Cartan equation in a finite-dimensional real star algebra -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator

section MatrixDeriv
variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {f g : E → A} {z : E}

theorem d_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (p : E) :
    D (fun y => f y * g y) z p = f z * D g z p + D f z p * g z :=
  DFunLike.congr_fun (fderiv_fun_mul' hf hg) p

end MatrixDeriv

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A]
    [FiniteDimensional ℝ A]

def Uni (a : A) : Prop := star a * a = 1 ∧ a * star a = 1

def mc (g : V → A) (z : V) : V →L[ℝ] A := star (g z) • fderiv ℝ g z

omit [StarModule ℝ A] [FiniteDimensional ℝ A] in
theorem mc_apply (g : V → A) (z v : V) : mc g z v = star (g z) * D g z v := rfl

variable {g : V → A}

def adj : A →L[ℝ] A := rlin star (by
  intro c x y
  simp [star_smul])

theorem mc_smooth (h : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (mc g) := by
  have hc : ContDiff ℝ ∞ (fderiv ℝ g) :=
    contDiff_iff_contDiffAt.mpr fun _ => cF h.contDiffAt
  have hs : ContDiff ℝ ∞ (fun z => star (g z)) :=
    (adj (A := A)).contDiff.comp h
  exact contDiff_clm_apply_iff.mpr fun v => hs.mul (hc.clm_apply contDiff_const)

theorem mc_skew (h : ContDiff ℝ ∞ g) (u : ∀ z, Uni (g z)) (z v : V) :
    star (mc g z v) = -mc g z v := by
  have t := d_congr (z := z) (Eventually.of_forall fun x => (u x).1) v
  have d := dF (z := z) h.contDiffAt
  have s : DifferentiableAt ℝ (fun y => adj (g y)) z := adj.differentiableAt.comp z d
  change D (fun y => adj (g y) * g y) z v = D (fun _ => (1:A)) z v at t
  rw [d_mul s d, d_lin adj d] at t
  have t' : star (g z) * D g z v + star (D g z v) * g z = 0 := by
    change adj (g z) * D g z v + adj (D g z v) * g z = _
    rw [t]; simp [D]
  rw [mc_apply, star_mul, star_star]
  exact eq_neg_of_add_eq_zero_right t'

omit [StarModule ℝ A] [FiniteDimensional ℝ A] in
theorem mc_inv (u : ∀ z, Uni (g z)) (z v : V) :
    g z * mc g z v = D g z v := by
  rw [mc_apply, ← mul_assoc, (u z).2, one_mul]

theorem mc_law (h : ContDiff ℝ ∞ g) (un : ∀ z, Uni (g z)) (z u v : V) :
    D (mc g) z u v - D (mc g) z v u = mc g z v * mc g z u - mc g z u * mc g z v := by
  have e := dF (z := z) h.contDiffAt
  have t := dF (z := z) (mc_smooth h).contDiffAt
  have eq (p q : V) :
      g z * D (mc g) z p q + D g z p * mc g z q = D (fun x => D g x q) z p := by
    have d := d_congr (z := z) (Eventually.of_forall (fun x => mc_inv un x q)) p
    rw [d_mul e (t.clm_apply (d_const q)), d_val t] at d
    exact d
  have ab := eq u v
  rw [d_symm h.contDiffAt u v, ← eq v u, ← mc_inv un z u, ← mc_inv un z v,
    mul_assoc, mul_assoc] at ab
  have b : g z * (D (mc g) z u v - D (mc g) z v u) =
      g z * (mc g z v * mc g z u - mc g z u * mc g z v) := by
    rw [mul_sub, mul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (ab.trans (add_comm _ _))
  simpa only [← mul_assoc, (un z).1, one_mul] using congrArg (star (g z) * ·) b

def pulled {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : A →L[ℝ] F) (g : V → A) (z : V) : V →L[ℝ] F := p.comp (mc g z)

theorem pulled_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : A →L[ℝ] F)
    (h : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (pulled p g) :=
  contDiff_const.clm_comp (mc_smooth h)

theorem pulled_law {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : A →L[ℝ] F)
    (h : ContDiff ℝ ∞ g) (un : ∀ z, Uni (g z)) (z u v : V) :
    D (pulled p g) z u v - D (pulled p g) z v u =
      p (mc g z v * mc g z u - mc g z u * mc g z v) := by
  have a := dF (z := z) (pulled_smooth p h).contDiffAt
  have m := dF (z := z) (mc_smooth h).contDiffAt
  rw [← d_val a, ← d_val a]
  change D (fun y => p (mc g y v)) z u - D (fun y => p (mc g y u)) z v = _
  rw [d_lin p (m.clm_apply (d_const v)), d_lin p (m.clm_apply (d_const u)),
    d_val m, d_val m, ← map_sub, mc_law h un]

end Bismut
end

/-! ## The structure equations give BTP and exclude BAS -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator

theorem area_alt (x y : V) :
    area x y = pair3 x y - pair3 y x + Complex.I * (pair1 x y - pair1 y x) := by
  have a : pair3 y x = conj (pair3 x y) := by simp [pair3]; ring
  have b : pair1 y x = conj (pair1 x y) := by simp [pair1]; ring
  rw [area, a, b]
  apply Complex.ext <;> simp <;> ring

theorem rot_π {a : L} (ha : skewL a) (x : V) : rot (πL a 4) x =
    ![2 * (a.1 0 0 - a.1 2 2) * x 0, 2 * (a.1 0 0 - a.1 2 2) * x 1,
      2 * (a.1 0 0 - a.1 2 2) * x 2, 2 * a.2 0 0 * x 3, 0] := by
  rw [rot, mul_assoc (2 : ℂ) Complex.I, ha.pi_im, mul_assoc (-2 : ℂ) Complex.I, ha.pi_re,
    neg_mul_neg]

set_option maxHeartbeats 1500000 in
theorem cartan {a b : L} (ha : skewL a) (hb : skewL b) :
    πL (b*a - a*b) + Λ a (πL b) - Λ b (πL a) = Tor (πL a) (πL b) := by
  rw [Tor_apply, tor₀, rot_π ha, rot_π hb, area_alt]
  funext i
  fin_cases i <;>
    simp [πL_apply, π₀, Λ_apply, lam₀, vert, pair3, pair1, Matrix.mul_apply, Fin.sum_univ_succ,
      ha.three' 0 1, ha.three' 0 2, ha.three' 1 2, ha.two' 0 1,
      hb.three' 0 1, hb.three' 0 2, hb.three' 1 2, hb.two' 0 1] <;> ring

theorem skew_mc {g : V → L} (h : ContDiff ℝ ∞ g) (un : ∀ z, Uni (g z)) (z p : V) :
    skewL (mc g z p) := by
  have t := mc_skew h un z p
  exact ⟨congrArg Prod.fst t, congrArg Prod.snd t⟩

def frame (g : V → L) (h : ContDiff ℝ ∞ g) (un : ∀ z, Uni (g z))
    (iv : ∀ z, (pulled πL g z).IsInvertible)
    (j : ∀ z u, pulled πL g z (J u) = J (pulled πL g z u)) : Frame where
  θ := pulled πL g
  A := pulled Λ g
  b := metric
  T := Tor
  R := Curv
  hθ := pulled_smooth πL h
  hA := pulled_smooth Λ h
  inv := iv
  jθ := j
  jb := metric_herm
  jA z p := Λ_J (mc g z p)
  skew z p := Λ_skew (skew_mc h un z p)
  alt := alt_Tor
  dt z u v := by
    rw [pulled_law πL h un]
    exact cartan (skew_mc h un z u) (skew_mc h un z v)
  dr z u v w := by
    rw [← sub_apply, pulled_law Λ h un]
    exact DFunLike.congr_fun (Ω_descends (skew_mc h un z u) (skew_mc h un z v)) w
  preserve z p := lamtor (skew_mc h un z p)

theorem frame_nonpar {g : V → L} {h : ContDiff ℝ ∞ g} {un : ∀ z, Uni (g z)}
    {iv : ∀ z, (pulled πL g z).IsInvertible}
    {j : ∀ z u, pulled πL g z (J u) = J (pulled πL g z u)}
    {U : Set V} (hu : U.Nonempty) : ¬ ParallelCurvature U (frame g h un iv j).Γ := by
  intro hc
  obtain ⟨z,hz⟩ := hu
  obtain ⟨p,hp⟩ := (iv z).surjective X
  exact curvature_witness (a := mc g z p) hp
    ((frame g h un iv j).transport_R hc hz p X Y X)

theorem frame_no_kernel {g : V → L} {h : ContDiff ℝ ∞ g} {un : ∀ z, Uni (g z)}
    {iv : ∀ z, (pulled πL g z).IsInvertible}
    {j : ∀ z u, pulled πL g z (J u) = J (pulled πL g z u)}
    (z u : V) (hu : ∀ v w, exteriorDerivative (frame g h un iv j).g z u v w = 0) : u = 0 := by
  let s := frame g h un iv j
  apply s.inj z
  rw [map_zero]
  apply ext3_inj
  intro x y
  obtain ⟨v,rfl⟩ := s.onto z x
  obtain ⟨w,rfl⟩ := s.onto z y
  exact (s.dext z u v w).symm.trans (hu v w)

end Bismut
end

/-! ## A circle bundle over the complete flag variety of ℂ³, times the three-sphere -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
abbrev C3 := Fin 3 → ℂ
abbrev C2 := Fin 2 → ℂ

def unitVec {n : ℕ} (x : Fin n → ℂ) : Prop := ∑ i, conj (x i) * x i = 1

def flagUnit (a : Mat3) : Prop :=
  ∃ x y : C3, unitVec x ∧ unitVec y ∧ (∑ i, x i * y i) = 0 ∧
    ∀ i j, a i j = x i * y j

abbrev P := {a : Mat3 // flagUnit a}
abbrev S := {w : C2 // unitVec w}

end Bismut
end

/-! ## Compactness and simple connectivity -/

/- The open cover criterion used twice below. Pick one path class c(x) from the
common base point to each x. Local compatibility with every path extends to
global compatibility, by local constancy on the parameter interval. Simple
connectivity of a patch and path connectedness of overlaps give the local
compatibility. -/
noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut.Cover

open Path.Homotopic.Quotient
open scoped unitInterval
section Patches

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem section_on_paths (x₀ : X) (c : ∀ x : X, Path.Homotopic.Quotient x₀ x)
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (ok : ∀ i {x y : X} (p : Path x y), (∀ t, p t ∈ U i) → trans (c x) (mk p) = c y)
    {x y : X} (p : Path x y) : trans (c x) (mk p) = c y := by
  let Q : I → Prop := fun t => trans (c (p 0)) (mk (p.subpath 0 t)) = c (p t)
  have extend (s t : I) (i : ι) (h : ∀ r ∈ uIcc s t, p r ∈ U i) (hs : Q s) : Q t := by
    have d : ∀ r, p.subpath s t r ∈ U i := by
      intro r
      have m : p.subpath s t r ∈ range (p.subpath s t) := mem_range_self _
      rw [Path.range_subpath] at m
      obtain ⟨a,ha,e⟩ := m
      exact e ▸ h a ha
    have e : trans (mk (p.subpath 0 s)) (mk (p.subpath s t)) = mk (p.subpath 0 t) :=
      Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath p 0 s t⟩
    change trans (c (p 0)) (mk (p.subpath 0 t)) = _
    rw [← e, ← trans_assoc, show trans (c (p 0)) (mk (p.subpath 0 s)) = c (p s) from hs]
    exact ok i _ d
  have localQ (s : I) : ∀ᶠ t in 𝓝 s, Q t = Q s := by
    obtain ⟨i,hi⟩ := cover (p s)
    have h := p.continuous.continuousAt (x := s) ((ho i).mem_nhds hi)
    filter_upwards [ordConnectedComponent_mem_nhds.mpr h] with t ht
    have b : ∀ r ∈ uIcc s t, p r ∈ U i := fun _ h => ht h
    exact propext ⟨extend t s i (by rwa [uIcc_comm]), extend s t i b⟩
  have eq : Q 1 = Q 0 := ((IsLocallyConstant.iff_eventually_eq _).mpr localQ).apply_eq_of_preconnectedSpace _ _
  have qs : Q 0 := by simp [Q]
  have qt : trans (c (p 0)) (mk (p.subpath 0 1)) = c (p 1) := eq.mpr qs
  rw [Path.subpath_zero_one] at qt
  have cast {x' y' : X} (a : x' = x) (b : y' = y)
      (e : trans (c x') (mk (p.cast a b)) = c y') : trans (c x) (mk p) = c y := by
    subst x'; subst y'; exact e
  exact cast p.source p.target qt

theorem simple_prod [SimplyConnectedSpace X] [SimplyConnectedSpace Y] :
    SimplyConnectedSpace (X × Y) := by
  refine simply_connected_iff_paths_homotopic.mpr ⟨inferInstance, ?_⟩
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  refine ⟨fun p q => ?_⟩
  rw [← Path.Homotopic.prod_projLeft_projRight p,
    ← Path.Homotopic.prod_projLeft_projRight q]
  exact congrArg₂ Path.Homotopic.prod (Subsingleton.elim _ _) (Subsingleton.elim _ _)

theorem simple_retract [SimplyConnectedSpace X] (g : X → Y) (f : Y → X)
    (hg : Continuous g) (hf : Continuous f) (h : ∀ a, g (f a) = a) :
    SimplyConnectedSpace Y := by
  have sur : Function.Surjective g := fun a => ⟨f a, h a⟩
  refine simply_connected_iff_paths_homotopic'.mpr ⟨sur.pathConnectedSpace hg, ?_⟩
  intro x y p q
  have hp := SimplyConnectedSpace.paths_homotopic (p.map hf) (q.map hf)
  have he (r : Path x y) :
      (((r.map hf).map hg).cast (h x).symm (h y).symm) = r := by
    ext t
    exact h _
  exact he p ▸ he q ▸ (hp.map ⟨g,hg⟩).pathCast (h x).symm (h y).symm

theorem eq_inside {U : Set X} (h : IsSimplyConnected U) {x y : X}
    (p q : Path x y) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) : mk p = mk q := by
  have hx : x ∈ U := by simpa using hp 0
  have hy : y ∈ U := by simpa using hp 1
  let lift (r : Path x y) (hr : ∀ t, r t ∈ U) : Path (⟨x,hx⟩ : U) ⟨y,hy⟩ :=
    { toFun := fun t => ⟨r t, hr t⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have := h.simplyConnectedSpace
  have hh := SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)
  exact Path.Homotopic.Quotient.eq.mpr (hh.map ⟨Subtype.val,continuous_subtype_val⟩)

theorem simple_cover (x₀ : X) (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (cover : ∀ x, ∃ i, x ∈ U i) (h₀ : ∀ i, x₀ ∈ U i)
    (hs : ∀ i, IsSimplyConnected (U i))
    (hc : ∀ i j, IsPathConnected (U i ∩ U j)) : SimplyConnectedSpace X := by
  choose i hi using (show ∀ x, ∃ i, x ∈ U i from cover)
  have route (x : X) := (hs (i x)).isPathConnected.joinedIn _ (h₀ (i x)) _ (hi x)
  let c (x : X) := mk (route x).somePath
  have inside {x : X} (j : ι) (p : Path x₀ x) (hp : ∀ t, p t ∈ U j) : c x = mk p := by
    have hx : x ∈ U j := by simpa using hp 1
    obtain ⟨q,hq⟩ := (hc (i x) j).joinedIn _ ⟨h₀ _,h₀ _⟩ _ ⟨hi x,hx⟩
    exact (eq_inside (hs (i x)) _ q (route x).somePath_mem (fun t => (hq t).1)).trans
      (eq_inside (hs j) q p (fun t => (hq t).2) hp)
  have ok (j : ι) {x y : X} (p : Path x y) (hp : ∀ t, p t ∈ U j) :
      trans (c x) (mk p) = c y := by
    have hx : x ∈ U j := by simpa using hp 0
    obtain ⟨q,hq⟩ := (hs j).isPathConnected.joinedIn _ (h₀ _) _ hx
    rw [inside j q hq, ← mk_trans]
    apply Eq.symm
    apply inside j
    intro t
    rw [Path.trans_apply]
    split
    · exact hq _
    · exact hp _
  refine simply_connected_iff_paths_homotopic'.mpr
    ⟨⟨⟨x₀⟩, fun x y => (route x).joined.symm.trans (route y).joined⟩, ?_⟩
  intro x y p q
  have e := (section_on_paths x₀ c U ho cover ok p).trans
    (section_on_paths x₀ c U ho cover ok q).symm
  apply Path.Homotopic.Quotient.eq.mp
  simpa only [← trans_assoc, symm_trans, refl_trans] using congrArg ((c x).symm.trans) e

end Patches

end Bismut.Cover
end

/- The punctured complex plane of dimension two. Each open cone contains all
vectors whose second coordinate is nonzero and, on the remaining line, a
chosen open half-plane. The resulting star-shaped patches have a common point.
Their intersections are path connected by moving into the common region. -/
noncomputable section
open Set Topology
open scoped ComplexConjugate

namespace Bismut.Cover

theorem coord_connected {n : ℕ} (i : Fin n) :
    IsPathConnected {z : Fin n → ℂ | z i ≠ 0} := by
  let s (j : Fin n) : Set ℂ := if j = i then {0}ᶜ else univ
  have e : {z : Fin n → ℂ | z i ≠ 0} = univ.pi s := by
    ext z
    simp only [mem_ofPred_eq, mem_univ_pi]
    constructor
    · intro hz j
      by_cases h : j = i <;> simp [s, h, hz]
    · intro h
      simpa [s] using h i
  rw [e]
  apply IsPathConnected.pi
  intro j
  unfold s
  split
  · exact isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) _
  · exact isPathConnected_univ

abbrev Punct := {z : C2 // z ≠ 0}
abbrev Dir := {w : ℂ // w ≠ 0}

def cone (w : Dir) : Set C2 :=
  {z | z 1 ≠ 0 ∨ 0 < (conj w.val * z 0).re}

theorem cone_ne (w : Dir) {z : C2} (hz : z ∈ cone w) : z ≠ 0 := by
  rintro rfl
  simp [cone] at hz

theorem cone_star (w : Dir) : IsSimplyConnected (cone w) := by
  let c : C2 := ![w.val, 0]
  have hw : 0 < (conj w.val * w.val).re := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr w.property
  have hc : c ∈ cone w := Or.inr hw
  have star : StarConvex ℝ c (cone w) := by
    refine (starConvex_iff_forall_pos hc).mpr ?_
    intro z hz a b ha hb _
    rcases hz with h | h
    · left
      change a • (0 : ℂ) + b • z 1 ≠ 0
      rw [smul_zero, zero_add]
      exact smul_ne_zero hb.ne' h
    · right
      change 0 < (conj w.val * (a • w.val + b • z 0)).re
      rw [mul_add, mul_smul_comm, mul_smul_comm, Complex.add_re, Complex.smul_re,
        Complex.smul_re, smul_eq_mul, smul_eq_mul]
      exact add_pos (mul_pos ha hw) (mul_pos hb h)
  have := star.contractibleSpace ⟨c,hc⟩
  exact SimplyConnectedSpace.ofContractible _

theorem cone_connected (u v : Dir) : IsPathConnected (cone u ∩ cone v) := by
  let c : C2 := ![0, 1]
  have hc : c 1 ≠ 0 := one_ne_zero
  have core : {z : C2 | z 1 ≠ 0} ⊆ cone u ∩ cone v :=
    fun _ h => ⟨Or.inl h, Or.inl h⟩
  refine ⟨c, core hc, ?_⟩
  intro z hz
  by_cases h : z 1 = 0
  · apply JoinedIn.of_segment_subset
    rintro _ ⟨a,b,ha,_,hab,rfl⟩
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      simpa [hab] using hz
    · apply core
      change a • (1 : ℂ) + b • z 1 ≠ 0
      rw [h, smul_zero, add_zero]
      exact smul_ne_zero ha.ne' one_ne_zero
  · exact ((coord_connected 1).joinedIn c hc z h).mono core

theorem punct_simple : SimplyConnectedSpace Punct := by
  let U (w : Dir) : Set Punct := Subtype.val ⁻¹' cone w
  have e (w : Dir) : Subtype.val '' U w = cone w := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    · intro hz
      exact ⟨⟨z,cone_ne w hz⟩,hz,rfl⟩
  let x : Punct := ⟨![0,1], fun h => one_ne_zero (show (1 : ℂ) = 0 from congrFun h 1)⟩
  apply simple_cover x U
  · intro w
    apply IsOpen.preimage continuous_subtype_val
    exact (isOpen_ne_fun (continuous_apply 1) continuous_const).union
      (isOpen_lt continuous_const (by fun_prop : Continuous (fun z : C2 => (conj w.val * z 0).re)))
  · intro z
    by_cases h : z.val 1 = 0
    · have h₀ : z.val 0 ≠ 0 := by
        intro h'
        apply z.property
        funext i
        fin_cases i
        · exact h'
        · exact h
      refine ⟨⟨z.val 0,h₀⟩,Or.inr ?_⟩
      change 0 < (conj (z.val 0) * z.val 0).re
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
      exact Complex.normSq_pos.mpr h₀
    · exact ⟨⟨1,one_ne_zero⟩,Or.inl h⟩
  · intro w
    exact Or.inl one_ne_zero
  · intro w
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, e]
    exact cone_star w
  · intro u v
    have emb : IsInducing (Subtype.val : Punct → C2) := IsEmbedding.subtypeVal.isInducing
    rw [emb.isPathConnected_iff,
      image_inter Subtype.val_injective, e, e]
    exact cone_connected u v

end Bismut.Cover
end

/- Normalize nonzero vectors using their Hermitian norm. This gives a
retraction onto S. Unit vectors form a compact set, and P is the continuous
image of the incidence locus in a product of two compact unit spheres. -/
noncomputable section
open Set Topology
open scoped ComplexConjugate Matrix Matrix.Norms.Operator

namespace Bismut.Cover

section Normalize
variable {n : ℕ}

def mass (x : Fin n → ℂ) : ℝ := ∑ i, Complex.normSq (x i)
def scale (x : Fin n → ℂ) : ℂ := Real.sqrt (mass x)
def normalize (x : Fin n → ℂ) : Fin n → ℂ := fun i => x i / scale x

theorem mass_nn (x : Fin n → ℂ) : 0 ≤ mass x :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem mass_pos {x : Fin n → ℂ} (h : x ≠ 0) : 0 < mass x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

theorem unit_iff_mass {x : Fin n → ℂ} : unitVec x ↔ mass x = 1 := by
  have e : (mass x : ℂ) = ∑ i, conj (x i) * x i := by
    simp only [mass, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  rw [unitVec, ← e, Complex.ofReal_eq_one]

theorem unit_ne {x : Fin n → ℂ} (h : unitVec x) : x ≠ 0 := by
  rintro rfl
  simp [unitVec] at h

theorem scale_ne {x : Fin n → ℂ} (h : x ≠ 0) : scale x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mass_pos h)).ne'

theorem normalize_unit {x : Fin n → ℂ} (h : x ≠ 0) : unitVec (normalize x) := by
  rw [unit_iff_mass]
  have hs : Complex.normSq (scale x) = mass x := by
    rw [scale, Complex.normSq_ofReal, Real.mul_self_sqrt (mass_nn _)]
  simp only [mass, normalize, Complex.normSq_div, hs, ← Finset.sum_div]
  exact div_self (mass_pos h).ne'

theorem normalize_eq {x : Fin n → ℂ} (h : unitVec x) : normalize x = x := by
  ext i
  simp [normalize, scale, unit_iff_mass.mp h]

theorem mass_smul (t : ℂ) (x : Fin n → ℂ) :
    mass (t • x) = Complex.normSq t * mass x := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

theorem scale_mul {x y : Fin n → ℂ} (h : mass x * mass y = 1) :
    scale x * scale y = 1 := by
  rw [scale, scale, ← Complex.ofReal_mul, ← Real.sqrt_mul (mass_nn _), h, Real.sqrt_one,
    Complex.ofReal_one]

theorem continuous_mass : Continuous (mass (n := n)) :=
  continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)

theorem continuous_scale : Continuous (scale (n := n)) :=
  Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_mass)

theorem continuous_normalize {X : Type} [TopologicalSpace X] {f : X → Fin n → ℂ}
    (hf : Continuous f) (hn : ∀ a, f a ≠ 0) :
    Continuous (fun a => normalize (f a)) := by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp hf).div (continuous_scale.comp hf) (fun a => scale_ne (hn a))

theorem unit_compact (m : ℕ) : CompactSpace {x : Fin m → ℂ // unitVec x} := by
  suffices IsCompact {x : Fin m → ℂ | unitVec x} from isCompact_iff_compactSpace.mp this
  apply Metric.isCompact_of_isClosed_isBounded
  · have e : {x : Fin m → ℂ | unitVec x} = {x | mass x = 1} := by
      ext x
      exact unit_iff_mass
    rw [e]
    exact isClosed_eq continuous_mass continuous_const
  · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, ?_⟩
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h : Complex.normSq (x i) ≤ mass x :=
      Finset.single_le_sum (f := fun j => Complex.normSq (x j))
        (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    rw [Complex.normSq_eq_norm_sq, unit_iff_mass.mp hx] at h
    nlinarith

end Normalize

theorem sphere_simple : SimplyConnectedSpace S := by
  have := punct_simple
  let g : Punct → S := fun x => ⟨normalize x.val, normalize_unit x.property⟩
  let f : S → Punct := fun x => ⟨x.val, unit_ne x.property⟩
  apply simple_retract g f
  · exact (continuous_normalize continuous_subtype_val (fun x : Punct => x.property)).subtype_mk _
  · exact continuous_subtype_val.subtype_mk _
  · intro x
    exact Subtype.ext (normalize_eq x.property)

theorem p_compact : CompactSpace P := by
  let V := {x : C3 // unitVec x}
  have : CompactSpace V := unit_compact _
  let D : Set (V × V) := {u | ∑ i, u.1.val i * u.2.val i = 0}
  have cv : Continuous (fun x : V => x.val) := continuous_subtype_val
  have hd : IsClosed D := by
    refine isClosed_eq (continuous_finsetSum _ fun i _ => ?_) continuous_const
    exact ((continuous_apply i).comp (cv.comp continuous_fst)).mul
      ((continuous_apply i).comp (cv.comp continuous_snd))
  have := isCompact_iff_compactSpace.mp hd.isCompact
  let f (u : D) : Mat3 := Matrix.of fun i j => u.val.1.val i * u.val.2.val j
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    simp only [f, Matrix.of_apply]
    exact ((continuous_apply i).comp (cv.comp continuous_subtype_val.fst)).mul
      ((continuous_apply j).comp (cv.comp continuous_subtype_val.snd))
  have e : {a : Mat3 | flagUnit a} = range f := by
    ext a
    constructor
    · rintro ⟨x,y,hx,hy,hxy,ha⟩
      refine ⟨⟨(⟨x,hx⟩,⟨y,hy⟩), hxy⟩,?_⟩
      exact Matrix.ext fun i j => (ha i j).symm
    · rintro ⟨u,rfl⟩
      exact ⟨_,_,u.val.1.property,u.val.2.property,u.property,fun _ _ => rfl⟩
  have h : IsCompact {a : Mat3 | flagUnit a} := e.symm ▸ isCompact_range hf
  exact isCompact_iff_compactSpace.mp h

end Bismut.Cover

theorem Bismut.model_compact : CompactSpace (Bismut.P × Bismut.S) := by
  have := Bismut.Cover.p_compact
  have := Bismut.Cover.unit_compact 2
  infer_instance

end

/- The i-th patch consists of flags whose i-th row is nonzero. Its parameters
are a column with i-th coordinate fixed to one and a nonzero pair giving the
other two coordinates of the row. The equation of incidence determines the
missing entry. Normalize both vectors before forming the outer product. -/
noncomputable section
open Set Topology
open scoped ComplexConjugate Matrix Matrix.Norms.Operator

namespace Bismut.Cover

def gram (a : P) (j i : Fin 3) : ℂ := ∑ k, a.val j k * conj (a.val i k)
def patch (i : Fin 3) : Set P := {a | gram a i i ≠ 0}

theorem gram_eq {a : P} {x y : C3} (hy : unitVec y)
    (ha : ∀ i j, a.val i j = x i * y j) (j i : Fin 3) :
    gram a j i = x j * conj (x i) := by
  calc
    _ = x j * conj (x i) * ∑ k, conj (y k) * y k := by
      rw [gram, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [ha, ha, map_mul]
      ring
    _ = _ := by rw [show ∑ k, conj (y k) * y k = 1 from hy, mul_one]

theorem patch_iff {a : P} {x y : C3} (hy : unitVec y)
    (ha : ∀ i j, a.val i j = x i * y j) (i : Fin 3) :
    a ∈ patch i ↔ x i ≠ 0 := by
  change gram a i i ≠ 0 ↔ _
  rw [gram_eq hy ha]
  simp

theorem continuous_entry (i j : Fin 3) : Continuous (fun a : P => a.val i j) :=
  Continuous.matrix_elem continuous_subtype_val _ _

theorem continuous_gram (j i : Fin 3) : Continuous (fun a => gram a j i) := by
  exact continuous_finsetSum _ fun k _ =>
    (continuous_entry j k).mul (continuous_star.comp (continuous_entry i k))

theorem patch_open (i : Fin 3) : IsOpen (patch i) :=
  isOpen_ne_fun (continuous_gram i i) continuous_const

theorem patch_cover (a : P) : ∃ i, a ∈ patch i := by
  obtain ⟨x,y,hx,hy,_,ha⟩ := a.property
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (unit_ne hx)
  exact ⟨i,(patch_iff hy ha i).mpr hi⟩

def col (i : Fin 3) (z : C2) : C3 := i.insertNth 1 z
def row (i : Fin 3) (z w : C2) : C3 :=
  i.insertNth (-∑ j, z j * w j) w

theorem col_ne (i : Fin 3) (z : C2) : col i z ≠ 0 := by
  intro h
  have e := congrFun h i
  simp [col] at e

theorem row_ne (i : Fin 3) (z : C2) {w : C2} (hw : w ≠ 0) : row i z w ≠ 0 := by
  intro h
  apply hw
  funext j
  simpa [row] using congrFun h (i.succAbove j)

theorem row_zero (i : Fin 3) (z : C2) : row i z 0 = 0 := by
  unfold row
  apply Fin.insertNth_eq_iff.mpr
  exact ⟨by simp, rfl⟩

theorem incidence (i : Fin 3) (z w : C2) :
    ∑ j, col i z j * row i z w j = 0 := by
  rw [Fin.sum_univ_succAbove _ i]
  simp [col, row]

theorem incidence_norm (i : Fin 3) (z w : C2) :
    ∑ j, normalize (col i z) j * normalize (row i z w) j = 0 := by
  simp only [normalize, div_mul_div_comm, ← Finset.sum_div, incidence, zero_div]

abbrev Param := C2 × Punct

def project (i : Fin 3) (d : Param) : P :=
  let x := col i d.1
  let y := row i d.1 d.2.val
  ⟨Matrix.of fun j k => normalize x j * normalize y k,
    ⟨_,_, normalize_unit (col_ne i d.1), normalize_unit (row_ne i d.1 d.2.property),
      incidence_norm i d.1 d.2.val, fun _ _ => rfl⟩⟩

theorem continuous_col (i : Fin 3) : Continuous (fun d : Param => col i d.1) :=
  Continuous.finInsertNth i continuous_const continuous_fst

theorem continuous_row (i : Fin 3) : Continuous (fun d : Param => row i d.1 d.2.val) := by
  have hv : Continuous (fun d : Param => d.2.val) := continuous_subtype_val.comp continuous_snd
  refine Continuous.finInsertNth i (Continuous.neg (continuous_finsetSum _ fun j _ => ?_)) hv
  exact ((continuous_apply j).comp continuous_fst).mul ((continuous_apply j).comp hv)

theorem continuous_project (i : Fin 3) : Continuous (project i) := by
  have hx := continuous_normalize (continuous_col i) (fun d => col_ne _ d.1)
  have hy := continuous_normalize (continuous_row i) (fun d => row_ne _ _ d.2.property)
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro j k
  exact ((continuous_apply j).comp hx).mul ((continuous_apply k).comp hy)

theorem project_mem (i j : Fin 3) (d : Param) :
    project i d ∈ patch j ↔ col i d.1 j ≠ 0 := by
  have ha : ∀ j k, (project i d).val j k =
      normalize (col i d.1) j * normalize (row i d.1 d.2.val) k := fun _ _ => rfl
  rw [patch_iff (normalize_unit (row_ne i d.1 d.2.property)) ha, normalize]
  exact ⟨fun h e => h (by rw [e, zero_div]), fun h => div_ne_zero h (scale_ne (col_ne _ _))⟩

theorem project_mem_self (i : Fin 3) (d : Param) : project i d ∈ patch i := by
  rw [project_mem]
  simp [col]

end Bismut.Cover
end

/- The Gram matrix determines column ratios independently of the chosen unit
representatives. Together with the two free row entries these give a continuous
section of the parametrization. The overlap condition in parameters just asks
that one free column coordinate be nonzero. -/
noncomputable section
open Set Topology
open scoped ComplexConjugate Matrix Matrix.Norms.Operator

namespace Bismut.Cover

def readCol (i : Fin 3) (a : P) : C2 := fun j =>
  gram a (i.succAbove j) i / gram a i i

def readRow (i : Fin 3) (a : P) : C2 := fun j => a.val i (i.succAbove j)

theorem restore {a : P} {x y : C3} (hy : unitVec y) (hxy : ∑ k, x k * y k = 0)
    (ha : ∀ i j, a.val i j = x i * y j) (i : Fin 3) (hi : a ∈ patch i) :
    col i (readCol i a) = (x i)⁻¹ • x ∧ row i (readCol i a) (readRow i a) = x i • y := by
  have hn := (patch_iff hy ha i).mp hi
  have hc : conj (x i) ≠ 0 := by simpa using hn
  have he (j : Fin 2) : readCol i a j = (x i)⁻¹ * x (i.succAbove j) := by
    rw [readCol, gram_eq hy ha, gram_eq hy ha]
    field_simp
  have hr (j : Fin 2) : readRow i a j = x i * y (i.succAbove j) := ha _ _
  constructor
  · apply Fin.insertNth_eq_iff.mpr
    exact ⟨(inv_mul_cancel₀ hn).symm, funext he⟩
  · apply Fin.insertNth_eq_iff.mpr
    refine ⟨?_,funext hr⟩
    rw [Fin.sum_univ_succAbove _ i] at hxy
    change -∑ j, readCol i a j * readRow i a j = x i * y i
    have e : ∑ j, readCol i a j * readRow i a j =
        ∑ j, x (i.succAbove j) * y (i.succAbove j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [he, hr]
      field_simp
    rw [e]
    exact (eq_neg_of_add_eq_zero_left hxy).symm

theorem read_ne (i : Fin 3) {a : P} (hi : a ∈ patch i) : readRow i a ≠ 0 := by
  obtain ⟨x,y,_,hy,hxy,ha⟩ := a.property
  have hn := (patch_iff hy ha i).mp hi
  have hr := (restore hy hxy ha i hi).2
  intro h
  rw [h, row_zero] at hr
  exact smul_ne_zero hn (unit_ne hy) hr.symm

def liftParam (i : Fin 3) (a : patch i) : Param :=
  (readCol i a.val, ⟨readRow i a.val, read_ne i a.property⟩)

theorem continuous_lift (i : Fin 3) : Continuous (liftParam i) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro j
    exact ((continuous_gram (i.succAbove j) i).comp continuous_subtype_val).div
      ((continuous_gram i i).comp continuous_subtype_val) (fun a : patch i => a.property)
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact (continuous_entry i (i.succAbove j)).comp continuous_subtype_val

theorem project_lift (i : Fin 3) (a : patch i) : project i (liftParam i a) = a.val := by
  obtain ⟨x,y,hx,hy,hxy,ha⟩ := a.val.property
  have hn := (patch_iff hy ha i).mp a.property
  obtain ⟨hc,hr⟩ := restore hy hxy ha i a.property
  have hm : mass ((x i)⁻¹ • x) * mass (x i • y) = 1 := by
    rw [mass_smul, mass_smul, unit_iff_mass.mp hx, unit_iff_mass.mp hy,
      Complex.normSq_inv, mul_one, mul_one, inv_mul_cancel₀ (Complex.normSq_pos.mpr hn).ne']
  apply Subtype.ext
  apply Matrix.ext
  intro j k
  change normalize (col i (readCol i a.val)) j *
    normalize (row i (readCol i a.val) (readRow i a.val)) k = _
  rw [hc, hr, ha, normalize, normalize, div_mul_div_comm, scale_mul hm, div_one]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem simple_patch (i : Fin 3) : IsSimplyConnected (patch i) := by
  let f : Param → patch i := fun d => ⟨project i d, project_mem_self i d⟩
  have := punct_simple
  have : SimplyConnectedSpace Param := simple_prod
  exact simple_retract f (liftParam i) ((continuous_project i).subtype_mk _)
    (continuous_lift i) (fun a => Subtype.ext (project_lift i a))

theorem common_point : ∃ a : P, ∀ i, a ∈ patch i := by
  let w : Punct := ⟨![1,0], fun h => one_ne_zero (show (1 : ℂ) = 0 from congrFun h 0)⟩
  refine ⟨project 0 (1,w), ?_⟩
  intro i
  rw [project_mem]
  by_cases h : i = 0
  · rw [h]
    simp [col]
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    simp [col]

theorem connected_inter (i j : Fin 3) : IsPathConnected (patch i ∩ patch j) := by
  have := punct_simple
  by_cases h : j = i
  · rw [h, inter_self]
    exact (simple_patch i).isPathConnected
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  let V : Set Param := {z : C2 | z k ≠ 0} ×ˢ univ
  have hc : IsPathConnected V := (coord_connected k).prod isPathConnected_univ
  have e : patch i ∩ patch (i.succAbove k) = project i '' V := by
    have e' (d : Param) : project i d ∈ patch (i.succAbove k) ↔ d ∈ V := by
      rw [project_mem]
      simp [col,V]
    ext a
    constructor
    · rintro ⟨ha,hb⟩
      let v : patch i := ⟨a,ha⟩
      have hv : project i (liftParam i v) = a := project_lift i v
      exact ⟨liftParam i v, (e' _).mp (hv.symm ▸ hb), hv⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨project_mem_self _ _, (e' _).mpr hd⟩
  rw [e]
  exact hc.image (continuous_project i)

theorem p_simple : SimplyConnectedSpace P := by
  obtain ⟨a,ha⟩ := common_point
  exact simple_cover a patch patch_open patch_cover ha simple_patch connected_inter

end Bismut.Cover

theorem Bismut.model_simple : SimplyConnectedSpace (Bismut.P × Bismut.S) := by
  have := Bismut.Cover.p_simple
  have := Bismut.Cover.sphere_simple
  exact Bismut.Cover.simple_prod

end

/-! ## The transitive U(3) × U(2) action -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator
open Matrix

abbrev Obj := P × S
abbrev Ambient := Mat3 × C2

def forget (p : Obj) : Ambient := (p.1.val,p.2.val)

theorem forget_inj : Function.Injective forget := by
  intro p q e
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

theorem forget_cont : Continuous forget := by unfold forget; fun_prop

theorem through_forget {X : Type} [TopologicalSpace X] {f : X → Obj}
    (h : Continuous (forget ∘ f)) : Continuous f :=
  (h.fst.subtype_mk _).prodMk (h.snd.subtype_mk _)

theorem Uni.one : Uni (1 : L) := by simp [Uni]

theorem Uni.mul {a b : L} (ha : Uni a) (hb : Uni b) : Uni (a*b) := by
  constructor
  · rw [star_mul, mul_assoc, ← mul_assoc (star a), ha.1, one_mul, hb.1]
  · rw [star_mul, ← mul_assoc, mul_assoc a, hb.2, mul_one, ha.2]

theorem Uni.adj {a : L} (ha : Uni a) : Uni (star a) := by
  unfold Uni; rw [star_star]; exact ⟨ha.2, ha.1⟩

def col (a : L) : C3 := fun i => a.1 i 0
def row (a : L) : C3 := fun j => conj (a.1 j 2)
def first (a : L) : C2 := fun i => a.2 i 0
def pr (a : L) : Ambient := (vecMulVec (col a) (row a), first a)

def act (a : L) (q : Ambient) : Ambient :=
  (a.1 * q.1 * a.1ᴴ, a.2 *ᵥ q.2)

theorem act_one (p : Ambient) : act 1 p = p := by simp [act]

theorem act_mul (a b : L) (p : Ambient) : act a (act b p) = act (a * b) p := by
  simp [act, mul_assoc, mulVec_mulVec]

theorem act_pr (a b : L) : act a (pr b) = pr (a * b) := by
  apply Prod.ext
  · ext i j : 2
    simp only [act, pr, Prod.fst_mul, mul_apply, vecMulVec_apply, col, row, conjTranspose_apply,
      starRingEnd_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    simp_rw [mul_assoc]
  · funext i
    rfl

theorem pr_mem {a : L} (ha : Uni a) : flagUnit (pr a).1 ∧ unitVec (pr a).2 := by
  have r : a.1ᴴ * a.1 = 1 := congrArg Prod.fst ha.1
  have s : a.2ᴴ * a.2 = 1 := congrArg Prod.snd ha.1
  have e (i j : Fin 3) : (∑ k, conj (a.1 k i) * a.1 k j) = (1:M3) i j :=
    congrFun (congrFun r i) j
  refine ⟨⟨col a,row a, ?_, ?_, ?_, fun _ _ => rfl⟩, ?_⟩
  · simpa [unitVec, col] using e 0 0
  · simpa [unitVec, row, mul_comm] using e 2 2
  · simpa [col,row,mul_comm] using e 2 0
  · have d : (∑ k, conj (a.2 k 0) * a.2 k 0) = (1:M2) 0 0 := congrFun (congrFun s 0) 0
    simpa [pr,first,unitVec] using d

def point (a : L) (ha : Uni a) : Obj := (⟨_,(pr_mem ha).1⟩,⟨_,(pr_mem ha).2⟩)

def mid (x y : C3) : C3 :=
  ![y 1 * conj (x 2) - y 2 * conj (x 1),
    y 2 * conj (x 0) - y 0 * conj (x 2),
    y 0 * conj (x 1) - y 1 * conj (x 0)]

def complete3 (x y : C3) : M3 :=
  Matrix.of fun i => ![x i, mid x y i, conj (y i)]

def complete2 (w : C2) : M2 := !![w 0, -conj (w 1); w 1, conj (w 0)]

def complete (x y : C3) (w : C2) : L := (complete3 x y, complete2 w)

theorem complete_pr (x y : C3) (w : C2) : pr (complete x y w) = (vecMulVec x y,w) := by
  have h : row (complete x y w) = y := by funext i; simp [row, complete, complete3]
  have e : first (complete x y w) = w := by
    funext i; fin_cases i <;> simp [first, complete, complete2]
  rw [pr, h, e]; rfl

theorem mid_unit {x y : C3} (hx : unitVec x) (hy : unitVec y) (h : ∑ i, x i * y i = 0) :
    unitVec (mid x y) := by
  have d : (∑ i, conj (mid x y i) * mid x y i) =
      (∑ i, conj (x i) * x i) * (∑ i, conj (y i) * y i) -
      (∑ i, x i * y i) * conj (∑ i, x i * y i) := by
    simp [Fin.sum_univ_succ, mid]
    ring
  unfold unitVec at *
  rw [d, hx, hy, h, zero_mul, sub_zero, one_mul]

theorem ortho_mid₁ (x y : C3) : ∑ i, conj (x i) * mid x y i = 0 := by
  simp [mid, Fin.sum_univ_succ]
  ring

theorem ortho_mid₂ (x y : C3) : ∑ i, y i * mid x y i = 0 := by
  simp [mid, Fin.sum_univ_succ]
  ring

theorem complete_unit {x y : C3} {w : C2}
    (hx : unitVec x) (hy : unitVec y) (h : ∑ i, x i * y i = 0) (hw : unitVec w) :
    Uni (complete x y w) := by
  have a : (complete3 x y)ᴴ * complete3 x y = 1 := by
    have d := mid_unit hx hy h
    have p := ortho_mid₁ x y
    have q := ortho_mid₂ x y
    have h' := congrArg (starRingEnd ℂ) h
    have p' := congrArg (starRingEnd ℂ) p
    have q' := congrArg (starRingEnd ℂ) q
    unfold unitVec at hx hy d
    simp only [map_sum, map_mul, starRingEnd_self_apply, map_zero] at h' p' q'
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      simp [complete3, mul_apply, ← starRingEnd_apply, one_apply] <;>
      first | assumption | simpa [mul_comm] using hy | simpa [mul_comm] using h |
        simpa [mul_comm] using p' | simpa [mul_comm] using q'
  have b : (complete2 w)ᴴ * complete2 w = 1 := by
    simp [unitVec, Fin.sum_univ_succ] at hw
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      simp [complete2, mul_apply, Fin.sum_univ_succ, ← starRingEnd_apply, one_apply] <;>
      first | ring1 | simpa [mul_comm,add_comm] using hw
  have t : star (complete x y w) * complete x y w = 1 := Prod.ext a b
  exact ⟨t, Prod.ext (mul_eq_one_comm.mp a) (mul_eq_one_comm.mp b)⟩

theorem represent (p : Obj) : ∃ a : L, Uni a ∧ pr a = forget p := by
  obtain ⟨x,y,hx,hy,h,e⟩ := p.1.property
  refine ⟨complete x y p.2.val, complete_unit hx hy h p.2.property, ?_⟩
  rw [complete_pr]
  exact Prod.ext (Matrix.ext (fun i j => (e i j).symm)) rfl

end Bismut
end

/-! ## A local section from five complex variables -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator Real
open Complex Matrix

section Scale
variable {n : ℕ}

def sq (u : Coordinates n) : ℝ := ∑ i, Complex.normSq (u i)

def logs (u : Coordinates n) : ℝ := Real.log (sq u) / 2

theorem unit_sq (u : Coordinates n) : unitVec u ↔ sq u = 1 := by
  have t : (sq u : ℂ) = ∑ i, conj (u i) * u i := by
    simp only [sq, ofReal_sum, normSq_eq_conj_mul_self]
  rw [unitVec, ← t, ofReal_eq_one]

theorem sq_smul (c : ℂ) (u : Coordinates n) : sq (c • u) = normSq c * sq u := by
  simp [sq, Finset.mul_sum]

theorem sq_pos {u : Coordinates n} (i : Fin n) (h : u i ≠ 0) : 0 < sq u :=
  Finset.sum_pos' (fun _j _ => normSq_nonneg _) ⟨i, Finset.mem_univ _, normSq_pos.mpr h⟩

theorem unit_scale {c : ℂ} {u : Coordinates n} (h : 0 < sq u)
    (e : c.re = - logs u) : unitVec (exp c • u) := by
  rw [unit_sq, sq_smul, normSq_eq_norm_sq, norm_exp, pow_two, ← Real.exp_add, e,
    show -logs u + -logs u = -Real.log (sq u) by unfold logs; ring, Real.exp_neg,
    Real.exp_log h, inv_mul_cancel₀ h.ne']

theorem logs_scale {c : ℂ} {u : Coordinates n} (h : 0 < sq u)
    (hc : c ≠ 0) (e : unitVec (c • u)) : logs u = - Real.log ‖c‖ := by
  rw [unit_sq, sq_smul, normSq_eq_norm_sq] at e
  have eq := congrArg Real.log e
  rw [Real.log_one, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hc)) h.ne',
      Real.log_pow, Nat.cast_ofNat] at eq
  unfold logs
  linarith

end Scale

def line (z : V) : C3 := ![1, z 0, z 1]
def cov (z : V) : C3 := ![-z 1 - z 0 * z 2, z 2, 1]
def aux (z : V) : C2 := ![1, z 3]

theorem pos_line (z : V) : 0 < sq (line z) := sq_pos 0 one_ne_zero
theorem pos_cov (z : V) : 0 < sq (cov z) := sq_pos 2 one_ne_zero
theorem pos_aux (z : V) : 0 < sq (aux z) := sq_pos 0 one_ne_zero

def gauge (z : V) : ℂ :=
  -((z 4).re : ℂ) - (logs (line z) : ℂ) - (logs (cov z) : ℂ) + I * (logs (aux z) : ℂ)

def aExp (z : V) := z 4 + gauge z
def bExp (z : V) := I * gauge z
def unitX (z : V) : C3 := exp (aExp z + (logs (cov z) : ℂ)) • line z
def unitY (z : V) : C3 := exp (-(logs (cov z) : ℂ)) • cov z
def unitW (z : V) : C2 := exp (bExp z) • aux z

def moving (z : V) : L := complete (unitX z) (unitY z) (unitW z)

theorem moving_uni (z : V) : Uni (moving z) := by
  unfold moving unitX unitY unitW
  apply complete_unit
  · apply unit_scale (pos_line z)
    simp [aExp, gauge]; ring
  · apply unit_scale (pos_cov z)
    simp
  · simp [Fin.sum_univ_succ, line, cov]
    ring
  · apply unit_scale (pos_aux z)
    simp [bExp, gauge]

def normal (z : V) : Ambient :=
  (exp (aExp z) • vecMulVec (line z) (cov z), exp (bExp z) • aux z)

theorem moving_pr (z : V) : pr (moving z) = normal z := by
  rw [moving, complete_pr]
  refine Prod.ext ?_ rfl
  ext i j : 2
  simp only [normal, unitX, unitY, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  have e : exp (aExp z + ↑(logs (cov z))) * exp (-↑(logs (cov z))) = exp (aExp z) := by
    rw [← exp_add]; simp
  rw [← e]
  ring

def read (p : Ambient) : V :=
  ![p.1 1 2 / p.1 0 2, p.1 2 2 / p.1 0 2, p.1 0 1 / p.1 0 2, p.2 1 / p.2 0,
    log (p.1 0 2) + I * log (p.2 0)]

def Valid (p : Ambient) : Prop := p.1 0 2 ∈ slitPlane ∧ p.2 0 ∈ slitPlane

def strip (a : ℂ) : Prop := -Real.pi < a.im ∧ a.im < Real.pi

def domain : Set V := {z | strip (aExp z) ∧ strip (bExp z)}

theorem in_slit {c : ℂ} (h : strip c) : exp c ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg, ← Complex.log_im, Complex.log_exp h.1 h.2.le]
  exact ⟨h.2.ne, Complex.exp_ne_zero _⟩

theorem normal_a (z : V) : (normal z).1 0 2 = exp (aExp z) := by
  simp [normal,line,cov]

theorem normal_b (z : V) : (normal z).2 0 = exp (bExp z) := by
  simp [normal,aux]

theorem normal_valid {z : V} (hz : z ∈ domain) : Valid (normal z) := by
  rw [Valid, normal_a, normal_b]
  exact ⟨in_slit hz.1, in_slit hz.2⟩

theorem read_normal {z : V} (hz : z ∈ domain) : read (normal z) = z := by
  have e : aExp z + I * bExp z = z 4 := by
    rw [aExp,bExp, ← mul_assoc, I_mul_I, neg_one_mul]; ring
  funext i
  rw [read, normal_a, normal_b, log_exp hz.1.1 hz.1.2.le, log_exp hz.2.1 hz.2.2.le, e]
  fin_cases i <;> simp [normal,line,cov,aux,exp_ne_zero]

end Bismut
end

/-! ## Inverting the normalization on the chosen logarithm branch -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator Real
open Complex Matrix

theorem gauge_read (p : Obj) (hv : Valid (forget p)) :
    gauge (read (forget p)) = -I * log ((forget p).2 0) ∧ normal (read (forget p)) = forget p := by
  let t := forget p
  let z := read t
  obtain ⟨x,y,hx,hy,h,e⟩ := p.1.property
  have E (i j) : t.1 i j = x i * y j := e i j
  have ne : t.1 0 2 ≠ 0 := slitPlane_ne_zero hv.1
  have nw : t.2 0 ≠ 0 := slitPlane_ne_zero hv.2
  have m : x 0 * y 2 ≠ 0 := (E 0 2) ▸ ne
  have nx := left_ne_zero_of_mul m
  have ny := right_ne_zero_of_mul m
  have ex : x 0 • line z = x := by
    funext i
    fin_cases i <;> simp [line,z,read,E] <;> field_simp
  have ey : y 2 • cov z = y := by
    have d : x 0 * y 0 + (x 1 * y 1 + x 2 * y 2) = 0 := by
      simpa [Fin.sum_univ_succ] using h
    funext i
    fin_cases i <;> simp [cov,z,read,E] <;> field_simp
    linear_combination -d
  have ew : t.2 0 • aux z = t.2 := by
    funext i
    fin_cases i <;> simp [aux,z,read]
    field_simp
  have l := logs_scale (pos_line z) nx (by rw [ex]; exact hx)
  have r := logs_scale (pos_cov z) ny (by rw [ey]; exact hy)
  have s := logs_scale (pos_aux z) nw (by rw [ew]; exact p.2.property)
  have uz : z 4 = log (t.1 0 2) + I * log (t.2 0) := rfl
  have G : gauge z = -I * log (t.2 0) := by
    rw [gauge,l,r,s,uz,E]
    apply Complex.ext <;>
      simp [log_re, Real.log_mul (norm_ne_zero_iff.mpr nx) (norm_ne_zero_iff.mpr ny)]
    ring
  refine ⟨G, ?_⟩
  have eqA : aExp z = log (t.1 0 2) := by rw [aExp,uz,G]; ring
  have eqB : bExp z = log (t.2 0) := by rw [bExp,G,←mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul]
  change normal z = t
  rw [normal, eqA, eqB, exp_log ne, exp_log nw, ew]
  refine Prod.ext ?_ rfl
  ext i j : 2
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, E]
  have ei : x 0 * line z i = x i := congrFun ex i
  have ej : y 2 * cov z j = y j := congrFun ey j
  rw [← ei, ← ej]
  ring

theorem strip_log {a : ℂ} (ha : a ∈ slitPlane) : strip (log a) := by
  rw [strip, log_im]
  exact ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) (mem_slitPlane_iff_arg.mp ha).1⟩

theorem read_domain (p : Obj) (h : Valid (forget p)) : read (forget p) ∈ domain := by
  have d := (gauge_read p h).1
  have u : read (forget p) 4 = log ((forget p).1 0 2) + I * log ((forget p).2 0) := rfl
  constructor
  · rw [aExp, u, d, neg_mul, add_neg_cancel_right]
    exact strip_log h.1
  · rw [bExp, d, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    exact strip_log h.2

end Bismut
end

/-! ## Real smoothness of the moving frame -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator Real
open Complex Matrix

section Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem of_matrix {k : ℕ} (f : E → Matrix (Fin k) (Fin k) ℂ)
    (h : ∀ i j, ContDiff ℝ ∞ (fun z => f z i j)) : ContDiff ℝ ∞ f := by
  let m : (Fin k → Fin k → ℂ) →L[ℝ] Matrix (Fin k) (Fin k) ℂ := rlin Matrix.of
    (by intro c x y; rfl)
  exact m.contDiff.comp (contDiff_pi.mpr fun i => contDiff_pi.mpr (h i))

theorem smooth_re {f : E → ℂ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => (f x).re) := Complex.reCLM.contDiff.comp h

theorem smooth_im {f : E → ℂ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => (f x).im) := Complex.imCLM.contDiff.comp h

theorem smooth_coe {f : E → ℝ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp h

theorem smooth_conj {f : E → ℂ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => conj (f x)) :=
  (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.contDiff.comp h

theorem smooth_sq {f : E → ℂ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => normSq (f x)) := by
  simp only [Complex.normSq_apply]
  exact ((smooth_re h).mul (smooth_re h)).add ((smooth_im h).mul (smooth_im h))

theorem smooth_logs {n : ℕ} {f : E → Coordinates n}
    (h : ∀ i, ContDiff ℝ ∞ (fun x => f x i)) (hp : ∀ x, 0 < sq (f x)) :
    ContDiff ℝ ∞ (fun x => logs (f x)) := by
  have t : ContDiff ℝ ∞ (fun x => sq (f x)) := by
    unfold sq
    exact ContDiff.sum (fun i _ => smooth_sq (h i))
  exact (t.log (fun x => (hp x).ne')).div_const _

end Smooth

theorem smooth_line (i : Fin 3) : ContDiff ℝ ∞ (fun z => line z i) := by
  fin_cases i <;> simp [line] <;> fun_prop

theorem smooth_cov (i : Fin 3) : ContDiff ℝ ∞ (fun z => cov z i) := by
  fin_cases i <;> simp [cov] <;> fun_prop

theorem smooth_aux (i : Fin 2) : ContDiff ℝ ∞ (fun z => aux z i) := by
  fin_cases i <;> simp [aux] <;> fun_prop

theorem smooth_gauge : ContDiff ℝ ∞ gauge :=
  ((((smooth_coe (smooth_re (by fun_prop : ContDiff ℝ ∞ (fun z : V => z 4)))).neg).sub
    (smooth_coe (smooth_logs (f := line) smooth_line pos_line))).sub
      (smooth_coe (smooth_logs (f := cov) smooth_cov pos_cov))).add
        (contDiff_const.mul (smooth_coe (smooth_logs (f := aux) smooth_aux pos_aux)))

theorem smooth_a : ContDiff ℝ ∞ aExp :=
  (show ContDiff ℝ ∞ (fun z : V => z 4) by fun_prop).add smooth_gauge

theorem smooth_b : ContDiff ℝ ∞ bExp := contDiff_const.mul smooth_gauge

theorem smooth_X (i : Fin 3) : ContDiff ℝ ∞ (fun z => unitX z i) :=
  ((smooth_a.add (smooth_coe (smooth_logs (f := cov) smooth_cov pos_cov))).cexp).mul
    (smooth_line i)

theorem smooth_Y (i : Fin 3) : ContDiff ℝ ∞ (fun z => unitY z i) :=
  (smooth_coe (smooth_logs (f := cov) smooth_cov pos_cov)).neg.cexp.mul (smooth_cov i)

theorem smooth_W (i : Fin 2) : ContDiff ℝ ∞ (fun z => unitW z i) :=
  smooth_b.cexp.mul (smooth_aux i)

theorem smooth_moving : ContDiff ℝ ∞ moving := by
  have m (i : Fin 3) : ContDiff ℝ ∞ (fun z => mid (unitX z) (unitY z) i) := by
    fin_cases i <;> simp [mid] <;>
      exact ((smooth_Y _).mul (smooth_conj (smooth_X _))).sub
        ((smooth_Y _).mul (smooth_conj (smooth_X _)))
  have a : ContDiff ℝ ∞ (fun z => complete3 (unitX z) (unitY z)) := by
    apply of_matrix
    intro i j
    fin_cases j <;> simp [complete3]
    · exact smooth_X i
    · exact m i
    · exact smooth_conj (smooth_Y i)
  have b : ContDiff ℝ ∞ (fun z => complete2 (unitW z)) := by
    apply of_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [complete2]
    · exact smooth_W _
    · exact (smooth_conj (smooth_W _)).neg
    · exact smooth_W _
    · exact smooth_conj (smooth_W _)
  exact a.prodMk b

theorem continuous_pr : Continuous pr := by
  unfold pr col row first
  apply Continuous.prodMk
  · apply continuous_matrix
    intro i j; simp only [vecMulVec_apply]; fun_prop
  · fun_prop

theorem continuous_normal : Continuous normal := by
  have t : normal = pr ∘ moving := funext fun z => (moving_pr z).symm
  rw [t]
  exact continuous_pr.comp smooth_moving.continuous

theorem continuous_act (a : L) : Continuous (act a) := by unfold act; fun_prop

theorem open_domain : IsOpen domain := by
  have s : IsOpen {v : ℂ | strip v} := isOpen_lt continuous_const Complex.continuous_im
    |>.inter (isOpen_lt Complex.continuous_im continuous_const)
  exact (s.preimage smooth_a.continuous).inter (s.preimage smooth_b.continuous)

theorem open_valid : IsOpen {p : Ambient | Valid p} := by
  have a : Continuous (fun p : Ambient => p.1 0 2) := by fun_prop
  have b : Continuous (fun p : Ambient => p.2 0) := by fun_prop
  exact (isOpen_slitPlane.preimage a).inter (isOpen_slitPlane.preimage b)

end Bismut
end

/-! ## Holomorphic changes of coordinates by fixing the gauge at one point -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator Real
open Complex Matrix

def shift (a b : ℂ) (p : Ambient) : Ambient :=
  (exp a • p.1, exp b • p.2)

theorem shift_zero (p : Ambient) : shift 0 0 p = p := by simp [shift]

theorem act_shift (k : L) (a b : ℂ) (p : Ambient) :
    act k (shift a b p) = shift a b (act k p) := by
  simp [act,shift, mulVec_smul]

theorem shift_add (a b c d : ℂ) (p : Ambient) :
    shift a b (shift c d p) = shift (a+c) (b+d) p := by
  simp [shift,exp_add,smul_smul]

theorem log_shift {a c : ℂ} (hc : c ≠ 0) (ha : strip (a + log c)) :
    log (exp a * c) = a + log c := by
  have t := log_exp ha.1 ha.2.le
  rwa [exp_add, exp_log hc] at t

theorem read_shift (p : Ambient) (a b : ℂ) (hp : Valid p)
    (ha : strip (a + log (p.1 0 2))) (hb : strip (b + log (p.2 0))) :
    read (shift a b p) = read p + vert (a + I * b) := by
  funext i
  fin_cases i <;>
    simp [read,shift,vert, log_shift (slitPlane_ne_zero hp.1) ha,
      log_shift (slitPlane_ne_zero hp.2) hb, mul_div_mul_left _ _ (exp_ne_zero _)]
  ring

def frozen (c : ℂ) (z : V) : Ambient :=
  shift (z 4 + c) (I*c) (vecMulVec (line z) (cov z), aux z)

theorem freeze (c : ℂ) (z : V) :
    normal z = shift (gauge z - c) (I * (gauge z - c)) (frozen c z) := by
  rw [frozen, shift_add, show gauge z - c + (z 4 + c) = aExp z by unfold aExp; ring,
    show I * (gauge z - c) + I*c = bExp z by unfold bExp; ring]
  rfl

theorem read_smooth {f : V → Ambient} {z : V} (h : Valid (f z))
    (p : ∀ i j, ContDiffAt ℂ ω (fun x => (f x).1 i j) z)
    (q : ∀ i, ContDiffAt ℂ ω (fun x => (f x).2 i) z) :
    ContDiffAt ℂ ω (fun x => read (f x)) z := by
  have h₁ := slitPlane_ne_zero h.1
  have h₂ := slitPlane_ne_zero h.2
  rw [contDiffAt_pi]
  intro i
  fin_cases i <;> simp only [read] <;> first
  | exact (p 1 2).div (p 0 2) h₁
  | exact (p 2 2).div (p 0 2) h₁
  | exact (p 0 1).div (p 0 2) h₁
  | exact (q 1).div (q 0) h₂
  | exact ((Complex.contDiffAt_log h.1).comp z (p 0 2)).add
      (contDiffAt_const.mul ((Complex.contDiffAt_log h.2).comp z (q 0)))

theorem frozen_holo (k : L) (c : ℂ) (z : V) (h : Valid (act k (frozen c z))) :
    ContDiffAt ℂ ω (fun x => read (act k (frozen c x))) z := by
  have hl (i : Fin 3) : ContDiffAt ℂ ω (fun x => line x i) z := by
    fin_cases i <;> simp [line] <;> fun_prop
  have hv (i : Fin 3) : ContDiffAt ℂ ω (fun x => cov x i) z := by
    fin_cases i <;> simp [cov] <;> fun_prop
  have hw (i : Fin 2) : ContDiffAt ℂ ω (fun x => aux x i) z := by
    fin_cases i <;> simp [aux] <;> fun_prop
  apply read_smooth (f := fun x => act k (frozen c x)) h
  · intro i j
    simp only [act,frozen,shift,Matrix.mul_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
    fun_prop (disch := first | apply hl | apply hv)
  · intro i
    simp only [act,frozen,shift,mulVec,dotProduct,Pi.smul_apply,smul_eq_mul]
    fun_prop (disch := apply hw)

def coord (k : L) (z : V) : V := read (act k (normal z))

theorem open_strip : IsOpen {a : ℂ | strip a} :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

theorem holo_coord {k : L} {z : V} (h : Valid (act k (normal z))) :
    ContDiffAt ℂ ω (coord k) z := by
  let c := gauge z
  let p := fun x => act k (frozen c x)
  have hc : Continuous p := by
    have d : Continuous (frozen c) := by
      unfold frozen shift
      apply Continuous.prodMk
      · apply continuous_matrix
        intro i j
        simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
        exact (show Continuous (fun z : V => exp (z 4 + c)) by fun_prop).mul
          ((smooth_line i).continuous.mul (smooth_cov j).continuous)
      · apply continuous_pi
        intro i
        simp only [Pi.smul_apply, smul_eq_mul]
        exact continuous_const.mul (smooth_aux i).continuous
    exact (continuous_act k).comp d
  have eq : p z = act k (normal z) := rfl
  have hp : Valid (p z) := h
  have H := frozen_holo k c z hp
  have d : Continuous (fun x => gauge x - c) := smooth_gauge.continuous.sub continuous_const
  have e : ContinuousAt (fun x => gauge x - c + log ((p x).1 0 2)) z :=
    d.continuousAt.add ((show Continuous (fun x => (p x).1 0 2) by fun_prop).continuousAt.clog hp.1)
  have f : ContinuousAt (fun x => I * (gauge x - c) + log ((p x).2 0)) z :=
    (continuous_const.mul d).continuousAt.add
      ((show Continuous (fun x => (p x).2 0) by fun_prop).continuousAt.clog hp.2)
  apply H.congr_of_eventuallyEq
  have a : ∀ᶠ x in 𝓝 z, strip (gauge x - c + log ((p x).1 0 2)) :=
    e.eventually (open_strip.mem_nhds (by simpa [c] using strip_log hp.1))
  have b : ∀ᶠ x in 𝓝 z, strip (I * (gauge x - c) + log ((p x).2 0)) :=
    f.eventually (open_strip.mem_nhds (by simpa [c] using strip_log hp.2))
  filter_upwards [a,b,hc.continuousAt (open_valid.mem_nhds hp)] with x ha hb hx
  rw [coord, freeze c, act_shift, read_shift _ _ _ (show Valid (p x) from hx) ha hb,
    ← mul_assoc, I_mul_I, neg_one_mul, add_neg_cancel]
  have zero : vert 0 = 0 := by funext i; fin_cases i <;> simp [vert]
  rw [zero, add_zero]

end Bismut
end

/-! ## Partial homeomorphisms and the atlas -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator Real
open Complex Matrix

def rep (p : Obj) : L := (represent p).choose
theorem rep_unit (p : Obj) : Uni (rep p) := (represent p).choose_spec.1
theorem rep_pr (p : Obj) : pr (rep p) = forget p := (represent p).choose_spec.2

def operate (k : L) (hk : Uni k) (p : Obj) : Obj := point (k * rep p) (hk.mul (rep_unit p))

theorem forget_operate {k : L} {hk : Uni k} (p : Obj) :
    forget (operate k hk p) = act k (forget p) := by
  rw [← rep_pr p, act_pr]
  rfl

theorem operate_cont {k : L} (hk : Uni k) : Continuous (operate k hk) := by
  apply through_forget
  have e : forget ∘ operate k hk = act k ∘ forget := funext forget_operate
  rw [e]
  exact (continuous_act k).comp forget_cont

theorem operate_mul (a b : L) (ha : Uni a) (hb : Uni b) (p : Obj) :
    operate a ha (operate b hb p) = operate (a*b) (ha.mul hb) p := by
  apply forget_inj
  rw [forget_operate, forget_operate, forget_operate, act_mul]

theorem operate_one (p : Obj) : operate 1 Uni.one p = p := by
  apply forget_inj; rw [forget_operate, act_one]

def motion (k : L) (hk : Uni k) : Obj ≃ Obj where
  toFun := operate k hk
  invFun := operate (star k) hk.adj
  left_inv p := by
    apply forget_inj; rw [forget_operate, forget_operate, act_mul, hk.1, act_one]
  right_inv p := by
    apply forget_inj; rw [forget_operate, forget_operate, act_mul, hk.2, act_one]

theorem motion_transitive (x y : Obj) :
    ∃ k : L, ∃ hk : Uni k, motion k hk x = y := by
  refine ⟨rep y * star (rep x), (rep_unit y).mul (rep_unit x).adj, ?_⟩
  apply forget_inj
  change pr (_ * rep x) = _
  rw [mul_assoc, (rep_unit x).1, mul_one, rep_pr]

def fromV (z : V) : Obj := point (moving z) (moving_uni z)

theorem forget_V (z : V) : forget (fromV z) = normal z := moving_pr z

theorem continuous_fromV : Continuous fromV := by
  apply through_forget
  rw [show forget ∘ fromV = normal from funext forget_V]
  exact continuous_normal

def pole : Obj := point 1 Uni.one

theorem pole_valid : Valid (pr 1) := by
  simp [Valid, pr, vecMulVec_apply, col,row,first,mem_slitPlane_iff]

theorem centered (p : Obj) : act (star (rep p)) (forget p) = pr 1 := by
  rw [← rep_pr p, act_pr, (rep_unit p).1]

theorem read_cont {p : Ambient} (h : Valid p) : ContinuousAt read p := by
  have a : ContinuousAt (fun x : Ambient => x.1 0 2) p := by fun_prop
  have b : ContinuousAt (fun x : Ambient => x.2 0) p := by fun_prop
  rw [continuousAt_pi]
  intro i
  fin_cases i <;> simp only [read] <;> first
  | exact (show ContinuousAt (fun x : Ambient => x.1 1 2) p by fun_prop).div a (slitPlane_ne_zero h.1)
  | exact (show ContinuousAt (fun x : Ambient => x.1 2 2) p by fun_prop).div a (slitPlane_ne_zero h.1)
  | exact (show ContinuousAt (fun x : Ambient => x.1 0 1) p by fun_prop).div a (slitPlane_ne_zero h.1)
  | exact (show ContinuousAt (fun x : Ambient => x.2 1) p by fun_prop).div b (slitPlane_ne_zero h.2)
  | exact (a.clog h.1).add (continuousAt_const.mul (b.clog h.2))

def patch (p : Obj) : OpenPartialHomeomorph Obj V where
  toFun x := read (act (star (rep p)) (forget x))
  invFun z := operate (rep p) (rep_unit p) (fromV z)
  source := {x | Valid (act (star (rep p)) (forget x))}
  target := domain
  map_source' x hx := by
    let y := operate (star (rep p)) (rep_unit p).adj x
    have eq : forget y = act (star (rep p)) (forget x) := forget_operate x
    rw [← eq]
    exact read_domain y (by rw [eq]; exact hx)
  map_target' z hz := by
    change Valid (act (star (rep p)) _)
    rw [forget_operate, act_mul, (rep_unit p).1, act_one, forget_V]
    exact normal_valid hz
  left_inv' x hx := by
    let y := operate (star (rep p)) (rep_unit p).adj x
    have eq : forget y = act (star (rep p)) (forget x) := forget_operate x
    have d := (gauge_read y (by rw [eq]; exact hx)).2
    rw [eq] at d
    apply forget_inj
    rw [forget_operate, forget_V, d, act_mul, (rep_unit p).2, act_one]
  right_inv' z hz := by
    rw [forget_operate, act_mul, (rep_unit p).1, act_one, forget_V, read_normal hz]
  open_source := open_valid.preimage ((continuous_act _).comp forget_cont)
  open_target := open_domain
  continuousOn_toFun := fun x hx =>
    (ContinuousAt.comp (x := x) (f := act (star (rep p)) ∘ forget)
      (read_cont hx) ((continuous_act _).comp forget_cont).continuousAt).continuousWithinAt
  continuousOn_invFun := ((operate_cont (rep_unit p)).comp continuous_fromV).continuousOn

abbrev charts : ChartedSpace V Obj where
  atlas := range patch
  chartAt := patch
  mem_chart_source x := by
    change Valid (act (star (rep x)) (forget x))
    rw [centered]
    exact pole_valid
  chart_mem_atlas := fun x => mem_range_self x

end Bismut
end

/-! ## The stabilizer acts by isometries on the tangent model -/

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.Operator

namespace Bismut
namespace Stabilizer

open Matrix

/- The two distinguished columns of the three-dimensional block are supported
on their own coordinate axes. Unitarity then forces the remaining column.
The same reasoning applies to the two-dimensional block. -/
theorem diagonal_three {k : L} (hk : Uni k) (hp : pr k = pr 1) :
    k.1 = diagonal (fun i => k.1 i i) := by
  have h (i j : Fin 3) : k.1 i 0 * conj (k.1 j 2) =
      (1 : M3) i 0 * conj ((1 : M3) j 2) :=
    congrFun (congrFun (congrArg Prod.fst hp) i) j
  have h02 : k.1 0 0 * conj (k.1 2 2) = 1 := by simpa using h 0 2
  have hn := left_ne_zero_of_mul_eq_one h02
  have hm := right_ne_zero_of_mul_eq_one h02
  have h10 : k.1 1 0 = 0 := by
    exact (mul_eq_zero.mp (show k.1 1 0 * conj (k.1 2 2) = 0 by simpa using h 1 2)).resolve_right hm
  have h20 : k.1 2 0 = 0 := by
    exact (mul_eq_zero.mp (show k.1 2 0 * conj (k.1 2 2) = 0 by simpa using h 2 2)).resolve_right hm
  have h02' : k.1 0 2 = 0 := by simpa [hn] using h 0 0
  have h12 : k.1 1 2 = 0 := by simpa [hn] using h 0 1
  have u : k.1ᴴ * k.1 = 1 := congrArg Prod.fst hk.1
  have c (i : Fin 3) : ∑ r, conj (k.1 r i) * k.1 r 1 = (1 : M3) i 1 :=
    congrFun (congrFun u i) 1
  have h01 : k.1 0 1 = 0 := by simpa [Fin.sum_univ_succ,h10,h20,hn] using c 0
  have h21 : k.1 2 1 = 0 := by
    have hm' : k.1 2 2 ≠ 0 := by simpa using hm
    simpa [Fin.sum_univ_succ,h02',h12,hm'] using c 2
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [h10,h20,h02',h12,h01,h21]

theorem diagonal_two {k : L} (hk : Uni k) (hp : pr k = pr 1) :
    k.2 = diagonal (fun i => k.2 i i) := by
  have h (i : Fin 2) : k.2 i 0 = (1 : M2) i 0 := congrFun (congrArg Prod.snd hp) i
  have h00 : k.2 0 0 = 1 := by simpa using h 0
  have h10 : k.2 1 0 = 0 := by simpa using h 1
  have u : k.2ᴴ * k.2 = 1 := congrArg Prod.snd hk.1
  have c : ∑ r, conj (k.2 r 0) * k.2 r 1 = (1 : M2) 0 1 :=
    congrFun (congrFun u 0) 1
  have h01 : k.2 0 1 = 0 := by simpa [Fin.sum_univ_succ,h10,h00] using c
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [h10,h01]

section
variable {n : ℕ} {k : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ}

theorem unit_entries (hu : kᴴ * k = 1) (hd : k = diagonal d) (i : Fin n) :
    conj (d i) * d i = 1 := by
  rw [hd, diagonal_conjTranspose, diagonal_mul_diagonal] at hu
  simpa [← starRingEnd_apply] using congrFun (congrFun hu i) i

theorem entry (hd : k = diagonal d) (a : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (k * a * star k) i j = d i * a i j * conj (d j) := by
  rw [hd, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  rfl

theorem fixed_entry (hu : kᴴ * k = 1) (hd : k = diagonal d)
    (a : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : (k * a * star k) i i = a i i := by
  rw [entry hd]
  calc
    _ = conj (d i) * d i * a i i := by ring
    _ = _ := by rw [unit_entries hu hd, one_mul]

theorem fixed_pair (hu : kᴴ * k = 1) (hd : k = diagonal d)
    (a b : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    conj ((k * a * star k) i j) * (k * b * star k) i j = conj (a i j) * b i j := by
  rw [entry hd, entry hd, map_mul, map_mul, starRingEnd_self_apply]
  calc
    _ = (conj (d i) * d i) * (conj (d j) * d j) * (conj (a i j) * b i j) := by ring
    _ = _ := by rw [unit_entries hu hd, unit_entries hu hd, one_mul, one_mul]

end
end Stabilizer

open Stabilizer in
theorem isotropy {k : L} (hk : Uni k) (hp : pr k = pr 1) (a b : L) :
    metric (πL (k * a * star k)) (πL (k * b * star k)) = metric (πL a) (πL b) := by
  have h₃ := diagonal_three hk hp
  have h₂ := diagonal_two hk hp
  have u₃ : k.1ᴴ * k.1 = 1 := congrArg Prod.fst hk.1
  have u₂ : k.2ᴴ * k.2 = 1 := congrArg Prod.snd hk.1
  simp only [metric_apply, pair5, pair3, pair1, πL_apply, π₀, eval5_0, eval5_1, eval5_2,
    eval5_3, eval5_4, Prod.fst_mul, Prod.snd_mul, Prod.fst_star, Prod.snd_star,
    fixed_entry u₃ h₃, fixed_entry u₂ h₂, mul_assoc (2 : ℂ),
    fixed_pair u₃ h₃, fixed_pair u₂ h₂]

end Bismut
end

/-! ## Differentiating coordinates at the identity of the group -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator Real
open Complex Matrix

def elt3 (i j : Fin 3) : L →L[ℝ] ℂ := rlin (fun a : L => a.1 i j) (by intro c x y; rfl)
def elt2 (i j : Fin 2) : L →L[ℝ] ℂ := rlin (fun a : L => a.2 i j) (by intro c x y; rfl)
def elt5 (i : Fin 5) : V →L[ℝ] ℂ := rlin (fun a : V => a i) (by intro c x y; rfl)

theorem real_log_deriv {f : ℝ → ℂ} {a : ℂ} (h : HasDerivAt f a 0) (e : f 0 = 1) :
    HasDerivAt (fun t => log (f t)) a 0 := by
  have t := (Complex.hasDerivAt_log (z := 1) one_mem_slitPlane).hasFDerivAt.restrictScalars ℝ
  simpa [Function.comp_def] using t.comp_hasDerivAt_of_eq (0:ℝ) h e.symm

def sigma (x : V) : V := ![x 0,x 1,-x 2,x 3,x 4]

theorem sigma_inj : Function.Injective sigma := by
  have e (x : V) : sigma (sigma x) = x := by funext i; fin_cases i <;> simp [sigma]
  exact Function.LeftInverse.injective e

theorem sigma_J (x : V) : sigma (J x) = J (sigma x) := by
  funext i
  fin_cases i <;> simp [sigma,J]

theorem read_identity_line {g : ℝ → L} {a : L} (hg : HasDerivAt g a 0)
    (e : g 0 = 1) (ha : skewL a) (i : Fin 5) :
    HasDerivAt (fun t => read (pr (g t)) i) (sigma (πL a) i) 0 := by
  have p (j k : Fin 3) :
      HasDerivAt (fun t => (pr (g t)).1 j k)
        (a.1 j 0 * (1:M3) 2 k + (1:M3) j 0 * -a.1 2 k) 0 := by
    have d : HasDerivAt (fun t => (g t).1 j 0) (a.1 j 0) 0 :=
      (elt3 j 0).hasFDerivAt.comp_hasDerivAt 0 hg
    have b : HasDerivAt (fun t => (g t).1 k 2) (a.1 k 2) 0 :=
      (elt3 k 2).hasFDerivAt.comp_hasDerivAt 0 hg
    have q : HasDerivAt (fun t => conj ((g t).1 k 2)) (conj (a.1 k 2)) 0 :=
      (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 b
    have h := d.mul q
    have v : conj ((1 : M3) k 2) = (1:M3) 2 k := by simp [one_apply,eq_comm]
    rw [e, Prod.fst_one, ha.three 2 k, v] at h
    exact h
  have q (j : Fin 2) : HasDerivAt (fun t => (pr (g t)).2 j) (a.2 j 0) 0 :=
    (elt2 j 0).hasFDerivAt.comp_hasDerivAt 0 hg
  have hp : (pr (g 0)).1 0 2 = 1 := by simp [e,pr,vecMulVec_apply,col,row]
  have hq : (pr (g 0)).2 0 = 1 := by simp [e,pr,first]
  have dp (j k : Fin 3) := (p j k).div (p 0 2) (by rw [hp]; exact one_ne_zero)
  fin_cases i
  · simpa [read, sigma, πL_apply, π₀, e, pr,vecMulVec_apply,col,row] using! dp 1 2
  · simpa [read, sigma, πL_apply, π₀, e, pr,vecMulVec_apply,col,row] using! dp 2 2
  · simpa [read, sigma, πL_apply, π₀, e, pr,vecMulVec_apply,col,row] using! dp 0 1
  · simpa [read, sigma, πL_apply, π₀, e, pr,first] using!
      (q 1).div (q 0) (by rw [hq]; exact one_ne_zero)
  · simpa [read,sigma,πL_apply,π₀,sub_eq_add_neg] using!
      (real_log_deriv (p 0 2) hp).add ((real_log_deriv (q 0) hq).const_mul I)

theorem read_identity {g : V → L} {z : V} {f : V → V}
    (dg : DifferentiableAt ℝ g z) (e : g z = 1)
    (df : DifferentiableAt ℂ f z)
    (h : f =ᶠ[𝓝 z] fun t => read (pr (g t))) (p : V) (ha : skewL (D g z p)) :
    fderiv ℂ f z p = sigma (πL (D g z p)) := by
  have d := directional_real (df.restrictScalars ℝ) p
  rw [df.fderiv_restrictScalars ℝ] at d
  have e' : g (z + (0:ℝ) • p) = 1 := by simpa using e
  have c : Tendsto (fun t : ℝ => z + t • p) (𝓝 0) (𝓝 z) := by
    simpa using (show ContinuousAt (fun t : ℝ => z + t • p) 0 by fun_prop).tendsto
  funext i
  have hf : HasDerivAt (fun t : ℝ => f (z + t • p) i) (fderiv ℂ f z p i) 0 :=
    (elt5 i).hasFDerivAt.comp_hasDerivAt 0 d
  apply hf.unique
  apply (read_identity_line (directional_real dg p) e' ha i).congr_of_eventuallyEq
  filter_upwards [c.eventually h] with t ht using congrFun ht i

end Bismut
end

/-! ## Centering the chart proves complex linearity of the coframe -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator Real
open Complex Matrix

theorem recovers {k : L} (hk : Uni k) {z : V} (h : Valid (act k (normal z))) :
    normal (coord k z) = act k (normal z) := by
  let p := operate k hk (fromV z)
  have e : forget p = act k (normal z) := by unfold p; rw [forget_operate, forget_V]
  have d := (gauge_read p (by rw [e]; exact h)).2
  rw [e] at d
  exact d

theorem near_valid {k : L} {z : V} (h : Valid (act k (normal z))) :
    ∀ᶠ y in 𝓝 z, Valid (act k (normal y)) :=
  ((continuous_act k).comp continuous_normal).continuousAt (open_valid.mem_nhds h)

theorem at_mov (z : V) : act (star (moving z)) (normal z) = pr 1 := by
  rw [← moving_pr, act_pr, (moving_uni z).1]

theorem valid_mov (z : V) : Valid (act (star (moving z)) (normal z)) := by
  rw [at_mov]
  exact pole_valid

theorem diff_coord {k : L} {z : V} (h : Valid (act k (normal z))) :
    DifferentiableAt ℂ (coord k) z := (holo_coord h).differentiableAt (by simp)

theorem d_mov (z p : V) :
    fderiv ℂ (coord (star (moving z))) z p = sigma (pulled πL moving z p) := by
  let g := fun y => star (moving z) * moving y
  have d := dF (z := z) smooth_moving.contDiffAt
  have dg : DifferentiableAt ℝ g z := (d_const _).mul d
  have e : D g z p = mc moving z p := by
    unfold g
    rw [d_mul (d_const _) d, mc_apply]; simp [D]
  have aux : coord (star (moving z)) =ᶠ[𝓝 z] fun t => read (pr (g t)) := by
    apply Eventually.of_forall
    intro t
    rw [coord, ← moving_pr, act_pr]
  have sk : skewL (D g z p) := by rw [e]; exact skew_mc smooth_moving moving_uni z p
  rw [read_identity dg (moving_uni z).1 (diff_coord (valid_mov z)) aux p sk, e]
  rfl

theorem model_J (z u : V) :
    pulled πL moving z (J u) = J (pulled πL moving z u) := by
  apply sigma_inj
  rw [sigma_J, ← d_mov, ← d_mov, J, J, map_smul]

end Bismut
end

/-! ## Changing logarithm branches near an arbitrary point -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator Real
open Complex Matrix

theorem read_diff {f : V → Ambient} {z : V} (h : Valid (f z))
    (p : ∀ i j, ContDiffAt ℝ ∞ (fun x => (f x).1 i j) z)
    (q : ∀ i, ContDiffAt ℝ ∞ (fun x => (f x).2 i) z) :
    DifferentiableAt ℝ (fun x => read (f x)) z := by
  have h₁ := slitPlane_ne_zero h.1
  have h₂ := slitPlane_ne_zero h.2
  have dv {f g : V → ℂ} (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (hn : g z ≠ 0) :
      DifferentiableAt ℝ (fun x => f x / g x) z := by
    simp only [div_eq_mul_inv]
    exact (dF hf).mul (((hasDerivAt_inv hn).differentiableAt.restrictScalars ℝ).comp z (dF hg))
  rw [differentiableAt_pi]
  intro i
  fin_cases i <;> simp only [read] <;> first
  | exact dv (p 1 2) (p 0 2) h₁
  | exact dv (p 2 2) (p 0 2) h₁
  | exact dv (p 0 1) (p 0 2) h₁
  | exact dv (q 1) (q 0) h₂
  | exact (((Complex.hasDerivAt_log h.1).differentiableAt.restrictScalars ℝ).comp z (dF (p 0 2))).add
      ((d_const I).mul (((Complex.hasDerivAt_log h.2).differentiableAt.restrictScalars ℝ).comp z (dF (q 0))))

def undo (z t : V) : V :=
  read (shift (-aExp z) (-bExp z) (act (moving z) (normal t))) + vert (z 4)

theorem undo_diff {z t : V} (h : act (moving z) (normal t) = normal z) :
    DifferentiableAt ℝ (undo z) t := by
  have hv : Valid (shift (-aExp z) (-bExp z) (act (moving z) (normal t))) := by
    rw [h]
    simp [Valid, shift, Matrix.smul_apply, normal_a, normal_b, exp_neg, exp_ne_zero]
  have hl (i : Fin 3) := (smooth_line i).contDiffAt (x := t)
  have hc (i : Fin 3) := (smooth_cov i).contDiffAt (x := t)
  have hw (i : Fin 2) := (smooth_aux i).contDiffAt (x := t)
  have ha := smooth_a.contDiffAt (x := t)
  have hb := smooth_b.contDiffAt (x := t)
  refine DifferentiableAt.add (read_diff
    (f := fun x => shift (-aExp z) (-bExp z) (act (moving z) (normal x))) hv ?_ ?_) (d_const _)
  · intro i j
    simp only [act,normal,shift,Matrix.mul_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
    fun_prop (disch := first | apply hl | apply hc | exact ha)
  · intro i
    simp only [act,normal,shift,mulVec,dotProduct,Pi.smul_apply,smul_eq_mul]
    fun_prop (disch := first | apply hw | exact hb)

theorem strip_near {f : V → ℂ} (h : Continuous f) (z : V) :
    ∀ᶠ y in 𝓝 z, strip (-f z + f y) := by
  have h₀ : strip (-f z + f z) := by simp [strip,Real.pi_pos]
  exact (continuous_const.add h).continuousAt (open_strip.mem_nhds h₀)

theorem read_near (z : V) :
    ∀ᶠ y in 𝓝 z, read (shift (-aExp z) (-bExp z) (normal y)) + vert (z 4) = y := by
  filter_upwards [strip_near smooth_a.continuous z, strip_near smooth_b.continuous z] with y ha hb
  have a : (shift (-aExp z) (-bExp z) (normal y)).1 0 2 = exp (-aExp z + aExp y) := by
    simp [shift,normal_a,exp_add]
  have b : (shift (-aExp z) (-bExp z) (normal y)).2 0 = exp (-bExp z + bExp y) := by
    simp [shift,normal_b,exp_add]
  have e : -aExp z + aExp y + I * (-bExp z + bExp y) + z 4 = y 4 := by
    simp only [aExp,bExp, mul_add, mul_neg, ← mul_assoc, I_mul_I]; ring
  rw [read,a,b,log_exp ha.1 ha.2.le,log_exp hb.1 hb.2.le]
  funext i
  fin_cases i <;> simp [shift, normal, line, cov, aux, vert, exp_ne_zero, e, exp_add, ← mul_assoc]

end Bismut
end

/-! ## Invertibility of the coframe and the concrete connection -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator Real
open Complex Matrix

theorem undo_eventually (z : V) :
    undo z ∘ coord (star (moving z)) =ᶠ[𝓝 z] id := by
  filter_upwards [near_valid (valid_mov z), read_near z] with y hv hy
  rw [Function.comp_apply, undo, recovers (moving_uni z).adj hv, act_mul,
    (moving_uni z).2, act_one]
  exact hy

theorem model_inj (z : V) : Function.Injective (pulled πL moving z) := by
  have eq : act (moving z) (normal (coord (star (moving z)) z)) = normal z := by
    rw [recovers (moving_uni z).adj (valid_mov z), act_mul, (moving_uni z).2, act_one]
  have h := (undo_eventually z).fderiv_eq (𝕜 := ℝ)
  have d := diff_coord (valid_mov z)
  rw [fderiv_comp _ (undo_diff eq) (d.restrictScalars ℝ), d.fderiv_restrictScalars ℝ,
      fderiv_id] at h
  have left (p : V) : D (undo z) (coord (star (moving z)) z) (sigma (pulled πL moving z p)) = p := by
    rw [← d_mov]
    exact DFunLike.congr_fun h p
  intro u v e
  exact (left u).symm.trans (by rw [e, left])

theorem model_inv (z : V) : (pulled πL moving z).IsInvertible := by
  have hi := model_inj z
  have hs : Function.Surjective (pulled πL moving z) :=
    (LinearMap.injective_iff_surjective (f := (pulled πL moving z).toLinearMap)).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective (pulled πL moving z)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs), rfl⟩

def modelF : Frame := frame moving smooth_moving moving_uni model_inv model_J

end Bismut
end

/-! ## Change of frame under a group motion -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator Real
open Complex Matrix

theorem pr_right {h : L} (hh : Uni h) (e : pr h = pr 1) (k : L) :
    pr (k * star h) = pr k := by
  have inv : pr (star h) = pr 1 := by
    calc
      _ = act (star h) (pr 1) := by rw [act_pr, mul_one]
      _ = act (star h) (pr h) := by rw [e]
      _ = pr 1 := by rw [act_pr, hh.1]
  rw [← act_pr, inv, act_pr, mul_one]

def transport (k : L) (z : V) := star (moving (coord k z)) * k * moving z

theorem unit_transport {k : L} (hk : Uni k) (z : V) : Uni (transport k z) :=
  ((moving_uni _).adj.mul hk).mul (moving_uni z)

theorem base_transport {k : L} (hk : Uni k) {z : V} (hv : Valid (act k (normal z))) :
    pr (transport k z) = pr 1 := by
  rw [transport, ← act_pr, moving_pr, ← act_mul, ← recovers hk hv, at_mov]

theorem d_right (a b : L) (z p : V) :
    D (fun y => a * moving y * b) z p = a * moving z * mc moving z p * b := by
  have d := dF (z := z) smooth_moving.contDiffAt
  have d' : DifferentiableAt ℝ (fun y => a * moving y) z := (d_const _).mul d
  rw [d_mul d' (d_const b), d_mul (d_const a) d, mul_assoc a (moving z) (mc moving z p), mc_inv moving_uni]
  simp [D]

theorem skew_transport (a : L) (z p : V) : skewL (a * mc moving z p * star a) := by
  have e : star (a * mc moving z p * star a) = -(a * mc moving z p * star a) := by
    rw [star_mul, star_mul, star_star, mc_skew smooth_moving moving_uni, neg_mul,
      mul_neg, mul_assoc]
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem covariant {k : L} (hk : Uni k) {z : V} (hv : Valid (act k (normal z))) (p : V) :
    pulled πL moving (coord k z) (fderiv ℂ (coord k) z p) =
      πL (transport k z * mc moving z p * star (transport k z)) := by
  let t := coord k z
  let a := star (moving t) * k
  let h := transport k z
  have hh : Uni h := unit_transport hk z
  have he : pr h = pr 1 := base_transport hk hv
  let g := fun y => a * moving y * star h
  have d := dF (z := z) smooth_moving.contDiffAt
  have dg : DifferentiableAt ℝ g z := ((d_const _).mul d).mul (d_const _)
  have eg : g z = 1 := hh.2
  have ep : D g z p = h * mc moving z p * star h := d_right a (star h) z p
  have sk : skewL (D g z p) := by rw [ep]; exact skew_transport h z p
  have da := diff_coord (valid_mov (coord k z))
  have db := diff_coord hv
  have H : coord (star (moving t)) ∘ coord k =ᶠ[𝓝 z] fun y => read (pr (g y)) := by
    filter_upwards [near_valid hv] with y hy
    change read (act _ (normal (coord k y))) = read (pr (a * moving y * star h))
    rw [recovers hk hy, act_mul, pr_right hh he, ← act_pr, moving_pr]
  have E := read_identity dg eg (da.comp z db) H p sk
  rw [fderiv_comp _ da db, ContinuousLinearMap.comp_apply, d_mov, ep] at E
  exact sigma_inj E

end Bismut
end

/-! ## The complex manifold and homogeneous metric -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut
open scoped Matrix Matrix.Norms.Operator

universe u v

/-- Two arbitrary universes occur in the conjecture, for the base and its cover.
We realize both copies of the example by lifts of the same topological space. -/
abbrev Model := ULift.{u} Obj

def uPatch (a : Model.{u}) : OpenPartialHomeomorph Model.{u} V where
  toFun x := patch a.down x.down
  invFun z := ⟨(patch a.down).symm z⟩
  source := {x | x.down ∈ (patch a.down).source}
  target := (patch a.down).target
  map_source' _ hx := (patch a.down).map_source hx
  map_target' _ hz := (patch a.down).map_target hz
  left_inv' _ hx := congrArg ULift.up ((patch a.down).left_inv hx)
  right_inv' _ hz := (patch a.down).right_inv hz
  open_source := (patch a.down).open_source.preimage Homeomorph.ulift.continuous
  open_target := (patch a.down).open_target
  continuousOn_toFun :=
    (patch a.down).continuousOn.comp Homeomorph.ulift.continuous.continuousOn (fun _ hx => hx)
  continuousOn_invFun :=
    Homeomorph.ulift.symm.continuous.comp_continuousOn (patch a.down).continuousOn_symm

local instance modelCharts : ChartedSpace V Model.{u} where
  atlas := range uPatch
  chartAt := uPatch
  mem_chart_source x := charts.mem_chart_source x.down
  chart_mem_atlas := fun x => mem_range_self x

def uMotion (k : L) (hk : Uni k) : Model.{u} ≃ Model.{v} :=
  Homeomorph.ulift.toEquiv.trans ((motion k hk).trans Homeomorph.ulift.symm.toEquiv)

theorem uMotion_cont (k : L) (hk : Uni k) : Continuous (uMotion.{u,v} k hk) :=
  Homeomorph.ulift.symm.continuous.comp ((operate_cont hk).comp Homeomorph.ulift.continuous)

/- In coordinates, both transitions and group motions use the same
holomorphic map. Only the unitary matrix in the formula changes. -/
namespace Atlas

def block (a : Model.{u}) (b : Model.{v}) (k : L) : L := star (rep b.down) * k * rep a.down

theorem block_unit (a : Model.{u}) (b : Model.{v}) {k : L} (hk : Uni k) : Uni (block a b k) :=
  ((rep_unit b.down).adj.mul hk).mul (rep_unit a.down)

variable {f : Model.{u} → Model.{v}} {k : L}

theorem local_eq (hf : ∀ p, forget (f p).down = act k (forget p.down)) (a : Model.{u}) (b : Model.{v}) :
    localMap (n := 5) (k := 5) a b f = coord (block a b k) := by
  funext z
  change read (act _ (forget (f ⟨operate (rep a.down) (rep_unit a.down) (fromV z)⟩).down)) = _
  simp only [hf, forget_operate, forget_V, act_mul, ← mul_assoc]
  rfl

theorem local_at {x a : Model.{u}} (ha : x ∈ (uPatch a).source) (b : Model.{v}) (g : Model.{u} → Model.{v}) :
    localMap (n := 5) (k := 5) a b g (uPatch a x) = uPatch b (g x) := by
  change uPatch b (g ((uPatch a).symm (uPatch a x))) = _
  rw [(uPatch a).left_inv ha]

theorem local_valid (hf : ∀ p, forget (f p).down = act k (forget p.down)) {a : Model.{u}} {b : Model.{v}} {z : V}
    (h : f ((uPatch a).symm z) ∈ (uPatch b).source) :
    Valid (act (block a b k) (normal z)) := by
  change Valid (act (star (rep b.down)) (forget (f ⟨operate (rep a.down) (rep_unit a.down) (fromV z)⟩).down)) at h
  simp only [hf, forget_operate, forget_V, act_mul, ← mul_assoc] at h
  exact h

theorem at_point (hf : ∀ p, forget (f p).down = act k (forget p.down)) {a x : Model.{u}} {b : Model.{v}}
    (ha : x ∈ (uPatch a).source) (hb : f x ∈ (uPatch b).source) :
    Valid (act (block a b k) (normal (uPatch a x))) := by
  apply local_valid hf
  rwa [(uPatch a).left_inv ha]

theorem trivial_act (p : Model.{u}) : forget (id p).down = act 1 (forget p.down) := (act_one _).symm

end Atlas

open Atlas

theorem manifold : IsManifold (ComplexModel 5) ω Model.{u} := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ range uPatch at he
  change e' ∈ range uPatch at he'
  obtain ⟨a,rfl⟩ := he
  obtain ⟨b,rfl⟩ := he'
  intro z hz
  have h : (uPatch a).symm z ∈ (uPatch b).source := hz.1.2
  have hv := local_valid trivial_act (a := a) (b := b) (z := z) h
  have hd := holo_coord hv
  rw [← local_eq trivial_act] at hd
  exact hd.contDiffWithinAt

local instance modelManifold : IsManifold (ComplexModel 5) ω Model.{u} := manifold

def data (s : Frame) : MetricData 5 Model.{u} := fun _ => s.g

def UnitInv (s : Frame) : Prop :=
  ∀ {k : L} {z : V}, Uni k → Valid (act k (normal z)) → ∀ u v : V,
    s.g z u v = s.g (coord k z) (fderiv ℂ (coord k) z u) (fderiv ℂ (coord k) z v)

theorem data_hermitian (s : Frame) (h : UnitInv s) : IsHermitianMetric (data.{u} s) := by
  refine ⟨fun _ => ⟨s.smooth_g.contDiffOn, fun z _ => s.herm z⟩, ?_⟩
  intro a b x ha hb u v
  have hv := at_point trivial_act (a := a) (b := b) (x := x) ha hb
  have hd := (holo_coord hv).differentiableAt (by simp)
  have he := h (block_unit a b Uni.one) hv u v
  rw [← local_eq trivial_act] at hd he
  rw [local_at (a := a) (x := x) ha] at he
  change s.g (uPatch a x) u v = s.g (uPatch b x)
    (fderiv ℝ (localMap (n := 5) (k := 5) a b id) (uPatch a x) u)
    (fderiv ℝ (localMap (n := 5) (k := 5) a b id) (uPatch a x) v)
  rw [hd.fderiv_restrictScalars ℝ]
  exact he

theorem motion_mdiff (k : L) (hk : Uni k) :
    MDifferentiable (ComplexModel 5) (ComplexModel 5) (uMotion.{u,v} k hk) := by
  intro x
  have hf : ∀ p, forget (uMotion.{u,v} k hk p).down = act k (forget p.down) := fun p => forget_operate (hk := hk) p.down
  apply localMap_mdiff (f := uMotion.{u,v} k hk) (uMotion_cont k hk).continuousAt
  have hv := at_point hf (a := x) (b := uMotion.{u,v} k hk x) (x := x)
    (mem_chart_source V x) (mem_chart_source V _)
  rw [local_eq hf]
  exact (holo_coord hv).differentiableAt (by simp)

theorem motion_isometry (s : Frame) (h : UnitInv s) (k : L) (hk : Uni k) :
    IsHolomorphicLocalIsometry (uMotion.{u,v} k hk) (data s) (data s) := by
  refine ⟨motion_mdiff.{u,v} k hk, ?_⟩
  intro x p q
  have hf : ∀ y, forget (uMotion.{u,v} k hk y).down = act k (forget y.down) := fun p => forget_operate (hk := hk) p.down
  have hv := at_point hf (a := x) (b := uMotion.{u,v} k hk x) (x := x)
    (mem_chart_source V x) (mem_chart_source V _)
  have he := h (block_unit x _ hk) hv p q
  rw [← local_eq hf, local_at (a := x) (x := x) (mem_chart_source V x)] at he
  rw [mf_at (motion_mdiff.{u,v} k hk x)]
  exact he

theorem data_homogeneous (s : Frame) (h : UnitInv s) : IsHomogeneous (data.{u} s) := by
  intro x y
  obtain ⟨k,hk,hxy⟩ := motion_transitive x.down y.down
  exact ⟨uMotion.{u,u} k hk, congrArg ULift.up hxy, motion_isometry s h k hk,
    motion_mdiff.{u,u} (star k) hk.adj⟩

end Bismut
end

/-! ## The simply connected compact counterexample -/

noncomputable section

open OMA.S_arxiv_2310_14002 Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Bismut

open scoped Matrix Matrix.Norms.Operator Real
open Complex Matrix

theorem invariant_model : UnitInv modelF := by
  intro k z hk hv u v
  change metric (πL (mc moving z u)) (πL (mc moving z v)) =
    metric (pulled πL moving (coord k z) (fderiv ℂ (coord k) z u))
      (pulled πL moving (coord k z) (fderiv ℂ (coord k) z v))
  rw [covariant hk hv, covariant hk hv, isotropy (unit_transport hk z) (base_transport hk hv)]

end Bismut

open Bismut
universe u v w

local instance : ChartedSpace V Model.{u} := modelCharts
local instance : IsManifold (ComplexModel 5) ω Model.{u} := modelManifold
local instance : CompactSpace Obj := model_compact
local instance : SecondCountableTopology Model.{u} :=
  ChartedSpace.secondCountable_of_sigmaCompact (H := V) (M := Model.{u})
local instance : SimplyConnectedSpace Model.{u} := by
  apply (Homeomorph.ulift.toHomotopyEquiv.simplyConnectedSpace_iff).mpr
  exact model_simple

namespace Bismut

theorem cover_move : IsCoveringMap (uMotion.{u,v} 1 Uni.one) := by
  let e : Model.{u} ≃ₜ Model.{v} :=
    { toEquiv := uMotion 1 Uni.one
      continuous_toFun := uMotion_cont 1 Uni.one
      continuous_invFun := uMotion_cont (star 1) Uni.one.adj }
  exact isLocalHomeomorph_iff_isCoveringMap.mp e.isLocalHomeomorph

theorem model_btp : IsBTP (data.{u} modelF) :=
  fun _ => ⟨modelF.Γ, modelF.bismut _, modelF.pt _⟩

theorem model_nk : ¬ HasKahlerFactor.{u,w} (data.{u} modelF) :=
  no_factor (data_hermitian modelF invariant_model) ⟨pole⟩
    (frame_no_kernel (g := moving) (h := smooth_moving) (un := moving_uni)
      (iv := model_inv) (j := model_J) _)

theorem model_not_bas : ¬ IsBAS (data.{u} modelF) := by
  intro hc
  let a : Model.{u} := ⟨pole⟩
  obtain ⟨Γ,hΓ,_,hr⟩ := hc a
  have hn : (ch 5 a).target.Nonempty := ⟨ch 5 a a, mem_chart_target _ _⟩
  exact frame_nonpar (g := moving) (h := smooth_moving) (un := moving_uni)
    (iv := model_inv) (j := model_J) hn
    (modelF.parallel_of_other (ch 5 a).open_target hΓ hr)

end Bismut

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2310_14002.main) := by
  intro conjecture
  exact model_not_bas (conjecture 5 Model (data modelF)
    (data_hermitian _ invariant_model) model_btp Model (data modelF) (uMotion 1 Uni.one)
    (data_hermitian _ invariant_model) cover_move (Equiv.surjective _)
    (motion_isometry _ invariant_model 1 Uni.one) (data_homogeneous _ invariant_model) model_nk
    (.inl (fun _ => inferInstance)))

end
