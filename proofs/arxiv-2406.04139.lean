import OMAStatements.S_arxiv_2406_04139
import Mathlib.Analysis.Complex.Liouville
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.Covering.Quotient
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.T5
import Mathlib.Topology.Subpath
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Tactic.Abel

-- Problem: Weakly semiample cotangent bundles and infinite fundamental group
-- Credit: @tangodelta217

/-!
# An elliptic threefold over a perturbed diagonal surface

We disprove the proposed implication in complex dimension three. The base is a compact
simply connected complete intersection with explicit quartic symmetric differentials.
A map to a Fermat quartic supplies a holomorphic principal bundle with fiber C/Z[i].
Two tori in the base kill two independent fiber periods, up to finite index.
The connection detects vertical vectors. Every system of pluricanonical ratios
has a vertical kernel wherever it is defined.

The proof uses the problem statement on main. For the question see Esposito and Mistretta,
https://arxiv.org/abs/2406.04139, Conjecture 5.7 with the direction of the inequality
as in the abstract. For background on Fermat covers and quadrics see Darondeau and
Rousseau, https://epiga.episciences.org/13345/pdf. The analysis and topology of the
example are developed below, including the behavior on the branch divisors.
-/

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

/-- Horizontal coordinates in a local trivialization. -/
def hor (z : Coordinates 3) : Coordinates 2 := fun i => z i.castSucc

lemma hor_diff : Differentiable ℂ hor := by
  apply differentiable_pi.mpr
  intro i
  exact differentiable_apply _

/-- Compatibility of adapted local product charts. -/
def Adapted (π : X → Y) : Prop :=
  (∀ a x, x ∈ (chartAt (Coordinates 3) a).source →
    π x ∈ (chartAt (Coordinates 2) (π a)).source ∧
    hor (chartAt (Coordinates 3) a x) = chartAt (Coordinates 2) (π a) (π x)) ∧
  ∀ a b x, x ∈ (chartAt (Coordinates 3) a).source →
    x ∈ (chartAt (Coordinates 3) b).source →
    ∀ z, hor (transitionDerivative (n := 3) a b x z) =
      transitionDerivative (n := 2) (π a) (π b) (π x) (hor z)

def pull (π : X → Y) (P : Y → Coordinates 2 → MvPolynomial (Fin 2) ℂ)
    (a : X) (z : Coordinates 3) : MvPolynomial (Fin 3) ℂ :=
  rename Fin.castSucc (P (π a) (hor z))

lemma hor_target (π : X → Y) (hπ : Adapted π) (a : X) :
    MapsTo hor (chartAt (Coordinates 3) a).target (chartAt (Coordinates 2) (π a)).target := by
  intro z hz
  obtain ⟨hs, he⟩ := hπ.1 a _ ((chartAt (Coordinates 3) a).map_target hz)
  rw [(chartAt (Coordinates 3) a).right_inv hz] at he
  rw [he]
  exact (chartAt (Coordinates 2) (π a)).map_source hs

omit [TopologicalSpace X] [ChartedSpace (Coordinates 3) X] [TopologicalSpace Y]
    [ChartedSpace (Coordinates 2) Y] in
lemma pull_eval (π : X → Y) (P : Y → Coordinates 2 → MvPolynomial (Fin 2) ℂ)
    (a : X) (z w : Coordinates 3) :
    eval w (pull π P a z) = eval (hor w) (P (π a) (hor z)) := by
  rw [pull, eval_rename]
  rfl

lemma pull_symm {π : X → Y} (hπ : Adapted π) {m : ℕ}
    {P : Y → Coordinates 2 → MvPolynomial (Fin 2) ℂ} (hP : IsSymmetricDifferential m P) :
    IsSymmetricDifferential m (pull π P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a z hz
    exact (hP.1 (π a) _ (hor_target π hπ a hz)).rename_isHomogeneous
  · intro a d
    by_cases h : ∃ e : Fin 2 →₀ ℕ, Finsupp.mapDomain Fin.castSucc e = d
    · obtain ⟨e, rfl⟩ := h
      simp only [pull, coeff_rename_mapDomain _ (Fin.castSucc_injective 2)]
      exact (hP.2.1 (π a) e).comp hor_diff.differentiableOn (hor_target π hπ a)
    · have he (z : Coordinates 3) : coeff d (pull π P a z) = 0 :=
        coeff_rename_eq_zero _ _ _ (fun e he => (h ⟨e, he⟩).elim)
      simp only [he]
      exact differentiableOn_const _
  · intro a b x hxa hxb w
    obtain ⟨ha, he⟩ := hπ.1 a x hxa
    obtain ⟨hb, hf⟩ := hπ.1 b x hxb
    rw [pull_eval, pull_eval, he, hf, hπ.2 a b x hxa hxb w]
    exact hP.2.2 _ _ _ ha hb (hor w)

lemma coeff_pow_diff {a : X} {P : X → Coordinates 3 → MvPolynomial (Fin 3) ℂ}
    (hP : IsSymmetricDifferential 1 P) (m : ℕ) (d : Fin 3 →₀ ℕ) :
    DifferentiableOn ℂ (fun z => coeff d ((P a z) ^ m))
      (chartAt (Coordinates 3) a).target := by
  induction m generalizing d with
  | zero =>
    simp only [pow_zero]
    exact differentiableOn_const _
  | succ m ih =>
    simp only [pow_succ, coeff_mul]
    exact DifferentiableOn.fun_sum (fun i _ => (ih i.1).mul (hP.2.1 a i.2))

lemma power_symm {P : X → Coordinates 3 → MvPolynomial (Fin 3) ℂ}
    (hP : IsSymmetricDifferential 1 P) (m : ℕ) :
    IsSymmetricDifferential m (fun a z => (P a z) ^ m) := by
  refine ⟨fun a z hz => ?_, fun _ d => coeff_pow_diff hP m d, ?_⟩
  · simpa only [one_mul] using (hP.1 a z hz).pow m
  · intro a b x ha hb v
    rw [map_pow, map_pow, hP.2.2 _ _ _ ha hb]

/-- A holomorphic one-form nonvanishing on vertical vectors. -/
def VerticalForm (X : Type u) [TopologicalSpace X] [ChartedSpace (Coordinates 3) X] : Prop :=
  ∃ η : X → Coordinates 3 → MvPolynomial (Fin 3) ℂ,
    IsSymmetricDifferential 1 η ∧
    ∀ a z, z ∈ (chartAt (Coordinates 3) a).target → ∀ v, v ≠ 0 → hor v = 0 →
      eval v (η a z) ≠ 0

lemma weak {π : X → Y} (hπ : Adapted π) (hY : HasWeaklySemiampleCotangent Y 2)
    (hη : VerticalForm X) : HasWeaklySemiampleCotangent X 3 := by
  obtain ⟨m, hm, h⟩ := hY
  refine ⟨m, hm, ?_⟩
  intro a z hz w hw
  by_cases hv : hor w = 0
  · obtain ⟨η, hη, hne⟩ := hη
    refine ⟨_, power_symm hη m, ?_⟩
    rw [map_pow]
    exact pow_ne_zero m (hne a z hz w hw hv)
  · obtain ⟨P, hp, hn⟩ := h (π a) (hor z) (hor_target π hπ a hz) (hor w) hv
    exact ⟨_, pull_symm hπ hp, by rw [pull_eval]; exact hn⟩

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

/-- A fixed vertical tangent direction in adapted coordinates. -/
def vert : Coordinates 3 := fun i => if i = 2 then 1 else 0

lemma vert_ne_zero : vert ≠ 0 := by
  intro h
  have := congrFun h 2
  simp [vert] at this

/-- On a principal elliptic bundle we center all charts over y with the
same base trivialization. Such charts differ by constants along a fixed
fiber. The local coordinates of the additive orbit are affine in t. -/
structure FiberCharts (π : X → Y) : Prop where
  cont : Continuous π
  center : ∀ b y, y ∈ (chartAt (Coordinates 3) b).source → π y = π b →
    LinearMap.det (transitionDerivative (n := 3) b y y).toLinearMap = 1
  flow : ∀ x : X, ∃ γ : ℂ → X, γ 0 = x ∧ (∀ t, π (γ t) = π x) ∧
    ∀ a t, γ t ∈ (chartAt (Coordinates 3) a).source →
      ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt (Coordinates 3) a).source ∧
        chartAt (Coordinates 3) a (γ s) =
          chartAt (Coordinates 3) a (γ t) + (s - t) • vert

def centered (F : X → Coordinates 3 → ℂ) (x : X) : ℂ :=
  F x (chartAt (Coordinates 3) x x)

variable {π : X → Y} {m : ℕ} {F : X → Coordinates 3 → ℂ}

omit [ChartedSpace (Coordinates 2) Y] in
lemma centered_eq (h : FiberCharts π) (hF : IsPluricanonical m F)
    {b y : X} (hy : y ∈ (chartAt (Coordinates 3) b).source) (he : π y = π b) :
    centered F y = F b (chartAt (Coordinates 3) b y) := by
  rw [hF.2 b y y hy (mem_chart_source _ _), h.center b y hy he, one_pow, mul_one]
  rfl

omit [ChartedSpace (Coordinates 2) Y] in
lemma centered_cont (h : FiberCharts π) (hF : IsPluricanonical m F) (y : Y) :
    ContinuousOn (centered F) {x | π x = y} := by
  intro b hb
  change π b = y at hb
  have hc : ContinuousAt (fun x => F b (chartAt (Coordinates 3) b x)) b :=
    ((hF.1 b).continuousOn.continuousAt
      ((chartAt (Coordinates 3) b).open_target.mem_nhds (mem_chart_target _ _))).comp
        ((chartAt (Coordinates 3) b).continuousAt (mem_chart_source _ _))
  apply hc.continuousWithinAt.congr_of_eventuallyEq _ rfl
  have hu := (chartAt (Coordinates 3) b).open_source.mem_nhds (mem_chart_source _ b)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hu, self_mem_nhdsWithin] with x hx hx'
  exact centered_eq h hF hx (Eq.trans hx' hb.symm)

omit [ChartedSpace (Coordinates 2) Y] in
/-- Restricting a pluricanonical section to a translate of the fiber
gives a bounded entire function on the universal cover ℂ. -/
lemma centered_const [CompactSpace X] [T2Space Y] (h : FiberCharts π)
    (hF : IsPluricanonical m F) (x : X) (γ : ℂ → X)
    (h0 : γ 0 = x) (hγ : ∀ t, π (γ t) = π x)
    (haff : ∀ a t, γ t ∈ (chartAt (Coordinates 3) a).source →
      ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt (Coordinates 3) a).source ∧
        chartAt (Coordinates 3) a (γ s) =
          chartAt (Coordinates 3) a (γ t) + (s - t) • vert)
    (t : ℂ) : centered F (γ t) = centered F x := by
  have hd : Differentiable ℂ (fun s => centered F (γ s)) := by
    intro u
    let l := fun s : ℂ => chartAt (Coordinates 3) (γ u) (γ u) + (s - u) • vert
    have hl : DifferentiableAt ℂ l u := by unfold l; fun_prop
    have hm : l u ∈ (chartAt (Coordinates 3) (γ u)).target := by
      simpa only [l, sub_self, zero_smul, add_zero] using mem_chart_target (Coordinates 3) (γ u)
    apply (((hF.1 (γ u)).differentiableAt
      ((chartAt (Coordinates 3) (γ u)).open_target.mem_nhds hm)).comp u hl).congr_of_eventuallyEq
    filter_upwards [haff (γ u) u (mem_chart_source _ _)] with s hs
    rw [centered_eq h hF hs.1 ((hγ s).trans (hγ u).symm), hs.2]
    rfl
  have hK : IsCompact {z | π z = π x} :=
    (isClosed_eq h.cont continuous_const).isCompact
  have hb : Bornology.IsBounded (range fun s => centered F (γ s)) := by
    refine (hK.image_of_continuousOn (centered_cont h hF (π x))).isBounded.subset ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨γ s, hγ s, rfl⟩
  simpa only [h0] using hd.apply_eq_apply_of_bounded hb t 0

variable {π : X → Y} {m : ℕ} {F G : X → Coordinates 3 → ℂ}

lemma ratio_eq (hF : IsPluricanonical m F) (hG : IsPluricanonical m G)
    {a y : X} (hy : y ∈ (chartAt (Coordinates 3) a).source)
    (hn : G a (chartAt (Coordinates 3) a y) ≠ 0) :
    F a (chartAt (Coordinates 3) a y) / G a (chartAt (Coordinates 3) a y) =
      centered F y / centered G y := by
  rw [hG.2 a y y hy (mem_chart_source _ _)] at hn
  rw [hF.2 a y y hy (mem_chart_source _ _), hG.2 a y y hy (mem_chart_source _ _),
    mul_div_mul_right _ _ (right_ne_zero_of_mul hn)]
  rfl

/-- A full-rank differential cannot kill the vertical direction. -/
lemma rank_drop (R : Coordinates 3 → Coordinates 3) (z : Coordinates 3)
    (hc : ∀ᶠ t : ℂ in 𝓝 0, R (z + t • vert) = R z) :
    ¬ Surjective (fderiv ℂ R z) := by
  intro hs
  have hi : Injective (fderiv ℂ R z) :=
    LinearMap.injective_iff_surjective (f := (fderiv ℂ R z).toLinearMap) |>.mpr hs
  apply vert_ne_zero
  apply hi
  rw [map_zero]
  by_cases hd : DifferentiableAt ℂ R z
  · have hl : HasDerivAt (fun t : ℂ => z + t • vert) vert 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const vert).const_add z
    have hr : HasFDerivAt R (fderiv ℂ R z) (z + (0 : ℂ) • vert) := by
      simpa using hd.hasFDerivAt
    have ht : HasDerivAt (fun t : ℂ => R (z + t • vert)) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (R z)).congr_of_eventuallyEq hc
    exact (hr.comp_hasDerivAt 0 hl).unique ht
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

omit [ChartedSpace (Coordinates 2) Y] in
lemma ratio_const [CompactSpace X] [T2Space Y] (h : FiberCharts π)
    (hF : IsPluricanonical m F) (hG : IsPluricanonical m G)
    (a : X) (z : Coordinates 3) (hz : z ∈ (chartAt (Coordinates 3) a).target)
    (hn : G a z ≠ 0) :
    ∀ᶠ t : ℂ in 𝓝 0, F a (z + t • vert) / G a (z + t • vert) = F a z / G a z := by
  let x := (chartAt (Coordinates 3) a).symm z
  have hx : x ∈ (chartAt (Coordinates 3) a).source := (chartAt (Coordinates 3) a).map_target hz
  have he : chartAt (Coordinates 3) a x = z := (chartAt (Coordinates 3) a).right_inv hz
  obtain ⟨γ, h0, hγ, haff⟩ := h.flow x
  have hct : ContinuousAt (fun t : ℂ => G a (z + t • vert)) 0 := by
    have hl : ContinuousAt (fun t : ℂ => z + t • vert) 0 := by fun_prop
    have hu : ContinuousAt (G a) (z + (0 : ℂ) • vert) := by
      simp only [zero_smul, add_zero]
      exact (hG.1 a).continuousOn.continuousAt ((chartAt (Coordinates 3) a).open_target.mem_nhds hz)
    exact hu.comp (f := fun t : ℂ => z + t • vert) hl
  have hn' : G a (z + (0 : ℂ) • vert) ≠ 0 := by simpa using hn
  have hstart := ratio_eq hF hG hx (by rwa [he])
  rw [he] at hstart
  have hevent := haff a 0 (h0.symm ▸ hx)
  filter_upwards [hevent, hct.eventually_ne hn'] with t ht ht'
  have het := ht.2
  rw [sub_zero, h0, he] at het
  rw [hstart, ← het, ratio_eq hF hG ht.1 (by rwa [het]),
    centered_const h hF x γ h0 hγ haff, centered_const h hG x γ h0 hγ haff]

omit [ChartedSpace (Coordinates 2) Y] in
theorem not_general [CompactSpace X] [T2Space Y] (h : FiberCharts π) :
    ¬ IsOfGeneralType X 3 := by
  rintro ⟨m, G, F, _, hG, hF, a, z, hz, hn, hs⟩
  apply rank_drop _ z _ hs
  have hall := eventually_all.mpr (fun i => ratio_const h (hF i) hG a z hz hn)
  exact hall.mono (fun _ ht => funext ht)

/-- The remaining geometric input consists of constructing the indicated
bundle. This is a sufficient condition for a counterexample. -/
theorem disproof_of_bundle [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    [SimplyConnectedSpace X] [IsManifold (ComplexModel 3) ω X] [T2Space Y]
    (hπ : Adapted π) (hc : FiberCharts π) (hY : HasWeaklySemiampleCotangent Y 2)
    (hη : VerticalForm X) :
    ¬ (type_of% @OMA.S_arxiv_2406_04139.main.{u}) := by
  intro h
  obtain ⟨x⟩ : Nonempty X := inferInstance
  exact Infinite.false (h 3 X (not_general hc) (weak hπ hY hη) x)

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

def horCLM : Coordinates 3 →L[ℂ] Coordinates 2 :=
  ContinuousLinearMap.pi (fun i : Fin 2 => ContinuousLinearMap.proj i.castSucc)

/-- The chart transition has the Fréchet derivative in the definition
of the problem. No differentiability outside the overlap is used. -/
lemma chart_deriv {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (ComplexModel n) ω M] (a b x : M)
    (ha : x ∈ (chartAt (Coordinates n) a).source)
    (hb : x ∈ (chartAt (Coordinates n) b).source) :
    HasFDerivAt (fun z => chartAt (Coordinates n) b ((chartAt (Coordinates n) a).symm z))
        (transitionDerivative (n := n) a b x) (chartAt (Coordinates n) a x) := by
  let I := ComplexModel n
  have ht : extChartAt I a x ∈ ((extChartAt I a).symm ≫ extChartAt I b).source := by
    refine ⟨(extChartAt I a).map_source (by simpa only [extChartAt_source] using ha), ?_⟩
    change (extChartAt I a).symm (extChartAt I a x) ∈ (extChartAt I b).source
    rw [(extChartAt I a).left_inv (x := x) (by simpa only [extChartAt_source] using ha)]
    simpa only [extChartAt_source] using hb
  have h := contDiffWithinAt_ext_coord_change (I := I) (n := ω) b a ht
  have hu : range ⇑I = univ := range_id
  rw [hu, contDiffWithinAt_univ] at h
  exact (h.differentiableAt (by simp)).hasFDerivAt

/-- It suffices that the projection is coordinate projection in the chosen charts. -/
def ProductCharts (π : X → Y) : Prop :=
  ∀ a x, x ∈ (chartAt (Coordinates 3) a).source →
    π x ∈ (chartAt (Coordinates 2) (π a)).source ∧
    hor (chartAt (Coordinates 3) a x) = chartAt (Coordinates 2) (π a) (π x)

variable {π : X → Y}

lemma ProductCharts.continuous (hp : ProductCharts π) : Continuous π := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : ContinuousAt (fun y => hor (chartAt (Coordinates 3) x y)) x :=
    hor_diff.continuous.continuousAt.comp
      ((chartAt (Coordinates 3) x).continuousAt (mem_chart_source _ x))
  have hi := (chartAt (Coordinates 2) (π x)).continuousAt_symm
    (mem_chart_target (Coordinates 2) (π x))
  rw [← (hp x x (mem_chart_source _ x)).2] at hi
  apply (hi.comp (f := fun y => hor (chartAt (Coordinates 3) x y)) hc).congr_of_eventuallyEq
  filter_upwards [(chartAt (Coordinates 3) x).open_source.mem_nhds (mem_chart_source _ _)]
    with y hy
  obtain ⟨hs, he⟩ := hp x y hy
  rw [Function.comp_apply, he, (chartAt (Coordinates 2) (π x)).left_inv hs]

lemma ProductCharts.adapted [IsManifold (ComplexModel 3) ω X] [IsManifold (ComplexModel 2) ω Y]
    (hp : ProductCharts π) : Adapted π := by
  refine ⟨hp, ?_⟩
  intro a b x ha hb v
  obtain ⟨hs, he⟩ := hp a x ha
  have hb' := (hp b x hb).1
  have hx := chart_deriv a b x ha hb
  have hy := chart_deriv (π a) (π b) (π x) hs hb'
  have he' : horCLM (chartAt (Coordinates 3) a x) = chartAt (Coordinates 2) (π a) (π x) := he
  rw [← he'] at hy
  have h1 := horCLM.hasFDerivAt.comp _ hx
  have h2 := hy.comp _ horCLM.hasFDerivAt
  have heq : horCLM ∘ (fun z => chartAt (Coordinates 3) b ((chartAt (Coordinates 3) a).symm z))
      =ᶠ[𝓝 (chartAt (Coordinates 3) a x)]
      (fun z => chartAt (Coordinates 2) (π b) ((chartAt (Coordinates 2) (π a)).symm z)) ∘ horCLM := by
    have hu := (chartAt (Coordinates 3) a).map_source ha
    have hb'' := (chartAt (Coordinates 3) b).open_source.mem_nhds hb
    have hinv := (chartAt (Coordinates 3) a).continuousAt_symm hu
    have hbnear : ∀ᶠ z in 𝓝 (chartAt (Coordinates 3) a x),
        (chartAt (Coordinates 3) a).symm z ∈ (chartAt (Coordinates 3) b).source := by
      exact hinv.preimage_mem_nhds (by rwa [(chartAt (Coordinates 3) a).left_inv ha])
    filter_upwards [(chartAt (Coordinates 3) a).open_target.mem_nhds hu, hbnear] with z hz hz'
    obtain ⟨ht, ht'⟩ := hp a _ ((chartAt (Coordinates 3) a).map_target hz)
    rw [(chartAt (Coordinates 3) a).right_inv hz] at ht'
    change hor _ = chartAt (Coordinates 2) (π b) ((chartAt (Coordinates 2) (π a)).symm (hor z))
    rw [ht', (chartAt (Coordinates 2) (π a)).left_inv ht]
    exact (hp b _ hz').2
  exact DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq heq)) v

/-- When centered above one base point, the chart change is locally
translation by a constant lattice lift. Its derivative is the identity. -/
def CenterTranslations (π : X → Y) : Prop :=
  ∀ b y, y ∈ (chartAt (Coordinates 3) b).source → π y = π b →
    ∃ c : Coordinates 3, ∀ᶠ z in 𝓝 (chartAt (Coordinates 3) b y),
      chartAt (Coordinates 3) y ((chartAt (Coordinates 3) b).symm z) = z + c

omit [ChartedSpace (Coordinates 2) Y] [TopologicalSpace Y] in
lemma center_det (hc : CenterTranslations π) {b y : X}
    (hy : y ∈ (chartAt (Coordinates 3) b).source) (he : π y = π b) :
    LinearMap.det (transitionDerivative (n := 3) b y y).toLinearMap = 1 := by
  obtain ⟨c, ht⟩ := hc b y hy he
  have hd : transitionDerivative (n := 3) b y y = ContinuousLinearMap.id ℂ (Coordinates 3) :=
    (((hasFDerivAt_id _).add_const c).congr_of_eventuallyEq ht).fderiv
  rw [hd]
  exact LinearMap.det_id

/-- In a product chart the connection is dt + α₀ dz₀ + α₁ dz₁. -/
def theta (π : X → Y) (α : Y → Coordinates 2 → Fin 2 → ℂ)
    (a : X) (z : Coordinates 3) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 2 + ∑ i : Fin 2,
    MvPolynomial.C (α (π a) (hor z) i) * MvPolynomial.X i.castSucc

omit [TopologicalSpace X] [ChartedSpace (Coordinates 3) X] [TopologicalSpace Y]
    [ChartedSpace (Coordinates 2) Y] in
lemma theta_eval (π : X → Y) (α : Y → Coordinates 2 → Fin 2 → ℂ)
    (a : X) (z v : Coordinates 3) :
    eval v (theta π α a z) =
      v 2 + ∑ i, α (π a) (hor z) i * hor v i := by
  simp [theta, hor]

def ConnectionForms (π : X → Y) (α : Y → Coordinates 2 → Fin 2 → ℂ) : Prop :=
  (∀ a i, DifferentiableOn ℂ (fun z => α a z i) (chartAt (Coordinates 2) a).target) ∧
  ∀ a b x, x ∈ (chartAt (Coordinates 3) a).source →
    x ∈ (chartAt (Coordinates 3) b).source → ∀ v : Coordinates 3,
    let w := transitionDerivative (n := 3) a b x v
    w 2 - v 2 =
      (∑ i, α (π a) (chartAt (Coordinates 2) (π a) (π x)) i * hor v i) -
      (∑ i, α (π b) (chartAt (Coordinates 2) (π b) (π x)) i * hor w i)

lemma connection_vertical_form (hπ : Adapted π)
    {α : Y → Coordinates 2 → Fin 2 → ℂ} (ha : ConnectionForms π α) : VerticalForm X := by
  refine ⟨theta π α, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a z _
    exact (isHomogeneous_X ℂ _).add (IsHomogeneous.sum _ _ _ (fun i _ =>
      (isHomogeneous_X ℂ _).C_mul _))
  · intro a d
    simp only [theta, coeff_add, coeff_sum, coeff_C_mul]
    refine (differentiableOn_const _).add (DifferentiableOn.fun_sum ?_)
    intro i _
    exact ((ha.1 (π a) i).comp hor_diff.differentiableOn
        (hor_target π hπ a)).mul (differentiableOn_const _)
  · intro a b x hxa hxb v
    rw [theta_eval, theta_eval, (hπ.1 a _ hxa).2, (hπ.1 b _ hxb).2]
    have he := ha.2 a b x hxa hxb v
    dsimp only at he
    linear_combination -he
  · intro a z _ v hv hh
    rw [theta_eval, hh]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    intro hz
    apply hv
    funext j
    fin_cases j
    · exact congrFun hh 0
    · exact congrFun hh 1
    · exact hz

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- The cocycle convention is addition to the fiber coordinate when
passing from chart i to chart j. -/
structure Cocycle (Y : Type v) [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]
    (E : Type w) [AddCommGroup E] [TopologicalSpace E] where
  g : Y → Y → Y → E
  same : ∀ i y, y ∈ (chartAt (Coordinates 2) i).source → g i i y = 0
  cont : ∀ i j, ContinuousOn (g i j)
    ((chartAt (Coordinates 2) i).source ∩ (chartAt (Coordinates 2) j).source)
  cocycle : ∀ i j k y, y ∈ (chartAt (Coordinates 2) i).source →
    y ∈ (chartAt (Coordinates 2) j).source → y ∈ (chartAt (Coordinates 2) k).source →
    g i j y + g j k y = g i k y

namespace Cocycle

variable (b : Cocycle Y E)

def bundle : FiberBundleCore Y Y E where
  baseSet i := (chartAt (Coordinates 2) i).source
  isOpen_baseSet i := (chartAt (Coordinates 2) i).open_source
  indexAt i := i
  mem_baseSet_at i := mem_chart_source (Coordinates 2) i
  coordChange i j x t := t + b.g i j x
  coordChange_self i x h t := by rw [b.same i x h, add_zero]
  continuousOn_coordChange i j := continuous_snd.continuousOn.add
    ((b.cont i j).comp continuous_fst.continuousOn (fun _ hx => hx.1))
  coordChange_comp i j k x h v := by rw [add_assoc, b.cocycle i j k x h.1.1 h.1.2 h.2]

abbrev Total := b.bundle.TotalSpace

def base : b.Total → Y := fun x => x.proj

def point (y : Y) (e : E) : b.Total := ⟨y, e⟩

def value (x : b.Total) : E := x.2

def coord (a : Y) (x : b.Total) : E := b.value x + b.g (b.base x) a (b.base x)

lemma coord_base (x : b.Total) : b.coord (b.base x) x = b.value x := by
  change b.value x + b.g (b.base x) (b.base x) (b.base x) = _
  rw [b.same _ _ (mem_chart_source _ _), add_zero]

lemma coord_change {a c : Y} {x : b.Total}
    (ha : b.base x ∈ (chartAt (Coordinates 2) a).source)
    (hc : b.base x ∈ (chartAt (Coordinates 2) c).source) :
    b.coord c x = b.coord a x + b.g a c (b.base x) := by
  unfold coord
  rw [add_assoc, b.cocycle _ _ _ _ (mem_chart_source _ _) ha hc]

end Cocycle

/-- Pair the two base coordinates with the fiber coordinate. -/
def pack (z : Coordinates 2) (t : ℂ) : Coordinates 3 := ![z 0, z 1, t]

@[simp] lemma hor_pack (z : Coordinates 2) (t : ℂ) : hor (pack z t) = z := by
  funext i
  fin_cases i <;> rfl

@[simp] lemma last_pack (z : Coordinates 2) (t : ℂ) : pack z t 2 = t := rfl

@[simp] lemma pack_hor (z : Coordinates 3) : pack (hor z) (z 2) = z := by
  funext i
  fin_cases i <;> rfl

lemma pack_add (z : Coordinates 2) (t s : ℂ) :
    pack z (t + s) = pack z t + s • vert := by
  funext i
  fin_cases i <;> simp [pack, vert]

def flatten : (Coordinates 2 × ℂ) ≃ₜ Coordinates 3 where
  toFun p := pack p.1 p.2
  invFun z := (hor z, z 2)
  left_inv p := by simp
  right_inv z := pack_hor z
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply (0 : Fin 2)).comp continuous_fst
    · exact (continuous_apply (1 : Fin 2)).comp continuous_fst
    · exact continuous_snd
  continuous_invFun := hor_diff.continuous.prodMk (continuous_apply _)

/-- The uniformizing homomorphism of an elliptic curve. -/
structure Uniformizer (E : Type w) [AddCommGroup E] [TopologicalSpace E] where
  q : ℂ →+ E
  surj : Surjective q
  cov : IsCoveringMap q

namespace Uniformizer

variable (p : Uniformizer E)

omit [IsTopologicalAddGroup E] in
lemma local_sheet (e : E) : ∃ f : OpenPartialHomeomorph E ℂ, e ∈ f.source ∧ ⇑f.symm = p.q := by
  obtain ⟨z, rfl⟩ := p.surj e
  obtain ⟨f, hf, he⟩ := p.cov.isLocalHomeomorph z
  exact ⟨f.symm, by rw [he]; exact f.map_source hf, he.symm⟩

def log (e : E) : OpenPartialHomeomorph E ℂ := (p.local_sheet e).choose

omit [IsTopologicalAddGroup E] in
lemma mem_log (e : E) : e ∈ (p.log e).source := (p.local_sheet e).choose_spec.1

omit [IsTopologicalAddGroup E] in
lemma log_symm (e : E) : ⇑(p.log e).symm = p.q := (p.local_sheet e).choose_spec.2

omit [IsTopologicalAddGroup E] in
lemma q_log {e y : E} (h : y ∈ (p.log e).source) : p.q (p.log e y) = y := by
  rw [← p.log_symm e]
  exact (p.log e).left_inv h

omit [IsTopologicalAddGroup E] in
lemma log_q {e : E} {t : ℂ} (h : t ∈ (p.log e).target) : p.log e (p.q t) = t := by
  rw [← p.log_symm e]
  exact (p.log e).right_inv h

omit [IsTopologicalAddGroup E] in
lemma local_lift_eq {D : Type*} [TopologicalSpace D] (e : E) {x : D}
    {f : D → ℂ} (hf : ContinuousAt f x) {g : D → E}
    (h : ∀ᶠ z in 𝓝 x, p.q (f z) = g z)
    (hx : f x ∈ (p.log e).target) :
    ∀ᶠ z in 𝓝 x, g z ∈ (p.log e).source ∧ p.log e (g z) = f z := by
  filter_upwards [h, hf.eventually_mem ((p.log e).open_target.mem_nhds hx)] with z hz hz'
  rw [← hz]
  exact ⟨by rw [← p.log_symm e]; exact (p.log e).map_target hz', p.log_q hz'⟩

end Uniformizer

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)

/-- Adapted chart using one chosen logarithm at the center. -/
def patch (x : b.Total) : OpenPartialHomeomorph b.Total (Coordinates 3) :=
  ((b.bundle.localTriv (b.base x)).toOpenPartialHomeomorph.trans
    ((chartAt (Coordinates 2) (b.base x)).prod (p.log x.2))).trans
      flatten.toOpenPartialHomeomorph

lemma patch_apply (x y : b.Total) :
    b.patch p x y = pack (chartAt (Coordinates 2) (b.base x) (b.base y))
      (p.log x.2 (b.coord (b.base x) y)) := rfl

lemma patch_source (x y : b.Total) :
    y ∈ (b.patch p x).source ↔
      b.base y ∈ (chartAt (Coordinates 2) (b.base x)).source ∧
        b.coord (b.base x) y ∈ (p.log x.2).source := by
  change (_ ∧ (_ ∧ _)) ∧ True ↔ _
  exact ⟨fun h => h.1.2, fun h => ⟨⟨h.1, h⟩, trivial⟩⟩

abbrev charts : ChartedSpace (Coordinates 3) b.Total where
  atlas := range (b.patch p)
  chartAt := b.patch p
  mem_chart_source x := (b.patch_source p x x).mpr
    ⟨mem_chart_source _ _, by rw [b.coord_base]; exact p.mem_log _⟩
  chart_mem_atlas x := mem_range_self x

lemma projection_charts :
    let _ := b.charts p
    ProductCharts b.base := by
  intro inst a x hx
  refine ⟨((b.patch_source p a x).mp hx).1, ?_⟩
  change hor (b.patch p a x) = _
  rw [b.patch_apply, hor_pack]

end Cocycle

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)

def orbit (x : b.Total) (t : ℂ) : b.Total :=
  b.point (b.base x) (b.value x + p.q t)

lemma orbit_zero (x : b.Total) : b.orbit p x 0 = x := by
  rw [orbit, map_zero, add_zero]
  rfl

lemma orbit_coord (x : b.Total) (a : Y) (s t : ℂ) :
    b.coord a (b.orbit p x s) = b.coord a (b.orbit p x t) + p.q (s - t) := by
  change b.value x + p.q s + b.g (b.base x) a (b.base x) =
    b.value x + p.q t + b.g (b.base x) a (b.base x) + p.q (s - t)
  rw [map_sub]
  abel

lemma orbit_affine (x a : b.Total) (t : ℂ)
    (ht : b.orbit p x t ∈ (b.patch p a).source) :
    ∀ᶠ s in 𝓝 t, b.orbit p x s ∈ (b.patch p a).source ∧
      b.patch p a (b.orbit p x s) = b.patch p a (b.orbit p x t) + (s - t) • vert := by
  obtain ⟨hb, hl⟩ := (b.patch_source p a _).mp ht
  let v := fun s : ℂ => b.coord (b.base a) (b.orbit p x s)
  let f := fun s : ℂ => p.log a.2 (v t) + (s - t)
  have hc : ContinuousAt f t := by unfold f; fun_prop
  have he : ∀ᶠ s in 𝓝 t, p.q (f s) = v s := by
    refine Eventually.of_forall fun s => ?_
    have ht' : v t ∈ (p.log a.2).source := hl
    rw [show f s = p.log a.2 (v t) + (s - t) from rfl, map_add, p.q_log ht']
    exact (b.orbit_coord p x _ s t).symm
  have hm : f t ∈ (p.log a.2).target := by
    simpa only [f, sub_self, add_zero] using (p.log a.2).map_source hl
  filter_upwards [p.local_lift_eq a.2 hc he hm] with s hs
  refine ⟨(b.patch_source p a _).mpr ⟨hb, hs.1⟩, ?_⟩
  rw [b.patch_apply, b.patch_apply]
  change pack _ (p.log a.2 (v s)) = _
  rw [hs.2, show f s = p.log a.2 (v t) + (s - t) from rfl, pack_add]
  rfl

omit [IsTopologicalAddGroup E] in
/-- Two lifts through the same covering differ locally by a constant. -/
lemma log_addition {D : Type*} [TopologicalSpace D] (e : E) (x : D)
    (f : D → ℂ) (g : D → E) (hf : ContinuousAt f x)
    (hx : g x ∈ (p.log e).source) (he : ∀ᶠ z in 𝓝 x, p.q (f z) = g z) :
    ∃ c : ℂ, ∀ᶠ z in 𝓝 x, p.log e (g z) = f z + c := by
  let c := p.log e (g x) - f x
  have hq : p.q c = 0 := by
    unfold c
    rw [map_sub, p.q_log hx, he.self_of_nhds, sub_self]
  have hm : f x + c ∈ (p.log e).target := by
    rw [show f x + c = p.log e (g x) by unfold c; abel]
    exact (p.log e).map_source hx
  have hu : ∀ᶠ z in 𝓝 x, p.q (f z + c) = g z := by
    filter_upwards [he] with z hz
    rw [map_add, hq, add_zero, hz]
  exact ⟨c, (p.local_lift_eq e (hf.add continuousAt_const) hu hm).mono fun _ hz => hz.2⟩
end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)

/-- The gauge transformation for a local primitive of the curvature.
The scalar lift of the transition is only needed as a germ. -/
def Compatible (α : Y → Coordinates 2 → Fin 2 → ℂ) : Prop :=
  (∀ a i, DifferentiableOn ℂ (fun z => α a z i) (chartAt (Coordinates 2) a).target) ∧
  ∀ a d y, y ∈ (chartAt (Coordinates 2) a).source →
    y ∈ (chartAt (Coordinates 2) d).source →
    ∃ L : Coordinates 2 → ℂ,
      ContDiffAt ℂ ω L (chartAt (Coordinates 2) a y) ∧
      (∀ᶠ u in 𝓝 (chartAt (Coordinates 2) a y),
        p.q (L u) = b.g a d ((chartAt (Coordinates 2) a).symm u)) ∧
      ∀ v : Coordinates 2,
        fderiv ℂ L (chartAt (Coordinates 2) a y) v =
          (∑ i, α a (chartAt (Coordinates 2) a y) i * v i) -
          (∑ i, α d (chartAt (Coordinates 2) d y) i *
            transitionDerivative (n := 2) a d y v i)

def shift (a d : Y) (L : Coordinates 2 → ℂ) (c : ℂ) (z : Coordinates 3) : Coordinates 3 :=
  pack (chartAt (Coordinates 2) d ((chartAt (Coordinates 2) a).symm (hor z)))
    (z 2 + L (hor z) + c)

lemma patch_hor (a x : b.Total) :
    hor (b.patch p a x) = chartAt (Coordinates 2) (b.base a) (b.base x) := by
  rw [b.patch_apply, hor_pack]

lemma patch_base {a : b.Total} {z : Coordinates 3} (hz : z ∈ (b.patch p a).target) :
    b.base ((b.patch p a).symm z) = (chartAt (Coordinates 2) (b.base a)).symm (hor z) := by
  have hh := b.patch_hor p a ((b.patch p a).symm z)
  have hy := ((b.patch_source p a _).mp ((b.patch p a).map_target hz)).1
  rw [(b.patch p a).right_inv hz] at hh
  rw [hh, (chartAt (Coordinates 2) (b.base a)).left_inv hy]

lemma last_patch {a x : b.Total} (hx : x ∈ (b.patch p a).source) :
    p.q (b.patch p a x 2) = b.coord (b.base a) x := by
  rw [b.patch_apply, last_pack]
  exact p.q_log ((b.patch_source p a x).mp hx).2

lemma transition_germ {a d x : b.Total}
    (ha : x ∈ (b.patch p a).source) (hd : x ∈ (b.patch p d).source)
    {L : Coordinates 2 → ℂ}
    (hL : ContinuousAt L (chartAt (Coordinates 2) (b.base a) (b.base x)))
    (hlog : ∀ᶠ u in 𝓝 (chartAt (Coordinates 2) (b.base a) (b.base x)),
      p.q (L u) = b.g (b.base a) (b.base d) ((chartAt (Coordinates 2) (b.base a)).symm u)) :
    ∃ c : ℂ, ∀ᶠ z in 𝓝 (b.patch p a x),
      b.patch p d ((b.patch p a).symm z) = shift (b.base a) (b.base d) L c z := by
  let z₀ := b.patch p a x
  let y := (b.patch p a).symm
  have h₀ : y z₀ = x := (b.patch p a).left_inv ha
  have ht : z₀ ∈ (b.patch p a).target := (b.patch p a).map_source ha
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ (b.patch p a).target ∧ y z ∈ (b.patch p d).source := by
    exact (eventually_mem_set.mpr ((b.patch p a).open_target.mem_nhds ht)).and
      (((b.patch p a).continuousAt_symm ht).eventually_mem
        ((b.patch p d).open_source.mem_nhds (show y z₀ ∈ _ by rwa [h₀])))
  let f := fun z : Coordinates 3 => z 2 + L (hor z)
  let g := fun z => b.coord (b.base d) (y z)
  have hs : g z₀ ∈ (p.log d.2).source := by
    unfold g
    rw [h₀]
    exact ((b.patch_source p d x).mp hd).2
  rw [← b.patch_hor p a x] at hL hlog
  have hc : ContinuousAt f z₀ :=
    (continuous_apply _).continuousAt.add (hL.comp (f := hor) hor_diff.continuous.continuousAt)
  have he : ∀ᶠ z in 𝓝 z₀, p.q (f z) = g z := by
    filter_upwards [hnear, hor_diff.continuous.continuousAt.eventually hlog] with z hz hz'
    have hya : y z ∈ (b.patch p a).source := (b.patch p a).map_target hz.1
    have hl := b.last_patch p hya
    rw [show b.patch p a (y z) = z from (b.patch p a).right_inv hz.1] at hl
    have hy : b.base (y z) = _ := b.patch_base p hz.1
    unfold f g
    rw [map_add, hz', hl, ← hy]
    exact (b.coord_change ((b.patch_source p a _).mp hya).1
      ((b.patch_source p d _).mp hz.2).1).symm
  obtain ⟨c, hc'⟩ := log_addition p d.2 z₀ f g hc hs he
  refine ⟨c, ?_⟩
  filter_upwards [hc', hnear] with z hz hz'
  rw [b.patch_apply, b.patch_base p hz'.1]
  exact congrArg (pack _) hz

end Cocycle

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)

lemma transition_center :
    let _ := b.charts p
    CenterTranslations b.base := by
  intro inst a y ha he
  have ha' : y ∈ (b.patch p a).source := ha
  have hy : y ∈ (b.patch p y).source := (b.charts p).mem_chart_source y
  have hl : ∀ᶠ u in 𝓝 (chartAt (Coordinates 2) (b.base a) (b.base y)),
      p.q ((fun _ : Coordinates 2 => (0 : ℂ)) u) =
        b.g (b.base a) (b.base y) ((chartAt (Coordinates 2) (b.base a)).symm u) := by
    rw [he]
    filter_upwards [(chartAt (Coordinates 2) (b.base a)).open_target.mem_nhds
      (mem_chart_target _ _)] with u hu
    exact (map_zero p.q).trans (b.same _ _ ((chartAt _ _).map_target hu)).symm
  obtain ⟨c, hc⟩ := b.transition_germ p ha' hy continuousAt_const hl
  refine ⟨c • vert, ?_⟩
  have hu := (b.patch p a).map_source ha'
  filter_upwards [hc, (b.patch p a).open_target.mem_nhds hu] with z hz hz'
  have ht := (b.patch p a).map_target hz'
  have ht' := ((b.patch_source p a _).mp ht).1
  have hf : hor z ∈ (chartAt (Coordinates 2) (b.base a)).target := by
    have hh := b.patch_hor p a ((b.patch p a).symm z)
    rw [(b.patch p a).right_inv hz'] at hh
    rw [hh]
    exact (chartAt (Coordinates 2) (b.base a)).map_source ht'
  change b.patch p y ((b.patch p a).symm z) = _
  rw [hz, shift, he, (chartAt (Coordinates 2) (b.base a)).right_inv hf,
      add_zero, pack_add, pack_hor]

lemma fibers :
    let _ := b.charts p
    FiberCharts b.base := by
  intro inst
  refine ⟨ProductCharts.continuous (b.projection_charts p), ?_, fun x =>
    ⟨b.orbit p x, b.orbit_zero p x, fun _ => rfl, b.orbit_affine p x⟩⟩
  intro a y ha he
  exact center_det (b.transition_center p) ha he

lemma change_smooth [IsManifold (ComplexModel 2) ω Y] (a d y : Y)
    (ha : y ∈ (chartAt (Coordinates 2) a).source)
    (hd : y ∈ (chartAt (Coordinates 2) d).source) :
    ContDiffAt ℂ ω (fun u => chartAt (Coordinates 2) d ((chartAt (Coordinates 2) a).symm u))
      (chartAt (Coordinates 2) a y) := by
  let I := ComplexModel 2
  have ht : extChartAt I a y ∈ ((extChartAt I a).symm ≫ extChartAt I d).source := by
    refine ⟨(extChartAt I a).map_source (by simpa only [extChartAt_source] using ha), ?_⟩
    change (extChartAt I a).symm (extChartAt I a y) ∈ (extChartAt I d).source
    rw [(extChartAt I a).left_inv (x := y) (by simpa only [extChartAt_source] using ha)]
    simpa only [extChartAt_source] using hd
  have h := contDiffWithinAt_ext_coord_change (I := I) (n := ω) d a ht
  have hu : range ⇑I = univ := range_id
  rw [hu, contDiffWithinAt_univ] at h
  exact h

lemma shift_smooth [IsManifold (ComplexModel 2) ω Y] {a d y : Y}
    (ha : y ∈ (chartAt (Coordinates 2) a).source)
    (hd : y ∈ (chartAt (Coordinates 2) d).source) {L : Coordinates 2 → ℂ}
    (hL : ContDiffAt ℂ ω L (chartAt (Coordinates 2) a y)) (c : ℂ)
    {z : Coordinates 3} (hz : hor z = chartAt (Coordinates 2) a y) :
    ContDiffAt ℂ ω (shift a d L c) z := by
  have h₀ : ContDiffAt ℂ ω hor z := horCLM.contDiff.contDiffAt
  have hu := change_smooth a d y ha hd
  rw [← hz] at hL hu
  have h₁ := hu.comp z h₀
  have h₂ : ContDiffAt ℂ ω (fun w : Coordinates 3 => w 2 + L (hor w) + c) z :=
    (((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).contDiff.contDiffAt).add
      (hL.comp z h₀)).add contDiffAt_const
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact contDiffAt_pi.mp h₁ 0
  · exact contDiffAt_pi.mp h₁ 1
  · exact h₂

lemma manifold [IsManifold (ComplexModel 2) ω Y]
    {α : Y → Coordinates 2 → Fin 2 → ℂ} (ha : b.Compatible p α) :
    let _ := b.charts p
    IsManifold (ComplexModel 3) ω b.Total := by
  intro inst
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨d, rfl⟩ z hz
  have ht : z ∈ (b.patch p a).target := hz.1.1
  let x := (b.patch p a).symm z
  have hx : x ∈ (b.patch p a).source := (b.patch p a).map_target ht
  have hd : x ∈ (b.patch p d).source := hz.1.2
  have h₁ := ((b.patch_source p a x).mp hx).1
  have h₂ := ((b.patch_source p d x).mp hd).1
  obtain ⟨L, hL, hl, _⟩ := ha.2 _ _ _ h₁ h₂
  obtain ⟨c, hc⟩ := b.transition_germ p hx hd hL.continuousAt hl
  have hh := b.patch_hor p a x
  have he : b.patch p a x = z := (b.patch p a).right_inv ht
  rw [he] at hc hh
  exact ((shift_smooth h₁ h₂ hL c hh).congr_of_eventuallyEq hc).contDiffWithinAt

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)

/-- Pull the local gauge law through the chosen logarithm charts. -/
lemma connection [IsManifold (ComplexModel 2) ω Y]
    {α : Y → Coordinates 2 → Fin 2 → ℂ} (ha : b.Compatible p α) :
    let _ := b.charts p
    ConnectionForms b.base α := by
  intro inst
  let _ : IsManifold (ComplexModel 3) ω b.Total := b.manifold p ha
  have hp := ProductCharts.adapted (π := b.base) (b.projection_charts p)
  refine ⟨ha.1, ?_⟩
  intro a d x hx hd v
  obtain ⟨h₁, he⟩ := hp.1 a x hx
  have h₂ := (hp.1 d x hd).1
  obtain ⟨L, hL, hl, hder⟩ := ha.2 _ _ _ h₁ h₂
  obtain ⟨c, hc⟩ := b.transition_germ p hx hd hL.continuousAt hl
  let P : Coordinates 3 →L[ℂ] ℂ := ContinuousLinearMap.proj 2
  let z := b.patch p a x
  have h₀ : horCLM z = chartAt (Coordinates 2) (b.base a) (b.base x) := he
  have H := (hL.differentiableAt (by simp)).hasFDerivAt
  rw [← h₀] at H
  have H₁ := (P.hasFDerivAt.add (H.comp z horCLM.hasFDerivAt)).add_const c
  have H₂ := P.hasFDerivAt.comp _ (chart_deriv (n := 3) a d x hx hd)
  have heq : (fun w : Coordinates 3 =>
      P (b.patch p d ((b.patch p a).symm w))) =ᶠ[𝓝 z]
        (fun w => P w + (L ∘ horCLM) w + c) := by
    filter_upwards [hc] with w hw
    rw [hw]
    rfl
  have hv := DFunLike.congr_fun (H₂.unique (H₁.congr_of_eventuallyEq heq)) v
  change transitionDerivative (n := 3) a d x v 2 =
    v 2 + fderiv ℂ L (horCLM z) (hor v) at hv
  rw [h₀, hder] at hv
  dsimp only
  rw [hv, hp.2 a d x hx hd v, add_sub_cancel_left]

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)

lemma base_surjective : Surjective b.base :=
  fun y => ⟨b.point y 0, rfl⟩

lemma base_continuous : Continuous b.base :=
  FiberBundle.continuous_proj E b.bundle.Fiber

lemma base_open : IsOpenMap b.base :=
  FiberBundle.isOpenMap_proj E b.bundle.Fiber

lemma local_chart (i : Y) (x : b.Total) :
    (b.bundle.localTriv i).toOpenPartialHomeomorph x = (b.base x, b.coord i x) := rfl

lemma point_continuous (y : Y) : Continuous (b.point y) :=
  b.bundle.continuous_totalSpaceMk y

lemma hausdorff [T2Space Y] [T2Space E] : T2Space b.Total := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hxy
  by_contra hn
  have : NeBot (𝓝 x ⊓ 𝓝 y) := ⟨fun h => hn (disjoint_iff.mpr h)⟩
  have hx : Tendsto id (𝓝 x ⊓ 𝓝 y) (𝓝 x) := tendsto_id.mono_left inf_le_left
  have hy : Tendsto id (𝓝 x ⊓ 𝓝 y) (𝓝 y) := tendsto_id.mono_left inf_le_right
  have he := tendsto_nhds_unique
    ((b.base_continuous.tendsto x).comp hx) ((b.base_continuous.tendsto y).comp hy)
  let e := (b.bundle.localTriv (b.base x)).toOpenPartialHomeomorph
  have hu : x ∈ e.source := mem_chart_source (Coordinates 2) (b.base x)
  have hv : y ∈ e.source := by
    change b.base y ∈ (chartAt (Coordinates 2) (b.base x)).source
    rw [← he]
    exact mem_chart_source _ _
  have hh : e x = e y :=
    tendsto_nhds_unique ((e.continuousAt hu).tendsto.comp hx) ((e.continuousAt hv).tendsto.comp hy)
  exact hxy (e.injOn hu hv hh)

lemma compact [CompactSpace Y] [CompactSpace E] : CompactSpace b.Total := by
  constructor
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro f _
  obtain ⟨y, _, hy⟩ := isCompact_univ.ultrafilter_le_nhds (f.map b.base) (by simp)
  have hb : Tendsto b.base (f : Filter b.Total) (𝓝 y) := hy
  obtain ⟨v, _, hv⟩ := isCompact_univ.ultrafilter_le_nhds (f.map (b.coord y)) (by simp)
  have ht : Tendsto (b.coord y) (f : Filter b.Total) (𝓝 v) := hv
  let e := (b.bundle.localTriv y).toOpenPartialHomeomorph
  have hm : (y,v) ∈ e.target := ⟨mem_chart_source (Coordinates 2) y, trivial⟩
  have hc : Tendsto e (f : Filter b.Total) (𝓝 (y,v)) := hb.prodMk_nhds ht
  have hcomp := (e.continuousAt_symm hm).tendsto.comp hc
  refine ⟨e.symm (y,v), mem_univ _, ?_⟩
  suffices Tendsto id (f : Filter b.Total) (𝓝 (e.symm (y,v))) from this
  apply hcomp.congr'
  filter_upwards [hb.eventually ((chartAt (Coordinates 2) y).open_source.eventually_mem
    (mem_chart_source _ y))] with x hx
  exact e.left_inv hx

lemma connected [ConnectedSpace Y] [ConnectedSpace E] : ConnectedSpace b.Total := by
  have : Nonempty b.Total := ⟨b.point (Classical.arbitrary Y) 0⟩
  refine { toNonempty := this, toPreconnectedSpace := ?_ }
  apply preconnectedSpace_iff_clopen.mpr
  intro s hs
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  right
  have hfull (v : b.Total) (hv : v ∈ s) (w : b.Total) (he : b.base v = b.base w) :
      w ∈ s := by
    have hc : IsClopen ((b.point (b.base v)) ⁻¹' s) := hs.preimage (b.point_continuous _)
    have hne : ((b.point (b.base v)) ⁻¹' s).Nonempty := ⟨b.value v, hv⟩
    have h := hc.eq_univ hne
    rw [he] at h
    have hw : b.value w ∈ (b.point (b.base w)) ⁻¹' s := h.symm ▸ mem_univ _
    exact hw
  have hcomp : (b.base '' s)ᶜ = b.base '' sᶜ := by
    ext y
    obtain ⟨v, rfl⟩ := b.base_surjective y
    constructor
    · exact fun h => ⟨v, fun hv => h ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨w, hw, hwe⟩ ⟨u, hu, hue⟩
      exact hw (hfull u hu w (hue.trans hwe.symm))
  have ho : IsClopen (b.base '' s) :=
    ⟨isOpen_compl_iff.mp (by rw [hcomp]; exact b.base_open _ hs.isClosed.isOpen_compl),
      b.base_open _ hs.isOpen⟩
  have hall := ho.eq_univ ⟨b.base x, x, hx, rfl⟩
  apply eq_univ_of_forall
  intro v
  obtain ⟨w, hw, hwe⟩ : b.base v ∈ b.base '' s := by rw [hall]; exact mem_univ _
  exact hfull w hw v hwe
end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)

/-- Given a compatible holomorphic cocycle, only a finite fundamental
group at one base point is required. The total space and its complex
structure have been constructed above. -/
theorem disproof_of_cocycle [T2Space Y] [ConnectedSpace Y] [CompactSpace Y]
    [IsManifold (ComplexModel 2) ω Y] [T2Space E] [CompactSpace E]
    {α : Y → Coordinates 2 → Fin 2 → ℂ} (ha : b.Compatible p α)
    (hY : HasWeaklySemiampleCotangent Y 2)
    (x : b.Total) (hx : Finite (FundamentalGroup b.Total x)) :
    ¬ (type_of% @OMA.S_arxiv_2406_04139.main.{max v w}) := by
  have : ConnectedSpace E := p.surj.connectedSpace p.cov.continuous
  have : CompactSpace b.Total := b.compact
  have : T2Space b.Total := b.hausdorff
  have : ConnectedSpace b.Total := b.connected
  let _ := b.charts p
  have : SecondCountableTopology b.Total :=
    ChartedSpace.secondCountable_of_sigmaCompact (Coordinates 3) _
  have : IsManifold (ComplexModel 3) ω b.Total := b.manifold p ha
  have hπ := ProductCharts.adapted (π := b.base) (b.projection_charts p)
  have hη := connection_vertical_form hπ (b.connection p ha)
  intro h
  exact Infinite.false (h 3 b.Total (not_general (b.fibers p)) (weak hπ hY hη) x)

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)

/-- The action of the elliptic group on each principal fiber. -/
def act (x : b.Total) (v : E) : b.Total := b.point (b.base x) (b.value x + v)

/-- Difference in one fiber. This expression is only used on pairs
over a common base point. -/
def delta (x y : b.Total) : E := b.value x - b.value y

@[simp] lemma base_act (x : b.Total) (v : E) : b.base (b.act x v) = b.base x := rfl
@[simp] lemma value_act (x : b.Total) (v : E) : b.value (b.act x v) = b.value x + v := rfl
@[simp] lemma act_zero (x : b.Total) : b.act x 0 = x := by rw [act, add_zero]; rfl
@[simp] lemma delta_self (x : b.Total) : b.delta x x = 0 := sub_self _

lemma act_delta {x y : b.Total} (h : b.base x = b.base y) : b.act y (b.delta x y) = x := by
  rw [act, delta, add_comm, sub_add_cancel, ← h]
  rfl

lemma coord_act (a : Y) (x : b.Total) (v : E) :
    b.coord a (b.act x v) = b.coord a x + v := by
  simp only [coord, base_act, value_act]
  abel

lemma coord_delta (a : Y) {x y : b.Total} (h : b.base x = b.base y) :
    b.delta x y = b.coord a x - b.coord a y := by
  simp only [coord, h, add_sub_add_right_eq_sub]
  rfl

variable {D : Type*} [TopologicalSpace D] {s : Set D}

lemma cont_coord {i : Y} {x : b.Total} (hx : b.base x ∈ (chartAt (Coordinates 2) i).source) :
    ContinuousAt (b.coord i) x := by
  let e := (b.bundle.localTriv i).toOpenPartialHomeomorph
  have he : x ∈ e.source := hx
  exact continuous_snd.continuousAt.comp (f := ⇑e) (e.continuousAt he)

lemma act_continuous : Continuous (fun t : b.Total × E => b.act t.1 t.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x, v⟩
  let y := b.base x
  let e := (b.bundle.localTriv y).toOpenPartialHomeomorph
  have hx : x ∈ e.source := mem_chart_source (Coordinates 2) y
  let g := fun t : b.Total × E => (b.base t.1, b.coord y t.1 + t.2)
  have ha : ContinuousAt (fun t : b.Total × E => b.coord y t.1) (x,v) :=
    ContinuousAt.comp (g := b.coord y) (f := Prod.fst) (x := (x,v))
      (b.cont_coord (i := y) (x := x) hx) continuous_fst.continuousAt
  have hc : ContinuousAt g (x, v) :=
    (b.base_continuous.comp continuous_fst).continuousAt.prodMk
      (ha.add continuous_snd.continuousAt)
  have hg : g (x,v) ∈ e.target := ⟨mem_chart_source (Coordinates 2) y, trivial⟩
  apply ((e.continuousAt_symm hg).comp (f := g) hc).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually_mem
    (e.open_source.mem_nhds hx)] with t ht
  have h : b.act t.1 t.2 ∈ e.source := ht
  have hv : g t = e (b.act t.1 t.2) := by
    change (b.base t.1, b.coord y t.1 + t.2) =
      (b.base (b.act t.1 t.2), b.coord y (b.act t.1 t.2))
    rw [base_act, b.coord_act]
  rw [Function.comp_apply, hv, e.left_inv h]

lemma act_on {u : D → b.Total} {f : D → E}
    (hu : ContinuousOn u s) (hf : ContinuousOn f s) :
    ContinuousOn (fun x => b.act (u x) (f x)) s :=
  b.act_continuous.comp_continuousOn (hu.prodMk hf)

lemma delta_on {u v : D → b.Total} (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (he : ∀ x ∈ s, b.base (u x) = b.base (v x)) :
    ContinuousOn (fun x => b.delta (u x) (v x)) s := by
  intro x hx
  let i := b.base (u x)
  have h₁ : b.base (u x) ∈ (chartAt (Coordinates 2) i).source := mem_chart_source _ _
  have h₂ : b.base (v x) ∈ (chartAt (Coordinates 2) i).source := by rwa [← he x hx]
  have h := ((b.cont_coord h₁).comp_continuousWithinAt (hu x hx)).sub
    ((b.cont_coord h₂).comp_continuousWithinAt (hv x hx))
  apply h.congr_of_eventuallyEq _ (b.coord_delta i (he x hx))
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact b.coord_delta i (he y hy)

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)
open scoped unitInterval

/-- Existence of a lift over a closed rectangle in the parameter square.
Outside the rectangle no property is imposed. -/
def LiftRect (H : I × I → Y) (a c d e : I) : Prop :=
  ∃ G : I × I → b.Total, ContinuousOn G (Icc a c ×ˢ Icc d e) ∧
    ∀ z ∈ Icc a c ×ˢ Icc d e, b.base (G z) = H z

variable {b} {H : I × I → Y} {a c d e f : I}

lemma lift_local (b : Cocycle Y E) (hH : Continuous H) (i : Y)
    (hi : ∀ z ∈ Icc a c ×ˢ Icc d e, H z ∈ (chartAt (Coordinates 2) i).source) :
    b.LiftRect H a c d e := by
  let T := (b.bundle.localTriv i).toOpenPartialHomeomorph
  let g := fun z => (H z, (0 : E))
  have hg : MapsTo g (Icc a c ×ˢ Icc d e) T.target := fun z hz => ⟨hi z hz, trivial⟩
  refine ⟨T.symm ∘ g, T.continuousOn_symm.comp (hH.prodMk continuous_const).continuousOn hg, ?_⟩
  intro z hz
  exact congrArg Prod.fst (T.right_inv (hg hz))

lemma LiftRect.flip (h : b.LiftRect H a c d e) :
    b.LiftRect (H ∘ Prod.swap) d e a c := by
  obtain ⟨G, hG, he⟩ := h
  exact ⟨G ∘ Prod.swap, hG.comp continuous_swap.continuousOn (fun _ hz => ⟨hz.2, hz.1⟩),
    fun _ hz => he _ ⟨hz.2, hz.1⟩⟩

lemma LiftRect.glue (hac : a ≤ c) (hcf : c ≤ f)
    (h₁ : b.LiftRect H a c d e) (h₂ : b.LiftRect H c f d e) :
    b.LiftRect H a f d e := by
  obtain ⟨G, hG, h₁⟩ := h₁
  obtain ⟨K, hK, h₂⟩ := h₂
  let s := Icc a c ×ˢ Icc d e
  let t := Icc c f ×ˢ Icc d e
  let r := fun z : I × I => (c, z.2)
  have hc : Continuous r := continuous_const.prodMk continuous_snd
  have hrs : MapsTo r t s := fun z hz => ⟨⟨hac, le_rfl⟩, hz.2⟩
  have hrt : MapsTo r t t := fun z hz => ⟨⟨le_rfl, hcf⟩, hz.2⟩
  let k := fun z => b.act (K z) (b.delta (G (r z)) (K (r z)))
  have ht : ContinuousOn k t :=
    b.act_on hK (b.delta_on (hG.comp hc.continuousOn hrs) (hK.comp hc.continuousOn hrt)
      (fun z hz => (h₁ _ (hrs hz)).trans (h₂ _ (hrt hz)).symm))
  let L := fun z : I × I => if z.1 ≤ c then G z else k z
  have hs : EqOn L G s := fun z hz => if_pos hz.1.2
  have hk : EqOn L k t := by
    rintro ⟨x, y⟩ hz
    by_cases h : x ≤ c
    · have heq : x = c := le_antisymm h hz.1.1
      subst x
      rw [show L (c,y) = G (c,y) from if_pos le_rfl]
      exact (b.act_delta ((h₁ _ (hrs hz)).trans (h₂ _ (hrt hz)).symm)).symm
    · exact if_neg h
  have hu : Icc a f ×ˢ Icc d e ⊆ s ∪ t := by
    intro z hz
    rcases le_total z.1 c with h | h
    · exact Or.inl ⟨⟨hz.1.1, h⟩, hz.2⟩
    · exact Or.inr ⟨⟨h, hz.1.2⟩, hz.2⟩
  refine ⟨L, ((hG.congr hs).union_of_isClosed (ht.congr hk)
    (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)).mono hu, ?_⟩
  intro z hz
  rcases hu hz with h | h
  · rw [hs h]; exact h₁ z h
  · rw [hk h]; exact h₂ z h

lemma LiftRect.glue' (hd : d ≤ e) (he : e ≤ f)
    (h₁ : b.LiftRect H a c d e) (h₂ : b.LiftRect H a c e f) :
    b.LiftRect H a c d f :=
  (LiftRect.glue hd he h₁.flip h₂.flip).flip

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)
open scoped unitInterval

/-- Lift an arbitrary parameter square. We take an interval subdivision
small relative to a Lebesgue number, then glue first along columns,
and finally along rows. No local triviality of a parameterized family
of chosen lifts is needed. -/
theorem lift_square (H : I × I → Y) (hH : Continuous H) :
    ∃ G : I × I → b.Total, Continuous G ∧ ∀ z, b.base (G z) = H z := by
  let U := fun i : Y => H ⁻¹' (chartAt (Coordinates 2) i).source
  have ho : ∀ i, IsOpen (U i) := fun i => (chartAt (Coordinates 2) i).open_source.preimage hH
  have hc : (univ : Set (I × I)) ⊆ ⋃ i, U i :=
    fun z _ => mem_iUnion.mpr ⟨H z, mem_chart_source (Coordinates 2) (H z)⟩
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hc
  obtain ⟨t, h₀, ht, ⟨m, hm⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i : I => Metric.ball i δ) (fun _ => Metric.isOpen_ball)
      (fun z _ => mem_iUnion.mpr ⟨z, Metric.mem_ball_self hδ⟩)
  have hc₁ (n k : ℕ) : b.LiftRect H (t n) (t (n+1)) (t k) (t (k+1)) := by
    obtain ⟨x, hx⟩ := hsub n
    obtain ⟨y, hy⟩ := hsub k
    obtain ⟨i, hi⟩ := h (x,y) (mem_univ _)
    apply b.lift_local hH i
    intro z hz
    apply hi
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp (hx hz.1)) (Metric.mem_ball.mp (hy hz.2))
  have hc₂ (n k : ℕ) : b.LiftRect H (t n) (t (n+1)) (t 0) (t (k+1)) := by
    induction k with
    | zero => exact hc₁ n 0
    | succ k ih =>
      exact LiftRect.glue' (ht (Nat.zero_le _)) (ht (Nat.le_succ _)) ih (hc₁ n (k+1))
  have hc₃ (n : ℕ) : b.LiftRect H (t 0) (t (n+1)) (t 0) (t (m+1)) := by
    induction n with
    | zero => exact hc₂ 0 m
    | succ n ih =>
      exact LiftRect.glue (ht (Nat.zero_le _)) (ht (Nat.le_succ _)) ih (hc₂ (n+1) m)
  have hd := hc₃ m
  rw [h₀, hm _ (Nat.le_succ m)] at hd
  obtain ⟨G, hG, he⟩ := hd
  have hall (z : I × I) : z ∈ Icc (0:I) 1 ×ˢ Icc (0:I) 1 :=
    ⟨⟨bot_le, le_top⟩, ⟨bot_le, le_top⟩⟩
  exact ⟨G, continuousOn_univ.mp (hG.mono (fun z _ => hall z)), fun z => he z (hall z)⟩
end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)
open scoped unitInterval

variable {D : Type*} [TopologicalSpace D]

lemma act_of_cont {u : D → b.Total} {f : D → E}
    (hu : Continuous u) (hf : Continuous f) :
    Continuous (fun x => b.act (u x) (f x)) :=
  b.act_continuous.comp (hu.prodMk hf)

lemma delta_of_cont {u v : D → b.Total} (hu : Continuous u) (hv : Continuous v)
    (he : ∀ x, b.base (u x) = b.base (v x)) :
    Continuous (fun x => b.delta (u x) (v x)) :=
  continuousOn_univ.mp (b.delta_on hu.continuousOn hv.continuousOn (fun x _ => he x))

/-- Lift a homotopy of based loops to a homotopy of based loops. The
first correction fixes the initial path, and the two terms in the
second correction fix the endpoints independently. -/
theorem lift_based (x : b.Total) (γ : Path x x)
    (H : (γ.map b.base_continuous).Homotopy (Path.refl (b.base x))) :
    ∃ F : I × I → b.Total, Continuous F ∧ (∀ t, F (0,t) = γ t) ∧
      (∀ s, F (s,0) = x) ∧ (∀ s, F (s,1) = x) ∧ (∀ t, b.base (F (1,t)) = b.base x) := by
  obtain ⟨G, hG, he⟩ := b.lift_square H H.continuous
  let A := fun z : I × I => b.act (G z) (b.delta (γ z.2) (G (0,z.2)))
  have ha (t : I) : b.base (γ t) = b.base (G (0,t)) := by
    rw [he]
    exact (H.apply_zero t).symm
  have hc : Continuous A := b.act_of_cont hG (b.delta_of_cont (γ.continuous.comp continuous_snd)
    (hG.comp (continuous_const.prodMk continuous_snd)) (fun z => ha z.2))
  have h₀ (t : I) : A (0,t) = γ t := b.act_delta (ha t)
  have he₀ (s : I) : b.base x = b.base (A (s,0)) :=
    ((he (s,0)).trans (H.source s)).symm
  have he₁ (s : I) : b.base x = b.base (A (s,1)) :=
    ((he (s,1)).trans (H.target s)).symm
  let U := fun s : I => b.delta x (A (s,0))
  let V := fun s : I => b.delta x (A (s,1))
  have hu : Continuous U :=
    b.delta_of_cont continuous_const (hc.comp (continuous_id.prodMk continuous_const)) he₀
  have hv : Continuous V :=
    b.delta_of_cont continuous_const (hc.comp (continuous_id.prodMk continuous_const)) he₁
  have hu₀ : U 0 = 0 := by simp [U, h₀]
  have hv₀ : V 0 = 0 := by simp [V, h₀]
  let F := fun z : I × I => b.act (A z) (U (z.1 * σ z.2) + V (z.1 * z.2))
  have hF : Continuous F :=
    b.act_of_cont hc ((hu.comp (continuous_fst.mul (unitInterval.continuous_symm.comp continuous_snd))).add
      (hv.comp (continuous_fst.mul continuous_snd)))
  refine ⟨F, hF, ?_, ?_, ?_, ?_⟩
  · intro t; simp [F, h₀, hu₀, hv₀]
  · intro s
    simp only [F, unitInterval.symm_zero, mul_one, mul_zero, hv₀, add_zero]
    exact b.act_delta (he₀ s)
  · intro s
    simp only [F, unitInterval.symm_one, mul_zero, hu₀, zero_add, mul_one]
    exact b.act_delta (he₁ s)
  · intro t
    exact (he (1,t)).trans (H.apply_one t)

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)
open scoped unitInterval

/-- For principal abelian bundles the action of the fiber on a point. -/
def orbitMap (x : b.Total) : C(E, b.Total) where
  toFun := b.act x
  continuous_toFun := b.act_of_cont continuous_const continuous_id

/-- Loop in the fiber with the base point in the total space kept explicit. -/
def orbitPath (x : b.Total) (β : Path (0:E) 0) : Path x x where
  toFun t := b.act x (β t)
  continuous_toFun := b.act_of_cont continuous_const β.continuous
  source' := by simp
  target' := by simp

/-- In a simply connected base the classes of loops in one fiber generate
the whole fundamental group. -/
theorem onto_loops [SimplyConnectedSpace Y] (x : b.Total) (γ : Path x x) :
    ∃ β : Path (0:E) 0, γ.Homotopic (b.orbitPath x β) := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (γ.map b.base_continuous)
    (Path.refl (b.base x))
  obtain ⟨F, hc, h₀, hl, hr, hf⟩ := b.lift_based x γ H
  let β : Path (0:E) 0 :=
    { toFun := fun t => b.delta (F (1,t)) x
      continuous_toFun := b.delta_of_cont (hc.comp (continuous_const.prodMk continuous_id))
        continuous_const hf
      source' := by simp [hl]
      target' := by simp [hr] }
  refine ⟨β, ⟨{ toFun := F, continuous_toFun := hc, map_zero_left := h₀,
                map_one_left := ?_, prop' := ?_ }⟩⟩
  · intro t
    exact (b.act_delta (hf t)).symm
  · intro s t ht
    rcases ht with (rfl | ht)
    · exact (hl s).trans γ.source.symm
    · obtain rfl : t = 1 := ht
      exact (hr s).trans γ.target.symm

theorem finite_of_orbits [SimplyConnectedSpace Y] (x : b.Total)
    (h : ∀ β : Path (0:E) 0, (b.orbitPath x β).Homotopic (Path.refl x)) :
    Finite (FundamentalGroup b.Total x) := by
  have he (z : Path.Homotopic.Quotient x x) :
      z = Path.Homotopic.Quotient.mk (Path.refl x) := by
    induction z using Path.Homotopic.Quotient.ind with
    | mk γ =>
      obtain ⟨β, hh⟩ := b.onto_loops x γ
      exact Path.Homotopic.Quotient.eq.mpr (hh.trans (h β))
  have hs : Subsingleton (FundamentalGroup b.Total x) :=
    ⟨fun a c => (he a.toPath).trans (he c.toPath).symm⟩
  exact Finite.of_subsingleton

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)
open scoped unitInterval

/-- The element of the fundamental group represented by a period. -/
def periodPath (x : b.Total) (z : ℂ) (hz : p.q z = 0) : Path x x where
  toFun t := b.act x (p.q ((t:ℝ) • z))
  continuous_toFun := b.act_of_cont continuous_const
    (p.cov.continuous.comp (continuous_subtype_val.smul continuous_const))
  source' := by simp
  target' := by simp [hz]

theorem period_rep (x : b.Total) (β : Path (0:E) 0) :
    ∃ z : ℂ, ∃ hz : p.q z = 0, (b.orbitPath x β).Homotopic (b.periodPath p x z hz) := by
  have he : β.toContinuousMap 0 = p.q 0 := β.source.trans (map_zero p.q).symm
  let L := p.cov.liftPath β.toContinuousMap 0 he
  have hL (s : I) : p.q (L s) = β s :=
    congrFun (p.cov.liftPath_lifts β.toContinuousMap 0 he) s
  have hz : p.q (L 1) = 0 := (hL 1).trans β.target
  let L₀ : Path (0:ℂ) (L 1) :=
    { toFun := L
      continuous_toFun := L.continuous
      source' := p.cov.liftPath_zero β.toContinuousMap 0 he
      target' := rfl }
  let L₁ : Path (0:ℂ) (L 1) :=
    { toFun := fun t => (t:ℝ) • L 1
      continuous_toFun := continuous_subtype_val.smul continuous_const
      source' := by simp
      target' := by simp }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic L₀ L₁
  refine ⟨L 1, hz, ⟨{ toFun := fun t => b.act x (p.q (H t))
                      continuous_toFun := b.act_of_cont continuous_const
                        (p.cov.continuous.comp H.continuous)
                      map_zero_left := ?_
                      map_one_left := ?_
                      prop' := ?_ }⟩⟩
  · intro t
    rw [H.apply_zero]
    exact congrArg (b.act x) (hL t)
  · intro t
    rw [H.apply_one]
    rfl
  · intro s t ht
    change b.act x (p.q (H (s,t))) = b.act x (β t)
    rcases ht with (rfl | ht)
    · rw [H.source, β.source, map_zero]
    · obtain rfl : t = 1 := ht
      rw [H.target, β.target, hz]

/-- A topological criterion avoiding general homotopy exact sequences. -/
theorem finite_of_periods [SimplyConnectedSpace Y] (x : b.Total)
    (h : ∀ z (hz : p.q z = 0), (b.periodPath p x z hz).Homotopic (Path.refl x)) :
    Finite (FundamentalGroup b.Total x) := by
  apply b.finite_of_orbits x
  intro β
  obtain ⟨z, hz, hβ⟩ := b.period_rep p x β
  exact hβ.trans (h z hz)

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

open scoped unitInterval

section Square
variable {D : Type*} [TopologicalSpace D] {x : D}

/-- Class of a loop in the fundamental group. -/
def cls (α : Path x x) : FundamentalGroup D x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α)

lemma cls_eq {α β : Path x x} : cls α = cls β ↔ α.Homotopic β :=
  Path.Homotopic.Quotient.eq

lemma cls_trans (α β : Path x x) : cls (α.trans β) = cls β * cls α := rfl
@[simp] lemma cls_refl : cls (Path.refl x) = 1 := rfl

/-- Write a diagonal as the two successive edges, in either order. -/
lemma square_diagonal {F : I × I → D} (hF : Continuous F)
    {α β γ : Path x x} (h₁ : ∀ t, F (t,0) = α t)
    (h₂ : ∀ t, F (1,t) = β t) (h₃ : ∀ t, F (t,t) = γ t) :
    cls γ = cls β * cls α := by
  let d : Path ((0,0) : I × I) (1,1) := Path.id.prod Path.id
  let q : Path ((0,0) : I × I) (1,1) :=
    (Path.id.trans (.refl 1)).prod ((Path.refl 0).trans .id)
  let H : d.Homotopy q :=
    Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl _).symm
      (Path.Homotopy.reflTrans _).symm
  rw [← cls_trans, cls_eq]
  refine ⟨{ toFun := F ∘ H
            continuous_toFun := hF.comp H.continuous
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    rw [comp_apply, H.apply_zero]
    exact h₃ t
  · intro t
    rw [comp_apply, H.apply_one]
    change F ((Path.id.trans (.refl 1)) t, ((Path.refl 0).trans .id) t) = (α.trans β) t
    simp only [Path.trans_apply]
    split_ifs
    · exact h₁ _
    · exact h₂ _
  · intro s t ht
    change (F ∘ H) (s,t) = γ t
    rcases ht with (rfl | ht)
    · rw [comp_apply, H.source]; exact h₃ 0
    · obtain rfl : t = 1 := ht
      rw [comp_apply, H.target]; exact h₃ 1

lemma square_edges {F : I × I → D} (hF : Continuous F)
    {α β γ δ : Path x x} (hb : ∀ t, F (t,0) = α t) (hr : ∀ t, F (1,t) = β t)
    (hl : ∀ t, F (0,t) = γ t) (hu : ∀ t, F (t,1) = δ t) :
    cls β * cls α = cls δ * cls γ := by
  let d : Path x x :=
    { toFun := fun t => F (t,t)
      continuous_toFun := hF.comp (continuous_id.prodMk continuous_id)
      source' := (hb 0).trans α.source
      target' := (hr 1).trans β.target }
  exact (square_diagonal hF hb hr (γ := d) (fun _ => rfl)).symm.trans
    (square_diagonal (F := F ∘ Prod.swap) (hF.comp continuous_swap) hl hu (γ := d) (fun _ => rfl))

end Square

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)
open scoped unitInterval

variable {b}

lemma orbit_commute {x : b.Total} (α : Path x x) (β : Path (0:E) 0) :
    cls (b.orbitPath x β) * cls α = cls α * cls (b.orbitPath x β) := by
  let F := fun z : I × I => b.act (α z.1) (β z.2)
  have hc : Continuous F :=
    b.act_of_cont (α.continuous.comp continuous_fst) (β.continuous.comp continuous_snd)
  apply square_edges hc
  · intro t; simp [F]
  · intro t; simp only [F, α.target]; rfl
  · intro t; simp only [F, α.source]; rfl
  · intro t; simp [F]

lemma commute [SimplyConnectedSpace Y] {x : b.Total} (α β : Path x x) :
    cls β * cls α = cls α * cls β := by
  obtain ⟨β', h⟩ := b.onto_loops x β
  rw [cls_eq.mpr h]
  exact orbit_commute α β'

lemma cls_action {x : b.Total} {α γ : Path x x} {β : Path (0:E) 0}
    (h : ∀ t, γ t = b.act (α t) (β t)) :
    cls γ = cls (b.orbitPath x β) * cls α := by
  let F := fun z : I × I => b.act (α z.1) (β z.2)
  have hc : Continuous F :=
    b.act_of_cont (α.continuous.comp continuous_fst) (β.continuous.comp continuous_snd)
  apply square_diagonal hc
  · intro t; simp [F]
  · intro t; simp only [F, α.target]; rfl
  · intro t; exact (h t).symm

/-- A square with a periodic pair of sides and a jump along the
other pair. The boundary relation kills the jump in the total space. -/
theorem torus_jump [SimplyConnectedSpace Y] {S : I × I → b.Total}
    (hc : Continuous S) (hv : ∀ s, S (s,1) = S (s,0)) (β : Path (0:E) 0)
    (hh : ∀ t, S (1,t) = b.act (S (0,t)) (β t)) :
    cls (b.orbitPath (S (0,0)) β) = 1 := by
  let x := S (0,0)
  have hx : S (1,0) = x := by rw [hh, β.source, act_zero]
  let α : Path x x :=
    { toFun := fun s => S (s,0)
      continuous_toFun := hc.comp (continuous_id.prodMk continuous_const)
      source' := rfl
      target' := hx }
  let γ : Path x x :=
    { toFun := fun t => S (0,t)
      continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := hv 0 }
  let δ : Path x x :=
    { toFun := fun t => S (1,t)
      continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
      source' := hx
      target' := (hv 1).trans hx }
  have eq : cls δ * cls α = cls α * cls γ :=
    square_edges hc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hv
  rw [← commute α γ] at eq
  have he : cls δ = cls γ := mul_right_cancel eq
  rw [cls_action (b := b) (α := γ) (β := β) (γ := δ) hh] at he
  exact mul_right_cancel (he.trans (one_mul (cls γ)).symm)

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)
open scoped unitInterval

/-- Parameter for a path in the Lie algebra from 0 to a period. -/
def along (x : b.Total) (L : I → ℂ) (hL : Continuous L)
    (h₀ : L 0 = 0) (h₁ : p.q (L 1) = 0) : Path x x where
  toFun t := b.act x (p.q (L t))
  continuous_toFun := b.act_of_cont continuous_const (p.cov.continuous.comp hL)
  source' := by simp [h₀]
  target' := by simp [h₁]

lemma along_eq (x : b.Total) (L : I → ℂ) (hL : Continuous L)
    (h₀ : L 0 = 0) (h₁ : p.q (L 1) = 0) :
    cls (b.along p x L hL h₀ h₁) = cls (b.periodPath p x (L 1) h₁) := by
  let L₀ : Path (0:ℂ) (L 1) :=
    { toFun := L
      continuous_toFun := hL
      source' := h₀
      target' := rfl }
  let L₁ : Path (0:ℂ) (L 1) :=
    { toFun := fun t => (t:ℝ) • L 1
      continuous_toFun := continuous_subtype_val.smul continuous_const
      source' := by simp
      target' := by simp }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic L₀ L₁
  apply cls_eq.mpr
  refine ⟨{ toFun := fun t => b.act x (p.q (H t))
            continuous_toFun := b.act_of_cont continuous_const (p.cov.continuous.comp H.continuous)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t; rw [H.apply_zero]; rfl
  · intro t; rw [H.apply_one]; rfl
  · intro s t ht
    change b.act x (p.q (H (s,t))) = b.act x (p.q (L t))
    rcases ht with (rfl | ht)
    · rw [H.source, h₀]
    · obtain rfl : t = 1 := ht
      rw [H.target]

/-- The orbit map sends the period lattice onto the fundamental group
of the total space, written additively. -/
def periods (x : b.Total) : p.q.ker →+ Additive (FundamentalGroup b.Total x) where
  toFun z := Additive.ofMul (cls (b.periodPath p x z.val z.property))
  map_zero' := by
    apply congrArg Additive.ofMul
    rw [← cls_refl]
    apply congrArg cls
    apply Path.ext
    funext t
    change b.act x (p.q ((t:ℝ) • (0 : ℂ))) = x
    simp
  map_add' z w := by
    let β : Path (0:E) 0 :=
      { toFun := fun t => p.q ((t:ℝ) • z.val)
        continuous_toFun := p.cov.continuous.comp (continuous_subtype_val.smul continuous_const)
        source' := by simp
        target' := by change p.q ((1:ℝ) • z.val) = 0; rw [one_smul]; exact z.property }
    apply congrArg Additive.ofMul
    change cls (b.periodPath p x (z.val + w.val) _) =
      cls (b.orbitPath x β) * cls (b.periodPath p x w.val w.property)
    apply cls_action
    intro t
    change b.act x (p.q ((t:ℝ) • (z.val+w.val))) =
      b.act (b.act x (p.q ((t:ℝ) • w.val))) (p.q ((t:ℝ) • z.val))
    simp only [smul_add, map_add, act]
    change b.point (b.base x) (b.value x + (p.q ((t:ℝ) • z.val) + p.q ((t:ℝ) • w.val))) =
      b.point (b.base x) (b.value x + p.q ((t:ℝ) • w.val) + p.q ((t:ℝ) • z.val))
    rw [add_right_comm, add_assoc]

theorem periods_surjective [SimplyConnectedSpace Y] (x : b.Total) :
    Surjective (b.periods p x) := by
  intro a
  obtain ⟨γ, he⟩ := Path.Homotopic.Quotient.mk_surjective a.toMul.toPath
  obtain ⟨β, hγ⟩ := b.onto_loops x γ
  obtain ⟨z, hz, hβ⟩ := b.period_rep p x β
  refine ⟨⟨z, hz⟩, ?_⟩
  have hh : cls (b.periodPath p x z hz) = a.toMul := (cls_eq.mpr (hγ.trans hβ)).symm.trans he
  exact congrArg Additive.ofMul hh

theorem periods_jump [SimplyConnectedSpace Y] {S : I × I → b.Total}
    (hc : Continuous S) (hv : ∀ s, S (s,1) = S (s,0)) (L : I → ℂ)
    (hL : Continuous L) (h₀ : L 0 = 0) (h₁ : p.q (L 1) = 0)
    (hh : ∀ t, S (1,t) = b.act (S (0,t)) (p.q (L t))) :
    b.periods p (S (0,0)) ⟨L 1, h₁⟩ = 0 := by
  let β : Path (0:E) 0 :=
    { toFun := fun t => p.q (L t)
      continuous_toFun := p.cov.continuous.comp hL
      source' := by simp [h₀]
      target' := h₁ }
  apply congrArg Additive.ofMul
  change cls (b.periodPath p (S (0,0)) (L 1) h₁) = 1
  rw [← b.along_eq p _ L hL h₀ h₁]
  exact torus_jump hc hv β hh
end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Gaussian

abbrev Λ := (Submodule.span ℤ (Set.range Complex.basisOneI)).toAddSubgroup
abbrev E := ℂ ⧸ Λ

def p : Uniformizer E where
  q := QuotientAddGroup.mk' Λ
  surj := QuotientAddGroup.mk'_surjective Λ
  cov := by
    let : DiscreteTopology (Λ : Set ℂ) := inferInstanceAs (DiscreteTopology Λ)
    exact (Λ.isAddQuotientCoveringMap_of_comm DiscreteTopology.isDiscrete).isCoveringMap

lemma mem (z : ℂ) : p.q z = 0 ↔ z ∈ Λ := QuotientAddGroup.eq_zero_iff z

instance compact : CompactSpace E := by
  constructor
  have hc := (ZSpan.fundamentalDomain_isBounded Complex.basisOneI).isCompact_closure.image
    p.cov.continuous
  apply hc.of_isClosed_subset isClosed_univ
  intro u _
  obtain ⟨z, rfl⟩ := p.surj u
  obtain ⟨v, hv, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain Complex.basisOneI z
  refine ⟨v +ᵥ z, subset_closure hv, ?_⟩
  change p.q (v.val + z) = p.q z
  rw [map_add, (mem v.val).mpr v.property, zero_add]

lemma gaussian (z : ℂ) :
    p.q z = 0 ↔ ∃ m n : ℤ, (m:ℂ) + (n:ℂ) * Complex.I = z := by
  have he : Set.range Complex.basisOneI = ({1, Complex.I} : Set ℂ) := by
    ext x
    rw [Set.mem_range, Complex.coe_basisOneI, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [mem]
  change z ∈ Submodule.span ℤ (Set.range Complex.basisOneI) ↔ _
  rw [he, Submodule.mem_span_pair]
  simp only [zsmul_eq_mul, mul_one]

@[simp] lemma q_int (m : ℤ) : p.q m = 0 :=
  (gaussian _).mpr ⟨m, 0, by simp⟩

@[simp] lemma q_I : p.q Complex.I = 0 :=
  (gaussian _).mpr ⟨0, 1, by simp⟩

@[simp] lemma q_one : p.q 1 = 0 := by simpa using q_int 1

lemma q_mul {a b : ℂ} (ha : p.q a = 0) (hb : p.q b = 0) : p.q (a*b) = 0 := by
  obtain ⟨m,n,rfl⟩ := (gaussian _).mp ha
  obtain ⟨r,s,rfl⟩ := (gaussian _).mp hb
  apply (gaussian _).mpr
  refine ⟨m*r-n*s, m*s+n*r, ?_⟩
  push_cast
  linear_combination -(n:ℂ)*(s:ℂ)*Complex.I_sq

end Gaussian

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Gaussian

def e : p.q.ker := ⟨1,q_one⟩
def i : p.q.ker := ⟨Complex.I,q_I⟩

lemma span (z : p.q.ker) : ∃ m n : ℤ, m • e + n • i = z := by
  obtain ⟨m,n,h⟩ := (gaussian z).mp z.property
  refine ⟨m,n,Subtype.ext ?_⟩
  change m • (1:ℂ) + n • Complex.I = z.val
  simpa only [zsmul_eq_mul, mul_one] using h

lemma finite_multiples {A : Type*} [AddGroup A] (a : A) (d : ℤ)
    (hd : 0 < d) (ha : d • a = 0) : (Set.range (fun n : ℤ => n • a)).Finite := by
  apply ((Set.finite_Ico (0:ℤ) d).image (fun n => n • a)).subset
  rintro _ ⟨m, rfl⟩
  refine ⟨m%d, ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩, ?_⟩
  have he := congrArg (fun n : ℤ => n • a) (Int.emod_add_mul_ediv m d)
  simpa only [add_zsmul, mul_comm d, mul_zsmul, ha, smul_zero, add_zero] using he

theorem finite_of_two {A : Type*} [AddGroup A] (φ : p.q.ker →+ A)
    (hφ : Surjective φ) (d : ℤ) (hd : 0 < d)
    (he : φ (d • e) = 0) (hi : φ (d • i) = 0) : Finite A := by
  rw [map_zsmul] at he hi
  have hf := ((finite_multiples _ _ hd he).prod (finite_multiples _ _ hd hi)).image
      (fun z : A × A => z.1 + z.2)
  apply Set.finite_univ_iff.mp
  apply hf.subset
  intro a _
  obtain ⟨z, rfl⟩ := hφ a
  obtain ⟨m,n,rfl⟩ := span z
  exact ⟨(m • φ e, n • φ i), ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩, by simp only [map_add, map_zsmul]⟩

open scoped unitInterval

/-- Attainment of a period via the transition along two opposite
sides of a lifted torus. -/
def Jump (b : Cocycle Y E) (x : b.Total) (z : ℂ) : Prop :=
  ∃ (S : I × I → b.Total) (L : I → ℂ), S (0,0) = x ∧ Continuous S ∧ Continuous L ∧
    L 0 = 0 ∧ L 1 = z ∧ (∀ s, S (s,1) = S (s,0)) ∧
    ∀ t, S (1,t) = b.act (S (0,t)) (p.q (L t))

theorem Jump.zero [SimplyConnectedSpace Y] {b : Cocycle Y E} {x : b.Total} {z : p.q.ker}
    (h : Jump b x z) : b.periods p x z = 0 := by
  obtain ⟨S, L, rfl, hc, hL, h₀, h₁, hv, hh⟩ := h
  have hq : p.q (L 1) = 0 := by rw [h₁]; exact z.property
  have he : z = ⟨L 1,hq⟩ := Subtype.ext h₁.symm
  rw [he]
  exact b.periods_jump p hc hv L hL h₀ hq hh

theorem finite_of_jumps [SimplyConnectedSpace Y] (b : Cocycle Y E) (x : b.Total)
    (d : ℤ) (hd : 0 < d) (h₁ : Jump b x d) (h₂ : Jump b x (d * Complex.I)) :
    Finite (FundamentalGroup b.Total x) := by
  apply finite_of_two (b.periods p x) (b.periods_surjective p x) d hd
  · apply Jump.zero
    change Jump b x (d • (1:ℂ))
    rwa [zsmul_eq_mul, mul_one]
  · apply Jump.zero
    change Jump b x (d • Complex.I)
    rwa [zsmul_eq_mul]

end Gaussian

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic

/-- The power series simultaneously giving all three primitives. -/
def coeff : ℕ → ℝ
  | 0 => 1
  | n+1 => coeff n * ((4*(n:ℝ)+2)/(4*(n:ℝ)+5))

lemma coeff_pos (n : ℕ) : 0 < coeff n := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff]
    exact mul_pos ih (div_pos (by positivity) (by positivity))

lemma coeff_le (n : ℕ) : coeff n ≤ 1 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff]
    apply mul_le_one₀ ih (by positivity)
    rw [div_le_one (by positivity)]
    linarith

lemma coeff_succ (n : ℕ) :
    (4*(n:ℂ)+5) * (coeff (n+1):ℂ) = (4*(n:ℂ)+2) * (coeff n:ℂ) := by
  have he : (4*(n:ℝ)+5) * coeff (n+1) = (4*(n:ℝ)+2) * coeff n := by
    rw [coeff]
    have hn : 0 < 4*(n:ℝ)+5 := by positivity
    field_simp
  exact_mod_cast he

def term (n : ℕ) (z : ℂ) : ℂ := (coeff n:ℂ) * z^n
def diffTerm (n : ℕ) (z : ℂ) : ℂ := (coeff n:ℂ) * ((n:ℂ) * z^(n-1))
def h (z : ℂ) := ∑' n : ℕ, term n z

lemma sum_terms {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun n => term n z) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz)
  intro n
  rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (coeff_pos n), norm_pow]
  exact mul_le_of_le_one_left (by positivity) (coeff_le _)

lemma sum_bound {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Summable (fun n : ℕ => (n:ℝ) * r^(n-1)) := by
  rw [← summable_nat_add_iff 1]
  have h₁ : Summable (fun n : ℕ => (n:ℝ) * r^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (r := r) (by rwa [Real.norm_eq_abs, abs_of_pos hr])
  simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, add_mul, one_mul] using
    h₁.add (summable_geometric_of_lt_one hr.le hr')

lemma diff_bound {r : ℝ} (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖diffTerm n z‖ ≤ (n:ℝ) * r^(n-1) := by
  simp only [diffTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (coeff_pos n),
    Complex.norm_natCast, norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (coeff_le _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity))

lemma sum_diff {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun n => diffTerm n z) := by
  obtain ⟨r, hr, hr'⟩ := exists_between hz
  exact Summable.of_norm_bounded (sum_bound ((norm_nonneg _).trans_lt hr) hr')
    (fun n => diff_bound n hr.le)

lemma h_deriv {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt h (∑' n : ℕ, diffTerm n z) z := by
  obtain ⟨r, hr, hr'⟩ := exists_between hz
  have hp := (norm_nonneg _).trans_lt hr
  have hm : z ∈ Metric.ball (0:ℂ) r := by rwa [Metric.mem_ball, dist_zero_right]
  apply hasDerivAt_tsum_of_isPreconnected (g := term) (g' := diffTerm)
    (sum_bound hp hr') Metric.isOpen_ball (convex_ball _ _).isPreconnected _ _ hm (sum_terms hz) hm
  · intro n u _
    exact (hasDerivAt_pow n u).const_mul _
  · intro n u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact diff_bound n hu.le

lemma h_nonzero : h (1/2) ≠ 0 := by
  have hs : Summable (fun n : ℕ => coeff n * (1/2:ℝ)^n) := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (coeff_pos _).le (by positivity))
      _ (summable_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num))
    exact fun n => mul_le_of_le_one_left (by positivity) (coeff_le _)
  have he : h (1/2) = ((∑' n : ℕ, coeff n * (1/2:ℝ)^n) : ℝ) := by
    rw [Complex.ofReal_tsum]
    simp only [h, term, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
  rw [he, Ne, Complex.ofReal_eq_zero]
  exact (hs.tsum_pos (fun n => mul_nonneg (coeff_pos _).le (by positivity)) 0
    (by norm_num [coeff])).ne'

end Quartic

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic

/-- A telescoping proof of the differential equation for h. -/
def scaled (n : ℕ) (z : ℂ) : ℂ := 4*z*diffTerm n z + term n z

lemma scaled_eq (n : ℕ) (z : ℂ) :
    scaled n z = (4*(n:ℂ)+1)*(coeff n:ℂ)*z^n := by
  cases n with
  | zero => simp [scaled, term, diffTerm]
  | succ n =>
    simp only [scaled, term, diffTerm, Nat.add_sub_cancel, pow_succ]
    ring

lemma step (n : ℕ) (z : ℂ) :
    4*z*(1-z)*diffTerm n z + (1-2*z)*term n z = scaled n z - scaled (n+1) z := by
  have he : scaled (n+1) z = (4*(n:ℂ)+2)*(coeff n:ℂ)*z^(n+1) := by
    rw [scaled_eq, Nat.cast_add, Nat.cast_one, show 4*((n:ℂ)+1)+1 = 4*n+5 by ring,
      coeff_succ]
  rw [he, show (4*(n:ℂ)+2)*(coeff n:ℂ)*z^(n+1) = z*(scaled n z+term n z) by
        rw [scaled_eq, term, pow_succ]; ring, scaled]
  ring

lemma h_ode {z : ℂ} (hz : ‖z‖ < 1) : 4*z*(1-z)*deriv h z + (1-2*z)*h z = 1 := by
  have hd := sum_diff hz
  have hf := sum_terms hz
  have hs : Summable (fun n => scaled n z) := (hd.mul_left (4*z)).add hf
  have ht := (summable_nat_add_iff 1).mpr hs
  rw [(h_deriv hz).deriv, h, ← tsum_mul_left, ← tsum_mul_left,
    ← (hd.mul_left (4*z*(1-z))).tsum_add (hf.mul_left (1-2*z))]
  simp_rw [step]
  rw [hs.tsum_sub ht, hs.tsum_eq_zero_add, add_sub_cancel_right]
  simp [scaled, diffTerm, term, coeff]

lemma h_analytic {z : ℂ} (hz : ‖z‖ < 1) : ContDiffAt ℂ ω h z := by
  apply DifferentiableOn.contDiffOn
    (s := {w : ℂ | ‖w‖ < 1})
    (fun _ hw => (h_deriv hw).differentiableAt.differentiableWithinAt)
    (isOpen_lt continuous_norm continuous_const) |>.contDiffAt
  exact (isOpen_lt continuous_norm continuous_const).mem_nhds hz

end Quartic

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic

inductive Mark
  | left
  | right
  | pole
  deriving DecidableEq

namespace Mark

def dom : Mark → Set ℂ
  | left => {t | ‖t‖ < 1}
  | right => {t | ‖1-t‖ < 1}
  | pole => {t | 1 < ‖2*t-1‖}

def funH : Mark → ℂ → ℂ
  | left => h
  | right => fun t => -h (1-t)
  | pole => fun t => (2*t-1)⁻¹ * h (((2*t-1)⁻¹)^2)

lemma open_dom (a : Mark) : IsOpen a.dom := by
  cases a <;> simp only [dom] <;> apply isOpen_lt <;> fun_prop

lemma norm_sq (t : ℂ) : ‖t‖ ^ 2 = t.re^2 + t.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma cover (t : ℂ) : ∃ a : Mark, t ∈ a.dom := by
  by_cases h : ‖t‖ < 1
  · exact ⟨left, h⟩
  by_cases g : ‖1-t‖ < 1
  · exact ⟨right, g⟩
  refine ⟨pole, ?_⟩
  change 1 < ‖2*t-1‖
  have he : ‖2*t-1‖^2 = 2*‖t‖^2 + 2*‖1-t‖^2 - 1 := by
    simp only [norm_sq, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, two_mul, Complex.add_re, Complex.add_im]
    ring
  nlinarith [norm_nonneg (2*t-1)]

lemma inv_bound {t : ℂ} (ht : t ∈ pole.dom) : ‖((2*t-1)⁻¹)^2‖ < 1 := by
  change 1 < ‖2*t-1‖ at ht
  rw [norm_pow, norm_inv]
  exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ ht) (by decide)

lemma denom {t : ℂ} (ht : t ∈ pole.dom) : 2*t-1 ≠ 0 := by
  change 1 < ‖2*t-1‖ at ht
  exact norm_pos_iff.mp (lt_trans zero_lt_one ht)

lemma analytic (a : Mark) {t : ℂ} (ht : t ∈ a.dom) :
    ContDiffAt ℂ ω a.funH t := by
  cases a with
  | left => exact h_analytic ht
  | right =>
    exact ((h_analytic ht).comp t (contDiffAt_const.sub contDiffAt_id)).neg
  | pole =>
    have hu : ContDiffAt ℂ ω (fun z : ℂ => (2*z-1)⁻¹) t :=
      ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).inv (denom ht)
    have he := (h_analytic (inv_bound ht)).comp (f := fun z : ℂ => (2*z-1)⁻¹ ^ 2) t (hu.pow 2)
    exact hu.mul he

lemma ode (a : Mark) {t : ℂ} (ht : t ∈ a.dom) :
    4*t*(1-t)*deriv a.funH t + (1-2*t)*a.funH t = 1 := by
  cases a with
  | left => exact h_ode ht
  | right =>
    have he := ((h_deriv (z := 1-t) ht).differentiableAt.hasDerivAt.comp t
      ((hasDerivAt_id' t).const_sub 1)).neg
    change 4*t*(1-t)*deriv (fun z => -h (1-z)) t + (1-2*t)*(-h (1-t)) = 1
    erw [he.deriv]
    linear_combination h_ode (z := 1-t) ht
  | pole =>
    have hg := ((((hasDerivAt_id' t).const_mul 2).sub_const 1).inv (denom ht))
    have hu := hg.mul ((h_deriv (inv_bound ht)).differentiableAt.hasDerivAt.comp t (hg.pow 2))
    have hn := denom ht
    simp only [funH]
    erw [hu.deriv]
    simp only [Function.comp_apply, Pi.pow_apply, Pi.inv_apply, Nat.cast_ofNat,
      show (2:ℕ)-1=1 by decide, pow_one]
    have he := h_ode (inv_bound ht)
    generalize h ((2*t-1)⁻¹^2) = u at *
    generalize deriv h ((2*t-1)⁻¹^2) = v at *
    field_simp at he ⊢
    linear_combination he

end Mark
end Quartic

namespace Quartic.Mark

def scale : ℂ := (Real.sqrt 2 : ℝ) / h (1/2)

def gap (a b : Mark) (z : ℂ) : ℂ := z * (1-z) * (scale * (a.funH z - b.funH z))^4

lemma gap_deriv (a b : Mark) {z : ℂ} (ha : z ∈ a.dom) (hb : z ∈ b.dom) :
    HasDerivAt (gap a b) 0 z := by
  have da := ((a.analytic ha).differentiableAt (by simp)).hasDerivAt
  have db := ((b.analytic hb).differentiableAt (by simp)).hasDerivAt
  have hd := ((hasDerivAt_id' z).mul ((hasDerivAt_id' z).const_sub 1)).mul
    (((da.sub db).const_mul scale).pow 4)
  convert hd using 1
  all_goals try rfl
  simp only [Pi.sub_apply, Nat.cast_ofNat, Pi.pow_apply, Pi.mul_apply, show (4:ℕ)-1=3 by decide]
  linear_combination -(scale^4 * (a.funH z - b.funH z)^3) * (a.ode ha - b.ode hb)

lemma gap_const (a b : Mark) (hc : IsPreconnected (a.dom ∩ b.dom))
    {z u : ℂ} (hz : z ∈ a.dom ∩ b.dom) (hu : u ∈ a.dom ∩ b.dom) :
    gap a b z = gap a b u :=
  (a.open_dom.inter b.open_dom).is_const_of_deriv_eq_zero hc
    (fun _ ht => (gap_deriv _ _ ht.1 ht.2).differentiableAt.differentiableWithinAt)
    (fun _ ht => (gap_deriv _ _ ht.1 ht.2).deriv) hz hu

lemma gap_symm (a b : Mark) (z : ℂ) : gap a b z = gap b a z := by
  unfold gap; ring

lemma gap_middle {z : ℂ} (ha : z ∈ left.dom) (hb : z ∈ right.dom) :
    gap left right z = 16 := by
  have hconv : Convex ℝ (left.dom ∩ right.dom) := by
    have hl : left.dom = Metric.ball (0:ℂ) 1 := by ext t; simp [dom]
    have hr : right.dom = Metric.ball (1:ℂ) 1 := by
      ext t; simp [dom, Metric.mem_ball, dist_eq_norm, norm_sub_rev (1:ℂ) t]
    rw [hl, hr]
    exact (convex_ball _ _).inter (convex_ball _ _)
  have hc : (1/2:ℂ) ∈ left.dom ∩ right.dom := by
    simp only [dom, Set.mem_inter_iff, mem_ofPred_eq, show (1:ℂ)-1/2=1/2 by ring]
    norm_num
  rw [gap_const left right hconv.isPreconnected ⟨ha,hb⟩ hc]
  simp only [gap, scale, funH, show (1:ℂ)-1/2=1/2 by ring]
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn := h_nonzero
  field_simp
  linear_combination 16 * (((Real.sqrt 2 : ℝ) : ℂ)^2 + 2) * hs

end Quartic.Mark

namespace Quartic.Mark

/-- Möbius map taking the open strip 0 < Re(z) < 1/2 onto
the overlap between the power series at zero and at infinity. -/
def flip (z : ℂ) : ℂ := z/(z-1)
def strip : Set ℂ := {z | 0 < z.re} ∩ {z | z.re < 1/2}

lemma flip_inv {z : ℂ} (hz : z ≠ 1) : flip (flip z) = z := by
  have hn := sub_ne_zero.mpr hz
  have he : flip z - 1 = 1/(z-1) := by unfold flip; field_simp; ring
  rw [flip, he, flip]
  field_simp

lemma strip_ne {z : ℂ} (hz : z ∈ strip) : z ≠ 1 := by
  intro he
  subst z
  have t : (1:ℂ).re < 1/2 := hz.2
  norm_num at t

lemma flip_dom {z : ℂ} (hz : z ≠ 1) :
    flip z ∈ left.dom ∩ pole.dom ↔ z ∈ strip := by
  have hn : 0 < ‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have he : 2*flip z - 1 = (z+1)/(z-1) := by
    have := sub_ne_zero.mpr hz
    unfold flip
    field_simp
    ring
  change ‖flip z‖ < 1 ∧ 1 < ‖2*flip z-1‖ ↔ 0 < z.re ∧ z.re < 1/2
  rw [he, flip, norm_div, norm_div, div_lt_one hn, one_lt_div hn, and_comm]
  have h₁ : ‖z+1‖^2 = z.re^2 + z.im^2 + 2*z.re + 1 := by
    rw [norm_sq]; simp; ring
  have h₂ : ‖z-1‖^2 = z.re^2 + z.im^2 - 2*z.re + 1 := by
    rw [norm_sq]; simp; ring
  have h₃ := norm_sq z
  constructor
  · rintro ⟨h, g⟩
    exact ⟨by nlinarith [norm_nonneg (z+1)], by nlinarith [norm_nonneg z]⟩
  · rintro ⟨h, g⟩
    exact ⟨by nlinarith [norm_nonneg (z+1)], by nlinarith [norm_nonneg z]⟩

lemma lp_preconnected : IsPreconnected (left.dom ∩ pole.dom) := by
  have hc : Convex ℝ strip :=
    (convex_halfSpace_gt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_lt Complex.reLm.isLinear (1/2))
  have hd : ContinuousOn flip strip :=
    continuousOn_id.div (continuousOn_id.sub continuousOn_const)
      (fun z hz => sub_ne_zero.mpr (strip_ne hz))
  have he : left.dom ∩ pole.dom = flip '' strip := by
    ext z
    constructor
    · intro hz
      have hn : z ≠ 1 := by
        intro h
        have : ‖z‖ < 1 := hz.1
        simp [h] at this
      have hfn : flip z ≠ 1 := by
        rw [flip, Ne, div_eq_iff (sub_ne_zero.mpr hn), one_mul]
        exact fun h => one_ne_zero (sub_eq_self.mp h.symm)
      exact ⟨flip z, (flip_dom hfn).mp ((flip_inv hn).symm ▸ hz), flip_inv hn⟩
    · rintro ⟨w, hw, rfl⟩
      exact (flip_dom (strip_ne hw)).mpr hw
  rw [he]
  exact hc.isPreconnected.image flip hd

lemma gap_pr_right (z : ℂ) : gap right pole z = gap left pole (1-z) := by
  have he : 2*(1-z)-1 = -(2*z-1) := by ring
  simp only [gap, funH, he, inv_neg, neg_sq]
  ring

lemma reflected {z : ℂ} (ha : z ∈ right.dom) (hb : z ∈ pole.dom) :
    1-z ∈ left.dom ∩ pole.dom := by
  refine ⟨ha, ?_⟩
  change 1 < ‖2*(1-z)-1‖
  rw [show 2*(1-z)-1= -(2*z-1) by ring, norm_neg]
  exact hb

end Quartic.Mark

namespace Quartic.Mark

lemma two_values {k a b : ℂ} (ha : k * a^4 = k * b^4) (hb : k * (a-b)^4 = 16) :
    k * a^4 = 1 ∨ k * a^4 = -4 := by
  have hk : k ≠ 0 := by intro h; rw [h] at hb; norm_num at hb
  have hn : a - b ≠ 0 := by intro h; rw [h] at hb; norm_num at hb
  have hf : (a-b)*((a+b)*(a^2+b^2)) = 0 := by
    linear_combination mul_left_cancel₀ hk ha
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hn) with h | h
  · left
    obtain rfl : a = -b := eq_neg_of_add_eq_zero_left h
    linear_combination hb / 16
  · right
    have he : (a-b)^4 = -4*a^4 := by
      linear_combination (5*a^2 - 4*a*b + b^2)*h
    rw [he] at hb
    linear_combination -hb / 4

def triple : ℂ := 1/2 + 3/4*Complex.I

lemma triple_mem : triple ∈ left.dom ∩ right.dom ∧ triple ∈ pole.dom := by
  change (‖triple‖ < 1 ∧ ‖1-triple‖ < 1) ∧ 1 < ‖2*triple-1‖
  have he : ‖triple‖^2 = 13/16 ∧ ‖1-triple‖^2 = 13/16 ∧ ‖2*triple-1‖^2 = 9/4 := by
    simp only [norm_sq, triple]
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  exact ⟨⟨by nlinarith [norm_nonneg triple, he.1],
    by nlinarith [norm_nonneg (1-triple), he.2.1]⟩,
    by nlinarith [norm_nonneg (2*triple-1), he.2.2]⟩

lemma gap_pole {z : ℂ} (ha : z ∈ left.dom) (hb : z ∈ pole.dom) :
    gap left pole z = 1 ∨ gap left pole z = -4 := by
  obtain ⟨⟨hl,hr⟩,hp⟩ := triple_mem
  rw [gap_const left pole lp_preconnected ⟨ha,hb⟩ ⟨hl,hp⟩]
  have he : gap left pole triple = gap right pole triple := by
    rw [gap_pr_right]
    exact gap_const _ _ lp_preconnected ⟨hl,hp⟩ (reflected hr hp)
  apply two_values (k := triple * (1-triple)) (a := scale*(left.funH triple-pole.funH triple))
    (b := scale*(right.funH triple-pole.funH triple)) he
  rw [show scale*(left.funH triple-pole.funH triple) -
      scale*(right.funH triple-pole.funH triple) = scale*(left.funH triple-right.funH triple)
    by ring]
  exact gap_middle hl hr

/-- All branch jumps become Gaussian integers under the common
normalization. First we bound their fourth powers. -/
lemma gap_values {a b : Mark} {t : ℂ} (ha : t ∈ a.dom) (hb : t ∈ b.dom) :
    gap a b t = 0 ∨ gap a b t = 16 ∨ gap a b t = 1 ∨ gap a b t = -4 := by
  cases a <;> cases b
  · left; simp [gap]
  · exact Or.inr (Or.inl (gap_middle ha hb))
  · exact Or.inr (Or.inr (gap_pole ha hb))
  · rw [gap_symm]; exact Or.inr (Or.inl (gap_middle hb ha))
  · left; simp [gap]
  · rw [gap_pr_right]; exact Or.inr (Or.inr
      (gap_pole (reflected ha hb).1 (reflected ha hb).2))
  · rw [gap_symm]; exact Or.inr (Or.inr (gap_pole hb ha))
  · rw [gap_symm, gap_pr_right]; exact Or.inr (Or.inr
      (gap_pole (reflected hb ha).1 (reflected hb ha).2))
  · left; simp [gap]

end Quartic.Mark

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic

abbrev Pair := ℂ × ℂ
abbrev Quad := Pair × Pair

def sum4 (z : Pair) : ℂ := z.1^4 + z.2^4
def diff4 (z : Pair) : ℂ := z.1^4 - z.2^4
def area (z v : Pair) : ℂ := z.2*v.1 - z.1*v.2

namespace Mark

def good : Mark → Set Pair
  | left => {z | sum4 z ≠ 0 ∧ ‖z.1^4 / sum4 z‖ < 1}
  | right => {z | sum4 z ≠ 0 ∧ ‖z.2^4 / sum4 z‖ < 1}
  | pole => {z | diff4 z ≠ 0 ∧ ‖sum4 z / diff4 z‖ < 1}

def regular : Mark → Pair → ℂ
  | left => fun z => scale*z.1*z.2 / sum4 z * h (z.1^4 / sum4 z)
  | right => fun z => -scale*z.1*z.2 / sum4 z * h (z.2^4 / sum4 z)
  | pole => fun z => scale*z.1*z.2 / diff4 z * h ((sum4 z / diff4 z)^2)

end Mark

end Quartic

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic

/-- A choice of local potential on one of the pairs. -/
inductive Gauge
  | pos (a : Mark)
  | neg (a : Mark)
  deriving DecidableEq

def onSurface (z : Quad) : Prop := sum4 z.1 = sum4 z.2

namespace Gauge

open Mark

def valid : Gauge → Set Quad
  | pos a => {z | z.1 ∈ a.good}
  | neg b => {z | z.2 ∈ b.good}

def form : Gauge → Quad → Quad → ℂ
  | pos a => fun z v => scale * a.regular z.1 * area z.2 v.2
  | neg b => fun z v => -scale * b.regular z.2 * area z.1 v.1

def cross (a b : Mark) (z : Quad) : ℂ :=
  sum4 z.1 * a.regular z.1 * b.regular z.2

abbrev D := Coordinates 2
def basisVec (i : Fin 2) : D := Pi.single i 1

def co (g : Gauge) (f : D → Quad) (x : D) (i : Fin 2) : ℂ :=
  g.form (f x) (fderiv ℂ f x (basisVec i))

end Gauge
end Quartic

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic

lemma sum4_smul (c : ℂ) (z : Pair) : sum4 (c • z) = c^4 * sum4 z := by
  simp only [sum4, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, mul_add]

lemma diff4_smul (c : ℂ) (z : Pair) : diff4 (c • z) = c^4 * diff4 z := by
  simp only [diff4, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, mul_sub]

namespace Mark

lemma regular_smul (a : Mark) {c : ℂ} (hc : c ≠ 0) (z : Pair) :
    a.regular (c • z) = a.regular z / c^2 := by
  have hn := pow_ne_zero 4 hc
  cases a <;> simp only [regular, sum4_smul, diff4_smul, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_pow, mul_div_mul_left _ _ hn] <;> simp only [div_eq_mul_inv,
    mul_inv] <;> field_simp

lemma good_smul (a : Mark) {c : ℂ} (hc : c ≠ 0) (z : Pair) :
    c • z ∈ a.good ↔ z ∈ a.good := by
  have hn := pow_ne_zero 4 hc
  cases a <;> simp only [good, Set.mem_ofPred_eq, sum4_smul, diff4_smul, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, mul_pow, mul_div_mul_left _ _ hn, ne_eq, mul_eq_zero, hn, false_or]

lemma open_good (a : Mark) : IsOpen a.good := by
  have ho (f g : Pair → ℂ) (hf : Continuous f) (hg : Continuous g) :
      IsOpen {z | f z ≠ 0 ∧ ‖g z / f z‖ < 1} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact (hf.continuousAt.eventually_ne hz.1).and
      (((hg.continuousAt.div hf.continuousAt hz.1).norm).eventually (gt_mem_nhds hz.2))
  have hs : Continuous sum4 := by unfold sum4; fun_prop
  have hd : Continuous diff4 := by unfold diff4; fun_prop
  cases a with
  | left => exact ho sum4 (fun z => z.1^4) hs (continuous_fst.pow 4)
  | right => exact ho sum4 (fun z => z.2^4) hs (continuous_snd.pow 4)
  | pole => exact ho diff4 sum4 hd hs

end Mark

namespace Gauge

lemma open_valid (g : Gauge) : IsOpen g.valid := by
  cases g with
  | pos a => exact a.open_good.preimage continuous_fst
  | neg b => exact b.open_good.preimage continuous_snd

lemma valid_smul (g : Gauge) {c : ℂ} (hc : c ≠ 0) (z : Quad) :
    c • z ∈ g.valid ↔ z ∈ g.valid := by
  cases g with
  | pos a => exact a.good_smul hc z.1
  | neg b => exact b.good_smul hc z.2

lemma cross_smul (a b : Mark) {c : ℂ} (hc : c ≠ 0) (z : Quad) :
    cross a b (c • z) = cross a b z := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, sum4_smul, Mark.regular_smul _ hc]
  field_simp

end Gauge
end Quartic

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Gaussian

lemma q_fourth {z w : ℂ} (h : z^4 = w^4) (hw : p.q w = 0) : p.q z = 0 := by
  have he : (z-w)*(z+w)*((z-Complex.I*w)*(z+Complex.I*w)) = 0 := by
    have him : (z-Complex.I*w)*(z+Complex.I*w) = z^2+w^2 := by
      linear_combination -(w^2)*Complex.I_sq
    rw [him]
    linear_combination h
  have hi := q_mul q_I hw
  rcases mul_eq_zero.mp he with h₁ | h₂
  · rcases mul_eq_zero.mp h₁ with h₁ | h₁
    · rwa [sub_eq_zero.mp h₁]
    · rw [eq_neg_of_add_eq_zero_left h₁, map_neg, hw, neg_zero]
  · rcases mul_eq_zero.mp h₂ with h₂ | h₂
    · rwa [sub_eq_zero.mp h₂]
    · rw [eq_neg_of_add_eq_zero_left h₂, map_neg, hi, neg_zero]

lemma q_cases {z : ℂ} (h : z^4 = 0 ∨ z^4 = 16 ∨ z^4 = 1 ∨ z^4 = -4) :
    p.q z = 0 := by
  rcases h with h | h | h | h
  · exact q_fourth (w := 0) (by simpa using h) (map_zero _)
  · exact q_fourth (w := 2) (by norm_num; exact h) (by simpa using q_int 2)
  · exact q_fourth (w := 1) (by simpa using h) q_one
  · refine q_fourth (w := 1+Complex.I) ?_ (by simp)
    rw [h, show (4:ℕ) = 2*2 by decide, pow_mul,
      show (1+Complex.I)^2=2*Complex.I by linear_combination Complex.I_sq]
    linear_combination -4 * Complex.I_sq

end Gaussian

namespace Quartic.Mark
open Gaussian

def primitive (a : Mark) (x y : ℂ) : ℂ := scale * x * y * a.funH (x^4)

lemma integral_jump {a b : Mark} {x y : ℂ} (he : x^4 + y^4 = 1)
    (ha : x^4 ∈ a.dom) (hb : x^4 ∈ b.dom) :
    p.q (a.primitive x y - b.primitive x y) = 0 := by
  have hj : (a.primitive x y - b.primitive x y)^4 = gap a b (x^4) := by
    rw [gap, show 1 - x^4 = y^4 by linear_combination -he]
    unfold primitive; ring
  apply q_cases
  rw [hj]
  exact gap_values ha hb

def logChoice (x : ℂ) : Mark := (cover (x^4)).choose
lemma logChoice_dom (x : ℂ) : x^4 ∈ (logChoice x).dom := (cover (x^4)).choose_spec

def ell (x y : ℂ) : E := p.q ((logChoice x).primitive x y)

lemma ell_eq {x y : ℂ} (he : x^4+y^4=1) {a : Mark} (ha : x^4 ∈ a.dom) :
    ell x y = p.q (a.primitive x y) := by
  have h := integral_jump he (logChoice_dom x) ha
  rwa [map_sub, sub_eq_zero] at h

end Quartic.Mark

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic
namespace Mark
open Gaussian

lemma good_normal {z : Pair} (hz : sum4 z = 1) (a : Mark) :
    z ∈ a.good ↔ z.1^4 ∈ a.dom := by
  have he : z.2^4 = 1-z.1^4 := by unfold sum4 at hz; linear_combination hz
  have hd : diff4 z = 2*z.1^4-1 := by rw [diff4, he]; ring
  cases a with
  | left => simp [good, dom, hz]
  | right => simp [good, dom, hz, ← he]
  | pole =>
    simp only [good, dom, Set.mem_ofPred_eq, hz, hd, norm_div, norm_one]
    constructor
    · exact fun h => (div_lt_one (norm_pos_iff.mpr h.1)).mp h.2
    · intro h
      have hp := lt_trans zero_lt_one h
      exact ⟨norm_pos_iff.mp hp, (div_lt_one hp).mpr h⟩

lemma regular_normal {z : Pair} (hz : sum4 z = 1) (a : Mark) :
    a.regular z = a.primitive z.1 z.2 := by
  have he : z.2^4 = 1-z.1^4 := by unfold sum4 at hz; linear_combination hz
  have hd : diff4 z = 2*z.1^4-1 := by rw [diff4, he]; ring
  cases a <;> simp only [regular, primitive, funH, hz, hd, he, div_one, one_div]
    <;> try ring

lemma root_sum {z : Pair} {r : ℂ} (hr : r ≠ 0) (he : r^4 = sum4 z) :
    sum4 (r⁻¹ • z) = 1 := by
  rw [sum4_smul, ← he, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr)]

lemma ell_regular {z : Pair} {r : ℂ} (hr : r ≠ 0) (he : r^4 = sum4 z) {a : Mark}
    (ha : z ∈ a.good) :
    ell (z.1/r) (z.2/r) = p.q (r^2 * a.regular z) := by
  have hs := root_sum hr he
  have hm := (good_normal hs a).mp ((good_smul a (inv_ne_zero hr) z).mpr ha)
  have he' := ell_eq (x := (r⁻¹ • z).1) (y := (r⁻¹ • z).2) hs hm
  rw [← regular_normal hs a, regular_smul a (inv_ne_zero hr) z,
    inv_pow, div_inv_eq_mul, mul_comm (a.regular _)] at he'
  simpa only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_inv_mul] using he'

lemma has_root {s : ℂ} (hs : s ≠ 0) : ∃ r : ℂ, r ≠ 0 ∧ r^4 = s := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq s (show 0 < 4 by decide)
  exact ⟨r, fun h => hs (by rw [← hr, h]; norm_num), hr⟩

lemma exists_good {z : Pair} (hz : sum4 z ≠ 0) : ∃ a : Mark, z ∈ a.good := by
  obtain ⟨r, hr, he⟩ := has_root hz
  obtain ⟨a, ha⟩ := cover ((r⁻¹ • z).1^4)
  exact ⟨a, (good_smul a (inv_ne_zero hr) z).mp ((good_normal (root_sum hr he) a).mpr ha)⟩

lemma pole_of_zero {z : Pair} (hs : sum4 z = 0) {a : Mark} (ha : z ∈ a.good) :
    a = pole := by
  cases a <;> simp_all [good]

lemma pole_valid {z : Pair} (hz : z ≠ 0) (hs : sum4 z = 0) : z ∈ pole.good := by
  have hn : diff4 z ≠ 0 := by
    intro he
    unfold diff4 at he
    unfold sum4 at hs
    have hu : z.1^4 = 0 := by linear_combination (he+hs)/2
    have hv : z.2^4 = 0 := by linear_combination (hs-he)/2
    exact hz (Prod.ext (eq_zero_of_pow_eq_zero hu) (eq_zero_of_pow_eq_zero hv))
  exact ⟨hn, by rw [hs]; simp⟩

lemma period_regular {z : Pair} {a b : Mark} (ha : z ∈ a.good) (hb : z ∈ b.good)
    {r : ℂ} (hr : r ≠ 0) (he : r^4 = sum4 z) :
    p.q (r^2 * (a.regular z - b.regular z)) = 0 := by
  rw [mul_sub, map_sub, ← ell_regular hr he ha, ← ell_regular hr he hb, sub_self]

end Mark
end Quartic

namespace Quartic.Mark
open Gaussian
open scoped unitInterval

lemma ell_continuous :
    ContinuousOn (fun z : Pair => ell z.1 z.2) {z | z.1^4 + z.2^4 = 1} := by
  intro z hz
  obtain ⟨a, ha⟩ := cover (z.1^4)
  have hc : ContinuousAt (fun z : Pair => z.1^4) z := (continuous_fst.pow 4).continuousAt
  have hc' : ContinuousAt (fun z : Pair => p.q (a.primitive z.1 z.2)) z :=
    p.cov.continuous.continuousAt.comp (f := fun z : Pair => a.primitive z.1 z.2)
      (((continuous_const.mul continuous_fst).mul continuous_snd).continuousAt.mul
        ((a.analytic ha).continuousAt.comp (f := fun z : Pair => z.1^4) hc))
  apply hc'.continuousWithinAt.congr_of_eventuallyEq _ (ell_eq hz ha)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hc.eventually_mem (a.open_dom.mem_nhds ha))] with u hu ha'
  exact ell_eq hu ha'

def root (t : I) : ℂ := ((t.val ^ (4⁻¹ : ℝ) : ℝ) : ℂ)

lemma root_pow (t : I) : (root t)^4 = (t.val:ℂ) := by
  unfold root
  rw [← Complex.ofReal_pow]
  congr 1
  rw [← Real.rpow_mul_natCast t.property.1]
  norm_num

lemma root_cont : Continuous root :=
  Complex.continuous_ofReal.comp (continuous_subtype_val.rpow_const (fun _ => Or.inr (by norm_num)))

lemma edge_eq {c d : ℂ} (hc : c^4=1) (hd : d^4=1) (t : I) :
    (c * root t)^4 + (d * root (σ t))^4 = 1 := by
  rw [mul_pow, mul_pow, hc, hd, root_pow, root_pow]
  change 1 * (t.val:ℂ) + 1 * ((1-t.val:ℝ):ℂ) = _
  push_cast
  ring

lemma switch {c d : ℂ} (hc : c^4=1) (_hd : d^4=1) (t : I) (ht : t.val=1/2) :
    left.primitive (c*root t) (d*root (σ t)) - right.primitive (c*root t) (d*root (σ t)) =
      2*c*d := by
  have hx : (c * root t)^4 = 1/2 := by rw [mul_pow, hc, root_pow, ht]; norm_num
  have he : σ t = t := by
    apply Subtype.ext
    change 1-t.val=t.val
    rw [ht]; norm_num
  have hsq : (Real.sqrt 2:ℝ) * (t.val ^ (4⁻¹:ℝ))^2 = 1 := by
    rw [← Real.rpow_mul_natCast t.property.1, ht, show (4:ℝ)⁻¹*(↑(2:ℕ):ℝ)=1/2 by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have hs : ((Real.sqrt 2:ℝ):ℂ) * (root t)^2 = 1 := by
    unfold root
    exact_mod_cast hsq
  simp only [primitive, funH, hx, he, scale, show (1:ℂ)-1/2=1/2 by ring]
  have hn := h_nonzero
  field_simp
  linear_combination 2*c*d * hs

end Quartic.Mark

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic.Mark
open Gaussian
open scoped unitInterval

lemma roots_left {c : ℂ} (hc : c^4=1) (t : I) (ht : t.val ≤ 1/2) :
    (c * root t)^4 ∈ left.dom := by
  rw [mul_pow, hc, root_pow, one_mul]
  change ‖(t.val:ℂ)‖ < 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
  linarith

lemma roots_right {c : ℂ} (hc : c^4=1) (t : I) (ht : 1/2 ≤ t.val) :
    (c * root t)^4 ∈ right.dom := by
  rw [mul_pow, hc, root_pow, one_mul]
  change ‖1-(t.val:ℂ)‖ < 1
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr t.property.2)]
  linarith

lemma edge (c d : ℂ) (hc : c^4=1) (hd : d^4=1) :
    ∃ A : I → ℂ, Continuous A ∧ A 0 = 0 ∧ A 1 = 2*c*d ∧
      ∀ t, p.q (A t) = ell (c * root t) (d * root (σ t)) := by
  let f := fun t => c * root t
  let g := fun t => d * root (σ t)
  have hf : Continuous f := continuous_const.mul root_cont
  have hg : Continuous g := continuous_const.mul (root_cont.comp unitInterval.continuous_symm)
  let F := fun t => left.primitive (f t) (g t)
  let G := fun t => right.primitive (f t) (g t) + 2*c*d
  have hd' (a : Mark) (t : I) (ha : (f t)^4 ∈ a.dom) :
      ContinuousAt (fun s => a.primitive (f s) (g s)) t :=
    (((continuous_const.mul hf).mul hg).continuousAt.mul
      ((a.analytic ha).continuousAt.comp (f := fun s => (f s)^4) (hf.pow 4).continuousAt))
  let A := fun t : I => if t.val ≤ 1/2 then F t else G t
  have hmid (t : I) (h : t.val=1/2) : F t = G t := by
    exact (sub_eq_iff_eq_add'.mp (switch hc hd t h))
  have hA : Continuous A := by
    apply continuous_if_le
    · exact continuous_subtype_val
    · exact continuous_const
    · intro t h
      exact (hd' left t (roots_left hc t h)).continuousWithinAt
    · intro t h
      exact ((hd' right t (roots_right hc t h)).add continuousAt_const).continuousWithinAt
    · exact hmid
  have hq : p.q (2*c*d) = 0 :=
    q_mul (q_mul (by simpa using q_int 2) (q_fourth (w := 1) (by simpa using hc) q_one))
      (q_fourth (w := 1) (by simpa using hd) q_one)
  have hz : root 0 = 0 := eq_zero_of_pow_eq_zero (by simpa using root_pow 0 : (root 0)^4 = 0)
  refine ⟨A,hA,?_,?_,?_⟩
  · norm_num [A, F, f, hz, primitive]
  · norm_num [A, G, g, hz, primitive]
  · intro t
    change p.q (if t.val ≤ 1/2 then F t else G t) = _
    split_ifs with h
    · exact (ell_eq (edge_eq hc hd t) (roots_left hc t h)).symm
    · rw [ell_eq (edge_eq hc hd t) (roots_right hc t (le_of_not_ge h))]
      unfold G
      rw [map_add, hq, add_zero]

end Quartic.Mark

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic.Gauge

/-- Conditions for descending the Heisenberg transitions to a charted base. -/
structure Law (g : Gauge → Gauge → Quad → Gaussian.E) : Prop where
  same : ∀ (i : Gauge) z, onSurface z → z ∈ i.valid → g i i z = 0
  cocycle : ∀ (i j k : Gauge) z, onSurface z → z ∈ i.valid → z ∈ j.valid → z ∈ k.valid →
    g i j z + g j k z = g i k z
  cont : ∀ i j, ContinuousOn (g i j) {z | onSurface z ∧ z ∈ i.valid ∧ z ∈ j.valid}
  smul : ∀ (i j : Gauge) z, onSurface z → z ∈ i.valid → z ∈ j.valid →
    ∀ c : ℂ, c ≠ 0 → g i j (c • z) = g i j z
  germ : ∀ (i j : Gauge) (f : D → Quad) (x : D), AnalyticAt ℂ f x →
    (∀ᶠ z in 𝓝 x, onSurface (f z)) → f x ∈ i.valid → f x ∈ j.valid →
    ∃ L : D → ℂ, ContDiffAt ℂ ω L x ∧
      (∀ᶠ z in 𝓝 x, Gaussian.p.q (L z) = g i j (f z)) ∧
      ∀ v : D, fderiv ℂ L x v =
        i.form (f x) (fderiv ℂ f x v) - j.form (f x) (fderiv ℂ f x v)

end Quartic.Gauge

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic
namespace Mark

/-- Select a reference primitive only to trivialize each individual
fiber as a set. No continuity of this choice is needed. -/
def refAt (z : Pair) : Mark := by
  classical
  exact if z ∈ left.good then left else if z ∈ right.good then right else pole

lemma ref_mem {z : Pair} (hz : sum4 z ≠ 0) : z ∈ (refAt z).good := by
  unfold refAt
  split_ifs with h g
  · exact h
  · exact g
  · obtain ⟨a, ha⟩ := exists_good hz
    cases a with
    | left => contradiction
    | right => contradiction
    | pole => exact ha

lemma ref_smul {c : ℂ} (hc : c ≠ 0) (z : Pair) : refAt (c • z) = refAt z := by
  unfold refAt
  by_cases h : z ∈ left.good
  · rw [if_pos ((good_smul left hc z).mpr h), if_pos h]
  rw [if_neg (mt (good_smul left hc z).mp h), if_neg h]
  by_cases g : z ∈ right.good
  · rw [if_pos ((good_smul right hc z).mpr g), if_pos g]
  rw [if_neg (mt (good_smul right hc z).mp g), if_neg g]

end Mark

namespace Gauge

open Gaussian Mark

lemma exists_valid {z : Quad} (hs : onSurface z) (hz : z ≠ 0) : ∃ g : Gauge, z ∈ g.valid := by
  by_cases hn : sum4 z.1 = 0
  · by_cases hf : z.1 = 0
    · have hq : z.2 ≠ 0 := fun h => hz (Prod.ext hf h)
      exact ⟨neg pole, pole_valid hq (Eq.trans (Eq.symm hs) hn)⟩
    · exact ⟨pos pole, pole_valid hf hn⟩
  · exact ⟨pos (refAt z.1), ref_mem hn⟩

/-- Scalar coordinate of a point with central coordinate zero in an
auxiliary Heisenberg frame given by arbitrary logarithms A and B. -/
def theta : Gauge → Quad → ℂ → ℂ → ℂ → ℂ
  | pos a, z, r, A, B => (A-r^2*a.regular z.1)*B
  | neg b, z, r, A, _ => A*(r^2*b.regular z.2)

/-- The reference point is specified by the two reference branches. -/
def origin : Gauge → Quad → ℂ
  | pos a, z => cross (refAt z.1) (refAt z.2) z - cross a (refAt z.2) z
  | neg b, z => cross (refAt z.1) b z

def transition (i j : Gauge) (z : Quad) : E := p.q (origin j z - origin i z)

lemma origin_smul (i : Gauge) (z : Quad) {c : ℂ} (hc : c ≠ 0) :
    origin i (c • z) = origin i z := by
  cases i <;> simp only [origin, Prod.smul_fst, Prod.smul_snd, ref_smul hc, cross_smul _ _ hc]

lemma origin_theta (i : Gauge) (z : Quad) {r : ℂ} (he : r^4 = sum4 z.1) :
    origin i z = theta i z r (r^2*(refAt z.1).regular z.1) (r^2*(refAt z.2).regular z.2) := by
  cases i <;> simp only [origin, cross, theta, ← he] <;> ring

lemma trans_same (i : Gauge) (z : Quad) : transition i i z = 0 := by
  simp [transition]

lemma trans_cocycle (i j k : Gauge) (z : Quad) :
    transition i j z + transition j k z = transition i k z := by
  simp only [transition, ← map_add]
  congr 1
  abel

lemma trans_smul (i j : Gauge) (z : Quad) {c : ℂ} (hc : c ≠ 0) :
    transition i j (c • z) = transition i j z := by
  simp only [transition, origin_smul _ _ hc]

end Gauge
end Quartic

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic.Gauge

open Gaussian Mark

/-- Two elliptic logarithms at an arbitrary point off the divisor. -/
structure Logs (z : Quad) (r A B : ℂ) : Prop where
  ne : r ≠ 0
  fst : r^4 = sum4 z.1
  snd : r^4 = sum4 z.2
  log₁ : p.q A = ell (z.1.1/r) (z.1.2/r)
  log₂ : p.q B = ell (z.2.1/r) (z.2.2/r)

variable {z : Quad} {r A B : ℂ}

lemma Logs.fst_ne (h : Logs z r A B) : sum4 z.1 ≠ 0 :=
  h.fst ▸ pow_ne_zero 4 h.ne
lemma Logs.snd_ne (h : Logs z r A B) : sum4 z.2 ≠ 0 :=
  h.snd ▸ pow_ne_zero 4 h.ne

lemma Logs.left (h : Logs z r A B) {a : Mark} (ha : z.1 ∈ a.good) :
    p.q (A - r^2*a.regular z.1) = 0 := by
  rw [map_sub, h.log₁, ell_regular h.ne h.fst ha, sub_self]

lemma Logs.right (h : Logs z r A B) {b : Mark} (hb : z.2 ∈ b.good) :
    p.q (B - r^2*b.regular z.2) = 0 := by
  rw [map_sub, h.log₂, ell_regular h.ne h.snd hb, sub_self]

lemma Logs.shift (h : Logs z r A B) {i : Gauge} (hi : z ∈ i.valid) :
    p.q (i.theta z r A B) = p.q (origin i z) +
      p.q ((A - r^2 * (refAt z.1).regular z.1) * (r^2 * (refAt z.2).regular z.2)) := by
  rw [← map_add, ← sub_eq_zero, ← map_sub, origin_theta _ _ h.fst]
  have ha := ref_mem h.fst_ne
  have hb := ref_mem h.snd_ne
  cases i with
  | pos a =>
    have hu := q_mul (h.left (a := a) hi) (h.right hb)
    convert hu using 2
    simp only [theta]
    ring
  | neg b =>
    have hv := q_mul (h.left ha) (period_regular (a := b) hi hb h.ne h.snd)
    convert hv using 2
    simp only [theta]
    ring

lemma Logs.transition (h : Logs z r A B) {i j : Gauge} (hi : z ∈ i.valid) (hj : z ∈ j.valid) :
    p.q (i.theta z r A B) + Gauge.transition i j z = p.q (j.theta z r A B) := by
  rw [h.shift hi, h.shift hj, Gauge.transition, map_sub]
  abel

lemma mixed (a b : Mark) (z : Quad) (hs : onSurface z)
    (ha : z ∈ (pos a).valid) (hb : z ∈ (neg b).valid) :
    transition (pos a) (neg b) z = p.q (cross a b z) := by
  by_cases hn : sum4 z.1 = 0
  · simp [transition, origin, cross, hn]
  obtain ⟨r, hr, he⟩ := has_root hn
  have h : Logs z r (r^2*a.regular z.1) (r^2*b.regular z.2) :=
    ⟨hr, he, he.trans hs, (ell_regular hr he (a := a) ha).symm,
      (ell_regular hr (he.trans hs) (a := b) hb).symm⟩
  have ht := h.transition ha hb
  simp only [theta, sub_self, zero_mul, map_zero, zero_add] at ht
  rw [ht, cross, ← he]
  congr 1
  ring

lemma Logs.theta_v (h : Logs z r A B) {i : Gauge} (hi : z ∈ i.valid) {n : ℂ}
    (hn : p.q n = 0) : p.q (i.theta z r A (B+n)) = p.q (i.theta z r A B) := by
  cases i with
  | pos a => rw [theta, mul_add, map_add, q_mul (h.left (a := a) hi) hn, add_zero, theta]
  | neg => rfl

lemma Logs.theta_h (h : Logs z r A B) {i : Gauge} (hi : z ∈ i.valid) {m : ℂ}
    (hm : p.q m = 0) : p.q (i.theta z r (A+m) B) = p.q (i.theta z r A B) + p.q (m*B) := by
  cases i with
  | pos a =>
    rw [theta, theta, add_sub_right_comm, add_mul, map_add]
  | neg b =>
    have hq := q_mul hm (h.right (b := b) hi)
    rw [mul_sub, map_sub, sub_eq_zero] at hq
    rw [theta, theta, add_mul, map_add, hq]

end Quartic.Gauge

end Cotangent

end

/-!
# Symmetric differentials from a diagonal cover

The matrix below sends a pair of column vectors a,b to the coordinates
12 vⱼ Hⱼ(a) − xⱼ Hⱼ(b). At a tangent vector of our cover its kernel
contains (t,w). Multiplication by xⱼ¹¹ turns each row into evaluation
of a quadric, including at the branch divisor.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix

abbrev I := Fin 5
abbrev J := Fin 17
abbrev D := I ⊕ I
abbrev V := I → ℂ
abbrev W := J → ℂ
abbrev U := D → ℂ
abbrev Arrangement := Matrix J I ℂ
abbrev Frame := Matrix D J ℂ

def joined (a b : V) : U := Sum.elim a b

def top (A : V) : U := joined A 0

def pencil (H : Arrangement) (x v : W) : Matrix J D ℂ :=
  Matrix.of fun j => joined ((12 * v j) • H j) ((-x j) • H j)

def formMatrix (e : D) (L : Frame) (H : Arrangement) (x v : W) (A : V) :
    Matrix D D ℂ :=
  (L * pencil H x v).updateRow e (top A)

def Equations (H : Arrangement) (x v : W) (t w : V) : Prop :=
  ∀ j, H j ⬝ᵥ t = x j ^ 12 ∧ H j ⬝ᵥ w = 12 * x j ^ 11 * v j

def Separates (H : Arrangement) : Prop :=
  ∀ w a t b : V, (∀ j, (H j ⬝ᵥ w) * (H j ⬝ᵥ a) = (H j ⬝ᵥ t) * (H j ⬝ᵥ b)) →
    ∀ A : V, (A ⬝ᵥ w) * (A ⬝ᵥ a) = (A ⬝ᵥ t) * (A ⬝ᵥ b)

variable {H : Arrangement} {x v : W} {t w A B : V}

lemma joined_eta (u : U) : joined (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by
  funext k
  cases k <;> rfl

lemma joined_dot (a b t w : V) :
    joined a b ⬝ᵥ joined t w = a ⬝ᵥ t + b ⬝ᵥ w := by
  simp [dotProduct, Fintype.sum_sum_type, joined]

lemma top_dot (A t w : V) : top A ⬝ᵥ joined t w = A ⬝ᵥ t := by
  rw [top, joined_dot, zero_dotProduct, add_zero]

lemma pencil_apply (H : Arrangement) (x v : W) (a b : V) (j : J) :
    (pencil H x v *ᵥ joined a b) j =
      12 * v j * (H j ⬝ᵥ a) - x j * (H j ⬝ᵥ b) := by
  change joined _ _ ⬝ᵥ joined a b = _
  rw [joined_dot, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

lemma pencil_annihilates (hr : Equations H x v t w) : pencil H x v *ᵥ joined t w = 0 := by
  funext j
  rw [pencil_apply, (hr j).1, (hr j).2, Pi.zero_apply]
  ring

lemma pencil_quadric (hs : Separates H) (hr : Equations H x v t w)
    {a b : V} (hz : pencil H x v *ᵥ joined a b = 0) :
    ∀ C : V, (C ⬝ᵥ w) * (C ⬝ᵥ a) = (C ⬝ᵥ t) * (C ⬝ᵥ b) := by
  apply hs
  intro j
  have hj := congrFun hz j
  rw [pencil_apply, Pi.zero_apply] at hj
  rw [(hr j).1, (hr j).2]
  linear_combination x j ^ 11 * hj

/-- The extra equation A(a) = 0 kills the residual one-dimensional kernel. -/
lemma pencil_kernel_aux (hs : Separates H) (hr : Equations H x v t w)
    (ht : A ⬝ᵥ t = 1) (hw : A ⬝ᵥ w = 0) (hn : w ≠ 0)
    {a b : V} (ha : A ⬝ᵥ a = 0) (hz : pencil H x v *ᵥ joined a b = 0) :
    a = 0 ∧ b = 0 := by
  have h := pencil_quadric hs hr hz
  have hAb : A ⬝ᵥ b = 0 := by
    simpa [ht, hw, eq_comm] using h A
  have hb : ∀ C : V, C ⬝ᵥ b = 0 := by
    intro C
    have hc := h (C + A)
    simp only [add_dotProduct, ha, hAb, ht, hw, add_zero] at hc
    linear_combination h C - hc
  have hp (C : V) : (C ⬝ᵥ w) * (C ⬝ᵥ a) = 0 := by
    rw [h, hb, mul_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  let B : V := Pi.single i 1
  have hB : B ⬝ᵥ w ≠ 0 := by simpa [B, single_dotProduct] using hi
  have hBa := (mul_eq_zero.mp (hp B)).resolve_left hB
  have hCa (C : V) : C ⬝ᵥ a = 0 := by
    apply (mul_eq_zero.mp (show (B ⬝ᵥ w) * (C ⬝ᵥ a) = 0 from ?_)).resolve_left hB
    have hbc := hp (B + C)
    rw [add_dotProduct, add_dotProduct, hBa, zero_add] at hbc
    linear_combination hbc - hp C
  constructor
  · funext j
    simpa [single_dotProduct] using hCa (Pi.single j 1)
  · funext j
    simpa [single_dotProduct] using hb (Pi.single j 1)

lemma pencil_kernel (hs : Separates H) (hr : Equations H x v t w)
    (ht : A ⬝ᵥ t = 1) (hw : A ⬝ᵥ w = 0) (hn : w ≠ 0)
    {u : U} (ha : top A ⬝ᵥ u = 0) (hz : pencil H x v *ᵥ u = 0) : u = 0 := by
  rw [← joined_eta u] at ha hz ⊢
  rw [top_dot] at ha
  obtain ⟨ha', hb'⟩ := pencil_kernel_aux hs hr ht hw hn ha hz
  rw [ha', hb']
  funext k
  cases k <;> rfl

def rowMap (r : U) : U →ₗ[ℂ] ℂ where
  toFun := fun u => r ⬝ᵥ u
  map_add' := dotProduct_add r
  map_smul' := fun c u => dotProduct_smul c r u

/-- Choose nine linear combinations of the pencil rows, keeping the specified
normalizing row. This avoids making any choice of a particular nonzero minor. -/
lemma frame_of_injective (M : Matrix J D ℂ) (r : U) (hne : r ≠ 0)
    (hinj : ∀ u : U, r ⬝ᵥ u = 0 → M *ᵥ u = 0 → u = 0) :
    ∃ (e : D) (L : Frame), ((L * M).updateRow e r).det ≠ 0 := by
  let f := (rowMap r).prod M.toLin'
  have hf : LinearMap.ker f = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr (fun u hu => hinj u ?_ ?_)
    · exact congrArg Prod.fst hu
    · exact congrArg Prod.snd hu
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  let L : Frame := LinearMap.toMatrix' (g.comp (LinearMap.inr ℂ ℂ W))
  have hL (u : U) (hu : r ⬝ᵥ u = 0) : (L * M) *ᵥ u = u := by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearMap.inr_apply]
    have hfu : f u = (0, M *ᵥ u) := Prod.ext hu rfl
    rw [← hfu, ← LinearMap.comp_apply, hg, LinearMap.id_apply]
  obtain ⟨e, he⟩ := Function.ne_iff.mp hne
  refine ⟨e, L, fun hd => ?_⟩
  obtain ⟨u, hu, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [updateRow_mulVec] at hz
  have hru : r ⬝ᵥ u = 0 := by simpa using congrFun hz e
  rw [hL u hru] at hz
  have ho (k : D) (hk : k ≠ e) : u k = 0 := by
    simpa [Function.update_of_ne hk] using congrFun hz k
  have heq : r ⬝ᵥ u = r e * u e := by
    exact Finset.sum_eq_single e (fun k _ hk => by rw [ho k hk, mul_zero])
      (fun h => (h (Finset.mem_univ e)).elim)
  rw [heq] at hru
  apply hu
  funext k
  by_cases hk : k = e
  · subst k
    exact (mul_eq_zero.mp hru).resolve_left he
  · exact ho k hk

theorem formMatrix_nonzero (hs : Separates H) (hr : Equations H x v t w)
    (ht : A ⬝ᵥ t = 1) (hw : A ⬝ᵥ w = 0) (hn : w ≠ 0) :
    ∃ (e : D) (L : Frame), (formMatrix e L H x v A).det ≠ 0 := by
  have htop : top A ≠ 0 := by
    intro h
    have h' := (top_dot A t w).trans ht
    rw [h, zero_dotProduct] at h'
    exact zero_ne_one h'
  exact frame_of_injective (pencil H x v) (top A) htop
    (fun _ ha hz => pencil_kernel hs hr ht hw hn ha hz)

lemma formMatrix_change_row (hr : Equations H x v t w) (ht : A ⬝ᵥ t = 1)
    (e : D) (L : Frame) (B : V) :
    (formMatrix e L H x v B).det = (B ⬝ᵥ t) * (formMatrix e L H x v A).det := by
  let r := top B + (-(B ⬝ᵥ t)) • top A
  have hrw : r ⬝ᵥ joined t w = 0 := by
    unfold r
    rw [add_dotProduct, smul_dotProduct, top_dot, top_dot,
      ht, smul_eq_mul, mul_one, add_neg_cancel]
  have hn : joined t w ≠ 0 := by
    intro h
    have hh := (top_dot A t w).trans ht
    rw [h, dotProduct_zero] at hh
    exact zero_ne_one hh
  have hd : ((L * pencil H x v).updateRow e r).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨joined t w, hn, ?_⟩
    rw [updateRow_mulVec, ← mulVec_mulVec, pencil_annihilates hr, mulVec_zero, hrw]
    exact Function.update_eq_self e (0 : U)
  unfold r at hd
  rw [det_updateRow_add, det_updateRow_smul, neg_mul, ← sub_eq_add_neg] at hd
  exact sub_eq_zero.mp hd

def shear (c : ℂ) : Matrix D D ℂ :=
  fromBlocks 1 0 ((-12 * c) • (1 : Matrix I I ℂ)) 1

lemma shear_det (c : ℂ) : (shear c).det = 1 := by
  rw [shear, det_fromBlocks_zero₁₂, det_one, one_mul]

lemma shear_apply (a b : V) (c : ℂ) :
    (joined a b) ᵥ* shear c = joined (a + (-12 * c) • b) b := by
  simp only [shear, joined, vecMul_fromBlocks, Sum.elim_comp_inl, Sum.elim_comp_inr,
    vecMul_one, vecMul_zero, vecMul_smul, zero_add]

lemma pencil_shear (H : Arrangement) (x v : W) (c : ℂ) :
    pencil H x (v + c • x) = pencil H x v * shear c := by
  ext j k
  change _ = (joined ((12 * v j) • H j) ((-x j) • H j) ᵥ* shear c) k
  rw [shear_apply]
  simp only [pencil, Matrix.of_apply]
  cases k <;> simp only [joined, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma formMatrix_shear (e : D) (L : Frame) (H : Arrangement) (x v : W) (A : V) (c : ℂ) :
    (formMatrix e L H x (v + c • x) A).det = (formMatrix e L H x v A).det := by
  have ht : top A ᵥ* shear c = top A := by
    rw [top, shear_apply, smul_zero, add_zero]
  have he : formMatrix e L H x (v + c • x) A = formMatrix e L H x v A * shear c := by
    rw [formMatrix, formMatrix, pencil_shear, updateRow_mul, ht, Matrix.mul_assoc]
  rw [he, det_mul, shear_det, mul_one]

lemma pencil_scale (H : Arrangement) (x v : W) (z : ℂ) :
    pencil H (z • x) (z • v) = z • pencil H x v := by
  ext j k
  cases k <;> simp only [pencil, Matrix.of_apply, joined, Sum.elim_inl, Sum.elim_inr,
    Pi.smul_apply, smul_eq_mul, Matrix.smul_apply] <;> ring

lemma formMatrix_scale (e : D) (L : Frame) (H : Arrangement) (x v : W) (A : V)
    {z : ℂ} (hz : z ≠ 0) :
    (formMatrix e L H (z • x) (z • v) A).det = z ^ 9 * (formMatrix e L H x v A).det := by
  apply mul_left_cancel₀ hz
  have he : (L * pencil H (z • x) (z • v)).updateRow e (z • top A) =
      z • formMatrix e L H x v A := by
    rw [pencil_scale, Matrix.mul_smul, formMatrix]
    ext i j
    by_cases h : i = e
    · subst i
      rw [updateRow_self, Matrix.smul_apply, updateRow_self, Pi.smul_apply]
    · rw [updateRow_ne h, Matrix.smul_apply, Matrix.smul_apply, updateRow_ne h]
  rw [formMatrix, ← det_updateRow_smul, he, det_smul]
  rw [show Fintype.card D = 10 by decide]
  ring

def value (e : D) (L : Frame) (H : Arrangement) (k : J) (x v : W) (A : V) : ℂ :=
  x k ^ 3 * (formMatrix e L H x v A).det

theorem value_invariant (e : D) (L : Frame) (k : J)
    (hr : Equations H x v t w) (ht : A ⬝ᵥ t = 1)
    {z : ℂ} (hz : z ≠ 0) (hB : z ^ 12 * (B ⬝ᵥ t) = 1) (c : ℂ) :
    value e L H k (z • x) (z • v + c • (z • x)) B = value e L H k x v A := by
  rw [value, value, formMatrix_shear, formMatrix_scale e L H x v B hz,
    formMatrix_change_row hr ht, Pi.smul_apply, smul_eq_mul]
  linear_combination x k ^ 3 * (formMatrix e L H x v A).det * hB

end Cotangent.Fermat

end

/-!
# Polynomial representatives of the quartic differentials

We check homogeneity one determinant term at a time. Every surviving term
uses exactly four linear entries from the first five columns and only
constants elsewhere. Holomorphic dependence on the chart point is checked
on each coefficient.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix MvPolynomial
open OMA.S_arxiv_2406_04139

abbrev E := Coordinates 2
abbrev P := MvPolynomial (Fin 2) ℂ
abbrev T := Matrix J (Fin 2) ℂ

def velocity (d : T) (j : J) : P :=
  ∑ i, C (d j i) * X i

def polyMatrix (e : D) (L : Frame) (H : Arrangement) (x : W) (d : T) (A : V) :
    Matrix D D P :=
  Matrix.of fun r => Sum.elim
    (fun i => if r = e then C (A i) else
      ∑ j, C (L r j) * (C 12 * velocity d j * C (H j i)))
    (fun i => if r = e then 0 else
      ∑ j, C (L r j) * (C (-x j) * C (H j i)))

def polynomial (e : D) (L : Frame) (H : Arrangement) (k : J)
    (x : W) (d : T) (A : V) : P :=
  C (x k ^ 3) * (polyMatrix e L H x d A).det

lemma velocity_eval (d : T) (u : E) (j : J) :
    eval u (velocity d j) = (d *ᵥ u) j := by
  simp [velocity, Matrix.mulVec, dotProduct]

lemma polyMatrix_eval (e : D) (L : Frame) (H : Arrangement) (x : W)
    (d : T) (A : V) (u : E) :
    (eval u).mapMatrix (polyMatrix e L H x d A) = formMatrix e L H x (d *ᵥ u) A := by
  ext i k
  by_cases hi : i = e
  · subst i
    cases k <;> simp [formMatrix, polyMatrix, top, joined]
  · cases k <;> simp [formMatrix, polyMatrix, hi, Matrix.mul_apply, pencil, joined, velocity_eval]

lemma polynomial_eval (e : D) (L : Frame) (H : Arrangement) (k : J)
    (x : W) (d : T) (A : V) (u : E) :
    eval u (polynomial e L H k x d A) = value e L H k x (d *ᵥ u) A := by
  rw [polynomial, map_mul, eval_C, RingHom.map_det, polyMatrix_eval]
  rfl

lemma mul_C_hom {q : P} {n : ℕ} (a : ℂ) (hq : q.IsHomogeneous n) :
    (C a * q).IsHomogeneous n := by
  simpa only [zero_add] using (isHomogeneous_C _ a).mul hq

lemma velocity_hom (d : T) (j : J) : (velocity d j).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ (fun i _ => mul_C_hom _ (isHomogeneous_X _ _))

variable (e : D) (L : Frame) (H : Arrangement) (x : W) (d : T) (A : V)

lemma left_hom {r : D} (hr : r ≠ e) (i : I) :
    (polyMatrix e L H x d A r (Sum.inl i)).IsHomogeneous 1 := by
  rw [polyMatrix, Matrix.of_apply, Sum.elim_inl, if_neg hr]
  apply IsHomogeneous.sum
  intro j _
  apply mul_C_hom
  exact (mul_C_hom _ (velocity_hom d j)).mul (isHomogeneous_C _ _)

lemma right_hom (r : D) (i : I) :
    (polyMatrix e L H x d A r (Sum.inr i)).IsHomogeneous 0 := by
  rw [polyMatrix, Matrix.of_apply, Sum.elim_inr]
  split
  · exact isHomogeneous_zero _ _ _
  · exact IsHomogeneous.sum _ _ _ (fun _ _ =>
      mul_C_hom _ (mul_C_hom _ (isHomogeneous_C _ _)))

lemma hom_prod_const {s : Finset I} {f : I → P} {n : ℕ}
    (h : ∀ i ∈ s, (f i).IsHomogeneous n) :
    (∏ i ∈ s, f i).IsHomogeneous (s.card * n) := by
  simpa only [Finset.sum_const, smul_eq_mul] using IsHomogeneous.prod s f (fun _ => n) h

lemma permutation_hom (σ : Equiv.Perm D) :
    (∏ i, polyMatrix e L H x d A (σ i) i).IsHomogeneous 4 := by
  cases hs : σ.symm e with
  | inr i =>
    have h : σ (Sum.inr i) = e := σ.eq_symm_apply.mp hs.symm
    rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inr i)) (by simp [polyMatrix, h])]
    exact isHomogeneous_zero _ _ _
  | inl i =>
    have h : σ (Sum.inl i) = e := σ.eq_symm_apply.mp hs.symm
    have hu : ∀ j ∈ Finset.univ.erase i, σ (Sum.inl j) ≠ e := by
      intro j hj he
      exact (Finset.mem_erase.mp hj).1 (Sum.inl.inj (σ.injective (he.trans h.symm)))
    have hh := hom_prod_const (f := fun j => polyMatrix e L H x d A (σ (Sum.inl j)) (Sum.inl j))
      (s := Finset.univ.erase i) (n := 1)
      (fun j hj => left_hom e L H x d A (hu j hj) j)
    have hl := hom_prod_const (f := fun j => polyMatrix e L H x d A (σ (Sum.inr j)) (Sum.inr j))
      (s := Finset.univ) (n := 0) (fun j _ => right_hom e L H x d A _ j)
    rw [Fintype.prod_sum_type, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h]
    rw [show polyMatrix e L H x d A e (Sum.inl i) = C (A i) by simp [polyMatrix]]
    simpa [I] using (mul_C_hom (A i) hh).mul hl

lemma polynomial_hom (k : J) : (polynomial e L H k x d A).IsHomogeneous 4 := by
  apply mul_C_hom
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  simpa only [map_intCast] using
    mul_C_hom ((Equiv.Perm.sign σ : ℤ) : ℂ) (permutation_hom e L H x d A σ)

/-- Holomorphic dependence of each polynomial coefficient. -/
def Regular (S : Set E) (p : E → P) : Prop :=
  ∀ m : Fin 2 →₀ ℕ, DifferentiableOn ℂ (fun z => coeff m (p z)) S

variable {S : Set E} {p q : E → P}

lemma Regular.const (p : P) : Regular S (fun _ => p) :=
  fun _ => differentiableOn_const _

lemma Regular.constFamily {f : E → ℂ} (h : DifferentiableOn ℂ f S) :
    Regular S (fun z => C (f z)) := by
  intro m
  by_cases hm : 0 = m
  · simpa only [coeff_C, if_pos hm] using h
  · simp only [coeff_C, if_neg hm]
    exact differentiableOn_const _

lemma Regular.mul (hp : Regular S p) (hq : Regular S q) :
    Regular S (fun z => p z * q z) := by
  intro m
  simp only [coeff_mul]
  exact DifferentiableOn.fun_sum (fun i _ => (hp i.1).mul (hq i.2))

lemma Regular.sum {ι : Type} {s : Finset ι} {f : ι → E → P}
    (h : ∀ i ∈ s, Regular S (f i)) : Regular S (fun z => ∑ i ∈ s, f i z) := by
  intro m
  simp only [coeff_sum]
  exact DifferentiableOn.fun_sum (fun i hi => h i hi m)

lemma Regular.prod {ι : Type} {s : Finset ι} {f : ι → E → P}
    (h : ∀ i ∈ s, Regular S (f i)) : Regular S (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Regular.const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma Regular.det {M : E → Matrix D D P}
    (h : ∀ i j, Regular S (fun z => M z i j)) : Regular S (fun z => (M z).det) := by
  simp only [Matrix.det_apply']
  exact Regular.sum (fun σ _ => (Regular.const _).mul (Regular.prod (fun i _ => h (σ i) i)))

variable {χ : E → W} {δ : E → T}
  (hx : ∀ j, DifferentiableOn ℂ (fun z => χ z j) S)
  (hd : ∀ j i, DifferentiableOn ℂ (fun z => δ z j i) S)

include hd in
lemma velocity_regular (j : J) : Regular S (fun z => velocity (δ z) j) := by
  exact Regular.sum (fun i _ => (Regular.constFamily (hd j i)).mul (Regular.const _))

include hx hd in
lemma entry_regular (r k : D) : Regular S (fun z => polyMatrix e L H (χ z) (δ z) A r k) := by
  by_cases h : r = e
  · subst r
    cases k <;> simp only [polyMatrix, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, if_true]
    · exact Regular.const _
    · exact Regular.const _
  cases k with
  | inl i =>
    simp only [polyMatrix, Matrix.of_apply, Sum.elim_inl, if_neg h]
    exact Regular.sum (fun j _ => (Regular.const _).mul
      (((Regular.const _).mul (velocity_regular hd j)).mul (Regular.const _)))
  | inr i =>
    simp only [polyMatrix, Matrix.of_apply, Sum.elim_inr, if_neg h]
    exact Regular.sum (fun j _ => (Regular.const _).mul
      ((Regular.constFamily (hx j).neg).mul (Regular.const _)))

include hx hd in
lemma polynomial_regular (k : J) :
    Regular S (fun z => polynomial e L H k (χ z) (δ z) A) := by
  have hc : DifferentiableOn ℂ (fun z => χ z k ^ 3) S := by
    simp only [pow_succ, pow_zero, one_mul]
    exact ((hx k).mul (hx k)).mul (hx k)
  exact (Regular.constFamily hc).mul
    (Regular.det (M := fun z => polyMatrix e L H (χ z) (δ z) A) (entry_regular e L H A hx hd))

end Cotangent.Fermat

end

/-!
# Descent to the chosen chart atlas

The structure below records the value and derivative of a normalized lift
of a surface to the diagonal cover. Its projection to projective four-space
is an immersion. No compactness or topology of the covering is used here.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix MvPolynomial
open OMA.S_arxiv_2406_04139

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace E Y]
variable {H : Arrangement}

/-- Normalized homogeneous coordinates and their Jacobians in each chart. -/
structure Atlas (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] (H : Arrangement) where
  idx : Y → J
  pos : Y → E → W
  jac : Y → E → T
  pos_diff : ∀ a j, DifferentiableOn ℂ (fun z => pos a z j) (chartAt E a).target
  jac_diff : ∀ a j i, DifferentiableOn ℂ (fun z => jac a z j i) (chartAt E a).target
  normalized : ∀ a z, z ∈ (chartAt E a).target → pos a z (idx a) = 1
  lift : ∀ a z, z ∈ (chartAt E a).target → ∀ u : E, ∃ t w : V,
    Equations H (pos a z) (jac a z *ᵥ u) t w ∧
    H (idx a) ⬝ᵥ w = 0 ∧ (u ≠ 0 → w ≠ 0)
  overlap : ∀ a b y, y ∈ (chartAt E a).source → y ∈ (chartAt E b).source →
    ∀ u : E, ∃ s c : ℂ, s ≠ 0 ∧ pos b (chartAt E b y) = s • pos a (chartAt E a y) ∧
      jac b (chartAt E b y) *ᵥ transitionDerivative (n := 2) a b y u =
        s • (jac a (chartAt E a y) *ᵥ u) + c • (s • pos a (chartAt E a y))

variable (F : Atlas Y H) (e : D) (L : Frame) (k : J)

def Atlas.quartic (a : Y) (z : E) : P :=
  polynomial e L H k (F.pos a z) (F.jac a z) (H (F.idx a))

lemma Atlas.quartic_symm : IsSymmetricDifferential 4 (F.quartic e L k) := by
  refine ⟨fun _ _ _ => polynomial_hom _ _ _ _ _ _ _, ?_, ?_⟩
  · intro a m
    exact polynomial_regular e L H (H (F.idx a)) (F.pos_diff a) (F.jac_diff a) k m
  intro a b y ha hb u
  obtain ⟨t, w, hr, _, _⟩ := F.lift a _ ((chartAt E a).map_source ha) u
  obtain ⟨s, c, hs, hp, hj⟩ := F.overlap a b y ha hb u
  have ht : H (F.idx a) ⬝ᵥ t = 1 := by
    rw [(hr _).1, F.normalized a _ ((chartAt E a).map_source ha), one_pow]
  have hB : s ^ 12 * (H (F.idx b) ⬝ᵥ t) = 1 := by
    have hh := F.normalized b _ ((chartAt E b).map_source hb)
    rw [hp, Pi.smul_apply, smul_eq_mul] at hh
    rw [(hr _).1, ← mul_pow, hh, one_pow]
  rw [Atlas.quartic, Atlas.quartic, polynomial_eval, polynomial_eval, hp, hj]
  exact (value_invariant e L k hr ht hs hB c).symm

include F

/-- A common degree of four suffices for all nonzero tangent vectors. -/
theorem Atlas.quartic_detects (hs : Separates H)
    (a : Y) (z : E) (hz : z ∈ (chartAt E a).target) (u : E) (hu : u ≠ 0) :
    ∃ R : Y → E → P, IsSymmetricDifferential 4 R ∧ eval u (R a z) ≠ 0 := by
  obtain ⟨t, w, hr, hw, hn⟩ := F.lift a z hz u
  have ht : H (F.idx a) ⬝ᵥ t = 1 := by
    rw [(hr _).1, F.normalized a _ hz, one_pow]
  obtain ⟨e, L, hm⟩ := formMatrix_nonzero hs hr ht hw (hn hu)
  refine ⟨_, F.quartic_symm e L (F.idx a), ?_⟩
  rw [Atlas.quartic, polynomial_eval, value, F.normalized a z hz, one_pow, one_mul]
  exact hm

theorem Atlas.weak (hs : Separates H) : HasWeaklySemiampleCotangent Y 2 :=
  ⟨4, by decide, F.quartic_detects hs⟩

end Cotangent.Fermat

end

/-!
# Obtaining the descent data from analytic lifts

This file takes normalized homogeneous coordinates x and t in the chosen
charts. We derive the required tangent equations and transition rules by
differentiation, including the derivative of the projective scale.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix Filter
open OMA.S_arxiv_2406_04139
open scoped Manifold ContDiff Topology

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace E Y]
variable {H : Arrangement}

def jacobian (f : E → W) (z : E) : T :=
  LinearMap.toMatrix' (fderiv ℂ f z).toLinearMap

lemma jacobian_apply (f : E → W) (z u : E) :
    jacobian f z *ᵥ u = fderiv ℂ f z u := by
  rw [jacobian, LinearMap.toMatrix'_mulVec]
  rfl

lemma jacobian_diff {f : E → W} {S : Set E} (h : AnalyticOnNhd ℂ f S)
    (j : J) (i : Fin 2) : DifferentiableOn ℂ (fun z => jacobian f z j i) S := by
  simp only [jacobian, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  exact differentiableOn_pi.mp
    (h.fderiv.differentiableOn.clm_apply (differentiableOn_const (Pi.single i 1))) j

variable {f : E → W} {g : E → V} {z : E}

lemma apply_deriv {F : E → W} (h : DifferentiableAt ℂ F z) (j : J) :
    HasFDerivAt (fun y => F y j) ((ContinuousLinearMap.proj j).comp (fderiv ℂ F z)) z := by
  exact (ContinuousLinearMap.proj j).hasFDerivAt.comp z h.hasFDerivAt

lemma equation_deriv (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (hr : ∀ᶠ y in 𝓝 z, ∀ j, H j ⬝ᵥ g y = f y j ^ 12) (u : E) :
    Equations H (f z) (jacobian f z *ᵥ u) (g z) (fderiv ℂ g z u) := by
  intro j
  refine ⟨hr.self_of_nhds j, ?_⟩
  let L : V →L[ℂ] ℂ := ∑ i, H j i • ContinuousLinearMap.proj i
  have hL (a : V) : L a = H j ⬝ᵥ a := by
    simp [L, dotProduct]
  have hl := L.hasFDerivAt.comp z hg.hasFDerivAt
  have hp := (apply_deriv hf j).pow 12
  have hfun : (L ∘ g) =ᶠ[𝓝 z] (fun y => f y j ^ 12) := by
    filter_upwards [hr] with y hy
    exact (hL _).trans (hy _)
  have he := hl.unique (hp.congr_of_eventuallyEq hfun)
  rw [jacobian_apply, ← hL]
  have hu := DFunLike.congr_fun he u
  simpa [nsmul_eq_mul] using hu

lemma normalized_deriv (hf : DifferentiableAt ℂ f z) (j : J)
    (hn : ∀ᶠ y in 𝓝 z, f y j = 1) (u : E) :
    (jacobian f z *ᵥ u) j = 0 := by
  rw [jacobian_apply]
  have hc : HasFDerivAt (fun y => f y j) (0 : E →L[ℂ] ℂ) z :=
    (hasFDerivAt_const (1 : ℂ) z).congr_of_eventuallyEq hn
  exact DFunLike.congr_fun ((apply_deriv hf j).unique hc) u

/-- Differentiate a projective identification of two lifts. Normalizing one
coordinate makes the scalar function a component of the second lift. -/
lemma scale_deriv {f g : E → W} {ψ : E → E} {ψ' : E →L[ℂ] E} (j : J)
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g (ψ z))
    (hψ : HasFDerivAt ψ ψ' z) (hn : ∀ᶠ y in 𝓝 z, f y j = 1)
    (he : ∀ᶠ y in 𝓝 z, ∃ s : ℂ, s ≠ 0 ∧ g (ψ y) = s • f y) (u : E) :
    ∃ s c : ℂ, s ≠ 0 ∧ g (ψ z) = s • f z ∧
      jacobian g (ψ z) *ᵥ ψ' u = s • (jacobian f z *ᵥ u) + c • (s • f z) := by
  let r := fun y => g (ψ y) j
  have hr : ∀ᶠ y in 𝓝 z, r y ≠ 0 ∧ g (ψ y) = r y • f y := by
    filter_upwards [hn, he] with y hn' he'
    obtain ⟨s, hs, hs'⟩ := he'
    have hh : r y = s := by
      unfold r
      rw [hs', Pi.smul_apply, hn', smul_eq_mul, mul_one]
    rw [hh]
    exact ⟨hs, hs'⟩
  have hh : (g ∘ ψ) =ᶠ[𝓝 z] r • f := hr.mono (fun _ hy => hy.2)
  have hdr : DifferentiableAt ℂ r z :=
    ((apply_deriv hg j).comp z hψ).differentiableAt
  have hl := hg.hasFDerivAt.comp z hψ
  have hq := (hdr.hasFDerivAt.smul hf.hasFDerivAt).congr_of_eventuallyEq hh
  have hnz := hr.self_of_nhds.1
  refine ⟨r z, fderiv ℂ r z u / r z, hnz, hr.self_of_nhds.2, ?_⟩
  rw [jacobian_apply, jacobian_apply, smul_smul, div_mul_cancel₀ _ hnz]
  exact DFunLike.congr_fun (hl.unique hq) u

/-- Local normalized lifts of an immersed surface to the diagonal cover. -/
structure Lifts (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] (H : Arrangement) where
  idx : Y → J
  pos : Y → E → W
  base : Y → E → V
  analytic : ∀ a, AnalyticOnNhd ℂ (pos a) (chartAt E a).target
  diff : ∀ a, DifferentiableOn ℂ (base a) (chartAt E a).target
  normalized : ∀ a z, z ∈ (chartAt E a).target → pos a z (idx a) = 1
  equation : ∀ a z, z ∈ (chartAt E a).target → ∀ j, H j ⬝ᵥ base a z = pos a z j ^ 12
  immersion : ∀ a z, z ∈ (chartAt E a).target → Function.Injective (fderiv ℂ (base a) z)
  projective : ∀ a b y, y ∈ (chartAt E a).source → y ∈ (chartAt E b).source →
    ∃ s : ℂ, s ≠ 0 ∧ pos b (chartAt E b y) = s • pos a (chartAt E a y)

variable (F : Lifts Y H)

lemma Lifts.tangent (a : Y) (z : E) (hz : z ∈ (chartAt E a).target) (u : E) :
    ∃ t w : V, Equations H (F.pos a z) (jacobian (F.pos a) z *ᵥ u) t w ∧
      H (F.idx a) ⬝ᵥ w = 0 ∧ (u ≠ 0 → w ≠ 0) := by
  have hs := (chartAt E a).open_target.mem_nhds hz
  have hf := (F.analytic a z hz).differentiableAt
  have hg := (F.diff a).differentiableAt hs
  have he : ∀ᶠ y in 𝓝 z, ∀ j, H j ⬝ᵥ F.base a y = F.pos a y j ^ 12 := by
    filter_upwards [hs] with y hy using F.equation a y hy
  have hn : ∀ᶠ y in 𝓝 z, F.pos a y (F.idx a) = 1 := by
    filter_upwards [hs] with y hy using F.normalized a y hy
  have hr := equation_deriv hf hg he u
  refine ⟨_, _, hr, ?_, ?_⟩
  · rw [(hr _).2, normalized_deriv hf _ hn, mul_zero]
  · intro hu hw
    exact hu (F.immersion a z hz (hw.trans (map_zero _).symm))

lemma Lifts.nearby {a b y : Y} (ha : y ∈ (chartAt E a).source)
    (hb : y ∈ (chartAt E b).source) :
    ∀ᶠ z in 𝓝 (chartAt E a y), ∃ s : ℂ, s ≠ 0 ∧
      F.pos b (chartAt E b ((chartAt E a).symm z)) = s • F.pos a z := by
  have ht := (chartAt E a).map_source ha
  have hu : ∀ᶠ z in 𝓝 (chartAt E a y), (chartAt E a).symm z ∈ (chartAt E b).source := by
    apply ((chartAt E a).continuousAt_symm ht).preimage_mem_nhds
    rw [(chartAt E a).left_inv ha]
    exact (chartAt E b).open_source.mem_nhds hb
  filter_upwards [(chartAt E a).open_target.mem_nhds ht, hu] with z hz hz'
  have he := F.projective a b _ ((chartAt E a).map_target hz) hz'
  rwa [(chartAt E a).right_inv hz] at he

variable [IsManifold (ComplexModel 2) ω Y]

private lemma transition_deriv {a b y : Y} (ha : y ∈ (chartAt E a).source)
    (hb : y ∈ (chartAt E b).source) :
    HasFDerivAt (fun z => chartAt E b ((chartAt E a).symm z))
      (transitionDerivative (n := 2) a b y) (chartAt E a y) := by
  let M := ComplexModel 2
  have ht : extChartAt M a y ∈ ((extChartAt M a).symm ≫ extChartAt M b).source := by
    have hu : y ∈ (extChartAt M a).source := by simpa only [extChartAt_source] using ha
    refine ⟨(extChartAt M a).map_source hu, ?_⟩
    change (extChartAt M a).symm (extChartAt M a y) ∈ (extChartAt M b).source
    rw [(extChartAt M a).left_inv hu]
    simpa only [extChartAt_source] using hb
  have h := contDiffWithinAt_ext_coord_change (I := M) (n := ω) b a ht
  have hu : Set.range ⇑M = Set.univ := Set.range_id
  rw [hu, contDiffWithinAt_univ] at h
  exact (h.differentiableAt (by simp)).hasFDerivAt

def Lifts.atlas : Atlas Y H where
  idx := F.idx
  pos := F.pos
  jac := fun a => jacobian (F.pos a)
  pos_diff := fun a => differentiableOn_pi.mp (F.analytic a).differentiableOn
  jac_diff := fun a => jacobian_diff (F.analytic a)
  normalized := F.normalized
  lift := F.tangent
  overlap := by
    intro a b y ha hb u
    have ht := (chartAt E a).map_source ha
    have hf := (F.analytic a _ ht).differentiableAt
    have hg : DifferentiableAt ℂ (F.pos b) (chartAt E b ((chartAt E a).symm (chartAt E a y))) := by
      rw [(chartAt E a).left_inv ha]
      exact (F.analytic b _ ((chartAt E b).map_source hb)).differentiableAt
    have hn : ∀ᶠ z in 𝓝 (chartAt E a y), F.pos a z (F.idx a) = 1 := by
      filter_upwards [(chartAt E a).open_target.mem_nhds ht] with z hz using F.normalized a z hz
    have h := scale_deriv (F.idx a) hf hg (transition_deriv ha hb) hn (F.nearby ha hb) u
    rwa [(chartAt E a).left_inv ha] at h

include F in
theorem Lifts.weak (hs : Separates H) : HasWeaklySemiampleCotangent Y 2 :=
  F.atlas.weak hs

end Cotangent.Fermat

end

/-!
# An explicit arrangement separating quadrics

Use the five positive integers 1, 2, 3, 5, 7. Their fifteen unordered
products are distinct. At the j-th row the entries are their j-th powers.
Vandermonde interpolation then writes any quadratic evaluation as a linear
combination of the evaluations at the first fifteen rows.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix
open OMA.S_arxiv_2406_04139
open scoped ContDiff

def bases : I → ℕ := ![1, 2, 3, 5, 7]

def explicit : Arrangement := Matrix.of fun j i => (bases i : ℂ) ^ (j : ℕ)

def pairs : Fin 15 → I × I :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3),
    (1, 4), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4)]

def node (k : Fin 15) : ℕ := bases (pairs k).1 * bases (pairs k).2

lemma pairs_cover : ∀ i j : I, ∃ k, pairs k = (i,j) ∨ pairs k = (j,i) := by
  decide

lemma nodes_distinct : Function.Injective node := by
  unfold Function.Injective
  decide

lemma vandermonde_surjective :
    Function.Surjective (vandermonde (fun k => (node k : ℂ))).mulVec := by
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_vandermonde_ne_zero_iff]
  exact fun _ _ h => nodes_distinct (Nat.cast_injective h)

def rowIndex (k : Fin 15) : J := k.castLE (by decide)

lemma interpolates (A : V) :
    ∃ c : Fin 15 → ℂ, ∀ i j : I,
      A i * A j = ∑ n, c n * (explicit (rowIndex n) i * explicit (rowIndex n) j) := by
  obtain ⟨c, hc⟩ := vandermonde_surjective (fun k => A (pairs k).1 * A (pairs k).2)
  have he (k : Fin 15) : A (pairs k).1 * A (pairs k).2 =
      ∑ n, c n * (explicit (rowIndex n) (pairs k).1 * explicit (rowIndex n) (pairs k).2) := by
    refine (congrFun hc k).symm.trans ?_
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro n _
    rw [Matrix.vandermonde_apply, node, Nat.cast_mul, mul_pow, mul_comm]
    rfl
  refine ⟨c, fun i j => ?_⟩
  obtain ⟨k, hk | hk⟩ := pairs_cover i j
  · simpa only [hk] using he k
  · simpa only [hk, mul_comm (A j) (A i),
      mul_comm (explicit _ j) (explicit _ i)] using he k

lemma quadric_expand (A a b : V) :
    (A ⬝ᵥ a) * (A ⬝ᵥ b) = ∑ i, ∑ j, (A i * A j) * (a i * b j) := by
  rw [dotProduct, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma interpolates_product (A : V) (c : Fin 15 → ℂ)
    (hc : ∀ i j : I, A i * A j =
      ∑ n, c n * (explicit (rowIndex n) i * explicit (rowIndex n) j)) (a b : V) :
    (A ⬝ᵥ a) * (A ⬝ᵥ b) = ∑ n, c n *
      ((explicit (rowIndex n) ⬝ᵥ a) * (explicit (rowIndex n) ⬝ᵥ b)) := by
  rw [quadric_expand]
  simp_rw [hc, Finset.sum_mul]
  simp_rw [quadric_expand, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_assoc _ _ _

theorem explicit_separates : Separates explicit := by
  intro w a t b h A
  obtain ⟨c, hc⟩ := interpolates A
  rw [interpolates_product A c hc, interpolates_product A c hc]
  exact Finset.sum_congr rfl (fun n _ => congrArg (c n * ·) (h _))

/-- The diagonal cover defined by this numerical arrangement needs no
further assumption on the quadrics in its tangent-separation theorem. -/
theorem weak_of_explicit {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold (ComplexModel 2) ω Y] (F : Lifts Y explicit) :
    HasWeaklySemiampleCotangent Y 2 :=
  F.weak explicit_separates

end Cotangent.Fermat

end

/-!
# General position on the initial plane

Eliminate coordinates 0 and 1 using the two equations cutting out the
plane. This leaves integer rows with three coordinates. All determinants
are checked in the kernel.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix

abbrev A16 := Fin 16
abbrev Plane := Fin 3 → ℂ

def delta (d : ℤ) (j : ℕ) : ℤ := d ^ j - d ^ 16

def sumDelta (d : ℤ) : ℤ := delta d 0 + delta d 1 + delta d 2 + delta d 3

def reduced (j : A16) (d : ℤ) : ℤ :=
  sumDelta 2 * delta d j - sumDelta d * delta 2 j

def area (i j k : A16) : ℤ :=
  reduced i 3 * (reduced j 5 * reduced k 7 - reduced j 7 * reduced k 5)
    - reduced i 5 * (reduced j 3 * reduced k 7 - reduced j 7 * reduced k 3)
    + reduced i 7 * (reduced j 3 * reduced k 5 - reduced j 5 * reduced k 3)

lemma area_ne_ordered :
    ∀ i j k : A16, i < j → j < k → area i j k ≠ 0 := by
  decide +kernel

lemma area_swap₁₂ (i j k : A16) : area i j k = -area j i k := by
  unfold area
  ring

lemma area_swap₂₃ (i j k : A16) : area i j k = -area i k j := by
  unfold area
  ring

lemma area_ne (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    area i j k ≠ 0 := by
  rcases lt_or_gt_of_ne hij with h₁ | h₁
  · rcases lt_or_gt_of_ne hjk with h₂ | h₂
    · exact area_ne_ordered i j k h₁ h₂
    · rw [area_swap₂₃, neg_ne_zero]
      rcases lt_or_gt_of_ne hik with h₃ | h₃
      · exact area_ne_ordered i k j h₃ h₂
      · rw [area_swap₁₂, neg_ne_zero]
        exact area_ne_ordered k i j h₃ h₁
  · rw [area_swap₁₂, neg_ne_zero]
    rcases lt_or_gt_of_ne hik with h₂ | h₂
    · exact area_ne_ordered j i k h₁ h₂
    · rw [area_swap₂₃, neg_ne_zero]
      rcases lt_or_gt_of_ne hjk with h₃ | h₃
      · exact area_ne_ordered j k i h₃ h₂
      · rw [area_swap₁₂, neg_ne_zero]
        exact area_ne_ordered k j i h₃ h₁

variable (K : Type*) [Field K]

def planeRow (i : A16) : Fin 3 → K :=
  ![(reduced i 3 : K), (reduced i 5 : K), (reduced i 7 : K)]

def planeMatrix (i j k : A16) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![planeRow K i, planeRow K j, planeRow K k]

lemma plane_det (i j k : A16) :
    (planeMatrix K i j k).det = (area i j k : K) := by
  rw [Matrix.det_fin_three]
  simp [planeMatrix, planeRow, area]
  ring

lemma plane_apply (i j k : A16) (t : Fin 3 → K) :
    planeMatrix K i j k *ᵥ t = ![planeRow K i ⬝ᵥ t, planeRow K j ⬝ᵥ t, planeRow K k ⬝ᵥ t] := by
  funext r
  fin_cases r <;> rfl

variable [CharZero K]

lemma plane_unit (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsUnit (planeMatrix K i j k) := by
  rw [Matrix.isUnit_iff_isUnit_det, plane_det, isUnit_iff_ne_zero]
  exact Int.cast_ne_zero.mpr (area_ne i j k hij hik hjk)

theorem plane_surjective (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Surjective (fun t : Fin 3 → K =>
      ![planeRow K i ⬝ᵥ t, planeRow K j ⬝ᵥ t, planeRow K k ⬝ᵥ t]) := by
  intro u
  obtain ⟨t, ht⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (plane_unit K i j k hij hik hjk) u
  exact ⟨t, (plane_apply K i j k t).symm.trans ht⟩

theorem plane_injective (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Injective (fun t : Fin 3 → K =>
      ![planeRow K i ⬝ᵥ t, planeRow K j ⬝ᵥ t, planeRow K k ⬝ᵥ t]) := by
  intro t u he
  apply Matrix.mulVec_injective_iff_isUnit.mpr (plane_unit K i j k hij hik hjk)
  rw [plane_apply, plane_apply]
  exact he

lemma planeRow_complex (i : A16) (j : Fin 3) : (planeRow ℝ i j : ℂ) = planeRow ℂ i j := by
  fin_cases j <;> simp [planeRow]

end Cotangent.Fermat

end

/-!
# Explicit linear coordinates on the base plane

The initial surface projects to the plane cut out by row 16 and by
the sum of rows 0 through 3. On this plane the three final coordinates
are free, and the remaining linear forms reduce to the integer rows
already checked for general position.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix

def row (j : J) (t : V) : ℂ := explicit j ⬝ᵥ t

def ell (t : V) : ℂ := row 0 t + row 1 t + row 2 t + row 3 t

def lastThree (t : V) : Plane := ![t 2, t 3, t 4]

def scale : ℂ := (sumDelta 2 : ℂ)

lemma scale_ne : scale ≠ 0 := by
  apply Int.cast_ne_zero.mpr
  decide

lemma row_formula (j : J) (t : V) :
    row j t = t 0 + (2 : ℂ) ^ (j : ℕ) * t 1 + (3 : ℂ) ^ (j : ℕ) * t 2 +
      (5 : ℂ) ^ (j : ℕ) * t 3 + (7 : ℂ) ^ (j : ℕ) * t 4 := by
  simp [row, explicit, bases, dotProduct, Fin.sum_univ_five, I]

lemma row_sub (j : A16) (t : V) :
    row j.castSucc t - row 16 t =
      (delta 2 j : ℂ) * t 1 + (delta 3 j : ℂ) * t 2 +
      (delta 5 j : ℂ) * t 3 + (delta 7 j : ℂ) * t 4 := by
  rw [row_formula, row_formula]
  simp [delta]
  ring

lemma ell_sub (t : V) :
    ell t - 4 * row 16 t = scale * t 1 + (sumDelta 3 : ℂ) * t 2 +
      (sumDelta 5 : ℂ) * t 3 + (sumDelta 7 : ℂ) * t 4 := by
  have he : ell t - 4 * row 16 t =
      (row (0 : A16).castSucc t - row 16 t) + (row (1 : A16).castSucc t - row 16 t) +
      (row (2 : A16).castSucc t - row 16 t) + (row (3 : A16).castSucc t - row 16 t) := by
    change ell t - 4 * row 16 t = (row 0 t - row 16 t) + (row 1 t - row 16 t) +
      (row 2 t - row 16 t) + (row 3 t - row 16 t)
    unfold ell
    ring
  rw [he]
  simp only [row_sub, scale, sumDelta, Int.cast_add, show ((0 : A16) : ℕ) = 0 by rfl,
    show ((1 : A16) : ℕ) = 1 by rfl, show ((2 : A16) : ℕ) = 2 by rfl,
    show ((3 : A16) : ℕ) = 3 by rfl]
  ring

lemma plane_identity (j : A16) (t : V) :
    planeRow ℂ j ⬝ᵥ lastThree t =
      scale * (row j.castSucc t - row 16 t) - (delta 2 j : ℂ) * (ell t - 4 * row 16 t) := by
  rw [row_sub, ell_sub]
  rw [dotProduct, Fin.sum_univ_three]
  change (reduced j 3 : ℂ) * t 2 + (reduced j 5 : ℂ) * t 3 + (reduced j 7 : ℂ) * t 4 = _
  simp only [reduced, scale, Int.cast_mul, Int.cast_sub]
  ring

lemma on_plane {t : V} (h₁ : row 16 t = 0) (h₂ : ell t = 0) (j : A16) :
    planeRow ℂ j ⬝ᵥ lastThree t = scale * row j.castSucc t := by
  rw [plane_identity, h₁, h₂]
  ring

/-- The two eliminated coordinates can also be recovered for prescribed
values of row 16 and of the row sum. -/
def liftedOne (r s : ℂ) (u : Plane) : ℂ :=
  (s - 4 * r - (sumDelta 3 : ℂ) * u 0 - (sumDelta 5 : ℂ) * u 1 - (sumDelta 7 : ℂ) * u 2) / scale

def lifted (r s : ℂ) (u : Plane) : V :=
  ![r - 2 ^ 16 * liftedOne r s u - 3 ^ 16 * u 0 - 5 ^ 16 * u 1 - 7 ^ 16 * u 2,
    liftedOne r s u, u 0, u 1, u 2]

lemma lastThree_lifted (r s : ℂ) (u : Plane) : lastThree (lifted r s u) = u := by
  funext k
  fin_cases k <;> rfl

lemma row_lifted (r s : ℂ) (u : Plane) : row 16 (lifted r s u) = r := by
  rw [row_formula]
  change r - 2 ^ 16 * liftedOne r s u - 3 ^ 16 * u 0 - 5 ^ 16 * u 1 - 7 ^ 16 * u 2 +
    2 ^ 16 * liftedOne r s u + 3 ^ 16 * u 0 + 5 ^ 16 * u 1 + 7 ^ 16 * u 2 = r
  ring

lemma ell_lifted (r s : ℂ) (u : Plane) : ell (lifted r s u) = s := by
  have he := ell_sub (lifted r s u)
  rw [row_lifted] at he
  have hc : scale * liftedOne r s u =
      s - 4 * r - (sumDelta 3 : ℂ) * u 0 - (sumDelta 5 : ℂ) * u 1 - (sumDelta 7 : ℂ) * u 2 :=
    mul_div_cancel₀ _ scale_ne
  change ell (lifted r s u) - 4 * r = scale * liftedOne r s u +
    (sumDelta 3 : ℂ) * u 0 + (sumDelta 5 : ℂ) * u 1 + (sumDelta 7 : ℂ) * u 2 at he
  rw [hc] at he
  linear_combination he

lemma lifted_lastThree (t : V) : lifted (row 16 t) (ell t) (lastThree t) = t := by
  have he : liftedOne (row 16 t) (ell t) (lastThree t) = t 1 := by
    unfold liftedOne
    apply (div_eq_iff scale_ne).mpr
    change ell t - 4 * row 16 t - (sumDelta 3 : ℂ) * t 2 -
      (sumDelta 5 : ℂ) * t 3 - (sumDelta 7 : ℂ) * t 4 = t 1 * scale
    rw [ell_sub]
    ring
  unfold lifted
  rw [he]
  funext k
  fin_cases k
  · change row 16 t - 2 ^ 16 * t 1 - 3 ^ 16 * t 2 - 5 ^ 16 * t 3 - 7 ^ 16 * t 4 = t 0
    rw [row_formula, show ((16 : J) : ℕ) = 16 by rfl]
    ring
  all_goals rfl

def demanded (i : A16) (r s y : ℂ) := scale * (y - r) - (delta 2 i : ℂ) * (s - 4 * r)

lemma demand_iff (i : A16) (r s y : ℂ) (u : Plane) :
    planeRow ℂ i ⬝ᵥ u = demanded i r s y ↔ row i.castSucc (lifted r s u) = y := by
  have he := plane_identity i (lifted r s u)
  rw [lastThree_lifted, row_lifted, ell_lifted] at he
  rw [he, demanded, sub_left_inj, mul_right_inj' scale_ne, sub_left_inj]

theorem five_surjective (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (r s a b c : ℂ) : ∃ t : V, row 16 t = r ∧ ell t = s ∧
      row i.castSucc t = a ∧ row j.castSucc t = b ∧ row k.castSucc t = c := by
  obtain ⟨u, hu⟩ := plane_surjective ℂ i j k hij hik hjk
    ![demanded i r s a, demanded j r s b, demanded k r s c]
  refine ⟨lifted r s u, row_lifted _ _ _, ell_lifted _ _ _,
    (demand_iff _ _ _ _ _).mp ?_, (demand_iff _ _ _ _ _).mp ?_, (demand_iff _ _ _ _ _).mp ?_⟩
  · exact congrFun hu 0
  · exact congrFun hu 1
  · exact congrFun hu 2

theorem five_injective (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {t w : V} (hr : row 16 t = row 16 w) (hs : ell t = ell w)
    (ha : row i.castSucc t = row i.castSucc w) (hb : row j.castSucc t = row j.castSucc w)
    (hc : row k.castSucc t = row k.castSucc w) : t = w := by
  have he : lastThree t = lastThree w := by
    apply plane_injective ℂ i j k hij hik hjk
    simp only [plane_identity, hr, hs, ha, hb, hc]
  calc
    t = lifted (row 16 t) (ell t) (lastThree t) := (lifted_lastThree _).symm
    _ = lifted (row 16 w) (ell w) (lastThree w) := by rw [he, hr, hs]
    _ = w := lifted_lastThree _

theorem five_zero (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {t : V} (hr : row 16 t = 0) (hs : ell t = 0)
    (ha : row i.castSucc t = 0) (hb : row j.castSucc t = 0)
    (hc : row k.castSucc t = 0) : t = 0 := by
  apply five_injective i j k hij hik hjk
  · simpa [row] using hr
  · simpa [ell, row] using hs
  · simpa [row] using ha
  · simpa [row] using hb
  · simpa [row] using hc

end Cotangent.Fermat

end

/-!
# Signs on the real parameter rectangle

Cramer's rule with rows 0, 1, 2 of the reduced plane gives a single
affine expression for each remaining coordinate. The exact integer
inequalities suffice on the whole closed rectangle.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix Set

lemma area012_neg : area 0 1 2 < 0 := by decide +kernel

lemma rectangle_signs : ∀ j : A16, 4 ≤ j.val →
    0 < area j 1 2 ∧ 0 < area 0 1 j ∧
    area 0 j 2 < area j 1 2 ∧ area 0 j 2 < area 0 1 j := by
  decide +kernel

def tripleDet (p q r : Plane) := (Matrix.of ![p,q,r]).det

lemma triple_relation (a b c d t : Plane) :
    tripleDet a b c * (d ⬝ᵥ t) =
      tripleDet d b c * (a ⬝ᵥ t) + tripleDet a d c * (b ⬝ᵥ t) +
      tripleDet a b d * (c ⬝ᵥ t) := by
  simp [tripleDet, det_fin_three, dotProduct, Fin.sum_univ_three]
  ring

lemma row_relation (j : A16) (v : V) (hr : row 16 v = 0) (hs : ell v = 0) :
    (area 0 1 2 : ℂ) * row j.castSucc v =
      (area j 1 2 : ℂ) * row 0 v + (area 0 j 2 : ℂ) * row 1 v +
      (area 0 1 j : ℂ) * row 2 v := by
  have he := triple_relation (planeRow ℂ 0) (planeRow ℂ 1)
    (planeRow ℂ 2) (planeRow ℂ j) (lastThree v)
  have hd (i j k : A16) :
      tripleDet (planeRow ℂ i) (planeRow ℂ j) (planeRow ℂ k) = (area i j k : ℂ) :=
    plane_det ℂ _ _ _
  simp only [hd, on_plane hr hs] at he
  rw [show (0 : A16).castSucc = (0 : J) by rfl,
    show (1 : A16).castSucc = (1 : J) by rfl,
    show (2 : A16).castSucc = (2 : J) by rfl] at he
  apply mul_left_cancel₀ scale_ne
  linear_combination he

def rectangleValue (j : A16) (t u : ℝ) : ℝ :=
  ((area j 1 2 : ℝ) * t - (area 0 j 2 : ℝ) * u + (area 0 1 j : ℝ) * (1 - t)) /
    (area 0 1 2 : ℝ)

private lemma corner_bound (a b u : ℝ) (ha : 0 < a) (hab : b < a)
    (hu : u ∈ Icc (0 : ℝ) 1) : b * u < a := by
  rcases le_total 0 b with h | h
  · exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hu.2 h) hab
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h hu.1) ha

theorem rectangleValue_negative (j : A16) (hj : 4 ≤ j.val) (t u : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    rectangleValue j t u < 0 := by
  obtain ⟨ha, hc, hba, hbc⟩ := rectangle_signs j hj
  apply div_neg_of_pos_of_neg _ (show (area 0 1 2 : ℝ) < 0 by exact_mod_cast area012_neg)
  have he := corner_bound (area j 1 2) (area 0 j 2) u
    (by exact_mod_cast ha) (by exact_mod_cast hba) hu
  have hf := corner_bound (area 0 1 j) (area 0 j 2) u
    (by exact_mod_cast hc) (by exact_mod_cast hbc) hu
  rcases le_total (area j 1 2 : ℝ) (area 0 1 j : ℝ) with h | h
  · linarith only [he, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht.2)]
  · linarith only [hf, mul_nonneg (sub_nonneg.mpr h) ht.1]

theorem rectangle_formula (j : A16) (v : V) (hr : row 16 v = 0) (hs : ell v = 0)
    (t u : ℝ) (h0 : row 0 v = (t : ℂ)) (h1 : row 1 v = -(u : ℂ))
    (h2 : row 2 v = 1 - (t : ℂ)) : row j.castSucc v = (rectangleValue j t u : ℂ) := by
  have hn : (area 0 1 2 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr area012_neg.ne
  unfold rectangleValue
  push_cast
  rw [eq_div_iff hn, mul_comm, row_relation j v hr hs, h0, h1, h2]
  ring

theorem rectangle_negative (j : A16) (hj : 4 ≤ j.val) (v : V) (hr : row 16 v = 0)
    (hs : ell v = 0) (t u : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h0 : row 0 v = (t : ℂ)) (h1 : row 1 v = -(u : ℂ))
    (h2 : row 2 v = 1 - (t : ℂ)) :
    (row j.castSucc v).re < 0 ∧ (row j.castSucc v).im = 0 := by
  rw [rectangle_formula j v hr hs t u h0 h1 h2]
  exact ⟨rectangleValue_negative j hj t u ht hu, rfl⟩

lemma rectangle_exists (t u : ℂ) :
    ∃ v, row 16 v = 0 ∧ ell v = 0 ∧ row 0 v = t ∧ row 1 v = -u ∧
      row 2 v = 1 - t ∧ row 3 v = u - 1 := by
  obtain ⟨v, hr, hs, h0, h1, h2⟩ := five_surjective 0 1 2
    (by decide) (by decide) (by decide) 0 0 t (-u) (1 - t)
  refine ⟨v, hr, hs, h0, h1, h2, ?_⟩
  change row 0 v = t at h0
  change row 1 v = -u at h1
  change row 2 v = 1 - t at h2
  rw [ell, h0, h1, h2] at hs
  linear_combination hs

end Cotangent.Fermat

end

/-!
# The two moving equations and their derivatives

The first equation is linear. The other is a sum of twelfth powers of
four linear forms. At parameter zero the cut is the diagonal covering
of the plane considered in FermatReduction.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix Set Filter Topology

abbrev A4 := Fin 4

def firstFour (r : A4) : J := r.castLE (by decide)

def Cover (x : W) (t : V) : Prop := ∀ j, row j t = x j ^ 12

def OnCover (x : W) : Prop := ∃ t, Cover x t

lemma cover_closed : IsClosed {x | OnCover x} := by
  let f : W → W := fun x j => x j ^ 12
  have hf : Continuous f := continuous_pi fun j => (continuous_apply j).pow 12
  have he : {x | OnCover x} = f ⁻¹' (LinearMap.range explicit.toLin' : Set W) := by
    ext x
    change (∃ t, ∀ j, row j t = x j ^ 12) ↔ ∃ t, explicit.toLin' t = f x
    exact exists_congr fun t => funext_iff.symm
  rw [he]
  exact (LinearMap.range explicit.toLin').closed_of_finiteDimensional.preimage hf

lemma OnCover.smul {x : W} (hx : OnCover x) (c : ℂ) : OnCover (c • x) := by
  obtain ⟨t, ht⟩ := hx
  refine ⟨c ^ 12 • t, fun j => ?_⟩
  change explicit j ⬝ᵥ c ^ 12 • t = _
  rw [dotProduct_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_pow]
  exact congrArg (c ^ 12 * ·) (ht j)

lemma cover_ell {x : W} {t : V} (h : Cover x t) :
    ell t = ∑ r : A4, x (firstFour r) ^ 12 := by
  rw [ell, h, h, h, h, Fin.sum_univ_four]
  rfl

/-- Coefficients of the perturbation. -/
structure Parameters where
  b : A16 → ℂ
  u : A4 → ℂ

namespace Parameters

variable (p : Parameters)

def R : W →L[ℂ] ℂ := ∑ j : A16, p.b j • ContinuousLinearMap.proj j.castSucc

def aux : W →L[ℂ] ℂ :=
  ∑ j : A16, ((((j : ℕ) : ℂ) + 1) * p.b j) • ContinuousLinearMap.proj j.castSucc

def G (ε : ℂ) : W →L[ℂ] ℂ := ContinuousLinearMap.proj 16 + ε • p.R

def L (ε : ℂ) (r : A4) : W →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (firstFour r) + (ε * p.u r) • p.aux

def F (ε : ℂ) (x : W) : ℂ := ∑ r, p.L ε r x ^ 12

/-- The derivative of the last cut divided by twelve. -/
def Df (ε : ℂ) (x : W) : W →L[ℂ] ℂ :=
  ∑ r, p.L ε r x ^ 11 • p.L ε r

def leading (ε : ℂ) (x : W) : ℂ :=
  ∑ r, p.u r * p.L ε r x ^ 11

def Cut (ε : ℂ) (x : W) : Prop := OnCover x ∧ p.G ε x = 0 ∧ p.F ε x = 0

lemma R_apply (x : W) : p.R x = ∑ j : A16, p.b j * x j.castSucc := by
  simp [R]

lemma aux_apply (x : W) :
    p.aux x = ∑ j : A16, (((j : ℕ) : ℂ) + 1) * p.b j * x j.castSucc := by
  simp [aux]

lemma G_apply (ε : ℂ) (x : W) : p.G ε x = x 16 + ε * p.R x := by
  simp [G]

lemma L_apply (ε : ℂ) (r : A4) (x : W) :
    p.L ε r x = x (firstFour r) + ε * p.u r * p.aux x := by
  simp [L]

lemma Df_apply (ε : ℂ) (x v : W) :
    p.Df ε x v = ∑ r, p.L ε r x ^ 11 * p.L ε r v := by
  simp [Df]

@[simp] lemma G_zero (x : W) : p.G 0 x = x 16 := by simp [G_apply]

@[simp] lemma L_zero (r : A4) (x : W) : p.L 0 r x = x (firstFour r) := by
  simp [L_apply]

lemma F_zero {x : W} {t : V} (h : Cover x t) : p.F 0 x = ell t := by
  simp [F, cover_ell h]

lemma Df_zero (x v : W) :
    p.Df 0 x v = ∑ r, x (firstFour r) ^ 11 * v (firstFour r) := by
  simp [Df_apply]

lemma F_deriv (ε : ℂ) (x : W) : HasFDerivAt (p.F ε) ((12 : ℂ) • p.Df ε x) x := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun r (_ : r ∈ Finset.univ) => ((p.L ε r).hasFDerivAt (x := x)).pow 12)
  unfold F Df
  simp only [Finset.smul_sum, smul_smul, nsmul_eq_mul, Nat.cast_ofNat,
    show (12 : ℕ) - 1 = 11 by rfl] at h ⊢
  exact h

lemma Cut.smul {ε : ℂ} {x : W} (h : p.Cut ε x) (c : ℂ) : p.Cut ε (c • x) := by
  refine ⟨h.1.smul c, ?_, ?_⟩
  · rw [map_smul, h.2.1, smul_zero]
  · have hh : p.F ε (c • x) = c ^ 12 * p.F ε x := by
      simp only [F, map_smul, smul_eq_mul, mul_pow, Finset.mul_sum]
    rw [hh, h.2.2, mul_zero]

end Parameters

/-- The diagonal surface before moving the two equations. -/
def Initial (x : W) : Prop :=
  OnCover x ∧ x 16 = 0 ∧ (∑ r : A4, x (firstFour r) ^ 12) = 0

lemma cut_zero (p : Parameters) (x : W) : p.Cut 0 x ↔ Initial x := by
  simp [Parameters.Cut, Initial, Parameters.F]

lemma initial_closed : IsClosed {x | Initial x} := by
  have h₁ : IsClosed {x : W | x 16 = 0} :=
    isClosed_eq (continuous_apply _) continuous_const
  have h₂ : IsClosed {x : W | (∑ r : A4, x (firstFour r) ^ 12) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  exact cover_closed.inter (h₁.inter h₂)

lemma Initial.plane {x : W} (hx : Initial x) {t : V} (ht : Cover x t) :
    row 16 t = 0 ∧ ell t = 0 := by
  rw [ht, hx.2.1, cover_ell ht, hx.2.2]
  simp

lemma Initial.no_three {x : W} (hx : Initial x) (hn : x ≠ 0)
    (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : x i.castSucc = 0) (hj : x j.castSucc = 0) : x k.castSucc ≠ 0 := by
  intro hk
  obtain ⟨t, ht⟩ := hx.1
  obtain ⟨hr, hs⟩ := hx.plane ht
  have ht0 : t = 0 := five_zero i j k hij hik hjk hr hs
    (by rw [ht, hi]; simp) (by rw [ht, hj]; simp) (by rw [ht, hk]; simp)
  apply hn
  funext l
  have hl := ht l
  rw [ht0, row, dotProduct_zero] at hl
  exact eq_zero_of_pow_eq_zero hl.symm

def sphereW : Set W := Metric.sphere (0 : W) 1

lemma compact_sphereW : IsCompact sphereW := isCompact_sphere _ _

lemma sphereW_ne {x : W} (hx : x ∈ sphereW) : x ≠ 0 := by
  intro he
  subst x
  simp [sphereW] at hx

lemma normalize {x : W} (hx : x ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ c • x ∈ sphereW := by
  have hn := norm_ne_zero_iff.mpr hx
  refine ⟨(‖x‖ : ℂ)⁻¹, inv_ne_zero (Complex.ofReal_ne_zero.mpr hn), ?_⟩
  simp [sphereW, norm_smul, hn]

/-- A compactness argument for choosing a single small parameter. -/
lemma uniform_near {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y} (hK : IsCompact K) {P : X → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ q : X × Y in 𝓝 (x,y), P q.1 q.2) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ K, P z y := by
  let U := interior {q : X × Y | P q.1 q.2}
  have hU : ({x} : Set X) ×ˢ K ⊆ U := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change a = x at ha
    subst a
    exact mem_interior_iff_mem_nhds.mpr (h b hb)
  obtain ⟨S, T, hs, _, hx, ht, hst⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hU
  filter_upwards [hs.mem_nhds (hx (mem_singleton x))] with z hz
  intro y hy
  have hq : (z,y) ∈ {q : X × Y | P q.1 q.2} :=
    interior_subset (hst (show (z,y) ∈ S ×ˢ T from ⟨hz, ht hy⟩))
  exact hq

end Cotangent.Fermat

end

/-!
# Choosing coefficients by compactness

A weighted sum with coefficients 1, z, z², … is nonzero for all small
nonzero z provided its first possibly nonzero term is bounded away from
zero. We use a local version and the tube lemma. This avoids counting
points on the ramification divisor or assuming they are algebraic.
-/

noncomputable section

namespace Cotangent.Fermat

open Set Filter Topology

variable {m : ℕ}

def weighted (z : ℂ) (f : Fin m → ℂ) : ℂ := ∑ j : Fin m, z ^ (j : ℕ) * f j

lemma weighted_near {x : W} {f : W → Fin m → ℂ}
    (hf : ∀ j, Continuous fun y => f y j) (k : Fin m) (hk : f x k ≠ 0) :
    ∀ᶠ q : ℂ × W in 𝓝 (0, x), q.1 ≠ 0 →
      (∀ j, j < k → f q.2 j = 0) → weighted q.1 (f q.2) ≠ 0 := by
  let G (q : ℂ × W) := ∑ j : Fin m,
    if k ≤ j then q.1 ^ (j.val - k.val) * f q.2 j else 0
  have hc : Continuous G := by
    apply continuous_finsetSum
    intro j _
    by_cases h : k ≤ j
    · simp only [if_pos h]
      exact (continuous_fst.pow _).mul ((hf j).comp continuous_snd)
    · simp only [if_neg h]
      exact continuous_const
  have h0 : G (0,x) = f x k := by
    unfold G
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp
    intro j _ hj
    split
    · have hp : j.val - k.val ≠ 0 := by omega
      rw [zero_pow hp, zero_mul]
    · rfl
  have hn : G (0,x) ≠ 0 := h0.trans_ne hk
  filter_upwards [hc.continuousAt.eventually_ne hn] with q hq
  intro hz hl
  have he : weighted q.1 (f q.2) = q.1 ^ k.val * G q := by
    unfold weighted G
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : k ≤ j
    · rw [if_pos h, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
    · rw [if_neg h, hl j (lt_of_not_ge h), mul_zero, mul_zero]
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ hz) hq

def initialSphere := sphereW ∩ {x | Initial x}

lemma compact_initial : IsCompact initialSphere := compact_sphereW.inter_right initial_closed

lemma pair_index (i j : A16) :
    ∃ k : Fin 3, k.val ≠ i.val ∧ k.val ≠ j.val ∧
      ∀ a : A16, a.val < k.val → a = i ∨ a = j := by
  revert i j
  decide +kernel

lemma coord_near {x : W} {i : J} (hi : x i ≠ 0) :
    ∀ᶠ q : ℂ × W in 𝓝 (0, x), q.2 i ≠ 0 :=
  ((continuous_apply i).comp continuous_snd).continuousAt.eventually_ne hi

lemma weighted_pairs (h₃ : 3 ≤ m) (hm : m ≤ 16) (n : ℕ) (hn : n ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ x ∈ initialSphere, ∀ i j : A16,
      i ≠ j → x i.castSucc = 0 → x j.castSucc = 0 → z ≠ 0 →
        weighted z (fun r : Fin m => x (r.castLE hm).castSucc ^ n) ≠ 0 := by
  apply uniform_near compact_initial
  intro x hx
  refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
  by_cases hij : i = j
  · exact Eventually.of_forall (fun _ h => (h hij).elim)
  by_cases hi : x i.castSucc = 0
  · by_cases hj : x j.castSucc = 0
    · obtain ⟨k, hki, hkj, hp⟩ := pair_index i j
      let a := k.castLE h₃
      let b := a.castLE hm
      have hb : x b.castSucc ≠ 0 :=
        Initial.no_three hx.2 (sphereW_ne hx.1) i j b hij (fun h => hki (congrArg Fin.val h.symm))
          (fun h => hkj (congrArg Fin.val h.symm)) hi hj
      let f (y : W) (r : Fin m) := y (r.castLE hm).castSucc ^ n
      have hf : ∀ j, Continuous fun y => f y j := fun _ => (continuous_apply _).pow _
      have h := weighted_near (x := x) (f := f) hf a (pow_ne_zero n hb)
      filter_upwards [h] with q hq
      intro _ hi' hj' hz
      apply hq hz
      intro l hl
      rcases hp (l.castLE hm) (by exact hl) with he | he
      · unfold f
        rw [he, hi', zero_pow hn]
      · unfold f
        rw [he, hj', zero_pow hn]
    · filter_upwards [coord_near hj] with q hq
      exact fun _ _ he => (hq he).elim
  · filter_upwards [coord_near hi] with q hq
    exact fun _ he => (hq he).elim

def initialLeading (u : A4 → ℂ) (x : W) : ℂ :=
  ∑ r : A4, u r * x (firstFour r) ^ 11

def LeadingGood (u : A4 → ℂ) : Prop :=
  ∀ x ∈ initialSphere, ∀ i j : A16, i ≠ j →
    x i.castSucc = 0 → x j.castSucc = 0 → initialLeading u x ≠ 0

lemma leading_exists : ∃ u, LeadingGood u := by
  have hh := weighted_pairs (m := 4) (by decide) (by decide) 11 (by decide)
  have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨z, hz, hz'⟩ := (he.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨fun r => z ^ r.val, fun x hx i j h hi hj => hz' x hx i j h hi hj hz⟩

lemma single_index (i : A16) :
    ∃ k : A16, k ≠ i ∧ ∀ j, j < k → j = i := by
  revert i
  decide

lemma weighted_single {u : A4 → ℂ} (hu : LeadingGood u) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ x ∈ initialSphere, ∀ i : A16, x i.castSucc = 0 →
      z ≠ 0 → weighted z (fun r : A16 => x r.castSucc) = 0 → initialLeading u x ≠ 0 := by
  apply uniform_near compact_initial
  intro x hx
  refine eventually_all.mpr fun i => ?_
  by_cases hi : x i.castSucc = 0
  · by_cases hc : initialLeading u x = 0
    · obtain ⟨k, hk, hp⟩ := single_index i
      have ha : x k.castSucc ≠ 0 := fun h => hu x hx i k hk.symm hi h hc
      have h := weighted_near (x := x) (f := fun y r => y r.castSucc)
        (fun _ => continuous_apply _) k ha
      filter_upwards [h] with q hq
      intro hi' hz he
      exact (hq hz (fun j hj => by rw [hp j hj]; exact hi') he).elim
    · have hcont : Continuous fun q : ℂ × W => initialLeading u q.2 := by
        unfold initialLeading
        fun_prop
      filter_upwards [hcont.continuousAt.eventually_ne
        (x := (0,x)) (y := 0) hc] with q hq
      exact fun _ _ _ => hq
  · filter_upwards [coord_near hi] with q hq
    exact fun he => (hq he).elim

namespace Parameters

variable (p : Parameters)

/-- Conditions at the initial fiber sufficient for the moving cut to
exclude every tangent vector in the kernel of the projection. -/
structure Ready : Prop where
  nonzero : ∀ i, p.b i ≠ 0
  pair_R : ∀ x ∈ initialSphere, ∀ i j : A16, i ≠ j →
    x i.castSucc = 0 → x j.castSucc = 0 → p.R x ≠ 0
  pair_lead : ∀ x ∈ initialSphere, ∀ i j : A16, i ≠ j →
    x i.castSucc = 0 → x j.castSucc = 0 → p.leading 0 x ≠ 0
  single_lead : ∀ x ∈ initialSphere, ∀ i : A16, x i.castSucc = 0 →
    p.R x = 0 → p.leading 0 x ≠ 0

lemma lead_initial (x : W) : p.leading 0 x = initialLeading p.u x := by
  simp [leading, initialLeading]

theorem ready_exists : ∃ p : Parameters, p.Ready := by
  obtain ⟨u, hu⟩ := leading_exists
  have hp := weighted_pairs (m := 16) (by decide) (by decide) 1 (by decide)
  have hs := weighted_single hu
  have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨z, hz, hp', hs'⟩ :=
    (he.and ((hp.and hs).filter_mono nhdsWithin_le_nhds)).exists
  let p : Parameters := ⟨fun i => z ^ i.val, u⟩
  refine ⟨p, fun i => pow_ne_zero _ hz, ?_, ?_, ?_⟩
  · intro x hx i j hij hi hj
    rw [R_apply]
    have h := hp' x hx i j hij hi hj hz
    simp only [weighted, pow_one] at h
    exact h
  · intro x hx i j hij hi hj
    rw [lead_initial]
    exact hu x hx i j hij hi hj
  · intro x hx i hi hr
    rw [lead_initial]
    rw [R_apply] at hr
    exact hs' x hx i hi hz hr

end Parameters

end Cotangent.Fermat

end

/-!
# The exceptional directions at double ramification

A tangent vector in the kernel of the projection is supported on the
vanishing coordinates. For the two possible shapes of a double zero, an
explicit generator of the kernel of the first moving cut is tested against
the differential of the second cut.
-/

noncomputable section

namespace Cotangent.Fermat.Parameters

open Set Filter Topology

variable (p : Parameters)

def unit (i : J) : W := Pi.single i 1

def pair (i j : A16) : W := p.b j • unit i.castSucc - p.b i • unit j.castSucc

def mixed (ε : ℂ) (i : A16) : W :=
  unit i.castSucc - (ε * p.b i) • unit 16

lemma R_unit (i : A16) : p.R (unit i.castSucc) = p.b i := by
  simp [R_apply, unit, Pi.single_apply, Fin.castSucc_inj]

lemma R_last : p.R (unit 16) = 0 := by
  have hn (j : A16) : j.castSucc ≠ (16 : J) := Fin.castSucc_ne_last j
  simp [R_apply, unit, hn]

lemma aux_unit (i : A16) :
    p.aux (unit i.castSucc) = (((i : ℕ) : ℂ) + 1) * p.b i := by
  simp [aux_apply, unit, Pi.single_apply, Fin.castSucc_inj]

lemma aux_last : p.aux (unit 16) = 0 := by
  have hn (j : A16) : j.castSucc ≠ (16 : J) := Fin.castSucc_ne_last j
  simp [aux_apply, unit, hn]

lemma G_unit (ε : ℂ) (i : A16) : p.G ε (unit i.castSucc) = ε * p.b i := by
  have hn : (16 : J) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  rw [G_apply, R_unit, unit, Pi.single_apply, if_neg hn, zero_add]

lemma G_last (ε : ℂ) : p.G ε (unit 16) = 1 := by
  rw [G_apply, R_last, unit, Pi.single_eq_same, mul_zero, add_zero]

lemma aux_pair (i j : A16) :
    p.aux (p.pair i j) = (((i : ℕ) : ℂ) - (j : ℕ)) * p.b i * p.b j := by
  rw [pair, map_sub, map_smul, map_smul, aux_unit, aux_unit, smul_eq_mul, smul_eq_mul]
  ring

lemma aux_mixed (ε : ℂ) (i : A16) :
    p.aux (p.mixed ε i) = (((i : ℕ) : ℂ) + 1) * p.b i := by
  rw [mixed, map_sub, map_smul, aux_unit, aux_last, smul_zero, sub_zero]

/-- After division by the moving parameter the derivative has a continuous
extension even when the parameter vanishes. -/
def residual (ε : ℂ) (x v : W) : ℂ :=
  p.aux v * p.leading ε x +
    ε ^ 10 * ∑ r : A4, (p.u r * p.aux x) ^ 11 * v (firstFour r)

lemma Df_factored (ε : ℂ) (x v : W) (hv : ∀ j, x j ≠ 0 → v j = 0) :
    p.Df ε x v = ε * p.residual ε x v := by
  rw [Df_apply, residual, leading, mul_add]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [L_apply, L_apply]
  by_cases h : x (firstFour r) = 0
  · rw [h, zero_add]
    ring
  · rw [hv _ h]
    ring

lemma Df_pair (ε : ℂ) (x : W) (i j : A16)
    (hi : x i.castSucc = 0) (hj : x j.castSucc = 0) :
    p.Df ε x (p.pair i j) = ε * p.residual ε x (p.pair i j) := by
  apply Df_factored
  intro a ha
  have h₁ : a ≠ i.castSucc := fun h => ha (h.symm ▸ hi)
  have h₂ : a ≠ j.castSucc := fun h => ha (h.symm ▸ hj)
  simp [pair, unit, h₁, h₂]

lemma Df_mixed (ε : ℂ) (x : W) (i : A16)
    (hi : x i.castSucc = 0) (hj : x 16 = 0) :
    p.Df ε x (p.mixed ε i) = ε * p.residual ε x (p.mixed ε i) := by
  apply Df_factored
  intro a ha
  have h₁ : a ≠ i.castSucc := fun h => ha (h.symm ▸ hi)
  have h₂ : a ≠ (16 : J) := fun h => ha (h.symm ▸ hj)
  simp [mixed, unit, h₁, h₂]

lemma residual_zero (x v : W) : p.residual 0 x v = p.aux v * p.leading 0 x := by
  simp [residual]

lemma residual_cont {f : ℂ → W} (hf : Continuous f) :
    Continuous (fun q : ℂ × W => p.residual q.1 q.2 (f q.1)) := by
  unfold residual leading
  simp only [L_apply]
  fun_prop

lemma G_cont : Continuous (fun q : ℂ × W => p.G q.1 q.2) := by
  simp only [G_apply]
  fun_prop

lemma F_cont : Continuous (fun q : ℂ × W => p.F q.1 q.2) := by
  unfold F
  simp only [L_apply]
  fun_prop

lemma cut_closed : IsClosed {q : ℂ × W | p.Cut q.1 q.2} := by
  exact (cover_closed.preimage continuous_snd).inter
    ((isClosed_eq p.G_cont continuous_const).inter (isClosed_eq p.F_cont continuous_const))

/-- Local estimates on the initial surface extend uniformly to small cuts. -/
lemma move_cut {P : ℂ → W → Prop}
    (h : ∀ x ∈ initialSphere, ∀ᶠ q : ℂ × W in 𝓝 (0,x),
      q.1 ≠ 0 → p.Cut q.1 q.2 → P q.1 q.2) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ x ∈ sphereW, p.Cut ε x → P ε x := by
  have hh : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ x ∈ sphereW, ε ≠ 0 → p.Cut ε x → P ε x := by
    apply uniform_near compact_sphereW
    intro x hx
    by_cases hc : p.Cut 0 x
    · exact h x ⟨hx, (cut_zero p x).mp hc⟩
    · have hnot : ∀ᶠ q : ℂ × W in 𝓝 (0,x), ¬p.Cut q.1 q.2 :=
        p.cut_closed.isOpen_compl.mem_nhds hc
      filter_upwards [hnot] with q hq
      exact fun _ hh => (hq hh).elim
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with ε he hn
  exact fun x hx => he x hx hn

variable {p}

lemma Ready.near_pair (hp : p.Ready) {x : W} (hx : x ∈ initialSphere)
    (i j : A16) :
    ∀ᶠ q : ℂ × W in 𝓝 (0,x), q.1 ≠ 0 → p.Cut q.1 q.2 →
      i ≠ j → q.2 i.castSucc = 0 → q.2 j.castSucc = 0 →
      q.2 16 ≠ 0 ∧ p.Df q.1 q.2 (p.pair i j) ≠ 0 := by
  by_cases hij : i = j
  · exact Eventually.of_forall (fun _ _ _ h => (h hij).elim)
  by_cases hi : x i.castSucc = 0
  · by_cases hj : x j.castSucc = 0
    · have hR : ∀ᶠ q : ℂ × W in 𝓝 (0,x), p.R q.2 ≠ 0 :=
        (p.R.continuous.comp continuous_snd).continuousAt.eventually_ne
          (hp.pair_R x hx i j hij hi hj)
      have hd : (i.val : ℂ) - (j.val : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (fun h => hij (Fin.ext (Nat.cast_injective h)))
      have hr : p.residual 0 x (p.pair i j) ≠ 0 := by
        rw [residual_zero, aux_pair]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (hp.nonzero i)) (hp.nonzero j))
          (hp.pair_lead x hx i j hij hi hj)
      have hu : ∀ᶠ q : ℂ × W in 𝓝 (0,x), p.residual q.1 q.2 (p.pair i j) ≠ 0 :=
        (p.residual_cont (f := fun _ => p.pair i j) continuous_const).continuousAt.eventually_ne hr
      filter_upwards [hR, hu] with q hq hu'
      intro hn hc _ hi' hj'
      constructor
      · intro hh
        have hg := hc.2.1
        rw [G_apply, hh, zero_add] at hg
        exact mul_ne_zero hn hq hg
      · rw [Df_pair _ _ _ _ _ hi' hj']
        exact mul_ne_zero hn hu'
    · filter_upwards [coord_near hj] with q hq
      exact fun _ _ _ _ he => (hq he).elim
  · filter_upwards [coord_near hi] with q hq
    exact fun _ _ _ he => (hq he).elim

lemma Ready.near_mixed (hp : p.Ready) {x : W} (hx : x ∈ initialSphere)
    (i : A16) :
    ∀ᶠ q : ℂ × W in 𝓝 (0,x), q.1 ≠ 0 → p.Cut q.1 q.2 →
      q.2 i.castSucc = 0 → q.2 16 = 0 → p.Df q.1 q.2 (p.mixed q.1 i) ≠ 0 := by
  by_cases hi : x i.castSucc = 0
  · by_cases hr : p.R x = 0
    · have hd : (i.val : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i.val
      have hh : p.residual 0 x (p.mixed 0 i) ≠ 0 := by
        rw [residual_zero, aux_mixed]
        exact mul_ne_zero (mul_ne_zero hd (hp.nonzero i)) (hp.single_lead x hx i hi hr)
      have hm : Continuous fun ε => p.mixed ε i := by
        unfold mixed
        fun_prop
      have hu : ∀ᶠ q : ℂ × W in 𝓝 (0,x), p.residual q.1 q.2 (p.mixed q.1 i) ≠ 0 :=
        (p.residual_cont hm).continuousAt.eventually_ne hh
      filter_upwards [hu] with q hq
      intro hn _ hi' hj'
      rw [Df_mixed _ _ _ _ hi' hj']
      exact mul_ne_zero hn hq
    · have hR : ∀ᶠ q : ℂ × W in 𝓝 (0,x), p.R q.2 ≠ 0 :=
        (p.R.continuous.comp continuous_snd).continuousAt.eventually_ne hr
      filter_upwards [hR] with q hq
      intro hn hc _ he
      have hg := hc.2.1
      rw [G_apply, he, zero_add] at hg
      exact (mul_ne_zero hn hq hg).elim
  · filter_upwards [coord_near hi] with q hq
    exact fun _ _ he => (hq he).elim

def NoTriple (x : W) : Prop :=
  ∀ i j k : A16, i ≠ j → i ≠ k → j ≠ k →
    x i.castSucc = 0 → x j.castSucc = 0 → x k.castSucc ≠ 0

lemma near_noTriple {x : W} (hx : x ∈ initialSphere) :
    ∀ᶠ q : ℂ × W in 𝓝 (0,x), NoTriple q.2 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  by_cases hi : x i.castSucc = 0
  · by_cases hj : x j.castSucc = 0
    · by_cases hk : x k.castSucc = 0
      · exact Eventually.of_forall fun _ h h' h'' =>
          (Initial.no_three hx.2 (sphereW_ne hx.1) i j k h h' h'' hi hj hk).elim
      · filter_upwards [coord_near hk] with q hq
        exact fun _ _ _ _ _ => hq
    · filter_upwards [coord_near hj] with q hq
      exact fun _ _ _ _ he => (hq he).elim
  · filter_upwards [coord_near hi] with q hq
    exact fun _ _ _ he => (hq he).elim

structure Good (p : Parameters) (ε : ℂ) (x : W) : Prop where
  triples : NoTriple x
  pairs : ∀ i j : A16, i ≠ j → x i.castSucc = 0 → x j.castSucc = 0 →
    x 16 ≠ 0 ∧ p.Df ε x (p.pair i j) ≠ 0
  mixed : ∀ i : A16, x i.castSucc = 0 → x 16 = 0 → p.Df ε x (p.mixed ε i) ≠ 0

theorem Ready.good_near (hp : p.Ready) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ x ∈ sphereW, p.Cut ε x → p.Good ε x := by
  apply p.move_cut
  intro x hx
  have h₁ := eventually_all.mpr (fun i => eventually_all.mpr fun j => hp.near_pair hx i j)
  have h₂ := eventually_all.mpr fun i => hp.near_mixed hx i
  filter_upwards [near_noTriple hx, h₁, h₂] with q ht h₁' h₂'
  exact fun hn hc => ⟨ht, fun i j => h₁' i j hn hc, fun i => h₂' i hn hc⟩

end Cotangent.Fermat.Parameters

end

/-!
# Ambient space of the diagonal cover and the moving surface
-/

noncomputable section

namespace Cotangent.Fermat

open Set Filter Topology

abbrev Ambient := W × V
abbrev Target := W × ℂ × ℂ

def act (c : ℂ) (z : Ambient) : Ambient :=
  (c • z.1, c ^ 12 • z.2)

def actTarget (c : ℂ) (z : Target) : Target :=
  (c ^ 12 • z.1, c * z.2.1, c ^ 12 * z.2.2)

@[simp] lemma act_one (z : Ambient) : act 1 z = z := by simp [act]

lemma act_mul (a b : ℂ) (z : Ambient) : act (a * b) z = act a (act b z) := by
  simp [act, mul_pow, smul_smul]

@[simp] lemma actTarget_zero (c : ℂ) : actTarget c 0 = 0 := by simp [actTarget]

lemma continuous_act : Continuous (fun q : ℂ × Ambient => act q.1 q.2) := by
  unfold act
  fun_prop

namespace Parameters

variable (p : Parameters)

def equations (ε : ℂ) (z : Ambient) : Target :=
  ((fun j => z.1 j ^ 12 - row j z.2), p.G ε z.1, p.F ε z.1)

def fiber (ε : ℂ) : Set Ambient := {z | z.1 ≠ 0 ∧ p.equations ε z = 0}

lemma equations_zero_iff (ε : ℂ) (z : Ambient) :
    p.equations ε z = 0 ↔ Cover z.1 z.2 ∧ p.G ε z.1 = 0 ∧ p.F ε z.1 = 0 := by
  simp only [equations, Prod.mk_eq_zero, funext_iff, Pi.zero_apply, sub_eq_zero, Cover]
  exact and_congr_left' (forall_congr' (fun _ => eq_comm))

lemma mem_fiber_iff (ε : ℂ) (z : Ambient) :
    z ∈ p.fiber ε ↔ z.1 ≠ 0 ∧ Cover z.1 z.2 ∧ p.G ε z.1 = 0 ∧ p.F ε z.1 = 0 := by
  exact and_congr_right' (p.equations_zero_iff ε z)

lemma fiber_zero (z : Ambient) :
    z ∈ p.fiber 0 ↔ z.1 ≠ 0 ∧ Cover z.1 z.2 ∧ z.1 16 = 0 ∧ ell z.2 = 0 := by
  rw [mem_fiber_iff, G_zero]
  exact and_congr_right' (and_congr_right fun h => by rw [F_zero p h])

lemma equations_act (ε c : ℂ) (z : Ambient) :
    p.equations ε (act c z) = actTarget c (p.equations ε z) := by
  ext j
  · simp [equations, act, actTarget, row, dotProduct_smul, mul_pow, mul_sub]
  · simp [equations, act, actTarget]
  · simp [equations, act, actTarget, F, mul_pow, Finset.mul_sum]

lemma act_mem {ε c : ℂ} {z : Ambient} (hc : c ≠ 0) (hz : z ∈ p.fiber ε) :
    act c z ∈ p.fiber ε := by
  refine ⟨smul_ne_zero hc hz.1, ?_⟩
  rw [equations_act, hz.2, actTarget_zero]

end Parameters

end Cotangent.Fermat

end

noncomputable section

namespace Cotangent.Fermat

open Set Filter Topology

lemma explicit_injective : Function.Injective (Matrix.toLin' explicit) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro t ht
  have h (j : J) : row j t = 0 := congrFun ht j
  apply five_zero 0 1 2 (by decide) (by decide) (by decide) (h _) _ (h _) (h _) (h _)
  simp [ell, h]

def inverseRows : W →ₗ[ℂ] V :=
  Classical.choose ((Matrix.toLin' explicit).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr explicit_injective))

lemma inverseRows_apply (t : V) : inverseRows (Matrix.toLin' explicit t) = t := by
  have he := Classical.choose_spec ((Matrix.toLin' explicit).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr explicit_injective))
  exact DFunLike.congr_fun he t

def baseOf (x : W) : V := inverseRows fun j => x j ^ 12

lemma continuous_baseOf : Continuous baseOf :=
  inverseRows.continuous_of_finiteDimensional.comp
    (continuous_pi fun j => (continuous_apply j).pow 12)

lemma Cover.base_eq {x : W} {t : V} (h : Cover x t) : baseOf x = t := by
  have he : Matrix.toLin' explicit t = fun j => x j ^ 12 := funext h
  rw [baseOf, ← he, inverseRows_apply]

def unitCompact : Set Ambient := (fun x => (x, baseOf x)) '' sphereW

lemma compact_unitCompact : IsCompact unitCompact :=
  compact_sphereW.image (continuous_id.prodMk continuous_baseOf)

lemma mem_unitCompact {z : Ambient} (h : Cover z.1 z.2) (hn : ‖z.1‖ = 1) :
    z ∈ unitCompact := by
  exact ⟨z.1, by simp [sphereW, hn], Prod.ext rfl h.base_eq⟩

namespace Parameters

variable (p : Parameters)

lemma equations_continuous : Continuous fun q : ℂ × Ambient => p.equations q.1 q.2 := by
  unfold equations row F
  simp only [G_apply, L_apply, dotProduct]
  fun_prop

lemma compact_section (ε : ℂ) :
    IsCompact {z : Ambient | ‖z.1‖ = 1 ∧ p.equations ε z = 0} := by
  have hc : Continuous (p.equations ε) := by
    unfold equations row F
    simp only [G_apply, L_apply, dotProduct]
    fun_prop
  have he : IsClosed {z : Ambient | ‖z.1‖ = 1 ∧ p.equations ε z = 0} :=
    (isClosed_eq continuous_fst.norm continuous_const).inter (isClosed_eq hc continuous_const)
  apply compact_unitCompact.of_isClosed_subset he
  intro z hz
  exact mem_unitCompact ((p.equations_zero_iff ε z).mp hz.2).1 hz.1

end Parameters

end Cotangent.Fermat

end

/-!
# Projectivizing the solution cone

This is the quotient by simultaneous scaling of weights one and twelve.
Every nonzero first coordinate defines a normalized continuous section.
-/

noncomputable section

namespace Cotangent.Fermat.Parameters

open Set Filter Topology

variable (p : Parameters)

def scaleSetoid (ε : ℂ) : Setoid (p.fiber ε) where
  r z w := ∃ c : ℂ, c ≠ 0 ∧ w.val = act c z.val
  iseqv := by
    refine ⟨fun z => ⟨1, one_ne_zero, (act_one z.val).symm⟩, ?_, ?_⟩
    · rintro z w ⟨c, hc, h⟩
      refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
      rw [h, ← act_mul, inv_mul_cancel₀ hc, act_one]
    · rintro z w u ⟨c, hc, h⟩ ⟨d, hd, h'⟩
      refine ⟨d * c, mul_ne_zero hd hc, ?_⟩
      rw [h', h, act_mul]

def Surface (ε : ℂ) := Quotient (p.scaleSetoid ε)

instance surfaceTopology (ε : ℂ) : TopologicalSpace (p.Surface ε) :=
  inferInstanceAs (TopologicalSpace (Quotient (p.scaleSetoid ε)))

def project (ε : ℂ) (z : p.fiber ε) : p.Surface ε := Quotient.mk _ z

lemma project_eq {ε : ℂ} {z w : p.fiber ε} :
    p.project ε z = p.project ε w ↔ ∃ c : ℂ, c ≠ 0 ∧ w.val = act c z.val :=
  Quotient.eq

lemma project_surjective (ε : ℂ) : Function.Surjective (p.project ε) :=
  fun y => Quotient.exists_rep y

lemma project_quotient (ε : ℂ) : IsQuotientMap (p.project ε) :=
  isQuotientMap_quotient_mk'

lemma project_continuous (ε : ℂ) : Continuous (p.project ε) :=
  (p.project_quotient ε).continuous

def rep (ε : ℂ) (y : p.Surface ε) : p.fiber ε :=
  Classical.choose (p.project_surjective ε y)

@[simp] lemma project_rep (ε : ℂ) (y : p.Surface ε) :
    p.project ε (p.rep ε y) = y :=
  Classical.choose_spec (p.project_surjective ε y)

def patch (ε : ℂ) (i : J) : Set (p.Surface ε) :=
  {y | (p.rep ε y).val.1 i ≠ 0}

def normalizeAt (i : J) (z : Ambient) : Ambient :=
  act (z.1 i)⁻¹ z

def sectionAt (ε : ℂ) (i : J) (y : p.Surface ε) : Ambient :=
  normalizeAt i (p.rep ε y).val

lemma normalizeAt_act (i : J) (z : Ambient) {c : ℂ} (hc : c ≠ 0) :
    normalizeAt i (act c z) = normalizeAt i z := by
  unfold normalizeAt
  rw [← act_mul]
  change act ((c * z.1 i)⁻¹ * c) z = _
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]

lemma project_patch {ε : ℂ} {z : p.fiber ε} {i : J} :
    p.project ε z ∈ p.patch ε i ↔ z.val.1 i ≠ 0 := by
  obtain ⟨c, hc, hh⟩ := p.project_eq.mp (p.project_rep ε (p.project ε z)).symm
  change (p.rep ε (p.project ε z)).val.1 i ≠ 0 ↔ _
  rw [hh]
  change c * z.val.1 i ≠ 0 ↔ _
  exact ⟨right_ne_zero_of_mul, mul_ne_zero hc⟩

lemma section_project {ε : ℂ} (i : J) (z : p.fiber ε) :
    p.sectionAt ε i (p.project ε z) = normalizeAt i z.val := by
  obtain ⟨c, hc, hh⟩ := p.project_eq.mp (p.project_rep ε (p.project ε z)).symm
  rw [sectionAt, hh, normalizeAt_act _ _ hc]

lemma patch_open (ε : ℂ) (i : J) : IsOpen (p.patch ε i) := by
  apply (p.project_quotient ε).isOpen_preimage.mp
  have he : p.project ε ⁻¹' p.patch ε i = {z : p.fiber ε | z.val.1 i ≠ 0} :=
    Set.ext fun _ => p.project_patch
  rw [he]
  exact isOpen_ne_fun (by fun_prop) continuous_const

lemma section_mem {ε : ℂ} {i : J} {y : p.Surface ε} (hy : y ∈ p.patch ε i) :
    p.sectionAt ε i y ∈ p.fiber ε :=
  p.act_mem (inv_ne_zero hy) (p.rep ε y).property

lemma section_normalized {ε : ℂ} {i : J} {y : p.Surface ε} (hy : y ∈ p.patch ε i) :
    (p.sectionAt ε i y).1 i = 1 :=
  inv_mul_cancel₀ hy

lemma project_section {ε : ℂ} {i : J} {y : p.Surface ε} (hy : y ∈ p.patch ε i) :
    p.project ε ⟨p.sectionAt ε i y, p.section_mem hy⟩ = y := by
  apply Eq.trans _ (p.project_rep ε y)
  symm
  exact p.project_eq.mpr ⟨_, inv_ne_zero hy, rfl⟩

end Cotangent.Fermat.Parameters

end

/-!
# Topology of the projective surface

The quotient map is open. The projective equality relation is closed by
the equations for the two-by-two minors of the first coordinates. The
unit section gives compactness and each affine patch admits a continuous
normalized lift.
-/

noncomputable section

namespace Cotangent.Fermat.Parameters

open Set Filter Topology

variable (p : Parameters)

lemma project_open (ε : ℂ) : IsOpenMap (p.project ε) := by
  intro U hU
  apply (p.project_quotient ε).isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨w, hw, he⟩
  obtain ⟨c, hc, h⟩ := p.project_eq.mp he.symm
  let f : p.fiber ε → p.fiber ε := fun a => ⟨act c a.val, p.act_mem hc a.property⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    unfold act
    fun_prop
  have hfw : f z = w := Subtype.ext h.symm
  have hU' : f ⁻¹' U ∈ 𝓝 z := hf.continuousAt.preimage_mem_nhds (by rw [hfw]; exact hU.mem_nhds hw)
  apply mem_of_superset hU'
  exact fun a ha => ⟨f a, ha, (p.project_eq.mpr ⟨c, hc, rfl⟩).symm⟩

lemma section_continuous (ε : ℂ) (i : J) :
    ContinuousOn (p.sectionAt ε i) (p.patch ε i) := by
  rw [(p.project_quotient ε).continuousOn_isOpen_iff (p.patch_open ε i)]
  simp only [Function.comp_def, section_project]
  intro z hz
  have hn : z.val.1 i ≠ 0 := p.project_patch.mp hz
  apply ContinuousAt.continuousWithinAt
  have hc : ContinuousAt (fun a : p.fiber ε => (a.val.1 i)⁻¹) z :=
    (show Continuous (fun a : p.fiber ε => a.val.1 i) by fun_prop).continuousAt.inv₀ hn
  exact continuous_act.continuousAt.comp (hc.prodMk_nhds continuous_subtype_val.continuousAt)

lemma fiber_determine {ε : ℂ} {z w : p.fiber ε} (h : z.val.1 = w.val.1) : z = w := by
  have hz := ((p.equations_zero_iff ε z.val).mp z.property.2).1
  have hw := ((p.equations_zero_iff ε w.val).mp w.property.2).1
  exact Subtype.ext (Prod.ext h (hz.base_eq.symm.trans ((congrArg baseOf h).trans hw.base_eq)))

lemma project_minors {ε : ℂ} (z w : p.fiber ε) :
    p.project ε z = p.project ε w ↔
      ∀ i j : J, z.val.1 i * w.val.1 j = z.val.1 j * w.val.1 i := by
  constructor
  · intro h i j
    obtain ⟨c, _, he⟩ := p.project_eq.mp h
    rw [he]
    simp only [act, Pi.smul_apply, smul_eq_mul]
    ring
  intro h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp z.property.1
  let c := w.val.1 i / z.val.1 i
  have hw : w.val.1 = c • z.val.1 := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, show c = w.val.1 i / z.val.1 i by rfl, div_mul_eq_mul_div]
    exact (eq_div_iff hi).mpr (by rw [mul_comm, h, mul_comm])
  have hc : c ≠ 0 := by
    intro he
    rw [he, zero_smul] at hw
    exact w.property.1 hw
  let a : p.fiber ε := ⟨act c z.val, p.act_mem hc z.property⟩
  have ha : w = a := p.fiber_determine hw
  exact p.project_eq.mpr ⟨c, hc, congrArg Subtype.val ha⟩

def unitSection (ε : ℂ) := {z : Ambient | ‖z.1‖ = 1 ∧ p.equations ε z = 0}

lemma unit_mem {ε : ℂ} {z : Ambient} (hz : z ∈ p.unitSection ε) : z ∈ p.fiber ε :=
  ⟨norm_ne_zero_iff.mp (hz.1.trans_ne one_ne_zero), hz.2⟩

def fromUnit (ε : ℂ) (z : p.unitSection ε) : p.Surface ε :=
  p.project ε ⟨z.val, p.unit_mem z.property⟩

lemma fromUnit_continuous (ε : ℂ) : Continuous (p.fromUnit ε) :=
  (p.project_continuous ε).comp (continuous_subtype_val.subtype_mk _)

lemma fromUnit_surjective (ε : ℂ) : Function.Surjective (p.fromUnit ε) := by
  intro y
  obtain ⟨z, rfl⟩ := p.project_surjective ε y
  obtain ⟨c, hc, hn⟩ := normalize z.property.1
  have he : act c z.val ∈ p.unitSection ε := by
    refine ⟨?_, (p.act_mem hc z.property).2⟩
    simpa [sphereW, act] using hn
  exact ⟨⟨act c z.val, he⟩, (p.project_eq.mpr ⟨c, hc, rfl⟩).symm⟩

instance surfaceSecondCountable (ε : ℂ) : SecondCountableTopology (p.Surface ε) :=
  (p.project_quotient ε).secondCountableTopology (p.project_open ε)

instance surfaceHausdorff (ε : ℂ) : T2Space (p.Surface ε) := by
  let f := Prod.map (p.project ε) (p.project ε)
  have hq : IsQuotientMap f :=
    ((p.project_open ε).prodMap (p.project_open ε)).isQuotientMap
      ((p.project_continuous ε).prodMap (p.project_continuous ε))
      ((p.project_surjective ε).prodMap (p.project_surjective ε))
  apply t2_iff_isClosed_diagonal.mpr
  apply hq.isClosed_preimage.mp
  have he : f ⁻¹' diagonal (p.Surface ε) =
      {w : p.fiber ε × p.fiber ε | ∀ i j : J,
        w.1.val.1 i * w.2.val.1 j = w.1.val.1 j * w.2.val.1 i} :=
    Set.ext fun w => p.project_minors w.1 w.2
  rw [he]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) (by fun_prop)

instance surfaceCompact (ε : ℂ) : CompactSpace (p.Surface ε) := by
  let _ : CompactSpace (p.unitSection ε) := isCompact_iff_compactSpace.mp (p.compact_section ε)
  constructor
  rw [← Set.range_eq_univ.mpr (p.fromUnit_surjective ε)]
  exact isCompact_range (p.fromUnit_continuous ε)

end Cotangent.Fermat.Parameters

end

/-!
# Differentials on the affine cone

We work with homogeneous pairs (x,t). The 19 equations are augmented
by one normalizing coordinate and two surface parameters, giving a
square map of complex vector spaces of dimension 22.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix Set
open OMA.S_arxiv_2406_04139

abbrev Full := Target × ℂ × E

def rowCLM (j : J) : V →L[ℂ] ℂ := ∑ i, explicit j i • ContinuousLinearMap.proj i

lemma rowCLM_apply (j : J) (t : V) : rowCLM j t = row j t := by
  simp [rowCLM, row, dotProduct]

def entry (j : J) : Ambient →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ W V)

lemma entry_apply (j : J) (z : Ambient) : entry j z = z.1 j := rfl

namespace Parameters

variable (p : Parameters)

def augmented (ε : ℂ) (i j k : A16) (z : Ambient) : Full :=
  (p.equations ε z, z.1 i.castSucc, ![z.1 j.castSucc, z.1 k.castSucc])

lemma derivative_apply (ε : ℂ) (z d : Ambient) :
    fderiv ℂ (p.equations ε) z d =
      ((fun l => 12 * z.1 l ^ 11 * d.1 l - row l d.2),
        p.G ε d.1, 12 * p.Df ε z.1 d.1) := by
  let fst := ContinuousLinearMap.fst ℂ W V
  let snd := ContinuousLinearMap.snd ℂ W V
  have ha (l : J) := ((entry l).hasFDerivAt (x := z) |>.pow 12).fun_sub
    ((rowCLM l).hasFDerivAt.comp z snd.hasFDerivAt)
  have hc := hasFDerivAt_pi.mpr ha
  have hg := (p.G ε).hasFDerivAt.comp z fst.hasFDerivAt
  have hf := (p.F_deriv ε z.1).comp z fst.hasFDerivAt
  have he := (hc.prodMk (hg.prodMk hf)).fderiv
  simp only [Function.comp_def, fst, snd, rowCLM_apply, entry_apply] at he
  change fderiv ℂ (p.equations ε) z = _ at he
  rw [he]
  ext l <;> simp [entry_apply, rowCLM_apply, nsmul_eq_mul]

end Parameters

/-- The two free coordinates retained by a square coordinate map. -/
def freeCoords (j k : A16) : Ambient →L[ℂ] E :=
  ContinuousLinearMap.pi ![entry j.castSucc, entry k.castSucc]

lemma freeCoords_apply (j k : A16) (z : Ambient) :
    freeCoords j k z = ![z.1 j.castSucc, z.1 k.castSucc] := by
  funext l
  fin_cases l <;> rfl

namespace Parameters

variable (p : Parameters)

lemma equations_analytic (ε : ℂ) (z : Ambient) : AnalyticAt ℂ (p.equations ε) z := by
  unfold equations
  refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ ?_)
  · apply AnalyticAt.pi
    intro l
    exact ((entry l).analyticAt z |>.pow 12).sub
      (((rowCLM l).analyticAt z.2).comp analyticAt_snd)
  · exact ((p.G ε).analyticAt z.1).comp analyticAt_fst
  · unfold F
    have hh := Finset.analyticAt_sum (Finset.univ : Finset A4)
      (fun r _ => (((p.L ε r).analyticAt z.1).comp analyticAt_fst).pow 12)
    have he : (fun z : Ambient => ∑ r, p.L ε r z.1 ^ 12) =
        ∑ r : A4, (fun z : Ambient => p.L ε r z.1) ^ 12 := by
      funext a
      rw [Finset.sum_apply]
      rfl
    rw [he]
    exact hh

lemma augmented_eq (ε : ℂ) (i j k : A16) :
    p.augmented ε i j k =
    fun z => (p.equations ε z, entry i.castSucc z, freeCoords j k z) := by
  funext z
  rw [augmented, entry_apply, freeCoords_apply]

lemma augmented_analytic (ε : ℂ) (i j k : A16) (z : Ambient) :
    AnalyticAt ℂ (p.augmented ε i j k) z := by
  rw [augmented_eq]
  exact (p.equations_analytic ε z).prod
    (((entry i.castSucc).analyticAt z).prod ((freeCoords j k).analyticAt z))

lemma augmented_derivative (ε : ℂ) (i j k : A16) (z d : Ambient) :
    fderiv ℂ (p.augmented ε i j k) z d =
    (fderiv ℂ (p.equations ε) z d, d.1 i.castSucc, ![d.1 j.castSucc, d.1 k.castSucc]) := by
  have he := (p.equations_analytic ε z).differentiableAt.hasFDerivAt
  have hc := (entry i.castSucc).hasFDerivAt (x := z)
  have hd := (he.prodMk (hc.prodMk (freeCoords j k).hasFDerivAt)).fderiv
  rw [augmented_eq, hd]
  exact Prod.ext rfl (Prod.ext rfl (freeCoords_apply j k d))

end Parameters

lemma rank_match : Module.finrank ℂ Ambient = Module.finrank ℂ Full := by
  simp [Ambient, Full, Target, E, W, V, J, I, Coordinates, Module.finrank_prod]

lemma bijective_of_kernel {A : Ambient →L[ℂ] Full} (h : ∀ d, A d = 0 → d = 0) :
    Function.Bijective A := by
  have hi : Function.Injective A.toLinearMap :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank_match).mp hi⟩

namespace Parameters

variable (p : Parameters)

lemma kernel_facts (ε : ℂ) {z d : Ambient} (h : fderiv ℂ (p.equations ε) z d = 0) :
    (∀ l, row l d.2 = 12 * z.1 l ^ 11 * d.1 l) ∧ p.G ε d.1 = 0 ∧ p.Df ε z.1 d.1 = 0 := by
  rw [derivative_apply, Prod.mk_eq_zero, Prod.mk_eq_zero] at h
  refine ⟨fun l => (sub_eq_zero.mp (congrFun h.1 l)).symm, h.2.1, ?_⟩
  exact (mul_eq_zero.mp h.2.2).resolve_left (by norm_num)

lemma support_kernel (ε : ℂ) {z d : Ambient} (h : fderiv ℂ (p.equations ε) z d = 0)
    (ht : d.2 = 0) {l : J} (hl : z.1 l ≠ 0) : d.1 l = 0 := by
  have he := (p.kernel_facts ε h).1 l
  rw [ht, row, dotProduct_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hl))

lemma augmented_kernel_zero {z d : Ambient}
    (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ l : A16, l ≠ j → l ≠ k → z.1 l.castSucc ≠ 0)
    (hd : fderiv ℂ (p.augmented 0 i j k) z d = 0) : d = 0 := by
  rw [augmented_derivative] at hd
  have hv : fderiv ℂ (p.equations 0) z d = 0 := congrArg Prod.fst hd
  have hi : d.1 i.castSucc = 0 := congrArg (fun q : Full => q.2.1) hd
  have hj : d.1 j.castSucc = 0 := congrArg (fun q : Full => q.2.2 0) hd
  have hk : d.1 k.castSucc = 0 := congrArg (fun q : Full => q.2.2 1) hd
  obtain ⟨hrow, hg, hf⟩ := p.kernel_facts 0 hv
  rw [G_zero] at hg
  have hs : ell d.2 = 0 := by
    have hh : ell d.2 = 12 * p.Df 0 z.1 d.1 := by
      rw [ell, hrow, hrow, hrow, hrow, Df_zero, Fin.sum_univ_four]
      change _ = 12 * (z.1 0 ^ 11 * d.1 0 + z.1 1 ^ 11 * d.1 1 +
        z.1 2 ^ 11 * d.1 2 + z.1 3 ^ 11 * d.1 3)
      ring
    rw [hh, hf, mul_zero]
  have hw : d.2 = 0 := five_zero i j k hij hik hjk
    (by rw [hrow, hg, mul_zero]) hs (by rw [hrow, hi, mul_zero])
    (by rw [hrow, hj, mul_zero]) (by rw [hrow, hk, mul_zero])
  apply Prod.ext _ hw
  funext l
  refine Fin.lastCases hg (fun l => ?_) l
  by_cases h : l = j
  · subst l
    exact hj
  by_cases h' : l = k
  · subst l
    exact hk
  exact p.support_kernel 0 hv hw (hcover l h h')

lemma initial_choices {z : Ambient} (hz : z ∈ p.fiber 0) :
    ∃ i j k : A16, z.1 i.castSucc ≠ 0 ∧
      Function.Bijective (fderiv ℂ (p.augmented 0 i j k) z) := by
  have hx : Initial z.1 := by
    apply (cut_zero p _).mp
    obtain ⟨hc, hG, hF⟩ := (p.equations_zero_iff 0 z).mp hz.2
    exact ⟨⟨z.2, hc⟩, hG, hF⟩
  have hex : ∃ j k : A16, j ≠ k ∧ ∀ l : A16, l ≠ j → l ≠ k → z.1 l.castSucc ≠ 0 := by
    by_cases h : ∃ j : A16, z.1 j.castSucc = 0
    · obtain ⟨j, hj⟩ := h
      by_cases h' : ∃ k : A16, k ≠ j ∧ z.1 k.castSucc = 0
      · obtain ⟨k, hk, hk'⟩ := h'
        exact ⟨j, k, hk.symm, fun l h₁ h₂ =>
          hx.no_three hz.1 j k l hk.symm h₁.symm h₂.symm hj hk'⟩
      · obtain ⟨k, hk⟩ := exists_ne j
        exact ⟨j, k, hk.symm, fun l h₁ _ h₂ => h' ⟨l, h₁, h₂⟩⟩
    · exact ⟨0, 1, by decide, fun l _ _ h' => h ⟨l, h'⟩⟩
  obtain ⟨j, k, hjk, hcover⟩ := hex
  have hne : ∀ a b : A16, ∃ i : A16, i ≠ a ∧ i ≠ b := by decide +kernel
  obtain ⟨i, hij, hik⟩ := hne j k
  exact ⟨i, j, k, hcover _ hij hik, bijective_of_kernel
    (fun _ hd => p.augmented_kernel_zero i j k hij hik hjk hcover hd)⟩

theorem regular_zero {z : Ambient} (hz : z ∈ p.fiber 0) :
    Function.Surjective (fderiv ℂ (p.equations 0) z) := by
  obtain ⟨i, j, k, _, hb⟩ := p.initial_choices hz
  intro t
  obtain ⟨d, hd⟩ := hb.2 (t,0,0)
  rw [augmented_derivative] at hd
  exact ⟨d, congrArg Prod.fst hd⟩

end Parameters

end Cotangent.Fermat

end

/-!
# Immersion of the projection of the moving surface

At a kernel vector every nonzero component of its first part lies over a
zero coordinate of the point. The first moving equation reduces the two
possible double-zero supports to explicit one-dimensional spaces. The
second moving equation kills those spaces.
-/

noncomputable section

namespace Cotangent.Fermat.Parameters

open Set Filter Topology

variable {p : Parameters} {ε : ℂ} {x v : W}

lemma split_support {i j : J} (hij : i ≠ j)
    (h : ∀ l, l ≠ i → l ≠ j → v l = 0) :
    v = v i • unit i + v j • unit j := by
  funext l
  by_cases hi : l = i
  · subst l
    simp [unit, hij]
  by_cases hj : l = j
  · subst l
    simp [unit, hij.symm]
  simp [unit, hi, hj, h l hi hj]

lemma only_first {i : A16} (h : ∀ j : A16, j ≠ i → v j.castSucc = 0) :
    v = v i.castSucc • unit i.castSucc + v 16 • unit 16 := by
  apply split_support (Fin.castSucc_ne_last i)
  intro j hj hj'
  obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj'
  exact h k (fun h => hj (congrArg Fin.castSucc h))

lemma first_nonzero (hv : v ≠ 0) (hg : p.G ε v = 0) :
    ∃ i : A16, v i.castSucc ≠ 0 := by
  by_contra! h
  have he := only_first (i := 0) (v := v) (fun j _ => h j)
  rw [h, zero_smul, zero_add] at he
  have hh := congrArg (p.G ε) he
  rw [hg, map_smul, G_last, smul_eq_mul, mul_one] at hh
  exact hv (he.trans (by rw [← hh, zero_smul]))

lemma mixed_impossible (hg : p.G ε v = 0) (hf : p.Df ε x v = 0) (i : A16)
    (hi : v i.castSucc ≠ 0) (hs : ∀ j : A16, j ≠ i → v j.castSucc = 0)
    (hd : p.Df ε x (p.mixed ε i) ≠ 0) : False := by
  have he := only_first hs
  have hh := congrArg (p.G ε) he
  rw [hg, map_add, map_smul, map_smul, G_unit, G_last, smul_eq_mul, smul_eq_mul, mul_one] at hh
  have h16 : v 16 = -(v i.castSucc * (ε * p.b i)) := by linear_combination -hh
  have hvm : v = v i.castSucc • p.mixed ε i := by
    calc
      _ = _ := he
      _ = _ := by rw [h16, neg_smul, ← sub_eq_add_neg, mixed, smul_sub, smul_smul]
  rw [hvm, map_smul, smul_eq_mul] at hf
  exact mul_ne_zero hi hd hf

lemma pair_impossible (he : ε ≠ 0) (hg : p.G ε v = 0) (hf : p.Df ε x v = 0)
    (i j : A16) (hij : i ≠ j) (hi : v i.castSucc ≠ 0)
    (hs : ∀ l : J, l ≠ i.castSucc → l ≠ j.castSucc → v l = 0)
    (hd : p.Df ε x (p.pair i j) ≠ 0) : False := by
  have hv := split_support (show i.castSucc ≠ j.castSucc from
    fun h => hij (Fin.castSucc_inj.mp h)) hs
  have hh := congrArg (p.G ε) hv
  rw [hg, map_add, map_smul, map_smul, G_unit, G_unit, smul_eq_mul, smul_eq_mul] at hh
  have hab : p.b j * v j.castSucc = -(v i.castSucc * p.b i) := by
    apply mul_left_cancel₀ he
    linear_combination -hh
  have hvp : p.b j • v = v i.castSucc • p.pair i j := by
    calc
      _ = _ := congrArg (p.b j • ·) hv
      _ = _ := by
        rw [smul_add, smul_smul, smul_smul, hab, neg_smul, ← sub_eq_add_neg, pair,
          smul_sub, smul_smul, smul_smul, mul_comm (p.b j)]
  have heq := congrArg (p.Df ε x) hvp
  rw [map_smul, hf, smul_zero, map_smul, smul_eq_mul] at heq
  exact mul_ne_zero hi hd heq.symm

lemma Good.separates (hh : p.Good ε x) (hb : ∀ i, p.b i ≠ 0)
    (he : ε ≠ 0) (hv : ∀ j, x j ≠ 0 → v j = 0)
    (hg : p.G ε v = 0) (hf : p.Df ε x v = 0) : v = 0 := by
  by_contra hn
  obtain ⟨i, hi⟩ := first_nonzero hn hg
  have hxi : x i.castSucc = 0 := by by_contra h; exact hi (hv _ h)
  by_cases h16 : x 16 = 0
  · apply mixed_impossible hg hf i hi _ (hh.mixed i hxi h16)
    intro j hj
    exact hv _ fun h => (hh.pairs i j hj.symm hxi h).1 h16
  have hvi := hv _ h16
  by_cases h : ∃ j : A16, j ≠ i ∧ v j.castSucc ≠ 0
  · obtain ⟨j, hji, hj⟩ := h
    have hxj : x j.castSucc = 0 := by by_contra h; exact hj (hv _ h)
    apply pair_impossible he hg hf i j hji.symm hi _ (hh.pairs i j hji.symm hxi hxj).2
    intro l h₁ h₂
    by_cases h₃ : l = 16
    · exact h₃.symm ▸ hvi
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr h₃
    exact hv _ (hh.triples i j k hji.symm
      (fun h => h₁ (congrArg Fin.castSucc h.symm))
      (fun h => h₂ (congrArg Fin.castSucc h.symm)) hxi hxj)
  · have hs : ∀ j : A16, j ≠ i → v j.castSucc = 0 := by
      intro j hj
      by_contra hn'
      exact h ⟨j, hj, hn'⟩
    have hq := congrArg (p.G ε) (only_first hs)
    rw [hg, hvi, zero_smul, add_zero, map_smul, G_unit, smul_eq_mul] at hq
    exact mul_ne_zero hi (mul_ne_zero he (hb i)) hq.symm

def Immersed (p : Parameters) (ε : ℂ) : Prop :=
  ∀ z ∈ p.fiber ε, ∀ d : Ambient, fderiv ℂ (p.equations ε) z d = 0 → d.2 = 0 → d = 0

lemma Df_scale (p : Parameters) (ε c : ℂ) (x v : W) :
    p.Df ε (c • x) v = c ^ 11 * p.Df ε x v := by
  simp only [Df_apply, map_smul, smul_eq_mul, mul_pow, Finset.mul_sum, mul_assoc]

theorem Ready.immersion_near (hp : p.Ready) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), p.Immersed ε := by
  filter_upwards [hp.good_near, eventually_mem_nhdsWithin] with ε hε he
  intro z hz d hd hw
  obtain ⟨hc, hg, hf⟩ := (p.equations_zero_iff ε z).mp hz.2
  have hcut : p.Cut ε z.1 := ⟨⟨z.2, hc⟩, hg, hf⟩
  obtain ⟨c, _, hn⟩ := normalize hz.1
  have hh := hε _ hn (Cut.smul p hcut c)
  obtain ⟨_, hG, hF⟩ := p.kernel_facts ε hd
  refine Prod.ext (hh.separates hp.nonzero he ?_ hG ?_) hw
  · intro l hl
    exact p.support_kernel ε hd hw (fun h => hl (by rw [Pi.smul_apply, h, smul_zero]))
  · rw [Df_scale, hF, mul_zero]

end Cotangent.Fermat.Parameters

end

/-!
# Regular charts persist on all sufficiently small fibers

The derivative is checked on a compact unit sphere of directions. A
second compactness argument on the normalized cone gives a common range
of parameters. Homogeneity then removes the normalization.
-/

noncomputable section

namespace Cotangent.Fermat.Parameters

open Set Filter Topology

variable (p : Parameters)

def RegularAt (ε : ℂ) (z : Ambient) : Prop :=
  ∃ i j k : A16, z.1 i.castSucc ≠ 0 ∧
    Function.Bijective (fderiv ℂ (p.augmented ε i j k) z)

def Smooth (ε : ℂ) : Prop := ∀ z ∈ p.fiber ε, p.RegularAt ε z

lemma derivative_continuous (i j k : A16) :
    Continuous (fun q : (ℂ × Ambient) × Ambient =>
      fderiv ℂ (p.augmented q.1.1 i j k) q.1.2 q.2) := by
  simp only [augmented_derivative, derivative_apply, G_apply, Df_apply, L_apply]
  apply Continuous.prodMk
  · unfold row dotProduct
    fun_prop
  · apply Continuous.prodMk (by fun_prop)
    apply continuous_pi
    intro l
    fin_cases l <;> simp <;> fun_prop

lemma bijective_near {ε : ℂ} {z : Ambient} (i j k : A16)
    (h : Function.Bijective (fderiv ℂ (p.augmented ε i j k) z)) :
    ∀ᶠ q : ℂ × Ambient in 𝓝 (ε,z), Function.Bijective (fderiv ℂ (p.augmented q.1 i j k) q.2) := by
  have he : ∀ᶠ q : ℂ × Ambient in 𝓝 (ε,z), ∀ d ∈ Metric.sphere (0 : Ambient) 1,
      fderiv ℂ (p.augmented q.1 i j k) q.2 d ≠ 0 := by
    apply uniform_near (isCompact_sphere _ _)
    intro d hd
    apply (p.derivative_continuous i j k).continuousAt.eventually_ne
    intro hz
    have hh : d = 0 := h.1 (hz.trans (map_zero _).symm)
    subst d
    simp at hd
  filter_upwards [he] with q hq
  apply bijective_of_kernel
  intro d hd
  by_contra hn
  have hn' := norm_ne_zero_iff.mpr hn
  let c : ℂ := (‖d‖ : ℂ)⁻¹
  have hu : c • d ∈ Metric.sphere (0 : Ambient) 1 := by simp [c, norm_smul, hn']
  exact hq _ hu (by rw [map_smul, hd, smul_zero])

lemma regular_near {ε : ℂ} {z : Ambient} (h : p.RegularAt ε z) :
    ∀ᶠ q : ℂ × Ambient in 𝓝 (ε,z), p.RegularAt q.1 q.2 := by
  obtain ⟨i, j, k, hn, hb⟩ := h
  have hc : Continuous (fun q : ℂ × Ambient => q.2.1 i.castSucc) := by fun_prop
  filter_upwards [hc.continuousAt.eventually_ne (x := (ε,z)) (y := 0) hn,
    p.bijective_near i j k hb] with q hq hq'
  exact ⟨i, j, k, hq, hq'⟩

lemma kernel_act (ε c : ℂ) (i j k : A16) (z d : Ambient)
    (h : fderiv ℂ (p.augmented ε i j k) z d = 0) :
    fderiv ℂ (p.augmented ε i j k) (act c z) (act c d) = 0 := by
  rw [augmented_derivative] at h ⊢
  have he : fderiv ℂ (p.equations ε) z d = 0 := congrArg Prod.fst h
  have hi : d.1 i.castSucc = 0 := congrArg (fun q : Full => q.2.1) h
  have hj : d.1 j.castSucc = 0 := congrArg (fun q : Full => q.2.2 0) h
  have hk : d.1 k.castSucc = 0 := congrArg (fun q : Full => q.2.2 1) h
  obtain ⟨hr, hg, hf⟩ := p.kernel_facts ε he
  rw [derivative_apply]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · funext l
    have hl := hr l
    simp only [act, Pi.smul_apply, smul_eq_mul, row, dotProduct_smul, Prod.fst_zero, Pi.zero_apply]
    unfold row at hl
    rw [hl]
    ring
  · simp [act, hg]
  · have hs : p.Df ε (c • z.1) d.1 = c ^ 11 * p.Df ε z.1 d.1 := by
      simp only [Df_apply, map_smul, smul_eq_mul, mul_pow, Finset.mul_sum, mul_assoc]
    simp [act, hs, hf]
  · simp [act, hi]
  · funext l
    fin_cases l <;> simp [act, hj, hk]

lemma bijective_act (ε : ℂ) {c : ℂ} (hc : c ≠ 0) {i j k : A16} {z : Ambient}
    (h : Function.Bijective (fderiv ℂ (p.augmented ε i j k) z)) :
    Function.Bijective (fderiv ℂ (p.augmented ε i j k) (act c z)) := by
  apply bijective_of_kernel
  intro d hd
  have he := p.kernel_act ε c⁻¹ i j k _ _ hd
  rw [← act_mul, inv_mul_cancel₀ hc, act_one] at he
  have hz : act c⁻¹ d = 0 := h.1 (he.trans (map_zero _).symm)
  have he' := congrArg (act c) hz
  rw [← act_mul, mul_inv_cancel₀ hc, act_one] at he'
  exact he'.trans (show act c 0 = 0 by simp [act])

lemma regular_act {ε c : ℂ} {z : Ambient} (hc : c ≠ 0) (h : p.RegularAt ε z) :
    p.RegularAt ε (act c z) := by
  obtain ⟨i, j, k, hi, hb⟩ := h
  exact ⟨i, j, k, mul_ne_zero hc hi, p.bijective_act ε hc hb⟩

theorem smooth_near : ∀ᶠ ε in 𝓝 (0 : ℂ), p.Smooth ε := by
  have he : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ z ∈ unitCompact, z ∈ p.fiber ε → p.RegularAt ε z := by
    apply uniform_near compact_unitCompact
    intro z hz
    have hn : z.1 ≠ 0 := by
      obtain ⟨x, hx, rfl⟩ := hz
      exact sphereW_ne hx
    by_cases h : p.equations 0 z = 0
    · have hreg : p.RegularAt 0 z := p.initial_choices ⟨hn,h⟩
      filter_upwards [p.regular_near hreg] with q hq
      exact fun _ => hq
    · have hu : ∀ᶠ q : ℂ × Ambient in 𝓝 (0,z), p.equations q.1 q.2 ≠ 0 :=
        p.equations_continuous.continuousAt.eventually_ne h
      filter_upwards [hu] with q hq
      exact fun hq' => (hq hq'.2).elim
  filter_upwards [he] with ε hε
  intro z hz
  obtain ⟨c, hc, hn⟩ := normalize hz.1
  have hw := p.act_mem hc hz
  have hm : act c z ∈ unitCompact := by
    apply mem_unitCompact ((p.equations_zero_iff ε _).mp hw.2).1
    simpa [sphereW, act] using hn
  have hret := p.regular_act (inv_ne_zero hc) (hε _ hm hw)
  rwa [← act_mul, inv_mul_cancel₀ hc, act_one] at hret

end Cotangent.Fermat.Parameters

end

/-!
# An analytic inverse for each regular square map
-/

noncomputable section

namespace Cotangent.Fermat.Parameters

open Set Filter Topology

lemma local_analytic_inverse {f : Ambient → Full} {z : Ambient}
    (hf : AnalyticAt ℂ f z) (hb : Function.Bijective (fderiv ℂ f z)) :
    ∃ e : OpenPartialHomeomorph Ambient Full, z ∈ e.source ∧
      (⇑e = f) ∧ AnalyticOnNhd ℂ e.symm e.target := by
  let i := (LinearEquiv.ofBijective (fderiv ℂ f z).toLinearMap hb).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt f (i : Ambient →L[ℂ] Full) z := hf.hasStrictFDerivAt
  let e := hs.toOpenPartialHomeomorph f
  have hz : z ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have he : ⇑e = f := hs.toOpenPartialHomeomorph_coe
  obtain ⟨p, hp⟩ := hf
  have hp' : HasFPowerSeriesAt e p z := by rw [he]; exact hp
  have hl : p 1 = (continuousMultilinearCurryFin1 ℂ Ambient Full).symm
      (i : Ambient →L[ℂ] Full) := by
    apply (continuousMultilinearCurryFin1 ℂ Ambient Full).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hp.hasFDerivAt.fderiv.symm
  have ha := (e.hasFPowerSeriesAt_symm hz hp' (i := i) hl).analyticAt
  let U := {q : Full | AnalyticAt ℂ e.symm q}
  have hu : IsOpen U := isOpen_analyticAt _ _
  refine ⟨(e.symm.restrOpen U hu).symm, ?_, he, ?_⟩
  · exact ⟨hz, ha⟩
  · intro q hq
    exact hq.2

def insert (v : E) : Full := (0, 1, v)

lemma insert_analytic (v : E) : AnalyticAt ℂ insert v :=
  analyticAt_const.prod (analyticAt_const.prod analyticAt_id)

lemma insert_continuous : Continuous insert :=
  continuous_const.prodMk (continuous_const.prodMk continuous_id)

variable (p : Parameters) {ε : ℂ}

def projectOr (y : p.Surface ε) (z : Ambient) : p.Surface ε := by
  classical
  exact if h : z ∈ p.fiber ε then p.project ε ⟨z,h⟩ else y

lemma projectOr_eq (y : p.Surface ε) {z : Ambient} (h : z ∈ p.fiber ε) :
    p.projectOr y z = p.project ε ⟨z,h⟩ := by
  simp [projectOr, h]

lemma projectOr_continuous (y : p.Surface ε) : ContinuousOn (p.projectOr y) (p.fiber ε) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (p.fiber ε).domRestrict (p.projectOr y) = p.project ε := by
    funext z
    exact p.projectOr_eq y z.property
  rw [he]
  exact p.project_continuous ε

lemma projectOr_patch (y : p.Surface ε) {z : Ambient} (h : z ∈ p.fiber ε)
    {i : J} (hn : z.1 i = 1) :
    p.projectOr y z ∈ p.patch ε i ∧ p.sectionAt ε i (p.projectOr y z) = z := by
  rw [p.projectOr_eq y h, project_patch, section_project]
  refine ⟨hn.trans_ne one_ne_zero, ?_⟩
  change normalizeAt i z = z
  rw [normalizeAt, hn, inv_one, act_one]

lemma projectOr_section (y : p.Surface ε) {i : J} {w : p.Surface ε} (hw : w ∈ p.patch ε i) :
    p.projectOr y (p.sectionAt ε i w) = w := by
  rw [p.projectOr_eq y (p.section_mem hw), p.project_section hw]

end Cotangent.Fermat.Parameters

end

/-!
# Local charts of the projective surface

Each chart is obtained by normalizing one nonzero homogeneous coordinate
and retaining two free coordinates in the implicit function theorem.
-/

noncomputable section

namespace Cotangent.Fermat.Parameters

open Set Filter Topology

/-- Local normalized coordinates, with their holomorphic inverse lift. -/
structure AdaptedChart (p : Parameters) (ε : ℂ) (y : p.Surface ε) where
  chart : OpenPartialHomeomorph (p.Surface ε) E
  center : y ∈ chart.source
  i : A16
  j : A16
  k : A16
  patch_mem : ∀ w ∈ chart.source, w ∈ p.patch ε i.castSucc
  coordinates : ∀ w ∈ chart.source,
    chart w = freeCoords j k (p.sectionAt ε i.castSucc w)
  analytic : AnalyticOnNhd ℂ (p.sectionAt ε i.castSucc ∘ chart.symm) chart.target

variable {p : Parameters} {ε : ℂ} {y : p.Surface ε}

namespace AdaptedChart

variable (a : p.AdaptedChart ε y)

def lift : E → Ambient := p.sectionAt ε a.i.castSucc ∘ a.chart.symm

lemma lift_analytic : AnalyticOnNhd ℂ a.lift a.chart.target := a.analytic

lemma lift_fiber {w : E} (hw : w ∈ a.chart.target) : a.lift w ∈ p.fiber ε :=
  p.section_mem (a.patch_mem _ (a.chart.map_target hw))

lemma lift_normalized {w : E} (hw : w ∈ a.chart.target) : (a.lift w).1 a.i.castSucc = 1 :=
  p.section_normalized (a.patch_mem _ (a.chart.map_target hw))

lemma lift_project {w : E} (hw : w ∈ a.chart.target) :
    p.project ε ⟨a.lift w, a.lift_fiber hw⟩ = a.chart.symm w :=
  p.project_section (a.patch_mem _ (a.chart.map_target hw))

lemma lift_free {w : E} (hw : w ∈ a.chart.target) : freeCoords a.j a.k (a.lift w) = w :=
  (a.coordinates _ (a.chart.map_target hw)).symm.trans (a.chart.right_inv hw)

lemma lift_image {w : p.Surface ε} (hw : w ∈ a.chart.source) :
    a.lift (a.chart w) = p.sectionAt ε a.i.castSucc w := by
  rw [lift, Function.comp_apply, a.chart.left_inv hw]

def restrict (U : Set (p.Surface ε)) (h : IsOpen U) (hy : y ∈ U) : p.AdaptedChart ε y where
  chart := a.chart.restrOpen U h
  center := ⟨a.center, hy⟩
  i := a.i
  j := a.j
  k := a.k
  patch_mem := fun w hw => a.patch_mem w hw.1
  coordinates := fun w hw => a.coordinates w hw.1
  analytic := fun w hw => a.analytic w hw.1

lemma restrict_source (U : Set (p.Surface ε)) (h : IsOpen U) (hy : y ∈ U) :
    (a.restrict U h hy).chart.source = a.chart.source ∩ U := rfl

lemma restrict_lift (U : Set (p.Surface ε)) (h : IsOpen U) (hy : y ∈ U) :
    (a.restrict U h hy).lift = a.lift := rfl

end AdaptedChart

structure Box (p : Parameters) (ε : ℂ) (i j k : A16) where
  e : OpenPartialHomeomorph Ambient Full
  eq : ⇑e = p.augmented ε i j k
  analytic : AnalyticOnNhd ℂ e.symm e.target

namespace Box

variable {i j k : A16} (b : p.Box ε i j k)

def source : Set (p.Surface ε) :=
  p.patch ε i.castSucc ∩ p.sectionAt ε i.castSucc ⁻¹' b.e.source

def target : Set E := insert ⁻¹' b.e.target

def coord (_ : p.Box ε i j k) (w : p.Surface ε) : E := freeCoords j k (p.sectionAt ε i.castSucc w)

def inverse (y : p.Surface ε) (u : E) := p.projectOr y (b.e.symm (insert u))

lemma source_open : IsOpen b.source :=
  (p.section_continuous ε _).isOpen_inter_preimage (p.patch_open ε _) b.e.open_source

lemma target_open : IsOpen b.target := b.e.open_target.preimage insert_continuous

lemma insert_coord {w : p.Surface ε} (hw : w ∈ b.source) :
    insert (b.coord w) = b.e (p.sectionAt ε i.castSucc w) := by
  simp only [b.eq, augmented_eq, entry_apply, (p.section_mem hw.1).2, p.section_normalized hw.1]
  rfl

lemma map_source {w : p.Surface ε} (hw : w ∈ b.source) : b.coord w ∈ b.target := by
  change insert (b.coord w) ∈ b.e.target
  rw [b.insert_coord hw]
  exact b.e.map_source hw.2

lemma left {w : p.Surface ε} (hw : w ∈ b.source) : b.inverse y (b.coord w) = w := by
  rw [inverse, b.insert_coord hw, b.e.left_inv hw.2, p.projectOr_section y hw.1]

lemma inverse_properties {u : E} (hu : u ∈ b.target) :
    b.e.symm (insert u) ∈ p.fiber ε ∧
    (b.e.symm (insert u)).1 i.castSucc = 1 ∧ freeCoords j k (b.e.symm (insert u)) = u := by
  have he := b.e.right_inv (show insert u ∈ b.e.target from hu)
  conv_lhs at he => simp only [b.eq, augmented_eq, entry_apply]
  have hg : p.equations ε (b.e.symm (insert u)) = 0 := congrArg Prod.fst he
  have hn : (b.e.symm (insert u)).1 i.castSucc = 1 := congrArg (fun q : Full => q.2.1) he
  have hne : (b.e.symm (insert u)).1 ≠ 0 := by
    intro h
    rw [h, Pi.zero_apply] at hn
    exact zero_ne_one hn
  exact ⟨⟨hne,hg⟩, hn, congrArg (fun q : Full => q.2.2) he⟩

lemma inverse_patch {u : E} (hu : u ∈ b.target) (y : p.Surface ε) :
    b.inverse y u ∈ p.patch ε i.castSucc ∧
      p.sectionAt ε i.castSucc (b.inverse y u) = b.e.symm (insert u) :=
  p.projectOr_patch y (b.inverse_properties hu).1 (b.inverse_properties hu).2.1

lemma map_target {u : E} (hu : u ∈ b.target) (y : p.Surface ε) :
    b.inverse y u ∈ b.source := by
  refine ⟨(b.inverse_patch hu y).1, ?_⟩
  change p.sectionAt ε i.castSucc (b.inverse y u) ∈ b.e.source
  rw [(b.inverse_patch hu y).2]
  exact b.e.map_target hu

lemma right {u : E} (hu : u ∈ b.target) (y : p.Surface ε) : b.coord (b.inverse y u) = u := by
  rw [coord, (b.inverse_patch hu y).2]
  exact (b.inverse_properties hu).2.2

lemma inverse_analytic {u : E} (hu : u ∈ b.target) :
    AnalyticAt ℂ (b.e.symm ∘ insert) u :=
  (b.analytic _ hu).comp (insert_analytic u)

lemma coord_continuous : ContinuousOn b.coord b.source :=
  (freeCoords j k).continuous.comp_continuousOn
    ((p.section_continuous ε _).mono inter_subset_left)

lemma inverse_continuous (y : p.Surface ε) : ContinuousOn (b.inverse y) b.target :=
  (p.projectOr_continuous y).comp
    (show ContinuousOn (b.e.symm ∘ insert) b.target from
      fun _ hu => (b.inverse_analytic hu).continuousAt.continuousWithinAt)
    (fun _ hu => (b.inverse_properties hu).1)

def chart (y : p.Surface ε) : OpenPartialHomeomorph (p.Surface ε) E where
  toFun := b.coord
  invFun := b.inverse y
  source := b.source
  target := b.target
  map_source' := fun _ h => b.map_source h
  map_target' := fun _ h => b.map_target h y
  left_inv' := fun _ h => b.left h
  right_inv' := fun _ h => b.right h y
  continuousOn_toFun := b.coord_continuous
  continuousOn_invFun := b.inverse_continuous y
  open_source := b.source_open
  open_target := b.target_open

def adapted (hy : y ∈ b.source) : p.AdaptedChart ε y where
  chart := b.chart y
  center := hy
  i := i
  j := j
  k := k
  patch_mem := fun _ hw => hw.1
  coordinates := fun _ _ => rfl
  analytic := by
    intro w hw
    apply (b.inverse_analytic hw).congr
    filter_upwards [b.target_open.mem_nhds hw] with u hu
    exact (b.inverse_patch hu y).2.symm

end Box

theorem Smooth.adapted (hs : p.Smooth ε) (y : p.Surface ε) :
    Nonempty (p.AdaptedChart ε y) := by
  obtain ⟨i, j, k, hi, hb⟩ := hs (p.rep ε y).val (p.rep ε y).property
  have hn : y ∈ p.patch ε i.castSucc := hi
  have hc := p.bijective_act ε (inv_ne_zero hi) hb
  obtain ⟨e, he, heq, ha⟩ := local_analytic_inverse (p.augmented_analytic ε i j k _) hc
  let b : p.Box ε i j k := ⟨e, heq, ha⟩
  have hy : y ∈ b.source := ⟨hn, he⟩
  exact ⟨b.adapted hy⟩

def Smooth.charts (hs : p.Smooth ε) (y : p.Surface ε) : p.AdaptedChart ε y :=
  Classical.choice (hs.adapted y)

end Cotangent.Fermat.Parameters

end

/-!
# The complex manifold and its weakly semiample cotangent bundle

Any choice of adapted charts, including any open restrictions around the
chosen points, gives a complex atlas. At each point where the homogeneous
projection is immersive the determinant construction supplies the desired
symmetric differentials.
-/

noncomputable section

namespace Cotangent.Fermat.Parameters

open Set Filter Topology
open OMA.S_arxiv_2406_04139
open scoped Manifold ContDiff

variable {p : Parameters} {ε : ℂ}

lemma normalize_analytic (i : J) {z : Ambient} (h : z.1 i ≠ 0) :
    AnalyticAt ℂ (normalizeAt i) z := by
  have ha := ((entry i).analyticAt z).inv h
  exact (ha.fun_smul analyticAt_fst).prod ((ha.pow 12).fun_smul analyticAt_snd)

namespace AdaptedChart

variable {x y : p.Surface ε} (a : p.AdaptedChart ε x) (b : p.AdaptedChart ε y)

lemma transition_data {w : E} (hw : w ∈ a.chart.target)
    (hy : a.chart.symm w ∈ b.chart.source) :
    (a.lift w).1 b.i.castSucc ≠ 0 ∧
    b.chart (a.chart.symm w) = freeCoords b.j b.k (normalizeAt b.i.castSucc (a.lift w)) := by
  have he := a.lift_project hw
  have hm := b.patch_mem _ hy
  rw [← he] at hm
  refine ⟨p.project_patch.mp hm, ?_⟩
  rw [b.coordinates _ hy, ← he, p.section_project]

lemma transition_analytic {w : E} (hw : w ∈ a.chart.target)
    (hy : a.chart.symm w ∈ b.chart.source) :
    AnalyticAt ℂ (b.chart ∘ a.chart.symm) w := by
  have hn := (a.transition_data b hw hy).1
  have ha := (normalize_analytic b.i.castSucc hn).comp (a.lift_analytic w hw)
  apply (((freeCoords b.j b.k).analyticAt _).comp ha).congr
  have he : ∀ᶠ z in 𝓝 w, a.chart.symm z ∈ b.chart.source :=
    (a.chart.continuousAt_symm hw).preimage_mem_nhds (b.chart.open_source.mem_nhds hy)
  filter_upwards [a.chart.open_target.mem_nhds hw, he] with z hz hz'
  exact (a.transition_data b hz hz').2.symm

lemma lift_deriv_injective {w : E} (hw : w ∈ a.chart.target) :
    Function.Injective (fderiv ℂ a.lift w) := by
  have hd := (a.lift_analytic w hw).differentiableAt.hasFDerivAt
  have hc := (freeCoords a.j a.k).hasFDerivAt.comp w hd
  have he : freeCoords a.j a.k ∘ a.lift =ᶠ[𝓝 w] id := by
    filter_upwards [a.chart.open_target.mem_nhds hw] with z hz
    exact a.lift_free hz
  have hh := hc.unique ((hasFDerivAt_id (𝕜 := ℂ) w).congr_of_eventuallyEq he)
  have hl (v : E) : freeCoords a.j a.k (fderiv ℂ a.lift w v) = v :=
    DFunLike.congr_fun hh v
  exact Function.LeftInverse.injective (g := freeCoords a.j a.k) hl

lemma lift_deriv_tangent {w : E} (hw : w ∈ a.chart.target) (v : E) :
    fderiv ℂ (p.equations ε) (a.lift w) (fderiv ℂ a.lift w v) = 0 := by
  have hd := (a.lift_analytic w hw).differentiableAt.hasFDerivAt
  have hc := (p.equations_analytic ε _).differentiableAt.hasFDerivAt.comp w hd
  have he : p.equations ε ∘ a.lift =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [a.chart.open_target.mem_nhds hw] with z hz
    exact (a.lift_fiber hz).2
  have hh := hc.unique ((hasFDerivAt_const _ w).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun hh v

lemma base_deriv_injective (him : p.Immersed ε) {w : E} (hw : w ∈ a.chart.target) :
    Function.Injective (fderiv ℂ (fun z => (a.lift z).2) w) := by
  have hd := (a.lift_analytic w hw).differentiableAt.hasFDerivAt
  rw [hd.snd.fderiv]
  intro v v' hv
  apply a.lift_deriv_injective hw
  apply sub_eq_zero.mp
  apply him (a.lift w) (a.lift_fiber hw)
  · rw [map_sub, a.lift_deriv_tangent hw, a.lift_deriv_tangent hw, sub_self]
  · exact sub_eq_zero.mpr hv

end AdaptedChart

abbrev ChartFamily (p : Parameters) (ε : ℂ) := ∀ y : p.Surface ε, p.AdaptedChart ε y

namespace ChartFamily

variable (A : p.ChartFamily ε)

abbrev charting : ChartedSpace E (p.Surface ε) where
  atlas := Set.range fun y => (A y).chart
  chartAt := fun y => (A y).chart
  mem_chart_source := fun y => (A y).center
  chart_mem_atlas := fun y => ⟨y, rfl⟩

theorem manifold :
    letI := A.charting
    IsManifold (ComplexModel 2) ω (p.Surface ε) := by
  let _ := A.charting
  apply isManifold_of_contDiffOn
  rintro e e' ⟨x, rfl⟩ ⟨y, rfl⟩ z hz
  have h : z ∈ ((A x).chart.symm ≫ₕ (A y).chart).source := hz.1
  exact ((A x).transition_analytic (A y) h.1 h.2).contDiffAt.contDiffWithinAt

def lifts (him : p.Immersed ε) :
    letI := A.charting
    Lifts (p.Surface ε) explicit := by
  letI := A.charting
  refine {
    idx := fun y => (A y).i.castSucc
    pos := fun y z => ((A y).lift z).1
    base := fun y z => ((A y).lift z).2
    analytic := ?_
    diff := ?_
    normalized := ?_
    equation := ?_
    immersion := ?_
    projective := ?_ }
  · intro y z hz
    exact analyticAt_fst.comp ((A y).lift_analytic z hz)
  · intro y z hz
    exact (analyticAt_snd.comp ((A y).lift_analytic z hz)).differentiableAt.differentiableWithinAt
  · intro y z hz
    exact (A y).lift_normalized hz
  · intro y z hz
    exact ((p.equations_zero_iff ε _).mp ((A y).lift_fiber hz).2).1
  · intro y z hz
    exact (A y).base_deriv_injective him hz
  · intro x y w hx hy
    change w ∈ (A x).chart.source at hx
    change w ∈ (A y).chart.source at hy
    have hu := (A x).lift_project ((A x).chart.map_source hx)
    have hv := (A y).lift_project ((A y).chart.map_source hy)
    rw [(A x).chart.left_inv hx] at hu
    rw [(A y).chart.left_inv hy] at hv
    obtain ⟨c, hc, he⟩ := p.project_eq.mp (hu.trans hv.symm)
    exact ⟨c, hc, congrArg Prod.fst he⟩

theorem weak (him : p.Immersed ε) :
    letI := A.charting
    HasWeaklySemiampleCotangent (p.Surface ε) 2 := by
  let _ := A.charting
  let _ := A.manifold
  exact weak_of_explicit (A.lifts him)

end ChartFamily

theorem Ready.smooth_immersed (hp : p.Ready) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), p.Smooth ε ∧ p.Immersed ε :=
  (p.smooth_near.filter_mono nhdsWithin_le_nhds).and hp.immersion_near

end Cotangent.Fermat.Parameters

end

/-!
# Four homogeneous functions defining the map to the Fermat quartic

The functions never vanish simultaneously for all sufficiently small
parameters. Their cubes transform by a common scalar in the chosen charts.
-/

noncomputable section

namespace Cotangent.Fermat.Parameters

open Set Filter Topology

variable (p : Parameters)

def NoBasePoint (ε : ℂ) : Prop :=
  ∀ z ∈ p.fiber ε, ∃ r : A4, p.L ε r z.1 ≠ 0

lemma initial_nonzero {x : W} (hx : x ∈ initialSphere) :
    ∃ r : A4, x (firstFour r) ≠ 0 := by
  by_contra! h
  exact Initial.no_three hx.2 (sphereW_ne hx.1) 0 1 2
    (by decide) (by decide) (by decide) (h 0) (h 1) (h 2)

theorem noBasePoint_near : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), p.NoBasePoint ε := by
  have he : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ x ∈ sphereW, p.Cut ε x →
      ∃ r : A4, p.L ε r x ≠ 0 := by
    apply p.move_cut
    intro x hx
    obtain ⟨r, hr⟩ := initial_nonzero hx
    have hc : Continuous (fun q : ℂ × W => p.L q.1 r q.2) := by
      simp only [L_apply]
      fun_prop
    have hn : p.L 0 r x ≠ 0 := by rwa [L_zero]
    have hu : ∀ᶠ q : ℂ × W in 𝓝 (0,x), p.L q.1 r q.2 ≠ 0 :=
      hc.continuousAt.eventually_ne hn
    filter_upwards [hu] with q hq
    exact fun _ _ => ⟨r,hq⟩
  filter_upwards [he] with ε hε
  intro z hz
  obtain ⟨hc, hg, hf⟩ := (p.equations_zero_iff ε z).mp hz.2
  have hcut : p.Cut ε z.1 := ⟨⟨z.2, hc⟩, hg, hf⟩
  obtain ⟨c, _, hn⟩ := normalize hz.1
  obtain ⟨r, hr⟩ := hε _ hn (Cut.smul p hcut c)
  exact ⟨r, fun h => hr (by rw [map_smul, h, smul_zero])⟩

lemma quartic_identity (ε ζ : ℂ) (hζ : ζ ^ 4 = -1)
    {z : Ambient} (hz : z ∈ p.fiber ε) :
    (p.L ε 0 z.1 ^ 3) ^ 4 + (p.L ε 2 z.1 ^ 3) ^ 4 =
      (ζ * p.L ε 1 z.1 ^ 3) ^ 4 + (ζ * p.L ε 3 z.1 ^ 3) ^ 4 := by
  have hf := ((p.equations_zero_iff ε z).mp hz.2).2.2
  rw [F, Fin.sum_univ_four] at hf
  rw [mul_pow, mul_pow, hζ]
  linear_combination hf

variable {p} {ε : ℂ} {x y : p.Surface ε}

namespace AdaptedChart

variable (a : p.AdaptedChart ε x) (b : p.AdaptedChart ε y)

def component (r : A4) (w : E) : ℂ := p.L ε r (a.lift w).1 ^ 3

lemma component_analytic (r : A4) : AnalyticOnNhd ℂ (a.component r) a.chart.target := by
  intro w hw
  exact (((p.L ε r).analyticAt _).comp (analyticAt_fst.comp (a.lift_analytic w hw))).pow 3

lemma component_nonzero (hn : p.NoBasePoint ε) {w : E} (hw : w ∈ a.chart.target) :
    ∃ r, a.component r w ≠ 0 := by
  obtain ⟨r, hr⟩ := hn _ (a.lift_fiber hw)
  exact ⟨r, pow_ne_zero 3 hr⟩

lemma lift_overlap {v : p.Surface ε} (ha : v ∈ a.chart.source) (hb : v ∈ b.chart.source) :
    ∃ c : ℂ, c ≠ 0 ∧ b.lift (b.chart v) = act c (a.lift (a.chart v)) := by
  have hu := a.lift_project (a.chart.map_source ha)
  have hv := b.lift_project (b.chart.map_source hb)
  rw [a.chart.left_inv ha] at hu
  rw [b.chart.left_inv hb] at hv
  exact p.project_eq.mp (hu.trans hv.symm)

lemma component_overlap {v : p.Surface ε} (ha : v ∈ a.chart.source) (hb : v ∈ b.chart.source) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ r, b.component r (b.chart v) = d * a.component r (a.chart v) := by
  obtain ⟨c, hc, he⟩ := a.lift_overlap b ha hb
  refine ⟨c ^ 3, pow_ne_zero _ hc, fun r => ?_⟩
  simp [component, he, act, mul_pow]

end AdaptedChart

lemma Ready.usable_near (hp : p.Ready) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), p.Smooth ε ∧ p.Immersed ε ∧ p.NoBasePoint ε :=
  (p.smooth_near.filter_mono nhdsWithin_le_nhds).and (hp.immersion_near.and p.noBasePoint_near)

abbrev QuarticPoint := (ℂ × ℂ) × (ℂ × ℂ)

def quartic (p : Parameters) (ε ζ : ℂ) (z : Ambient) : QuarticPoint :=
  ((p.L ε 0 z.1 ^ 3, p.L ε 2 z.1 ^ 3), (ζ * p.L ε 1 z.1 ^ 3, ζ * p.L ε 3 z.1 ^ 3))

lemma quartic_analytic (p : Parameters) (ε ζ : ℂ) (z : Ambient) :
    AnalyticAt ℂ (p.quartic ε ζ) z := by
  have hc (r : A4) : AnalyticAt ℂ (fun a : Ambient => p.L ε r a.1 ^ 3) z :=
    (((p.L ε r).analyticAt z.1).comp analyticAt_fst).pow 3
  exact ((hc 0).prod (hc 2)).prod
    ((analyticAt_const.mul (hc 1)).prod (analyticAt_const.mul (hc 3)))

lemma quartic_act (p : Parameters) (ε ζ c : ℂ) (z : Ambient) :
    p.quartic ε ζ (act c z) = c ^ 3 • p.quartic ε ζ z := by
  ext <;> simp [quartic, act, mul_pow] <;> ring

lemma quartic_equation (ζ : ℂ) (hζ : ζ ^ 4 = -1) {z : Ambient} (hz : z ∈ p.fiber ε) :
    (p.quartic ε ζ z).1.1 ^ 4 + (p.quartic ε ζ z).1.2 ^ 4 =
      (p.quartic ε ζ z).2.1 ^ 4 + (p.quartic ε ζ z).2.2 ^ 4 :=
  p.quartic_identity ε ζ hζ hz

lemma quartic_nonzero (hn : p.NoBasePoint ε) (ζ : ℂ) (hζ : ζ ^ 4 = -1)
    {z : Ambient} (hz : z ∈ p.fiber ε) : p.quartic ε ζ z ≠ 0 := by
  have hζ' : ζ ≠ 0 := fun h => by rw [h] at hζ; norm_num at hζ
  obtain ⟨r, hr⟩ := hn z hz
  have h := pow_ne_zero 3 hr
  intro he
  fin_cases r
  · exact h (congrArg (fun q : QuarticPoint => q.1.1) he)
  · exact mul_ne_zero hζ' h (congrArg (fun q : QuarticPoint => q.2.1) he)
  · exact h (congrArg (fun q : QuarticPoint => q.1.2) he)
  · exact mul_ne_zero hζ' h (congrArg (fun q : QuarticPoint => q.2.2) he)

namespace AdaptedChart

variable (a : p.AdaptedChart ε x) (b : p.AdaptedChart ε y)

def quartic (ζ : ℂ) : E → QuarticPoint := p.quartic ε ζ ∘ a.lift

lemma quartic_analytic (ζ : ℂ) : AnalyticOnNhd ℂ (a.quartic ζ) a.chart.target :=
  fun _ hw => (p.quartic_analytic _ _ _).comp (a.lift_analytic _ hw)

lemma quartic_equation (ζ : ℂ) (hζ : ζ ^ 4 = -1) {w : E} (hw : w ∈ a.chart.target) :
    (a.quartic ζ w).1.1 ^ 4 + (a.quartic ζ w).1.2 ^ 4 =
      (a.quartic ζ w).2.1 ^ 4 + (a.quartic ζ w).2.2 ^ 4 :=
  Parameters.quartic_equation ζ hζ (a.lift_fiber hw)

lemma quartic_nonzero (hn : p.NoBasePoint ε) (ζ : ℂ) (hζ : ζ ^ 4 = -1)
    {w : E} (hw : w ∈ a.chart.target) : a.quartic ζ w ≠ 0 :=
  Parameters.quartic_nonzero hn ζ hζ (a.lift_fiber hw)

lemma lift_other {w : E} (hw : w ∈ a.chart.target) (hb : a.chart.symm w ∈ b.chart.source) :
    b.lift (b.chart (a.chart.symm w)) = normalizeAt b.i.castSucc (a.lift w) := by
  rw [b.lift_image hb, ← a.lift_project hw, p.section_project]

/-- On overlaps, all four local functions change by a common nonvanishing
holomorphic scalar. The relation holds on a full neighborhood. -/
theorem quartic_germ (ζ : ℂ) {w : E} (hw : w ∈ a.chart.target)
    (hb : a.chart.symm w ∈ b.chart.source) :
    ∃ c : E → ℂ, AnalyticAt ℂ c w ∧ c w ≠ 0 ∧
      ∀ᶠ z in 𝓝 w, b.quartic ζ (b.chart (a.chart.symm z)) = c z • a.quartic ζ z := by
  have hn := (a.transition_data b hw hb).1
  let c := fun z => ((a.lift z).1 b.i.castSucc)⁻¹ ^ 3
  have ha := ((entry b.i.castSucc).analyticAt _).comp (a.lift_analytic w hw)
  refine ⟨c, (ha.inv hn).pow 3, pow_ne_zero _ (inv_ne_zero hn), ?_⟩
  have he : ∀ᶠ z in 𝓝 w, a.chart.symm z ∈ b.chart.source :=
    (a.chart.continuousAt_symm hw).preimage_mem_nhds (b.chart.open_source.mem_nhds hb)
  filter_upwards [a.chart.open_target.mem_nhds hw, he] with z hz hz'
  rw [quartic, Function.comp_apply, a.lift_other b hz hz', normalizeAt, p.quartic_act]
  rfl

lemma quartic_project (ζ : ℂ) (z : p.fiber ε)
    (hz : p.project ε z ∈ a.chart.source) :
    a.quartic ζ (a.chart (p.project ε z)) =
      (z.val.1 a.i.castSucc)⁻¹ ^ 3 • p.quartic ε ζ z.val := by
  rw [quartic, Function.comp_apply, a.lift_image hz, section_project, normalizeAt, quartic_act]

lemma quartic_restrict (ζ : ℂ) (U : Set (p.Surface ε)) (h : IsOpen U) (hy : x ∈ U) :
    (a.restrict U h hy).quartic ζ = a.quartic ζ := rfl

end AdaptedChart

end Cotangent.Fermat.Parameters

end

/-!
# Shrinking the chart atlas

A local analytic construction can be made on an entire chart by replacing
that chart with a smaller one. The homogeneous representatives are unchanged.
-/

noncomputable section

namespace Cotangent.Fermat.Parameters

open Set Filter Topology

variable {p : Parameters} {ε : ℂ} {y : p.Surface ε}

namespace AdaptedChart

variable (a : p.AdaptedChart ε y)

def restrictTarget (U : Set E) (hU : IsOpen U) (hy : a.chart y ∈ U) :
    p.AdaptedChart ε y :=
  a.restrict (a.chart.source ∩ a.chart ⁻¹' U)
    (a.chart.continuousOn.isOpen_inter_preimage a.chart.open_source hU) ⟨a.center,hy⟩

lemma restrictTarget_subset (U : Set E) (hU : IsOpen U) (hy : a.chart y ∈ U) :
    (a.restrictTarget U hU hy).chart.target ⊆ U := by
  intro w hw
  have h : a.chart (a.chart.symm w) ∈ U := hw.2.2
  rwa [a.chart.right_inv hw.1] at h

lemma restrictTarget_lift (U : Set E) (hU : IsOpen U) (hy : a.chart y ∈ U) :
    (a.restrictTarget U hU hy).lift = a.lift := rfl

lemma restrictTarget_quartic (ζ : ℂ) (U : Set E) (hU : IsOpen U) (hy : a.chart y ∈ U) :
    (a.restrictTarget U hU hy).quartic ζ = a.quartic ζ := rfl

theorem shrink {P : E → Prop} (h : ∀ᶠ w in 𝓝 (a.chart y), P w) :
    ∃ b : p.AdaptedChart ε y, b.lift = a.lift ∧
      (∀ w ∈ b.chart.target, P w) ∧ b.chart.target ⊆ a.chart.target := by
  obtain ⟨U, hU, ho, hy⟩ := mem_nhds_iff.mp h
  exact ⟨a.restrictTarget U ho hy, rfl,
    fun _ hw => hU (a.restrictTarget_subset U ho hy hw), fun _ hw => hw.1⟩

theorem shrink_quartic (ζ : ℂ) {P : QuarticPoint → Prop}
    (h : ∀ᶠ q in 𝓝 (a.quartic ζ (a.chart y)), P q) :
    ∃ b : p.AdaptedChart ε y, b.quartic ζ = a.quartic ζ ∧
      ∀ w ∈ b.chart.target, P (b.quartic ζ w) := by
  have hc := (a.quartic_analytic ζ _ (a.chart.map_source a.center)).continuousAt
  obtain ⟨b, hb, hh, _⟩ := a.shrink (hc.eventually h)
  have he : b.quartic ζ = a.quartic ζ := by rw [quartic, quartic, hb]
  exact ⟨b, he, by rw [he]; exact hh⟩

end AdaptedChart

theorem Smooth.choose_charts (hs : p.Smooth ε) (hn : p.NoBasePoint ε)
    (ζ : ℂ) (hζ : ζ ^ 4 = -1) {I : Type*} (P : I → QuarticPoint → Prop)
    (h : ∀ q : QuarticPoint, q ≠ 0 → q.1.1 ^ 4 + q.1.2 ^ 4 = q.2.1 ^ 4 + q.2.2 ^ 4 →
      ∃ i, ∀ᶠ r in 𝓝 q, P i r) :
    ∃ (A : p.ChartFamily ε) (idx : p.Surface ε → I),
      ∀ y w, w ∈ (A y).chart.target → P (idx y) ((A y).quartic ζ w) := by
  have he (y : p.Surface ε) :
      ∃ (a : p.AdaptedChart ε y) (i : I),
        ∀ w ∈ a.chart.target, P i (a.quartic ζ w) := by
    let a := hs.charts y
    have hc := a.chart.map_source a.center
    obtain ⟨i, hi⟩ := h _ (a.quartic_nonzero hn ζ hζ hc) (a.quartic_equation ζ hζ hc)
    obtain ⟨b, _, hb⟩ := a.shrink_quartic ζ hi
    exact ⟨b, i, hb⟩
  choose A idx hA using he
  exact ⟨A, idx, hA⟩

end Cotangent.Fermat.Parameters

end

/-!
# Simple connectivity of the initial diagonal surface

We work before projectivizing and keep the three complex base coordinates.
In the real locus of the base the total space is glued from finitely many
copies of punctured real three-space. The sheets differ by twelfth roots of
unity and agree along punctured planes. Each pair of planes meets off the
origin, so successive changes of root have compatible path classes.

The punctured complex cone has two open sets according as the real or the
imaginary part of the base is nonzero. Each deforms onto a copy of the real
cover. Their overlap is path connected. Finally, the projective quotient has
continuous local sections and path-connected orbits.
-/

noncomputable section

open Set Filter Topology

namespace OpenCoverGlue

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

end OpenCoverGlue
end

/- Path classes with varying endpoints. A marking of a map assigns a path
from a fixed origin to each image point, compatibly with paths in the source.
Markings transport along homotopies. This lets us glue on closed sheets when
there is a local contraction preserving all sheets through the center. -/

noncomputable section
open Set Topology
open scoped unitInterval ContinuousMap
open Path.Homotopic.Quotient

namespace Cotangent.Sheets
variable {X B D : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace D]

abbrev Reach (o : X) := Σ x : X, Path.Homotopic.Quotient o x

variable {o : X}

def Links (a b : Reach o) (γ : I → X) : Prop :=
  ∃ p : Path a.1 b.1, (∀ t, p t = γ t) ∧ trans a.2 (mk p) = b.2

theorem links_iff {a b : Reach o} {x y : X} (hx : a.1 = x) (hy : b.1 = y) (p : Path x y) :
    Links a b p ↔ trans (a.2.cast rfl hx.symm) (mk p) = b.2.cast rfl hy.symm := by
  subst x y
  rw [cast_rfl_rfl, cast_rfl_rfl]
  constructor
  · rintro ⟨q,hq,he⟩
    rwa [show p = q from (Path.ext (funext hq)).symm]
  · exact fun h => ⟨p,fun _ => rfl,h⟩

theorem Links.unique {a b c : Reach o} {γ : I → X} (h : Links a b γ)
    (k : Links a c γ) : b = c := by
  obtain ⟨y,b⟩ := b
  obtain ⟨z,c⟩ := c
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,f⟩ := k
  have he (t : I) := (hp t).trans (hq t).symm
  have hy : y = z := p.target.symm.trans ((he 1).trans q.target)
  subst z
  have eq : p = q := Path.ext (funext he)
  subst q
  exact congrArg (Sigma.mk y) (e.symm.trans f)

structure Marks (f : B → X) (c : B → Reach o) : Prop where
  point : ∀ b, (c b).1 = f b
  along : ∀ {x y : B} (p : Path x y), Links (c x) (c y) (fun t => f (p t))

theorem Marks.comp {f : B → X} {c : B → Reach o} (h : Marks f c)
    {g : D → B} (hg : Continuous g) : Marks (f ∘ g) (c ∘ g) :=
  ⟨fun d => h.point (g d), fun p => h.along (p.map hg)⟩

theorem Marks.agree {f g : B → X} {c d : B → Reach o} (h : Marks f c) (k : Marks g d)
    {U : Set B} (hc : IsPathConnected U) (he : ∀ b ∈ U, f b = g b)
    {x : B} (hx : x ∈ U) (ha : c x = d x) (y : B) (hy : y ∈ U) : c y = d y := by
  obtain ⟨p,hp⟩ := hc.joinedIn _ hx _ hy
  have h₁ := h.along p
  have eq : (fun t => f (p t)) = fun t => g (p t) := funext fun t => he _ (hp t)
  rw [ha,eq] at h₁
  exact h₁.unique (k.along p)

theorem marks_exists [SimplyConnectedSpace B] {f : B → X} (hf : Continuous f)
    (x : B) (a : Reach o) (ha : a.1 = f x) :
    ∃ c : B → Reach o, Marks f c ∧ c x = a := by
  obtain ⟨z,q⟩ := a
  change z = f x at ha
  subst z
  let r (y : B) := PathConnectedSpace.somePath x y
  let c (y : B) : Reach o := ⟨f y, trans q (mk ((r y).map hf))⟩
  have eq {y : B} (p s : Path x y) : mk (p.map hf) = mk (s.map hf) :=
    Path.Homotopic.Quotient.eq.mpr ((SimplyConnectedSpace.paths_homotopic p s).map ⟨f,hf⟩)
  refine ⟨c, ⟨fun _ => rfl,?_⟩, ?_⟩
  · intro y z p
    refine ⟨p.map hf, fun _ => rfl, ?_⟩
    change trans (trans q (mk ((r y).map hf))) (mk (p.map hf)) = trans q (mk ((r z).map hf))
    rw [trans_assoc, ← mk_trans, ← Path.map_trans, eq _ (r z)]
  · change (⟨f x, trans q (mk ((r x).map hf))⟩ : Reach o) = ⟨f x,q⟩
    rw [eq _ (Path.refl x), show (Path.refl x).map hf = Path.refl (f x) from rfl, mk_refl, trans_refl]

theorem Marks.homotopy {f g : C(B,X)} {c d : B → Reach o} (h : Marks f c)
    (H : f.Homotopy g) (hd : ∀ x, (d x).1 = g x)
    (he : ∀ x, Links (c x) (d x) (H.evalAt x)) : Marks g d := by
  refine ⟨hd, ?_⟩
  intro x y p
  have a := (links_iff (h.point x) (h.point y) (p.map f.continuous)).mp (h.along p)
  have b (z : B) := (links_iff (h.point z) (hd z) (H.evalAt z)).mp (he z)
  have e := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H p)
  rw [mk_trans, mk_trans] at e
  apply (links_iff (hd x) (hd y) (p.map g.continuous)).mpr
  rw [← b, ← b, trans_assoc, ← e, ← trans_assoc, a]

theorem marks_const (a : Reach o) :
    Marks (fun _ : B => a.1) (fun _ => a) :=
  ⟨fun _ => rfl, fun _ => ⟨Path.refl _,fun _ => rfl, by simp⟩⟩

theorem simple_local {ι : Type} (c : X → Reach o) (hc : ∀ x, (c x).1 = x)
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hu : ∀ x, ∃ i, x ∈ U i)
    (hm : ∀ i, Marks (fun x : U i => x.val) (fun x => c x.val)) :
    SimplyConnectedSpace X := by
  let d (x : X) := (c x).2.cast rfl (hc x).symm
  have join (x : X) : Joined o x := ⟨(d x).out⟩
  have ok (i : ι) {x y : X} (p : Path x y) (hp : ∀ t, p t ∈ U i) :
      trans (d x) (mk p) = d y := by
    let x' : U i := ⟨x, by simpa using hp 0⟩
    let y' : U i := ⟨y, by simpa using hp 1⟩
    let q : Path x' y' :=
      { toFun := fun t => ⟨p t, hp t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    exact (links_iff (hc x) (hc y) p).mp ((hm i).along q)
  refine simply_connected_iff_paths_homotopic'.mpr
    ⟨⟨⟨o⟩, fun x y => (join x).symm.trans (join y)⟩, ?_⟩
  intro x y p q
  have e := (OpenCoverGlue.section_on_paths o d U ho hu ok p).trans
    (OpenCoverGlue.section_on_paths o d U ho hu ok q).symm
  apply Path.Homotopic.Quotient.eq.mp
  simpa only [← trans_assoc, symm_trans, refl_trans] using congrArg ((d x).symm.trans) e

end Cotangent.Sheets
end

/- Index the sheets by a finite list of choices. Changing a single choice
leaves the point fixed on its branching locus. We extend compatible markings
one index at a time. Intersecting two branching loci allows a newly added
change to commute with every previous one. -/

noncomputable section
open Set Topology

namespace Cotangent.Sheets
variable {X B ι A : Type} [TopologicalSpace X] [TopologicalSpace B]

def Apart (i : ι) (d e : ι → A) : Prop := ∀ j, j ≠ i → d j = e j

theorem join_labels [Fintype ι] {R : Type} (f : (ι → A) → R) {P : ι → Prop}
    (h : ∀ i d e, Apart i d e → P i → f d = f e)
    (d e : ι → A) (he : ∀ i, d i ≠ e i → P i) : f d = f e := by
  classical
  have aux (S : Finset ι) (a : ι → A) (ha : ∀ i, a i ≠ e i → P i ∧ i ∈ S) :
      f a = f e := by
    induction S using Finset.induction_on generalizing a with
    | empty =>
      have : a = e := by
        funext i
        by_contra hne
        exact Finset.notMem_empty _ (ha i hne).2
      rw [this]
    | @insert i S hi ih =>
      by_cases hne : a i = e i
      · apply ih
        intro j hj
        have hji : j ≠ i := by rintro rfl; contradiction
        exact ⟨(ha j hj).1, (Finset.mem_insert.mp (ha j hj).2).resolve_left hji⟩
      · let b := Function.update a i (e i)
        have eq : Apart i a b := by
          intro j hj
          simp [b,hj]
        refine (h i _ _ eq (ha i hne).1).trans (ih b ?_)
        intro j hj
        have hji : j ≠ i := by
          rintro rfl
          simp [b] at hj
        have hh := ha j (by simpa [b,hji] using hj)
        exact ⟨hh.1, (Finset.mem_insert.mp hh.2).resolve_left hji⟩
  exact aux Finset.univ d fun i hi => ⟨he i hi,Finset.mem_univ _⟩

theorem compatible [Fintype ι] [SimplyConnectedSpace B]
    (Z : ι → Set B) (hc : ∀ i, IsPathConnected (Z i))
    (hi : ∀ i j, (Z i ∩ Z j).Nonempty)
    (b₀ : B) (d₀ : ι → A) (o : X) (s : (ι → A) → B → X)
    (h₀ : s d₀ b₀ = o) (hs : ∀ d, Continuous (s d))
    (hz : ∀ i d e, Apart i d e → ∀ b ∈ Z i, s d b = s e b) :
    ∃ c : (ι → A) → B → Reach o, (∀ d, Marks (s d) (c d)) ∧
      ∀ i d e, Apart i d e → ∀ b ∈ Z i, c d b = c e b := by
  classical
  suffices ∀ S : Finset ι, (∀ d e : ι → A, (∀ i ∈ S, d i = e i) → s d = s e) →
      ∃ c : (ι → A) → B → Reach o, (∀ d, Marks (s d) (c d)) ∧
        ∀ i d e, Apart i d e → ∀ b ∈ Z i, c d b = c e b from
    this Finset.univ (fun d e h => congrArg s (funext fun i => h i (Finset.mem_univ _)))
  intro S
  induction S using Finset.induction_on generalizing s with
  | empty =>
    intro he
    obtain ⟨c,hc',_⟩ := marks_exists (hs d₀) b₀ (⟨o,Path.Homotopic.Quotient.refl o⟩ : Reach o)
      h₀.symm
    refine ⟨fun _ => c, fun d => ?_, fun _ _ _ _ _ _ => rfl⟩
    rw [he d d₀ (by simp)]
    exact hc'
  | @insert i S _ ih =>
    intro he
    let reset (d : ι → A) := Function.update d i (d₀ i)
    have apart (d) : Apart i (reset d) d := fun j hj => by simp [reset,hj]
    have changes (j) (d e : ι → A) (h : Apart j d e) : Apart j (reset d) (reset e) := by
      intro k hk
      by_cases hki : k = i
      · simp [reset,hki]
      · simp [reset,hki,h k hk]
    have eq₀ : s (reset d₀) b₀ = o := by simpa [reset] using h₀
    obtain ⟨a,ma,ea⟩ := ih (fun d => s (reset d)) eq₀ (fun d => hs (reset d))
      (fun j d e h => hz j _ _ (changes j d e h)) (by
        intro d e h
        apply he
        intro j hj
        by_cases hji : j = i
        · simp [reset,hji]
        · simp [reset,hji,h j ((Finset.mem_insert.mp hj).resolve_left hji)])
    obtain ⟨x,hx⟩ := (hc i).nonempty
    have anchor (d : ι → A) : (a d x).1 = s d x :=
      ((ma d).point x).trans (hz i _ _ (apart d) x hx)
    choose c mc ec using fun d => marks_exists (hs d) x (a d x) (anchor d)
    have meet (d : ι → A) (y : B) (hy : y ∈ Z i) : a d y = c d y :=
      (ma d).agree (mc d) (hc i) (hz i _ _ (apart d)) hx (ec d).symm y hy
    refine ⟨c,mc,?_⟩
    intro j d e h y hy
    obtain ⟨z,hzi,hzj⟩ := hi i j
    have eq : c d z = c e z := (meet d z hzi).symm.trans
      ((ea j d e h z hzj).trans (meet e z hzi))
    exact (mc d).agree (mc e) (hc j) (hz j d e h) hzj eq y hy

theorem global_marking [Fintype ι] [SimplyConnectedSpace B]
    (Z : ι → Set B) (hc : ∀ i, IsPathConnected (Z i))
    (hi : ∀ i j, (Z i ∩ Z j).Nonempty)
    (b₀ : B) (d₀ : ι → A) (s : (ι → A) → B → X) (p : X → B)
    (hs : ∀ d, Continuous (s d)) (hp : ∀ d b, p (s d b) = b)
    (hu : ∀ x, ∃ d, s d (p x) = x)
    (hz : ∀ d e b, s d b = s e b ↔ ∀ i, d i ≠ e i → b ∈ Z i) :
    ∃ c : X → Reach (s d₀ b₀), (∀ x, (c x).1 = x) ∧ ∀ d, Marks (s d) (c ∘ s d) := by
  obtain ⟨a,ma,ea⟩ := compatible Z hc hi b₀ d₀ _ s rfl hs (by
    intro i d e h b hb
    apply (hz _ _ _).mpr
    intro j hj
    have eq : j = i := by by_contra hji; exact hj (h j hji)
    rwa [eq])
  choose d hd using hu
  let c (x : X) := a (d x) (p x)
  refine ⟨c, fun x => ((ma _).point _).trans (hd x), ?_⟩
  intro e
  have eq : c ∘ s e = a e := by
    funext b
    change a (d (s e b)) (p (s e b)) = a e b
    rw [hp]
    have h := hd (s e b)
    rw [hp] at h
    exact join_labels (fun v => a v b) (P := fun i => b ∈ Z i)
      (fun i r t h h' => ea i r t h b h') _ _ ((hz _ _ _).mp h)
  rw [eq]
  exact ma e

end Cotangent.Sheets
end

/- The sheets are closed. Around a point, discard every sheet not containing
it and use a local contraction of the base. If the contraction respects
coincidences of sheets it lifts continuously, by the finite closed cover. -/

noncomputable section
open Set Topology
open scoped unitInterval ContinuousMap

namespace Cotangent.Sheets
variable {X B D ι A : Type} [TopologicalSpace X] [TopologicalSpace B] [T2Space X]

omit [T2Space X] in
theorem continuous_closed_pieces {Y : Type} [TopologicalSpace Y] [Finite D]
    (f : Y → X) (s : D → Set Y) (hs : ∀ d, IsClosed (s d))
    (hu : ∀ y, ∃ d, y ∈ s d) (g : D → Y → X) (hg : ∀ d, Continuous (g d))
    (he : ∀ d y, y ∈ s d → f y = g d y) : Continuous f := by
  refine continuous_iff_isClosed.mpr ?_
  intro C hC
  have eq : f ⁻¹' C = ⋃ d, s d ∩ (g d ⁻¹' C) := by
    ext y
    constructor
    · intro hy
      obtain ⟨d,hd⟩ := hu y
      exact mem_iUnion.mpr ⟨d,hd, show g d y ∈ C by rwa [← he d y hd]⟩
    · intro hy
      obtain ⟨d,hd,h⟩ := mem_iUnion.mp hy
      change f y ∈ C
      rw [he d y hd]
      exact h
  rw [eq]
  exact isClosed_iUnion_of_finite fun d => (hs d).inter (hC.preimage (hg d))

def neighborhood (s : D → B → X) (p : X → B) (x : X) (U : Set B) : Set X :=
  {y | p y ∈ U ∧ ∀ d, s d (p y) = y → s d (p x) = x}

theorem open_neighborhood [Finite D] {s : D → B → X} {p : X → B}
    (hs : ∀ d, Continuous (s d)) (hp : Continuous p) (x : X) {U : Set B} (ho : IsOpen U) :
    IsOpen (neighborhood s p x U) := by
  have e : neighborhood s p x U =
      (p ⁻¹' U) ∩ ⋂ d, {y | s d (p y) = y → s d (p x) = x} := by
    ext y
    simp [neighborhood]
  rw [e]
  apply (ho.preimage hp).inter
  apply isOpen_iInter_of_finite
  intro d
  by_cases hd : s d (p x) = x
  · simp [hd]
  · simp only [hd, imp_false]
    exact isOpen_ne_fun ((hs d).comp hp) continuous_id

theorem marked_neighborhood [Finite D] {s : D → B → X} {p : X → B}
    (hs : ∀ d, Continuous (s d)) (hp : Continuous p) (hu : ∀ y, ∃ d, s d (p y) = y)
    {o : X} {c : X → Reach o} (hc : ∀ y, (c y).1 = y)
    (hm : ∀ d, Marks (s d) (c ∘ s d))
    (x : X) (U : Set B) (F : I × U → B) (hF : Continuous F)
    (h₀ : ∀ y : U, F (0,y) = p x) (h₁ : ∀ y : U, F (1,y) = y.val)
    (he : ∀ d e t (y : U), s d (p x) = s e (p x) → s d y.val = s e y.val →
      s d (F (t,y)) = s e (F (t,y))) :
    Marks (fun y : neighborhood s p x U => y.val) (fun y => c y.val) := by
  let W := neighborhood s p x U
  let r (y : W) : U := ⟨p y.val,y.property.1⟩
  have hr : Continuous r := (hp.comp continuous_subtype_val).subtype_mk _
  choose d hd using hu
  let G (q : I × W) := s (d q.2.val) (F (q.1,r q.2))
  have lift (e : D) (q : I × W) (h : s e (p q.2.val) = q.2.val) :
      G q = s e (F (q.1,r q.2)) :=
    he _ _ _ _ ((q.2.property.2 _ (hd _)).trans (q.2.property.2 _ h).symm)
      ((hd _).trans h.symm)
  have cont : Continuous G := by
    apply continuous_closed_pieces G
      (fun e => {q | s e (p q.2.val) = q.2.val}) _ _
      (fun e q => s e (F (q.1,r q.2))) _ lift
    · intro e
      have h : Continuous (fun q : I × W => q.2.val) := continuous_subtype_val.comp continuous_snd
      exact isClosed_eq ((hs e).comp (hp.comp h)) h
    · exact fun q => ⟨d q.2.val,hd _⟩
    · intro e
      exact (hs e).comp (hF.comp (continuous_fst.prodMk (hr.comp continuous_snd)))
  let H : (ContinuousMap.const W x).Homotopy (⟨Subtype.val,continuous_subtype_val⟩ : C(W,X)) :=
    { toFun := G
      continuous_toFun := cont
      map_zero_left := by
        intro y
        change s (d y.val) (F (0,r y)) = x
        rw [h₀]
        exact y.property.2 _ (hd _)
      map_one_left := by
        intro y
        change s (d y.val) (F (1,r y)) = y.val
        rw [h₁]
        exact hd _ }
  have m : Marks (ContinuousMap.const W x) (fun _ => c x) := by
    have h := marks_const (B := W) (c x)
    rw [hc x] at h
    exact h
  refine m.homotopy H (fun y => hc y.val) ?_
  intro y
  let path : Path (p x) (p y.val) :=
    { toFun := fun t => F (t,r y)
      continuous_toFun := hF.comp (continuous_id.prodMk continuous_const)
      source' := h₀ _
      target' := h₁ _ }
  have h := (hm (d y.val)).along path
  rw [Function.comp_apply, Function.comp_apply, y.property.2 _ (hd _), hd] at h
  exact h

theorem simple_sheets [Fintype ι] [Finite A] [SimplyConnectedSpace B]
    (Z : ι → Set B) (hc : ∀ i, IsPathConnected (Z i))
    (hi : ∀ i j, (Z i ∩ Z j).Nonempty)
    (b₀ : B) (d₀ : ι → A) (s : (ι → A) → B → X) (p : X → B)
    (hs : ∀ d, Continuous (s d)) (hp : Continuous p) (hr : ∀ d b, p (s d b) = b)
    (hu : ∀ x, ∃ d, s d (p x) = x)
    (hz : ∀ d e b, s d b = s e b ↔ ∀ i, d i ≠ e i → b ∈ Z i)
    (star : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ F : I × U → B, Continuous F ∧ (∀ y : U, F (0,y) = b) ∧ (∀ y : U, F (1,y) = y.val) ∧
        ∀ i t (y : U), b ∈ Z i → y.val ∈ Z i → F (t,y) ∈ Z i) :
    SimplyConnectedSpace X := by
  obtain ⟨c,hc',hm⟩ := global_marking Z hc hi b₀ d₀ s p hs hr hu hz
  choose U ho hb F hF h₀ h₁ he using star
  apply simple_local c hc' (fun x => neighborhood s p x (U (p x)))
    (fun x => open_neighborhood hs hp _ (ho _))
  · exact fun x => ⟨x,hb _,fun _ h => h⟩
  · intro x
    apply marked_neighborhood hs hp hu hc' hm x _ (F _) (hF _) (h₀ _) (h₁ _)
    intro d e t y hx hy
    exact (hz _ _ _).mpr fun i h =>
      he _ i t y ((hz _ _ _).mp hx i h) ((hz _ _ _).mp hy i h)

end Cotangent.Sheets
end

noncomputable section
open Set Topology
open scoped unitInterval ContinuousMap
open Path.Homotopic.Quotient

namespace Cotangent.Sheets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem simple_mark {o : X} {d : X → Reach o} (h : Marks id d) : SimplyConnectedSpace X :=
  simple_local d h.point (fun _ : Unit => Set.univ) (fun _ => isOpen_univ)
    (fun _ => ⟨(),mem_univ _⟩) (fun _ => h.comp continuous_subtype_val)

theorem simple_homotopy [SimplyConnectedSpace X] (g : C(X,Y)) (f : C(Y,X))
    (H : (g.comp f).Homotopy (ContinuousMap.id Y)) : SimplyConnectedSpace Y := by
  let x : X := Classical.arbitrary X
  obtain ⟨c,m,_⟩ := marks_exists g.continuous x
    (⟨g x,refl _⟩ : Reach (g x)) rfl
  let d (y : Y) : Reach (g x) :=
    ⟨y,trans ((c (f y)).2.cast rfl (m.point _).symm) (mk (H.evalAt y))⟩
  have hm : Marks (g.comp f) (c ∘ f) := m.comp f.continuous
  apply simple_mark (d := d)
  apply hm.homotopy H (fun _ => rfl)
  intro y
  apply (links_iff (hm.point y) (show (d y).1 = ContinuousMap.id Y y from rfl) (H.evalAt y)).mpr
  exact (cast_rfl_rfl (d y).2).symm

theorem simple_quotient [SimplyConnectedSpace X] (π : X → Y) (hp : Continuous π)
    (join : ∀ a b, π a = π b → ∃ q : Path a b, ∀ t, π (q t) = π a)
    (U : Y → Set Y) (ho : ∀ y, IsOpen (U y)) (hy : ∀ y, y ∈ U y)
    (s : ∀ y, U y → X) (hs : ∀ y, Continuous (s y))
    (he : ∀ y (z : U y), π (s y z) = z.val) : SimplyConnectedSpace Y := by
  let x : X := Classical.arbitrary X
  obtain ⟨c,m,_⟩ := marks_exists hp x
    (⟨π x,refl _⟩ : Reach (π x)) rfl
  have same (a b : X) (h : π a = π b) : c a = c b := by
    obtain ⟨q,hq⟩ := join a b h
    have e := m.along q
    apply Links.unique (b := c a) (c := c b) _ e
    refine ⟨Path.refl _, ?_, by simp⟩
    exact fun t => (m.point a).trans (hq t).symm
  let d (y : Y) := c (s y ⟨y,hy y⟩)
  apply simple_local d (fun y => (m.point _).trans (he y _)) U ho (fun y => ⟨y,hy y⟩)
  intro y
  have h := m.comp (hs y)
  have f : π ∘ s y = fun z : U y => z.val := funext (he y)
  have e : c ∘ s y = fun z : U y => d z.val :=
    funext fun z => same _ _ ((he y z).trans (he z.val ⟨z.val,hy z.val⟩).symm)
  rwa [f,e] at h

end Cotangent.Sheets
end

noncomputable section
open Set Topology

namespace Cotangent.Sheets

abbrev R3 := Fin 3 → ℝ
abbrev Base := {x : R3 // x ≠ 0}

namespace Punctured

abbrev R2 := Fin 2 → ℝ
abbrev Dir := {w : ℝ // w ≠ 0}

def tail (x : R3) : R2 := fun j => x j.succ

def cone (w : Dir) : Set R3 := {z | tail z ≠ 0 ∨ 0 < w.val * z 0}

theorem core_connected : IsPathConnected {z : R3 | tail z ≠ 0} := by
  let f (p : ℝ × R2) : R3 := Fin.cons p.1 p.2
  have hf : Continuous f := Continuous.finCons continuous_fst continuous_snd
  have h : IsPathConnected ({0}ᶜ : Set R2) :=
    isPathConnected_compl_singleton_of_one_lt_rank (by
      change 1 < Module.rank ℝ (Fin 2 → ℝ)
      rw [rank_fin_fun]
      norm_num) _
  have e : {z : R3 | tail z ≠ 0} = f '' (univ ×ˢ ({0}ᶜ : Set R2)) := by
    ext z
    constructor
    · intro hz
      refine ⟨(z 0,tail z),⟨mem_univ _,hz⟩,?_⟩
      funext i
      fin_cases i <;> rfl
    · rintro ⟨⟨a,b⟩,⟨_,hb⟩,rfl⟩
      exact hb
  rw [e]
  exact (isPathConnected_univ.prod h).image hf

theorem cone_ne (w : Dir) {z : R3} (hz : z ∈ cone w) : z ≠ 0 := by
  rintro rfl
  rcases hz with h | h
  · exact h rfl
  · simp at h

theorem cone_star (w : Dir) : IsSimplyConnected (cone w) := by
  let c : R3 := Fin.cons w.val (0 : R2)
  have hw : 0 < w.val * w.val := mul_self_pos.mpr w.property
  have hc : c ∈ cone w := Or.inr hw
  have star : StarConvex ℝ c (cone w) := by
    refine (starConvex_iff_forall_pos hc).mpr ?_
    intro z hz a b ha hb _
    rcases hz with h | h
    · left
      have e : tail (a • c + b • z) = b • tail z := by
        funext j
        change a * (0 : ℝ) + b * z j.succ = b * z j.succ
        simp
      rw [e]
      exact smul_ne_zero hb.ne' h
    · right
      change 0 < w.val * (a * w.val + b * z 0)
      rw [mul_add, mul_left_comm w.val a, mul_left_comm w.val b]
      exact add_pos (mul_pos ha hw) (mul_pos hb h)
  have := star.contractibleSpace ⟨c,hc⟩
  exact SimplyConnectedSpace.ofContractible _

def c : R3 := ![0,1,0]

theorem center : tail c ≠ 0 :=
  fun h => one_ne_zero (show (1 : ℝ) = 0 from congrFun h 0)

theorem cone_connected (u v : Dir) : IsPathConnected (cone u ∩ cone v) := by
  have core : {z : R3 | tail z ≠ 0} ⊆ cone u ∩ cone v :=
    fun _ h => ⟨Or.inl h, Or.inl h⟩
  refine ⟨c, core center, ?_⟩
  intro z hz
  by_cases h : tail z = 0
  · apply JoinedIn.of_segment_subset
    rintro _ ⟨a,b,ha,_,hab,rfl⟩
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      simpa [hab] using hz
    · apply core
      change a • tail c + b • tail z ≠ 0
      rw [h, smul_zero, add_zero]
      exact smul_ne_zero ha.ne' center
  · exact (core_connected.joinedIn c center z h).mono core

theorem base_simple : SimplyConnectedSpace Base := by
  let U (w : Dir) : Set Base := Subtype.val ⁻¹' cone w
  have e (w : Dir) : Subtype.val '' U w = cone w := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    · intro hz
      exact ⟨⟨z,cone_ne w hz⟩,hz,rfl⟩
  let x : Base := ⟨c, fun h => center (by rw [h]; rfl)⟩
  apply OpenCoverGlue.simple_cover x U
  · intro w
    have ct : Continuous tail := continuous_pi fun i => continuous_apply i.succ
    apply IsOpen.preimage continuous_subtype_val
    exact (isOpen_ne_fun ct continuous_const).union
      (isOpen_lt continuous_const (continuous_const.mul (continuous_apply 0)))
  · intro z
    by_cases h : tail z.val = 0
    · have h₀ : z.val 0 ≠ 0 := by
        intro h'
        apply z.property
        funext i
        fin_cases i
        · exact h'
        · exact congrFun h 0
        · exact congrFun h 1
      exact ⟨⟨z.val 0,h₀⟩,Or.inr (mul_self_pos.mpr h₀)⟩
    · exact ⟨⟨1,one_ne_zero⟩,Or.inl h⟩
  · intro w
    exact Or.inl center
  · intro w
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, e]
    exact cone_star w
  · intro u v
    have emb : IsInducing (Subtype.val : Base → R3) := IsEmbedding.subtypeVal.isInducing
    rw [emb.isPathConnected_iff, image_inter Subtype.val_injective, e, e]
    exact cone_connected u v

end Punctured
end Cotangent.Sheets
end

noncomputable section
open Set Topology
open scoped unitInterval

namespace Cotangent.Sheets

abbrev Form := R3 →ₗ[ℝ] ℝ
def zeros (f : Form) : Set Base := {x | f x.val = 0}

theorem zeros_connected (f : Form) : IsPathConnected (zeros f) := by
  let K := LinearMap.ker f
  have rank : 1 < Module.finrank ℝ K := by
    have e := f.finrank_range_add_finrank_ker
    have h := (LinearMap.range f).finrank_le
    rw [Module.finrank_fin_fun] at e
    rw [Module.finrank_self] at h
    change 1 < Module.finrank ℝ (LinearMap.ker f)
    omega
  have r : 1 < Module.rank ℝ K := by rw [← Module.finrank_eq_rank]; exact_mod_cast rank
  have hp := isPathConnected_compl_singleton_of_one_lt_rank r (0 : K)
  have he : (Subtype.val : Base → R3) '' zeros f = Subtype.val '' ({0}ᶜ : Set K) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨⟨y.val,hy⟩, ?_, rfl⟩
      exact fun h => y.property (congrArg Subtype.val h)
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y.val,fun h => hy (Subtype.ext h)⟩,y.property,rfl⟩
  have emb : IsInducing (Subtype.val : Base → R3) := IsEmbedding.subtypeVal.isInducing
  rw [emb.isPathConnected_iff, he]
  exact hp.image continuous_subtype_val

theorem zeros_intersect (f g : Form) : (zeros f ∩ zeros g).Nonempty := by
  let F := f.prod g
  have rank : 0 < Module.finrank ℝ (LinearMap.ker F) := by
    have e := F.finrank_range_add_finrank_ker
    have h := (LinearMap.range F).finrank_le
    rw [Module.finrank_fin_fun] at e
    rw [Module.finrank_prod, Module.finrank_self] at h
    omega
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp rank
  have eq : F x.val = 0 := x.property
  exact ⟨⟨x.val,fun h => hx (Subtype.ext h)⟩, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

theorem base_star {ι : Type} (L : ι → Form) (b : Base) :
    ∃ U : Set Base, IsOpen U ∧ b ∈ U ∧
      ∃ F : I × U → Base, Continuous F ∧ (∀ y : U, F (0,y) = b) ∧ (∀ y : U, F (1,y) = y.val) ∧
        ∀ i t (y : U), b ∈ zeros (L i) → y.val ∈ zeros (L i) → F (t,y) ∈ zeros (L i) := by
  let D := Metric.ball b.val ‖b.val‖
  let U : Set Base := Subtype.val ⁻¹' D
  have hb : b.val ∈ D := Metric.mem_ball_self (norm_pos_iff.mpr b.property)
  let f (z : I × U) : R3 := (1 - z.1.val) • b.val + z.1.val • z.2.val.val
  have ne (z : I × U) : f z ≠ 0 := by
    have h : f z ∈ D := convex_ball b.val ‖b.val‖ hb z.2.property
      (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel _ _)
    intro e
    rw [e] at h
    simp [D,Metric.mem_ball] at h
  let F (z : I × U) : Base := ⟨f z,ne z⟩
  refine ⟨U,Metric.isOpen_ball.preimage continuous_subtype_val,hb,F,?_,?_,?_,?_⟩
  · have hf : Continuous f := by unfold f; fun_prop
    exact hf.subtype_mk _
  · intro y
    apply Subtype.ext
    simp [F,f]
  · intro y
    apply Subtype.ext
    simp [F,f]
  · intro i t y h₀ h₁
    change L i b.val = 0 at h₀
    change L i y.val.val = 0 at h₁
    change L i (f (t,y)) = 0
    simp [f,h₀,h₁]

end Cotangent.Sheets
end

/- Roots on real and vertical lines and the simultaneous deformation of all
roots as the imaginary part of the base point shrinks. At a vanishing root
continuity follows from continuity of the twelfth power of the norm. -/

noncomputable section
open Set Topology
open scoped unitInterval

namespace Cotangent.Sheets

abbrev Phase := {a : ℂ // a ^ 12 = 1}
def phaseOne : Phase := ⟨1,one_pow _⟩

theorem phase_finite : Finite Phase := by
  classical
  have e : {a : ℂ | a ^ 12 = 1} = {a | a ∈ Polynomial.nthRoots 12 (1 : ℂ)} := by
    ext a
    exact (Polynomial.mem_nthRoots (by decide : 0 < 12)).symm
  have h : Set.Finite {a : ℂ | a ^ 12 = 1} := by
    rw [e]
    exact (Polynomial.nthRoots 12 (1 : ℂ)).toFinset.finite_toSet.subset
      (fun a ha => Multiset.mem_toFinset.mpr ha)
  exact h.to_subtype

theorem phase_exists {w z : ℂ} (h : w ^ 12 = z ^ 12) : ∃ a : Phase, a.val * z = w := by
  by_cases hz : z = 0
  · rw [hz] at h
    have hw : w = 0 := by simpa using h
    exact ⟨phaseOne,by simp [hz,hw]⟩
  · have eq : (w/z)^12 = 1 := by rw [div_pow,h,div_self (pow_ne_zero _ hz)]
    exact ⟨⟨w/z,eq⟩,div_mul_cancel₀ _ hz⟩

def root (z : ℂ) : ℂ := z ^ ((12 : ℂ)⁻¹)

theorem root_pow (z : ℂ) : root z ^ 12 = z := by
  simpa only [root,Nat.cast_ofNat] using Complex.cpow_nat_inv_pow z (by decide : (12 : ℕ) ≠ 0)

theorem root_cont {z : ℂ} (hz : 0 ≤ z.re) : ContinuousAt root z := by
  apply Complex.continuousAt_cpow_const_of_re_pos (Or.inl hz)
  norm_num [Complex.inv_re]

def realRoot (x : ℝ) : ℂ := root (Complex.I * x) / root Complex.I

theorem realRoot_pow (x : ℝ) : realRoot x ^ 12 = x := by
  rw [realRoot, div_pow, root_pow, root_pow, mul_div_cancel_left₀ _ Complex.I_ne_zero]

theorem realRoot_zero (x : ℝ) : realRoot x = 0 ↔ x = 0 := by
  have e := realRoot_pow x
  constructor
  · intro h
    rw [h] at e
    simpa using e.symm
  · intro h
    rw [h] at e ⊢
    simpa using e

theorem realRoot_cont : Continuous realRoot := by
  apply Continuous.div_const
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h : ContinuousAt root (Complex.I * x) := root_cont (by simp)
  exact h.comp (f := fun t : ℝ => Complex.I * t) (x := x)
    (continuous_const.mul Complex.continuous_ofReal).continuousAt

def vertical (x y : ℝ) : ℂ := (x : ℂ) + Complex.I * y

theorem vertical_lift (x : ℝ) : ∃ f : ℝ → ℂ, Continuous f ∧ ∀ y, f y ^ 12 = vertical x y := by
  have hv : Continuous (vertical x) := by unfold vertical; fun_prop
  by_cases hx : 0 ≤ x
  · refine ⟨fun y => root (vertical x y), ?_, fun _ => root_pow _⟩
    exact continuous_iff_continuousAt.mpr fun y =>
      (root_cont (z := vertical x y) (by simpa [vertical] using hx)).comp hv.continuousAt
  · refine ⟨fun y => root (-vertical x y) / root (-1), ?_, ?_⟩
    · apply Continuous.div_const
      exact continuous_iff_continuousAt.mpr fun y =>
        (root_cont (z := -vertical x y) (by simp [vertical,le_of_not_ge hx])).comp
          (f := fun t => -vertical x t) (x := y) hv.neg.continuousAt
    · intro y
      rw [div_pow,root_pow,root_pow]
      simp

def flatten (t : I) (z : ℂ) : ℂ := vertical z.re (t.val * z.im)

theorem flatten_zero (t : I) : flatten t 0 = 0 := by simp [flatten,vertical]

theorem flatten_one (z : ℂ) : flatten 1 z = z := by
  simp [flatten,vertical,mul_comm Complex.I]

theorem ratio_nonneg (t : I) (z : ℂ) : 0 ≤ (flatten t z / z).re := by
  simp only [Complex.div_re, flatten, vertical, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_mul_re, Complex.I_mul_im, neg_zero,
    add_zero,zero_add]
  rw [mul_assoc]
  exact add_nonneg (div_nonneg (mul_self_nonneg _) (Complex.normSq_nonneg _))
    (div_nonneg (mul_nonneg t.property.1 (mul_self_nonneg _)) (Complex.normSq_nonneg _))

def slide (t : I) (w : ℂ) : ℂ := w * root (flatten t (w^12) / w^12)

theorem slide_pow (t : I) (w : ℂ) : slide t w ^ 12 = flatten t (w^12) := by
  rw [slide,mul_pow,root_pow]
  by_cases h : w = 0
  · simp [h,flatten_zero]
  · exact mul_div_cancel₀ _ (pow_ne_zero _ h)

theorem slide_one (w : ℂ) : slide 1 w = w := by
  by_cases h : w = 0
  · simp [slide,h]
  · simp [slide,flatten_one,div_self (pow_ne_zero 12 h),root]

theorem slide_cont : Continuous (fun p : I × ℂ => slide p.1 p.2) := by
  have hf : Continuous (fun p : I × ℂ => flatten p.1 (p.2^12)) := by
    unfold flatten vertical
    fun_prop
  have hn : Continuous (fun p : I × ℂ => ‖slide p.1 p.2‖) := by
    have eq (p : I × ℂ) :
        ‖slide p.1 p.2‖ = ‖flatten p.1 (p.2^12)‖ ^ ((12 : ℝ)⁻¹) := by
      rw [← slide_pow,norm_pow]
      simpa only [Nat.cast_ofNat] using
        (Real.pow_rpow_inv_natCast (norm_nonneg (slide p.1 p.2)) (by decide : (12:ℕ) ≠ 0)).symm
    simp_rw [eq]
    exact hf.norm.rpow_const (fun _ => Or.inr (by norm_num))
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : p.2 = 0
  · have e : slide p.1 p.2 = 0 := by simp [slide,h]
    have ht := hn.continuousAt (x := p)
    rw [ContinuousAt,e,tendsto_zero_iff_norm_tendsto_zero]
    simpa only [ContinuousAt,e,norm_zero,Function.comp_def] using ht
  · have hr := root_cont (ratio_nonneg p.1 (p.2^12))
    exact continuous_snd.continuousAt.mul (hr.comp (x := p)
      (f := fun q : I × ℂ => flatten q.1 (q.2^12) / q.2^12)
      (hf.continuousAt.div (continuous_snd.pow 12).continuousAt (pow_ne_zero _ h)))

end Cotangent.Sheets
end

noncomputable section
open Set Topology

namespace Cotangent.Sheets
variable {ι : Type} (L : ι → Form)

abbrev RealCover := {p : Base × (ι → ℂ) // ∀ i, p.2 i ^ 12 = L i p.1.val}

def sheet (d : ι → Phase) (b : Base) : RealCover L :=
  ⟨(b,fun i => (d i).val * realRoot (L i b.val)), fun i => by
    change ((d i).val * realRoot (L i b.val)) ^ 12 = _
    rw [mul_pow,(d i).property,one_mul,realRoot_pow]⟩

theorem sheet_cont (d : ι → Phase) : Continuous (sheet L d) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk continuous_id
  apply continuous_pi
  intro i
  have hc : Continuous (L i) := (L i).continuous_of_finiteDimensional
  exact continuous_const.mul (realRoot_cont.comp (hc.comp continuous_subtype_val))

theorem sheet_surj (p : RealCover L) : ∃ d, sheet L d p.val.1 = p := by
  have h (i : ι) := phase_exists ((p.property i).trans (realRoot_pow (L i p.val.1.val)).symm)
  choose d hd using h
  exact ⟨d,Subtype.ext (Prod.ext rfl (funext hd))⟩

theorem sheet_agree (d e : ι → Phase) (b : Base) :
    sheet L d b = sheet L e b ↔ ∀ i, d i ≠ e i → b ∈ zeros (L i) := by
  constructor
  · intro h i hne
    have eq : (d i).val * realRoot (L i b.val) = (e i).val * realRoot (L i b.val) :=
      congrArg (fun u : RealCover L => u.val.2 i) h
    change L i b.val = 0
    by_contra hb
    exact hne (Subtype.ext (mul_right_cancel₀ (mt (realRoot_zero _).mp hb) eq))
  · intro h
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    change (d i).val * realRoot (L i b.val) = (e i).val * realRoot (L i b.val)
    by_cases he : d i = e i
    · rw [he]
    · rw [(realRoot_zero _).mpr (h i he), mul_zero, mul_zero]

theorem real_simple [Fintype ι] : SimplyConnectedSpace (RealCover L) := by
  have := Punctured.base_simple
  have := phase_finite
  exact simple_sheets (fun i => zeros (L i)) (fun _ => zeros_connected _)
    (fun _ _ => zeros_intersect _ _) (Classical.arbitrary Base) (fun _ => phaseOne)
    (sheet L) (fun p => p.val.1) (sheet_cont L) continuous_subtype_val.fst
    (fun _ _ => rfl) (sheet_surj L) (sheet_agree L) (base_star L)

end Cotangent.Sheets
end

/- Work on the punctured cone before passing to the projective quotient.
Write the base vector as x + i y. Over x ≠ 0, simultaneously shrink y and
lift that motion in each root coordinate. -/

noncomputable section
open Set Topology
open scoped unitInterval ContinuousMap

namespace Cotangent.Sheets
variable {ι : Type} (L : ι → Form)

abbrev Cone := {p : R3 × R3 × (ι → ℂ) //
    (p.1 ≠ 0 ∨ p.2.1 ≠ 0) ∧ ∀ i, p.2.2 i ^ 12 = vertical (L i p.1) (L i p.2.1)}

def realPatch : Set (Cone L) := {p | p.val.1 ≠ 0}
def imagPatch : Set (Cone L) := {p | p.val.2.1 ≠ 0}

theorem real_open : IsOpen (realPatch L) := isOpen_ne_fun continuous_subtype_val.fst continuous_const

theorem imag_open : IsOpen (imagPatch L) :=
  isOpen_ne_fun continuous_subtype_val.snd.fst continuous_const

def includeReal (p : RealCover L) : realPatch L :=
  ⟨⟨(p.val.1.val,0,p.val.2),Or.inl p.val.1.property,fun i => by
    change p.val.2 i ^ 12 = vertical (L i p.val.1.val) (L i 0)
    simp [p.property i,vertical]⟩,p.val.1.property⟩

theorem include_cont : Continuous (includeReal L) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_subtype_val.fst).prodMk
    (continuous_const.prodMk continuous_subtype_val.snd)

theorem shrink_power (t : I) (p : Cone L) (i : ι) :
    slide t (p.val.2.2 i) ^ 12 = vertical (L i p.val.1) (L i (t.val • p.val.2.1)) := by
  rw [slide_pow,p.property.2 i,map_smul,smul_eq_mul]
  simp [flatten,vertical]

def retractReal (p : realPatch L) : RealCover L :=
  ⟨(⟨p.val.val.1,p.property⟩, fun i => slide 0 (p.val.val.2.2 i)),fun i => by
    change slide 0 (p.val.val.2.2 i) ^ 12 = (L i p.val.val.1 : ℂ)
    simpa [vertical] using shrink_power L 0 p.val i⟩

theorem retract_cont : Continuous (retractReal L) := by
  have hp : Continuous (fun p : realPatch L => p.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  apply Continuous.subtype_mk
  apply Continuous.prodMk (hp.fst.subtype_mk _)
  apply continuous_pi
  intro i
  exact slide_cont.comp (continuous_const.prodMk ((continuous_apply i).comp hp.snd.snd))

def shrink (t : I) (p : realPatch L) : realPatch L :=
  ⟨⟨(p.val.val.1,t.val • p.val.val.2.1,fun i => slide t (p.val.val.2.2 i)),
    Or.inl p.property,shrink_power L t p.val⟩,p.property⟩

theorem shrink_cont : Continuous (fun z : I × realPatch L => shrink L z.1 z.2) := by
  have hp : Continuous (fun z : I × realPatch L => z.2.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  refine hp.fst.prodMk (Continuous.prodMk ((continuous_subtype_val.comp continuous_fst).smul
    hp.snd.fst) ?_)
  apply continuous_pi
  intro i
  exact slide_cont.comp (continuous_fst.prodMk ((continuous_apply i).comp hp.snd.snd))

theorem realPatch_simple [Fintype ι] : IsSimplyConnected (realPatch L) := by
  have := real_simple L
  let g : C(RealCover L,realPatch L) := ⟨includeReal L,include_cont L⟩
  let f : C(realPatch L,RealCover L) := ⟨retractReal L,retract_cont L⟩
  apply simple_homotopy g f
  refine { toFun := fun p => shrink L p.1 p.2
           continuous_toFun := shrink_cont L
           map_zero_left := ?_
           map_one_left := ?_ }
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    · refine Prod.ext ?_ ?_
      · exact zero_smul ℝ _
      · rfl
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    · refine Prod.ext ?_ ?_
      · exact one_smul ℝ _
      · exact funext fun _ => slide_one _

end Cotangent.Sheets
end

noncomputable section
open Set Topology

namespace Cotangent.Sheets
variable {ι : Type} (L : ι → Form)

theorem root_ne {z : ℂ} (h : z ≠ 0) : root z ≠ 0 := by
  intro e
  apply h
  rw [← root_pow z,e]
  simp

theorem rotate_formula (x y : ℝ) :
    Complex.I * vertical x y = vertical (-y) x := by
  apply Complex.ext <;> simp [vertical]

def rot (p : realPatch L) : imagPatch L :=
  ⟨⟨(-p.val.val.2.1,p.val.val.1,fun i => root Complex.I * p.val.val.2.2 i),
    Or.inr p.property, fun i => by
      change (root Complex.I * p.val.val.2.2 i)^12 =
        vertical (L i (-p.val.val.2.1)) (L i p.val.val.1)
      rw [mul_pow,root_pow,p.val.property.2 i,rotate_formula,map_neg]⟩,p.property⟩

def unrot (p : imagPatch L) : realPatch L :=
  ⟨⟨(p.val.val.2.1,-p.val.val.1,fun i => p.val.val.2.2 i / root Complex.I),
    Or.inl p.property, fun i => by
      change (p.val.val.2.2 i / root Complex.I)^12 =
        vertical (L i p.val.val.2.1) (L i (-p.val.val.1))
      rw [div_pow,root_pow,p.val.property.2 i,map_neg,div_eq_iff Complex.I_ne_zero,
        mul_comm _ Complex.I,rotate_formula,neg_neg]⟩,p.property⟩

theorem imagPatch_simple [Fintype ι] : IsSimplyConnected (imagPatch L) := by
  have := (realPatch_simple L).simplyConnectedSpace
  apply OpenCoverGlue.simple_retract (rot L) (unrot L)
  · have hp : Continuous (fun p : realPatch L => p.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    refine hp.snd.fst.neg.prodMk (hp.fst.prodMk ?_)
    exact continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp hp.snd.snd)
  · have hp : Continuous (fun p : imagPatch L => p.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    refine hp.snd.fst.prodMk (hp.fst.neg.prodMk ?_)
    exact continuous_pi fun i => ((continuous_apply i).comp hp.snd.snd).div_const _
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact neg_neg _
    · refine Prod.ext ?_ ?_
      · rfl
      · funext i
        exact mul_div_cancel₀ _ (root_ne Complex.I_ne_zero)

end Cotangent.Sheets
end

/- For the overlap x ≠ 0, y ≠ 0 keep x fixed and move y through the punctured
real base. Each vertical line has a continuous root with any prescribed initial
value. Thus every point joins the diagonal x = y, another copy of the real
cover. -/

noncomputable section
open Set Topology

namespace Cotangent.Sheets
variable {ι : Type} (L : ι → Form)

theorem diag_formula (x : ℝ) : vertical x x = (1 + Complex.I) * x := by
  rw [vertical, add_mul,one_mul]

theorem diag_ne : 1 + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

def diag (p : RealCover L) : Cone L :=
  ⟨(p.val.1.val,p.val.1.val,fun i => root (1+Complex.I) * p.val.2 i),
    Or.inl p.val.1.property,fun i => by
      change (root (1+Complex.I) * p.val.2 i)^12 = vertical (L i p.val.1.val) _
      rw [mul_pow,root_pow,p.property i,diag_formula]⟩

theorem diag_cont : Continuous (diag L) := by
  have hp : Continuous (fun p : RealCover L => p.val.1.val) :=
    continuous_subtype_val.comp continuous_subtype_val.fst
  apply Continuous.subtype_mk
  refine hp.prodMk (hp.prodMk ?_)
  exact continuous_pi fun i =>
    continuous_const.mul ((continuous_apply i).comp continuous_subtype_val.snd)

theorem diag_mem (p : RealCover L) : diag L p ∈ realPatch L ∩ imagPatch L :=
  ⟨p.val.1.property,p.val.1.property⟩

theorem in_diag (p : Cone L) (hx : p.val.1 ≠ 0) (he : p.val.2.1 = p.val.1) :
    p ∈ range (diag L) := by
  let w (i : ι) := p.val.2.2 i / root (1+Complex.I)
  have hw (i : ι) : w i ^ 12 = L i p.val.1 := by
    unfold w
    rw [div_pow,root_pow,p.property.2 i,he,diag_formula,mul_div_cancel_left₀ _ diag_ne]
  refine ⟨⟨(⟨p.val.1,hx⟩,w),hw⟩,?_⟩
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  · refine Prod.ext ?_ ?_
    · exact he.symm
    · exact funext fun _ => mul_div_cancel₀ _ (root_ne diag_ne)

theorem prescribed (x y : ℝ) (w : ℂ) (hw : w ^ 12 = vertical x y) :
    ∃ f : ℝ → ℂ, Continuous f ∧ (∀ t, f t ^ 12 = vertical x t) ∧ f y = w := by
  obtain ⟨g,hg,h⟩ := vertical_lift x
  obtain ⟨a,ha⟩ := phase_exists (hw.trans (h y).symm)
  refine ⟨fun t => a.val * g t,continuous_const.mul hg,?_,ha⟩
  intro t
  rw [mul_pow,a.property,one_mul,h]

theorem reach_diag (p : Cone L) (hp : p ∈ realPatch L ∩ imagPatch L) :
    ∃ q ∈ range (diag L), JoinedIn (realPatch L ∩ imagPatch L) q p := by
  have := Punctured.base_simple
  let x : Base := ⟨p.val.1,hp.1⟩
  let y : Base := ⟨p.val.2.1,hp.2⟩
  choose f hf hpow he using fun i => prescribed _ _ _ (p.property.2 i)
  let g (t : Base) : Cone L :=
    ⟨(x.val,t.val,fun i => f i (L i t.val)),Or.inl x.property,fun i => hpow i _⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    refine continuous_const.prodMk (continuous_subtype_val.prodMk ?_)
    exact continuous_pi fun i =>
      (hf i).comp ((L i).continuous_of_finiteDimensional.comp continuous_subtype_val)
  have hsub : range g ⊆ realPatch L ∩ imagPatch L := by
    rintro _ ⟨t,rfl⟩
    exact ⟨x.property,t.property⟩
  have eq : g y = p := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    · refine Prod.ext ?_ (funext he)
      rfl
  exact ⟨g x,in_diag L _ x.property rfl,
    ((isPathConnected_range hg).joinedIn _ (mem_range_self x) p ⟨y,eq⟩).mono hsub⟩

theorem overlap_connected [Fintype ι] : IsPathConnected (realPatch L ∩ imagPatch L) := by
  have := real_simple L
  let a := Classical.arbitrary (RealCover L)
  have hsub : range (diag L) ⊆ realPatch L ∩ imagPatch L := by
    rintro _ ⟨t,rfl⟩
    exact diag_mem L t
  refine ⟨diag L a,diag_mem L a,?_⟩
  intro p hp
  obtain ⟨q,hq,h⟩ := reach_diag L p hp
  exact (((isPathConnected_range (diag_cont L)).joinedIn _ (mem_range_self a) q hq).mono hsub).trans h

theorem cone_simple [Fintype ι] : SimplyConnectedSpace (Cone L) := by
  let U : Bool → Set (Cone L) := fun b => if b then realPatch L else imagPatch L
  have := real_simple L
  let a := Classical.arbitrary (RealCover L)
  apply OpenCoverGlue.simple_cover (diag L a) U
  · intro b
    cases b
    · exact imag_open L
    · exact real_open L
  · intro p
    rcases p.property.1 with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  · intro b
    cases b
    · exact (diag_mem L a).2
    · exact (diag_mem L a).1
  · intro b
    cases b
    · exact imagPatch_simple L
    · exact realPatch_simple L
  · intro b c
    cases b <;> cases c
    · rw [inter_self]
      exact (imagPatch_simple L).isPathConnected
    · rw [inter_comm]
      exact overlap_connected L
    · exact overlap_connected L
    · rw [inter_self]
      exact (realPatch_simple L).isPathConnected

end Cotangent.Sheets
end

/- Identify the actual system at parameter zero with the diagonal cone. The
nonzero real constant used in elimination is absorbed into the three plane
coordinates. No choice of its twelfth root is required. -/

noncomputable section
open Set Topology Matrix

namespace Cotangent.Fermat
open Cotangent.Sheets

namespace Initial

def linear (i : A16) : Form :=
  { toFun := fun x => planeRow ℝ i ⬝ᵥ x
    map_add' := fun _ _ => dotProduct_add _ _ _
    map_smul' := fun _ _ => dotProduct_smul _ _ _ }

def merge (x y : R3) : Plane := fun j => vertical (x j) (y j)

theorem merged (u : Plane) :
    merge (fun j => (u j).re) (fun j => (u j).im) = u := by
  funext j
  simp [merge,vertical,mul_comm Complex.I]

theorem merge_row (i : A16) (x y : R3) :
    planeRow ℂ i ⬝ᵥ merge x y = vertical (linear i x) (linear i y) := by
  calc
    _ = ∑ j, vertical (planeRow ℝ i j * x j) (planeRow ℝ i j * y j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← planeRow_complex]
      simp only [merge,vertical,Complex.ofReal_mul]
      ring
    _ = _ := by
      change _ = vertical (planeRow ℝ i ⬝ᵥ x) (planeRow ℝ i ⬝ᵥ y)
      simp only [dotProduct,vertical,Complex.ofReal_sum,Finset.mul_sum,Complex.ofReal_mul,
        Finset.sum_add_distrib]

def expand (u : Plane) : V := lifted 0 0 (scale • u)
def shrink (t : V) : Plane := scale⁻¹ • lastThree t

theorem shrink_inverse {t : V} (hr : row 16 t = 0) (he : ell t = 0) :
    expand (shrink t) = t := by
  have h := lifted_lastThree t
  rw [hr,he] at h
  rw [expand,shrink,smul_inv_smul₀ scale_ne]
  exact h

theorem expand_row (i : A16) (u : Plane) :
    row i.castSucc (expand u) = planeRow ℂ i ⬝ᵥ u := by
  have h := on_plane (row_lifted 0 0 (scale • u)) (ell_lifted 0 0 (scale • u)) i
  rw [lastThree_lifted,dotProduct_smul,smul_eq_mul] at h
  exact (mul_left_cancel₀ scale_ne h).symm

theorem expand_continuous : Continuous expand := by
  have h : Continuous (lifted 0 0) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [lifted,liftedOne] <;> fun_prop
  exact h.comp (show Continuous (fun u : Plane => scale • u) from by fun_prop)

theorem shrink_continuous : Continuous shrink := by
  have h : Continuous lastThree := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [lastThree] <;> fun_prop
  exact (continuous_const (y := scale⁻¹)).smul h

theorem expand_zero : expand 0 = 0 := by
  funext i
  fin_cases i <;> simp [expand,lifted,liftedOne]

def vec (z : Cone linear) : W := Fin.snoc z.val.2.2 0
def par (z : Cone linear) : V := expand (merge z.val.1 z.val.2.1)

theorem vec_last (z : Cone linear) : vec z 16 = 0 := Fin.snoc_last _ _

theorem par_row (z : Cone linear) : row 16 (par z) = 0 := row_lifted _ _ _
theorem par_ell (z : Cone linear) : ell (par z) = 0 := ell_lifted _ _ _

theorem par_cover (z : Cone linear) : Cover (vec z) (par z) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change row 16 (par z) = vec z 16 ^ 12
    rw [par_row,vec_last]
    simp
  · rw [par,expand_row,merge_row,vec,Fin.snoc_castSucc]
    exact (z.property.2 j).symm

theorem vec_ne (z : Cone linear) : vec z ≠ 0 := by
  intro h
  have hz (i : A16) : planeRow ℂ i ⬝ᵥ merge z.val.1 z.val.2.1 = 0 := by
    rw [← expand_row]
    change row i.castSucc (par z) = 0
    rw [par_cover z,h]
    simp
  have e : merge z.val.1 z.val.2.1 = 0 := by
    apply plane_injective ℂ 0 1 2 (by decide) (by decide) (by decide)
    simp only [hz,dotProduct_zero]
  rcases z.property.1 with h₁ | h₂
  · apply h₁
    funext j
    simpa [merge,vertical] using congrArg Complex.re (congrFun e j)
  · apply h₂
    funext j
    simpa [merge,vertical] using congrArg Complex.im (congrFun e j)

variable (p : Parameters)

def pack (z : Cone linear) : p.fiber 0 :=
  ⟨(vec z,par z), (p.fiber_zero _).mpr ⟨vec_ne z,par_cover z,vec_last z,par_ell z⟩⟩

theorem pack_cont : Continuous (pack p) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact Continuous.finSnoc continuous_subtype_val.snd.snd continuous_const
  · apply Continuous.comp expand_continuous (f := fun z : Cone linear => merge z.val.1 z.val.2.1)
    apply continuous_pi
    intro i
    unfold merge vertical
    fun_prop

end Initial
end Cotangent.Fermat
end

noncomputable section
open Set Topology Matrix

namespace Cotangent.Fermat
open Cotangent.Sheets

namespace Initial

variable (p : Parameters)

theorem reconstitute (z : p.fiber 0) : expand (shrink z.val.2) = z.val.2 := by
  obtain ⟨_,hcov,h16,he⟩ := (p.fiber_zero _).mp z.property
  apply shrink_inverse _ he
  rw [hcov 16,h16]
  simp

theorem shrink_ne (z : p.fiber 0) : shrink z.val.2 ≠ 0 := by
  obtain ⟨hn,hcov,_,_⟩ := (p.fiber_zero _).mp z.property
  intro h
  have ht := reconstitute p z
  rw [h,expand_zero] at ht
  apply hn
  funext i
  have e := hcov i
  rw [← ht] at e
  simpa [row] using e.symm

def rx (z : p.fiber 0) : R3 := fun i => (shrink z.val.2 i).re
def iy (z : p.fiber 0) : R3 := fun i => (shrink z.val.2 i).im

theorem merge_split (z : p.fiber 0) : merge (rx p z) (iy p z) = shrink z.val.2 := merged _

theorem not_origin (z : p.fiber 0) : rx p z ≠ 0 ∨ iy p z ≠ 0 := by
  by_contra! h
  apply shrink_ne p z
  rw [← merge_split p,h.1,h.2]
  funext i
  simp [merge,vertical]

theorem root_eq (z : p.fiber 0) (i : A16) :
    z.val.1 i.castSucc ^ 12 = vertical (linear i (rx p z)) (linear i (iy p z)) := by
  rw [← merge_row,merge_split,← expand_row,reconstitute]
  exact ((p.fiber_zero _).mp z.property).2.1 i.castSucc |>.symm

def unpack (z : p.fiber 0) : Cone linear :=
  ⟨(rx p z,iy p z,fun i => z.val.1 i.castSucc),not_origin p z,root_eq p z⟩

theorem unpack_cont : Continuous (unpack p) := by
  have hc : Continuous (fun z : p.fiber 0 => shrink z.val.2) :=
    shrink_continuous.comp continuous_subtype_val.snd
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact continuous_pi fun i => Complex.continuous_re.comp ((continuous_apply i).comp hc)
  · apply Continuous.prodMk
    · exact continuous_pi fun i => Complex.continuous_im.comp ((continuous_apply i).comp hc)
    · exact continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_subtype_val.fst

theorem pack_unpack (z : p.fiber 0) : pack p (unpack p z) = z := by
  apply Subtype.ext
  apply Prod.ext
  · have e : z.val.1 (Fin.last 16) = 0 := ((p.fiber_zero _).mp z.property).2.2.1
    change Fin.snoc (Fin.init z.val.1) (0 : ℂ) = z.val.1
    have h := Fin.snoc_init_self z.val.1
    rwa [e] at h
  · change expand (merge (rx p z) (iy p z)) = z.val.2
    rw [merge_split,reconstitute]

end Initial

theorem Parameters.fiber_zero_simple (p : Parameters) : SimplyConnectedSpace (p.fiber 0) := by
  have := cone_simple Initial.linear
  exact OpenCoverGlue.simple_retract (Initial.pack p) (Initial.unpack p)
    (Initial.pack_cont p) (Initial.unpack_cont p) (Initial.pack_unpack p)

end Cotangent.Fermat
end

noncomputable section
open Set Topology

namespace Cotangent.Fermat.Parameters
variable (p : Parameters)

theorem orbit_path (ε : ℂ) (z w : p.fiber ε) (h : p.project ε z = p.project ε w) :
    ∃ q : Path z w, ∀ t, p.project ε (q t) = p.project ε z := by
  obtain ⟨c,hc,he⟩ := p.project_eq.mp h
  have hC : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) _
  obtain ⟨r,hr⟩ := hC.joinedIn _ one_ne_zero _ hc
  let q : Path z w :=
    { toFun := fun t => ⟨act (r t) z.val,p.act_mem (hr t) z.property⟩
      continuous_toFun := (continuous_act.comp (r.continuous.prodMk continuous_const)).subtype_mk _
      source' := by
        apply Subtype.ext
        change act (r 0) z.val = z.val
        rw [r.source,act_one]
      target' := by
        apply Subtype.ext
        change act (r 1) z.val = w.val
        rw [r.target,he] }
  exact ⟨q,fun t => (p.project_eq.mpr ⟨r t,hr t,rfl⟩).symm⟩

theorem surface_simple_of_fiber (ε : ℂ) (h : SimplyConnectedSpace (p.fiber ε)) :
    SimplyConnectedSpace (p.Surface ε) := by
  have cover (y : p.Surface ε) : ∃ i, y ∈ p.patch ε i := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (p.rep ε y).property.1
    exact ⟨i,hi⟩
  choose i hi using cover
  let U (y : p.Surface ε) := p.patch ε (i y)
  let s (y) (z : U y) : p.fiber ε := ⟨p.sectionAt ε (i y) z.val,p.section_mem z.property⟩
  apply Cotangent.Sheets.simple_quotient (p.project ε) (p.project_continuous ε)
    (p.orbit_path ε) U (fun y => p.patch_open ε (i y)) hi s
  · intro y
    have hc := continuousOn_iff_continuous_domRestrict.mp (p.section_continuous ε (i y))
    exact hc.subtype_mk _
  · exact fun _ z => p.project_section z.property

theorem surface_simple (ε : ℂ) [h : SimplyConnectedSpace (p.fiber ε)] :
    SimplyConnectedSpace (p.Surface ε) := p.surface_simple_of_fiber ε h

theorem surface_zero_simple : SimplyConnectedSpace (p.Surface 0) :=
  p.surface_simple_of_fiber 0 p.fiber_zero_simple

end Cotangent.Fermat.Parameters
end

/-!
## Stability of the punctured cone under perturbation

The derivative in the correction variable is the regular differential times
its transpose, in fixed Euclidean coordinates. The inverse function theorem
provides small roots locally. Minimum norm makes the choices agree without
choosing a covering or integrating a vector field. Normalize the homogeneous
coordinates to control the segment homotopies on a common compact set.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cotangent.Fermat.Stability

variable {E F : Type} [NormedAddCommGroup F]

/- A local implicit solution is unique among roots of sufficiently small norm.
Choosing a minimum-norm root makes this local construction agree on overlaps. -/
def minimumRoot (f : E × F → F) (x : E) (v : F) : Prop :=
  f (x,v) = 0 ∧ ∀ w : F, f (x,w) = 0 → ‖v‖ ≤ ‖w‖

open scoped Classical in
def branch (f : E × F → F) (x : E) : F :=
  if h : ∃ v, minimumRoot f x v then h.choose else 0

theorem branch_unique {f : E × F → F} {x : E} {v : F}
    (hv : f (x,v) = 0) (h : ∀ w, f (x,w) = 0 → ‖w‖ ≤ ‖v‖ → w = v) :
    branch f x = v := by
  have a : minimumRoot f x v := by
    refine ⟨hv, ?_⟩
    intro w hw
    by_cases hw' : ‖w‖ ≤ ‖v‖
    · rw [h w hw hw']
    · exact le_of_not_ge hw'
  have e : ∃ v, minimumRoot f x v := ⟨v,a⟩
  rw [branch, dif_pos e]
  exact h _ e.choose_spec.1 (e.choose_spec.2 v hv)

theorem branch_zero {f : E × F → F} {x : E} (h : f (x,0) = 0) :
    branch f x = 0 := by
  apply branch_unique h
  intro w _ hw
  simpa using hw

def bundle (f : E × F → F) (p : E × F) := (p.1, f p)

variable [NormedAddCommGroup E]

theorem branch_local {f : E × F → F} {x : E} (h : f (x,0) = 0)
    (e : OpenPartialHomeomorph (E × F) (E × F)) (he : (x,0) ∈ e.source)
    (eq : ⇑e = bundle f) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (branch f) y ∧ f (y,branch f y) = 0 := by
  have ee : e (x,0) = (x,0) := by rw [eq]; exact Prod.ext rfl h
  have ht := e.map_source he
  rw [ee] at ht
  let sol : E → F := fun y => (e.symm (y,0)).2
  have t : ∀ᶠ y in 𝓝 x, (y,0) ∈ e.target :=
    (continuous_id.prodMk continuous_const).continuousAt (e.open_target.mem_nhds ht)
  have s (y : E) (hy : (y,0) ∈ e.target) : ContinuousAt sol y :=
    (e.continuousAt_symm hy).snd.comp (f := fun z => (z,0))
      (continuous_id.prodMk continuous_const).continuousAt
  have sx : sol x = 0 := by
    have d := e.left_inv he
    rw [ee] at d
    unfold sol; rw [d]
  obtain ⟨δ, hd, hd'⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds he)
  have a : ∀ᶠ y in 𝓝 x, dist y x < δ := Metric.ball_mem_nhds _ hd
  have b : ∀ᶠ y in 𝓝 x, ‖sol y‖ < δ := (s x ht).norm.eventually
    (gt_mem_nhds (by change ‖sol x‖ < δ; rw [sx, norm_zero]; exact hd))
  have near : ∀ᶠ y in 𝓝 x, branch f y = sol y ∧ f (y,sol y) = 0 := by
    filter_upwards [t,a,b] with y hy ha hb
    have er := e.right_inv hy
    have er' := er
    rw [eq] at er'
    have ep := congrArg Prod.fst er'
    have em : e.symm (y,0) = (y,sol y) := Prod.ext ep rfl
    have root : f (y,sol y) = 0 := by
      rw [em] at er'
      exact congrArg Prod.snd er'
    refine ⟨branch_unique root ?_,root⟩
    intro w hw hn
    have hw' : (y,w) ∈ e.source := by
      apply hd'
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]
      exact max_lt ha (hn.trans_lt hb)
    have ew : e (y,w) = (y,0) := by rw [eq]; exact Prod.ext rfl hw
    have d := e.left_inv hw'
    rw [ew, em] at d
    exact (congrArg Prod.snd d).symm
  filter_upwards [near, eventually_eventually_nhds.mpr near, t] with y hy hg ht'
  refine ⟨(s y ht').congr (hg.mono fun z hz => hz.1.symm), ?_⟩
  rw [hy.1, hy.2]

variable [NormedSpace ℝ E] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem branch_regular {f : E × F → F} {x : E} (h : f (x,0) = 0)
    (hf : ContDiff ℝ ∞ f)
    (hi : ∀ v, fderiv ℝ f (x,0) (0,v) = 0 → v = 0) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (branch f) y ∧ f (y,branch f y) = 0 := by
  let L : (E × F) →L[ℝ] (E × F) :=
    (ContinuousLinearMap.fst ℝ E F).prod (fderiv ℝ f (x,0))
  have hs : HasStrictFDerivAt (bundle f) L (x,0) :=
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (x,0))).prodMk
      (hf.contDiffAt.hasStrictFDerivAt (by simp))
  have hk : LinearMap.ker L.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u,v⟩ h0
    have hu : u = 0 := congrArg Prod.fst h0
    subst u
    exact Prod.ext rfl (hi v (congrArg Prod.snd h0))
  have hr : LinearMap.range L.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective
      (f := L.toLinearMap)).mp (LinearMap.ker_eq_bot.mp hk))
  let iso := ContinuousLinearEquiv.ofBijective L hk hr
  have he : HasStrictFDerivAt (bundle f) iso.toContinuousLinearMap (x,0) := hs
  exact branch_local h (he.toOpenPartialHomeomorph _) he.mem_toOpenPartialHomeomorph_source rfl

end Cotangent.Fermat.Stability
end

noncomputable section

open Set Filter Topology

namespace Cotangent.Fermat.Stability

open ContinuousLinearMap

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

abbrev Eucl (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

def euclid (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] Eucl E :=
  (LinearEquiv.ofFinrankEq E (Eucl E) (by simp [Eucl])).toContinuousLinearEquiv

def transfer (a : E →L[ℝ] F) : Eucl E →L[ℝ] Eucl F :=
  (euclid F).toContinuousLinearMap.comp (a.comp (euclid E).symm.toContinuousLinearMap)

def transposeAux (a : E →L[ℝ] F) : F →L[ℝ] E :=
  (euclid E).symm.toContinuousLinearMap.comp
    ((adjoint (transfer a)).comp (euclid F).toContinuousLinearMap)

def transposeL : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap {
    toFun := transposeAux
    map_add' a b := by
      have eq : transfer (a+b) = transfer a + transfer b :=
        ContinuousLinearMap.ext fun x => map_add (euclid F) _ _
      simp [transposeAux, eq, comp_add, add_comp]
    map_smul' c a := by
      have eq : transfer (c • a) = c • transfer a :=
        ContinuousLinearMap.ext fun x => map_smul (euclid F) _ _
      simp [transposeAux, eq, smul_comp] }

theorem transpose_regular {a : E →L[ℝ] F} (h : Function.Surjective a)
    {v : F} (h0 : a (transposeL a v) = 0) : v = 0 := by
  let T := transfer a
  have surj : Function.Surjective T :=
    (euclid F).surjective.comp (h.comp (euclid E).symm.surjective)
  have he : T (adjoint T (euclid F v)) = 0 := by
    change euclid F (a (transposeL a v)) = 0
    rw [h0,map_zero]
  have hz : adjoint T (euclid F v) = 0 := by
    change euclid F v ∈ (adjoint T).ker
    rw [← ker_self_comp_adjoint]
    exact he
  obtain ⟨x,hx⟩ := surj (euclid F v)
  have eq := adjoint_inner_left T x (euclid F v)
  rw [hz, hx, inner_zero_left, eq_comm, inner_self_eq_zero] at eq
  exact (euclid F).injective (by rw [eq, map_zero])

end Cotangent.Fermat.Stability
end

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cotangent.Fermat.Stability

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def atZero (f : ℂ × E → F) (z : E) := f (0,z)
def transverse (f : ℂ × E → F) (z : E) : F →L[ℝ] E :=
  transposeL (fderiv ℝ (atZero f) z)
def adjust (f : ℂ × E → F) (p : (ℂ × E) × F) := p.1.2 + transverse f p.1.2 p.2
def augmented (f : ℂ × E → F) (p : (ℂ × E) × F) := f (p.1.1, adjust f p)
def project (f : ℂ × E → F) (q : ℂ × E) := adjust f (q,branch (augmented f) q)

variable {f : ℂ × E → F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem cd_zero (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (atZero f) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

theorem cd_adjust (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (adjust f) := by
  have d : ContDiff ℝ ∞ (fderiv ℝ (atZero f)) :=
    (cd_zero hf).fderiv_right (by simp)
  have ht : ContDiff ℝ ∞ (transverse f) := (transposeL (E := E) (F := F)).contDiff.comp d
  exact contDiff_fst.snd.add ((ht.comp contDiff_fst.snd).clm_apply contDiff_snd)

theorem cd_augmented (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (augmented f) :=
  hf.comp (contDiff_fst.fst.prodMk (cd_adjust hf))

theorem augmented_apply (f : ℂ × E → F) (q : ℂ × E) : augmented f (q,0) = f q := by
  simp [augmented,adjust]

theorem project_eq {q : ℂ × E} (h : f q = 0) : project f q = q.2 := by
  have eq := branch_zero ((augmented_apply f q).trans h)
  simp [project,eq,adjust]

theorem augmented_regular (hf : ContDiff ℝ ∞ f) {z : E}
    (h : Function.Surjective (fderiv ℝ (atZero f) z)) (v : F)
    (hv : fderiv ℝ (augmented f) ((0,z),0) (0,v) = 0) : v = 0 := by
  let i : F → (ℂ × E) × F := fun w => ((0,z),w)
  have di : HasFDerivAt i (ContinuousLinearMap.inr ℝ (ℂ × E) F) 0 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have a := (cd_augmented hf).differentiable (by simp) (i 0)
  have b := (cd_zero hf).differentiable (by simp) z
  have d : HasFDerivAt (augmented f ∘ i)
      ((fderiv ℝ (atZero f) z).comp (transverse f z)) 0 := by
    have e : (fun w => z + transverse f z w) 0 = z := by simp
    have b' : HasFDerivAt (atZero f) (fderiv ℝ (atZero f) z)
        ((fun w => z + transverse f z w) 0) := by rw [e]; exact b.hasFDerivAt
    exact b'.comp 0 ((transverse f z).hasFDerivAt.const_add z)
  have eq := (a.hasFDerivAt.comp 0 di).unique d
  have ev := DFunLike.congr_fun eq v
  apply transpose_regular h
  exact ev.symm.trans hv

theorem project_near (hf : ContDiff ℝ ∞ f) {z : E} (hz : f (0,z) = 0)
    (h : Function.Surjective (fderiv ℝ (atZero f) z)) :
    ∀ᶠ q in 𝓝 ((0:ℂ),z), ContinuousAt (project f) q ∧ f (q.1,project f q) = 0 := by
  have a := branch_regular ((augmented_apply f _).trans hz) (cd_augmented hf)
    (augmented_regular hf h)
  filter_upwards [a] with q hq
  exact ⟨(cd_adjust hf).continuous.continuousAt.comp (continuousAt_id.prodMk hq.1), hq.2⟩

end Cotangent.Fermat.Stability
end

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cotangent.Fermat.Parameters
open Stability

variable (p : Parameters)

def equationFamily (q : ℂ × Ambient) := p.equations q.1 q.2
def retract : ℂ × Ambient → Ambient := Stability.project p.equationFamily

theorem smooth_family : ContDiff ℝ ∞ p.equationFamily := by
  have hc : ContDiff ℂ ∞ p.equationFamily := by
    unfold equationFamily equations row F
    simp only [G_apply,L_apply,dotProduct]
    fun_prop
  exact hc.restrict_scalars ℝ

theorem retract_eq {z : Ambient} {ε : ℂ} (hz : z ∈ p.fiber ε) :
    p.retract (ε,z) = z := Stability.project_eq (f := p.equationFamily) (q := (ε,z)) hz.2

def retractGood (q : ℂ × Ambient) : Prop :=
  ContinuousAt p.retract q ∧ p.retract q ∈ p.fiber q.1

theorem retract_near {z : Ambient} (hz : z ∈ p.fiber 0) :
    ∀ᶠ q in 𝓝 ((0:ℂ),z), p.retractGood q := by
  have hs : Function.Surjective (fderiv ℝ (atZero p.equationFamily) z) := by
    change Function.Surjective (fderiv ℝ (p.equations 0) z)
    rw [((p.equations_analytic 0 z).differentiableAt).fderiv_restrictScalars ℝ]
    exact p.regular_zero hz
  have d := project_near p.smooth_family (show p.equationFamily (0,z) = 0 from hz.2) hs
  have c : ContinuousAt p.retract (0,z) := d.self_of_nhds.1
  have nz : ∀ᶠ q in 𝓝 ((0:ℂ),z), (p.retract q).1 ≠ 0 :=
    c.fst.eventually_ne (by rw [p.retract_eq hz]; exact hz.1)
  filter_upwards [d,nz] with q hq hn
  exact ⟨hq.1,hn,hq.2⟩

end Cotangent.Fermat.Parameters
end

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Cotangent.Fermat.Stability

def normAct (z : Ambient) : Ambient := act ((‖z.1‖⁻¹ : ℝ) : ℂ) z

theorem normAct_cont {z : Ambient} (hz : z.1 ≠ 0) : ContinuousAt normAct z := by
  have hn : ContinuousAt (fun y : Ambient => (‖y.1‖⁻¹ : ℝ)) z :=
    continuousAt_fst.norm.inv₀ (norm_ne_zero_iff.mpr hz)
  have hc : ContinuousAt (fun y : Ambient => ((‖y.1‖⁻¹ : ℝ) : ℂ)) z :=
    Complex.continuous_ofReal.continuousAt.comp hn
  exact continuous_act.continuousAt.comp (hc.prodMk continuousAt_id)

theorem normAct_norm {z : Ambient} (hz : z.1 ≠ 0) : ‖(normAct z).1‖ = 1 := by
  simp [normAct,act,norm_smul,Complex.norm_real,norm_ne_zero_iff.mpr hz]

theorem normAct_unit {z : Ambient} (h : ‖z.1‖ = 1) : normAct z = z := by
  simp [normAct,h]

variable {p : Parameters} {ε : ℂ}

theorem normAct_mem {z : Ambient} (h : z ∈ p.fiber ε) : normAct z ∈ p.fiber ε := by
  exact p.act_mem (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr h.1))) h

def rebase (p : Parameters) (ε : ℂ) : C(↥(p.fiber ε),↥(p.fiber ε)) where
  toFun x := ⟨normAct x.val, normAct_mem x.property⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_iff_continuousAt.mpr fun x =>
      (normAct_cont x.property.1).comp continuous_subtype_val.continuousAt) _

theorem rebase_homotopic (p : Parameters) (ε : ℂ) :
    (ContinuousMap.id ↥(p.fiber ε)).Homotopic (rebase p ε) := by
  let c : I × ↥(p.fiber ε) → ℝ := fun q =>
    1 - (q.1 : ℝ) + (q.1 : ℝ) * ‖q.2.val.1‖⁻¹
  have h (q : I × ↥(p.fiber ε)) : 0 < c q := by
    have hz : 0 < ‖q.2.val.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr q.2.property.1)
    have ht := q.1.property
    unfold c
    rcases ht.1.eq_or_lt with he|hl
    · simp [← he]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos hl hz)
  have hc : Continuous c := by
    have a : Continuous (fun q : I × ↥(p.fiber ε) => ‖q.2.val.1‖⁻¹) :=
      (continuous_snd.subtype_val.fst.norm).inv₀ (fun q => norm_ne_zero_iff.mpr q.2.property.1)
    unfold c
    exact (continuous_const.sub continuous_fst.subtype_val).add (continuous_fst.subtype_val.mul a)
  refine ⟨{ toFun := fun q => ⟨act (c q : ℂ) q.2.val,
             p.act_mem (Complex.ofReal_ne_zero.mpr (h q).ne') q.2.property⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · exact (continuous_act.comp ((Complex.continuous_ofReal.comp hc).prodMk continuous_snd.subtype_val)).subtype_mk _
  · intro x
    apply Subtype.ext
    change act (c (0,x) : ℂ) x.val = x.val
    simp [c]
  · intro x
    apply Subtype.ext
    change act (c (1,x) : ℂ) x.val = normAct x.val
    simp [c,normAct]

end Cotangent.Fermat.Stability
end

noncomputable section

open Set Filter Topology

namespace Cotangent.Fermat.Stability

theorem uniform_compact {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y} (hK : IsCompact K) {P : X × Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ q in 𝓝 (x,y), P q) : ∀ᶠ a in 𝓝 x, ∀ b ∈ K, P (a,b) := by
  let U := interior {q | P q}
  have e : ({x} : Set X) ×ˢ K ⊆ U := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change a = x at ha
    subst a
    exact mem_interior_iff_mem_nhds.mpr (h b hb)
  obtain ⟨A,B,hA,_,hm,hn,hs⟩ := generalized_tube_lemma isCompact_singleton hK isOpen_interior e
  filter_upwards [hA.mem_nhds (hm (mem_singleton x))] with a ha b hb
  exact interior_subset (hs (show (a,b) ∈ A ×ˢ B from ⟨ha,hn hb⟩))

end Cotangent.Fermat.Stability

namespace Cotangent.Fermat.Parameters
open Stability

variable (p : Parameters)

theorem deform_joint {X : Type} [TopologicalSpace X] [CompactSpace X]
    {f : X → Ambient} (hf : Continuous f) (hz : ∀ x, f x ∈ p.fiber 0) :
    ∀ᶠ ε in 𝓝 (0:ℂ), ∀ x, ContinuousAt (fun q : ℂ × X => p.retract (q.1,f q.2)) (ε,x) ∧
      p.retract (ε,f x) ∈ p.fiber ε := by
  let g : ℂ × X → ℂ × Ambient := fun u => (u.1, f u.2)
  have cg : Continuous g := continuous_fst.prodMk (hf.comp continuous_snd)
  have a : ∀ x ∈ (Set.univ : Set X), ∀ᶠ u in 𝓝 ((0:ℂ),x), p.retractGood (g u) := by
    intro x _
    exact (cg.continuousAt (x := (0,x))).eventually (p.retract_near (hz x))
  filter_upwards [uniform_compact isCompact_univ (P := fun u => p.retractGood (g u)) a] with ε h x
  have hx := h x (mem_univ _)
  exact ⟨hx.1.comp (f := g) (x := (ε,x)) cg.continuousAt, hx.2⟩

/-- Move a compact family of points to the perturbed cone, retaining any open
condition which holds along the original family. -/
theorem deform_compact {X : Type} [TopologicalSpace X] [CompactSpace X]
    {f : X → Ambient} (hf : Continuous f) (hz : ∀ x, f x ∈ p.fiber 0)
    {P : ℂ → X → Ambient → Prop}
    (hP : ∀ x, ∀ᶠ u in 𝓝 ((0:ℂ),x,f x), P u.1 u.2.1 u.2.2) :
    ∀ᶠ ε in 𝓝 (0:ℂ), Continuous (fun x => p.retract (ε,f x)) ∧
      ∀ x, p.retract (ε,f x) ∈ p.fiber ε ∧ P ε x (p.retract (ε,f x)) := by
  let g : ℂ × X → ℂ × Ambient := fun u => (u.1, f u.2)
  have cg : Continuous g := continuous_fst.prodMk (hf.comp continuous_snd)
  let test : ℂ × X → Prop := fun u =>
    p.retractGood (g u) ∧ P u.1 u.2 (p.retract (g u))
  have a : ∀ x ∈ (Set.univ : Set X), ∀ᶠ u in 𝓝 ((0:ℂ),x), test u := by
    intro x _
    have b := p.retract_near (hz x)
    have c : ContinuousAt (fun u : ℂ × X => (u.1,u.2,p.retract (g u))) (0,x) :=
      continuousAt_fst.prodMk
        (continuousAt_snd.prodMk (b.self_of_nhds.1.comp (x := (0,x)) (f := g) cg.continuousAt))
    have d : ∀ᶠ u in 𝓝 ((0:ℂ),x,p.retract (g (0,x))), P u.1 u.2.1 u.2.2 := by
      change ∀ᶠ u in 𝓝 ((0:ℂ),x,p.retract (0,f x)), _
      rw [p.retract_eq (hz x)]
      exact hP x
    exact ((cg.continuousAt (x := (0,x))).eventually b).and (c.eventually d)
  filter_upwards [uniform_compact isCompact_univ (P := test) a] with ε h
  refine ⟨continuous_iff_continuousAt.mpr fun x => ?_, fun x =>
    ⟨(h x (mem_univ _)).1.2, (h x (mem_univ _)).2⟩⟩
  exact (h x (mem_univ _)).1.1.comp (x := x) (f := fun y => (ε,f y))
    (continuousAt_const.prodMk hf.continuousAt)

end Cotangent.Fermat.Parameters
end

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Cotangent.Fermat.Parameters
open Stability

variable (p : Parameters)

def segment (δ : ℂ) (t : I) (z : Ambient) : Ambient :=
  (1 - (t : ℝ)) • z + (t : ℝ) • normAct (p.retract (δ,z))

def GoodPair (ε δ : ℂ) : Prop :=
  ∀ z ∈ p.fiber ε, ‖z.1‖ = 1 →
    p.retractGood (δ,z) ∧ ∀ t : I, p.retractGood (ε,p.segment δ t z)

theorem initial_segment {z : Ambient} (hz : z ∈ p.fiber 0) (hn : ‖z.1‖ = 1) (t : I) :
    p.segment 0 t z = z := by
  rw [segment, p.retract_eq hz, normAct_unit hn, ← add_smul, sub_add_cancel, one_smul]

theorem near_segment {z : Ambient} (hz : z ∈ p.fiber 0) (hn : ‖z.1‖ = 1) (t : I) :
    ∀ᶠ q in 𝓝 (((0:ℂ),(0:ℂ)),(t,z)), p.retractGood (q.1.1,p.segment q.1.2 q.2.1 q.2.2) := by
  let a := (((0:ℂ),(0:ℂ)),(t,z))
  have da : ContinuousAt (fun q : (ℂ × ℂ) × I × Ambient => (q.1.2,q.2.2)) a := by
    fun_prop
  have db := (p.retract_near hz).self_of_nhds.1.comp (x := a)
    (f := fun q : (ℂ × ℂ) × I × Ambient => (q.1.2,q.2.2)) da
  have dc : ContinuousAt normAct (p.retract (0,z)) := by
    rw [p.retract_eq hz]
    exact normAct_cont hz.1
  have ds : ContinuousAt (fun q : (ℂ × ℂ) × I × Ambient =>
      (q.1.1,p.segment q.1.2 q.2.1 q.2.2)) a := by
    refine continuousAt_fst.fst.prodMk ?_
    have dt : ContinuousAt (fun q : (ℂ × ℂ) × I × Ambient => (q.2.1 : ℝ)) a := by fun_prop
    exact ((continuousAt_const.sub dt).smul continuousAt_snd.snd).add
      (dt.smul (dc.comp (x := a)
        (f := fun q : (ℂ × ℂ) × I × Ambient => p.retract (q.1.2,q.2.2)) db))
  have u : ∀ᶠ y in 𝓝 ((0:ℂ),p.segment 0 t z), p.retractGood y := by
    rw [p.initial_segment hz hn]; exact p.retract_near hz
  exact ds.eventually u

theorem near_pairs : ∀ᶠ q in 𝓝 ((0:ℂ),(0:ℂ)), p.GoodPair q.1 q.2 := by
  let C := (Set.univ : Set I) ×ˢ unitCompact
  let test : ((ℂ × ℂ) × I × Ambient) → Prop := fun q =>
    q.2.2 ∈ p.fiber q.1.1 → p.retractGood (q.1.2,q.2.2) ∧
      p.retractGood (q.1.1,p.segment q.1.2 q.2.1 q.2.2)
  have hc : IsCompact C := isCompact_univ.prod compact_unitCompact
  have e : ∀ yz ∈ C, ∀ᶠ q in 𝓝 (((0:ℂ),(0:ℂ)),yz), test q := by
    rintro ⟨t,z⟩ ⟨_,hz⟩
    have hn : ‖z.1‖ = 1 := by
      obtain ⟨x,hx,rfl⟩ := hz
      simpa [sphereW] using hx
    by_cases h : p.equations 0 z = 0
    · have hp : z ∈ p.fiber 0 :=
        ⟨fun he => (one_ne_zero : (1:ℝ) ≠ 0) (hn.symm.trans (by rw [he,norm_zero])), h⟩
      have c : ContinuousAt (fun q : (ℂ × ℂ) × I × Ambient => (q.1.2,q.2.2)) ((0,0),(t,z)) :=
        by fun_prop
      filter_upwards [c.eventually (p.retract_near hp),p.near_segment hp hn t] with q hq hq' _
      exact ⟨hq,hq'⟩
    · have c : ContinuousAt (fun q : (ℂ × ℂ) × I × Ambient => p.equations q.1.1 q.2.2)
          ((0,0),(t,z)) :=
        p.equations_continuous.continuousAt.comp
          (f := fun q : (ℂ × ℂ) × I × Ambient => (q.1.1,q.2.2)) (by fun_prop)
      filter_upwards [c.eventually_ne h] with q hq hp
      exact False.elim (hq hp.2)
  filter_upwards [uniform_compact hc (P := test) e] with q hq z hz hn
  have hm := mem_unitCompact ((p.equations_zero_iff _ _).mp hz.2).1 hn
  have hs (t : I) := hq (t,z) ⟨mem_univ _,hm⟩ hz
  exact ⟨(hs 0).1,fun t => (hs t).2⟩

end Cotangent.Fermat.Parameters
end

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Cotangent.Fermat.Parameters
open Stability

variable {p : Parameters} {ε δ : ℂ}

theorem good_rebase (h : p.GoodPair ε δ) (x : ↥(p.fiber ε)) :
    p.retractGood (δ,normAct x.val) :=
  (h _ (normAct_mem x.property) (normAct_norm x.property.1)).1

def send (h : p.GoodPair ε δ) : C(↥(p.fiber ε),↥(p.fiber δ)) where
  toFun x := ⟨p.retract (δ,normAct x.val), (good_rebase h x).2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x => ?_) _
    exact (good_rebase h x).1.comp (x := x)
      (f := fun z : ↥(p.fiber ε) => (δ,normAct z.val)) (continuousAt_const.prodMk
      ((normAct_cont x.property.1).comp continuous_subtype_val.continuousAt))

theorem send_homotopy (h : p.GoodPair ε δ) (k : p.GoodPair δ ε) :
    ((send k).comp (send h)).Homotopic (ContinuousMap.id _) := by
  let f : I × ↥(p.fiber ε) → Ambient :=
    fun a => p.segment δ a.1 (normAct a.2.val)
  have hc : Continuous f := by
    have X : Continuous (fun a : I × ↥(p.fiber ε) => normAct a.2.val) :=
      continuous_subtype_val.comp ((rebase p ε).continuous.comp continuous_snd)
    have Y : Continuous (fun a : I × ↥(p.fiber ε) =>
        normAct (p.retract (δ,normAct a.2.val))) :=
      continuous_subtype_val.comp ((rebase p δ).continuous.comp
        ((send h).continuous.comp continuous_snd))
    exact ((continuous_const.sub continuous_fst.subtype_val).smul X).add
      (continuous_fst.subtype_val.smul Y)
  have hm (a : I × ↥(p.fiber ε)) : p.retractGood (ε,f a) :=
    (h _ (normAct_mem a.2.property) (normAct_norm a.2.property.1)).2 a.1
  have H : (rebase p ε).Homotopic ((send k).comp (send h)) := by
    refine ⟨{ toFun := fun a => ⟨p.retract (ε,f a), (hm a).2⟩
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun a => ?_) _
      exact (hm a).1.comp (x := a) (f := fun q => (ε,f q)) (continuousAt_const.prodMk hc.continuousAt)
    · intro x
      apply Subtype.ext
      change p.retract (ε,f (0,x)) = normAct x.val
      have e : f (0,x) = normAct x.val := by simp [f, segment]
      rw [e,p.retract_eq (normAct_mem x.property)]
    · intro x
      apply Subtype.ext
      change p.retract (ε,f (1,x)) = p.retract (ε,normAct (p.retract (δ,normAct x.val)))
      simp [f,segment]
  exact ((rebase_homotopic p ε).trans H).symm

def fiberEquiv (h : p.GoodPair ε δ) (k : p.GoodPair δ ε) :
    ContinuousMap.HomotopyEquiv ↥(p.fiber ε) ↥(p.fiber δ) where
  toFun := send h
  invFun := send k
  left_inv := send_homotopy h k
  right_inv := send_homotopy k h

theorem near_equiv (p : Parameters) :
    ∀ᶠ ε in 𝓝 (0:ℂ), Nonempty (ContinuousMap.HomotopyEquiv ↥(p.fiber ε) ↥(p.fiber 0)) := by
  have a : ContinuousAt (fun ε : ℂ => (ε,(0:ℂ))) 0 := by fun_prop
  have b : ContinuousAt (fun ε : ℂ => ((0:ℂ),ε)) 0 := by fun_prop
  filter_upwards [a.eventually p.near_pairs,b.eventually p.near_pairs] with ε h k
  exact ⟨fiberEquiv h k⟩

theorem near_simple (p : Parameters) [SimplyConnectedSpace ↥(p.fiber 0)] :
    ∀ᶠ ε in 𝓝 (0:ℂ), SimplyConnectedSpace ↥(p.fiber ε) := by
  filter_upwards [p.near_equiv] with ε ⟨e⟩
  exact e.simplyConnectedSpace

end Cotangent.Fermat.Parameters
end

noncomputable section

namespace Cotangent.Fermat.Period

open Set Filter Topology
open scoped unitInterval

abbrev Edge := unitInterval
abbrev Box := Edge × Edge

def quarter (t : ℝ) : ℂ := ((t ^ (4⁻¹ : ℝ) : ℝ) : ℂ)

def LogContinuous (a : ℂ → ℂ → Gaussian.E) : Prop :=
  ContinuousOn (fun p : ℂ × ℂ => a p.1 p.2) {p | p.1^4 + p.2^4 = 1}

def EdgeLaw (a : ℂ → ℂ → Gaussian.E) : Prop :=
  ∀ c d : ℂ, c^4 = 1 → d^4 = 1 → ∃ A : Edge → ℂ, Continuous A ∧ A 0 = 0 ∧
    A 1 = 2*c*d ∧ ∀ t, Gaussian.p.q (A t) = a (c * quarter t.val) (d * quarter (1-t.val))

def X (p : Parameters) (ε : ℂ) (z : p.fiber ε) := (p.L ε 0 z.val.1)^3
def Y (p : Parameters) (ε : ℂ) (z : p.fiber ε) := (p.L ε 2 z.val.1)^3
def U (p : Parameters) (ε ζ : ℂ) (z : p.fiber ε) := ζ * (p.L ε 1 z.val.1)^3
def V (p : Parameters) (ε ζ : ℂ) (z : p.fiber ε) := ζ * (p.L ε 3 z.val.1)^3

def S (p : Parameters) (ε : ℂ) (z : p.fiber ε) := X p ε z ^ 4 + Y p ε z ^ 4

structure Square (p : Parameters) (ε ζ : ℂ) (a : ℂ → ℂ → Gaussian.E) (m n : ℂ) where
  f : Box → p.fiber ε
  r : Box → ℂ
  A : Box → ℂ
  B : Box → ℂ
  cf : Continuous f
  cr : Continuous r
  cA : Continuous A
  cB : Continuous B
  f₁ : ∀ t, f (1,t) = f (0,t)
  f₂ : ∀ s, f (s,1) = f (s,0)
  r₁ : ∀ t, r (1,t) = r (0,t)
  r₂ : ∀ s, r (s,1) = r (s,0)
  rn : ∀ z, r z ≠ 0
  rxy : ∀ z, r z ^ 4 = X p ε (f z) ^ 4 + Y p ε (f z) ^ 4
  ruv : ∀ z, r z ^ 4 = U p ε ζ (f z) ^ 4 + V p ε ζ (f z) ^ 4
  qA : ∀ z, Gaussian.p.q (A z) = a (X p ε (f z) / r z) (Y p ε (f z) / r z)
  qB : ∀ z, Gaussian.p.q (B z) = a (U p ε ζ (f z) / r z) (V p ε ζ (f z) / r z)
  A₁ : ∀ t, A (1,t) - A (0,t) = m
  A₂ : ∀ s, A (s,1) = A (s,0)
  B₁ : ∀ t, B (1,t) = B (0,t)
  B₂ : ∀ s, B (s,1) - B (s,0) = n

def HasSquares (p : Parameters) (ε ζ : ℂ) (a : ℂ → ℂ → Gaussian.E) : Prop :=
  ∃ d : Square p ε ζ a 4 4, ∃ e : Square p ε ζ a 4 (4*Complex.I), d.f (0,0) = e.f (0,0)

end Cotangent.Fermat.Period

end

/-!
# Period squares on the deformed surface

For any continuous logarithm modulo the Gaussian lattice with the prescribed
increments on real quarter-power arcs, construct two torus maps. The first
has jumps 4 and 4, the second has jumps 4 and 4i. Both use the same corner,
on every sufficiently small deformation of the diagonal cone.
-/

/- Simultaneously follow the two twelfth roots and a complex lift of the
elliptic logarithm. The roots close up after four edges. The lift ends at
a Gaussian integer depending on the initial phase of the first root. -/

noncomputable section
namespace Cotangent.Fermat.Period
open Set Filter Topology
open scoped unitInterval

def twelfth (t : ℝ) : ℂ := ((t ^ (12⁻¹ : ℝ) : ℝ) : ℂ)

theorem twelfth_pow {t : ℝ} (ht : 0 ≤ t) : twelfth t ^ 12 = t := by
  rw [twelfth,← Complex.ofReal_pow]
  apply congrArg Complex.ofReal
  simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow ht (by decide : (12 : ℕ) ≠ 0)

theorem twelfth_cube {t : ℝ} (ht : 0 ≤ t) : twelfth t ^ 3 = quarter t := by
  rw [twelfth,quarter,← Complex.ofReal_pow,← Real.rpow_mul_natCast ht]
  norm_num

theorem twelfth_cont : Continuous twelfth := by
  have hc : Continuous (fun t : ℝ => t ^ (12⁻¹ : ℝ)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
  exact Complex.continuous_ofReal.comp hc

theorem twelfth_zero : twelfth 0 = 0 := by
  simp [twelfth,Real.zero_rpow (by norm_num : (12⁻¹ : ℝ) ≠ 0)]

theorem twelfth_one : twelfth 1 = 1 := by simp [twelfth]

abbrev Record := Edge × ℂ × ℂ × ℂ
def track (a : ℂ → ℂ → Gaussian.E) : Set Record :=
  {z | z.2.1 ^ 12 = (z.1.val : ℂ) ∧ z.2.2.1 ^ 12 = 1 - (z.1.val : ℂ) ∧
    Gaussian.p.q z.2.2.2 = a (z.2.1 ^ 3) (z.2.2.1 ^ 3)}

def start (s b : ℂ) : Record := (0,0,s,b)
def stop (r b : ℂ) : Record := (1,r,0,b)

theorem edge_step {a : ℂ → ℂ → Gaussian.E} (h : EdgeLaw a) (r s b : ℂ)
    (hr : r^12 = 1) (hs : s^12 = 1) (hb : Gaussian.p.q b = 0) :
    JoinedIn (track a) (start s b) (stop r (b + 2*r^3*s^3)) := by
  obtain ⟨A,hA,h₀,h₁,hq⟩ := h (r^3) (s^3)
    (by rw [← pow_mul]; exact hr) (by rw [← pow_mul]; exact hs)
  let f (t : Edge) : Record :=
    (t, r * twelfth t.val, s * twelfth (1-t.val), b + A t)
  have hc : Continuous f := by
    refine continuous_id.prodMk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
    · exact continuous_const.mul (twelfth_cont.comp continuous_subtype_val)
    · exact continuous_const.mul (twelfth_cont.comp (continuous_const.sub continuous_subtype_val))
    · exact continuous_const.add hA
  let p : Path (start s b) (stop r (b + 2*r^3*s^3)) :=
    { toFun := f
      continuous_toFun := hc
      source' := by simp [f,start,twelfth_zero,twelfth_one,h₀]
      target' := by simp [f,stop,twelfth_zero,twelfth_one,h₁] }
  refine ⟨p,?_⟩
  intro t
  change (r * twelfth t.val)^12 = (t.val : ℂ) ∧
    (s * twelfth (1-t.val))^12 = 1 - (t.val : ℂ) ∧
    Gaussian.p.q (b + A t) = a ((r * twelfth t.val)^3) ((s * twelfth (1-t.val))^3)
  have ht := sub_nonneg.mpr t.property.2
  simp only [mul_pow,hr,hs,twelfth_pow t.property.1,twelfth_pow ht,one_mul,
    Complex.ofReal_sub,Complex.ofReal_one,map_add,hb,zero_add,hq,
    twelfth_cube t.property.1,twelfth_cube ht,and_self]

def turn := -Complex.I

theorem turn_cube : turn ^ 3 = Complex.I := by
  rw [turn,neg_pow,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul]]
  norm_num

theorem turn_pow : turn ^ 12 = 1 := by
  rw [show (12:ℕ) = 3*4 by decide,pow_mul,turn_cube,show (4:ℕ) = 2*2 by decide,
    pow_mul,Complex.I_sq]
  norm_num

theorem cycle {a : ℂ → ℂ → Gaussian.E} (h : EdgeLaw a) (r : ℂ)
    (hr : r^12 = 1) (hq : Gaussian.p.q (r^3) = 0) :
    JoinedIn (track a) (start 1 0) (start 1 (-4*Complex.I*r^3)) := by
  let d := 2*r^3
  have hd : Gaussian.p.q d = 0 := Gaussian.q_mul (by
    rw [← one_add_one_eq_two,map_add,Gaussian.q_one,zero_add]) hq
  have hi := Gaussian.q_mul Gaussian.q_I hd
  have hrt : (r * turn)^12 = 1 := by rw [mul_pow,hr,turn_pow,one_mul]
  have e₁ := edge_step h r 1 0 hr (one_pow _) (map_zero _)
  have e₂ := edge_step h r turn (d - Complex.I*d) hr turn_pow (by rw [map_sub,hd,hi,sub_zero])
  have e₃ := edge_step h (r*turn) turn (d - Complex.I*d) hrt turn_pow
    (by rw [map_sub,hd,hi,sub_zero])
  have e₄ := edge_step h (r*turn) 1 (-(Complex.I*d) - Complex.I*d) hrt (one_pow _)
    (by rw [map_sub,map_neg,hi,neg_zero,sub_zero])
  rw [show 0 + 2*r^3*(1:ℂ)^3 = d by unfold d; ring] at e₁
  rw [turn_cube,show d - Complex.I*d + 2*r^3*Complex.I = d by unfold d; ring] at e₂
  rw [mul_pow r,turn_cube,show d - Complex.I*d + 2*(r^3*Complex.I)*Complex.I = -(Complex.I*d) by
    unfold d
    linear_combination 2*r^3 * Complex.I_sq] at e₃
  rw [mul_pow r,turn_cube,
    show -(Complex.I*d) - Complex.I*d + 2*(r^3*Complex.I)*(1:ℂ)^3 = -(Complex.I*d) by
      unfold d; ring,
    show -(Complex.I*d) - Complex.I*d = -4*Complex.I*r^3 by unfold d; ring] at e₄
  exact ((e₁.trans e₂.symm).trans e₃).trans e₄.symm

abbrev Loop (a : ℂ → ℂ → Gaussian.E) (m : ℂ) :=
  {q : Path (start 1 0) (start 1 m) // ∀ t, q t ∈ track a}

theorem cycles {a : ℂ → ℂ → Gaussian.E} (h : EdgeLaw a) :
    Nonempty (Loop a 4) ∧ Nonempty (Loop a (4*Complex.I)) := by
  have r := cycle h turn turn_pow (by rw [turn_cube,Gaussian.q_I])
  have s := cycle h (-1) (by norm_num) (by
    rw [show (-1:ℂ)^3 = -1 by norm_num,map_neg,Gaussian.q_one,neg_zero])
  rw [turn_cube,show -4 * Complex.I * Complex.I = 4 by rw [mul_assoc,Complex.I_mul_I]; ring] at r
  rw [show -4 * Complex.I * (-1:ℂ)^3 = 4 * Complex.I by ring] at s
  exact ⟨⟨⟨r.somePath,r.somePath_mem⟩⟩,⟨⟨s.somePath,s.somePath_mem⟩⟩⟩

end Cotangent.Fermat.Period
end

/- The affine plane over the parameter square. The signs in the remaining
coordinates allow the same branch of the twelfth root over the whole square. -/

noncomputable section
namespace Cotangent.Fermat.Period
open Set Filter Topology Matrix

def corner (t u : ℂ) : Fermat.V := (rectangle_exists t u).choose

theorem corner_data (t u : ℂ) :
    row 16 (corner t u) = 0 ∧ ell (corner t u) = 0 ∧ row 0 (corner t u) = t ∧
    row 1 (corner t u) = -u ∧ row 2 (corner t u) = 1-t ∧ row 3 (corner t u) = u-1 :=
  (rectangle_exists t u).choose_spec

def plane (d : Box) : Fermat.V :=
  corner 0 0 + (d.1.val:ℂ) • (corner 1 0 - corner 0 0) +
    (d.2.val:ℂ) • (corner 0 1 - corner 0 0)

theorem plane_cont : Continuous plane := by unfold plane; fun_prop

theorem plane_row (j : J) (d : Box) :
    row j (plane d) = row j (corner 0 0) + (d.1.val:ℂ) * (row j (corner 1 0) - row j (corner 0 0)) +
      (d.2.val:ℂ) * (row j (corner 0 1) - row j (corner 0 0)) := by
  simp only [row,plane,dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul]

theorem plane_data (d : Box) :
    row 16 (plane d) = 0 ∧ ell (plane d) = 0 ∧ row 0 (plane d) = d.1.val ∧
    row 1 (plane d) = -(d.2.val:ℂ) ∧ row 2 (plane d) = 1-(d.1.val:ℂ) ∧
    row 3 (plane d) = (d.2.val:ℂ)-1 := by
  obtain ⟨h16,_,h0,h1,h2,h3⟩ := corner_data 0 0
  obtain ⟨k16,_,k0,k1,k2,k3⟩ := corner_data 1 0
  obtain ⟨m16,_,m0,m1,m2,m3⟩ := corner_data 0 1
  simp only [ell,plane_row,h16,h0,h1,h2,h3,k16,k0,k1,k2,k3,m16,m0,m1,m2,m3]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

def parameter (d : Record × Record) : Box := (d.1.1,d.2.1)

def roots (ζ : ℂ) (d : Record × Record) : W := fun j =>
  if j = 0 then d.1.2.1 else
  if j = 1 then -ζ * d.2.2.1 else
  if j = 2 then d.1.2.2.1 else
  if j = 3 then -ζ * d.2.2.2.1 else
  -ζ * twelfth (-(row j (plane (parameter d))).re)

def rectangle (ζ : ℂ) (d : Record × Record) : Ambient :=
  (roots ζ d,plane (parameter d))

theorem rectangle_cont (ζ : ℂ) : Continuous (rectangle ζ) := by
  have hc : Continuous parameter := continuous_fst.fst.prodMk continuous_snd.fst
  have hp := plane_cont.comp hc
  apply Continuous.prodMk _ hp
  apply continuous_pi
  intro j
  have hr : Continuous (fun d => row j (plane (parameter d))) := by
    unfold row dotProduct
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).comp hp)
  unfold roots
  split_ifs
  · exact continuous_fst.snd.fst
  · exact continuous_const.mul continuous_snd.snd.fst
  · exact continuous_fst.snd.snd.fst
  · exact continuous_const.mul continuous_snd.snd.snd.fst
  · exact continuous_const.mul (twelfth_cont.comp (Complex.continuous_re.comp hr).neg)

theorem twist_pow {ζ : ℂ} (hζ : ζ^4 = -1) : (-ζ)^12 = -1 := by
  rw [show (12:ℕ) = 4*3 by decide,pow_mul,show (-ζ)^4 = ζ^4 by ring,hζ]
  norm_num

theorem twist_cube {ζ : ℂ} (hζ : ζ^4 = -1) (w : ℂ) : ζ * (-ζ * w)^3 = w^3 := by
  linear_combination -w^3 * hζ

theorem roots_last (ζ : ℂ) (d : Record × Record) : roots ζ d 16 = 0 := by
  simp [roots,(plane_data (parameter d)).1,twelfth_zero]

theorem roots_cover {a : ℂ → ℂ → Gaussian.E} {ζ : ℂ} (hζ : ζ^4 = -1) (d : Record × Record)
    (hx : d.1 ∈ track a) (hy : d.2 ∈ track a) :
    Cover (roots ζ d) (plane (parameter d)) := by
  obtain ⟨hr,he,h0,h1,h2,h3⟩ := plane_data (parameter d)
  intro j
  by_cases hj : j = 16
  · rw [hj,hr,roots_last]
    simp
  unfold roots
  split_ifs with h h' h'' h'''
  · rw [h,h0,hx.1]
    rfl
  · rw [h',h1,mul_pow,twist_pow hζ,hy.1,neg_one_mul]
    rfl
  · rw [h'',h2,hx.2.1]
    rfl
  · rw [h''',h3,mul_pow,twist_pow hζ,hy.2.1]
    unfold parameter
    ring
  · have j16 : j.val ≠ 16 := fun e => hj (Fin.ext e)
    have jl : j.val < 17 := j.isLt
    have j0 : j.val ≠ 0 := fun e => h (Fin.ext e)
    have j1 : j.val ≠ 1 := fun e => h' (Fin.ext e)
    have j2 : j.val ≠ 2 := fun e => h'' (Fin.ext e)
    have j3 : j.val ≠ 3 := fun e => h''' (Fin.ext e)
    let k : A16 := ⟨j.val, by omega⟩
    have hh : k.castSucc = j := rfl
    have hk : 4 ≤ k.val := by
      change 4 ≤ j.val
      omega
    obtain ⟨hneg,hi⟩ := rectangle_negative k hk _ hr he _ _
      d.1.1.property d.2.1.property h0 h1 h2
    rw [hh] at hneg hi
    rw [mul_pow,twist_pow hζ,twelfth_pow (neg_nonneg.mpr hneg.le)]
    apply Complex.ext <;> simp [hi]

theorem rectangle_mem (p : Parameters) {a : ℂ → ℂ → Gaussian.E}
    {ζ : ℂ} (hζ : ζ^4 = -1) (d : Record × Record) (hx : d.1 ∈ track a) (hy : d.2 ∈ track a) :
    rectangle ζ d ∈ p.fiber 0 := by
  apply (p.fiber_zero _).mpr
  refine ⟨?_,roots_cover hζ d hx hy,roots_last _ _,(plane_data _).2.1⟩
  intro he
  have x0 : d.1.2.1 = 0 := by simpa [rectangle,roots] using congrFun he 0
  have x2 : d.1.2.2.1 = 0 := by simpa [rectangle,roots] using congrFun he 2
  have e := hx.2.1
  rw [← hx.1,x0,x2] at e
  simp at e

end Cotangent.Fermat.Period
end

noncomputable section
namespace Cotangent.Fermat.Period
open Set Filter Topology

variable {a : ℂ → ℂ → Gaussian.E} {ζ m n : ℂ}
  (p : Parameters) (hζ : ζ^4 = -1) (l : Loop a m) (k : Loop a n)

def grid (z : Box) : Record × Record := (l.val z.1,k.val z.2)

def initial (hζ : ζ^4 = -1) (z : Box) : p.fiber 0 :=
  ⟨rectangle ζ (grid l k z),rectangle_mem p hζ _ (l.property z.1) (k.property z.2)⟩

theorem initial_cont : Continuous (initial p l k hζ) :=
  ((rectangle_cont ζ).comp ((l.val.continuous.comp continuous_fst).prodMk
    (k.val.continuous.comp continuous_snd))).subtype_mk _

theorem initial_one (t : Edge) : initial p l k hζ (1,t) = initial p l k hζ (0,t) := by
  apply Subtype.ext
  change rectangle ζ (l.val 1,k.val t) = rectangle ζ (l.val 0,k.val t)
  rw [l.val.target,l.val.source]
  rfl

theorem initial_two (t : Edge) : initial p l k hζ (t,1) = initial p l k hζ (t,0) := by
  apply Subtype.ext
  change rectangle ζ (l.val t,k.val 1) = rectangle ζ (l.val t,k.val 0)
  rw [k.val.target,k.val.source]
  rfl

theorem initial_coord (z : Box) :
    X p 0 (initial p l k hζ z) = (l.val z.1).2.1 ^ 3 ∧
    Y p 0 (initial p l k hζ z) = (l.val z.1).2.2.1 ^ 3 ∧
    U p 0 ζ (initial p l k hζ z) = (k.val z.2).2.1 ^ 3 ∧
    V p 0 ζ (initial p l k hζ z) = (k.val z.2).2.2.1 ^ 3 := by
  simp only [X,Y,U,V,Parameters.L_apply,zero_mul,add_zero]
  have r₀ : firstFour 0 = 0 := rfl
  have r₁ : firstFour 1 = 1 := rfl
  have r₂ : firstFour 2 = 2 := rfl
  have r₃ : firstFour 3 = 3 := rfl
  simp [initial,rectangle,roots,r₀,r₁,r₂,r₃,grid,-neg_mul,twist_cube hζ]

theorem loop_relation (t : Edge) :
    ((l.val t).2.1 ^ 3)^4 + ((l.val t).2.2.1 ^ 3)^4 = 1 := by
  have h := l.property t
  rw [← pow_mul,← pow_mul,show (3:ℕ)*4 = 12 by decide,h.1,h.2.1]
  ring

def initial_square : Square p 0 ζ a m n where
  f := initial p l k hζ
  r := fun _ => 1
  A := fun z => (l.val z.1).2.2.2
  B := fun z => (k.val z.2).2.2.2
  cf := initial_cont p hζ l k
  cr := continuous_const
  cA := (l.val.continuous.comp continuous_fst).snd.snd.snd
  cB := (k.val.continuous.comp continuous_snd).snd.snd.snd
  f₁ := initial_one p hζ l k
  f₂ := initial_two p hζ l k
  r₁ := fun _ => rfl
  r₂ := fun _ => rfl
  rn := fun _ => one_ne_zero
  rxy := by
    intro z
    obtain ⟨hx,hy,_,_⟩ := initial_coord p hζ l k z
    rw [hx,hy,loop_relation,one_pow]
  ruv := by
    intro z
    obtain ⟨_,_,hu,hv⟩ := initial_coord p hζ l k z
    rw [hu,hv,loop_relation,one_pow]
  qA := by
    intro z
    obtain ⟨hx,hy,_,_⟩ := initial_coord p hζ l k z
    rw [hx,hy,div_one,div_one]
    exact (l.property z.1).2.2
  qB := by
    intro z
    obtain ⟨_,_,hu,hv⟩ := initial_coord p hζ l k z
    rw [hu,hv,div_one,div_one]
    exact (k.property z.2).2.2
  A₁ := by
    intro t
    change (l.val 1).2.2.2 - (l.val 0).2.2.2 = m
    rw [l.val.target,l.val.source]
    exact sub_zero m
  A₂ := fun _ => rfl
  B₁ := fun _ => rfl
  B₂ := by
    intro s
    change (k.val 1).2.2.2 - (k.val 0).2.2.2 = n
    rw [k.val.target,k.val.source]
    exact sub_zero n

theorem initial_corner :
    ((initial_square p hζ l k).f (0,0)).val = rectangle ζ (start 1 0,start 1 0) := by
  change rectangle ζ (l.val 0,k.val 0) = _
  rw [l.val.source,k.val.source]

end Cotangent.Fermat.Period
end

/- Work in the total space of the moving cones. Where the common fourth
power has positive real part, use its principal fourth root to obtain two
points of the affine Fermat curve and their elliptic logarithms. -/

noncomputable section
namespace Cotangent.Fermat.Period
open Set Filter Topology

abbrev Family (p : Parameters) := {u : ℂ × Ambient // u.2 ∈ p.fiber u.1}

variable {p : Parameters} {ε ζ : ℂ} {a : ℂ → ℂ → Gaussian.E}

def member (p : Parameters) (ε : ℂ) (z : p.fiber ε) : Family p := ⟨(ε,z.val),z.property⟩

theorem member_cont (p : Parameters) (ε : ℂ) : Continuous (member p ε) :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

def raw (i : A4) (u : Family p) := (p.L u.val.1 i u.val.2.1)^3
def total (u : Family p) := raw 0 u ^ 4 + raw 2 u ^ 4
def window (p : Parameters) : Set (Family p) := {u | 0 < (total u).re}
def divisor (u : Family p) := total u ^ (4⁻¹ : ℂ)
def ellLogs (ζ : ℂ) (a : ℂ → ℂ → Gaussian.E) (u : Family p) : Gaussian.E × Gaussian.E :=
  (a (raw 0 u / divisor u) (raw 2 u / divisor u),
   a (ζ * raw 1 u / divisor u) (ζ * raw 3 u / divisor u))

theorem total_balance (hζ : ζ^4 = -1) (u : Family p) :
    total u = (ζ * raw 1 u)^4 + (ζ * raw 3 u)^4 := by
  have h := ((p.equations_zero_iff u.val.1 u.val.2).mp u.property.2).2.2
  rw [Parameters.F,Fin.sum_univ_four] at h
  simp only [total,raw,mul_pow,hζ,← pow_mul,show (3:ℕ)*4=12 by decide]
  linear_combination h

theorem divisor_four (u : Family p) : divisor u ^ 4 = total u := by
  simpa only [divisor,Nat.cast_ofNat] using
    Complex.cpow_nat_inv_pow (total u) (by decide : (4:ℕ) ≠ 0)

theorem divisor_ne {u : Family p} (hu : u ∈ window p) : divisor u ≠ 0 := by
  intro h
  change 0 < (total u).re at hu
  rw [← divisor_four,h] at hu
  simp at hu

theorem raw_cont (p : Parameters) (i : A4) : Continuous (raw (p := p) i) := by
  unfold raw
  simp only [Parameters.L_apply]
  fun_prop

theorem total_cont (p : Parameters) : Continuous (total (p := p)) :=
  ((raw_cont p 0).pow 4).add ((raw_cont p 2).pow 4)

theorem window_open (p : Parameters) : IsOpen (window p) :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (total_cont p))

theorem divisor_cont (p : Parameters) : ContinuousOn divisor (window p) := by
  intro u hu
  have hr : total u ∈ Complex.slitPlane := Or.inl hu
  exact ((continuousAt_cpow_const (b := 4⁻¹) hr).comp
    (f := total) (x := u) (total_cont p).continuousAt).continuousWithinAt

theorem normalized_log_cont (ha : LogContinuous a) {f g : Family p → ℂ}
    (hf : Continuous f) (hg : Continuous g) (he : ∀ u, total u = f u ^ 4 + g u ^ 4) :
    ContinuousOn (fun u => a (f u / divisor u) (g u / divisor u)) (window p) := by
  have h : ContinuousOn (fun u : Family p => (f u / divisor u, g u / divisor u)) (window p) :=
    (hf.continuousOn.div (divisor_cont p) (fun _ hu => divisor_ne hu)).prodMk
      (hg.continuousOn.div (divisor_cont p) (fun _ hu => divisor_ne hu))
  apply ContinuousOn.comp ha h
  intro u hu
  change (f u / divisor u)^4 + (g u / divisor u)^4 = 1
  rw [div_pow,div_pow,← add_div,← he,← divisor_four,div_self (pow_ne_zero _ (divisor_ne hu))]

theorem ellLogs_cont (hζ : ζ^4 = -1) (ha : LogContinuous a) :
    ContinuousOn (ellLogs ζ a) (window p) :=
  (normalized_log_cont ha (raw_cont p 0) (raw_cont p 2) (fun _ => rfl)).prodMk
    (normalized_log_cont ha (continuous_const.mul (raw_cont p 1))
      (continuous_const.mul (raw_cont p 3)) (total_balance hζ))

def close (ζ : ℂ) (a : ℂ → ℂ → Gaussian.E) (x y : Family p) : Prop :=
  y ∈ window p ∧
  (ellLogs ζ a y).1 - (ellLogs ζ a x).1 ∈ (Gaussian.p.log 0).source ∧
  (ellLogs ζ a y).2 - (ellLogs ζ a x).2 ∈ (Gaussian.p.log 0).source

theorem difference_near {Z : Type} [TopologicalSpace Z] {x : Z}
    {f : Z → Gaussian.E} (h : ContinuousAt f x) :
    ∀ᶠ u in 𝓝 (x,x), f u.2 - f u.1 ∈ (Gaussian.p.log 0).source := by
  have c : ContinuousAt (fun u : Z × Z => f u.2 - f u.1) (x,x) :=
    (h.comp (x := (x,x)) (f := Prod.snd) continuousAt_snd).sub
      (h.comp (x := (x,x)) (f := Prod.fst) continuousAt_fst)
  have he : f x - f x ∈ (Gaussian.p.log 0).source := by
    rw [sub_self]
    exact Gaussian.p.mem_log 0
  exact c.preimage_mem_nhds ((Gaussian.p.log 0).open_source.mem_nhds he)

theorem close_near (hζ : ζ^4 = -1) (ha : LogContinuous a) {x : Family p}
    (hx : x ∈ window p) : ∀ᶠ u in 𝓝 (x,x), close ζ a u.1 u.2 := by
  have h : ContinuousAt (ellLogs ζ a) x :=
    (ellLogs_cont (p := p) hζ ha).continuousAt ((window_open p).mem_nhds hx)
  have h₀ : ∀ᶠ u in 𝓝 (x,x), u.2 ∈ window p :=
    continuousAt_snd.preimage_mem_nhds ((window_open p).mem_nhds hx)
  exact h₀.and ((difference_near h.fst).and (difference_near h.snd))

end Cotangent.Fermat.Period
end

/- Compactness gives a single perturbation neighborhood in which all changes
of the elliptic logarithms have values in one local sheet around zero. Using
that same sheet on the entire square preserves both increments exactly. -/

noncomputable section
namespace Cotangent.Fermat.Period
open Set Filter Topology

variable {p : Parameters} {ε ζ m n : ℂ} {a : ℂ → ℂ → Gaussian.E}

def old (d : Square p 0 ζ a m n) (x : Box) : Family p := member p 0 (d.f x)

theorem old_cont (d : Square p 0 ζ a m n) : Continuous (old d) :=
  (member_cont p 0).comp d.cf

theorem old_total (d : Square p 0 ζ a m n) (h : ∀ x, d.r x = 1) (x : Box) :
    total (old d x) = 1 := by
  change X p 0 (d.f x) ^ 4 + Y p 0 (d.f x) ^ 4 = 1
  rw [← d.rxy,h,one_pow]

theorem old_window (d : Square p 0 ζ a m n) (h : ∀ x, d.r x = 1) (x : Box) :
    old d x ∈ window p := by
  change 0 < (total (old d x)).re
  rw [old_total d h,Complex.one_re]
  exact zero_lt_one

theorem old_eval (d : Square p 0 ζ a m n) (h : ∀ x, d.r x = 1) (x : Box) :
    Gaussian.p.q (d.A x) = (ellLogs ζ a (old d x)).1 ∧
    Gaussian.p.q (d.B x) = (ellLogs ζ a (old d x)).2 := by
  have he : divisor (old d x) = d.r x := by rw [divisor,old_total d h,Complex.one_cpow,h]
  simp only [ellLogs,he]
  exact ⟨d.qA x,d.qB x⟩

theorem move_grid (hζ : ζ^4 = -1) (ha : LogContinuous a)
    (d : Square p 0 ζ a m n) (h : ∀ x, d.r x = 1) :
    ∀ᶠ ε in 𝓝 (0:ℂ), ∃ g : Box → p.fiber ε, Continuous g ∧
      (∀ x, close ζ a (old d x) (member p ε (g x))) ∧
      ∀ x, (g x).val = p.retract (ε,(d.f x).val) := by
  let f (x : Box) := (d.f x).val
  have hf : Continuous f := continuous_subtype_val.comp d.cf
  have hz (x : Box) : f x ∈ p.fiber 0 := (d.f x).property
  let cond (ε : ℂ) (x : Box) (y : Ambient) :=
    ∀ hy : y ∈ p.fiber ε, close ζ a (old d x) (member p ε ⟨y,hy⟩)
  have hc (x : Box) : ∀ᶠ u in 𝓝 ((0:ℂ),x,f x), cond u.1 u.2.1 u.2.2 := by
    let T : Set (ℂ × Box × Ambient) := {u | u.2.2 ∈ p.fiber u.1}
    let v : T := ⟨(0,x,f x),hz x⟩
    let P (u : ℂ × Box × Ambient) := cond u.1 u.2.1 u.2.2
    let G (q : T) : Family p × Family p :=
      (old d q.val.2.1, ⟨(q.val.1,q.val.2.2),q.property⟩)
    have hG : Continuous G :=
      ((old_cont d).comp continuous_subtype_val.snd.fst).prodMk
        ((continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.snd).subtype_mk _)
    have hP : ∀ᶠ q : T in 𝓝 v, P q.val := by
      have hnear : ∀ᶠ t in 𝓝 (G v), close ζ a t.1 t.2 :=
        close_near hζ ha (old_window d h x)
      filter_upwards [(hG.continuousAt (x := v)).eventually hnear] with q hq
      exact fun _ => hq
    have e := eventually_nhdsWithin_iff.mp ((eventually_nhds_subtype_iff T v P).mp hP)
    filter_upwards [e] with u hu
    exact fun h => hu h h
  filter_upwards [p.deform_compact hf hz (P := cond) hc] with ε hε
  let g (x : Box) : p.fiber ε := ⟨p.retract (ε,f x),(hε.2 x).1⟩
  exact ⟨g,hε.1.subtype_mk _,fun x => (hε.2 x).2 _,fun _ => rfl⟩

def adjust (ζ : ℂ) (a : ℂ → ℂ → Gaussian.E) (x y : Family p) : ℂ × ℂ :=
  (Gaussian.p.log 0 ((ellLogs ζ a y).1 - (ellLogs ζ a x).1),
   Gaussian.p.log 0 ((ellLogs ζ a y).2 - (ellLogs ζ a x).2))

theorem adjust_cont (hζ : ζ^4 = -1) (ha : LogContinuous a) {f g : Box → Family p}
    (hf : Continuous f) (hg : Continuous g) (hw : ∀ x, f x ∈ window p)
    (hc : ∀ x, close ζ a (f x) (g x)) : Continuous (fun x => adjust ζ a (f x) (g x)) := by
  have h₀ : Continuous (fun x => ellLogs ζ a (f x)) :=
    (ellLogs_cont hζ ha).comp_continuous hf hw
  have h₁ : Continuous (fun x => ellLogs ζ a (g x)) :=
    (ellLogs_cont hζ ha).comp_continuous hg (fun x => (hc x).1)
  have hlog := (Gaussian.p.log 0).continuousOn
  exact (hlog.comp_continuous (h₁.fst.sub h₀.fst) (fun x => (hc x).2.1)).prodMk
    (hlog.comp_continuous (h₁.snd.sub h₀.snd) (fun x => (hc x).2.2))

end Cotangent.Fermat.Period
end

noncomputable section
namespace Cotangent.Fermat.Period
open Set Filter Topology

variable {p : Parameters} {ε ζ m n : ℂ} {a : ℂ → ℂ → Gaussian.E}

theorem deform_square (hζ : ζ^4 = -1) (ha : LogContinuous a)
    (d : Square p 0 ζ a m n) (h : ∀ x, d.r x = 1) :
    ∀ᶠ ε in 𝓝 (0:ℂ), ∃ e : Square p ε ζ a m n,
      ∀ x, (e.f x).val = p.retract (ε,(d.f x).val) := by
  filter_upwards [move_grid hζ ha d h] with ε hε
  obtain ⟨g,hg,hc,he⟩ := hε
  let y (x : Box) := member p ε (g x)
  let c (x : Box) := adjust ζ a (old d x) (y x)
  have hy : Continuous y := (member_cont p ε).comp hg
  have hw (x : Box) : y x ∈ window p := (hc x).1
  have hcor : Continuous c := adjust_cont hζ ha (old_cont d) hy (old_window d h) hc
  have g₁ (t : Edge) : g (1,t) = g (0,t) := by
    apply Subtype.ext
    rw [he,he,d.f₁]
  have g₂ (s : Edge) : g (s,1) = g (s,0) := by
    apply Subtype.ext
    rw [he,he,d.f₂]
  have y₁ (t : Edge) : y (1,t) = y (0,t) := congrArg (member p ε) (g₁ t)
  have y₂ (s : Edge) : y (s,1) = y (s,0) := congrArg (member p ε) (g₂ s)
  have c₁ (t : Edge) : c (1,t) = c (0,t) := by
    unfold c old
    rw [d.f₁,y₁]
  have c₂ (s : Edge) : c (s,1) = c (s,0) := by
    unfold c old
    rw [d.f₂,y₂]
  have hA (x : Box) : Gaussian.p.q (c x).1 = (ellLogs ζ a (y x)).1 - (ellLogs ζ a (old d x)).1 :=
    Gaussian.p.q_log (hc x).2.1
  have hB (x : Box) : Gaussian.p.q (c x).2 = (ellLogs ζ a (y x)).2 - (ellLogs ζ a (old d x)).2 :=
    Gaussian.p.q_log (hc x).2.2
  refine ⟨{
    f := g
    r := fun x => divisor (y x)
    A := fun x => d.A x + (c x).1
    B := fun x => d.B x + (c x).2
    cf := hg
    cr := (divisor_cont p).comp_continuous hy hw
    cA := d.cA.add hcor.fst
    cB := d.cB.add hcor.snd
    f₁ := g₁
    f₂ := g₂
    r₁ := fun t => congrArg divisor (y₁ t)
    r₂ := fun s => congrArg divisor (y₂ s)
    rn := fun x => divisor_ne (hw x)
    rxy := fun x => divisor_four (y x)
    ruv := fun x => (divisor_four (y x)).trans (total_balance hζ (y x))
    qA := ?_
    qB := ?_
    A₁ := ?_
    A₂ := ?_
    B₁ := ?_
    B₂ := ?_ }, he⟩
  · intro x
    rw [map_add,hA,(old_eval d h x).1,add_comm,sub_add_cancel]
    rfl
  · intro x
    rw [map_add,hB,(old_eval d h x).2,add_comm,sub_add_cancel]
    rfl
  · intro t
    rw [c₁,add_sub_add_right_eq_sub,d.A₁]
  · intro s
    rw [c₂,d.A₂]
  · intro t
    rw [c₁,d.B₁]
  · intro s
    rw [c₂,add_sub_add_right_eq_sub,d.B₂]

theorem eventually_squares (p : Parameters) {ζ : ℂ} (hζ : ζ^4 = -1)
    (a : ℂ → ℂ → Gaussian.E) (ha : LogContinuous a) (he : EdgeLaw a) :
    ∀ᶠ ε in 𝓝 (0:ℂ), HasSquares p ε ζ a := by
  obtain ⟨⟨l⟩,⟨k⟩⟩ := cycles he
  filter_upwards [deform_square hζ ha (initial_square p hζ l l) (fun _ => rfl),
    deform_square hζ ha (initial_square p hζ l k) (fun _ => rfl)] with ε hd he'
  obtain ⟨d,hd⟩ := hd
  obtain ⟨e,he'⟩ := he'
  refine ⟨d,e,Subtype.ext ?_⟩
  rw [hd,he',initial_corner,initial_corner]

end Cotangent.Fermat.Period
end

/-! Transport of the counterexample along universe lifts. -/
noncomputable section

open OMA.S_arxiv_2406_04139 Set
open scoped Manifold ContDiff

namespace Cotangent.Universe

universe u

variable {X : Type} [TopologicalSpace X]

theorem infinite_down (x : X) [Infinite (FundamentalGroup (ULift.{u} X) (ULift.up x))] :
    Infinite (FundamentalGroup X x) := by
  let e : C(X,ULift.{u} X) := ⟨ULift.up,Homeomorph.ulift.symm.continuous⟩
  let r : C(ULift.{u} X,X) := ⟨ULift.down,Homeomorph.ulift.continuous⟩
  have h : Function.Surjective (FundamentalGroup.map e x) := by
    change Function.Surjective (fun a : Path.Homotopic.Quotient x x => a.map e)
    intro a
    refine ⟨a.map r, ?_⟩
    induction a using Quotient.inductionOn with
    | _ p => rfl
  exact Infinite.of_surjective _ h

variable {n : ℕ} [ChartedSpace (Coordinates n) X]

def upChart (a : ULift.{u} X) : OpenPartialHomeomorph (ULift.{u} X) (Coordinates n) where
  toFun x := chartAt (Coordinates n) a.down x.down
  invFun z := ⟨(chartAt (Coordinates n) a.down).symm z⟩
  source := {x | x.down ∈ (chartAt (Coordinates n) a.down).source}
  target := (chartAt (Coordinates n) a.down).target
  map_source' _ hx := (chartAt (Coordinates n) a.down).map_source hx
  map_target' _ hz := (chartAt (Coordinates n) a.down).map_target hz
  left_inv' _ hx := congrArg ULift.up ((chartAt (Coordinates n) a.down).left_inv hx)
  right_inv' _ hz := (chartAt (Coordinates n) a.down).right_inv hz
  open_source := (chartAt (Coordinates n) a.down).open_source.preimage Homeomorph.ulift.continuous
  open_target := (chartAt (Coordinates n) a.down).open_target
  continuousOn_toFun :=
    (chartAt (Coordinates n) a.down).continuousOn.comp Homeomorph.ulift.continuous.continuousOn
      (fun _ hx => hx)
  continuousOn_invFun :=
    Homeomorph.ulift.symm.continuous.comp_continuousOn
      (chartAt (Coordinates n) a.down).continuousOn_symm

local instance upCharts : ChartedSpace (Coordinates n) (ULift.{u} X) where
  atlas := range (upChart (n := n))
  chartAt := upChart
  mem_chart_source x := mem_chart_source _ x.down
  chart_mem_atlas := fun x => mem_range_self x

theorem up_manifold [IsManifold (ComplexModel n) ω X] :
    IsManifold (ComplexModel n) ω (ULift.{u} X) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ range (upChart (n := n)) at he
  change e' ∈ range (upChart (n := n)) at he'
  obtain ⟨a,rfl⟩ := he
  obtain ⟨b,rfl⟩ := he'
  exact (StructureGroupoid.compatible (contDiffGroupoid ω (ComplexModel n))
    (chart_mem_atlas _ a.down) (chart_mem_atlas _ b.down)).1

theorem semiample_up (h : HasWeaklySemiampleCotangent X n) :
    HasWeaklySemiampleCotangent (ULift.{u} X) n := by
  obtain ⟨m,hm,sec⟩ := h
  refine ⟨m,hm,?_⟩
  intro a z hz v hv
  obtain ⟨P,hP,hne⟩ := sec a.down z hz v hv
  exact ⟨fun x => P x.down, ⟨fun x => hP.1 x.down, fun x => hP.2.1 x.down,
    fun x y t => hP.2.2 x.down y.down t.down⟩,hne⟩

theorem pluri_down {m : ℕ} {F : ULift.{u} X → Coordinates n → ℂ}
    (h : IsPluricanonical m F) :
    IsPluricanonical m (fun x : X => F (ULift.up x)) :=
  ⟨fun a => h.1 ⟨a⟩,fun a b x => h.2 ⟨a⟩ ⟨b⟩ ⟨x⟩⟩

theorem general_down (h : IsOfGeneralType (ULift.{u} X) n) : IsOfGeneralType X n := by
  obtain ⟨m,F₀,F,hm,h₀,hF,a,z,hz,hne,hr⟩ := h
  exact ⟨m,fun x => F₀ ⟨x⟩,fun i x => F i ⟨x⟩,hm,pluri_down h₀,
    fun i => pluri_down (hF i), a.down,z,hz,hne,hr⟩

theorem lower_universe (h : type_of% @OMA.S_arxiv_2406_04139.main.{u}) :
    type_of% @OMA.S_arxiv_2406_04139.main.{0} := by
  intro k Y top sep count comp conn charts manifold ng hs y
  have : SecondCountableTopology (ULift.{u} Y) :=
    (Homeomorph.ulift : ULift.{u} Y ≃ₜ Y).isEmbedding.secondCountableTopology
  have : ConnectedSpace (ULift.{u} Y) :=
    (Homeomorph.ulift : ULift.{u} Y ≃ₜ Y).connectedSpace_iff.mpr conn
  have : IsManifold (ComplexModel k) ω (ULift.{u} Y) := up_manifold
  have := h k (ULift.{u} Y) (fun hg => ng (general_down hg)) (semiample_up hs) ⟨y⟩
  exact infinite_down.{u} y

end Cotangent.Universe
end

noncomputable section

namespace Cotangent.Quartic.Mark

open Set Filter Topology

/-!
## A holomorphic primitive on each mark of the affine quartic cone

We keep coordinate derivatives in scalar form throughout. The calculation
at the pole uses only the difference of the two fourth powers as a
denominator, so it remains valid at the zero set of their sum.
-/

private structure Jet (z v : Pair) (f : Pair → ℂ) (d : ℂ) : Prop where
  analytic : AnalyticAt ℂ f z
  value : fderiv ℂ f z v = d

namespace Jet

variable {z v : Pair} {f g : Pair → ℂ} {a b : ℂ}

private lemma fst : Jet z v (fun p => p.1) v.1 where
  analytic := analyticAt_fst
  value := by rw [show (fun p : Pair => p.1) = Prod.fst from rfl, hasFDerivAt_fst.fderiv]; rfl

private lemma snd : Jet z v (fun p => p.2) v.2 where
  analytic := analyticAt_snd
  value := by rw [show (fun p : Pair => p.2) = Prod.snd from rfl, hasFDerivAt_snd.fderiv]; rfl

private lemma constMul (hf : Jet z v f a) (c : ℂ) :
    Jet z v (fun q => c * f q) (c * a) where
  analytic := analyticAt_const.fun_mul hf.analytic
  value := by
    rw [fderiv_const_mul hf.analytic.differentiableAt, _root_.smul_apply,
      hf.value, smul_eq_mul]

private lemma add (hf : Jet z v f a) (hg : Jet z v g b) :
    Jet z v (fun q => f q + g q) (a + b) where
  analytic := hf.analytic.fun_add hg.analytic
  value := by
    rw [(hf.analytic.differentiableAt.hasFDerivAt.fun_add
      hg.analytic.differentiableAt.hasFDerivAt).fderiv, _root_.add_apply,
      hf.value, hg.value]

private lemma sub (hf : Jet z v f a) (hg : Jet z v g b) :
    Jet z v (fun q => f q - g q) (a - b) where
  analytic := hf.analytic.fun_sub hg.analytic
  value := by
    rw [(hf.analytic.differentiableAt.hasFDerivAt.fun_sub
      hg.analytic.differentiableAt.hasFDerivAt).fderiv, _root_.sub_apply,
      hf.value, hg.value]

private lemma mul (hf : Jet z v f a) (hg : Jet z v g b) :
    Jet z v (fun q => f q * g q) (a * g z + f z * b) where
  analytic := hf.analytic.fun_mul hg.analytic
  value := by
    rw [fderiv_fun_mul hf.analytic.differentiableAt hg.analytic.differentiableAt,
      _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      hf.value, hg.value, smul_eq_mul, smul_eq_mul]
    ring

private lemma pow (hf : Jet z v f a) (n : ℕ) :
    Jet z v (fun q => f q ^ n) ((n : ℂ) * f z ^ (n - 1) * a) where
  analytic := hf.analytic.fun_pow n
  value := by
    rw [(hf.analytic.differentiableAt.hasFDerivAt.pow n).fderiv,
      _root_.smul_apply, hf.value, smul_eq_mul, nsmul_eq_mul]

private lemma inv (hf : Jet z v f a) (hn : f z ≠ 0) :
    Jet z v (fun q => (f q)⁻¹) (-(f z ^ 2)⁻¹ * a) where
  analytic := hf.analytic.inv hn
  value := by
    have h := (hasDerivAt_inv hn).comp_hasFDerivAt z hf.analytic.differentiableAt.hasFDerivAt
    change fderiv ℂ ((fun t : ℂ => t⁻¹) ∘ f) z v = _
    rw [h.fderiv, _root_.smul_apply, hf.value, smul_eq_mul]

private lemma div (hf : Jet z v f a) (hg : Jet z v g b) (hn : g z ≠ 0) :
    Jet z v (fun q => f q / g q) ((a * g z - f z * b) / g z ^ 2) := by
  have he : a * (g z)⁻¹ + f z * (-(g z ^ 2)⁻¹ * b) =
      (a * g z - f z * b) / g z ^ 2 := by
    field_simp
    ring
  simp only [div_eq_mul_inv] at he ⊢
  rw [← he]
  exact hf.mul (hg.inv hn)

private lemma series (hf : Jet z v f a) (hn : ‖f z‖ < 1) :
    Jet z v (fun q => h (f q)) (deriv h (f z) * a) where
  analytic := (h_analytic hn).analyticAt.comp hf.analytic
  value := by
    have hh := (h_deriv hn).differentiableAt.hasDerivAt.comp_hasFDerivAt z
      hf.analytic.differentiableAt.hasFDerivAt
    change fderiv ℂ (h ∘ f) z v = _
    rw [hh.fderiv, _root_.smul_apply, hf.value, smul_eq_mul]

private lemma sum :
    Jet z v sum4 (4 * z.1 ^ 3 * v.1 + 4 * z.2 ^ 3 * v.2) := by
  have hs := ((fst (z := z) (v := v)).pow 4).add (snd.pow 4)
  simp only [Nat.cast_ofNat, show (4 : ℕ) - 1 = 3 by rfl] at hs
  exact hs

private lemma diff :
    Jet z v diff4 (4 * z.1 ^ 3 * v.1 - 4 * z.2 ^ 3 * v.2) := by
  have hs := ((fst (z := z) (v := v)).pow 4).sub (snd.pow 4)
  simp only [Nat.cast_ofNat, show (4 : ℕ) - 1 = 3 by rfl] at hs
  exact hs

end Jet

private lemma reduce_to_ode {z v : Pair} {a : Mark} {t d : ℂ}
    (ht : ‖t‖ < 1) (hj : Jet z v a.regular d)
    (he : 2 * sum4 z * d + a.regular z *
        (4 * z.1 ^ 3 * v.1 + 4 * z.2 ^ 3 * v.2) =
      2 * scale * area z v * (4 * t * (1 - t) * deriv h t + (1 - 2 * t) * h t)) :
    2 * sum4 z * fderiv ℂ a.regular z v + a.regular z * fderiv ℂ sum4 z v =
      2 * scale * area z v := by
  rw [hj.value, (Jet.sum (z := z) (v := v)).value, he, h_ode ht, mul_one]

private lemma square_lt {w : ℂ} (hw : ‖w‖ < 1) : ‖w ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg w) hw (by decide)

private lemma jet_regular (a : Mark) {z : Pair} (hz : z ∈ a.good) (v : Pair) :
    ∃ d : ℂ, Jet z v a.regular d := by
  cases a with
  | left =>
    exact ⟨_, (((Jet.fst.constMul scale).mul Jet.snd).div Jet.sum hz.1).mul
      (((Jet.fst.pow 4).div Jet.sum hz.1).series hz.2)⟩
  | right =>
    exact ⟨_, (((Jet.fst.constMul (-scale)).mul Jet.snd).div Jet.sum hz.1).mul
      (((Jet.snd.pow 4).div Jet.sum hz.1).series hz.2)⟩
  | pole =>
    exact ⟨_, (((Jet.fst.constMul scale).mul Jet.snd).div Jet.diff hz.1).mul
      (((Jet.sum.div Jet.diff hz.1).pow 2).series (square_lt hz.2))⟩

theorem regular_analytic (a : Mark) {z : Pair} (hz : z ∈ a.good) :
    AnalyticAt ℂ a.regular z := by
  obtain ⟨_, hj⟩ := jet_regular a hz 0
  exact hj.analytic

/-- At the pole only the difference of the fourth powers is inverted.
No condition on their sum is needed. -/
theorem regular_deriv (a : Mark) {z : Pair} (hz : z ∈ a.good) (v : Pair) :
    2 * sum4 z * fderiv ℂ a.regular z v + a.regular z * fderiv ℂ sum4 z v =
      2 * scale * area z v := by
  cases a with
  | left =>
    have hn : sum4 z ≠ 0 := hz.1
    have ht : ‖z.1 ^ 4 / sum4 z‖ < 1 := hz.2
    have hj := ((((Jet.fst (z := z) (v := v)).constMul scale).mul Jet.snd).div Jet.sum hn).mul
      (((Jet.fst.pow 4).div Jet.sum hn).series ht)
    apply reduce_to_ode ht hj
    simp only [regular, Nat.cast_ofNat, show (4 : ℕ) - 1 = 3 by rfl]
    field_simp
    unfold area sum4
    ring
  | right =>
    have hn : sum4 z ≠ 0 := hz.1
    have ht : ‖z.2 ^ 4 / sum4 z‖ < 1 := hz.2
    have hj := ((((Jet.fst (z := z) (v := v)).constMul (-scale)).mul Jet.snd).div Jet.sum hn).mul
      (((Jet.snd.pow 4).div Jet.sum hn).series ht)
    apply reduce_to_ode ht hj
    simp only [regular, Nat.cast_ofNat, show (4 : ℕ) - 1 = 3 by rfl]
    field_simp
    unfold area sum4
    ring
  | pole =>
    have hn : diff4 z ≠ 0 := hz.1
    have ht : ‖(sum4 z / diff4 z) ^ 2‖ < 1 := square_lt hz.2
    have hj := ((((Jet.fst (z := z) (v := v)).constMul scale).mul Jet.snd).div Jet.diff hn).mul
      (((Jet.sum.div Jet.diff hn).pow 2).series ht)
    apply reduce_to_ode ht hj
    simp only [regular, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    field_simp
    unfold area sum4 diff4
    ring

end Cotangent.Quartic.Mark

end

noncomputable section

open Set Filter Function
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

namespace Cotangent.Quartic.Gauge

open Mark

theorem co_eval (g : Gauge) (f : D → Quad) (x v : D) :
    ∑ i, g.co f x i * v i = g.form (f x) (fderiv ℂ f x v) := by
  have e : v 0 • basisVec 0 + v 1 • basisVec 1 = v := by
    funext j
    fin_cases j <;> simp [basisVec]
  have d := congrArg (fderiv ℂ f x) e
  rw [map_add, map_smul, map_smul] at d
  rw [← d]
  cases g <;> simp [Fin.sum_univ_two, co, form, area] <;> ring

theorem area_radial (c d : ℂ) (z v : Pair) :
    area (c • z) (c • v + d • z) = c^2 * area z v := by
  simp [area]; ring

theorem form_congr (g : Gauge) {f h : D → Quad} {x : D} {c : D → ℂ}
    (hf : AnalyticAt ℂ f x) (hc : AnalyticAt ℂ c x) (hn : c x ≠ 0)
    (he : ∀ᶠ z in 𝓝 x, h z = c z • f z) (v : D) :
    g.form (h x) (fderiv ℂ h x v) = g.form (f x) (fderiv ℂ f x v) := by
  have he' : h =ᶠ[𝓝 x] fun z => c z • f z := he
  have hd : fderiv ℂ h x v =
      c x • fderiv ℂ f x v + fderiv ℂ c x v • f x := by
    rw [he'.fderiv_eq (𝕜 := ℂ)]
    exact DFunLike.congr_fun (fderiv_fun_smul hc.differentiableAt hf.differentiableAt) v
  rw [hd,he.self_of_nhds]
  cases g with
  | pos a =>
    change scale * a.regular (c x • (f x).1) *
      area (c x • (f x).2) (c x • (fderiv ℂ f x v).2 + fderiv ℂ c x v • (f x).2) = _
    rw [a.regular_smul hn, area_radial, form]
    field_simp
  | neg b =>
    change -scale * b.regular (c x • (f x).2) *
      area (c x • (f x).1) (c x • (fderiv ℂ f x v).1 + fderiv ℂ c x v • (f x).1) = _
    rw [b.regular_smul hn, area_radial, form]
    field_simp

theorem co_diff (g : Gauge) {f : D → Quad} {x : D} (hf : AnalyticAt ℂ f x)
    (hg : f x ∈ g.valid) (i : Fin 2) :
    DifferentiableAt ℂ (fun z => g.co f z i) x := by
  have d := hf.differentiableAt
  have e : DifferentiableAt ℂ (fun z => fderiv ℂ f z (basisVec i)) x :=
    hf.fderiv.differentiableAt.clm_apply (differentiableAt_const _)
  cases g with
  | pos a =>
    have u := (a.regular_analytic (z := (f x).1) hg).differentiableAt.comp x d.fst
    exact ((differentiableAt_const scale).mul u).mul
      ((d.snd.snd.mul e.snd.fst).sub (d.snd.fst.mul e.snd.snd))
  | neg b =>
    have u := (b.regular_analytic (z := (f x).2) hg).differentiableAt.comp x d.snd
    exact ((differentiableAt_const (-scale)).mul u).mul
      ((d.fst.snd.mul e.fst.fst).sub (d.fst.fst.mul e.fst.snd))

theorem cross_analytic (a b : Mark) {z : Quad} (ha : z ∈ (pos a).valid)
    (hb : z ∈ (neg b).valid) : AnalyticAt ℂ (cross a b) z := by
  have ds : AnalyticAt ℂ sum4 z.1 := (analyticAt_fst.pow 4).add (analyticAt_snd.pow 4)
  have dA := (a.regular_analytic (z := z.1) ha).comp (analyticAt_fst (p := z))
  have dB := (b.regular_analytic (z := z.2) hb).comp (analyticAt_snd (p := z))
  exact ((ds.comp analyticAt_fst).mul dA).mul dB

theorem cross_deriv (a b : Mark) {f : D → Quad} {x : D} (hf : AnalyticAt ℂ f x)
    (hon : ∀ᶠ z in 𝓝 x, onSurface (f z)) (ha : f x ∈ (pos a).valid)
    (hb : f x ∈ (neg b).valid) (v : D) :
    fderiv ℂ (cross a b ∘ f) x v =
      (pos a).form (f x) (fderiv ℂ f x v) - (neg b).form (f x) (fderiv ℂ f x v) := by
  have ds (z : Pair) : DifferentiableAt ℂ sum4 z := by unfold sum4; fun_prop
  have dP := hf.differentiableAt.hasFDerivAt.fst
  have dQ := hf.differentiableAt.hasFDerivAt.snd
  have dS := (ds (f x).1).hasFDerivAt.comp x dP
  have dT := (ds (f x).2).hasFDerivAt.comp x dQ
  have dA := (a.regular_analytic (z := (f x).1) ha).differentiableAt.hasFDerivAt.comp x dP
  have dB := (b.regular_analytic (z := (f x).2) hb).differentiableAt.hasFDerivAt.comp x dQ
  have e : sum4 (f x).1 = sum4 (f x).2 := hon.self_of_nhds
  have d : fderiv ℂ sum4 (f x).1 (fderiv ℂ f x v).1 =
      fderiv ℂ sum4 (f x).2 (fderiv ℂ f x v).2 :=
    DFunLike.congr_fun (dS.unique (dT.congr_of_eventuallyEq hon)) v
  have A := a.regular_deriv (z := (f x).1) ha (fderiv ℂ f x v).1
  have B := b.regular_deriv (z := (f x).2) hb (fderiv ℂ f x v).2
  rw [← d, ← e] at B
  have prod := DFunLike.congr_fun ((dS.mul dA).mul dB).fderiv v
  change fderiv ℂ (cross a b ∘ f) x v = _ at prod
  rw [prod,form,form]
  have ff (q : Quad) : ContinuousLinearMap.fst ℂ Pair Pair q = q.1 := rfl
  have fs (q : Quad) : ContinuousLinearMap.snd ℂ Pair Pair q = q.2 := rfl
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ff, fs,
    smul_eq_mul, Function.comp_apply, Pi.mul_apply]
  linear_combination (b.regular (f x).2 / 2) * A + (a.regular (f x).1 / 2) * B

end Cotangent.Quartic.Gauge
end

noncomputable section

open Set Filter Function
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

namespace Cotangent.Quartic.Gauge

open Mark

/-- A local scalar lift on the parameter space. The derivative identity is
required along every analytic germ lying in the quartic hypersurface. -/
def Potential (g : Gauge → Gauge → Quad → Gaussian.E) (i j : Gauge) (z : Quad) : Prop :=
  ∃ L : Quad → ℂ, AnalyticAt ℂ L z ∧
    (∀ᶠ y in 𝓝 z, onSurface y → Gaussian.p.q (L y) = g i j y) ∧
    ∀ {f : D → Quad} {x : D}, AnalyticAt ℂ f x → f x = z →
      (∀ᶠ w in 𝓝 x, onSurface (f w)) → ∀ v : D,
      fderiv ℂ (L ∘ f) x v =
        i.form (f x) (fderiv ℂ f x v) - j.form (f x) (fderiv ℂ f x v)

structure MixedData (g : Gauge → Gauge → Quad → Gaussian.E) : Prop where
  same : ∀ (i : Gauge) z, onSurface z → z ∈ i.valid → g i i z = 0
  cocycle : ∀ (i j k : Gauge) z, onSurface z → z ∈ i.valid → z ∈ j.valid → z ∈ k.valid →
    g i j z + g j k z = g i k z
  mixed : ∀ (a b : Mark) z, onSurface z → z ∈ (pos a).valid → z ∈ (neg b).valid →
    g (pos a) (neg b) z = Gaussian.p.q (cross a b z)

namespace MixedData
variable {g : Gauge → Gauge → Quad → Gaussian.E}
    {i j k : Gauge} {z : Quad}

theorem diagonal (m : MixedData g) (hi : z ∈ i.valid) : Potential g i i z := by
  refine ⟨fun _ => 0, analyticAt_const, ?_, ?_⟩
  · filter_upwards [i.open_valid.mem_nhds hi] with y hy hs
    rw [m.same i y hs hy, map_zero]
  · intro f x _ _ _ v
    change fderiv ℂ (fun _ : D => (0:ℂ)) x v = _
    simp

theorem positive_negative (m : MixedData g) {a b : Mark}
    (hi : z ∈ (pos a).valid) (hj : z ∈ (neg b).valid) :
    Potential g (pos a) (neg b) z := by
  refine ⟨cross a b, cross_analytic a b hi hj, ?_, ?_⟩
  · filter_upwards [(pos a).open_valid.mem_nhds hi,(neg b).open_valid.mem_nhds hj]
      with y h h' hs using (m.mixed a b y hs h h').symm
  · intro f x hf eq hs v
    exact cross_deriv a b hf hs (eq.symm ▸ hi) (eq.symm ▸ hj) v

theorem reverse (m : MixedData g) (hi : z ∈ i.valid) (hj : z ∈ j.valid)
    (h : Potential g i j z) : Potential g j i z := by
  obtain ⟨L,hL,he,hd⟩ := h
  refine ⟨fun y => -L y, hL.neg, ?_, ?_⟩
  · filter_upwards [he,i.open_valid.mem_nhds hi,j.open_valid.mem_nhds hj] with y hy yi yj hs
    have e := m.cocycle i j i y hs yi yj yi
    rw [m.same i y hs yi] at e
    rw [map_neg, hy hs, ← eq_neg_of_add_eq_zero_right e]
  · intro f x hf eq hs v
    change fderiv ℂ (-(L ∘ f)) x v = _
    rw [fderiv_neg, neg_apply, hd hf eq hs]
    abel

theorem chain (m : MixedData g) (hi : z ∈ i.valid) (hj : z ∈ j.valid) (hk : z ∈ k.valid)
    (h : Potential g i j z) (h' : Potential g j k z) : Potential g i k z := by
  obtain ⟨L,hL,he,hd⟩ := h
  obtain ⟨M,hM,he',hd'⟩ := h'
  refine ⟨fun y => L y + M y, hL.add hM, ?_, ?_⟩
  · filter_upwards [he,he',i.open_valid.mem_nhds hi,j.open_valid.mem_nhds hj,k.open_valid.mem_nhds hk]
      with y hy hy' yi yj yk hs
    rw [map_add, hy hs, hy' hs, m.cocycle i j k y hs yi yj yk]
  · intro f x hf eq hs v
    have A : AnalyticAt ℂ (L ∘ f) x := (show AnalyticAt ℂ L (f x) by rw [eq]; exact hL).comp hf
    have B : AnalyticAt ℂ (M ∘ f) x := (show AnalyticAt ℂ M (f x) by rw [eq]; exact hM).comp hf
    change fderiv ℂ ((L ∘ f) + (M ∘ f)) x v = _
    rw [fderiv_add A.differentiableAt B.differentiableAt, add_apply, hd hf eq hs, hd' hf eq hs]
    abel

/-- If the common quartic value is nonzero, a chart of the opposite
sign joins two charts of the same sign. At a zero there is at most
one valid chart of each sign. -/
theorem potentials (m : MixedData g) (hs : onSurface z) (hi : z ∈ i.valid) (hj : z ∈ j.valid) :
    Potential g i j z := by
  change sum4 z.1 = sum4 z.2 at hs
  cases i with
  | pos a =>
    cases j with
    | neg b => exact m.positive_negative hi hj
    | pos b =>
      by_cases h : sum4 z.1 = 0
      · have va := Mark.pole_of_zero (a := a) h hi
        have vb := Mark.pole_of_zero (a := b) h hj
        subst a
        subst b
        exact m.diagonal hi
      obtain ⟨c,hc⟩ := Mark.exists_good (z := z.2) (by rwa [← hs])
      have h' : z ∈ (neg c).valid := hc
      exact m.chain hi h' hj (m.positive_negative hi h') (m.reverse hj h' (m.positive_negative hj h'))
  | neg a =>
    cases j with
    | pos b => exact m.reverse hj hi (m.positive_negative hj hi)
    | neg b =>
      by_cases h : sum4 z.2 = 0
      · have va := Mark.pole_of_zero (a := a) h hi
        have vb := Mark.pole_of_zero (a := b) h hj
        subst a
        subst b
        exact m.diagonal hi
      obtain ⟨c,hc⟩ := Mark.exists_good (z := z.1) (by rwa [hs])
      have h' : z ∈ (pos c).valid := hc
      exact m.chain hi h' hj (m.reverse h' hi (m.positive_negative h' hi)) (m.positive_negative h' hj)

end MixedData

theorem law_of_mixed {g : Gauge → Gauge → Quad → Gaussian.E}
    (same : ∀ (i : Gauge) z, onSurface z → z ∈ i.valid → g i i z = 0)
    (cocycle : ∀ (i j k : Gauge) z, onSurface z → z ∈ i.valid → z ∈ j.valid → z ∈ k.valid →
      g i j z + g j k z = g i k z)
    (smul : ∀ (i j : Gauge) z, onSurface z → z ∈ i.valid → z ∈ j.valid →
      ∀ c : ℂ, c ≠ 0 → g i j (c • z) = g i j z)
    (mixed : ∀ (a b : Mark) z, onSurface z → z ∈ (pos a).valid → z ∈ (neg b).valid →
      g (pos a) (neg b) z = Gaussian.p.q (cross a b z)) : Law g := by
  let m : MixedData g := ⟨same,cocycle,mixed⟩
  refine ⟨same,cocycle,?_,smul,?_⟩
  · rintro i j z ⟨hs,hi,hj⟩
    obtain ⟨L,hL,he,_⟩ := m.potentials hs hi hj
    have hc : ContinuousAt (fun y => Gaussian.p.q (L y)) z :=
      Gaussian.p.cov.continuous.continuousAt.comp (f := L) hL.continuousAt
    apply hc.continuousWithinAt.congr_of_eventuallyEq _ (he.self_of_nhds hs).symm
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds he] with y hm hy
    exact (hy hm.1).symm
  · intro i j f x hf hs hi hj
    obtain ⟨L,hL,he,hd⟩ := m.potentials hs.self_of_nhds hi hj
    refine ⟨L ∘ f,(hL.comp hf).contDiffAt,?_,hd hf rfl hs⟩
    filter_upwards [hf.continuousAt.eventually he,hs] with y hy hy' using hy hy'

end Cotangent.Quartic.Gauge

end

/-!
# Descending the quartic cocycle and its holomorphic connection

The adapted charts can be shrunk to keep one gauge valid throughout.
Evaluating a transition on a homogeneous representative is independent
of its normalization. For the connection, the differential of a local
change of normalization contributes only a radial vector.
-/

noncomputable section

namespace Cotangent.Fermat.Parameters

open Set Filter Topology Quartic
open OMA.S_arxiv_2406_04139
open scoped Manifold ContDiff

variable {p : Parameters} {ε ζ : ℂ}

namespace ChartFamily

variable (A : p.ChartFamily ε)

def Valid (ζ : ℂ) (idx : p.Surface ε → Gauge) : Prop :=
  ∀ a w, w ∈ (A a).chart.target → (A a).quartic ζ w ∈ (idx a).valid

end ChartFamily

theorem Smooth.choose_valid (hs : p.Smooth ε) (hn : p.NoBasePoint ε)
    (ζ : ℂ) (hζ : ζ ^ 4 = -1) :
    ∃ (A : p.ChartFamily ε) (idx : p.Surface ε → Gauge), A.Valid ζ idx := by
  apply hs.choose_charts hn ζ hζ (fun i : Gauge => fun q => q ∈ i.valid)
  intro q hq he
  obtain ⟨i, hi⟩ := Gauge.exists_valid he hq
  exact ⟨i, i.open_valid.mem_nhds hi⟩

namespace ChartFamily

variable (A : p.ChartFamily ε) {idx : p.Surface ε → Gauge}
variable {g : Gauge → Gauge → Quad → Gaussian.E}

lemma valid_project (hA : A.Valid ζ idx) (a : p.Surface ε) (z : p.fiber ε)
    (ha : p.project ε z ∈ (A a).chart.source) :
    p.quartic ε ζ z.val ∈ (idx a).valid := by
  have hn := p.project_patch.mp ((A a).patch_mem _ ha)
  have he := hA a _ ((A a).chart.map_source ha)
  rwa [(A a).quartic_project ζ z ha, (idx a).valid_smul (pow_ne_zero 3 (inv_ne_zero hn))] at he

lemma valid_overlap (hA : A.Valid ζ idx) {a d y : p.Surface ε}
    (ha : y ∈ (A a).chart.source) (hd : y ∈ (A d).chart.source) :
    (A a).quartic ζ ((A a).chart y) ∈ (idx d).valid := by
  obtain ⟨z, rfl⟩ := p.project_surjective ε y
  have hn := p.project_patch.mp ((A a).patch_mem _ ha)
  rw [(A a).quartic_project ζ z ha, (idx d).valid_smul (pow_ne_zero 3 (inv_ne_zero hn))]
  exact A.valid_project hA d z hd

def gaugeChange (ζ : ℂ) (idx : p.Surface ε → Gauge)
    (g : Gauge → Gauge → Quad → Gaussian.E) (a d y : p.Surface ε) : Gaussian.E :=
  g (idx a) (idx d) ((A a).quartic ζ ((A a).chart y))

lemma gaugeChange_project (hA : A.Valid ζ idx) (hζ : ζ ^ 4 = -1) (hg : Gauge.Law g)
    (a d : p.Surface ε) (z : p.fiber ε)
    (ha : p.project ε z ∈ (A a).chart.source) (hd : p.project ε z ∈ (A d).chart.source) :
    A.gaugeChange ζ idx g a d (p.project ε z) = g (idx a) (idx d) (p.quartic ε ζ z.val) := by
  have hn := p.project_patch.mp ((A a).patch_mem _ ha)
  rw [gaugeChange, (A a).quartic_project ζ z ha]
  exact hg.smul _ _ _ (quartic_equation ζ hζ z.property)
    (A.valid_project hA a z ha) (A.valid_project hA d z hd) _ (pow_ne_zero 3 (inv_ne_zero hn))

def cocycle (hA : A.Valid ζ idx) (hζ : ζ ^ 4 = -1) (hg : Gauge.Law g) :
    letI := A.charting
    Cocycle (p.Surface ε) Gaussian.E := by
  letI := A.charting
  refine { g := A.gaugeChange ζ idx g, same := ?_, cont := ?_, cocycle := ?_ }
  · intro a y ha
    have hm := (A a).chart.map_source ha
    exact hg.same _ _ ((A a).quartic_equation ζ hζ hm) (hA a _ hm)
  · intro a d
    have hc : ContinuousOn ((A a).quartic ζ ∘ (A a).chart) (A a).chart.source :=
      ((A a).quartic_analytic ζ).continuousOn.comp (A a).chart.continuousOn
        (fun _ hy => (A a).chart.map_source hy)
    exact (hg.cont (idx a) (idx d)).comp (hc.mono inter_subset_left) fun _ hy =>
      ⟨(A a).quartic_equation ζ hζ ((A a).chart.map_source hy.1),
        hA a _ ((A a).chart.map_source hy.1), A.valid_overlap hA hy.1 hy.2⟩
  · intro a d k y ha hd hk
    obtain ⟨z, rfl⟩ := p.project_surjective ε y
    rw [A.gaugeChange_project hA hζ hg a d z ha hd, A.gaugeChange_project hA hζ hg d k z hd hk,
      A.gaugeChange_project hA hζ hg a k z ha hk]
    exact hg.cocycle _ _ _ _ (quartic_equation ζ hζ z.property)
      (A.valid_project hA a z ha) (A.valid_project hA d z hd) (A.valid_project hA k z hk)

theorem cocycle_project (hA : A.Valid ζ idx) (hζ : ζ ^ 4 = -1) (hg : Gauge.Law g)
    (a d : p.Surface ε) (z : p.fiber ε)
    (ha : p.project ε z ∈ (A a).chart.source) (hd : p.project ε z ∈ (A d).chart.source) :
    letI := A.charting
    (A.cocycle hA hζ hg).g a d (p.project ε z) = g (idx a) (idx d) (p.quartic ε ζ z.val) :=
  A.gaugeChange_project hA hζ hg a d z ha hd

def alpha (ζ : ℂ) (idx : p.Surface ε → Gauge) (a : p.Surface ε) : E → Fin 2 → ℂ :=
  (idx a).co ((A a).quartic ζ)

lemma form_transition (ζ : ℂ) (i : Gauge) {a d y : p.Surface ε}
    (ha : y ∈ (A a).chart.source) (hd : y ∈ (A d).chart.source) (v : E) :
    letI := A.charting
    i.form ((A d).quartic ζ ((A d).chart y))
        (fderiv ℂ ((A d).quartic ζ) ((A d).chart y) (transitionDerivative (n := 2) a d y v)) =
      i.form ((A a).quartic ζ ((A a).chart y))
        (fderiv ℂ ((A a).quartic ζ) ((A a).chart y) v) := by
  let _ := A.charting
  let f := (A a).quartic ζ
  let u := (A d).chart ∘ (A a).chart.symm
  let w := (A a).chart y
  have hw : w ∈ (A a).chart.target := (A a).chart.map_source ha
  have hy : (A a).chart.symm w = y := (A a).chart.left_inv ha
  have hu : u w = (A d).chart y := congrArg (A d).chart hy
  have hy' : (A a).chart.symm w ∈ (A d).chart.source := by rwa [hy]
  obtain ⟨c, hc, hn, he⟩ := (A a).quartic_germ (A d) ζ hw hy'
  have hf : AnalyticAt ℂ f w := (A a).quartic_analytic ζ w hw
  have ht : AnalyticAt ℂ u w := (A a).transition_analytic (A d) hw hy'
  have hk : AnalyticAt ℂ ((A d).quartic ζ) (u w) := by
    rw [hu]
    exact (A d).quartic_analytic ζ _ ((A d).chart.map_source hd)
  have he' := i.form_congr (h := (A d).quartic ζ ∘ u) hf hc hn he v
  rw [fderiv_comp _ hk.differentiableAt ht.differentiableAt,
      ContinuousLinearMap.comp_apply, Function.comp_apply, hu] at he'
  exact he'

theorem compatible (hA : A.Valid ζ idx) (hζ : ζ ^ 4 = -1) (hg : Gauge.Law g) :
    letI := A.charting
    (A.cocycle hA hζ hg).Compatible Gaussian.p (A.alpha ζ idx) := by
  let _ := A.charting
  constructor
  · intro a i w hw
    exact ((idx a).co_diff ((A a).quartic_analytic ζ w hw) (hA a w hw) i).differentiableWithinAt
  intro a d y ha hd
  change y ∈ (A a).chart.source at ha
  change y ∈ (A d).chart.source at hd
  have hw := (A a).chart.map_source ha
  have hn := (A a).chart.open_target.mem_nhds hw
  have he : ∀ᶠ u in 𝓝 ((A a).chart y), onSurface ((A a).quartic ζ u) := by
    filter_upwards [hn] with u hu
    exact (A a).quartic_equation ζ hζ hu
  obtain ⟨L, hL, hq, hdiff⟩ := hg.germ (idx a) (idx d) _ _
    ((A a).quartic_analytic ζ _ hw) he (hA a _ hw) (A.valid_overlap hA ha hd)
  refine ⟨L, hL, ?_, ?_⟩
  · change ∀ᶠ u in 𝓝 ((A a).chart y),
      Gaussian.p.q (L u) = g (idx a) (idx d)
        ((A a).quartic ζ ((A a).chart ((A a).chart.symm u)))
    filter_upwards [hq, hn] with u hu hu'
    rwa [(A a).chart.right_inv hu']
  · intro v
    change fderiv ℂ L ((A a).chart y) v =
      (∑ i, (idx a).co ((A a).quartic ζ) ((A a).chart y) i * v i) -
      (∑ i, (idx d).co ((A d).quartic ζ) ((A d).chart y) i *
        transitionDerivative (n := 2) a d y v i)
    rw [Gauge.co_eval, Gauge.co_eval, A.form_transition ζ (idx d) ha hd]
    exact hdiff v

end ChartFamily

end Cotangent.Fermat.Parameters

end

noncomputable section

namespace Cotangent

open Set Filter
open scoped Topology Manifold unitInterval
open OMA.S_arxiv_2406_04139

universe v w

variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Cocycle

variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
variable (b : Cocycle Y E)
variable {D : Type*}

/-- Glue the local fiber coordinates of a lift of a map into the base. -/
def liftLocal (γ : D → Y) (loc : Y → D → E) (t : D) : b.Total :=
  b.point (γ t) (loc (γ t) t)

variable {γ : D → Y} {loc : Y → D → E}

lemma coord_liftLocal
    (hloc : ∀ i j t, γ t ∈ (chartAt (Coordinates 2) i).source →
      γ t ∈ (chartAt (Coordinates 2) j).source → loc i t + b.g i j (γ t) = loc j t)
    (i : Y) (t : D) (ht : γ t ∈ (chartAt (Coordinates 2) i).source) :
    b.coord i (b.liftLocal γ loc t) = loc i t :=
  hloc (γ t) i t (mem_chart_source _ _) ht

lemma continuous_liftLocal [TopologicalSpace D] (hγ : Continuous γ)
    (hcont : ∀ i, ContinuousOn (loc i) (γ ⁻¹' (chartAt (Coordinates 2) i).source))
    (hloc : ∀ i j t, γ t ∈ (chartAt (Coordinates 2) i).source →
      γ t ∈ (chartAt (Coordinates 2) j).source → loc i t + b.g i j (γ t) = loc j t) :
    Continuous (b.liftLocal γ loc) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let i := γ t
  let e := (b.bundle.localTriv i).toOpenPartialHomeomorph
  have ht : γ t ∈ (chartAt (Coordinates 2) i).source := mem_chart_source _ _
  have ho : γ ⁻¹' (chartAt (Coordinates 2) i).source ∈ 𝓝 t :=
    hγ.continuousAt.preimage_mem_nhds ((chartAt _ i).open_source.mem_nhds ht)
  let g := fun s => (γ s, loc i s)
  have hc : ContinuousAt g t := hγ.continuousAt.prodMk ((hcont i).continuousAt ho)
  have hg : g t ∈ e.target := ⟨ht, trivial⟩
  apply ((e.continuousAt_symm hg).comp (f := g) hc).congr_of_eventuallyEq
  filter_upwards [ho] with u hu
  have hu' : b.liftLocal γ loc u ∈ e.source := hu
  have he : g u = e (b.liftLocal γ loc u) :=
    Prod.ext rfl (b.coord_liftLocal hloc i u hu).symm
  rw [Function.comp_apply, he, e.left_inv hu']

lemma act_twice (x : b.Total) (u v : E) :
    b.act (b.act x u) v = b.act x (u + v) := by
  rw [act, base_act, value_act, add_assoc]
  rfl

end Cocycle

namespace Gaussian

/-- Subtract a linear term in the horizontal coordinate to normalize the
edge translation. A constant translation puts the lift at any chosen point
of the fiber over the common corner. -/
theorem jump_correct (b : Cocycle Y E) {S : I × I → b.Total}
    {B : I × I → ℂ} {m n : ℂ} (hS : Continuous S) (hB : Continuous B)
    (hn : ∀ s, B (s,1) - B (s,0) = n)
    (hv : ∀ s, S (s,1) = S (s,0))
    (hh : ∀ t, S (1,t) = b.act (S (0,t)) (p.q (m * B (0,t))))
    (x : b.Total) (hx : b.base x = b.base (S (0,0))) : Jump b x (m*n) := by
  let d := b.delta x (S (0,0))
  let v : I × I → E := fun z => d - p.q ((z.1.val : ℂ) * (m * B (0,0)))
  let L : I → ℂ := fun t => m * B (0,t) - m * B (0,0)
  have cv : Continuous v :=
    continuous_const.sub (p.cov.continuous.comp
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        continuous_const))
  have cL : Continuous L :=
    (continuous_const.mul (hB.comp (continuous_const.prodMk continuous_id))).sub
      continuous_const
  refine ⟨fun z => b.act (S z) (v z), L, ?_,
    b.act_continuous.comp (hS.prodMk cv), cL, sub_self _, ?_, ?_, ?_⟩
  · have h : v (0,0) = d := by simp [v]
    dsimp only
    rw [h]
    exact b.act_delta hx
  · exact (mul_sub m _ _).symm.trans (congrArg (m * ·) (hn 0))
  · intro s
    dsimp only
    rw [hv]
  · intro t
    dsimp only
    rw [hh, b.act_twice, b.act_twice]
    apply congrArg (b.act (S (0,t)))
    simp only [v, L, show (1:I).val = 1 from rfl, show (0:I).val = 0 from rfl, Complex.ofReal_one,
      Complex.ofReal_zero, one_mul, zero_mul, map_zero, sub_zero, map_sub]
    abel

end Gaussian

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

open Quartic Quartic.Gauge

namespace Quartic.Gauge

theorem transition_law : Law transition :=
  law_of_mixed (fun i z _ _ => trans_same i z) (fun i j k z _ _ _ _ => trans_cocycle i j k z)
    (fun i j z _ _ _ _ hc => trans_smul i j z hc) mixed

lemma cont_theta {X : Type*} [TopologicalSpace X] (g : Gauge) {z : X → Quad}
    {r A B : X → ℂ} (hz : Continuous z) (hr : Continuous r) (ha : Continuous A) (hb : Continuous B)
    {t : X} (ht : z t ∈ g.valid) :
    ContinuousAt (fun s => g.theta (z s) (r s) (A s) (B s)) t := by
  cases g with
  | pos a =>
    have h := (a.regular_analytic (z := (z t).1) ht).continuousAt.comp
      (f := fun s => (z s).1) hz.fst.continuousAt
    exact (ha.continuousAt.sub ((hr.pow 2).continuousAt.mul h)).mul hb.continuousAt
  | neg b =>
    have h := (b.regular_analytic (z := (z t).2) ht).continuousAt.comp
      (f := fun s => (z s).2) hz.snd.continuousAt
    exact ha.continuousAt.mul ((hr.pow 2).continuousAt.mul h)

end Quartic.Gauge

namespace Fermat.Period.Square

variable {p : Parameters} {ε ζ m n : ℂ} (s : Square p ε ζ Mark.ell m n)

def coordinates (t : Box) : Quad := p.quartic ε ζ (s.f t).val
def base (t : Box) : p.Surface ε := p.project ε (s.f t)
def loc (i : Gauge) (t : Box) : Gaussian.E :=
  Gaussian.p.q (i.theta (s.coordinates t) (s.r t) (s.A t) (s.B t))

lemma cbase : Continuous s.base := (p.project_continuous ε).comp s.cf

lemma ccoordinates : Continuous s.coordinates :=
  (continuous_iff_continuousAt.mpr (fun z => (p.quartic_analytic ε ζ z).continuousAt)).comp
    (continuous_subtype_val.comp s.cf)

lemma is_log (t : Box) : Logs (s.coordinates t) (s.r t) (s.A t) (s.B t) :=
  ⟨s.rn t, s.rxy t, s.ruv t, s.qA t, s.qB t⟩

lemma cloc {i : Gauge} {t : Box} (ht : s.coordinates t ∈ i.valid) :
    ContinuousAt (s.loc i) t :=
  Gaussian.p.cov.continuous.continuousAt.comp
    (f := fun u => i.theta (s.coordinates u) (s.r u) (s.A u) (s.B u))
    (i.cont_theta s.ccoordinates s.cr s.cA s.cB ht)

include s in
lemma qm : Gaussian.p.q m = 0 := by
  rw [← s.A₁ 0, map_sub, s.qA, s.qA, s.f₁, s.r₁, sub_self]

include s in
lemma qn : Gaussian.p.q n = 0 := by
  rw [← s.B₂ 0, map_sub, s.qB, s.qB, s.f₂, s.r₂, sub_self]

lemma seam_v (i : Gauge) (t : Edge) (ht : s.coordinates (t,0) ∈ i.valid) :
    s.loc i (t,1) = s.loc i (t,0) := by
  have he : s.coordinates (t,1) = s.coordinates (t,0) := by unfold coordinates; rw [s.f₂]
  rw [loc, loc, s.A₂, he, s.r₂, sub_eq_iff_eq_add'.mp (s.B₂ t)]
  exact (s.is_log (t,0)).theta_v ht s.qn

lemma seam_h (i : Gauge) (t : Edge) (ht : s.coordinates (0,t) ∈ i.valid) :
    s.loc i (1,t) = s.loc i (0,t) + Gaussian.p.q (m*s.B (0,t)) := by
  have he : s.coordinates (1,t) = s.coordinates (0,t) := by unfold coordinates; rw [s.f₁]
  rw [loc, loc, s.B₁, he, s.r₁, sub_eq_iff_eq_add'.mp (s.A₁ t)]
  exact (s.is_log (0,t)).theta_h ht s.qm

end Fermat.Period.Square

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

open Quartic Quartic.Gauge

namespace Fermat.Period.Square

variable {p : Parameters} {ε ζ m n : ℂ} (s : Square p ε ζ Mark.ell m n)
variable {C : p.ChartFamily ε} {idx : p.Surface ε → Gauge}

/-- A torus in the base with the specified logarithmic jumps gives a
relation on loops in the elliptic fiber. -/
theorem jump (hC : C.Valid ζ idx) (hζ : ζ^4 = -1) :
    let _ := C.charting
    let b := C.cocycle hC hζ transition_law
    ∀ x : b.Total, b.base x = s.base (0,0) → Gaussian.Jump b x (m*n) := by
  intro inst b x hx
  let L := fun i : p.Surface ε => s.loc (idx i)
  have hc (i : p.Surface ε) (t : Box)
      (ht : s.base t ∈ (chartAt (Coordinates 2) i).source) :
      s.coordinates t ∈ (idx i).valid := C.valid_project hC i (s.f t) ht
  have hL (i : p.Surface ε) :
      ContinuousOn (L i) (s.base ⁻¹' (chartAt (Coordinates 2) i).source) :=
    fun t ht => (s.cloc (hc i t ht)).continuousWithinAt
  have he (i j : p.Surface ε) (t : Box)
      (hi : s.base t ∈ (chartAt (Coordinates 2) i).source)
      (hj : s.base t ∈ (chartAt (Coordinates 2) j).source) :
      L i t + b.g i j (s.base t) = L j t := by
    change L i t + (C.cocycle hC hζ transition_law).g i j (p.project ε (s.f t)) = L j t
    rw [C.cocycle_project hC hζ transition_law i j (s.f t) hi hj]
    exact (s.is_log t).transition (hc i t hi) (hc j t hj)
  have h₀ (t : Box) : s.coordinates t ∈ (idx (s.base t)).valid :=
    hc _ t (mem_chart_source _ _)
  let S := b.liftLocal s.base L
  have hS : Continuous S := b.continuous_liftLocal s.cbase hL he
  refine Gaussian.jump_correct b hS s.cB s.B₂ ?_ ?_ x hx
  · intro t
    have hh : s.base (t,1) = s.base (t,0) := by unfold base; rw [s.f₂]
    change b.point (s.base (t,1)) (s.loc (idx (s.base (t,1))) (t,1)) =
      b.point (s.base (t,0)) (s.loc (idx (s.base (t,0))) (t,0))
    rw [hh, s.seam_v _ t (h₀ (t,0))]
  · intro t
    have hh : s.base (1,t) = s.base (0,t) := by unfold base; rw [s.f₁]
    change b.point (s.base (1,t)) (s.loc (idx (s.base (1,t))) (1,t)) =
      b.point (s.base (0,t)) (s.loc (idx (s.base (0,t))) (0,t) + Gaussian.p.q (m*s.B (0,t)))
    rw [hh, s.seam_h _ t (h₀ (0,t))]

end Fermat.Period.Square

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

open Quartic Quartic.Gauge

namespace Fermat

open Period

/-- Two explicit tori produce periods 16 and 16i. Having a subgroup
of finite index is enough for the asserted counterexample. -/
theorem disproof_of_squares {p : Parameters} {ε ζ : ℂ} (hζ : ζ^4 = -1)
    (hs : p.Smooth ε) (hi : p.Immersed ε) (hn : p.NoBasePoint ε)
    [SimplyConnectedSpace (p.Surface ε)] (ht : HasSquares p ε ζ Mark.ell) :
    ¬ (type_of% @OMA.S_arxiv_2406_04139.main.{0}) := by
  obtain ⟨C, idx, hC⟩ := hs.choose_valid hn ζ hζ
  let _ := C.charting
  have : IsManifold (ComplexModel 2) ω (p.Surface ε) := C.manifold
  let b := C.cocycle hC hζ transition_law
  obtain ⟨d, e, hde⟩ := ht
  let x := b.point (d.base (0,0)) 0
  have hx : b.base x = e.base (0,0) := congrArg (p.project ε) hde
  have h₁ : Gaussian.Jump b x (4*4) := d.jump hC hζ x rfl
  have h₂ : Gaussian.Jump b x (4*(4*Complex.I)) := e.jump hC hζ x hx
  have hf : Finite (FundamentalGroup b.Total x) := by
    apply Gaussian.finite_of_jumps b x 16 (by decide)
    · norm_num at h₁ ⊢
      exact h₁
    · convert h₂ using 1
      push_cast
      ring
  exact b.disproof_of_cocycle Gaussian.p (C.compatible hC hζ transition_law) (C.weak hi) x hf

/-- Choose one nonzero perturbation satisfying all the open conditions
at once, and apply the construction. -/
theorem disproofZero : ¬ (type_of% @OMA.S_arxiv_2406_04139.main.{0}) := by
  obtain ⟨p,hp⟩ := Parameters.ready_exists
  obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1:ℂ) (show 0 < 4 by decide)
  have : SimplyConnectedSpace ↥(p.fiber 0) := p.fiber_zero_simple
  have ht := eventually_squares p hζ Mark.ell Mark.ell_continuous Mark.edge
  have hu := hp.usable_near.and ((p.near_simple.and ht).filter_mono
    (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))
  obtain ⟨ε, ⟨hs,hi,hn⟩, hπ, hsq⟩ := hu.exists
  have : SimplyConnectedSpace (p.Surface ε) := p.surface_simple ε
  exact disproof_of_squares hζ hs hi hn hsq

end Fermat

end Cotangent

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2406_04139.main) := by
  intro h
  exact Cotangent.Fermat.disproofZero (Cotangent.Universe.lower_universe h)

end
