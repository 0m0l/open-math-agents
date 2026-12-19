import Mathlib

namespace OMA.S_mo_164844

open scoped Manifold ContDiff

abbrev Coordinates (k : ℕ) := EuclideanSpace ℝ (Fin k)

abbrev PlotCondition (X : Type*) := ∀ k : ℕ, (Coordinates k → X) → Prop

abbrev Plot {X : Type*} (P : PlotCondition X) (k : ℕ) :=
  {p : Coordinates k → X // P k p}

abbrev AlternatingForm (k j : ℕ) :=
  Coordinates k [⋀^Fin j]→L[ℝ] ℝ

/-- A smooth differential form specified by its pullback along every smooth plot. -/
structure DifferentialForm {X : Type*} (P : PlotCondition X) (j : ℕ) where
  onPlot : ∀ {k : ℕ}, Plot P k → Coordinates k → AlternatingForm k j
  smooth : ∀ {k : ℕ} (p : Plot P k), ContDiff ℝ ∞ (onPlot p)
  natural : ∀ {k l : ℕ} (p : Plot P k) (q : Plot P l)
    (f : Coordinates l → Coordinates k), ContDiff ℝ ∞ f →
    q.val = p.val ∘ f → ∀ x,
    onPlot q x = (onPlot p (f x)).compContinuousLinearMap (fderiv ℝ f x)

noncomputable abbrev Model (n : ℕ) := 𝓘(ℝ, Coordinates (2 * n))

section Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Coordinates (2 * n)) M] [IsManifold (Model n) ∞ M]

abbrev Tangent (x : M) := TangentSpace (Model n) x

abbrev manifoldPlots : PlotCondition M :=
  fun k p => ContMDiff (𝓘(ℝ, Coordinates k)) (Model n) ∞ p

abbrev TwoTensor (M : Type*) {n : ℕ} [TopologicalSpace M]
    [ChartedSpace (Coordinates (2 * n)) M] :=
  ∀ x : M, Tangent (n := n) x [⋀^Fin 2]→L[ℝ] ℝ

noncomputable abbrev TwoTensor.pair (omega : TwoTensor (n := n) M) {x : M}
    (v w : Tangent (n := n) x) : ℝ := omega x ![v, w]

noncomputable def pullToPlot (omega : TwoTensor (n := n) M)
    {k : ℕ} (p : Plot (manifoldPlots (n := n) (M := M)) k) (x : Coordinates k) :
    AlternatingForm k 2 :=
  (omega (p.val x)).compContinuousLinearMap
    (mfderiv (𝓘(ℝ, Coordinates k)) (Model n) p.val x)

structure HamiltonianCircleAction where
  act : ℝ → M → M
  smooth_act : ContMDiff (𝓘(ℝ).prod (Model n)) (Model n) ∞
    (fun p : ℝ × M => act p.1 p.2)
  zero_act : ∀ x, act 0 x = x
  add_act : ∀ s t x, act (s + t) x = act s (act t x)
  period : ∀ x, act 1 x = x
  omega : TwoTensor (n := n) M
  smooth_omega : ∀ {k : ℕ} (p : Plot (manifoldPlots (n := n) (M := M)) k),
    ContDiff ℝ ∞ (pullToPlot omega p)
  closed_omega : ∀ {k : ℕ} (p : Plot (manifoldPlots (n := n) (M := M)) k),
    extDeriv (pullToPlot omega p) = 0
  nondegenerate : ∀ (x : M) (v : Tangent (n := n) x),
    (∀ w, omega.pair v w = 0) → v = 0
  preserves_omega : ∀ (t : ℝ) (x : M) (v w : Tangent (n := n) x),
    omega.pair (mfderiv (Model n) (Model n) (act t) x v)
      (mfderiv (Model n) (Model n) (act t) x w) = omega.pair v w
  H : M → ℝ
  smooth_H : ContMDiff (Model n) 𝓘(ℝ) ∞ H
  invariant_H : ∀ t x, H (act t x) = H x
  moment : ∀ (x : M) (v : Tangent (n := n) x),
    mfderiv (Model n) 𝓘(ℝ) H x v =
      omega.pair (mfderiv 𝓘(ℝ) (Model n) (fun t => act t x) 0 1) v

variable (A : HamiltonianCircleAction (n := n) (M := M))

noncomputable def generator (x : M) : Tangent (n := n) x :=
  mfderiv 𝓘(ℝ) (Model n) (fun t => A.act t x) 0 1

def RegularZero : Prop :=
  ∀ x, A.H x = 0 → Function.Surjective (mfderiv (Model n) 𝓘(ℝ) A.H x)

abbrev ZeroLevel := {x : M // A.H x = 0}

def levelAction (t : ℝ) (x : ZeroLevel A) : ZeroLevel A :=
  ⟨A.act t x, (A.invariant_H t x).trans x.property⟩

abbrev levelPlots : PlotCondition (ZeroLevel A) :=
  fun k p => manifoldPlots (n := n) k (Subtype.val ∘ p)

structure CompatibleComplexStructure where
  J : ∀ x : M, Tangent (n := n) x →L[ℝ] Tangent (n := n) x
  smooth_J : ContMDiff ((Model n).prod 𝓘(ℝ, Coordinates (2 * n)))
    ((Model n).prod 𝓘(ℝ, Coordinates (2 * n))) ∞
    (fun v : TangentBundle (Model n) M => (⟨v.proj, J v.proj v.2⟩ :
      TangentBundle (Model n) M))
  square : ∀ x v, J x (J x v) = -v
  symplectic : ∀ (x : M) (v w : Tangent (n := n) x),
    A.omega.pair (J x v) (J x w) = A.omega.pair v w
  positive : ∀ (x : M) (v : Tangent (n := n) x), v ≠ 0 → 0 < A.omega.pair v (J x v)
  equivariant : ∀ (t : ℝ) (x : M) (v : Tangent (n := n) x),
    mfderiv (Model n) (Model n) (A.act t) x (J x v) =
      J (A.act t x) (mfderiv (Model n) (Model n) (A.act t) x v)

variable {A} (J : CompatibleComplexStructure A)

noncomputable def hermitian {x : M} (v w : Tangent (n := n) x) : ℂ :=
  ⟨A.omega.pair v (J.J x w), A.omega.pair v w⟩

structure UnitaryFrame (r : ℕ) (x : M) where
  vec : Fin r → Tangent (n := n) x
  orthonormal : ∀ i j, hermitian J (vec i) (vec j) = if i = j then 1 else 0

abbrev AmbientFrames := Σ x : M, UnitaryFrame J n x

def transverse {x : M} (v : Tangent (n := n) x) : Prop :=
  A.omega.pair (generator A x) v = 0 ∧ A.omega.pair (J.J x (generator A x)) v = 0

abbrev ReducedFrames :=
  Σ x : ZeroLevel A, {b : UnitaryFrame J (n - 1) x.val // ∀ i, transverse J (b.vec i)}

abbrev ambientFramePlots : PlotCondition (AmbientFrames J) :=
  fun k p => manifoldPlots (n := n) k (fun x => (p x).1) ∧
    ∀ i, ContMDiff (𝓘(ℝ, Coordinates k)) ((Model n).prod 𝓘(ℝ, Coordinates (2 * n))) ∞
      (fun x => (⟨(p x).1, (p x).2.vec i⟩ : TangentBundle (Model n) M))

abbrev reducedFramePlots : PlotCondition (ReducedFrames J) :=
  fun k p => levelPlots A k (fun x => (p x).1) ∧
    ∀ i, ContMDiff (𝓘(ℝ, Coordinates k)) ((Model n).prod 𝓘(ℝ, Coordinates (2 * n))) ∞
      (fun x => (⟨(p x).1.val, (p x).2.val.vec i⟩ : TangentBundle (Model n) M))

noncomputable def actFrame {r : ℕ} {x : M} (t : ℝ) (b : UnitaryFrame J r x) :
    UnitaryFrame J r (A.act t x) where
  vec i := mfderiv (Model n) (Model n) (A.act t) x (b.vec i)
  orthonormal i j := by
    unfold hermitian
    rw [← J.equivariant, A.preserves_omega, A.preserves_omega]
    exact b.orthonormal i j

/-- The normalized angular form of the determinant of a unitary change of frame. -/
noncomputable def determinantGaugeForm {k r : ℕ} (u : Coordinates k → Fin r → Fin r → ℂ)
    (x v : Coordinates k) : ℝ :=
  (∑ i, ∑ j, (star (u x i j) * fderiv ℝ (fun y => u y i j) x v).im) / (2 * Real.pi)

def IsDeterminantConnection {Y : Type*} {P : PlotCondition Y} {r : ℕ}
    (π : Y → M) (frame : (y : Y) → UnitaryFrame J r (π y))
    (θ : DifferentialForm P 1) : Prop :=
  ∀ {k : ℕ} (p q : Plot P k) (h : ∀ x, π (p.val x) = π (q.val x)) x v,
    θ.onPlot q x ![v] - θ.onPlot p x ![v] =
      determinantGaugeForm
        (fun y i j => hermitian J ((h y) ▸ (frame (p.val y)).vec i)
          ((frame (q.val y)).vec j)) x v

def IsInvariant {X : Type*} {P : PlotCondition X} {j : ℕ}
    (act : ℝ → X → X) (a : DifferentialForm P j) : Prop :=
  ∀ {k : ℕ} (p q : Plot P k) (t : ℝ), q.val = act t ∘ p.val →
    a.onPlot q = a.onPlot p

def IsBasic {X : Type*} {P : PlotCondition X} {j : ℕ}
    (act : ℝ → X → X) (a : DifferentialForm P j) : Prop :=
  ∀ {k : ℕ} (p q : Plot P k) (t : Coordinates k → ℝ), ContDiff ℝ ∞ t →
    q.val = (fun x => act (t x) (p.val x)) → a.onPlot q = a.onPlot p

noncomputable def ambientFrameAction (t : ℝ) (p : AmbientFrames J) : AmbientFrames J :=
  ⟨A.act t p.1, actFrame J t p.2⟩

noncomputable abbrev orbitParameterVector (t : ℝ) : Coordinates 1 :=
  EuclideanSpace.single 0 t

def IsOrbitPlot {X : Type*} (act : ℝ → X → X) (p : Coordinates 1 → X) (x : X) :
    Prop := ∀ t : Coordinates 1, p t = act (t 0) x

def IsAmbientChernRepresentative (b : DifferentialForm (manifoldPlots (n := n) (M := M)) 2)
    (f : M → ℝ) : Prop :=
  ∃ θ : DifferentialForm (ambientFramePlots J) 1,
    IsDeterminantConnection J Sigma.fst (fun y : AmbientFrames J => y.2) θ ∧
    IsInvariant (ambientFrameAction J) θ ∧
    (∀ {k : ℕ} (p : Plot (ambientFramePlots J) k),
      b.onPlot ⟨fun x => (p.val x).1, p.property.1⟩ = -extDeriv (θ.onPlot p)) ∧
    (∀ (y : AmbientFrames J) (p : Plot (ambientFramePlots J) 1),
      IsOrbitPlot (ambientFrameAction J) p.val y →
      f y.1 = θ.onPlot p 0 ![orbitParameterVector 1])

def IsReducedChernRepresentative (b : DifferentialForm (levelPlots A) 2) : Prop :=
  IsBasic (levelAction A) b ∧
  ∃ θ : DifferentialForm (reducedFramePlots J) 1,
    IsDeterminantConnection J (fun y : ReducedFrames J => y.1.val) (fun y => y.2.val) θ ∧
    (∀ {k : ℕ} (p q : Plot (reducedFramePlots J) k)
      (t : Coordinates k → ℝ), ContDiff ℝ ∞ t →
      (∀ x, (q.val x).1 = levelAction A (t x) (p.val x).1) →
      (∀ x i, (q.val x).2.val.vec i =
        mfderiv (Model n) (Model n) (A.act (t x)) (p.val x).1.val
          ((p.val x).2.val.vec i)) →
      θ.onPlot q = θ.onPlot p) ∧
    (∀ {k : ℕ} (p : Plot (reducedFramePlots J) k),
      b.onPlot ⟨fun x => (p.val x).1, p.property.1⟩ = -extDeriv (θ.onPlot p))

/-- The graph of restriction followed by the inverse Cartan isomorphism in degree two. -/
def IsKirwanImage (b : DifferentialForm (manifoldPlots (n := n) (M := M)) 2)
    (f : M → ℝ) (c : DifferentialForm (levelPlots A) 2) : Prop :=
  ∃ a : DifferentialForm (levelPlots A) 1,
    IsInvariant (levelAction A) a ∧
    (∀ {k : ℕ} (p : Plot (levelPlots A) k),
      b.onPlot ⟨Subtype.val ∘ p.val, p.property⟩ = c.onPlot p + extDeriv (a.onPlot p)) ∧
    (∀ (x : ZeroLevel A) (p : Plot (levelPlots A) 1),
      IsOrbitPlot (levelAction A) p.val x → f x.val = -a.onPlot p 0 ![orbitParameterVector 1])

/--
Yunhyung Cho, https://mathoverflow.net/questions/164844.

For a smooth compact Hamiltonian circle manifold with moment map H and with
zero a regular value, the Kirwan image of the equivariant first Chern class
of the tangent bundle equals the first Chern class of the reduced tangent bundle.

The smooth compact symplectic manifold is modeled on an even-dimensional
Euclidean space, with the usual Hausdorff, second countable, boundaryless
manifold convention. For the Hamiltonian circle action the circle is ℝ/ℤ
and the moment map convention is dH = ι_X omega. The regular value condition
permits finite stabilizers. The quotient is the symplectic orbifold and its
real cohomology is computed by basic forms on the zero level. The question
cites Lemma 4.4 of Manolescu and Woodward (https://arxiv.org/abs/0811.0805),
whose Kirwan map has real coefficients.

In degree two of the real Cartan model, a representative has a two-form and
a scalar coefficient of the polynomial generator. The Chern representatives
use the negative of the curvature of the normalized real angular connection
on the unitary determinant frames and, in the equivariant case, the
connection evaluated on the lifted circle generator. The compatible complex
structure is an arbitrary smooth invariant choice. On the level, the
symplectic complement of X and JX represents the quotient of the level
tangent by the orbit tangent. The reduced representative uses a basic
determinant connection on frames of this realization of the reduced tangent.

The Kirwan map is restriction followed by the inverse of the basic-to-Cartan
isomorphism on the level, as in the composition in Crooks's answer
(https://mathoverflow.net/a/164854).
Equality of the requested classes in this model means that the restricted
equivariant representative and the reduced basic representative differ by
the Cartan coboundary of a smooth invariant one-form on the level.

Numerical controls used circle actions on the complex projective plane with
weights (0,1,1), (0,1,2) and (0,2,3), at levels cutting off the weight-zero
fixed point. Numerical integration of the reduced circle curvature,
multiplied by the sum of the two tangent weights at that point, gave 2,
1.5 and approximately 0.833333333333. The orbifold Euler numbers of the
three reduced tangent bundles were 2, 3/2 and 5/6 respectively.
-/
theorem main :
    ∀ {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M]
      [ChartedSpace (Coordinates (2 * n)) M] [IsManifold (Model n) ∞ M]
      (A : HamiltonianCircleAction (n := n) (M := M)),
      RegularZero A →
      ∀ (J : CompatibleComplexStructure A)
        (equivariantForm : DifferentialForm (manifoldPlots (n := n) (M := M)) 2)
        (coefficient : M → ℝ) (reducedForm : DifferentialForm (levelPlots A) 2),
        IsAmbientChernRepresentative J equivariantForm coefficient →
        IsReducedChernRepresentative J reducedForm →
        IsKirwanImage (A := A) equivariantForm coefficient reducedForm := by
  sorry

end Manifold

end OMA.S_mo_164844
