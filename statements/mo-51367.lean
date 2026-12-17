import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A common degree-two Stiefel–Whitney class for complex Lagrangians

Source: https://mathoverflow.net/questions/51367
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The author singles out w₂ in the comments. For a fixed hyperkähler triple
we ask for one mod-two class restricting to w₂ on each submanifold that
is Lagrangian for two members of the triple. We use singular cochains
and classify the oriented tangent bundle by its tangent planes in an
auxiliary Euclidean immersion. In the indicated stable range, w₂ of
the tautological bundle is the unique nonzero degree-two class of the
oriented Grassmannian.
-/

namespace OMA.S_mo_51367

open Matrix
open scoped BigOperators ContDiff Manifold

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable abbrev model (n : ℕ) := 𝓘(ℝ, E n)

/-- An n-simplex of singular chains on X. -/
abbrev Simplex (X : Type) [TopologicalSpace X] (n : ℕ) :=
  C(stdSimplex ℝ (Fin (n + 1)), X)

abbrev Cochain (X : Type) [TopologicalSpace X] (n : ℕ) :=
  Simplex X n → ZMod 2

noncomputable def face (n : ℕ) (i : Fin (n + 2)) :
    Simplex (stdSimplex ℝ (Fin (n + 2))) n :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

noncomputable def coboundary {X : Type} [TopologicalSpace X] {n : ℕ}
    (c : Cochain X n) : Cochain X (n + 1) :=
  fun σ => ∑ i : Fin (n + 2), c (σ.comp (face n i))

def pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) (c : Cochain Y n) : Cochain X n :=
  fun σ => c (f.comp σ)

/-- Plücker coordinates of the oriented plane defined by a frame. -/
noncomputable def plucker {d N : ℕ} (A : Matrix (Fin N) (Fin d) ℝ) :
    (Fin d ↪ Fin N) → ℝ :=
  fun j => (A.submatrix j id).det

/-- The oriented real Grassmannian with its topology in Plücker coordinates. -/
def OrientedGrassmannian (d N : ℕ) :=
  {z : (Fin d ↪ Fin N) → ℝ //
    ∃ A : Matrix (Fin N) (Fin d) ℝ,
      Aᵀ * A = (1 : Matrix (Fin d) (Fin d) ℝ) ∧ plucker A = z}

instance (d N : ℕ) : TopologicalSpace (OrientedGrassmannian d N) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

section Manifolds

variable {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E m) M] [IsManifold (model m) 2 M]

abbrev T (x : M) := TangentSpace (model m) x

/-- A smooth section of the real tangent bundle. -/
def SmoothField (X : ∀ x : M, T (m := m) x) : Prop :=
  ContMDiff (model m) (model m).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (model m) M))

/-- The hyperkähler metric, its torsion-free metric connection, and its
three parallel orthogonal complex structures. -/
structure Hyperkahler where
  connection : CovariantDerivative (model m) (E m) (T (m := m) : M → Type)
  metric : ∀ x : M, T (m := m) x →L[ℝ] T (m := m) x →L[ℝ] ℝ
  J : Fin 3 → ∀ x : M, T (m := m) x →L[ℝ] T (m := m) x
  torsionFree : ∀ x, connection.torsion x = 0
  symmetric : ∀ x v w, metric x v w = metric x w v
  positive : ∀ x v, v ≠ 0 → 0 < metric x v v
  smoothMetric : ∀ X Y : ∀ x : M, T (m := m) x, SmoothField (m := m) X → SmoothField (m := m) Y →
    ContMDiff (model m) 𝓘(ℝ, ℝ) ∞ (fun x => metric x (X x) (Y x))
  metricParallel : ∀ X Y : ∀ x : M, T (m := m) x, SmoothField (m := m) X → SmoothField (m := m) Y →
    ∀ x v, mfderiv (model m) 𝓘(ℝ, ℝ) (fun y => metric y (X y) (Y y)) x v =
      metric x (connection X x v) (Y x) + metric x (X x) (connection Y x v)
  smoothComplex : ∀ i X, SmoothField (m := m) X → SmoothField (m := m) (fun x => J i x (X x))
  complexParallel : ∀ i X, SmoothField (m := m) X → ∀ x v,
    connection (fun y => J i y (X y)) x v = J i x (connection X x v)
  square : ∀ i x v, J i x (J i x v) = -v
  quaternion : ∀ x v, J 0 x (J 1 x v) = J 2 x v
  orthogonal : ∀ i x v w, metric x (J i x v) (J i x w) = metric x v w

end Manifolds

/-- Pullback of a representative of w₂ for the tangent bundle of L. -/
def RepresentsW2 {d : ℕ} {L : Type} [TopologicalSpace L] [ChartedSpace (E d) L]
    (c : Cochain L 2) : Prop :=
  ∃ (N : ℕ) (f : L → E N) (G : C(L, OrientedGrassmannian d N))
    (u : Cochain (OrientedGrassmannian d N) 2),
    d + 3 ≤ N ∧
    ContMDiff (model d) (model N) ∞ f ∧
    (∀ x, ∃ A : Matrix (Fin N) (Fin d) ℝ,
      plucker A = (G x).val ∧ Aᵀ * A = (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      Set.range (fun v => A *ᵥ v) =
        Set.range (fun v => WithLp.ofLp (mfderiv (model d) (model N) f x v))) ∧
    coboundary u = 0 ∧ (∀ b : Cochain (OrientedGrassmannian d N) 1, coboundary b ≠ u) ∧
    c = pullback G u

theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (E (4 * n)) M] [IsManifold (model (4 * n)) ∞ M]
      [IsManifold (model (4 * n)) 2 M] (H : Hyperkahler (m := 4 * n) (M := M)),
      0 < n →
      ∃ c : Cochain M 2, coboundary c = 0 ∧
        ∀ (L : Type) [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
          [ChartedSpace (E (2 * n)) L] [IsManifold (model (2 * n)) ∞ L]
          (f : C(L, M)) (i j : Fin 3),
          i ≠ j →
          Topology.IsEmbedding f →
          ContMDiff (model (2 * n)) (model (4 * n)) ∞ f →
          (∀ x, Function.Injective (mfderiv (model (2 * n)) (model (4 * n)) f x)) →
          (∀ x v w, ∀ k ∈ ({i, j} : Set (Fin 3)),
            let D := mfderiv (model (2 * n)) (model (4 * n)) f x
            H.metric (f x) (H.J k (f x) (D v)) (D w) = 0) →
          ∃ (w : Cochain L 2) (b : Cochain L 1),
            RepresentsW2 (d := 2 * n) w ∧ pullback f c - w = coboundary b := by
  sorry

end OMA.S_mo_51367
