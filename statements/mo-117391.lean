import Mathlib

/-!
# Rotations as comparison maps in smooth Cheeger–Gromov convergence

Source: https://mathoverflow.net/questions/117391

We formalize the question about the choice of comparison maps: for a sequence of
complete rotationally invariant metrics on Euclidean space with uniformly bounded
curvature geometry and injectivity radius uniformly bounded below at the origin,
if the pointed smooth limit is rotationally invariant, can the comparison maps
be taken to be rotations about the origin?

The limit is expressed in Euclidean coordinates centered at its basepoint.
Curvature geometry bounds all covariant derivatives of the curvature tensor,
including order zero. Completeness is expressed as geodesic completeness.
We allow passage to a further subsequence when choosing rotations. A rotation
defined on an exhaustion domain extends to the whole Euclidean space, so
convergence on compact sets can be tested using the global rotations.
-/

open Filter Set
open scoped Topology

namespace OMA.S_mo_117391

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

structure Metric (n : ℕ) where
  form : E n → E n →L[ℝ] E n →L[ℝ] ℝ
  smooth : ContDiff ℝ ⊤ form
  symmetric : ∀ x u v, form x u v = form x v u
  positive : ∀ x u, u ≠ 0 → 0 < form x u u

/-- The Christoffel map of the Levi-Civita connection in Cartesian coordinates. -/
structure Connection {n : ℕ} (g : Metric n) where
  gamma : E n → E n →L[ℝ] E n →L[ℝ] E n
  smooth : ContDiff ℝ ⊤ gamma
  torsionFree : ∀ x u v, gamma x u v = gamma x v u
  compatible : ∀ x u v w,
    fderiv ℝ (fun y => g.form y v w) x u =
      g.form x (gamma x u v) w + g.form x v (gamma x u w)

/-- The curvature tensor applied to three constant vector fields. -/
noncomputable def curvature {n : ℕ} {g : Metric n} (D : Connection g)
    (x : E n) (v : Fin 3 → E n) : E n :=
  fderiv ℝ (fun y => D.gamma y (v 1) (v 2)) x (v 0) -
    fderiv ℝ (fun y => D.gamma y (v 0) (v 2)) x (v 1) +
    (D.gamma x (v 0) (D.gamma x (v 1) (v 2)) -
      D.gamma x (v 1) (D.gamma x (v 0) (v 2)))

/-- The covariant derivative of a vector-valued tensor in Cartesian coordinates. -/
noncomputable def covDeriv {n r : ℕ} {g : Metric n} (D : Connection g)
    (T : E n → (Fin r → E n) → E n) (x : E n) (v : Fin (r + 1) → E n) : E n :=
  let w := fun i : Fin r => v i.succ
  fderiv ℝ (fun y => T y w) x (v 0) + D.gamma x (v 0) (T x w) -
    ∑ i : Fin r, T x (Function.update w i (D.gamma x (v 0) (w i)))

noncomputable def curvatureDeriv {n : ℕ} {g : Metric n} (D : Connection g) :
    (j : ℕ) → E n → (Fin (j + 3) → E n) → E n
  | 0 => curvature D
  | j + 1 => covDeriv D (curvatureDeriv D j)

def UniformCurvatureBounds {n : ℕ} {g : ℕ → Metric n} (D : ∀ k, Connection (g k)) :
    Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k : ℕ) (x : E n) (v : Fin (j + 3) → E n),
      (∀ i, (g k).form x (v i) (v i) ≤ 1) →
      let w := curvatureDeriv (D k) j x v
      (g k).form x w w ≤ C

def Geodesic {n : ℕ} {g : Metric n} (D : Connection g) (c : ℝ → E n) : Prop :=
  ContDiff ℝ ⊤ c ∧ ∀ t, deriv (deriv c) t + D.gamma (c t) (deriv c t) (deriv c t) = 0

def Complete {n : ℕ} {g : Metric n} (D : Connection g) : Prop :=
  ∀ x v : E n, ∃ c : ℝ → E n, Geodesic D c ∧ c 0 = x ∧ deriv c 0 = v

/-- A diffeomorphism between an open set and its open image. -/
def DiffeoOn {n : ℕ} (U : Set (E n)) (f : E n → E n) : Prop :=
  IsOpen U ∧ IsOpen (f '' U) ∧ ContDiffOn ℝ ⊤ f U ∧
    ∃ inv : E n → E n, ContDiffOn ℝ ⊤ inv (f '' U) ∧
      LeftInvOn inv f U ∧ LeftInvOn f inv (f '' U)

def InjectivityAtLeast {n : ℕ} {g : Metric n} (D : Connection g) (r : ℝ) : Prop :=
  let B := {v : E n | g.form 0 v v < r ^ 2}
  ∃ exp : E n → E n, DiffeoOn B exp ∧
    ∀ v ∈ B, ∃ c : ℝ → E n, Geodesic D c ∧ c 0 = 0 ∧ deriv c 0 = v ∧ c 1 = exp v

def IsRotation {n : ℕ} (A : E n ≃ₗᵢ[ℝ] E n) : Prop :=
  LinearMap.det A.toLinearEquiv.toLinearMap = 1

def Rotational {n : ℕ} (g : Metric n) : Prop :=
  ∀ (A : E n ≃ₗᵢ[ℝ] E n), IsRotation A →
    ∀ x u v, g.form (A x) (A u) (A v) = g.form x u v

noncomputable def pullback {n : ℕ} (g : Metric n) (f : E n → E n)
    (u v x : E n) : ℝ :=
  g.form (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)

/-- Smooth convergence on every compact set, after pulling back by the given maps. -/
def SmoothPullbacks {n : ℕ} (g : ℕ → Metric n) (h : Metric n)
    (f : ℕ → E n → E n) : Prop :=
  ∀ (m : ℕ) (u v : E n) (K : Set (E n)), IsCompact K →
    TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (pullback (g k) (f k) u v))
      (iteratedFDeriv ℝ m (fun x => h.form x u v)) atTop K

def SmoothLimit {n : ℕ} (g : ℕ → Metric n) (h : Metric n) : Prop :=
  ∃ (U : ℕ → Set (E n)) (f : ℕ → E n → E n),
    Monotone U ∧ (⋃ k, U k) = univ ∧
    (∀ k, 0 ∈ U k ∧ f k 0 = 0 ∧ DiffeoOn (U k) (f k)) ∧
    SmoothPullbacks g h f

theorem main :
    ∀ (n : ℕ) (g : ℕ → Metric n) (h : Metric n)
      (D : ∀ k, Connection (g k)) (Dlim : Connection h),
      (∀ k, Complete (D k)) → Complete Dlim →
      (∀ k, Rotational (g k)) → Rotational h →
      UniformCurvatureBounds D →
      (∃ r : ℝ, 0 < r ∧ ∀ k, InjectivityAtLeast (D k) r) →
      SmoothLimit g h →
      ∃ (σ : ℕ → ℕ) (A : ℕ → E n ≃ₗᵢ[ℝ] E n),
        StrictMono σ ∧ (∀ k, IsRotation (A k)) ∧
        SmoothPullbacks (g ∘ σ) h (fun k => A k) := by
  sorry

end OMA.S_mo_117391
