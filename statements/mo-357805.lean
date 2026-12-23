import Mathlib

namespace OMA.S_mo_357805

open Filter Topology
open scoped ContDiff

abbrev E (n : ℕ) := Fin (n + 2) → ℝ

noncomputable def direction {n : ℕ} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E n → F) (x u : E n) : F :=
  fderiv ℝ f x u

-- Smooth Lorentzian metrics on real space of dimension n + 2.
-- The timelike field fixes the time orientation. The last identity is
-- the Koszul formula on constant vector fields.
structure Spacetime (n : ℕ) where
  g : E n → E n →ₗ[ℝ] E n →ₗ[ℝ] ℝ
  smooth : ∀ u v, ContDiff ℝ ∞ (fun x => g x u v)
  symmetric : ∀ x u v, g x u v = g x v u
  future : E n → E n
  regular : ContDiff ℝ ∞ future
  unitTime : ∀ x, g x (future x) (future x) = -1
  spatial : ∀ x v, v ≠ 0 → g x (future x) v = 0 → 0 < g x v v
  Γ : E n → E n →ₗ[ℝ] E n →ₗ[ℝ] E n
  smoothΓ : ∀ u v, ContDiff ℝ ∞ (fun x => Γ x u v)
  koszul : ∀ x u v w, 2 * g x (Γ x u v) w =
    direction (fun y => g y v w) x u + direction (fun y => g y u w) x v -
      direction (fun y => g y u v) x w

variable {n : ℕ}

noncomputable def curvature (M : Spacetime n) (x u v w : E n) : E n :=
  direction (fun y => M.Γ y v w) x u - direction (fun y => M.Γ y u w) x v +
    M.Γ x u (M.Γ x v w) - M.Γ x v (M.Γ x u w)

def flat (M : Spacetime n) : Prop :=
  ∀ x u v w, curvature M x u v w = 0

def observer (M : Spacetime n) (p T : E n) : Prop :=
  M.g p T T = -1 ∧ M.g p (M.future p) T < 0

noncomputable def normSq (M : Spacetime n) (p T v : E n) : ℝ :=
  M.g p v v + 2 * M.g p T v ^ 2

-- The geodesic with initial data (p,v) exists through affine time t
-- and has endpoint q.
def reaches (M : Spacetime n) (p v : E n) (t : ℝ) (q : E n) : Prop :=
  ∃ γ V : ℝ → E n, γ 0 = p ∧ V 0 = v ∧ γ t = q ∧
    ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt γ (V s) s ∧
      HasDerivAt V (-(M.Γ (γ s) (V s) (V s))) s

-- The exponential map is defined throughout the open observer ball.
def admissible (M : Spacetime n) (p T : E n) (r : ℝ) : Prop :=
  ∀ v, normSq M p T v < r ^ 2 → ∃ q, reaches M p v 1 q

-- Agreement of the metric and curvature on a neighborhood of p.
def sameData (M N : Spacetime n) (p : E n) : Prop :=
  M.g =ᶠ[𝓝 p] N.g ∧ curvature M =ᶠ[𝓝 p] curvature N

-- Every observer has a positive domain radius, characterized by geodesic
-- existence times. Even on a fixed underlying real space, no positive
-- bound determined by the local metric and curvature germs is universal.
-- Global flatness can also be preserved in the counterexample.
theorem main :
    ∀ (n : ℕ) (p T : E n) (M : Spacetime n), observer M p T →
      (∃ r : ℝ, 0 < r ∧ admissible M p T r) ∧
      (∀ r : ℝ, 0 < r → (admissible M p T r ↔
        ∀ u, normSq M p T u = 1 → ∀ t : ℝ, 0 < t → t < r →
          ∃ q, reaches M p u t q)) ∧
      (∀ bound : Spacetime n → ℝ,
        (∀ N, observer N p T → sameData M N p → bound N = bound M) →
        0 < bound M →
        ∃ N : Spacetime n, observer N p T ∧ sameData M N p ∧
          (flat M → flat N) ∧ ¬ admissible N p T (bound N)) := by sorry

end OMA.S_mo_357805
