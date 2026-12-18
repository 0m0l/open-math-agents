import Mathlib

/-!
Source: https://mathoverflow.net/questions/36108/geometry-of-null-homotopies

Freedman asks whether, for some unit spheres Sⁿ and Sᵐ with n > m and a
positive integer k, a fixed representative g of k[f] can be null-homotopic
while every extension of g to the unit (n+1)-disk has derivative sup norm
strictly greater than k times the infimum of derivative sup norms in [f].
This states the requested strict inequality. The source also asks about
potentially much larger gaps, without specifying a quantitative threshold.

The power is repeated addition in the homotopy group, as clarified by
Freedman in the comments. Mathlib writes this group multiplicatively.
A cube map that collapses precisely its boundary identifies the usual
cubical representatives with based sphere maps. For k = 1 the fixed map
itself represents its first power.

On a sphere the differential acts only on tangent vectors. Ambient
extensions give the same derivative on those vectors, since each tangent
vector is the velocity of a smooth curve in the sphere. The disk has its
Euclidean metric, and its differential within the disk is unique, including
at the boundary. Null-homotopy is witnessed by a disk extension.
-/

namespace OMA.S_mo_36108

open scoped InnerProductSpace Topology

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev Sphere (n : ℕ) := Metric.sphere (0 : Euc n) 1
def disk (n : ℕ) : Set (Euc n) := Metric.closedBall 0 1
abbrev SphereMap (n m : ℕ) := C(Sphere n, Sphere m)

def SphereBound {n m : ℕ} (f : SphereMap n m) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∃ F : Euc n → Euc m,
    (∀ x : Sphere n, F x = (f x : Euc m)) ∧
    ContDiffOn ℝ 1 F (Metric.sphere 0 1) ∧
    ∀ x : Sphere n, ∃ A : Euc n →L[ℝ] Euc m,
      HasFDerivWithinAt F A (Metric.sphere 0 1) x ∧
      ∀ v, ⟪(x : Euc n), v⟫_ℝ = 0 → ‖A v‖ ≤ L * ‖v‖

noncomputable def classStretch {n m : ℕ} (f : SphereMap n m) : ℝ :=
  sInf {L : ℝ | ∃ g : SphereMap n m, f.Homotopic g ∧ SphereBound g L}

def IsDiskExtension {n m : ℕ} (g : SphereMap n m) (H : Euc n → Euc m) : Prop :=
  ContDiffOn ℝ 1 H (disk n) ∧
  Set.MapsTo H (disk n) (Metric.sphere 0 1) ∧
  ∀ x : Sphere n, H x = (g x : Euc m)

def DiskBound {n m : ℕ} (H : Euc n → Euc m) (L : ℝ) : Prop :=
  ∀ x ∈ disk n, ‖fderivWithin ℝ H (disk n) x‖ ≤ L

def loopOf {n m : ℕ} (f : SphereMap n m)
    (q : C(Fin n → unitInterval, Sphere n)) (p : Sphere n)
    (hq : ∀ x ∈ Cube.boundary (Fin n), q x = p) :
    GenLoop (Fin n) (Sphere m) (f p) :=
  ⟨f.comp q, fun x hx => congrArg f (hq x hx)⟩

def IsMultiple {n m : ℕ} [Nonempty (Fin n)] (k : ℕ) (f g : SphereMap n m) : Prop :=
  ∃ (p : Sphere n) (h : g p = f p),
    ∀ (q : C(Fin n → unitInterval, Sphere n))
      (_ : Function.Surjective q)
      (_ : ∀ x y, q x = q y ↔ x = y ∨ x ∈ Cube.boundary (Fin n) ∧
        y ∈ Cube.boundary (Fin n))
      (hq : ∀ x ∈ Cube.boundary (Fin n), q x = p),
      (⟦h ▸ loopOf g q p hq⟧ : HomotopyGroup.Pi n (Sphere m) (f p)) =
        HPow.hPow (α := HomotopyGroup.Pi n (Sphere m) (f p)) ⟦loopOf f q p hq⟧ k

theorem main :
    ∃ n m k : ℕ, ∃ hnm : m < n, 0 < k ∧
      letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      ∃ f g : SphereMap n m,
        (∃ L, SphereBound f L) ∧ IsMultiple k f g ∧
        (∃ H, IsDiskExtension g H) ∧
        ∀ H, IsDiskExtension g H → ¬ DiskBound H (k * classStretch f) := by
  sorry

end OMA.S_mo_36108
