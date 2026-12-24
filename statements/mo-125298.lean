import Mathlib

noncomputable section
namespace OMA.S_mo_125298

abbrev Plane := ℝ × ℝ

/-- Columns and lower order term of U_x = A(x,y,U) U_y + b(x,y,U).
Ellipticity makes the original coefficient of U_x invertible. -/
structure System2 where
  col₁ : Plane × Plane → Plane
  col₂ : Plane × Plane → Plane
  b : Plane × Plane → Plane

/-- Negative characteristic discriminant means no real eigenvalue. -/
def System2.elliptic (F : System2) (S : Set Plane) : Prop :=
  ∀ p : Plane × Plane, p.1 ∈ S →
    ((F.col₁ p).1 - (F.col₂ p).2)^2 + 4 * (F.col₁ p).2 * (F.col₂ p).1 < 0

/-- Joint Hölder bounds on bounded ranges of the dependent variable. -/
def coeffRegular (S : Set Plane) (α : ℝ) (f : Plane × Plane → Plane) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ K : ℝ, 0 < K ∧ ∀ p q : Plane × Plane,
    p.1 ∈ S → q.1 ∈ S → ‖p.2‖ ≤ R → ‖q.2‖ ≤ R →
    dist (f p) (f q) ≤ K * dist p q ^ α

def System2.quasilinear (F : System2) (S : Set Plane) : Prop :=
  ∃ x ∈ S, ∃ u v : Plane,
    F.col₁ (x,u) ≠ F.col₁ (x,v) ∨ F.col₂ (x,u) ≠ F.col₂ (x,v)

def dx (u : Plane → Plane) (p : Plane) := fderiv ℝ u p (1,0)
def dy (u : Plane → Plane) (p : Plane) := fderiv ℝ u p (0,1)

/-- Uniform bounds and derivative Hölder seminorms of a difference. -/
def jetBound (S : Set Plane) (α : ℝ) (u v : Plane → Plane) (K : ℝ) : Prop :=
  (∀ x ∈ S, dist (u x) (v x) ≤ K) ∧
  ∀ D ∈ ({dx, dy} : Set ((Plane → Plane) → Plane → Plane)),
    (∀ x ∈ S, dist (D u x) (D v x) ≤ K) ∧
    ∀ x ∈ S, ∀ y ∈ S, dist (D u x - D v x) (D u y - D v y) ≤ K * dist x y ^ α

/-- Extension by zero merely fixes representatives off the open domain.
No derivative or continuity condition at a boundary point is imposed. -/
def Sol (S : Set Plane) (α : ℝ) (F : System2) : Set (Plane → Plane) :=
  {u | (∀ x ∉ S, u x = 0) ∧ DifferentiableOn ℝ u S ∧
    (∃ K : ℝ, 0 < K ∧ jetBound S α u 0 K) ∧
    ∀ x ∈ S, dx u x = (dy u x).1 • F.col₁ (x,u x) +
      (dy u x).2 • F.col₂ (x,u x) + F.b (x,u x)}

/-- Local topological Banach manifold in the relative C^{1,α} topology.
The inverse chart f on V is continuous. The last condition says its image
is relatively open and the chart itself is continuous. -/
def hasLocalChart (S : Set Plane) (α : ℝ) (T : Set (Plane → Plane))
    (u : Plane → Plane) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
    (V : Set E) (f : E → Plane → Plane),
    IsOpen V ∧ u ∈ f '' V ∧ Set.MapsTo f V T ∧ Set.InjOn f V ∧
    (∀ a ∈ V, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ b ∈ V, dist b a < δ → jetBound S α (f b) (f a) ε) ∧
    (∀ a ∈ V, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ v ∈ T, jetBound S α v (f a) δ → ∃ b ∈ V, dist b a < ε ∧ f b = v)

theorem main : ∀ (S : Set Plane), IsOpen S → IsConnected S → Bornology.IsBounded S →
    ∀ α : ℝ, 0 < α → α < 1 → ∀ F : System2, F.elliptic S → F.quasilinear S →
    coeffRegular S α F.col₁ → coeffRegular S α F.col₂ → coeffRegular S α F.b →
    ∀ u ∈ Sol S α F, hasLocalChart S α (Sol S α F) u := by sorry

end OMA.S_mo_125298
