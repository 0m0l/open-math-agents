import Mathlib

/-!
# Hermitian connections: the difference of two potentials need not be `J`-invariant

Source: https://mathoverflow.net/questions/185670

For an almost-Hermitian manifold `(M, g, J)` the asker considers the space `A(g, J)` of connections
`C` with `C g = 0` and `C J = 0`, the potential `A^∇(X, Y) = ∇_X Y - D_X Y` with respect to the
Levi-Civita connection `D`, and asks whether it is obvious that for `C₁, C₂ ∈ A(g, J)` one has
`A^{C₁}(JX, JY) - A^{C₂}(JX, JY) = A^{C₁}(X, Y) - A^{C₂}(X, Y)`.

Answer: no. We work on the simplest almost-Hermitian manifold, `ℂ = ℝ²` with the flat metric and
`J = multiplication by I`, where `D_X Y = fderiv Y X`.  A connection is a bilinear operation on
smooth vector fields (tensorial in `X`, Leibniz in `Y`); `IsHermConn` says that it preserves the
metric and `J`.  The theorem gives two such connections, a smooth pair `X, Y` of fields and a point
at which the identity above fails.  (Gauduchon's affine structure uses an additional constraint
on the torsion; the identity cannot be derived from `C g = C J = 0` alone.)
-/

namespace OMA.S_mo_185670

/-- `C X Y` is the covariant derivative of the smooth vector field `Y` along the smooth vector
field `X` on the flat complex line `ℂ ≅ ℝ²`; it is a connection preserving the Euclidean metric
and the complex structure `J = I * ·`. -/
def IsHermConn (C : (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ) : Prop :=
  (∀ X Y, ContDiff ℝ (⊤ : ℕ∞) X → ContDiff ℝ (⊤ : ℕ∞) Y → ContDiff ℝ (⊤ : ℕ∞) (C X Y)) ∧
  (∀ X X' Y, ContDiff ℝ (⊤ : ℕ∞) X → ContDiff ℝ (⊤ : ℕ∞) X' → ContDiff ℝ (⊤ : ℕ∞) Y →
    C (fun x => X x + X' x) Y = fun x => C X Y x + C X' Y x) ∧
  (∀ (f : ℂ → ℝ) X Y, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) X → ContDiff ℝ (⊤ : ℕ∞) Y →
    C (fun x => (f x : ℝ) • X x) Y = fun x => (f x : ℝ) • C X Y x) ∧
  (∀ X Y Y', ContDiff ℝ (⊤ : ℕ∞) X → ContDiff ℝ (⊤ : ℕ∞) Y → ContDiff ℝ (⊤ : ℕ∞) Y' →
    C X (fun x => Y x + Y' x) = fun x => C X Y x + C X Y' x) ∧
  (∀ (f : ℂ → ℝ) X Y, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) X → ContDiff ℝ (⊤ : ℕ∞) Y →
    C X (fun x => (f x : ℝ) • Y x) = fun x => (fderiv ℝ f x (X x)) • Y x + (f x : ℝ) • C X Y x) ∧
  (∀ X Y Z, ContDiff ℝ (⊤ : ℕ∞) X → ContDiff ℝ (⊤ : ℕ∞) Y → ContDiff ℝ (⊤ : ℕ∞) Z → ∀ x,
    fderiv ℝ (fun w => inner ℝ (Y w) (Z w)) x (X x) =
      inner ℝ (C X Y x) (Z x) + inner ℝ (Y x) (C X Z x)) ∧
  (∀ X Y, ContDiff ℝ (⊤ : ℕ∞) X → ContDiff ℝ (⊤ : ℕ∞) Y →
    C X (fun x => Complex.I * Y x) = fun x => Complex.I * C X Y x)

/-- The potential `A^∇(X, Y) = ∇_X Y - D_X Y` of `C` with respect to the flat Levi-Civita
connection `D_X Y = fderiv Y X`. -/
noncomputable def potential (C : (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ) (X Y : ℂ → ℂ) (x : ℂ) : ℂ :=
  C X Y x - fderiv ℝ Y x (X x)

theorem main : ∃ C₁ C₂ : (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ, IsHermConn C₁ ∧ IsHermConn C₂ ∧
    ∃ X Y : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) X ∧ ContDiff ℝ (⊤ : ℕ∞) Y ∧ ∃ x : ℂ,
      potential C₁ (fun w => Complex.I * X w) (fun w => Complex.I * Y w) x
          - potential C₂ (fun w => Complex.I * X w) (fun w => Complex.I * Y w) x ≠
        potential C₁ X Y x - potential C₂ X Y x := by
  sorry

end OMA.S_mo_185670
