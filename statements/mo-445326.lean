import Mathlib

/-!
# Double covers from SL(2, R), SL(2, C), SL(2, H), and SL(2, C(-1)) to Lorentz groups

Source: https://mathoverflow.net/questions/445326
Question comment 0 cites the exceptional low-dimensional spin-group isomorphisms for the
composition algebras `R`, `C`, `H`, and split `C(-1)`:
- `SL(2, R) -> SO+(2, 1)`
- `SL(2, C) -> SO+(3, 1)`
- `SL(2, H) -> SO+(5, 1)`
- `SL(2, C(-1)) ~= SL(2, R) x SL(2, R) -> SO+(2, 2)`

Conventions mapped to Mathlib:
- `SL(2, R)` acts on real symmetric `2 x 2` matrices `[[t + x, y], [y, t - x]]` by `X |-> g X g^T`,
  preserving the `(2, 1)` quadratic form `t^2 - x^2 - y^2`, preserving the positive time
  coordinate at `X = I`, and with exact kernel `{I, -I}`.
- `SL(2, C)` acts on complex Hermitian `2 x 2` matrices `[[t + x, y + iz], [y - iz, t - x]]` by
  `X |-> g X g^H`, preserving the `(3, 1)` quadratic form `t^2 - x^2 - y^2 - z^2`, preserving
  the positive time coordinate at `X = I`, and with exact kernel `{I, -I}`.
- `SL(2, R) x SL(2, R)` (modeling `SL(2, C(-1))`) acts on `M_2(R)` by `X |-> g X h^T`,
  preserving the `(2, 2)` quadratic form `det(X) = t^2 - x^2 + u^2 - v^2`, with exact kernel
  `{(I, I), (-I, -I)}`.
- `SL(2, H)` (with `H = Quaternion R` and the Sudbery/Dieudonne norm condition
  `N(a)N(d) + N(b)N(c) - 2 Re(a c* d b*) = 1`) acts on Hermitian `2 x 2` quaternion matrices
  `[[t + x, q], [q*, t - x]]` by `X |-> g X g^H`, preserving the `(5, 1)` quadratic form
  `t^2 - x^2 - N(q)`, preserving the positive time coordinate at `X = I`, and with exact
  kernel `{I, -I}`.

Note: this formalizes the group homomorphisms (multiplicativity for `R`, `C`, `C(-1)`),
Lorentz-form preservation, orthochronicity (for `R`, `C`, `H`), and exact `{+-I}` kernels;
it does not formalize linear-map determinant `1`, multiplicativity of `SL(2, H)`, the
octonionic cases `SL(2, O)` / `SL(2, O(-1))`, or topological surjectivity onto `SO+`.

Credit: @yhay81
-/

namespace OMA.S_mo_445326

open Matrix

/-- Real symmetric `2 × 2` matrix representing `(t, x, y) ∈ ℝ^{2,1}`. -/
def symMatR (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![v 0 + v 1, v 2; v 2, v 0 - v 1]

/-- Action of `g ∈ SL(2, ℝ)` on `ℝ^{2,1}` via `X ↦ g X gᵀ`. -/
noncomputable def actR (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let M := (g : Matrix (Fin 2) (Fin 2) ℝ) * symMatR v * (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
  ![(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / 2, M 0 1]

/-- `(2, 1)` Minkowski quadratic form `t² - x² - y²`. -/
def q21 (v : Fin 3 → ℝ) : ℝ := v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2

/-- Complex Hermitian `2 × 2` matrix representing `(t, x, y, z) ∈ ℝ^{3,1}`. -/
def hermMatC (v : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v 0 + v 1 : ℂ), (v 2 : ℂ) + (v 3 : ℂ) * Complex.I;
     (v 2 : ℂ) - (v 3 : ℂ) * Complex.I, (v 0 - v 1 : ℂ)]

/-- Action of `g ∈ SL(2, ℂ)` on `ℝ^{3,1}` via `X ↦ g X gᴴ`. -/
noncomputable def actC (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let M := (g : Matrix (Fin 2) (Fin 2) ℂ) * hermMatC v *
    (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose
  ![((M 0 0).re + (M 1 1).re) / 2, ((M 0 0).re - (M 1 1).re) / 2, (M 0 1).re, (M 0 1).im]

/-- `(3, 1)` Minkowski quadratic form `t² - x² - y² - z²`. -/
def q31 (v : Fin 4 → ℝ) : ℝ := v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2

/-- Real `2 × 2` matrix representing `(t, x, u, v) ∈ ℝ^{2,2}` with `det = t² - x² + u² - v²`. -/
def matSplit (w : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![w 0 + w 1, w 3 - w 2; w 3 + w 2, w 0 - w 1]

/-- Action of `(g, h) ∈ SL(2, ℝ) × SL(2, ℝ)` on `ℝ^{2,2}` via `X ↦ g X hᵀ`. -/
noncomputable def actSplit (g h : Matrix.SpecialLinearGroup (Fin 2) ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let M := (g : Matrix (Fin 2) (Fin 2) ℝ) * matSplit w * (h : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
  ![(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / 2, (M 1 0 - M 0 1) / 2, (M 1 0 + M 0 1) / 2]

/-- `(2, 2)` quadratic form `t² - x² + u² - v²`. -/
def q22 (w : Fin 4 → ℝ) : ℝ := w 0 ^ 2 - w 1 ^ 2 + w 2 ^ 2 - w 3 ^ 2

/-- Action of a `2 × 2` quaternion matrix `[[a, b], [c, d]]` on a Hermitian quaternion matrix
`[[t + x, q], [star q, t - x]]` via `g X gᴴ`, returning `(t', x', q')`. -/
noncomputable def actH (a b c d : Quaternion ℝ) (X : ℝ × ℝ × Quaternion ℝ) : ℝ × ℝ × Quaternion ℝ :=
  let (t, x, q) := X
  let m00 : ℝ := (t + x) * a.normSq + (t - x) * b.normSq + 2 * (a * q * star b).re
  let m11 : ℝ := (t + x) * c.normSq + (t - x) * d.normSq + 2 * (c * q * star d).re
  let m01 : Quaternion ℝ :=
    ((t + x) : ℝ) • (a * star c) + ((t - x) : ℝ) • (b * star d) +
    a * q * star d + b * star q * star c
  ((m00 + m11) / 2, (m00 - m11) / 2, m01)

/-- `(5, 1)` Minkowski quadratic form `t² - x² - normSq q`. -/
def q51 (X : ℝ × ℝ × Quaternion ℝ) : ℝ := X.1 ^ 2 - X.2.1 ^ 2 - X.2.2.normSq

/-- Dieudonne/Sudbery determinant-1 condition for `[[a, b], [c, d]] ∈ SL(2, ℍ)`. -/
def isSL2H (a b c d : Quaternion ℝ) : Prop :=
  a.normSq * d.normSq + b.normSq * c.normSq - 2 * (a * star c * d * star b).re = 1

/-- The four composition-algebra spin homomorphisms `SL(2, ℝ) → SO⁺(2,1)`,
`SL(2, ℂ) → SO⁺(3,1)`, `SL(2, ℝ) × SL(2, ℝ) → SO⁺(2,2)`, and `SL(2, ℍ) → SO⁺(5,1)`
preserve the respective Lorentz quadratic forms, preserve the future time vector `(1, 0, ...)`
(for `ℝ`, `ℂ`, `ℍ`), satisfy multiplicativity (for `ℝ`, `ℂ`, `ℂ(-1)`), and have exact kernels
`{±I}`. -/
theorem main : (∀ g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∀ v : Fin 3 → ℝ, actR (g₁ * g₂) v = actR g₁ (actR g₂ v) ∧ q21 (actR g₁ v) = q21 v ∧ 0 < actR g₁ ![1, 0, 0] 0 ∧ ((∀ w : Fin 3 → ℝ, actR g₁ w = w) ↔ (g₁ : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∨ (g₁ : Matrix (Fin 2) (Fin 2) ℝ) = -1)) ∧ (∀ g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ, ∀ v : Fin 4 → ℝ, actC (g₁ * g₂) v = actC g₁ (actC g₂ v) ∧ q31 (actC g₁ v) = q31 v ∧ 0 < actC g₁ ![1, 0, 0, 0] 0 ∧ ((∀ w : Fin 4 → ℝ, actC g₁ w = w) ↔ (g₁ : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (g₁ : Matrix (Fin 2) (Fin 2) ℂ) = -1)) ∧ (∀ g₁ g₂ h₁ h₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∀ w : Fin 4 → ℝ, actSplit (g₁ * g₂) (h₁ * h₂) w = actSplit g₁ h₁ (actSplit g₂ h₂ w) ∧ q22 (actSplit g₁ h₁ w) = q22 w ∧ ((∀ z : Fin 4 → ℝ, actSplit g₁ h₁ z = z) ↔ ((g₁ : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧ (h₁ : Matrix (Fin 2) (Fin 2) ℝ) = 1) ∨ ((g₁ : Matrix (Fin 2) (Fin 2) ℝ) = -1 ∧ (h₁ : Matrix (Fin 2) (Fin 2) ℝ) = -1))) ∧ (∀ a b c d : Quaternion ℝ, isSL2H a b c d → (∀ X : ℝ × ℝ × Quaternion ℝ, q51 (actH a b c d X) = q51 X) ∧ 0 < (actH a b c d (1, 0, 0)).1 ∧ ((∀ X : ℝ × ℝ × Quaternion ℝ, actH a b c d X = X) ↔ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1))) := by
  sorry

end OMA.S_mo_445326
