import Mathlib

/-!
# Quasi-invariant bump functions with an eigencharacter, G = GL_2(R)
Source: https://mathoverflow.net/questions/486996

The asker recalls that for a semisimple `X` in the Lie algebra of a reductive group `G` and an
invariant open neighbourhood `Omega` there is a `G`-invariant smooth bump function (equal to `1` near
`X`, supported in `Omega`), and asks whether one can also build a smooth `f` with
`f (g X g^-1) = eta g * f X` for a unitary character `eta`, still equal to `1` near `X` with support
in `Omega` (the bound `0 <= f <= 1` has to be read as `|f| <= 1` once `eta` is not positive).

We settle the question completely for `G = GL_2(R)`, `eta = sign (det)`, acting on
`Lie G = M_2(R)` by conjugation. Write `Delta X = (X00 - X11)^2 + 4 X01 X10 = tr^2 - 4 det`.
(1) `eta` is a unitary character.
(2) NO: if `X` is scalar or has two distinct real eigenvalues (`Delta X > 0`), then there is no
    quasi-invariant `f` (not even a non-smooth one) that equals `1` near `X`: the obstruction is
    that `eta` is non-trivial on the centralizer of `X`.
(3) YES: if `X` is elliptic (`Delta X < 0`; then `eta` is trivial on the centralizer of `X`), then
    for every invariant open neighbourhood `Omega` of `X` there is a smooth quasi-invariant
    `f` with `|f| <= 1`, `f = 1` near `X` and `tsupport f` inside `Omega`.
-/

open scoped Matrix.Norms.Elementwise ContDiff

namespace OMA.S_mo_486996

/-- The sign-of-determinant character of `GL_2(R)`. -/
noncomputable def eta (g : GL (Fin 2) ℝ) : ℂ := if 0 < g.val.det then 1 else -1

/-- `f` is quasi-invariant with eigencharacter `eta` for the conjugation action on `M_2(R)`. -/
def QuasiInv (f : Matrix (Fin 2) (Fin 2) ℝ → ℂ) : Prop :=
  ∀ (g : GL (Fin 2) ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ), f (g.val * X * (g⁻¹).val) = eta g * f X

/-- The discriminant `tr^2 - 4 det` of a `2 x 2` matrix. -/
def disc (X : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (X 0 0 - X 1 1) ^ 2 + 4 * X 0 1 * X 1 0

theorem main :
    ((∀ g h : GL (Fin 2) ℝ, eta (g * h) = eta g * eta h) ∧ (∀ g : GL (Fin 2) ℝ, ‖eta g‖ = 1)) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℝ, (0 < disc X ∨ ∃ r : ℝ, X = r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) →
      ¬ ∃ f : Matrix (Fin 2) (Fin 2) ℝ → ℂ, QuasiInv f ∧ ∀ᶠ Y in nhds X, f Y = 1) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℝ, disc X < 0 →
      ∀ Ω : Set (Matrix (Fin 2) (Fin 2) ℝ), IsOpen Ω → X ∈ Ω →
        (∀ (g : GL (Fin 2) ℝ) (Y : Matrix (Fin 2) (Fin 2) ℝ), Y ∈ Ω → g.val * Y * (g⁻¹).val ∈ Ω) →
        ∃ f : Matrix (Fin 2) (Fin 2) ℝ → ℂ, QuasiInv f ∧ ContDiff ℝ ∞ f ∧
          (∀ᶠ Y in nhds X, f Y = 1) ∧ (∀ Y, ‖f Y‖ ≤ 1) ∧ tsupport f ⊆ Ω) := by
  sorry

end OMA.S_mo_486996
