import Mathlib

/-!
# MathOverflow 75581: irreducibility of a holomorphic germ at nearby points

Source: https://mathoverflow.net/questions/75581
Credit: @mjkang-estrella

The asker reads Proposition 1.1.35 of Huybrechts, *Complex Geometry*, as claiming: if `f` is an
irreducible holomorphic germ at the origin of `ℂⁿ`, then for every point `z` sufficiently close to
the origin the germ of `f` at `z` (in the local ring at `z`) is irreducible. The proof in the book
only gives this off a thin set, and the question asks whether the claim is true or false.

Encoding.
* `ℂⁿ` is `Fin n → ℂ`; a holomorphic germ at `a` is represented by a function `f` with
  `AnalyticAt ℂ f a`, and two functions define the same germ at `a` when they agree on a
  neighbourhood of `a` (`Filter.EventuallyEq (nhds a)`).
* In the local ring of germs at `a`, a germ `g` is a unit exactly when `g a ≠ 0`. So `IrredAt n f a`
  says: `f` is analytic at `a`, `f a = 0` (the germ is not a unit), and whenever `f = g * h` near `a`
  with `g`, `h` analytic at `a`, one of `g`, `h` is a unit (`g a ≠ 0` or `h a ≠ 0`). The zero germ is
  never irreducible under this definition, as it should be.
* At points `z` with `f z ≠ 0` the germ of `f` is a unit and so is never irreducible; the claim is
  only meaningful at the zeros of `f`, and the statement asks for irreducibility at the zeros of `f`
  near the origin (the reading under which the proposition is non-trivial).

`main` is the claim for every `n`. The MathOverflow page has no answer; the claim is false here: the
Whitney umbrella `x² - y² z` on `ℂ³` is irreducible at the origin but splits as
`(x - y √z)(x + y √z)` near every point `(0, 0, c)` with `c > 0`.
-/

namespace OMA.S_mo_75581

/-- `f` defines an irreducible element of the local ring of holomorphic germs at `a`. -/
def IrredAt (n : ℕ) (f : (Fin n → ℂ) → ℂ) (a : Fin n → ℂ) : Prop :=
  AnalyticAt ℂ f a ∧ f a = 0 ∧
    ∀ g h : (Fin n → ℂ) → ℂ, AnalyticAt ℂ g a → AnalyticAt ℂ h a →
      Filter.EventuallyEq (nhds a) f (fun z => g z * h z) → g a ≠ 0 ∨ h a ≠ 0

theorem main : ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ), IrredAt n f 0 →
    Filter.Eventually (fun z => f z = 0 → IrredAt n f z) (nhds 0) := by
  sorry

end OMA.S_mo_75581
