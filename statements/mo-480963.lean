import Mathlib

/-!
# Quadratic Twists Are Not Isomorphic Over the Base Field (Answer to Question (3))

Source: https://mathoverflow.net/q/480963
Location: Comment [1] on the question:
"(3) No, because of quadratic twists this isn't true even for isomorphic curves (degree 1 isogenies)."

Statement:
Part 1 (General quadratic twists over a field `K` with `char K ≠ 2, 3`):
Let `E = ⟨0, 0, 0, a, b⟩ : WeierstrassCurve K` (`y² = x³ + ax + b`) be a nonsingular elliptic curve
(`IsUnit E.Δ`) with `a ≠ 0` and `b ≠ 0` (so `j ≠ 0, 1728`), and let `d : K` be a nonzero non-square.
Let `Ed = ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : WeierstrassCurve K` be its quadratic twist. Then:
- `Ed` is also nonsingular (`IsUnit Ed.Δ`) and has the same `j`-invariant (`Ed.j = E.j`);
- over any field extension `φ : K →+* F` containing a square root `s : F` of `φ d`, there exists
  a `WeierstrassCurve.VariableChange F` sending `Ed.map φ` to `E.map φ`, and an explicit additive
  group isomorphism `(Ed.map φ).toAffine.Point ≃+ (E.map φ).toAffine.Point` given by
  `(x, y) ↦ (s⁻² x, s⁻³ y)`;
- over `K` itself, there is no `WeierstrassCurve.VariableChange K` sending `E` to `Ed`.

Part 2 (Concrete counterexample over `ℚ` and `ℚ(√2)`):
For `E : y² = x³ + 1` and its quadratic twist `E' : y² = x³ + 8` over `ℚ` (`d = 2`, both with
`j = 0`, `Δ(E) = -432 ≠ 0`, `Δ(E') = -27648 ≠ 0`):
- over every field `F` with a ring homomorphism `φ : ℚ →+* F` and `s : F` satisfying `s ^ 2 = 2`
  (in particular `F = ℚ(√2)` or `F = ℝ`), `E'.map φ` is carried to `E.map φ` by a
  `WeierstrassCurve.VariableChange F`, inducing `(E'.map φ).toAffine.Point ≃+ (E.map φ).toAffine.Point`;
- over `ℚ`, no `WeierstrassCurve.VariableChange ℚ` sends `E` to `E'`;
- moreover, `E(ℚ)` contains a point of exact order `3` (namely `(0, 1)`) while `E'(ℚ)` contains
  no point of exact order `3`, so `IsEmpty (E.toAffine.Point ≃+ E'.toAffine.Point)` (hence no
  `ℚ`-rational isomorphism of elliptic curves exists, not even a non-Weierstrass one);
- finally, their reductions mod `13` have unequal point counts (`12 ≠ 16`).

What is not formalized:
Parts (1) and (2) of the question (algorithms and uniform bounds on isogeny classes over number
fields, which depend on Mazur's/Faltings' theorems) and the Galois-descent factorization in the
4th comment (for general separable isogenies `E → E'`). This formalizes the complete negative
answer to part (3) via quadratic twists given in comment [1].

Credit: @yhay81
-/

namespace OMA.S_mo_480963

theorem main :
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
      ∀ (a b d : K), a ≠ 0 → b ≠ 0 → d ≠ 0 → ¬ IsSquare d →
        let E : WeierstrassCurve K := ⟨0, 0, 0, a, b⟩
        let Ed : WeierstrassCurve K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
        ∀ [E.IsElliptic],
          Ed.IsElliptic ∧
          (∀ [Ed.IsElliptic], Ed.j = E.j) ∧
          (∀ (F : Type) [Field F] [DecidableEq F] (φ : K →+* F) (s : F),
            s ^ 2 = φ d →
              (∃ C : WeierstrassCurve.VariableChange F, C • (Ed.map φ) = E.map φ) ∧
              Nonempty ((Ed.map φ).toAffine.Point ≃+ (E.map φ).toAffine.Point)) ∧
          (∀ C : WeierstrassCurve.VariableChange K, C • E ≠ Ed)) ∧
    (let E : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 1⟩
      let E' : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 8⟩
      E.IsElliptic ∧
      E'.IsElliptic ∧
      (∀ [E.IsElliptic] [E'.IsElliptic], E'.j = E.j) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] (φ : ℚ →+* F) (s : F),
        s ^ 2 = 2 →
          (∃ C : WeierstrassCurve.VariableChange F, C • (E'.map φ) = E.map φ) ∧
          Nonempty ((E'.map φ).toAffine.Point ≃+ (E.map φ).toAffine.Point)) ∧
      (∀ C : WeierstrassCurve.VariableChange ℚ, C • E ≠ E') ∧
      (∃ P : E.toAffine.Point, P ≠ 0 ∧ (3 : ℕ) • P = 0) ∧
      (∀ Q : E'.toAffine.Point, Q ≠ 0 → (3 : ℕ) • Q ≠ 0) ∧
      IsEmpty (E.toAffine.Point ≃+ E'.toAffine.Point) ∧
      (1 + (Finset.univ.filter fun p : ZMod 13 × ZMod 13 =>
          p.2 ^ 2 = p.1 ^ 3 + 1).card = 12) ∧
      (1 + (Finset.univ.filter fun p : ZMod 13 × ZMod 13 =>
          p.2 ^ 2 = p.1 ^ 3 + 8).card = 16)) := by
  sorry

end OMA.S_mo_480963
