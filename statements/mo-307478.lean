import Mathlib

/-!
# Group law for the rational function solutions of A Y² = 4 X³ + a X + b

Source: https://mathoverflow.net/questions/307478

The first question asks for the group structure. As in the discussion of
the Mordell–Weil group in the comments, we take the elliptic case and
include the point at infinity. For the displayed cubic the elliptic case
means A ≠ 0 and a³ + 27 b² ≠ 0. Neither constant nor square A is excluded.
The conclusion requires the group law to agree under an explicit scaling
with the usual elliptic curve law over ℂ(z). Bounds on degrees of generators
are a separate question.
-/

namespace OMA.S_mo_307478
open scoped Classical

abbrev K := RatFunc ℂ

abbrev Solutions (A a b : K) :=
  {p : K × K // A * p.2 ^ 2 = 4 * p.1 ^ 3 + a * p.1 + b}

noncomputable def model (A a b : K) : WeierstrassCurve.Affine K :=
  { a₁ := 0
    a₂ := 0
    a₃ := 0
    a₄ := 4 * A ^ 2 * a
    a₆ := 16 * A ^ 3 * b }

/-- The point at infinity corresponds to none. Each affine solution is
sent to (4AX,4A²Y) on the Weierstrass model. -/
theorem main : ∀ (A : Polynomial ℂ) (a b : ℂ), A ≠ 0 → a ^ 3 + 27 * b ^ 2 ≠ 0 →
    let u := algebraMap (Polynomial ℂ) K A
    let c := algebraMap ℂ K a
    let d := algebraMap ℂ K b
    let W := model u c d
    W.Δ ≠ 0 ∧
      ∃ (_ : AddCommGroup (Option (Solutions u c d))),
        ∃ e : Option (Solutions u c d) ≃+ W.Point,
          e none = 0 ∧ ∀ p : Solutions u c d,
            ∃ h : W.Nonsingular (4 * u * p.val.1) (4 * u ^ 2 * p.val.2),
              e (some p) = .some _ _ h := by
  sorry

end OMA.S_mo_307478
