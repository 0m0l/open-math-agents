import Mathlib

/-!
# Tame ramification does not force the reduction to be separable
Source: https://mathoverflow.net/questions/368239

Setting of the question: `K` a local field with ring of integers `O`, residue characteristic `p`;
`φ : P^1_K → P^1_K` a finite separable morphism, all of whose ramification indices are prime to `p`
(tame), extended to `Φ = [P : Q] : P^1_O → P^1_O` with `P, Q ∈ O[t]`, and `φ̄ = [P̄ : Q̄]` the
reduction, assumed nonconstant (that is `P̄, Q̄` coprime, not both constant).
The asker wonders whether `φ̄` is then automatically separable, and asks for an example if not.

The claim below answers NO, with `K = Q_p`, `p` odd: there are `P, Q ∈ Z_p[t]` such that
* `[P̄ : Q̄]` is a genuine morphism with nonconstant reduction (`P̄, Q̄` coprime, one nonconstant);
* `φ = P/Q` is separable (nonzero differential) and `P, Q` are coprime over `K̄`;
* every ramification index of `φ` at every point of `P^1(K̄)` (finite points via `ramIdx`, and the
  point at infinity via the reflected polynomials at `0`) is prime to `p`;
* nevertheless `φ̄` is inseparable (`P̄' Q̄ - P̄ Q̄' = 0`).
(The example is `P = t^p + p t`, `Q = 1 + p t`, with `φ̄ = t^p`.)
-/

open Polynomial

namespace OMA.S_mo_368239

open scoped Classical in
/-- Ramification index at `x` of the rational function `P/Q` (with `P, Q` coprime), i.e. of the
morphism `[P : Q]`: the order of vanishing of `φ - φ(x)` at a point where `φ` is finite, and the
order of the pole at a pole. -/
noncomputable def ramIdx {F : Type*} [Field F] (P Q : F[X]) (x : F) : ℕ :=
  if Q.eval x ≠ 0 then (C (Q.eval x) * P - C (P.eval x) * Q).rootMultiplicity x
  else Q.rootMultiplicity x

/-- Coefficientwise image in `K̄ = AlgebraicClosure Q_p`. -/
noncomputable def toKbar (p : ℕ) [Fact p.Prime] (P : ℤ_[p][X]) : (AlgebraicClosure ℚ_[p])[X] :=
  P.map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp PadicInt.Coe.ringHom)

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∃ P Q : ℤ_[p][X],
      IsCoprime (P.map PadicInt.toZMod) (Q.map PadicInt.toZMod) ∧
      0 < max (P.map PadicInt.toZMod).natDegree (Q.map PadicInt.toZMod).natDegree ∧
      IsCoprime (toKbar p P) (toKbar p Q) ∧
      derivative (toKbar p P) * toKbar p Q - toKbar p P * derivative (toKbar p Q) ≠ 0 ∧
      (∀ x : AlgebraicClosure ℚ_[p], ¬ p ∣ ramIdx (toKbar p P) (toKbar p Q) x) ∧
      ¬ p ∣ ramIdx (reflect (max (toKbar p P).natDegree (toKbar p Q).natDegree) (toKbar p P))
        (reflect (max (toKbar p P).natDegree (toKbar p Q).natDegree) (toKbar p Q)) 0 ∧
      derivative (P.map PadicInt.toZMod) * Q.map PadicInt.toZMod
        - P.map PadicInt.toZMod * derivative (Q.map PadicInt.toZMod) = 0 := by
  sorry

end OMA.S_mo_368239
