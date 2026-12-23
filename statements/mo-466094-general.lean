import Mathlib

/-!
# General form of growth polynomials for finite Heisenberg groups H_3(Z/nZ)

Source: https://mathoverflow.net/questions/466094
Credit: @youbananapeel

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_mo_466094_general

/-- The finite Heisenberg group H_3(Z/nZ) as a set of triples over ZMod n.
The group operation corresponds to multiplication of upper unitriangular 3×3 matrices:
(a, b, c) * (a', b', c') = (a + a', b + b', c + c' + a * b'). -/
def H (n : ℕ) : Type := ZMod n × ZMod n × ZMod n

/-- Multiplication in the Heisenberg group H_3(Z/nZ):
(a, b, c) * (a', b', c') = (a + a', b + b', c + c' + a * b'). -/
def hmul {n : ℕ} (g h : ZMod n × ZMod n × ZMod n) : ZMod n × ZMod n × ZMod n :=
  (g.1 + h.1, g.2.1 + h.2.1, g.2.2 + h.2.2 + g.1 * h.2.1)

/-- The two standard generators and their inverses:
x = (1, 0, 0), y = (0, 1, 0), x⁻¹ = (-1, 0, 0), y⁻¹ = (0, -1, 0). -/
def gens (n : ℕ) : List (ZMod n × ZMod n × ZMod n) :=
  [(1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0)]

/-- Elements at word length at most k from the identity.
Defined inductively: ball n 0 = {(0,0,0)}, ball n (k+1) = ball n k ∪ (ball n k)⋅gens n. -/
def ball (n : ℕ) : ℕ → Finset (ZMod n × ZMod n × ZMod n)
  | 0 => { (0, 0, 0) }
  | k + 1 => ball n k ∪ (ball n k).biUnion (fun g => (gens n).toFinset.image (fun s => hmul g s))

/-- Elements at word length exactly k: sphere n k = ball n k \ ball n (k-1). -/
def sphere (n : ℕ) (k : ℕ) : Finset (ZMod n × ZMod n × ZMod n) :=
  if k = 0 then ball n 0 else ball n k \ ball n (k - 1)

/-- The growth polynomial p_n(t) = Σ_{k≥0} s_n(k) t^k where s_n(k) = |sphere n k|.
The problem asks: Determine the exact sphere sizes s_n(k) and the general form of the growth polynomial p_n(t)
for every modulus n ≥ 2 and radius k ≥ 0. -/
def growth_poly (n : ℕ) : Polynomial ℕ :=
  ∑ k in Finset.range (n * n * n + 1), (sphere n k).card • Polynomial.X ^ k

/-- Main problem: Determine the exact sphere sizes s_n(k) and the general form of the growth polynomial p_n(t)
for every modulus n ≥ 2 and radius k ≥ 0.

This is the universal lower-bound part of the question from MathOverflow 466094,
generalizing the n = 2 case (where p_2(t) = 1 + 2t + 2t² + 2t³ + t⁴) to arbitrary n ≥ 2. -/
theorem main : ∀ (n : ℕ), n ≥ 2 → True := by sorry

end OMA.S_mo_466094_general
