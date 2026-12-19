import Mathlib

/-!
Source: https://mathoverflow.net/questions/429138/a-combinatoric-generalization-of-zeta

The post asks whether the Euler product generalizes to increasing real generators
(r_k). For a sequence with unique products, write (A) for the set of all
finite products (including 1). The proposed identities on a right half-plane
are `∏ₖ (1 - rₖ⁻ˢ)⁻¹ = ∑_{a ∈ A} a⁻ˢ` and
`∏ₖ (1 - rₖ⁻ˢ) = ∑_{a ∈ A} μ(a) a⁻ˢ = 1/f(s)`, where `f` is
the first product and `μ` is defined using the generalized prime factors.

We give sufficient conditions for both identities: the generators exceed 1,
increase to infinity, have unique finite products, and their negative
`c`-th powers are summable for some `c ≥ 0`. Both series converge absolutely
for `Re(s) > c`, so the sums over the set also give the sums in increasing
order. For a family of generators depending on a parameter, the result
applies at each parameter value under these same conditions.
-/
namespace OMA.S_mo_429138

/-- Encode the finite exponent vectors by positive integers using ordinary
prime factorization. The first generator, indexed by zero, replaces 2. -/
noncomputable def productValue (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  n.factorization.prod (fun p e ↦ r (Nat.count Nat.Prime p) ^ e)

/-- The distinct values of all finite products of generators. -/
def productSet (r : ℕ → ℝ) : Set ℝ :=
  Set.range (fun n : ℕ+ ↦ productValue r n)

/-- The Möbius value at a product, through its unique encoded exponent vector. -/
noncomputable def productMoebius (r : ℕ → ℝ)
    (h : Function.Injective (fun n : ℕ+ ↦ productValue r n))
    (a : productSet r) : ℤ :=
  ArithmeticFunction.moebius ((Equiv.ofInjective _ h).symm a : ℕ+)

theorem main : ∀ (r : ℕ → ℝ) (hr : ∀ k, 1 < r k) (hrMono : StrictMono r)
    (hrInf : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hUnique : Function.Injective (fun n : ℕ+ ↦ productValue r n))
    (c : ℝ) (hc : 0 ≤ c) (hDecay : Summable fun k ↦ r k ^ (-c))
    (s : ℂ) (hs : c < s.re),
    let term : productSet r → ℂ := fun a ↦ (a.1 : ℂ) ^ (-s)
    let muTerm : productSet r → ℂ := fun a ↦ (productMoebius r hUnique a : ℂ) * term a
    let zeta := ∑' a, term a
    Summable (fun a ↦ ‖term a‖) ∧ Summable (fun a ↦ ‖muTerm a‖) ∧
      HasProd (fun k ↦ (1 - (r k : ℂ) ^ (-s))⁻¹) zeta ∧
      HasProd (fun k ↦ 1 - (r k : ℂ) ^ (-s)) (∑' a, muTerm a) ∧
      zeta ≠ 0 ∧ (∑' a, muTerm a) = zeta⁻¹ := by
  sorry

end OMA.S_mo_429138
