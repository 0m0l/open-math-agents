import Mathlib

/-!
# Concentration of Lipschitz functions of negatively associated binary variables

Source: https://arxiv.org/abs/1108.0687 (Conjecture 1.2, latest revision v3: R. Pemantle and
Y. Peres, Concentration of Lipschitz functionals of determinantal and other strong Rayleigh
measures; the question is due to E. Mossel)

The paper defines: the random variables X_1, ..., X_n with values in {0,1} are negatively
associated if E[f g] ≤ E[f] E[g] for every pair f, g of increasing functions on {0,1}^n such
that, for some subset S of {1, ..., n}, f(X_1, ..., X_n) depends only on the values X_i with
i ∈ S and g(X_1, ..., X_n) depends only on the values X_i with i ∉ S. A function
f : {0,1}^n → ℝ is Lipschitz-1 (for the Hamming distance) when |f(x) - f(y)| ≤ 1 whenever
the strings x and y differ in only one position.

Conjecture 1.2. Let X_1, ..., X_n be negatively associated binary-valued random variables, let
f : {0,1}^n → ℝ be Lipschitz-1 and write f_n = f(X_1, ..., X_n). Then the bound
P(f_n - E f_n ≥ a) ≤ exp(-2 a^2 / n) of the independent case (McDiarmid) holds with
exp(-2 a^2 / n) replaced by c_0 exp(-c a^2 / n), for some positive constants c_0 and c.

The paper explains why the exponent must be weakened (n even, X_1, ..., X_{n/2} independent fair
bits, X_{n/2+j} = 1 - X_j, f = X_1 + ... + X_{n/2} - X_{n/2+1} - ... - X_n has tails of order
exp(-a^2 / n)), and proves the bound with c = 1/8 under the strong Rayleigh property, a stronger
hypothesis than negative association.

Conventions:
- c_0 > 0 and c > 0 are absolute constants: they are chosen once, before n, the law, f and a
  (constants depending on n would make the claim trivial on the finite cube).
- Only the joint law of (X_1, ..., X_n) enters the conjecture, so the random vector is replaced
  by its law: a probability vector μ on Fin n → Bool (μ x ≥ 0 and ∑ μ x = 1). Expectation is
  E h = ∑ μ x * h x (expect) and the probability of an event is the sum of μ over it.
- Coordinates are indexed by Fin n = {0, ..., n-1}; the bit 0 is false and 1 is true, so the
  coordinatewise order of {0,1}^n is the product order of Fin n → Bool and increasing (that
  is, nondecreasing) is Monotone.
- f depends only on the coordinates in S is the Mathlib predicate DependsOn f S, read as a
  property of the function on the whole cube, as in Section 2 of the paper; S ranges over all
  subsets of Fin n and g must depend only on the complement Sᶜ.
- Section 2 of the paper restates negative association with nonnegative monotone f and g; on a
  finite space this is the same condition, since adding constants to f and g does not change
  E[f g] - E[f] E[g]. The statement uses the introduction form (all monotone real f and g).
- Lipschitz-1 is hammingDist x y = 1 → |f x - f y| ≤ 1 (Mathlib hammingDist counts the
  coordinates where x and y differ).
- The tail event is f x - E f ≥ a (non-strict, as in the paper), and the bound is asked for
  every real a > 0.
- n ranges over all of ℕ. For n = 0 the cube is one point, so the tail event is empty for a > 0
  and the bound holds whatever value Lean gives to a^2 / 0.

Credit: @cenyejinxi
-/

namespace OMA.S_pemantle_peres_lipschitz_concentration_negative_association

/-- The expectation `E[h(X)] = ∑ x, μ x * h x` when `X` has law `μ` on `{0,1}^n = Fin n → Bool`. -/
noncomputable def expect {n : ℕ} (μ : (Fin n → Bool) → ℝ) (h : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x, μ x * h x

/-- Negative association of the law `μ`: `E[f g] ≤ E[f] E[g]` for all increasing `f` and `g`
such that `f` depends only on the coordinates in `S` and `g` only on those in `Sᶜ`. -/
def NegativelyAssociated {n : ℕ} (μ : (Fin n → Bool) → ℝ) : Prop :=
  ∀ (S : Set (Fin n)) (f g : (Fin n → Bool) → ℝ), Monotone f → Monotone g →
    DependsOn f S → DependsOn g Sᶜ →
      expect μ (fun x => f x * g x) ≤ expect μ f * expect μ g

/-- Lipschitz-1 for the Hamming distance: `|f x - f y| ≤ 1` whenever `x` and `y` differ in
exactly one coordinate. -/
def LipschitzOne {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x y : Fin n → Bool, hammingDist x y = 1 → |f x - f y| ≤ 1

/-- The upper tail `P(f(X) - E f(X) ≥ a)` when `X` has law `μ`. -/
noncomputable def upperTail {n : ℕ} (μ : (Fin n → Bool) → ℝ) (f : (Fin n → Bool) → ℝ)
    (a : ℝ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => a ≤ f x - expect μ f), μ x

theorem main : ∃ c₀ c : ℝ, 0 < c₀ ∧ 0 < c ∧
    ∀ (n : ℕ) (μ : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 →
      NegativelyAssociated μ →
      ∀ f : (Fin n → Bool) → ℝ, LipschitzOne f →
      ∀ a : ℝ, 0 < a →
        upperTail μ f a ≤ c₀ * Real.exp (-c * a ^ 2 / (n : ℝ)) := by
  sorry

end OMA.S_pemantle_peres_lipschitz_concentration_negative_association
