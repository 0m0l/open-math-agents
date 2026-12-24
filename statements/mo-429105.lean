import Mathlib

namespace OMA.S_mo_429105

namespace EllipticOrders

open Classical in
/-- Count infinity and the affine solutions grouped by x. Only evaluated
at primes of good reduction in the counting problems below. -/
noncomputable def orderAt (E : WeierstrassCurve ℤ) (p : ℕ) : ℕ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    let W := (E.map (Int.castRingHom (ZMod p))).toAffine
    1 + ∑ x : ZMod p, (Finset.univ.filter fun y => W.Equation x y).card
  else 0

/-- Use any integral Weierstrass model of the rational elliptic curve.
For a global minimal model this selects exactly the good primes up to B. -/
noncomputable def good (E : WeierstrassCurve ℤ) (B : ℕ) : Finset ℕ :=
  (Finset.range (B + 1)).filter fun p => p.Prime ∧ ¬ (p : ℤ) ∣ E.Δ

/-- A positive answer to Kowalski, Analytic problems for elliptic curves,
Question 4.11 (4.13). The bound on multiplicities of a single group order
is uniform in the cutoff X and the positive order n. -/
def MultiplicityConjecture (E : WeierstrassCurve ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → ∀ X : ℕ,
    (((good E X).filter fun p => orderAt E p = n).card : ℝ) ≤ K * (n : ℝ) ^ ε

end EllipticOrders

open EllipticOrders

/-- Conditional large-modulus bound uniform in all residues and positive
moduli. For b comparable to √B it gives O_E,ε(B^(1/2+ε)), without claiming
the sharper suggested Galois-density estimate. -/
theorem main : ∀ E : WeierstrassCurve ℤ, E.Δ ≠ 0 → MultiplicityConjecture E →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ B b a : ℕ, 0 < B → 0 < b →
    (((good E B).filter fun p => orderAt E p ≡ a [MOD b]).card : ℝ) ≤
      C * (1 + (B : ℝ) / b) * (B : ℝ) ^ ε := by sorry

end OMA.S_mo_429105
