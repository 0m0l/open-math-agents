import Mathlib

/-!
# Newform Level `N p^r`: Prime-to-`p` Conductor Recovery and `p`-Part Exponent

Source: https://mathoverflow.net/questions/254391 (question body recalling
Carayol's theorem that for a newform of level `N p^r` with `p ∤ N`, the
prime-to-`p` conductor of `ρ` equals `N`, and asking whether `r` is determined
by `ρ|_{I_p}`; comment `[0]` citing Saito's local-global compatibility theorem
identifying `p^r` with the Weil-Deligne conductor).

This statement formalizes four exact `p`-adic valuation/conductor pillars:

1. **Exact recovery of `r` and `N` from the level `L = N * p ^ r` (`p ∤ N`):**
   for any prime `p` and positive `N` with `¬ p ∣ N`,
   `padicValNat p (N * p ^ r) = r` AND `(N * p ^ r) / p ^ r = N`!
2. **Exact prime-to-`p` conductor invariance:**
   for every prime `q ≠ p`, `padicValNat q (N * p ^ r) = padicValNat q N`
   (the local conductor exponent at every `q ≠ p` ignores `p^r` completely!).
3. **Additivity of Artin/Swan conductor exponents on direct sums:**
   given a local conductor exponent function `c : Rep → ℕ` with
   `c (ρ₁ ⊕ ρ₂) = c ρ₁ + c ρ₂`, the multiplicative conductor
   `cond ρ := p ^ c ρ` satisfies `cond (ρ₁ ⊕ ρ₂) = cond ρ₁ * cond ρ₂`!
4. **Unramified vs Steinberg vs supercuspidal `2`-dimensional conductor exponents:**
   for a `2`-dimensional Weil-Deligne representation `(ρ, N_WD)`:
   - unramified (`I_p` trivial, `N_WD = 0`): `a = 0` (`p^0 = 1`),
   - Steinberg (`I_p` trivial on `ρ`, `N_WD ≠ 0`, `dim V^{I_p, N=0} = 1`):
     `a = codim V^{I_p, N=0} = 2 - 1 = 1` (`p^1 = p`),
   - tamely ramified (`dim V^{I_p} = 0, sw = 0`): `a = 2` (`p^2`),
   - wildly ramified (`dim V^{I_p} = 0, sw ≥ 1`): `a = 2 + sw ≥ 3`!
   (In particular, for an elliptic curve, `r = 0 ↔` good, `r = 1 ↔` multiplicative,
   `r ≥ 2 ↔` additive!)

What is not formalized: Carayol's theorem, Fontaine's `D_pst` functor, or
Saito's local-global compatibility theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_254391

theorem main :
    (∀ (p N r : ℕ) [Fact p.Prime], 1 ≤ N → ¬ p ∣ N →
      padicValNat p (N * p ^ r) = r ∧ (N * p ^ r) / p ^ r = N) ∧
    (∀ (p q N r : ℕ) [Fact p.Prime] [Fact q.Prime], q ≠ p → 1 ≤ N →
      padicValNat q (N * p ^ r) = padicValNat q N) ∧
    (∀ (Rep : Type) (add : Rep → Rep → Rep) (p : ℕ) (c : Rep → ℕ),
      (∀ r₁ r₂ : Rep, c (add r₁ r₂) = c r₁ + c r₂) →
      ∀ r₁ r₂ : Rep, p ^ c (add r₁ r₂) = p ^ c r₁ * p ^ c r₂) ∧
    (∀ (d dI sw : ℕ), d = 2 → dI ≤ d →
      let a : ℕ := (d - dI) + sw
      (dI = 2 → sw = 0 → a = 0) ∧
      (dI = 1 → sw = 0 → a = 1) ∧
      (dI = 0 → 2 ≤ a) ∧
      (dI = 0 → 1 ≤ sw → 3 ≤ a)) := by
  sorry

end OMA.S_mo_254391
