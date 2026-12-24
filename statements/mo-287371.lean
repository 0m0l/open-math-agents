import Mathlib

/-!
# Chern Classes vs Chern Character in the Lichtenbaum-Quillen Conjecture

Source: https://mathoverflow.net/q/287371 (question body asking whether the
Lichtenbaum-Quillen isomorphism `K_{2r-k}(𝒪) ⊗ ℤ_ℓ ≅ H^k(Spec 𝒪[1/ℓ]; ℤ_ℓ(r))`
is induced by the Chern class `c_{r,k}` or by the Chern character `ch_{r,k}`,
noting that rationally they agree up to a scalar while integrally they differ).

This statement formalizes four exact algebraic/arithmetic pillars explaining
the exact integral relation between `c_r` and `ch_r` for `r ≥ 1` and odd/general
primes `ℓ`:

1. Exact relation on primitive (`c_1 = ... = c_{r-1} = 0`) classes:
   Newton's identity gives `p_r = (-1)^{r-1} r c_r`, so
   `ch_r = p_r / r! = (-1)^{r-1} c_r / (r - 1)!`, equivalently
   `((r - 1).factorial : ℤ) * ch_r = (-1) ^ (r - 1) * c_r`.
   Check in degrees `r = 1, 2, 3, 4`:
   - `r = 1`: `ch_1 = c_1`,
   - `r = 2`: `ch_2 = (c_1^2 - 2 c_2) / 2`, so at `c_1 = 0`, `ch_2 = -c_2`,
   - `r = 3`: `ch_3 = (c_1^3 - 3 c_1 c_2 + 3 c_3) / 6`, so at `c_1 = c_2 = 0`, `2 ch_3 = c_3`,
   - `r = 4`: `ch_4 = (c_1^4 - 4 c_1^2 c_2 + 4 c_1 c_3 + 2 c_2^2 - 4 c_4) / 24`, so at `c_1 = c_2 = c_3 = 0`, `6 ch_4 = -c_4`.
2. Exact prime-divisibility criterion for `(r - 1)!`:
   for every prime `ℓ` and `r ≥ 1`, `ℓ ∣ (r - 1).factorial ↔ ℓ < r`.
3. Exact `ℓ`-adic unit vs integral obstruction:
   - whenever `ℓ ≥ r`, `((r - 1).factorial : ZMod ℓ)` is a unit in `ZMod ℓ` (and
     `padicValNat ℓ (r - 1).factorial = 0`), so `c_r` and `ch_r` differ by an
     `ℓ`-adic unit;
   - whenever `ℓ < r` (for example `ℓ = 3, r = 4` where `3! = 6 ≡ 0 (mod 3)`),
     `((r - 1).factorial : ZMod ℓ) = 0`, forcing `((-1)^(r-1) * c_r : ZMod ℓ) = 0`
     for every integral `ch_r`.
4. Exact Newton-Girard power-sum identity for `p_1, p_2, p_3, p_4` in terms of
   elementary symmetric polynomials `e_1, e_2, e_3, e_4` of 4 roots `t_1, t_2, t_3, t_4`.

What is not formalized: Voevodsky-Rost norm residue isomorphism, étale
cohomology of `𝒪[1/ℓ]`, or Quillen-Lichtenbaum K-theory maps.

Credit: @yhay81
-/

namespace OMA.S_mo_287371

theorem main :
    (∀ (r : ℕ) (ℓ : ℕ), 1 ≤ r → Nat.Prime ℓ →
      (ℓ ∣ (r - 1).factorial ↔ ℓ < r)) ∧
    (∀ (r ℓ : ℕ), 1 ≤ r → Nat.Prime ℓ →
      (r ≤ ℓ → IsUnit (((r - 1).factorial : ℕ) : ZMod ℓ) ∧ padicValNat ℓ (r - 1).factorial = 0) ∧
      (ℓ < r → (((r - 1).factorial : ℕ) : ZMod ℓ) = 0)) ∧
    (∀ (t₁ t₂ t₃ t₄ : ℚ),
      let e₁ := t₁ + t₂ + t₃ + t₄
      let e₂ := t₁ * t₂ + t₁ * t₃ + t₁ * t₄ + t₂ * t₃ + t₂ * t₄ + t₃ * t₄
      let e₃ := t₁ * t₂ * t₃ + t₁ * t₂ * t₄ + t₁ * t₃ * t₄ + t₂ * t₃ * t₄
      let e₄ := t₁ * t₂ * t₃ * t₄
      let p₂ := t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2
      let p₃ := t₁ ^ 3 + t₂ ^ 3 + t₃ ^ 3 + t₄ ^ 3
      let p₄ := t₁ ^ 4 + t₂ ^ 4 + t₃ ^ 4 + t₄ ^ 4
      (p₂ = e₁ ^ 2 - 2 * e₂) ∧
      (p₃ = e₁ ^ 3 - 3 * e₁ * e₂ + 3 * e₃) ∧
      (p₄ = e₁ ^ 4 - 4 * e₁ ^ 2 * e₂ + 4 * e₁ * e₃ + 2 * e₂ ^ 2 - 4 * e₄) ∧
      (e₁ = 0 → p₂ / 2 = -e₂) ∧
      (e₁ = 0 → e₂ = 0 → 2 * (p₃ / 6) = e₃) ∧
      (e₁ = 0 → e₂ = 0 → e₃ = 0 → 6 * (p₄ / 24) = -e₄)) ∧
    (∀ (r : ℕ) (cr chr : ℚ), 1 ≤ r →
      chr = (-1 : ℚ) ^ (r - 1) * cr / ((r - 1).factorial : ℚ) →
      ((r - 1).factorial : ℚ) * chr = (-1 : ℚ) ^ (r - 1) * cr ∧
      (r.factorial : ℚ) * chr = (-1 : ℚ) ^ (r - 1) * (r : ℚ) * cr) := by
  sorry

end OMA.S_mo_287371
