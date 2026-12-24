import Mathlib

/-!
# Hecke Prime-Power Recurrence and Atkin-Swinnerton-Dyer Mod-`p^{k-1}` Congruence

Source: https://mathoverflow.net/questions/104535 (question body on `p`-adic
modular forms and Atkin-Swinnerton-Dyer congruences for non-congruence
subgroups; answer `[1]` recalling the Scholl/ASD `2d`-step congruence with
`A_0 = 1, A_{2d} = p^{(k-1)d}`).

This statement formalizes four exact algebraic/congruence pillars for the
degree-`1` (`d = 1`) Hecke/ASD recurrence `a_{r+2} = t * a_{r+1} - q * a_r`:

1. **Exact Schur/Satake closed form `∑_{j=0}^r α^j β^{r-j}`.**
2. **Atkin-Swinnerton-Dyer congruence `q ∣ a_r - t^r` for all `r : ℕ`.**
3. **Multiplicative congruence `q ∣ a_{r+s} - a_r * a_s` for all `r, s : ℕ`.**
4. **Ordinary persistence: `p ∤ t → p ∤ a_r` for `q = p^m` (`m ≥ 1`).**

What is not formalized: non-congruence subgroups of `SL_2(ℤ)`, Scholl's
de Rham cohomology realization, or Coleman overconvergent modular forms.

Credit: @yhay81
-/

namespace OMA.S_mo_104535

/-- Hecke prime-power recurrence sequence `a_0 = 1, a_1 = t, a_{r+2} = t * a_{r+1} - q * a_r`. -/
def heckeSeq {R : Type} [CommRing R] (t q : R) : ℕ → R
  | 0 => 1
  | 1 => t
  | r + 2 => t * heckeSeq t q (r + 1) - q * heckeSeq t q r

theorem main :
    (∀ (R : Type) [CommRing R] (α β : R) (r : ℕ),
      heckeSeq (α + β) (α * β) r = ∑ j ∈ Finset.range (r + 1), α ^ j * β ^ (r - j)) ∧
    (∀ (t q : ℤ) (r : ℕ), q ∣ heckeSeq t q r - t ^ r) ∧
    (∀ (t q : ℤ) (r s : ℕ), q ∣ heckeSeq t q (r + s) - heckeSeq t q r * heckeSeq t q s) ∧
    (∀ (p m : ℕ), p.Prime → 1 ≤ m → ∀ (t : ℤ), ¬ ((p : ℤ) ∣ t) →
      ∀ r : ℕ, ¬ ((p : ℤ) ∣ heckeSeq t ((p : ℤ) ^ m) r)) := by
  sorry

end OMA.S_mo_104535
