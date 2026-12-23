import Mathlib

/-!
# The divided powers `p^n / n!` are `p`-adically null for `p ≠ 2`, and those of `2` are not

Source: https://mathoverflow.net/questions/241773, comments on the question by Keerthi Madapusi:
"The PD structure is given simply by the usual divided powers on multiples of `p` (i.e.
`p ↦ p^n/n!`). When `p ≠ 2`, these divided powers tend to `0`, i.e. they're topologically
nilpotent. When `p = 2`, then the same is true for divided powers of `4`", and "If `p = 2`, there
is an issue because the divided powers of `2` are not nilpotent".
Credit: @yhay81

These valuation facts are stated here in `ℚ` with the `p`-adic valuation `padicValRat p`
(a rational number tends to `0` `p`-adically exactly when its `p`-adic valuation tends to `+∞`):
(i) for every prime `p ≠ 2`, `v_p(p^n / n!) → ∞`; (ii) `v_2(4^n / n!) → ∞`; (iii) the divided
powers of `2` do not tend to `0`: `v_2(2^(2^k) / (2^k)!) = 1` for every `k`, and
`v_2(2^n / n!)` does not tend to `∞`.

Not stated here: the Grothendieck–Messing application and the question itself (lifting
quasi-isogenies of `p`-divisible groups).
-/

namespace OMA.S_mo_241773

open Filter

/-- Divided powers of `p` (for `p ≠ 2`) and of `4` tend to `0` `p`-adically, those of `2` do not. -/
theorem main :
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      Tendsto (fun n : ℕ => padicValRat p ((p : ℚ) ^ n / (n.factorial : ℚ))) atTop atTop) ∧
    Tendsto (fun n : ℕ => padicValRat 2 ((4 : ℚ) ^ n / (n.factorial : ℚ))) atTop atTop ∧
    (∀ k : ℕ, padicValRat 2 ((2 : ℚ) ^ (2 ^ k) / ((2 ^ k).factorial : ℚ)) = 1) ∧
    ¬ Tendsto (fun n : ℕ => padicValRat 2 ((2 : ℚ) ^ n / (n.factorial : ℚ))) atTop atTop := by
  sorry

end OMA.S_mo_241773
