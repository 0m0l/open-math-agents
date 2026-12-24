import OMAReductions.R_oeis_a240775_R1

-- Previous proof credited @7fff-zip (#188025); shortened by @cgaray using Claude Code.

/-!
Erdős–Straus for `n ≡ 2, 3 (mod 5)` (Mordell-type identities).

Writing `Sol n` for `∃ x y z > 0, 4 / n = 1/x + 1/y + 1/z`:
* `n = 2 k`: `4 / (2 k) = 1/k + 1/(2k) + 1/(2k)`;
* `n = 4 k + 3`: `4 / n = 1/(k+1) + 1/(2n(k+1)) + 1/(2n(k+1))`;
* `n = 8 k + 5`: `4 / n = 1/(2(k+1)) + 1/(n(k+1)) + 1/(2n(k+1))`;
* `n = 40 j + 17` (the case `n ≡ 1 (mod 8)`, `n ≡ 2 (mod 5)`):
  `4 / n = 1/(5(2j+1)) + 1/(2n(2j+1)) + 1/(10n(2j+1))`;
* `n = 40 j + 33` (the case `n ≡ 1 (mod 8)`, `n ≡ 3 (mod 5)`):
  `4 / n = 1/(10(j+1)) + 1/(2n(j+1)) + 1/(5n(j+1))`.
An odd `n` is `3 (mod 4)`, `5 (mod 8)` or `1 (mod 8)`, and with `n ≡ 2, 3 (mod 5)` the last case
is `17` or `33 (mod 40)`. The first three identities are the lemmas `sol_even`, `sol_mod4`,
`sol_mod8` of reductions/oeis-a240775.R1.lean (used directly); the two mod 40 identities are new.
-/

namespace OMA.P_oeis_a240775_R1_H1

lemma s_mod40a (j : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / ((40 * j + 17 : ℕ) : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  refine ⟨5 * (2 * j + 1), 2 * (40 * j + 17) * (2 * j + 1), 10 * (40 * j + 17) * (2 * j + 1),
    by positivity, by positivity, by positivity, ?_⟩
  push_cast
  field_simp
  ring

lemma s_mod40b (j : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / ((40 * j + 33 : ℕ) : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  refine ⟨10 * (j + 1), 2 * (40 * j + 33) * (j + 1), 5 * (40 * j + 33) * (j + 1),
    by positivity, by positivity, by positivity, ?_⟩
  push_cast
  field_simp
  ring

end OMA.P_oeis_a240775_R1_H1

open OMA.P_oeis_a240775_R1_H1 OMA.R_oeis_a240775_R1 in
theorem OMA.solution : OMA.R_oeis_a240775_R1.H1 := by
  intro n hn h5
  by_cases c2 : n % 2 = 0
  · rw [show n = 2 * (n / 2) by omega]; exact sol_even (n / 2) (by omega)
  by_cases c4 : n % 4 = 3
  · rw [show n = 4 * (n / 4) + 3 by omega]; exact sol_mod4 (n / 4)
  by_cases c8 : n % 8 = 5
  · rw [show n = 8 * (n / 8) + 5 by omega]; exact sol_mod8 (n / 8)
  rcases h5 with h5 | h5
  · rw [show n = 40 * (n / 40) + 17 by omega]; exact s_mod40a (n / 40)
  · rw [show n = 40 * (n / 40) + 33 by omega]; exact s_mod40b (n / 40)
