import OMAReductions.R_oeis_a091592_R1
import Mathlib

/-
Every n with 400 < n <= 406 has a twin-prime pair strictly between n^2 and (n+1)^2.
The leftover is every n > 406.
-/

namespace OMA.R_oeis_a091592_R1_H2_R1

private theorem at_401 :
    ∃ P : ℕ, 401 ^ 2 < P ∧ P + 2 < 401 ^ 2 + 2 * 401 ∧ P.Prime ∧ (P + 2).Prime :=
  ⟨160877, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_402 :
    ∃ P : ℕ, 402 ^ 2 < P ∧ P + 2 < 402 ^ 2 + 2 * 402 ∧ P.Prime ∧ (P + 2).Prime :=
  ⟨161639, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_403 :
    ∃ P : ℕ, 403 ^ 2 < P ∧ P + 2 < 403 ^ 2 + 2 * 403 ∧ P.Prime ∧ (P + 2).Prime :=
  ⟨162527, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_404 :
    ∃ P : ℕ, 404 ^ 2 < P ∧ P + 2 < 404 ^ 2 + 2 * 404 ∧ P.Prime ∧ (P + 2).Prime :=
  ⟨163307, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_405 :
    ∃ P : ℕ, 405 ^ 2 < P ∧ P + 2 < 405 ^ 2 + 2 * 405 ∧ P.Prime ∧ (P + 2).Prime :=
  ⟨164147, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_406 :
    ∃ P : ℕ, 406 ^ 2 < P ∧ P + 2 < 406 ^ 2 + 2 * 406 ∧ P.Prime ∧ (P + 2).Prime :=
  ⟨164837, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem band (n : ℕ) (hgt : 400 < n) (hle : n ≤ 406) :
    ∃ P : ℕ, n ^ 2 < P ∧ P + 2 < n ^ 2 + 2 * n ∧ P.Prime ∧ (P + 2).Prime := by
  have h0 : 401 ≤ n := Nat.succ_le_of_lt hgt
  interval_cases n
  · exact at_401
  · exact at_402
  · exact at_403
  · exact at_404
  · exact at_405
  · exact at_406

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 406 → ∃ P : ℕ, n ^ 2 < P ∧ P + 2 < n ^ 2 + 2 * n ∧ P.Prime ∧ (P + 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 406 < n → ∃ P : ℕ, n ^ 2 < P ∧ P + 2 < n ^ 2 + 2 * n ∧ P.Prime ∧ (P + 2).Prime

theorem H1_holds : H1 := by
  intro n hgt hle
  exact band n hgt hle

theorem main : H1 → H2 → OMA.R_oeis_a091592_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 406
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a091592_R1_H2_R1
