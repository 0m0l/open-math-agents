import OMAReductions.R_oeis_a182049_R1_H2_R1
import Mathlib

/-!
Soft / Hard split of the pandigital tail for `m > 80`.

* `H1` (Soft): every factorial with `80 < m ≤ 100` is decimal-pandigital. Proved here by
  `interval_cases` + `decide`, same pattern as the `42..80` block in the parent reduction.
* `H2` (Hard): every factorial with `m > 100` is decimal-pandigital. Open asymptotic.
-/

-- Reduction oeis-a182049.R1.H2.R1.H2.R1 of step oeis-a182049.R1.H2.R1.H2
-- Credit: @AaronChapman

namespace OMA.R_oeis_a182049_R1_H2_R1_H2_R1

private theorem pandigital_81_100 {m : ℕ} (h80 : 80 < m) (h100 : m ≤ 100) :
    ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 (Nat.factorial m) := by
  interval_cases m <;> decide

/-- Finite Soft range: pandigital for `80 < m ≤ 100`. -/
def H1 : Prop :=
  ∀ m : ℕ, 80 < m → m ≤ 100 → ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 (Nat.factorial m)

/-- Open Hard tail: pandigital for every `m > 100`. -/
def H2 : Prop :=
  ∀ m : ℕ, 100 < m → ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 (Nat.factorial m)

theorem H1_holds : H1 := by
  intro m h80 h100
  exact pandigital_81_100 h80 h100

theorem main : H1 → H2 → OMA.R_oeis_a182049_R1_H2_R1.H2 := by
  intro hSoft hHard m hm d hd
  rcases le_or_gt m 100 with hle | hgt
  · exact hSoft m (by omega) hle d hd
  · exact hHard m hgt d hd

end OMA.R_oeis_a182049_R1_H2_R1_H2_R1

-- retrigger check-proof
