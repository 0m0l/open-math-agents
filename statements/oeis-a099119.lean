import Mathlib

/-!
# OEIS A099119: conjectured maxima for equal Kempner values

Source: https://oeis.org/A099119
Credit: T. D. Noe

The Kempner function `S(k)` is the least positive `m` for which `k` divides
`m!`. The entry records conjectural greatest `k` such that `S(k) = S(k - d)`
with `k > d`. The pairs below are the positive estimates in the entry, with the
first coordinate recording the offset `d`. A zero in the OEIS table means that
no witness was recorded for the offset.
-/

namespace OMA.S_oeis_a099119

/-- The least factorial index whose factorial is a multiple of `k`. -/
noncomputable def kempner (k : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ k ∣ m.factorial}

/-- The recorded positive conjectural maxima, paired with their offsets. -/
def estimates : List (ℕ × ℕ) :=
  [(2, 18), (3, 48), (4, 12), (5, 20), (7, 112), (8, 1800), (9, 45),
   (10, 90), (11, 2475), (12, 48), (13, 5005), (14, 140), (15, 30),
   (16, 24), (17, 69632), (18, 90), (19, 235144), (20, 60), (21, 750), (22, 4950)]

/-- Each positive estimate is attained and bounds every witness at the corresponding offset. -/
theorem main : ∀ pair ∈ estimates,
    IsGreatest {k : ℕ | pair.1 < k ∧ kempner k = kempner (k - pair.1)} pair.2 := by
  sorry

end OMA.S_oeis_a099119
