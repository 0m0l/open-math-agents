import OMAStatements.S_mo_514194

/-!
# Reduction of `mo-514194`

Splits the five series identities into four independent hypotheses (`H1`, `H2`, `H3`, and `H4` combining the last two).
-/

namespace OMA.R_mo_514194_R1

open OMA.S_mo_514194

/-- First series identity (`1920 / π^2`). -/
def H1 : Prop :=
  SeriesEquals (fun n =>
    ((3 * n).factorial : ℝ) * (5 * n).factorial /
      (2 ^ (15 * n) * (2 * n).factorial * (n.factorial : ℝ) ^ 6) *
      (6671 * (n : ℝ) ^ 3 + 5278 * (n : ℝ) ^ 2 + 1185 * n + 90) / (2 * n + 1))
    (1920 / Real.pi ^ 2)

/-- Second series identity (`360 / π^2`). -/
def H2 : Prop :=
  SeriesEquals (fun n =>
    ((4 * n).factorial : ℝ) * (5 * n).factorial /
      (2 ^ (10 * n) * 3 ^ (5 * n) * ((2 * n).factorial : ℝ) ^ 2 *
        (n.factorial : ℝ) ^ 5) *
      (2924 * (n : ℝ) ^ 3 + 2247 * (n : ℝ) ^ 2 + 445 * n + 30) / (2 * n + 1))
    (360 / Real.pi ^ 2)

/-- Third series identity (`16807 / π^2`). -/
def H3 : Prop :=
  SeriesEquals (fun n =>
    ((8 * n).factorial : ℝ) /
      (7 ^ (8 * n) * ((2 * n).factorial : ℝ) ^ 2 * (n.factorial : ℝ) ^ 4) *
      (209610 * (n : ℝ) ^ 3 + 149637 * (n : ℝ) ^ 2 + 25824 * n + 1440) / (2 * n + 1))
    (16807 / Real.pi ^ 2)

/-- Fourth and fifth series identities. -/
def H4 : Prop :=
  SeriesEquals (fun n =>
    ((12 * n).factorial : ℝ) /
      (33 ^ (6 * n) * (6 * n).factorial * (2 * n).factorial * (n.factorial : ℝ) ^ 4) *
      (534060 * (n : ℝ) ^ 3 + 363222 * (n : ℝ) ^ 2 + 51776 * n + 2240) / (2 * n + 1))
    (3993 * Real.sqrt 33 / Real.pi ^ 2) ∧
  SeriesEquals (fun n =>
    b n * (8210 * (n : ℝ) ^ 2 + 5095 * n + 1014) * (-1 / 243 : ℝ) ^ n)
    (13851 / (2 * Real.pi ^ 2))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_514194.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_mo_514194_R1
