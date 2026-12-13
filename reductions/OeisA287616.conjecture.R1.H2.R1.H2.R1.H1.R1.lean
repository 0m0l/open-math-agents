import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1

/-! Split the remaining all-odd descent with a good heptagonal coordinate by the
relative size of `u` and `v`.

When `u < v` the middle-coordinate move `(u, v) ↦ ((u + v) / 2, (3 * u - v) / 2)`
keeps the defect count and lowers the coordinate sum, so the rank drops; this is
the first hypothesis. The case `v ≤ u` is left to the second hypothesis.

`context`, `score`, `rank` and `improvement` restate the private definitions of the
parent reduction with the same bodies; `main` relates them by definitional equality. -/

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1

/-- The hypotheses on the starting representation, as in the parent step. -/
private def context (n u v w : ℕ) : Prop :=
  15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23 ∧ u.gcd (v.gcd w) = 1 ∧
    u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1 ∧ w % 10 = 1 ∧ v % 6 ≠ 1 ∧
    ¬ (v % 6 = 5 ∧ (u % 4 ≠ v % 4 ∨ 3 * u < v))

/-- The defect count of the parent reduction. -/
private def score (u v w : ℕ) : ℕ :=
  let odd := u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1
  let badV := if odd ∧ v % 6 = 1 then 0 else 1
  let badW := if odd ∧ w % 10 = 1 then 0 else 1
  let regretV := if odd ∧ u % 4 ≠ v % 4 then 0 else badV
  let regretW := if (u + w) % 3 = 0 then 0 else badW
  let evenPenalty := if odd then 0 else 2
  5 * (badV + badW) + regretV + regretW + evenPenalty

/-- The lexicographic rank of the parent reduction, encoded as one natural number. -/
private def rank (n u v w : ℕ) : ℕ :=
  score u v w * (3 * (120 * n + 23) + 1) + u + v + w

/-- A primitive representation of the same number with a strictly smaller rank. -/
private def improvement (n u v w : ℕ) : Prop :=
  ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
    x.gcd (y.gcd z) = 1 ∧ rank n x y z < rank n u v w

/-- The first coordinate is the smaller one. -/
def H1 : Prop :=
  ∀ n u v w : ℕ, context n u v w → u < v → improvement n u v w

/-- The first coordinate is at least the middle one. -/
def H2 : Prop :=
  ∀ n u v w : ℕ, context n u v w → v ≤ u → improvement n u v w

theorem main : H1 → H2 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n u v w hq hp ho hw hv hm
  have hctx : context n u v w := ⟨hq, hp, ho.1, ho.2.1, ho.2.2, hw, hv, hm⟩
  rcases Nat.lt_or_ge u v with h | h
  · obtain ⟨x, y, z, hq', hp', hlt'⟩ := h1 n u v w hctx h
    refine ⟨x, y, z, hq', hp', ?_⟩
    show rank n x y z < rank n u v w
    exact hlt'
  · obtain ⟨x, y, z, hq', hp', hlt'⟩ := h2 n u v w hctx h
    refine ⟨x, y, z, hq', hp', ?_⟩
    show rank n x y z < rank n u v w
    exact hlt'

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1
