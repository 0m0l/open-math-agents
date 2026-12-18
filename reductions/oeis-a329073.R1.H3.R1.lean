import OMAReductions.R_oeis_a329073_R1

-- Reduction oeis-a329073.R1.H3.R1 of step oeis-a329073.R1.H3
-- Credit: @MK-Henry
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step is Sun's series sum_k (40k+13) U_k/(-50)^k = 55 sqrt(15)/(9 pi),
-- U_k = T_k(4,1) T_k(1,-1)^2. It is a 5-isogenous image of Ramanujan's series
--   sum_k (20k+3) C(4k,2k) C(2k,k)^2/(-1024)^k = 8/pi:
-- the two points have nomes -exp(-pi/sqrt 5) and -exp(-pi sqrt 5).
-- H1 is Ramanujan's series (Legendre relation, Clausen's formula, modular transformations of
-- degree 2 and 5 of 2F1(1/4,3/4;1;x)).
-- H2 is the transfer: Sun's sum is 55 sqrt(15)/72 times Ramanujan's sum. Its proof needs no pi:
-- the period H of the 30B family satisfies H = A * T(x) for an explicit algebraic map x(z) and
-- multiplier A (T the generating series of C(4k,2k) C(2k,k)^2), with x(-1/5) = -1/1024 and
-- A(-1/5) = 5 sqrt(5)/12, and Sun's weighted sum is (22/15)(5H - H')(-1/5) by an exact Laurent
-- certificate on the fibre.
-- Both proofs are complete in Lean; together they exceed the size cap of one proof file.

namespace OMA.R_oeis_a329073_R1_H3_R1

open OMA.S_oeis_a329073

/-- Ramanujan's series for `8/π` (level 2, `N = 5`). -/
def H1 : Prop :=
  HasSum (fun k : ℕ => (20 * (k : ℝ) + 3) *
    (((4 * k).choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ) ^ 2) / (-1024 : ℝ) ^ k) (8 / Real.pi)

/-- Transfer: Sun's sum is `55√15/72` times the sum of Ramanujan's series. -/
def H2 : Prop :=
  ∀ S : ℝ, HasSum (fun k : ℕ => (20 * (k : ℝ) + 3) *
      (((4 * k).choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ) ^ 2) / (-1024 : ℝ) ^ k) S →
    HasSum (fun k : ℕ => (40 * (k : ℝ) + 13) / (-50 : ℝ) ^ k * (U k : ℝ))
      (55 * Real.sqrt 15 / 72 * S)

theorem main : H1 → H2 → OMA.R_oeis_a329073_R1.H3 := by
  intro h1 h2
  have h := h2 _ h1
  have e : 55 * Real.sqrt 15 / 72 * (8 / Real.pi) = 55 * Real.sqrt 15 / (9 * Real.pi) := by
    have hp : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [e] at h
  exact h

end OMA.R_oeis_a329073_R1_H3_R1
