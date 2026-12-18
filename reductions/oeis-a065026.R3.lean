import OMAStatements.S_oeis_a065026

-- Reduction oeis-a065026.R3 of A065026: a(1) = 1; for n>1, a(n) = smallest number that is not a
-- sum or product of any subset of the numbers a(1) to a(n-1).
-- Credit: @MBimrose
--
-- Why this split. The pinned target is a CONJUNCTION: (1) the linear recurrence
-- a(n) = 2a(n-2) + 4a(n-4) - 2a(n-6) for n > 17, and (2) Colin Barker's rational generating
-- function. The second conjunct is NOT independent of the first: for an ARBITRARY integer
-- sequence that satisfies the recurrence beyond n = 17 and agrees with the 17 seed values of the
-- sequence, the product (1 - 2X^2 - 4X^4 + 2X^6) * sum c(n) X^n is one fixed polynomial of
-- degree 17 -- its coefficients of degree <= 17 are read off the seeds, and its coefficients of
-- degree > 17 vanish by the recurrence. That implication is pure formal-power-series algebra
-- (it is H2 below, and it is proved separately as the step oeis-a065026.R3.H2), so conjunct (2)
-- costs nothing once conjunct (1) and the seeds are known. What R3 keeps as H1 is therefore
-- exactly conjunct (1) together with the 17 seed values: strictly weaker than the pinned target,
-- and the only place where the combinatorial definition of the sequence still appears.
--
-- This is not a renaming of the root: a sequence can satisfy the seeds and fail the recurrence,
-- and a sequence can satisfy the recurrence while violating the seeds, so neither conjunct is
-- implied by the other without H2's finite data. It is also not a port of R1: R1 attacks the
-- same target from the RECURSIVE DEFINITION (it reduces to two statements about products of
-- subsets of earlier terms), whereas R3 splits along the two conjuncts of the target itself and
-- discharges the generating-function half unconditionally.

namespace OMA.R_oeis_a065026_R3

open OMA.S_oeis_a065026
open PowerSeries

/-- Conjunct (1) of the target: the recurrence for `n > 17`, plus the 17 seed values. -/
def H1 : Prop :=
  (∀ n : ℕ, 17 < n →
      (a n : ℤ) = 2 * (a (n - 2) : ℤ) + 4 * (a (n - 4) : ℤ) - 2 * (a (n - 6) : ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 17 → (a n : ℤ) = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472, 5728, 13952] : List ℤ).getD (n - 1) 0)

/-- The algebraic bridge: any integer sequence that agrees with the seed values and satisfies the
recurrence beyond `n = 17` has the generating function of conjunct (2). -/
def H2 : Prop :=
  ∀ c : ℕ → ℤ,
    (∀ n : ℕ, 17 < n → c n = 2 * c (n - 2) + 4 * c (n - 4) - 2 * c (n - 6)) →
    (∀ n : ℕ, 1 ≤ n → n ≤ 17 → c n = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472, 5728, 13952] : List ℤ).getD (n - 1) 0) →
    (1 - 2 * X ^ 2 - 4 * X ^ 4 + 2 * X ^ 6) *
        PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else c n) =
      X * (1 - X) * (1 + 3 * X + 5 * X ^ 2 + 10 * X ^ 3 + 15 * X ^ 4 + 14 * X ^ 5 + 25 * X ^ 6
        + 10 * X ^ 7 + 8 * X ^ 8 + 18 * X ^ 9 + 42 * X ^ 10 - 402 * X ^ 12 - 552 * X ^ 13
        - 720 * X ^ 14 - 804 * X ^ 15)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065026.main := by
  intro h1 h2
  obtain ⟨hrec, hseed⟩ := h1
  refine ⟨hrec, ?_⟩
  exact h2 (fun n => (a n : ℤ)) hrec hseed

end OMA.R_oeis_a065026_R3
