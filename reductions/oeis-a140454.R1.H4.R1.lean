import OMAReductions.R_oeis_a140454_R1

-- Reduction oeis-a140454.R1.H4.R1 of step oeis-a140454.R1.H4
-- Credit: @abhitekula

/-!
# Splitting a 9 = 4387106 into 4 range counts

`a 9` counts the primes `p < 10^9` with `p^2 - 2` prime. Counts of the primes `p` with `p^2 - 2` prime over
disjoint ranges add up, so the claim splits into 4 independent counts over consecutive ranges, whose
values sum to `4387106`. Each range is small enough to be split again or checked by a kernel computation.
-/

namespace OMA.R_oeis_a140454_R1_H4_R1

open OMA.S_oeis_a140454

/-- The count on `[0, 99797504)`. -/
def H1 : Prop := ((Finset.Ico 0 99797504).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 562505

/-- The count on `[99797504, 399952384)`. -/
def H2 : Prop := ((Finset.Ico 99797504 399952384).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 1369554

/-- The count on `[399952384, 700107264)`. -/
def H3 : Prop := ((Finset.Ico 399952384 700107264).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 1254912

/-- The count on `[700107264, 10^9)`. -/
def H4 : Prop := ((Finset.Ico 700107264 1000000000).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 1200135

theorem split (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) :
    ((Finset.Ico a c).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico a b).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico b c).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R1.H4 := by
  intro h1 h2 h3 h4
  show a 9 = 4387106
  unfold a
  rw [Finset.range_eq_Ico, show (10 : ℕ) ^ 9 = 1000000000 by norm_num,
    split 0 99797504 1000000000 (by norm_num) (by norm_num),
    split 99797504 399952384 1000000000 (by norm_num) (by norm_num),
    split 399952384 700107264 1000000000 (by norm_num) (by norm_num)]
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R1_H4_R1
