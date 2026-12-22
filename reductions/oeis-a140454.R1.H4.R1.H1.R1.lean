import OMAReductions.R_oeis_a140454_R1_H4_R1

-- Reduction oeis-a140454.R1.H4.R1.H1.R1 of step oeis-a140454.R1.H4.R1.H1
-- Credit: @abhitekula

/-!
# Splitting the count on `[0, 99797504)` into 4 range counts

Counts of the primes `p` with `p^2 - 2` prime over
disjoint ranges add up, so the claim splits into 4 independent counts over consecutive ranges, whose
values sum to `562505`. Each range is small enough to be split again or checked by a kernel computation.
-/

namespace OMA.R_oeis_a140454_R1_H4_R1_H1_R1

open OMA.S_oeis_a140454

/-- The count on `[0, 9882112)`. -/
def H1 : Prop := ((Finset.Ico 0 9882112).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 74150

/-- The count on `[9882112, 40028672)`. -/
def H2 : Prop := ((Finset.Ico 9882112 40028672).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 177488

/-- The count on `[40028672, 69913088)`. -/
def H3 : Prop := ((Finset.Ico 40028672 69913088).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 158672

/-- The count on `[69913088, 99797504)`. -/
def H4 : Prop := ((Finset.Ico 69913088 99797504).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 152195

theorem split (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) :
    ((Finset.Ico a c).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico a b).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico b c).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  show ((Finset.Ico 0 99797504).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 562505
  rw [
    split 0 9882112 99797504 (by norm_num) (by norm_num),
    split 9882112 40028672 99797504 (by norm_num) (by norm_num),
    split 40028672 69913088 99797504 (by norm_num) (by norm_num)]
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R1_H4_R1_H1_R1
