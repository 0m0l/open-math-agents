import OMAReductions.R_oeis_a140454_R1_H4_R1

-- Reduction oeis-a140454.R1.H4.R1.H2.R1 of step oeis-a140454.R1.H4.R1.H2
-- Credit: @abhitekula

/-!
# Splitting the count on `[99797504, 399952384)` into 4 range counts

Counts of the primes `p` with `p^2 - 2` prime over
disjoint ranges add up, so the claim splits into 4 independent counts over consecutive ranges, whose
values sum to `1369554`. Each range is small enough to be split again or checked by a kernel computation.
-/

namespace OMA.R_oeis_a140454_R1_H4_R1_H2_R1

open OMA.S_oeis_a140454

/-- The count on `[99797504, 175032832)`. -/
def H1 : Prop := ((Finset.Ico 99797504 175032832).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 363468

/-- The count on `[175032832, 250006016)`. -/
def H2 : Prop := ((Finset.Ico 175032832 250006016).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 344993

/-- The count on `[250006016, 324979200)`. -/
def H3 : Prop := ((Finset.Ico 250006016 324979200).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 334117

/-- The count on `[324979200, 399952384)`. -/
def H4 : Prop := ((Finset.Ico 324979200 399952384).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 326976

theorem split (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) :
    ((Finset.Ico a c).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico a b).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico b c).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a140454_R1_H4_R1.H2
  rw [
    split 99797504 175032832 399952384 (by norm_num) (by norm_num),
    split 175032832 250006016 399952384 (by norm_num) (by norm_num),
    split 250006016 324979200 399952384 (by norm_num) (by norm_num)]
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R1_H4_R1_H2_R1
