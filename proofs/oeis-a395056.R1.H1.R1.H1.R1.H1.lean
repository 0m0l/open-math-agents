import OMAReductions.R_oeis_a395056_R1_H1_R1_H1_R1

-- Step oeis-a395056.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a395056.R1.H1.R1.H1.R1
-- Credit: @chrisneeley
-- H1 := ∀ m : ℕ, 8 ≤ m → m ≤ 157 → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m
-- The merged reduction file already proves this hypothesis as H1_holds (by @josephabickel, explicit witnesses).

theorem OMA.solution : OMA.R_oeis_a395056_R1_H1_R1_H1_R1.H1 :=
  OMA.R_oeis_a395056_R1_H1_R1_H1_R1.H1_holds
