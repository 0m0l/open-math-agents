import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H3_R3

-- Credit: @theSoenke
-- graphs 0..516 of the level-9 evaluator check, split into 4 ranges

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H3_R3_H1_R1

open private chkG gr sub1 sub3 sub5 sub7 ty1 ty3 ty5 ty7 chk1 chk3 chk5 chk7 msk1 msk3 msk5 msk7 place1 place3 place5 place7 BIG subLoop from OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H3_R3

def H1 : Prop := ∀ i, 0 ≤ i → i < 63 → ∃ h1 h3 h5 h7 : Nat, chkG (gr i) h1 h3 h5 h7 = true

def H2 : Prop := ∀ i, 63 ≤ i → i < 200 → ∃ h1 h3 h5 h7 : Nat, chkG (gr i) h1 h3 h5 h7 = true

def H3 : Prop := ∀ i, 200 ≤ i → i < 356 → ∃ h1 h3 h5 h7 : Nat, chkG (gr i) h1 h3 h5 h7 = true

def H4 : Prop := ∀ i, 356 ≤ i → i < 517 → ∃ h1 h3 h5 h7 : Nat, chkG (gr i) h1 h3 h5 h7 = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H3_R3.H1 := by
  intro h1 h2 h3 h4
  intro i hi
  by_cases c0 : i < 63
  · exact h1 i (by omega) (by omega)
  by_cases c1 : i < 200
  · exact h2 i (by omega) (by omega)
  by_cases c2 : i < 356
  · exact h3 i (by omega) (by omega)
  exact h4 i (by omega) (by omega)

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H3_R3_H1_R1
