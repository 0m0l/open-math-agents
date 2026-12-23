import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R3_H1_R1

-- Credit: @theSoenke
-- graphs 1419..1896 of the level-9 evaluator check, split into 4 ranges

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R3_H1_R1_H4_R1

open private chkG gr sub1 sub3 sub5 sub7 ty1 ty3 ty5 ty7 chk1 chk3 chk5 chk7 msk1 msk3 msk5 msk7 place1 place3 place5 place7 BIG subLoop from OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R3

def H1 : Prop := ∀ i, 1419 ≤ i → i < 1559 → ∃ h1 h3 h5 h7 : Nat, chkG (gr i) h1 h3 h5 h7 = true

def H2 : Prop := ∀ i, 1559 ≤ i → i < 1686 → ∃ h1 h3 h5 h7 : Nat, chkG (gr i) h1 h3 h5 h7 = true

def H3 : Prop := ∀ i, 1686 ≤ i → i < 1831 → ∃ h1 h3 h5 h7 : Nat, chkG (gr i) h1 h3 h5 h7 = true

def H4 : Prop := ∀ i, 1831 ≤ i → i < 1897 → ∃ h1 h3 h5 h7 : Nat, chkG (gr i) h1 h3 h5 h7 = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R3_H1_R1.H4 := by
  intro h1 h2 h3 h4
  intro i hlo hi
  by_cases c0 : i < 1559
  · exact h1 i (by omega) (by omega)
  by_cases c1 : i < 1686
  · exact h2 i (by omega) (by omega)
  by_cases c2 : i < 1831
  · exact h3 i (by omega) (by omega)
  exact h4 i (by omega) (by omega)

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R3_H1_R1_H4_R1
