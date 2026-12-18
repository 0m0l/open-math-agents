import OMAStatements.S_oeis_a123689

namespace OMA.R_oeis_a123689_R1
open OMA.S_oeis_a123689

def H1 : Prop :=
  a 21 = 332 ∧ a 22 = 374 ∧ a 23 = 408 ∧ a 24 = 438 ∧ a 25 = 484

def H2 : Prop :=
  a 26 = 522 ∧ a 27 = 560 ∧ a 28 = 608 ∧ a 29 = 648 ∧ a 30 = 698

def H3 : Prop :=
  a 31 = 740 ∧ a 32 = 794 ∧ a 33 = 846 ∧ a 34 = 894 ∧ a 35 = 952

def H4 : Prop :=
  a 36 = 1006 ∧ a 37 = 1060 ∧ a 38 = 1124 ∧ a 39 = 1184 ∧ a 40 = 1248

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a123689.main := by
  intro h1 h2 h3 h4
  rcases h1 with ⟨h21, h22, h23, h24, h25⟩
  rcases h2 with ⟨h26, h27, h28, h29, h30⟩
  rcases h3 with ⟨h31, h32, h33, h34, h35⟩
  rcases h4 with ⟨h36, h37, h38, h39, h40⟩
  change [a 21, a 22, a 23, a 24, a 25, a 26, a 27, a 28, a 29, a 30, a 31, a 32, a 33, a 34, a 35, a 36, a 37, a 38, a 39, a 40] = _
  rw [h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40]

end OMA.R_oeis_a123689_R1
