import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R2
import Mathlib
open scoped Nat

namespace OMA.P_Erdos1072PartsIR2H1

theorem h1 : OMA.R_Erdos1072_erdos_1072_parts_i_R2.H1 := by
  refine ⟨3, Nat.prime_three, ?_⟩
  have h2 : (2 : ℕ) ∈ {n : ℕ | (n)! + 1 ≡ 0 [MOD 3]} := by decide
  show sInf {n : ℕ | (n)! + 1 ≡ 0 [MOD 3]} = 3 - 1
  apply le_antisymm (Nat.sInf_le h2)
  apply le_csInf ⟨2, h2⟩
  intro n hn
  by_contra hlt
  interval_cases n <;> simp_all [Nat.ModEq]

end OMA.P_Erdos1072PartsIR2H1

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_i_R2.H1 :=
  OMA.P_Erdos1072PartsIR2H1.h1
