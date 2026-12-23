import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1

namespace OMA.HL2H1

open Finset

lemma pi_eq (n : ℕ) : Nat.primeCounting n = ((Ioc 0 n).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero]

lemma pi_split (a b : ℕ) : Nat.primeCounting (a + b) =
    Nat.primeCounting a + ((Ioc a (a + b)).filter Nat.Prime).card := by
  rw [pi_eq, pi_eq, ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) (Nat.le_add_right a b),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)

end OMA.HL2H1

theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1.H1 := by
  intro h x y hx hy
  unfold HardyLittlewood.SecondHardyLittlewoodConjectureFor
  rcases le_total x y with hxy | hyx
  · have := h x y hx hxy
    rw [add_comm x y, OMA.HL2H1.pi_split y x, OMA.HL2H1.pi_eq x]
    omega
  · have := h y x hy hyx
    rw [OMA.HL2H1.pi_split x y, OMA.HL2H1.pi_eq y]
    omega
