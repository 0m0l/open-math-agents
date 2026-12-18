import OMAStatements.S_mo_284300

open scoped BigOperators
open OMA.S_mo_284300

theorem OMA.solution : type_of% @OMA.S_mo_284300.main := by
  classical
  intro n d m _ _ _ H _ hdim
  let points : Finset (V n) := Finset.univ.erase 0
  let qualifying := points.filter fun x => mult H x ∈ Finset.Icc m d
  have hcount : (∑ k ∈ Finset.Icc m d, t H k) = qualifying.card := by
    exact Finset.sum_card_fiberwise_eq_card_filter points (Finset.Icc m d) (mult H)
  have hsize (i : Fin d) : (points.filter fun x => x ∈ H i).card = 2 ^ n - 1 := by
    have hcard : Fintype.card (H i) = 2 ^ n := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hdim i]
    have hzero : (0 : V n) ∈ Finset.univ.filter (fun x => x ∈ H i) := by
      simp
    dsimp only [points]
    rw [Finset.filter_erase, Finset.card_erase_of_mem hzero, ← Fintype.card_subtype, hcard]
  calc
    m * (∑ k ∈ Finset.Icc m d, t H k) = ∑ _x ∈ qualifying, m := by
      rw [hcount, Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]
    _ ≤ ∑ x ∈ qualifying, mult H x := by
      apply Finset.sum_le_sum
      intro x hx
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).2).1
    _ ≤ ∑ x ∈ points, mult H x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ i : Fin d, (points.filter fun x => x ∈ H i).card := by
      simp only [mult, Finset.card_filter]
      exact Finset.sum_comm
    _ = d * (2 ^ n - 1) := by simp [hsize]
