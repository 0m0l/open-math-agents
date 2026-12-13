import OMAReductions.R_oeis_a348429_R1

theorem OMA.solution : OMA.R_oeis_a348429_R1.H1 := by
  intro N hN hDiv hPal
  change (Nat.digits 10 N).reverse = Nat.digits 10 N at hPal
  have hNonempty : Nat.digits 10 N ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hN)
  have hUnits : (Nat.digits 10 N).head! = 0 :=
    (Nat.head!_digits (by decide)).trans (Nat.mod_eq_zero_of_dvd hDiv)
  apply Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt hN)
  calc
    (Nat.digits 10 N).getLast hNonempty =
        ((Nat.digits 10 N).getLast?).getD 0 := by
          rw [List.getLast?_eq_some_getLast hNonempty]
          rfl
    _ = (Nat.digits 10 N).head! := by
      rw [← List.head?_reverse, hPal, List.head!_eq_head?_getD]
      rfl
    _ = 0 := hUnits
