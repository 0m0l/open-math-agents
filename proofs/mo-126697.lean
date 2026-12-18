import OMAStatements.S_mo_126697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_126697.main := by
  intro p hp ⟨f⟩
  have h := map_natCast f p
  rw [ZMod.natCast_self, map_zero, eq_comm, ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd hp.pos h
  have : p < p^2 := by nlinarith [hp.two_le]
  omega
