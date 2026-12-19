import OMAStatements.S_mo_449678
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449678.main := by
  intro k hk ⟨f,h⟩
  have h0 := h 0 0
  norm_num at h0
  have h1 := h 1 k
  simp only [mul_one, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h1
  have hz : (2 : ZMod (2*k)) * (k : ZMod (2*k)) = 0 := by
    exact_mod_cast ZMod.natCast_self (2*k)
  rw [hz,h0] at h1
  have he : ((2*k : ℕ) : ZMod (4*k)) = 0 := by push_cast; exact h1.symm
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp he
  have := Nat.le_of_dvd (by omega : 0 < 2*k) hd
  omega
