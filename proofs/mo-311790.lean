import OMAStatements.S_mo_311790
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_311790.main := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hp k hk v hv i
    have : Fact n.Prime := ⟨hp⟩
    have hm : ∀ m : ℕ, v ((m : ZMod n) * k) = v 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, hv, ih]
    have hk' : IsUnit k := hk.isUnit
    obtain ⟨u, rfl⟩ := hk'
    have : i = (((i * u⁻¹ : ZMod n)).val : ZMod n) * u := by
      rw [ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul, mul_one]
    rw [this, hm]
  · intro h
    by_contra hp
    obtain ⟨a, ha, ha1, han⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
    have hk : ((a : ℕ) : ZMod n) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    have := h (a : ZMod n) hk (fun i => if i.val % a = 0 then (1:ℝ) else 0) (by
      intro i
      try dsimp only
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ ha, Nat.mod_eq_of_lt han,
        Nat.add_mod_right]) 1
    rw [ZMod.val_one'' (by omega)] at this
    simp [Nat.mod_eq_of_lt (show 1 < a by omega)] at this
