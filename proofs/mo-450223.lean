import OMAStatements.S_mo_450223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ h
  classical
  have hd : 3 ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units]
    omega
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := Fˣ) 3 hd
  have hp : u ^ 3 = 1 := by
    rw [← hu]
    exact pow_orderOf_eq_one u
  have hn : (u : F) ≠ 1 := by
    intro he
    have : u = 1 := Units.ext he
    simp [this] at hu
  have hp' : (u : F)^3 = 1 := by norm_cast; simp_all
  have hz : ((u : F) - 1) * ((u : F)^2 + u + 1) = 0 := by linear_combination hp'
  have hr := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)
  refine ⟨12 * (2 * (u : F) + 1), ?_⟩
  linear_combination -576 * hr
