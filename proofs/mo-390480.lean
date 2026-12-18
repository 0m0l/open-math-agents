import OMAStatements.S_mo_390480
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_390480.main := by
  intro p g hp hg n
  have hcop : Nat.Coprime g p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hg).symm
  have hf : g ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  have h : g ^ (n + (p - 1)) % p = g ^ n % p := by
    have : g ^ (n + (p - 1)) ≡ g ^ n * 1 [MOD p] := by
      rw [pow_add]
      exact Nat.ModEq.mul_left _ hf
    simpa [Nat.ModEq] using this
  unfold OMA.S_mo_390480.a
  rw [h]
