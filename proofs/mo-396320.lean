import OMAStatements.S_mo_396320
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_396320.main := by
  classical
  intro F _ _
  refine ⟨inferInstance, fun n => ?_⟩
  have h := IsCyclic.card_powMonoidHom_ker (G := Fˣ) n
  have e : Nat.card {x : Fˣ // x ^ n = 1} = Nat.card (powMonoidHom n : Fˣ →* Fˣ).ker :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp [MonoidHom.mem_ker]))
  rw [e, h, Nat.card_eq_fintype_card, Fintype.card_units, Nat.gcd_comm]
