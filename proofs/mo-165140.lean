import OMAStatements.S_mo_165140
import Mathlib

namespace OMA.MO165140

open OMA.S_mo_165140

open OMA.S_mo_165140

theorem main' : 
    ∀ {V : Type} (D : Data V) (cycles : Basis V),
    stateSum D cycles = sign (arf D cycles) * (2:Int)^cycles.length
    := by
  intro V D cycles
  have hs : ∀ x y p l : Bool, OMA.S_mo_165140.sign x * OMA.S_mo_165140.sign y * OMA.S_mo_165140.sign (xor p l) = OMA.S_mo_165140.sign (xor (xor x p) (xor y l)) := by decide
  have hA : ∀ w1 w2 s : Bool, (1 - OMA.S_mo_165140.sign w1 - OMA.S_mo_165140.sign w2 - OMA.S_mo_165140.sign w1 * OMA.S_mo_165140.sign w2) * OMA.S_mo_165140.sign s = OMA.S_mo_165140.sign (xor (xor true w1 && xor true w2) s) * 2 := by decide
  have hlp : ∀ c : OMA.S_mo_165140.Loop V, OMA.S_mo_165140.localProduct D c = OMA.S_mo_165140.sign (xor (OMA.S_mo_165140.parity (OMA.S_mo_165140.opposing D) c) (OMA.S_mo_165140.parity (OMA.S_mo_165140.leaves D) c)) := by
    intro c
    induction c with
    | nil => rfl
    | cons a t ih =>
      show OMA.S_mo_165140.sign (OMA.S_mo_165140.opposing D a) * OMA.S_mo_165140.sign (OMA.S_mo_165140.leaves D a) * OMA.S_mo_165140.localProduct D t = OMA.S_mo_165140.sign (xor (xor (OMA.S_mo_165140.opposing D a) (OMA.S_mo_165140.parity (OMA.S_mo_165140.opposing D) t)) (xor (OMA.S_mo_165140.leaves D a) (OMA.S_mo_165140.parity (OMA.S_mo_165140.leaves D) t)))
      rw [ih]
      exact hs _ _ _ _
  induction cycles with
  | nil => rfl
  | cons ab t ih =>
    obtain ⟨a, b⟩ := ab
    show (1 - OMA.S_mo_165140.localProduct D a - OMA.S_mo_165140.localProduct D b - OMA.S_mo_165140.localProduct D a * OMA.S_mo_165140.localProduct D b) * OMA.S_mo_165140.stateSum D t = OMA.S_mo_165140.sign (xor (xor true (xor (OMA.S_mo_165140.parity (OMA.S_mo_165140.opposing D) a) (OMA.S_mo_165140.parity (OMA.S_mo_165140.leaves D) a)) && xor true (xor (OMA.S_mo_165140.parity (OMA.S_mo_165140.opposing D) b) (OMA.S_mo_165140.parity (OMA.S_mo_165140.leaves D) b))) (OMA.S_mo_165140.arf D t)) * (2:Int)^(t.length + 1)
    rw [ih, hlp a, hlp b, ← mul_assoc, hA]
    ring

end OMA.MO165140

theorem OMA.solution : type_of% @OMA.S_mo_165140.main := by
  exact OMA.MO165140.main'
