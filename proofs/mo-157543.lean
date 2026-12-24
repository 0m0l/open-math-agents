import OMAStatements.S_mo_157543
import Mathlib

namespace OMA.P_mo_157543
open OMA.S_mo_157543

instance aZ (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance aA (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance aN (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩

instance aG (A : AbGroup) : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero x := by show A.add x A.zero = x; rw [A.add_comm]; exact A.zero_add x
  add_comm := A.add_comm
  neg_add_cancel x := by show A.add (A.neg x) x = A.zero; rw [A.add_comm]; exact A.add_neg_cancel x
  nsmul := nsmulRec
  zsmul := zsmulRec

section
variable (A : AbGroup)
lemma addE (a b : A.Carrier) : A.add a b = a + b := rfl
lemma zeroE : A.zero = (0 : A.Carrier) := rfl
lemma negE (a : A.Carrier) : A.neg a = -a := rfl
end

abbrev R3 : Quandle where
  Carrier := Fin 3
  act x y := 2 * y - x
  invAct x y := 2 * y - x
  idem := by decide
  right_inv := by decide
  left_inv := by decide
  self_distrib := by decide

abbrev Z3 : AbGroup where
  Carrier := ZMod 3
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel

def thetaR3 (x y z : Fin 3) : ZMod 3 :=
  if (x, y, z) = (0, 1, 2) ∨ (x, y, z) = (0, 2, 1) ∨ (x, y, z) = (1, 0, 1) ∨
     (x, y, z) = (1, 0, 2) ∨ (x, y, z) = (2, 0, 1) ∨ (x, y, z) = (2, 0, 2) then 1 else 0

end OMA.P_mo_157543

open OMA.S_mo_157543 OMA.P_mo_157543 in
/-- δ₂φ is a 3-cocycle by expanding and using self-distributivity; Boltzmann weight moves follow
from the cocycle law and degeneracy; for R₃ with ℤ/3 an explicit 3-cocycle pairs to 1 with the
2-triple-point cycle (0,1,0)+(0,2,1) on which every coboundary pairs to 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_157543.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q A φ hφ
    refine ⟨fun x y => ?_, fun x y => ?_, fun p q r s => ?_⟩
    · simp only [coboundary2, addE, negE, zeroE, Q.idem, hφ]
      abel
    · simp only [coboundary2, addE, negE, zeroE, Q.idem, hφ]
      abel
    · simp only [coboundary2, addE, negE, ← Q.self_distrib]
      abel
  · intro Q A θ hθ
    refine ⟨fun p q r s rest => ?_, fun x y sgn rest => ⟨?_, ?_⟩, fun pts h => ?_⟩
    · have hc := hθ.cocycle p q r s
      simp only [boltzmannWeight, if_true, addE] at hc ⊢
      rw [← add_assoc, ← add_assoc, hc]
      abel
    · cases sgn <;> simp [boltzmannWeight, hθ.degen_left, addE, negE, zeroE]
    · cases sgn <;> simp [boltzmannWeight, hθ.degen_right, addE, negE, zeroE]
    · rcases pts with _ | ⟨a, pts⟩
      · exact absurd rfl h
      · simp
  · refine ⟨R3, Z3, thetaR3, [(0, 1, 0, true), (0, 2, 1, true)], ⟨by decide, by decide, by decide⟩,
      by decide, fun φ hφ => ?_, ?_⟩
    · have h0 : φ 0 0 = 0 := hφ 0
      have h1 : φ 1 1 = 0 := hφ 1
      show (φ 0 0 + -φ (2 * 1 - 0) 0 + (-φ 0 1 + φ (2 * 0 - 0) (2 * 0 - 1))) +
        ((φ 0 1 + -φ (2 * 2 - 0) 1 + (-φ 0 2 + φ (2 * 1 - 0) (2 * 1 - 2))) + 0) = 0
      have e1 : (2 * 1 - 0 : Fin 3) = 2 := rfl
      have e2 : (2 * 0 - 0 : Fin 3) = 0 := rfl
      have e3 : (2 * 0 - 1 : Fin 3) = 2 := rfl
      have e4 : (2 * 2 - 0 : Fin 3) = 1 := rfl
      have e5 : (2 * 1 - 2 : Fin 3) = 0 := rfl
      rw [e1, e2, e3, e4, e5, h0, h1]
      ring
    · rintro ⟨φ, hφ, h⟩
      have hw : boltzmannWeight R3 Z3 (coboundary2 R3 Z3 φ) [(0, 1, 0, true), (0, 2, 1, true)] =
          boltzmannWeight R3 Z3 thetaR3 [(0, 1, 0, true), (0, 2, 1, true)] := by
        simp only [boltzmannWeight, h]
      have h0 : φ 0 0 = 0 := hφ 0
      have h1 : φ 1 1 = 0 := hφ 1
      revert hw
      show (φ 0 0 + -φ (2 * 1 - 0) 0 + (-φ 0 1 + φ (2 * 0 - 0) (2 * 0 - 1))) +
        ((φ 0 1 + -φ (2 * 2 - 0) 1 + (-φ 0 2 + φ (2 * 1 - 0) (2 * 1 - 2))) + 0) =
          thetaR3 0 1 0 + (thetaR3 0 2 1 + 0) → False
      have e1 : (2 * 1 - 0 : Fin 3) = 2 := rfl
      have e2 : (2 * 0 - 0 : Fin 3) = 0 := rfl
      have e3 : (2 * 0 - 1 : Fin 3) = 2 := rfl
      have e4 : (2 * 2 - 0 : Fin 3) = 1 := rfl
      have e5 : (2 * 1 - 2 : Fin 3) = 0 := rfl
      rw [e1, e2, e3, e4, e5, h0, h1]
      intro hw
      have : thetaR3 0 1 0 + (thetaR3 0 2 1 + 0) = 0 := by rw [← hw]; ring
      revert this
      decide
