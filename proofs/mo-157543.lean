import OMAStatements.S_mo_157543
import Mathlib.Tactic.Abel

open OMA.S_mo_157543

namespace OMA.P_mo_157543

def ns (A : AbGroup) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | n + 1, a => A.add (ns A n a) a

def inst (A : AbGroup) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := fun a b c => A.add_assoc a b c
  zero_add := fun a => A.zero_add a
  add_zero := fun a => by
    show A.add a A.zero = a
    rw [A.add_comm]; exact A.zero_add a
  add_comm := fun a b => A.add_comm a b
  neg_add_cancel := fun a => by
    show A.add (A.neg a) a = A.zero
    rw [A.add_comm]; exact A.add_neg_cancel a
  nsmul := ns A
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fun z a => match z with
    | Int.ofNat n => ns A n a
    | Int.negSucc n => A.neg (ns A (n + 1) a)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem part1 (Q : Quandle) (A : AbGroup) (φ : Q.Carrier → Q.Carrier → A.Carrier)
    (h : ∀ x, φ x x = A.zero) : IsQuandle3Cocycle Q A (coboundary2 Q A φ) := by
  letI := inst A
  have hadd : ∀ a b : A.Carrier, A.add a b = a + b := fun _ _ => rfl
  have hneg : ∀ a : A.Carrier, A.neg a = -a := fun _ => rfl
  have hzero : A.zero = 0 := rfl
  constructor
  · intro x y
    simp only [coboundary2, Q.idem, h, hadd, hneg, hzero]
    abel
  · intro x y
    simp only [coboundary2, Q.idem, hadd, hneg, hzero]
    abel
  · intro p q r s
    simp only [coboundary2]
    rw [Q.self_distrib p q r, Q.self_distrib p q s, Q.self_distrib p r s, Q.self_distrib q r s]
    simp only [hadd, hneg]
    abel

theorem neg_zero' (A : AbGroup) : A.neg A.zero = A.zero := by
  have h1 := A.add_neg_cancel A.zero
  rw [A.zero_add] at h1
  exact h1

def TQ : Quandle where
  Carrier := Bool
  act := fun x _ => x
  invAct := fun x _ => x
  idem := fun _ => rfl
  right_inv := fun _ _ => rfl
  left_inv := fun _ _ => rfl
  self_distrib := fun _ _ _ => rfl

def ZA : AbGroup where
  Carrier := Bool
  zero := false
  add := Bool.xor
  neg := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg_cancel := by decide

def th : Bool → Bool → Bool → Bool := fun x y z => (x != y) && (y != z)

end OMA.P_mo_157543

open OMA.P_mo_157543 in
theorem OMA.solution : type_of% @OMA.S_mo_157543.main := by
  refine ⟨part1, ?_, ?_⟩
  · intro Q A θ hθ
    refine ⟨?_, ?_, ?_⟩
    · intro p q r s rest
      have h4 : ∀ x y z w : A.Carrier,
          A.add x (A.add y (A.add z w)) = A.add (A.add (A.add x y) z) w := by
        intro x y z w
        rw [A.add_assoc, A.add_assoc]
      simp only [boltzmannWeight, ↓reduceIte]
      rw [h4, h4, hθ.cocycle p q r s]
    · intro x y sgn rest
      constructor
      · cases sgn <;> simp only [boltzmannWeight, hθ.degen_left, neg_zero', A.zero_add,
          Bool.false_eq_true, ↓reduceIte]
      · cases sgn <;> simp only [boltzmannWeight, hθ.degen_right, neg_zero', A.zero_add,
          Bool.false_eq_true, ↓reduceIte]
    · intro pts hp
      cases pts with
      | nil => exact absurd rfl hp
      | cons a t => exact Nat.succ_le_succ (Nat.zero_le _)
  · refine ⟨TQ, ZA, th, [(false, true, false, true)], ?_, ?_, ?_, ?_⟩
    · constructor
      · intro x y
        show th x x y = false
        cases x <;> cases y <;> rfl
      · intro x y
        show th x y y = false
        cases x <;> cases y <;> rfl
      · intro p q r s
        rfl
    · show true ≠ false
      exact Bool.noConfusion
    · intro φ _
      have key : ∀ a b : Bool,
          Bool.xor (Bool.xor (Bool.xor a a) (Bool.xor b b)) false = false := by decide
      show Bool.xor (Bool.xor (Bool.xor (φ false false) (φ false false))
        (Bool.xor (φ false true) (φ false true))) false = false
      exact key _ _
    · rintro ⟨φ, _, hφ⟩
      have key : ∀ a b : Bool, Bool.xor (Bool.xor a a) (Bool.xor b b) = false := by decide
      have h1 := hφ false true false
      change Bool.xor (Bool.xor (φ false false) (φ false false))
        (Bool.xor (φ false true) (φ false true)) = true at h1
      exact Bool.noConfusion ((key _ _).symm.trans h1)
