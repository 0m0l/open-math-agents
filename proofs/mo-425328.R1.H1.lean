import OMAReductions.R_mo_425328_R1

-- Credit: @KOTATOYADA
open OMA.S_mo_425328

namespace ArrowSquare

def A : SmallCat where
  Obj := Bool
  Hom x y := PLift (x = true → y = true)
  id _ := ⟨fun h => h⟩
  comp f g := ⟨fun h => g.down (f.down h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def edge {p q : A.Obj × A.Obj} : FunnyStep A A p q → Bool
  | .left (a₁ := x) (a₂ := y) _ b => (b : Bool) && xor (x : Bool) (y : Bool)
  | .right _ _ => false

def parity {p q : A.Obj × A.Obj} : FunnyPath A A p q → Bool
  | .nil => false
  | .cons e t => xor (edge e) (parity t)

lemma join {p q r : A.Obj × A.Obj} (s : FunnyPath A A p q) (t : FunnyPath A A q r) :
    parity (s.append t) = xor (parity s) (parity t) := by
  induction s with
  | nil => simp [FunnyPath.append, parity]
  | cons e s ih =>
    rw [FunnyPath.append, parity, parity, ih]
    cases edge e <;> cases parity s <;> cases parity t <;> rfl

lemma respects {p q : A.Obj × A.Obj} {s t : FunnyPath A A p q}
    (h : FunnyRel A A s t) : parity s = parity t := by
  induction h with
  | id_left a b => cases a <;> cases b <;> rfl
  | @comp_left a b c f g d => cases a <;> cases b <;> cases c <;> cases d <;> rfl
  | id_right => rfl
  | comp_right => rfl
  | append_left _ _ ih => rw [join, join, ih]
  | append_right _ _ ih => rw [join, join, ih]

def up : A.Hom false true := ⟨fun _ => rfl⟩

def across : FunnyPath A A (false,false) (true,true) :=
  .cons (.left (A := A) (B := A) up false) (.cons (.right (A := A) (B := A) true up) .nil)

def above : FunnyPath A A (false,false) (true,true) :=
  .cons (.right (A := A) (B := A) false up) (.cons (.left (A := A) (B := A) up true) .nil)

def test : (funnyProd A A).Hom (false,false) (true,true) → Bool :=
  Quot.lift parity (fun _ _ h => respects h)

end ArrowSquare

open ArrowSquare

theorem OMA.solution : OMA.R_mo_425328_R1.H1 := by
  refine ⟨A, Equiv.refl Bool, ?_, ⟨up⟩, ?_, Quot.mk _ across, Quot.mk _ above, ?_⟩
  · intro x y
    change Subsingleton (PLift ((x : Bool) = true → (y : Bool) = true))
    infer_instance
  · exact ⟨fun f => Bool.false_ne_true (f.down rfl)⟩
  · intro h
    exact Bool.false_ne_true (congrArg test h)

