import OMAStatements.S_mo_446319

open OMA.S_mo_446319

namespace OMA.P_mo_446319

def le6 (i j : Fin 6) : Bool :=
  i.val == j.val || i.val == 0 || j.val == 5 ||
    ((i.val == 1 || i.val == 2) && (j.val == 3 || j.val == 4))

def d6 (i : Fin 6) : Bool := i.val == 4 || i.val == 5

def L6 (i : Fin 6) : Fin 6 := if i.val = 3 ∨ i.val = 5 then 5 else 4

theorem le6_refl : ∀ a : Fin 6, le6 a a = true := by decide

theorem le6_trans : ∀ a b c : Fin 6, le6 a b = true → le6 b c = true → le6 a c = true := by
  decide

theorem le6_antisymm : ∀ a b : Fin 6, le6 a b = true → le6 b a = true → a = b := by decide

abbrev ord6 : PartialOrder (Fin 6) where
  le a b := le6 a b = true
  lt a b := le6 a b = true ∧ ¬ le6 b a = true
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
  le_refl := le6_refl
  le_trans := le6_trans
  le_antisymm := le6_antisymm

instance dec6 (a b : Fin 6) :
    Decidable (@LE.le (Fin 6) (@Preorder.toLE _ (@PartialOrder.toPreorder _ ord6)) a b) :=
  inferInstanceAs (Decidable (le6 a b = true))

end OMA.P_mo_446319

open OMA.P_mo_446319 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_446319.main := by
  refine ⟨Fin 6, ord6, {p | d6 p = true}, L6, ?_, (0 : Fin 6), (3 : Fin 6), ?_⟩
  · decide
  · decide
