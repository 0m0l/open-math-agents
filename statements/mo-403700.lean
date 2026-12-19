import Mathlib

/-! # Within pointless topology inside of choiceless constructivism, prove that division is possible
Source: https://mathoverflow.net/questions/403700 -/

namespace OMA.S_mo_403700

/-- Bounded rational basic intervals of the open complement of zero. -/
structure I where
  l : ℚ
  r : ℚ
  lt : l < r
  sep : 0 < l ∨ r < 0

def Inside (i j : I) := j.l ≤ i.l ∧ i.r ≤ j.r
def WayIn (i j : I) := j.l < i.l ∧ i.r < j.r

/-- Frame-valued interpretations of the rational presentation of the punctured real locale. -/
structure Model (F : Type*) [Order.Frame F] where
  v : I → F
  total : (⨆ i, v i) = ⊤
  mono : ∀ i j, Inside i j → v i ≤ v j
  inter : ∀ i j, v i ⊓ v j ≤ ⨆ (k : I) (_ : Inside k i ∧ Inside k j), v k
  round : ∀ i, v i ≤ ⨆ (k : I) (_ : WayIn k i), v k
  glue : ∀ i j k, i.l = k.l → j.r = k.r → j.l < i.r → v k ≤ v i ⊔ v j

theorem main : ∃ t : I → I, (∀ i, (t i).l = i.r⁻¹ ∧ (t i).r = i.l⁻¹) ∧
  Function.Involutive t ∧ ∀ (F : Type) [Order.Frame F] (m : Model F),
    ∃ n : Model F, ∀ i, n.v i = m.v (t i) := by sorry

end OMA.S_mo_403700
