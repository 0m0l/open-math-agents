import Mathlib

/-! Source: https://mathoverflow.net/questions/297066 -/

namespace OMA.S_mo_297066

open Set

abbrev P₁ := Set Unit
abbrev P₂ := Set P₁
abbrev P₃ := Set P₂
abbrev P₄ := Set P₃

def faceZeroOne (e : P₂) : P₁ := ⋃₀ e

def faceOneOne (e : P₂) : P₁ :=
  (fun _ : P₁ => ()) '' e

def faceZeroTwo (t : P₃) : P₂ := ⋃₀ t
def faceOneTwo (t : P₃) : P₂ := faceZeroOne '' t
def faceTwoTwo (t : P₃) : P₂ := faceOneOne '' t

def faceZeroThree (t : P₄) : P₃ := ⋃₀ t
def faceTwoThree (t : P₄) : P₃ := faceOneTwo '' t
def faceThreeThree (t : P₄) : P₃ := faceTwoTwo '' t

/-- An inner three-dimensional horn in the powerset-monad bar construction of the one-point algebra has no filler. -/
theorem main : ∃ x y z : P₃,
  faceZeroTwo y = faceOneTwo x ∧
  faceZeroTwo z = faceTwoTwo x ∧
  faceTwoTwo z = faceTwoTwo y ∧
  ¬ ∃ t : P₄, faceZeroThree t = x ∧ faceTwoThree t = y ∧ faceThreeThree t = z := by sorry

end OMA.S_mo_297066
