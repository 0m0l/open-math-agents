import Mathlib
/-! # Question on the proper sub-representation of induced representation
https://mathoverflow.net/questions/361057

Use the bottom-row model for Borel induction on GL₂ × GL₂ over ℚ₂.
Independent nonzero scalings of the two rows act by |a| and 1.
The subrepresentation consists of functions independent of the second row.
-/
namespace OMA.S_mo_361057
abbrev K := ℚ_[2]
abbrev V := {x : K × K // x ≠ 0}
abbrev E := V × V → ℂ
noncomputable def e : V := ⟨(0,1), by simp⟩
noncomputable def w : V := ⟨(1,0), by simp⟩
noncomputable def scale (a : K) (ha : a ≠ 0) (x : V) : V := ⟨a • x.val, smul_ne_zero ha x.property⟩
noncomputable def lower (t : K) (x : V) : V := ⟨(x.val.1+t*x.val.2,x.val.2), by
  intro h
  have h₂ := congrArg Prod.snd h
  have h₁ := congrArg Prod.fst h
  simp at h₂ h₁
  exact x.property (Prod.ext (by simpa [h₂] using h₁) h₂)⟩
def Ind (f : E) : Prop := IsLocallyConstant f ∧ ∀ a b (ha : a ≠ 0) (hb : b ≠ 0) x y,
  f (scale a ha x, scale b hb y) = (‖a‖ : ℂ) * f (x,y)
def PiSub (f : E) : Prop := Ind f ∧ ∀ x y z, f (x,y) = f (x,z)
theorem main : (∃ f, Ind f ∧ ¬ PiSub f) ∧ (∃ f, PiSub f ∧ f (e,e) = 1) ∧
  (¬ ∃ f, Ind f ∧ f (e,e) = 1 ∧ ∀ s t x y, f (lower s x, lower t y) = f (x,y)) ∧
  (¬ ∃ f, PiSub f ∧ f (e,e) = 1 ∧ f (e,w) = 0) := by sorry
end OMA.S_mo_361057
