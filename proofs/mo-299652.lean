import OMAStatements.S_mo_299652
import Mathlib

namespace OMA.MO299652

open OMA.S_mo_299652

open OMA.S_mo_299652

open OMA.S_mo_299652
theorem main' : 
    ∀ (g : Nat) (i j : Fin g), i ≠ j →
    ∀ (I : Type) (G : Grp I) (τ : JohnsonHom G g),
    (∀ t, ∃ x, τ.toFun x = t) →
    ∀ f, τ.toFun f = wedge3 (eX i) (eY i) (eY j) →
    (∀ x, Generated τ f x → mixed (τ.toFun x) ∧ coord i j (τ.toFun x) = 0) ∧
    (∀ m : Int, ∃ x, mixed (τ.toFun x) ∧ coord i j (τ.toFun x) = m) ∧
    (∀ x y, coord i j (τ.toFun x) ≠ coord i j (τ.toFun y) →
       ¬ Generated τ f (G.mul (G.inv x) y))
    := by
  intro g i j hij I G τ hsurj f hf
  have hgen : ∀ x, Generated τ f x → mixed (τ.toFun x) ∧ coord i j (τ.toFun x) = 0 := by
    intro x hx
    induction hx with
    | ker x h =>
      rw [h]
      exact ⟨fun _ _ _ => ⟨rfl, rfl⟩, rfl⟩
    | bp =>
      rw [hf]
      refine ⟨fun a b c => ⟨?_, ?_⟩, ?_⟩
      · simp [wedge3, eX, eY]
      · simp [wedge3, eX, eY]
      · simp [coord, wedge3, eX, eY]
    | prod x y _ _ ihx ihy =>
      rw [τ.map_mul]
      refine ⟨fun a b c => ⟨?_, ?_⟩, ?_⟩
      · have h1 := (ihx.1 a b c).1
        have h2 := (ihy.1 a b c).1
        show (τ.toFun x).val (.inl a) (.inl b) (.inl c) + (τ.toFun y).val (.inl a) (.inl b) (.inl c) = 0
        omega
      · have h1 := (ihx.1 a b c).2
        have h2 := (ihy.1 a b c).2
        show (τ.toFun x).val (.inr a) (.inr b) (.inr c) + (τ.toFun y).val (.inr a) (.inr b) (.inr c) = 0
        omega
      · have h1 : (τ.toFun x).val (.inl i) (.inl j) (.inr i) = 0 := ihx.2
        have h2 : (τ.toFun y).val (.inl i) (.inl j) (.inr i) = 0 := ihy.2
        show (τ.toFun x).val (.inl i) (.inl j) (.inr i) + (τ.toFun y).val (.inl i) (.inl j) (.inr i) = 0
        omega
    | inv x _ ih =>
      rw [τ.map_inv]
      refine ⟨fun a b c => ⟨?_, ?_⟩, ?_⟩
      · have h1 := (ih.1 a b c).1
        show -(τ.toFun x).val (.inl a) (.inl b) (.inl c) = 0
        omega
      · have h1 := (ih.1 a b c).2
        show -(τ.toFun x).val (.inr a) (.inr b) (.inr c) = 0
        omega
      · have h1 : (τ.toFun x).val (.inl i) (.inl j) (.inr i) = 0 := ih.2
        show -(τ.toFun x).val (.inl i) (.inl j) (.inr i) = 0
        omega
  refine ⟨hgen, ?_, ?_⟩
  · intro m
    obtain ⟨x, hx⟩ := hsurj (ext3Scale m (wedge3 (eX i) (eX j) (eY i)))
    refine ⟨x, ?_⟩
    rw [hx]
    refine ⟨fun a b c => ⟨?_, ?_⟩, ?_⟩
    · simp [ext3Scale, wedge3, eX, eY]
    · simp [ext3Scale, wedge3, eX, eY]
    · simp [coord, ext3Scale, wedge3, eX, eY, hij, Ne.symm hij]
  · intro x y hne hg
    have h := (hgen _ hg).2
    rw [τ.map_mul, τ.map_inv] at h
    have h' : -(τ.toFun x).val (.inl i) (.inl j) (.inr i) + (τ.toFun y).val (.inl i) (.inl j) (.inr i) = 0 := h
    apply hne
    show (τ.toFun x).val (.inl i) (.inl j) (.inr i) = (τ.toFun y).val (.inl i) (.inl j) (.inr i)
    omega

end OMA.MO299652

theorem OMA.solution : type_of% @OMA.S_mo_299652.main := by
  exact OMA.MO299652.main'
