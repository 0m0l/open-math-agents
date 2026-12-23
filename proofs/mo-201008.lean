import OMAStatements.S_mo_201008
import Mathlib
open OMA.S_mo_201008 PresentedGroup
theorem OMA.solution : type_of% @OMA.S_mo_201008.main := by
  intro n R
  let F := fun _ : Fin n => Multiplicative.ofAdd (1 : ZMod 2)
  have v (w : Word n) : (FreeGroup.lift F (word w)).toAdd = w.length := by
    induction w with
    | nil => simp [word]
    | cons a w ih => obtain ⟨s, _ | _⟩ := a <;> simp [word, F, ih] at * <;> ring_nf
  have e (w) (hw : w ∈ R) : mk (rels R) (word w) = 1 := one_of_mem ⟨w, hw, rfl⟩
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    refine ⟨fun g => (toGroup (rels := rels R) (f := F) ?_ g).toAdd, by simp [F]⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [← toAdd_eq_zero, v, ← ZMod.natCast_mod, h w hw]; rfl
  · rintro ⟨c, h⟩ w hw
    have k (x : FreeGroup (Fin n)) : ∀ g, c (g * mk _ x) = c g + (FreeGroup.lift F x).toAdd := by
      induction x using FreeGroup.induction_on with
      | C1 => simp
      | of x => exact fun g => (show ∀ a b : ZMod 2, a ≠ b → a = b + 1 by decide) _ _ (h g x)
      | inv_of x ih => intro g; have := ih (g * mk _ (.of x)⁻¹); simp [F] at this ⊢; rw [this, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      | mul x y hx hy => intro g; simp [← mul_assoc, hx, hy, add_assoc]
    have := k (word w) 1
    rw [e w hw, mul_one, v, left_eq_add, ZMod.natCast_eq_zero_iff] at this
    exact Nat.mod_eq_zero_of_dvd this
