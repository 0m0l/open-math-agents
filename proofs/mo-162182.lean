import OMAStatements.S_mo_162182
import Mathlib

namespace OMA.MO162182

open OMA.S_mo_162182

open OMA.S_mo_162182

theorem main' : 
    ∀ {V : Type} (z : V) (r : Nat),
    (∀ f : Nat → V, (∀ i, r < i → f i = z) → ∀ n i,
      power z r f n i = if n ≤ i ∧ i ≤ r then f (i-n) else z) ∧
    (∃ L : slice z r 0 → slice z r r, ∃ I : slice z r r → slice z r 0,
      (∀ f, (L f).val = power z r f.val r) ∧
      (∀ g, (I g).val 0 = g.val r) ∧
      (∀ f, I (L f) = f) ∧ (∀ g, L (I g) = g))
    := by
  intro V z r
  have key : ∀ f : Nat → V, (∀ i, r < i → f i = z) → ∀ n i, OMA.S_mo_162182.power z r f n i = if n ≤ i ∧ i ≤ r then f (i - n) else z := by
    intro f hf n
    induction n with
    | zero =>
      intro i
      show f i = _
      split_ifs with h
      · rfl
      · exact hf i (by omega)
    | succ n ih =>
      intro i
      show OMA.S_mo_162182.mulH z r (OMA.S_mo_162182.power z r f n) i = _
      unfold OMA.S_mo_162182.mulH
      rw [ih]
      split_ifs
      all_goals first | rfl | (exfalso; omega) | (congr 1; omega)
  refine ⟨key, ?_⟩
  have hL : ∀ (f : OMA.S_mo_162182.slice z r 0) (i : Nat), OMA.S_mo_162182.power z r f.val r i = if r ≤ i ∧ i ≤ r then f.val (i - r) else z :=
    fun f i => key f.val (fun j hj => f.property j (Or.inr hj)) r i
  have hLmem : ∀ (f : OMA.S_mo_162182.slice z r 0) (i : Nat), i ≠ r ∨ r < i → OMA.S_mo_162182.power z r f.val r i = z := by
    intro f i hi
    rw [hL]
    exact if_neg (by omega)
  have hImem : ∀ (g : OMA.S_mo_162182.slice z r r) (i : Nat), i ≠ 0 ∨ r < i → (if i = 0 then g.val r else z) = z := by
    intro g i hi
    exact if_neg (by omega)
  refine ⟨fun f => Subtype.mk (OMA.S_mo_162182.power z r f.val r) (hLmem f), fun g => Subtype.mk (fun i => if i = 0 then g.val r else z) (hImem g), ?_, ?_, ?_, ?_⟩
  · intro f
    rfl
  · intro g
    show (if (0 : Nat) = 0 then g.val r else z) = g.val r
    exact if_pos rfl
  · intro f
    apply Subtype.ext
    funext i
    show (if i = 0 then OMA.S_mo_162182.power z r f.val r r else z) = f.val i
    rw [hL]
    have hrr : r ≤ r ∧ r ≤ r := ⟨le_refl r, le_refl r⟩
    by_cases hi : i = 0
    · rw [if_pos hi, if_pos hrr, Nat.sub_self, hi]
    · rw [if_neg hi]
      exact (f.property i (Or.inl hi)).symm
  · intro g
    apply Subtype.ext
    funext i
    show OMA.S_mo_162182.power z r (fun j => if j = 0 then g.val r else z) r i = g.val i
    rw [key (fun j => if j = 0 then g.val r else z) (fun j hj => hImem g j (Or.inr hj)) r i]
    by_cases hi : i = r
    · have hp : r ≤ i ∧ i ≤ r := ⟨hi.ge, hi.le⟩
      rw [if_pos hp, hi, Nat.sub_self]
      exact if_pos rfl
    · have hn : ¬(r ≤ i ∧ i ≤ r) := fun h => hi (le_antisymm h.2 h.1)
      rw [if_neg hn]
      exact (g.property i (Or.inl hi)).symm

end OMA.MO162182

theorem OMA.solution : type_of% @OMA.S_mo_162182.main := by
  exact OMA.MO162182.main'
