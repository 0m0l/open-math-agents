import OMAStatements.S_mo_162182
import Mathlib

namespace OMA.P_mo_162182
open OMA.S_mo_162182

theorem power_eq {V : Type} (z : V) (r : Nat) (f : Nat → V) (hf : ∀ i, r < i → f i = z) :
    ∀ n i, power z r f n i = if n ≤ i ∧ i ≤ r then f (i-n) else z := by
  intro n
  induction n with
  | zero =>
    intro i
    simp only [power, Nat.zero_le, true_and, Nat.sub_zero]
    split_ifs with h
    · rfl
    · exact hf i (by omega)
  | succ n ih =>
    intro i
    show mulH z r (power z r f n) i = _
    unfold mulH
    rw [ih]
    by_cases h1 : n + 1 ≤ i ∧ i ≤ r
    · rw [if_pos (by omega), if_pos (by omega), if_pos h1]
      congr 1
      omega
    · rw [if_neg h1]
      split_ifs <;> first | rfl | omega

end OMA.P_mo_162182

/-- Induction on n for the shift formula; the slices are matched by moving the single entry between 0 and r. -/
theorem OMA.solution : type_of% @OMA.S_mo_162182.main := by
  intro V z r
  refine ⟨fun f hf => OMA.P_mo_162182.power_eq z r f hf, ?_⟩
  have key : ∀ f : OMA.S_mo_162182.slice z r 0, ∀ i,
      OMA.S_mo_162182.power z r f.val r i = if i = r then f.val 0 else z := by
    intro f i
    rw [OMA.P_mo_162182.power_eq z r f.val (fun i hi => f.property i (Or.inr hi))]
    by_cases h : i = r
    · subst h; simp
    · rw [if_neg (by omega), if_neg h]
  refine ⟨fun f => ⟨OMA.S_mo_162182.power z r f.val r, ?_⟩,
    fun g => ⟨fun i => if i = 0 then g.val r else z, ?_⟩, fun f => rfl, fun g => rfl, ?_, ?_⟩
  · intro i hi
    rw [key]
    rw [if_neg (by omega)]
  · intro i hi
    show (if i = 0 then g.val r else z) = z
    rw [if_neg (by omega)]
  · intro f
    apply Subtype.ext
    funext i
    simp only [key]
    by_cases h : i = 0
    · subst h; rfl
    · rw [if_neg h]; exact (f.property i (Or.inl h)).symm
  · intro g
    apply Subtype.ext
    funext i
    show OMA.S_mo_162182.power z r (fun i => if i = 0 then g.val r else z) r i = g.val i
    rw [OMA.P_mo_162182.power_eq z r _ (fun i hi => by
      show (if i = 0 then g.val r else z) = z
      rw [if_neg (by omega)])]
    by_cases h : i = r
    · subst h; simp
    · rw [if_neg (by omega)]; exact (g.property i (Or.inl h)).symm
