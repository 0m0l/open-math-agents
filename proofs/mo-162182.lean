import OMAStatements.S_mo_162182
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_162182

theorem pw {V : Type} (z : V) (r : Nat) (f : Nat → V) (hf : ∀ i, r < i → f i = z) :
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
    simp only [power, mulH, ih]
    by_cases h1 : 0 < i ∧ i ≤ r
    · rw [if_pos h1]
      by_cases h2 : n + 1 ≤ i
      · rw [if_pos (by omega), if_pos (by omega)]
        congr 1; omega
      · rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_162182.main := by
  intro V z r
  refine ⟨fun f hf => pw z r f hf, ?_⟩
  have h0 : ∀ f : OMA.S_mo_162182.slice z r 0, ∀ i, r < i → f.val i = z :=
    fun f i hi => f.2 i (Or.inr (by omega))
  refine ⟨fun f => ⟨OMA.S_mo_162182.power z r f.val r, ?_⟩,
    fun g => ⟨fun i => if i = 0 then g.val r else z, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [pw z r f.val (h0 f)]
    rw [if_neg (by omega)]
  · intro i hi
    have : i ≠ 0 := by omega
    simp [this]
  · intro f; rfl
  · intro g; simp
  · intro f
    apply Subtype.ext
    funext i
    show (if i = 0 then OMA.S_mo_162182.power z r f.val r r else z) = _
    rw [pw z r f.val (h0 f)]
    by_cases h : i = 0
    · subst h; simp
    · rw [if_neg h]
      exact (f.2 i (Or.inl h)).symm
  · intro g
    apply Subtype.ext
    funext i
    show OMA.S_mo_162182.power z r _ r i = _
    rw [pw z r _ (fun j hj => by simp only; rw [if_neg (by omega)])]
    by_cases hi : i = r
    · subst hi
      simp
    · rw [if_neg (by omega)]
      exact (g.2 i (Or.inl hi)).symm
