import OMAStatements.S_mo_247852
import Mathlib
open Finset
open OMA.S_mo_247852
lemma shrink {n m} (g : Fin m → Block n) (s : State n m) (C : Finset (Block n)) (h : C.Nonempty) (hs : C ⊆ s.1) : next g s C = s ∨ mass (next g s C) < mass s := by
  classical
  have he := filter_subset (fun e => ¬((g e).Nonempty ∧ g e ⊆ merged C)) s.2
  have hc := card_le_card he
  have hi := card_insert_le (merged C) (s.1 \ C)
  rw [card_sdiff_of_subset hs] at hi
  have hl := card_le_card hs
  rcases eq_or_lt_of_le (show 1 ≤ C.card from card_pos.2 h) with ha|ha
  · obtain ⟨b,rfl⟩ := card_eq_one.1 ha.symm
    have hb : b ∈ s.1 := hs (by simp)
    have H : insert (merged {b}) (s.1 \ {b}) = s.1 := by ext x; simp [merged]; grind
    by_cases h' : (next g s {b}).2 = s.2
    · left; exact Prod.ext H h'
    · right
      have hh := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨he,h'⟩)
      unfold mass
      change (insert (merged {b}) (s.1 \ {b})).card + _ < _
      rw [H]; exact Nat.add_lt_add_left hh _
  · right; unfold mass next; dsimp; omega
lemma sound {n m} (g : Fin m → Block n) (k t : ℕ) (s : State n m) (h : dp g k t s = true) : Red g k s := by
  induction t generalizing s with
  | zero => exact .stop (by simpa [dp] using h)
  | succ t ih =>
    simp [dp] at h
    rcases h with h|⟨C,hC,hn,hk,hr⟩
    · exact .stop h
    · exact .step hn hC hk (ih _ hr)
lemma complete {n m} {g : Fin m → Block n} {k s} (h : Red g k s) : ∀ t, mass s ≤ t → dp g k t s = true := by
  induction h with
  | stop h => intro t _; cases t <;> simp [dp,h]
  | @step s C hn hs hk _ ih =>
    intro t ht
    rcases shrink g s C hn hs with he|hl
    · rw [he] at ih; exact ih t ht
    · cases t with
      | zero => omega
      | succ t => simp [dp]; exact Or.inr ⟨C,hs,hn,hk,ih t (by omega)⟩
theorem OMA.solution : type_of% @OMA.S_mo_247852.main := by
  intro n m hn g k
  exact ⟨sound _ _ _ _, fun h => complete h _ le_rfl⟩
