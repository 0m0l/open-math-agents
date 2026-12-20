import OMAStatements.S_oeis_a159619
import Mathlib.Tactic

open OMA.S_oeis_a159619

lemma OMA.A159619Proof.h {s : Set ℕ} {k : ℕ} (hk : k ∈ s) (h : ∀ m < k, m ∉ s) : sInf s = k :=
  (Nat.sInf_le hk).antisymm (not_lt.1 fun hk' => h _ hk' (Nat.sInf_mem ⟨k, hk⟩))

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a159619.main) := by
  have v1 : a026491 1 = 4 := ?_
  have v2 : a026491 2 = 5 := ?_
  have v3 : a026491 3 = 8 := ?_
  · intro h
    have h1 := h 1 (by norm_num)
    rw [v3] at h1
    norm_num [a] at h1
  all_goals
    rw [a026491]
    try simp only [*]
    apply OMA.A159619Proof.h <;> try intro n hn; interval_cases n
    all_goals norm_num [a001285, thueBlock, a026491]
