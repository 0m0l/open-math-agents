import OMAStatements.S_mo_194510
import Mathlib.Tactic

open OMA.S_mo_194510

private def potential (a b : ℕ) : ℤ :=
  (a : ℤ) - b - (if b < a then 1 else 0)

private theorem step_bound (i a b : ℕ) :
    potential (simple i a) (simple i b) ≤ potential a b + 1 := by
  unfold potential simple
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

private theorem length_bound (w : List ℕ) (a b : ℕ) :
    potential (evaluate w a) (evaluate w b) ≤ potential a b + (w.length : ℤ) := by
  induction w with
  | nil => simp [evaluate]
  | cons i w ih =>
    have hs := step_bound i (evaluate w a) (evaluate w b)
    change potential (simple i (evaluate w a)) (simple i (evaluate w b)) ≤
      potential a b + ((w.length + 1 : ℕ) : ℤ)
    omega

private theorem word_indices (n : ℕ) : ∀ i ∈ word n, i ≤ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    intro i hi
    simp only [word, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h
    · exact h.le
    · exact (ih i h).trans (Nat.le_succ n)
    · exact h.le

private theorem word_value (n : ℕ) :
    evaluate (word n) = Equiv.swap 0 (n + 1) := by
  induction n with
  | zero => simp [word, evaluate, simple]
  | succ n ih =>
    unfold evaluate at ih ⊢
    simp only [word, List.map_cons, List.map_append, List.map_nil, List.prod_cons,
      List.prod_append, List.prod_nil, mul_one]
    rw [ih, ← mul_assoc, Equiv.mul_swap_eq_swap_mul]
    have hs : simple (n + 1) 0 = 0 := by
      unfold simple
      apply Equiv.swap_apply_of_ne_of_ne <;> omega
    rw [hs]
    simp [simple, mul_assoc]

private theorem word_length (n : ℕ) : (word n).length = 2 * n + 1 := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    simp [word, ih]
    omega

private theorem first_count (n : ℕ) : (word n).count 0 = 1 := by
  induction n <;> simp_all [word, List.count_append]

private theorem last_count (n : ℕ) (h : 0 < n) : (word n).count n = 2 := by
  cases n with
  | zero => omega
  | succ n =>
    have hnot : n + 1 ∉ word n := by
      intro hm
      have hle := word_indices n (n + 1) hm
      omega
    simp [word, List.count_append, List.count_eq_zero_of_not_mem hnot]

theorem OMA.solution : type_of% @OMA.S_mo_194510.main := by
  intro n
  refine ⟨word_indices n, word_value n, word_length n, ?_, fun hn => ⟨first_count n, last_count n hn⟩⟩
  intro w _ hw
  have h := length_bound w 0 (n + 1)
  simp [hw, potential] at h
  rw [word_length]
  omega
