import OMAReductions.R_oeis_a350768_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex)

open OMA.S_oeis_a350768

-- The multiplicity formula is also observed by Michael De Vlieger (OEIS)
-- and @JohnnyHBomb (histogram computation in the A350768 notes).
private lemma prefix_len (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n h => simp [terms, h]

private lemma emit_next (t : ℕ) : a (t + 2) = OMA.S_oeis_a350768.next (terms t) := by
  simp [a, terms, List.getD, prefix_len]

theorem OMA.solution : OMA.R_oeis_a350768_R1.H1 := by
  intro t
  let l := terms t
  let k := l.count (l.getD 0 0)
  have hmem : l.getD 0 0 ∈ l := by
    cases t <;> simp [l, terms, List.getD]
  refine ⟨k, List.count_pos_iff.mpr hmem, ?_⟩
  rw [emit_next]
  let keep : ℕ → Bool := fun x => decide (l.count x = k)
  change (l.filter keep).length = k * (l.toFinset.filter fun x => l.count x = k).card
  rw [← List.sum_toFinset_count_eq_length]
  have hs : (l.filter keep).toFinset = l.toFinset.filter fun x => l.count x = k := by
    ext x
    simp [keep]
  rw [← hs, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  rw [List.count_filter hx']
  exact of_decide_eq_true hx'
