import OMAReductions.R_oeis_a372128_R1

/-!
One-bit tests for Sigrist's sequence. A fresh flip at bit s certifies a whole
Boolean subcube: below the chosen left value, all masks consisting of bit s
and any subset of the parent have occurred. The two questions are recurrence
of the flips, and whether their parents can be confined to a bit slice.
These are sufficient conditions, not claimed necessary for the conjecture.
-/

namespace OMA.R_oeis_a372128_R1_H1_R1
open OMA.S_oeis_a372128 OMA.R_oeis_a372128_R1

/-- At each positive bit level, arbitrarily late parents have a fresh flip. -/
def H1 : Prop := ∀ s : ℕ, 0 < s → ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
    (2^s ||| a (k+1)) ∉ terms k

/-- If a bit has recurrent fresh flips, their parents cannot eventually
all have a specified lower bit clear. -/
def H2 : Prop := ∀ r s : ℕ, r < s →
    (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ (2^s ||| a (k+1)) ∉ terms k) →
    ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ (2^s ||| a (k+1)) ∉ terms k ∧
      (2^r ||| a (k+1)) = a (k+1)

theorem eventually_above (b : ℕ) : ∃ N : ℕ, ∀ i ≥ N, b < a (i+1) := by
  induction b with
  | zero => exact ⟨0, fun i _ => seq_pos (i+1) (by omega)⟩
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases h : ∃ j : ℕ, a (j+1) = b+1
    · obtain ⟨j,hj⟩ := h
      refine ⟨max N (j+1), fun i hi => ?_⟩
      have hb := hN i (by omega)
      by_contra! he
      have eq : i+1 = j+1 := seq_injective (Nat.succ_pos i) (Nat.succ_pos j)
        (show a (i+1) = a (j+1) by omega)
      omega
    · refine ⟨N, fun i hi => ?_⟩
      have hb := hN i hi
      have ne : a (i+1) ≠ b+1 := fun e => h ⟨i,e⟩
      omega

/-- The certificate applies simultaneously to all submasks u of the parent.
It permits any mask d, not just a single bit. -/
theorem cube {k d u : ℕ} (fresh : (d ||| a (k+1)) ∉ terms k)
    (sub : (u ||| a (k+1)) = a (k+1)) (pos : 0 < (d ||| u))
    (small : (d ||| u) < a (k+1)) (bound : (d ||| u) < a (2*k+2)) :
    (d ||| u) ∈ terms k := by
  by_contra missing
  have eq : (d ||| u ||| a (k+1)) = (d ||| a (k+1)) := by
    rw [Nat.or_assoc, sub]
  have ne : (d ||| u ||| a (k+1)) ≠ (d ||| u) :=
    ne_of_gt (lt_of_lt_of_le small Nat.right_le_or)
  have least := (pick_least (parent_mem k) ((history_valid k).2 _ (parent_mem k))).2
  rw [parent_eq_value] at least
  rw [left_value, parent_eq_value] at bound
  exact (not_le_of_gt bound) (least ⟨pos, missing, by rw [eq]; exact fresh, ne⟩)

/-- In particular, a permanent omission forces every decomposition of that
mask into two parts to lose all late fresh tests on the corresponding slice. -/
theorem obstruction {d u : ℕ} (pos : 0 < (d ||| u))
    (missing : ∀ t, (d ||| u) ∉ terms t) :
    ∃ N, ∀ k ≥ N, (u ||| a (k+1)) = a (k+1) →
      (d ||| a (k+1)) ∈ terms k := by
  obtain ⟨N,hN⟩ := eventually_above (d ||| u)
  refine ⟨N, fun k hk sub => ?_⟩
  by_contra fresh
  exact missing k (cube fresh sub pos (hN k hk) (hN (2*k+1) (by omega)))

theorem even_or_right {m t : ℕ} (hm : m ∈ terms t) (big : 1 < m)
    (noRight : ∀ j, a (2*j+3) ≠ m) : ∃ k, a (2*k+2) = m := by
  induction t with
  | zero => simp [terms] at hm; omega
  | succ t ih =>
    have step : terms (t+1) = a (2*t+3) :: a (2*t+2) :: terms t := by
      rw [right_value, left_value, ← parent_eq_value]
      rfl
    rw [step, List.mem_cons, List.mem_cons] at hm
    rcases hm with e | e | old
    · exact False.elim (noRight t e.symm)
    · exact ⟨t,e.symm⟩
    · exact ih old

theorem main : H1 → H2 → OMA.R_oeis_a372128_R1.H1 := by
  intro recurs spread r s hrs skip
  have lt : (2:ℕ)^r < 2^s := Nat.pow_lt_pow_right (by decide) hrs
  have eq : (2^s ||| 2^r : ℕ) = 2^r + 2^s := by
    rw [Nat.or_comm, Nat.or_two_pow_eq_add_of_lt lt]
  have big : 1 < (2:ℕ)^r + 2^s := by
    have : 0 < (2:ℕ)^r := by positivity
    omega
  have found : ∃ t, (2^s ||| 2^r : ℕ) ∈ terms t := by
    by_contra! miss
    obtain ⟨N,hN⟩ := obstruction (by omega) miss
    obtain ⟨k,hk,fresh,sub⟩ := spread r s hrs (recurs s (by omega)) N
    exact fresh (hN k hk sub)
  rw [eq] at found
  obtain ⟨t,ht⟩ := found
  apply even_or_right ht big
  intro k h
  obtain ⟨p,q⟩ := (right_two_bits_iff hrs).mp h
  exact skip k p q

end OMA.R_oeis_a372128_R1_H1_R1
