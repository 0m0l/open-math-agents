import OMAStatements.S_oeis_a109733

/- Jonathan Cross's conjecture, statement #23631 and first proof #23761.
   A zero-based digit index selects its parent by halving and selects
   the tens or units digit by parity. Three such selections suffice. -/
namespace ASCIISequence
open OMA.S_oeis_a109733

def digit (x i : ℕ) : ℕ := (if i % 2 = 0 then x / 10 else x) % 10

theorem stream_bound (a : ℕ → ℕ) (n : ℕ) :
    ∀ x ∈ digitString a n, x < 10 := by
  induction n with
  | zero => simp [digitString]
  | succ n ih =>
    intro x hx
    simp only [digitString, List.mem_append, List.mem_reverse] at hx
    exact hx.elim (ih x) (Nat.digits_lt_base (by decide))

theorem bounds (a : ℕ → ℕ) (h : SelfASCII a) (i : ℕ) :
    48 ≤ a (i+1) ∧ a (i+1) ≤ 57 := by
  have eq := h (i+1) (by omega)
  by_cases hi : i < (digitString a (i+1)).length
  · simp only [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi] at eq
    have := stream_bound a (i+1) _ (List.getElem_mem hi)
    omega
  · rw [Nat.add_sub_cancel, List.getD_eq_default _ _ (Nat.le_of_not_gt hi)] at eq
    omega

theorem digitAt (a : ℕ → ℕ) (h : ∀ i, 48 ≤ a (i+1) ∧ a (i+1) ≤ 57) (n : ℕ) :
    (digitString a n).length = 2*n ∧ ∀ i < 2*n,
    (digitString a n).getD i 0 = digit (a (i/2+1)) i := by
  induction n with
  | zero => simp [digitString]
  | succ n ih =>
    have pair : (Nat.digits 10 (a (n+1))).reverse = [a (n+1)/10, a (n+1)%10] := by
      obtain ⟨lo,hi⟩ := h n
      generalize a (n+1) = x at *
      interval_cases x <;> decide
    simp only [digitString, pair, List.length_append, List.length_cons, List.length_nil, ih.1]
    refine ⟨by omega, fun i hi => ?_⟩
    by_cases old : i < 2*n
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact ih.2 _ old
    rw [List.getD_append_right _ _ _ _ (by omega), ih.1]
    have par : i / 2 = n := by omega
    rw [par]
    obtain ⟨lo,hi'⟩ := h n
    rcases (show i-2*n=0 ∧ i%2=0 ∨ i-2*n=1 ∧ i%2=1 by omega) with ⟨e,r⟩ | ⟨e,r⟩
    · simp [e, digit, r, List.getD]
      omega
    · simp [e, digit, r, List.getD]

def code : ℕ → ℕ
  | 0 => 53
  | n+1 => 48 + digit (code ((n+1)/2)) (n+1)
termination_by n => n
decreasing_by omega

theorem rule (i : ℕ) : code i = 48 + digit (code (i/2)) i := by
  cases i with
  | zero => rw [code]; decide
  | succ i => rw [code]

end ASCIISequence

open OMA.S_oeis_a109733 ASCIISequence in
theorem OMA.solution : type_of% @OMA.S_oeis_a109733.main := by
  constructor
  · let a (n : ℕ) := code (n-1)
    have hb (i : ℕ) : 48 ≤ a (i+1) ∧ a (i+1) ≤ 57 := by
      simp only [a, Nat.add_sub_cancel]
      rw [rule i]; unfold digit; omega
    refine ⟨a, ?_⟩
    intro n hn
    obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1, by omega⟩
    rw [Nat.add_sub_cancel, (digitAt a hb (i+1)).2 i (by omega)]
    simpa [a] using rule i
  · intro a h n hn
    have eq (i : ℕ) : a (i+1) = 48 + digit (a (i/2+1)) i := by
      simpa only [Nat.add_sub_cancel, (digitAt a (bounds a h) (i+1)).2 i (by omega)] using
        h (i+1) (by omega)
    obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1, by omega⟩
    have e₀ := eq i
    have e₁ := eq (i/2)
    have e₂ := eq (i/2/2)
    have b := bounds a h (i/2/2/2)
    unfold digit at e₀ e₁ e₂
    split_ifs at e₀ e₁ e₂ <;> omega
