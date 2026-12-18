import OMAStatements.S_oeis_a277109

/-
steps m = steps (collatz m) + 1 for m ≠ 1 (Nat.find_comp_succ), so steps (2x) = steps x + 1;
then halve the even members of the run, cancelling the +1 in ℕ∞ with simp.
-/

open OMA.S_oeis_a277109

lemma G (m : ℕ) (hm : m ≠ 1) : steps m = steps (collatz m) + 1 := by
  unfold steps
  split_ifs with h1 h2 h2
  · rw [Nat.find_comp_succ h1 h2 hm]; rfl
  · rcases h1 with ⟨_|i, hi⟩
    exacts [absurd hi hm, absurd ⟨i, hi⟩ h2]
  · exact absurd ⟨_+1, Nat.find_spec h2⟩ h1
  · rfl

lemma S (x : ℕ) : steps (2*x) = steps x + 1 := by
  rw [G _ (by omega)]; simp [collatz]

theorem OMA.solution : type_of% @OMA.S_oeis_a277109.main := by
  rintro (_|m) (_|j) hn hk ⟨-, h, h'⟩ <;> try omega
  simp only [RunLength, Nat.add_sub_cancel, pow_succ'] at *
  have := @Nat.lt_two_pow_self j
  have b := h 2 (by omega) (by omega)
  rw [← Nat.mul_add_one, S] at b
  refine ⟨by omega, fun i a c => by simpa [← b, ← Nat.mul_add, S] using h (2*i) (by omega) (by omega),
    fun c => h' ?_⟩
  rw [← b, ← c, ← S]; congr 1; omega
