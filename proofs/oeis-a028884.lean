import OMAStatements.S_oeis_a028884

-- Credit: @rohsiwon1-cloud
-- Shorter proof of the result first proved here by @caa1982 (PR #25834).
-- Count the OFF cells in a single progression and the discriminants together with squares.
open OMA.S_oeis_a028884 Finset

private instance : DecidablePred IsDisc := fun _ => by unfold IsDisc; infer_instance

set_option maxHeartbeats 2000000 in
private lemma lit (t : ℕ) (i : ℤ) : state t i = true ↔
    -(t : ℤ) ≤ i ∧ i ≤ t ∧ (i ≤ 1 - t ∨ (t : ℤ) - 1 ≤ i ∨ i % 2 = 1) := by
  induction t generalizing i with
  | zero => simp [state]; omega
  | succ t ih =>
    have rule (l c r) : rule94 l c r = true ↔
        (l = true ∨ c = true ∨ r = true) ∧ ¬(l = true ∧ r = true) := by
      cases l <;> cases c <;> cases r <;> decide
    simp only [state, rule, ih, Nat.cast_succ]
    rcases Int.emod_two_eq_zero_or_one i with h | h <;> omega

private lemma row (t : ℕ) : onCells (t + 2) = t + 4 + t % 2 := by
  let r := range (2 * (t + 2) + 1)
  let P := fun j : ℕ => state (t + 2) ((j : ℤ) - (t + 2 : ℕ)) = true
  have off : r.filter (fun j => ¬ P j) =
      (range (2 * (t / 2) + 1)).image (fun k => 2 * k + 2 + t % 2) := by
    ext j
    simp only [r, P, mem_filter, mem_range, mem_image, lit, Nat.cast_add, Nat.cast_ofNat]
    constructor
    · intro h
      exact ⟨(j - 2) / 2, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  have e := card_filter_add_card_filter_not (s := r) P
  rw [off, card_image_of_injective _ (by intro a b hab; dsimp at hab; omega), card_range,
    show r.card = 2 * (t + 2) + 1 from card_range _] at e
  change (r.filter P).card = _
  omega

private lemma total (t : ℕ) :
    2 * A265284 (t + 1) + 8 + 2 * (t + 5) = (t + 5)^2 + (t + 5) % 2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    unfold A265284 at *
    rw [show t + 1 + 1 = t + 2 by rfl] at ih
    rw [sum_range_succ, row, show (t + 1 + 5)^2 = (t + 5)^2 + 2*t + 11 by ring]
    omega

private lemma residue (k : ℕ) : k^2 % 4 = k % 2 := by
  rw [sq, Nat.mul_mod]
  have h := Nat.mod_lt k (by decide : 0 < 4)
  interval_cases e : k % 4 <;> norm_num <;> omega

private lemma count_both (m : ℕ) :
    Nat.count IsDisc m + Nat.count IsSquare m = (m + 3) / 4 + (m + 2) / 4 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.count_succ, Nat.count_succ IsSquare]
    have h : IsSquare m → m % 4 ≤ 1 := by
      rintro ⟨k, rfl⟩
      rw [← sq, residue]
      omega
    by_cases s : IsSquare m
    · rw [if_neg (show ¬ IsDisc m from fun d => d.2 s), if_pos s]
      have := h s
      omega
    · rw [if_neg s]
      split <;> rename_i d <;> simp only [IsDisc, s, not_false_eq_true, and_true] at d <;> omega

private lemma between (m r : ℕ) (lo : r^2 < m) (hi : m < (r+1)^2) :
    ¬ IsSquare m ∧ Nat.count IsSquare m = r + 1 := by
  rw [sq] at lo hi
  have cut (k : ℕ) : k * k < m ↔ k < r + 1 := by
    exact ⟨fun h => Nat.mul_self_lt_mul_self_iff.mp (h.trans hi),
      fun h => lt_of_le_of_lt (Nat.mul_self_le_mul_self_iff.mpr (Nat.le_of_lt_succ h)) lo⟩
  constructor
  · rintro ⟨k, rfl⟩
    exact Nat.not_lt_of_ge (Nat.mul_self_lt_mul_self_iff.mp lo)
      (Nat.mul_self_lt_mul_self_iff.mp hi)
  · rw [Nat.count_eq_card_filter_range, show (range m).filter IsSquare =
        (range (r + 1)).image (fun k => k * k) by
      ext j
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hj, k, rfl⟩; exact ⟨k, (cut k).1 hj, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨(cut k).2 hk, k, rfl⟩,
      card_image_of_injective _ (fun _ _ h => Nat.mul_self_inj.mp h), card_range]

theorem OMA.solution : type_of% @OMA.S_oeis_a028884.main := by
  intro n hn
  suffices IsDisc (a n) ∧ Nat.count IsDisc (a n) = A265284 (n - 1) by
    rw [← this.2, A079896, Nat.nth_count this.1]
  match n with
  | 0 => omega
  | 1 => decide +kernel
  | t + 2 =>
    have he : a (t+2) + 8 = (t+5)^2 :=
      Nat.sub_add_cancel (show 8 ≤ (t+5)^2 by nlinarith)
    have ⟨hn, hc⟩ := between (a (t+2)) (t+4) (by nlinarith) (by nlinarith)
    have hr := residue (t + 5)
    have ht := total t
    have hb := count_both (a (t + 2))
    rw [show t + 2 - 1 = t + 1 by rfl]
    exact ⟨⟨by omega, hn⟩, by omega⟩
