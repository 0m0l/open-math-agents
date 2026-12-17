import OMAStatements.S_oeis_a229623

open OMA.S_oeis_a229623

lemma W (a : ℕ) (l : List ℕ) :
    Nat.ofDigits 10 (a :: (l ++ [a])) = a + 10 * Nat.ofDigits 10 l + 10 * 10 ^ l.length * a := by
  rw [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_singleton]; ring

lemma P (h : ℕ) : 9 * h + 1 ≤ 10 ^ h := by
  induction h with
  | zero => decide
  | succ h ih => rw [pow_succ]; omega

lemma O {s : List ℕ} (hp : s.Palindrome) (hl : 2 ≤ s.length) : ∃ a t, s = a :: (t ++ [a]) := by
  cases hp with
  | nil | singleton => simp at hl
  | cons_concat a => exact ⟨a, _, rfl⟩

lemma U {a b u v p g h s t : ℕ} (ha : a < 10)
    (hab : a ≠ b) (hu : u < p) (hv : v < p) (ht : t ≤ u) (hs : s ≤ 18 * h)
    (he : a + 10 * u + 10 * p * a = (b + 10 * v + 10 * p * b) + g)
    (htot : 10 ^ h * g = s + (a + t + a)) : False := by
  have : b < a := by
    by_contra!
    nlinarith [Nat.mul_le_mul_left (10 * p) (show a + 1 ≤ b by omega)]
  have hg : 11 + 10 * u ≤ g := by nlinarith
  obtain _ | h := h
  · simp at hs htot
    obtain rfl : a = b + 1 := by nlinarith
    rw [Nat.mul_add] at he
    omega
  · nlinarith [P (h + 1), Nat.mul_le_mul_left (10 ^ (h + 1)) hg]

lemma S {l r : List ℕ} (hl : l.Palindrome) (hr : r.Palindrome)
    (hl0 : l.length = r.length) (dl : ∀ d ∈ l, d < 10) (dr : ∀ d ∈ r, d < 10)
    (h s g : ℕ) (hs : s ≤ 18 * h) (hw : 4 ≤ 2 * h + l.length) (hg : 0 < g)
    (hV : Nat.ofDigits 10 l = Nat.ofDigits 10 r + g) (hS : 10 ^ h * g = s + l.sum) : False := by
  induction hl generalizing r h s g with
  | nil => simp at hV; omega
  | singleton a =>
    have := dl a (by simp)
    obtain ⟨h, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by simp at hw; omega⟩
    have := P h
    have := Nat.le_mul_of_pos_right (10 ^ (h + 1)) hg
    rw [pow_succ] at *
    simp at hS hw
    omega
  | @cons_concat a l hl ih =>
    cases hr with
    | nil | singleton => simp at hl0
    | @cons_concat b r hr =>
      have hn : l.length = r.length := by simpa using hl0
      have ha := dl a (by simp)
      have dl' : ∀ d ∈ l, d < 10 := fun d hd => dl d (by simp [hd])
      have dr' : ∀ d ∈ r, d < 10 := fun d hd => dr d (by simp [hd])
      rw [W, W, ← hn] at hV
      simp at hS hw
      by_cases hab : a = b
      · subst b
        have hg' : g = 10 * (Nat.ofDigits 10 l - Nat.ofDigits 10 r) := by omega
        refine ih hr hn dl' dr' (h + 1) (s + a + a) (g / 10) (by omega) (by omega) (by omega) (by omega) ?_
        rw [pow_succ, Nat.mul_assoc, show 10 * (g / 10) = g by omega]
        omega
      · exact U ha hab (Nat.ofDigits_lt_base_pow_length (by decide) dl')
          (hn ▸ Nat.ofDigits_lt_base_pow_length (by decide) dr')
          (Nat.sum_le_ofDigits l (by decide)) hs hV (by omega)

lemma N (k : ℕ) : Nat.digits 10 (10 ^ k - 1) = List.replicate k 9 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := Nat.one_le_pow k 10 (by decide)
    rw [List.replicate_succ, ← ih, pow_succ, Nat.digits_def' (by decide) (by omega)]
    congr 2 <;> omega

lemma C (x : ℕ) (hx : 1000 ≤ x) : qualifies x ↔ ∃ k, 3 ≤ k ∧ x = 10 ^ k + 1 := by
  constructor
  · rintro ⟨hp, hq⟩
    have hL : 3 < (Nat.digits 10 x).length := (Nat.lt_digits_length_iff (by decide) x).2 hx
    rcases (Nat.le_length_digits_le 10 _ x (Nat.sub_le _ (Nat.digits 10 x).sum)).lt_or_eq with hl | heq
    · obtain ⟨a, t, ht⟩ := O hp (by omega)
      have ha : a < 10 := Nat.digits_lt_base (by decide) (by rw [ht]; simp)
      have hs := Nat.digit_sum_le 10 x
      have := Nat.sum_le_ofDigits t (by decide : 1 ≤ 10)
      have hV : x = a + 10 * Nat.ofDigits 10 t + 10 * 10 ^ t.length * a := by
        rw [← W, ← ht, Nat.ofDigits_digits]
      simp [ht] at hl hs hL
      have := (Nat.digits_length_le_iff (by decide) _).1 hl
      rw [pow_succ'] at this
      have : 0 < 10 ^ t.length := by positivity
      obtain rfl : a = 1 := by
        have := Nat.getLast_digit_ne_zero 10 (m := x) (by omega)
        simp [ht] at this
        by_contra
        have := Nat.mul_le_mul_left (10 * 10 ^ t.length) (show 2 ≤ a by omega)
        omega
      exact ⟨t.length + 1, by omega, by rw [pow_succ']; omega⟩
    · have := Nat.digit_sum_le 10 x
      have := Nat.getLast_digit_ne_zero 10 (m := x) (by omega)
      have := List.le_sum_of_mem (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero (b := 10).2 (by omega : x ≠ 0)))
      exact (S hp hq heq.symm (fun _ => Nat.digits_lt_base (by decide))
        (fun _ => Nat.digits_lt_base (by decide)) 0 0 (Nat.digits 10 x).sum (by decide) (by omega)
        (by omega) (by simp only [Nat.ofDigits_digits]; omega) (by simp)).elim
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have : Nat.digits 10 (10 ^ (j + 1) + 1) = 1 :: (List.replicate j 0 ++ [1]) := by
      simpa [add_comm] using (Nat.digits_append_zeroes_append_digits (b := 10) (k := j) (by decide) one_pos (n := 1)).symm
    simp [qualifies, this, N, -Nat.digits_of_two_le_of_pos, List.Palindrome.iff_reverse_eq]

instance : DecidablePred qualifies := fun n => by unfold qualifies; infer_instance

theorem OMA.solution : type_of% @OMA.S_oeis_a229623.main := by
  have hp : StrictMono (10 ^ · + 1 : ℕ → ℕ) := fun i j h => by
    simp [Nat.pow_lt_pow_right (by decide : 1 < 10) h]
  have hq (k) (hk : 3 ≤ k) : qualifies (10 ^ k + 1) :=
    (C _ (by have : 10 ^ 3 ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hk; omega)).2 ⟨k, hk, rfl⟩
  have hc (r : ℕ) : Nat.count qualifies (10 ^ (r + 3) + 1) = 20 + r := by
    induction r with
    | zero => set_option maxRecDepth 10000 in decide +kernel
    | succ r ih =>
      have := Nat.count_succ_eq_succ_count (hq (r + 3) (by omega))
      suffices Nat.count qualifies (10 ^ (r + 3) + 1 + 1) = Nat.count qualifies (10 ^ (r + 1 + 3) + 1) by omega
      refine le_antisymm (Nat.count_monotone _ (hp (by omega : r + 3 < r + 1 + 3))) ?_
      by_contra! h
      obtain ⟨x, ⟨h1, h2⟩, hx⟩ := Nat.exists_of_count_lt_count h
      have : 10 ^ 3 ≤ 10 ^ (r + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      obtain ⟨k, -, rfl⟩ := (C x (by omega)).1 hx
      have := hp.lt_iff_lt.1 h2
      have := hp.lt_iff_lt.1 (by omega : 10 ^ (r + 3) + 1 < 10 ^ k + 1)
      omega
  intro n hn
  rw [show n - 1 = 20 + (n - 21) by omega, show n - 18 = n - 21 + 3 by omega, ← hc]
  exact Nat.nth_count (hq _ (by omega))
