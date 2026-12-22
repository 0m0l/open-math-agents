import OMAStatements.S_oeis_a342786

-- Problem: A342786: a(n) = position in A342753 of the base-2 representation of n.
-- Upstream: formal-conjectures statements/oeis-a342786.lean:0 (declaration OMA.S_oeis_a342786.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Proof: sp m = m - 1 - (m-1)/3 and tp m = (m-1)/3, so for m >= 1 the word w m is
-- 0 :: w (sp m) when 3 does not divide m and 1 :: w (tp m) when it does (with w 0 = []).
-- Hence w is injective and maps onto all 0/1-words. The binary word of n >= 1 starts with 1,
-- so it sits at a unique position 3j, and conversely w (3j) is the binary word of a unique n.

namespace W342786

open OMA.S_oeis_a342786

lemma sp_succ (n : ℕ) : sp (n + 1) = sp n + if sMem n then 1 else 0 := by
  unfold sp
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma tp_succ (n : ℕ) : tp (n + 1) = tp n + if tMem n then 1 else 0 := by
  unfold tp
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma sp_eq (n : ℕ) : sp n = n - 1 - (n - 1) / 3 := by
  induction n with
  | zero => simp [sp]
  | succ n ih =>
    rw [sp_succ, ih]
    by_cases h : sMem n
    · rw [if_pos h]
      unfold sMem at h
      omega
    · rw [if_neg h]
      unfold sMem at h
      omega

lemma tp_eq (n : ℕ) : tp n = (n - 1) / 3 := by
  induction n with
  | zero => simp [tp]
  | succ n ih =>
    rw [tp_succ, ih]
    by_cases h : tMem n
    · rw [if_pos h]
      unfold tMem at h
      omega
    · rw [if_neg h]
      unfold tMem at h
      omega

lemma w_zero : w 0 = [] := by
  rw [w]

lemma w_eq (m : ℕ) (hm : 1 ≤ m) :
    w m = if m % 3 = 0 then 1 :: w (tp m) else 0 :: w (sp m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  cases n with
  | zero =>
    have h1 : sp 1 = 0 := by rw [sp_eq]
    rw [w]
    simp [h1, w_zero]
  | succ n =>
    rw [w]
    by_cases h3 : n + 2 = 3
    · have h1 : tp 3 = 0 := by rw [tp_eq]
      have hn : n = 1 := by omega
      subst hn
      simp [h1, w_zero]
    · rw [if_neg h3]
      by_cases hs : sMem (n + 2)
      · rw [if_pos hs]
        unfold sMem at hs
        rw [if_neg (by omega)]
      · rw [if_neg hs]
        unfold sMem at hs
        rw [if_pos (by omega)]

lemma w_ne_nil (m : ℕ) (hm : 1 ≤ m) : w m ≠ [] := by
  rw [w_eq m hm]
  split_ifs <;> simp

lemma w_bin (m : ℕ) : ∀ x ∈ w m, x < 2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      rw [w_zero]
      simp
    · rw [w_eq m hpos]
      split_ifs with h
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · norm_num
        · exact ih (tp m) (by rw [tp_eq]; omega) x hx
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · norm_num
        · exact ih (sp m) (by rw [sp_eq]; omega) x hx

lemma w_inj : ∀ m m' : ℕ, w m = w m' → m = m' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro m' h
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      rcases Nat.eq_zero_or_pos m' with h0' | hpos'
      · exact h0'.symm
      · exact absurd (h.symm.trans w_zero) (w_ne_nil m' hpos')
    · rcases Nat.eq_zero_or_pos m' with h0' | hpos'
      · subst h0'
        exact absurd (h.trans w_zero) (w_ne_nil m hpos)
      · rw [w_eq m hpos, w_eq m' hpos'] at h
        split_ifs at h with h1 h2 h2
        · have ht := ih (tp m) (by rw [tp_eq]; omega) (tp m') (List.cons.inj h).2
          rw [tp_eq, tp_eq] at ht
          omega
        · simp at h
        · simp at h
        · have hs := ih (sp m) (by rw [sp_eq]; omega) (sp m') (List.cons.inj h).2
          rw [sp_eq, sp_eq] at hs
          have c1 : m % 3 = 1 ∨ m % 3 = 2 := by omega
          have c2 : m' % 3 = 1 ∨ m' % 3 = 2 := by omega
          rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> omega

lemma w_surj : ∀ u : List ℕ, (∀ x ∈ u, x < 2) → ∃ m, w m = u := by
  intro u
  induction u with
  | nil => intro _; exact ⟨0, w_zero⟩
  | cons x u ih =>
    intro hx
    obtain ⟨k, hk⟩ := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    have hx2 : x < 2 := hx x (by simp)
    rcases Nat.lt_succ_iff.mp hx2 |>.lt_or_eq with h0 | h1
    · have hx0 : x = 0 := by omega
      subst hx0
      refine ⟨3 * (k / 2) + k % 2 + 1, ?_⟩
      rw [w_eq _ (by omega), if_neg (by omega)]
      have : sp (3 * (k / 2) + k % 2 + 1) = k := by rw [sp_eq]; omega
      rw [this, hk]
    · subst h1
      refine ⟨3 * (k + 1), ?_⟩
      rw [w_eq _ (by omega), if_pos (by omega)]
      have : tp (3 * (k + 1)) = k := by rw [tp_eq]; omega
      rw [this, hk]

/-- uniqueness: a position of the binary word of `n` is `a n` -/
lemma a_eq (n m : ℕ) (hm : 1 ≤ m) (h : w m = (Nat.digits 2 n).reverse) : a n = m := by
  have hne : {m : ℕ | 1 ≤ m ∧ w m = (Nat.digits 2 n).reverse}.Nonempty := ⟨m, hm, h⟩
  have hmem := Nat.sInf_mem hne
  exact w_inj _ _ (hmem.2.trans h.symm)

/-- for `n ≥ 1` the word of `n` sits at a positive multiple of 3 -/
lemma exists_pos (n : ℕ) (hn : 1 ≤ n) :
    ∃ m, 1 ≤ m ∧ m % 3 = 0 ∧ w m = (Nat.digits 2 n).reverse := by
  have hn0 : n ≠ 0 := by omega
  have hbin : ∀ x ∈ (Nat.digits 2 n).reverse, x < 2 := by
    intro x hx
    exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hx)
  obtain ⟨m, hm⟩ := w_surj _ hbin
  have hdne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn0
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      rw [w_zero] at hm
      exact absurd (List.reverse_eq_nil_iff.mp hm.symm) hdne
    · exact hpos
  refine ⟨m, hm1, ?_, hm⟩
  by_contra h3
  rw [w_eq m hm1, if_neg h3] at hm
  have hlast := Nat.getLast_digit_ne_zero 2 hn0
  have h1 : (Nat.digits 2 n).reverse.head? = some 0 := by rw [← hm]; rfl
  rw [List.head?_reverse, List.getLast?_eq_some_getLast hdne] at h1
  exact hlast (Option.some.inj h1)

end W342786

open OMA.S_oeis_a342786

theorem OMA.solution : type_of% @OMA.S_oeis_a342786.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- MapsTo
    intro n hn
    obtain ⟨m, hm1, hm3, hm⟩ := W342786.exists_pos n hn
    have := W342786.a_eq n m hm1 hm
    show 1 ≤ a n / 3
    rw [this]
    omega
  · -- InjOn
    intro n hn n' hn' h
    obtain ⟨m, hm1, hm3, hm⟩ := W342786.exists_pos n hn
    obtain ⟨m', hm1', hm3', hm'⟩ := W342786.exists_pos n' hn'
    have e := W342786.a_eq n m hm1 hm
    have e' := W342786.a_eq n' m' hm1' hm'
    have h' : a n / 3 = a n' / 3 := h
    rw [e, e'] at h'
    have hmm : m = m' := by omega
    subst hmm
    have hd : Nat.digits 2 n = Nat.digits 2 n' := List.reverse_injective (hm.symm.trans hm')
    exact Nat.digits_inj_iff.mp hd
  · -- SurjOn
    intro j hj
    have hj1 : 1 ≤ j := hj
    have hw := W342786.w_eq (3 * j) (by omega)
    rw [if_pos (by omega)] at hw
    set v := w (tp (3 * j)) with hv
    have hvbin : ∀ x ∈ v, x < 2 := W342786.w_bin _
    set L : List ℕ := (1 :: v).reverse with hL
    have hLbin : ∀ l ∈ L, l < 2 := by
      intro l hl
      rw [hL, List.mem_reverse] at hl
      rcases List.mem_cons.mp hl with rfl | hl
      · norm_num
      · exact hvbin l hl
    have hLlast : ∀ h : L ≠ [], L.getLast h ≠ 0 := by
      intro h
      simp [hL]
    have hdig : Nat.digits 2 (Nat.ofDigits 2 L) = L := Nat.digits_ofDigits 2 (by norm_num) L hLbin hLlast
    refine ⟨Nat.ofDigits 2 L, ?_, ?_⟩
    · show 1 ≤ Nat.ofDigits 2 L
      by_contra h0
      have h00 : Nat.ofDigits 2 L = 0 := by omega
      rw [h00] at hdig
      simp [hL] at hdig
    · show a (Nat.ofDigits 2 L) / 3 = j
      have := W342786.a_eq (Nat.ofDigits 2 L) (3 * j) (by omega) (by rw [hdig, hL, List.reverse_reverse, hw])
      rw [this]
      omega
