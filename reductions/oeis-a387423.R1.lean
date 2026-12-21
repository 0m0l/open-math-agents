import OMAStatements.S_oeis_a387423

/-!
# Binary prefix characterization of A387423(n) = 0

Unconditionally proves Part (1) of `OMA.S_oeis_a387423.main`:
  `a n = 0 ↔ ∃ k r : ℕ, r < 2 ^ k ∧ ArithmeticFunction.sigma 1 n = 2 ^ k * n + r`
for all `1 ≤ n`, by proving `(Nat.digits 2 n).length - cp ... = 0 ↔ (Nat.digits 2 n).reverse <+: (Nat.digits 2 m).reverse`,
and establishing the exact arithmetic equivalence between reversed-digit prefix inclusion and
`m = 2 ^ k * n + r` with `r < 2 ^ k`. Also resolves `n = 1` and `k = 0` unconditionally, reducing
Part (2) to `2 ≤ n` and `1 ≤ k` split by `Even n` (`H1`) and `Odd n` (`H2`).
-/

namespace OMA.R_oeis_a387423_R1

open OMA.S_oeis_a387423

private lemma length_sub_cp_eq_zero_iff_isPrefix (xs ys : List ℕ) :
    xs.length - cp xs ys = 0 ↔ xs <+: ys := by
  induction xs generalizing ys with
  | nil => simp [cp]
  | cons x xs ih =>
    cases ys with
    | nil => simp [cp]
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        simp only [cp, ↓reduceIte, List.length_cons, List.cons_prefix_cons, true_and]
        rw [Nat.add_comm xs.length 1, Nat.add_sub_add_left, ih ys]
      · simp [cp, hxy]

private lemma ofDigits_replicate_zero (m : ℕ) :
    Nat.ofDigits 2 (List.replicate m 0) = 0 := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, Nat.ofDigits, ih]

private lemma ofDigits_lt_pow_length (l : List ℕ) (hl : ∀ d ∈ l, d < 2) :
    Nat.ofDigits 2 l < 2 ^ l.length := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons d l ih =>
    have hd : d < 2 := hl d (by simp)
    have hl' : ∀ x ∈ l, x < 2 := fun x hx => hl x (by simp [hx])
    have ih' := ih hl'
    simp only [Nat.ofDigits, Nat.cast_id, List.length_cons, pow_succ']
    omega

private lemma digits_length_le_of_lt_pow {r k : ℕ} (hr : r < 2 ^ k) :
    (Nat.digits 2 r).length ≤ k := by
  by_contra hlt
  push Not at hlt
  have hpos : (Nat.digits 2 r).length ≠ 0 := by omega
  have hne : r ≠ 0 := by
    intro hr0
    subst hr0
    simp at hpos
  have h1 := Nat.base_pow_length_digits_le 2 r (by decide) hne
  have h2 : 2 ^ (k + 1) ≤ 2 ^ (Nat.digits 2 r).length := Nat.pow_le_pow_right (by decide) hlt
  rw [pow_succ'] at h2
  omega

private lemma digits_two_ne_nil {n : ℕ} (hn : 1 ≤ n) : Nat.digits 2 n ≠ [] := by
  intro h0
  have hof := Nat.ofDigits_digits 2 n
  rw [h0] at hof
  simp [Nat.ofDigits] at hof
  omega

private lemma digits_two_getLast_ne_zero (n : ℕ) (hn : 1 ≤ n) :
    (Nat.digits 2 n).getLast (digits_two_ne_nil hn) ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hpos : 0 < n := hn
    have h_eq : Nat.digits 2 n = n % 2 :: Nat.digits 2 (n / 2) :=
      Nat.digits_def' (by decide) hpos
    simp only [h_eq]
    by_cases hdiv : n / 2 = 0
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [Nat.digits]
    · have h1 : 1 ≤ n / 2 := by omega
      have hlt : n / 2 < n := Nat.div_lt_self hpos (by decide)
      have hne : Nat.digits 2 (n / 2) ≠ [] := digits_two_ne_nil h1
      simp only [List.getLast_cons hne]
      exact ih (n / 2) hlt h1

private lemma isPrefix_digits_reverse_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (Nat.digits 2 n).reverse <+: (Nat.digits 2 m).reverse ↔
      ∃ k r : ℕ, r < 2 ^ k ∧ m = 2 ^ k * n + r := by
  constructor
  · rintro ⟨t, ht⟩
    have hrev : Nat.digits 2 m = t.reverse ++ Nat.digits 2 n := by
      have := congrArg List.reverse ht
      simpa [List.reverse_append] using this.symm
    refine ⟨t.reverse.length, Nat.ofDigits 2 t.reverse, ?_, ?_⟩
    · apply ofDigits_lt_pow_length
      intro d hd
      have hmem : d ∈ Nat.digits 2 m := by rw [hrev]; exact List.mem_append_left _ hd
      exact Nat.digits_lt_base (by decide) hmem
    · have hof := Nat.ofDigits_digits 2 m
      rw [hrev, Nat.ofDigits_append, Nat.ofDigits_digits 2 n] at hof
      linarith
  · rintro ⟨k, r, hr, rfl⟩
    have hlen : (Nat.digits 2 r).length ≤ k := digits_length_le_of_lt_pow hr
    let l : List ℕ := Nat.digits 2 r ++ List.replicate (k - (Nat.digits 2 r).length) 0
    have hl_len : l.length = k := by
      dsimp [l]
      simp [hlen]
    have hl_lt : ∀ d ∈ l, d < 2 := by
      intro d hd
      dsimp [l] at hd
      rcases List.mem_append.mp hd with hd1 | hd2
      · exact Nat.digits_lt_base (by decide) hd1
      · rw [List.mem_replicate] at hd2
        omega
    have hl_of : Nat.ofDigits 2 l = r := by
      dsimp [l]
      rw [Nat.ofDigits_append, Nat.ofDigits_digits 2 r, ofDigits_replicate_zero]
      simp
    have h_app_lt : ∀ d ∈ l ++ Nat.digits 2 n, d < 2 := by
      intro d hd
      rcases List.mem_append.mp hd with hd1 | hd2
      · exact hl_lt d hd1
      · exact Nat.digits_lt_base (by decide) hd2
    have h_ne_nil : Nat.digits 2 n ≠ [] := digits_two_ne_nil hn
    have h_last : ∀ h : l ++ Nat.digits 2 n ≠ [], (l ++ Nat.digits 2 n).getLast h ≠ 0 := by
      intro h
      rw [List.getLast_append_of_ne_nil _ h_ne_nil]
      exact digits_two_getLast_ne_zero n hn
    have hdig : Nat.digits 2 (2 ^ k * n + r) = l ++ Nat.digits 2 n := by
      have hof : Nat.ofDigits 2 (l ++ Nat.digits 2 n) = 2 ^ k * n + r := by
        rw [Nat.ofDigits_append, hl_of, hl_len, Nat.ofDigits_digits 2 n]
        ring
      rw [← hof]
      exact Nat.digits_ofDigits 2 (by decide) (l ++ Nat.digits 2 n) h_app_lt h_last
    refine ⟨l.reverse, ?_⟩
    rw [hdig]
    exact (List.reverse_append (as := l) (bs := Nat.digits 2 n)).symm

private lemma part1 (n : ℕ) (hn : 1 ≤ n) :
    a n = 0 ↔ ∃ k r : ℕ, r < 2 ^ k ∧ ArithmeticFunction.sigma 1 n = 2 ^ k * n + r := by
  have hsig : 1 ≤ ArithmeticFunction.sigma 1 n := by
    have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
    have hle : 1 ≤ ∑ d ∈ n.divisors, d :=
      Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) h1
    simpa [ArithmeticFunction.sigma_apply] using hle
  rw [a, List.length_reverse.symm, length_sub_cp_eq_zero_iff_isPrefix]
  exact isPrefix_digits_reverse_iff hn hsig

/-- Even `n ≥ 2` case of Part (2). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → ∀ k r : ℕ, 1 ≤ k → r < 2 ^ k →
    ArithmeticFunction.sigma 1 n = 2 ^ k * n + r →
    ∃ k' : ℕ, ArithmeticFunction.sigma 1 n = 2 ^ k' * n

/-- Odd `n ≥ 2` case of Part (2). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ∀ k r : ℕ, 1 ≤ k → r < 2 ^ k →
    ArithmeticFunction.sigma 1 n = 2 ^ k * n + r →
    ∃ k' : ℕ, ArithmeticFunction.sigma 1 n = 2 ^ k' * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387423.main := by
  intro h1 h2 n hn
  refine ⟨part1 n hn, ?_⟩
  rw [part1 n hn]
  constructor
  · rintro ⟨k, r, hr, hsig⟩
    by_cases hk : k = 0
    · subst hk
      have hr0 : r = 0 := by simp at hr; omega
      subst hr0
      exact ⟨0, by simpa using hsig⟩
    · have hk1 : 1 ≤ k := by omega
      by_cases hn1 : n = 1
      · subst hn1
        have hsig1 : ArithmeticFunction.sigma 1 1 = 1 := by simp
        exact ⟨0, by simp [hsig1]⟩
      · have hn2 : 2 ≤ n := by omega
        rcases Nat.even_or_odd n with he | ho
        · exact h1 n hn2 he k r hk1 hr hsig
        · exact h2 n hn2 ho k r hk1 hr hsig
  · rintro ⟨k, hsig⟩
    exact ⟨k, 0, Nat.pow_pos (by decide), by simpa using hsig⟩

end OMA.R_oeis_a387423_R1
