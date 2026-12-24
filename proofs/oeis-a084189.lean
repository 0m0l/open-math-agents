import OMAStatements.S_oeis_a084189

open OMA.S_oeis_a084189

-- Same argument as the merged proof by @Genbox: palindromic primes with all digits >= 4 end
-- (and so begin) in 5, 7 or 9; the leading digit of p * q then cannot equal its last digit.

private theorem decimal_interval (n : ℕ) (hn : n ≠ 0) (hp : Pal n) :
    ∃ k : ℕ, n % 10 * 10^k ≤ n ∧ n < (n % 10 + 1) * 10^k := by
  unfold Pal at hp
  cases h : (Nat.digits 10 n).reverse with
  | nil =>
    have hn' : Nat.digits 10 n = [] := by rw [← hp, h]
    exact (hn (Nat.digits_eq_nil_iff_eq_zero.mp hn')).elim
  | cons d t =>
    have hdg : Nat.digits 10 n = t.reverse ++ [d] := by
      simpa [List.reverse_cons] using congrArg List.reverse h
    have hmod : n % 10 = d := by
      rw [← Nat.head!_digits (b:=10) (n:=n) (by decide), ← hp, h]
      rfl
    have digit_bound (u : ℕ) (hu : u ∈ t.reverse) : u < 10 := by
      apply Nat.digits_lt_base (by decide : 1 < 10)
      rw [hdg]
      exact List.mem_append_left _ hu
    have hv := Nat.ofDigits_lt_base_pow_length (b:=10) (l:=t.reverse) (by decide) digit_bound
    have heq : n = Nat.ofDigits 10 t.reverse + 10^t.reverse.length * d := by
      rw [← Nat.ofDigits_digits 10 n, hdg, Nat.ofDigits_append, Nat.ofDigits_singleton]
    refine ⟨t.reverse.length, ?_⟩
    rw [hmod]
    constructor <;> nlinarith only [heq, hv, Nat.zero_le (Nat.ofDigits 10 t.reverse)]

private theorem prime_bounds (n : ℕ) (hp : n.Prime) (h : ∀ d ∈ Nat.digits 10 n, 3 < d) (hn : Pal n) :
    ∃ k, (n % 10 = 5 → n = 5) ∧ (n % 10 = 5 ∨ n % 10 = 7 ∨ n % 10 = 9) ∧
      n % 10 * 10 ^ k ≤ n ∧ n < (n % 10 + 1) * 10 ^ k := by
  have hd := h _ (List.head!_mem_self (Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero))
  rw [Nat.head!_digits (by decide : (10 : ℕ) ≠ 1)] at hd
  obtain ⟨k, hk⟩ := decimal_interval n hp.ne_zero hn
  refine ⟨k, fun e => (((Nat.dvd_prime hp).1 (by omega : 5 ∣ n)).resolve_left (by omega)).symm, ?_, hk⟩
  rcases hp.eq_two_or_odd with he | ho <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a084189.main := by
  intro p q hp hq pp qp rp
  by_contra! h
  obtain ⟨a, p5, dp, lp, up⟩ := prime_bounds p hp (fun d hd => h d (List.mem_append_left _ hd)) pp
  obtain ⟨b, q5, dq, lq, uq⟩ := prime_bounds q hq (fun d hd => h d (List.mem_append_right _ hd)) qp
  obtain ⟨c, lr, ur⟩ := decimal_interval (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero) rp
  rw [Nat.mul_mod] at lr ur
  have hA := Nat.one_le_pow a 10 (by norm_num)
  have hB := Nat.one_le_pow b 10 (by norm_num)
  rcases dp with xp | xp | xp <;> rcases dq with xq | xq | xq <;> simp only [xp, xq] at lp up lq uq lr ur <;>
    norm_num at lr ur <;>
  · have h1 := Nat.mul_le_mul lp lq
    have h2 := Nat.mul_lt_mul'' up uq
    have e1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 10)).1
      (show 10 ^ (a + b) < 10 ^ c by rw [pow_add]; nlinarith)
    have e2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 10)).1
      (show 10 ^ c < 10 ^ (a + b + 2) by rw [pow_add, pow_add]; nlinarith)
    obtain rfl : c = a + b + 1 := by omega
    rw [pow_succ, pow_add] at lr ur
    first | nlinarith | (simp only [xp, true_implies] at p5; subst p5; nlinarith) |
      (simp only [xq, true_implies] at q5; subst q5; nlinarith)
