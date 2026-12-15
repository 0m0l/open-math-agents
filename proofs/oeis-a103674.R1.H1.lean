import OMAReductions.R_oeis_a103674_R1

private theorem digits_div_suffix (k x : ℕ) :
    Nat.digits 2 (x / 2 ^ k) <:+ Nat.digits 2 x := by
  induction k generalizing x with
  | zero =>
    simp
  | succ k ih =>
    by_cases hx : x = 0
    · simp [hx]
    have hdiv :
        x / 2 ^ (k + 1) = (x / 2) / 2 ^ k := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [hdiv]
    have hs :
        Nat.digits 2 (x / 2) <:+ Nat.digits 2 x := by
      rw [Nat.digits_of_two_le_of_pos
        (b := 2) (by decide) (Nat.pos_of_ne_zero hx)]
      exact List.suffix_cons _ _
    exact (ih (x / 2)).trans hs

private theorem digits_mod_prefix (p q w : ℕ)
    (hw : (Nat.digits 2 p).length = w)
    (hm : q % 2 ^ w = p) :
    Nat.digits 2 p <+: Nat.digits 2 q := by
  have hle : w ≤ (Nat.digits 2 q).length := by
    by_contra! hlt
    have hq :
        q < (2 : ℕ) ^ (Nat.digits 2 q).length :=
      Nat.lt_base_pow_length_digits
        (b := 2) (m := q) (by decide)
    have hpow :
        (2 : ℕ) ^ (Nat.digits 2 q).length ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hlt)
    have heq : q = p :=
      (Nat.mod_eq_of_lt (lt_of_lt_of_le hq hpow)).symm.trans hm
    exact (Nat.lt_irrefl w) (by
      simpa only [heq, hw] using hlt)
  have ht :
      (Nat.digits 2 q).take w = Nat.digits 2 p := by
    apply Nat.ofDigits_inj_of_len_eq (b := 2) (by decide)
    · rw [List.length_take, min_eq_left hle, hw]
    · intro d hd
      exact Nat.digits_lt_base
        (by decide) (List.mem_of_mem_take hd)
    · intro d hd
      exact Nat.digits_lt_base (by decide) hd
    · calc
        Nat.ofDigits 2 ((Nat.digits 2 q).take w) =
            q % 2 ^ w :=
          (Nat.self_mod_pow_eq_ofDigits_take
            w q (by decide)).symm
        _ = p := hm
        _ = Nat.ofDigits 2 (Nat.digits 2 p) :=
          (Nat.ofDigits_digits 2 p).symm
  simpa only [ht] using
    (List.take_prefix w (Nat.digits 2 q))

private theorem digits_window (p w x k : ℕ)
    (hw : (Nat.digits 2 p).length = w)
    (hm : (x / 2 ^ k) % 2 ^ w = p) :
    Nat.digits 2 p <:+: Nat.digits 2 x := by
  exact
    (digits_mod_prefix p (x / 2 ^ k) w hw hm).isInfix.trans
      (digits_div_suffix k x).isInfix

private def highestBit : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, x =>
    let k := 2 ^ t
    let y := x >>> k
    if y = 0 then highestBit t x
    else k + highestBit t y

-- The desired binary word is 1011010000.
-- Its set bits are at positions 4, 6, 7, and 9.
private def chooseShift (f : ℕ) : ℕ :=
  let ones :=
    (f >>> 4) &&& (f >>> 6) &&&
      (f >>> 7) &&& (f >>> 9)
  let zeros :=
    f ||| (f >>> 1) ||| (f >>> 2) |||
      (f >>> 3) ||| (f >>> 5) ||| (f >>> 8)
  highestBit 14 (ones ^^^ (ones &&& zeros))

-- The chosen shift is validated independently by exact
-- arithmetic, without assuming correctness of the search.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t + 1, n, f =>
    (((f >>> chooseShift f) % (2 ^ 10)) == 720) &&
      scan t (n + 1) ((n + 1) * f)

private theorem scan_sound (t : ℕ) :
    ∀ (n f : ℕ),
      f = n.factorial →
      scan t n f = true →
      ∀ m : ℕ, n ≤ m → m < n + t →
        Nat.digits 2 720 <:+: Nat.digits 2 m.factorial := by
  induction t with
  | zero =>
    intro n f hf h m hlo hhi
    omega
  | succ t ih =>
    intro n f hf h m hlo hhi
    have hh :
        ((f >>> chooseShift f) % (2 ^ 10) = 720) ∧
          scan t (n + 1) ((n + 1) * f) = true := by
      simpa only [scan, Bool.and_eq_true_iff, beq_iff_eq]
        using h
    by_cases he : m = n
    · subst m
      apply digits_window 720 10 n.factorial
        (chooseShift n.factorial)
      · decide +kernel
      · simpa only [hf, Nat.shiftRight_eq_div_pow] using hh.1
    · exact ih (n + 1) ((n + 1) * f)
        (by rw [hf, Nat.factorial_succ])
        hh.2 m (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem finite_interval (n : ℕ)
    (hlo : 802 < n) (hhi : n ≤ 1500) :
    Nat.digits 2 720 <:+: Nat.digits 2 n.factorial := by
  by_cases h0 : n < 903
  · exact scan_sound 100 803 (Nat.factorial 803)
      rfl (by decide +kernel) n (by omega) (by omega)
  by_cases h1 : n < 1003
  · exact scan_sound 100 903 (Nat.factorial 903)
      rfl (by decide +kernel) n (by omega) (by omega)
  by_cases h2 : n < 1103
  · exact scan_sound 100 1003 (Nat.factorial 1003)
      rfl (by decide +kernel) n (by omega) (by omega)
  by_cases h3 : n < 1203
  · exact scan_sound 100 1103 (Nat.factorial 1103)
      rfl (by decide +kernel) n (by omega) (by omega)
  by_cases h4 : n < 1303
  · exact scan_sound 100 1203 (Nat.factorial 1203)
      rfl (by decide +kernel) n (by omega) (by omega)
  by_cases h5 : n < 1403
  · exact scan_sound 100 1303 (Nat.factorial 1303)
      rfl (by decide +kernel) n (by omega) (by omega)
  exact scan_sound 98 1403 (Nat.factorial 1403)
    rfl (by decide +kernel) n (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a103674_R1.H1 := by
  intro n hlo hhi
  exact (finite_interval n hlo hhi).reverse
