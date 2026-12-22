import OMAStatements.S_mo_455844

open Nat OMA.S_mo_455844

private lemma q2 (b : Bool) (n : ℕ) : blue (bit b n) = blue n ^^^ bit b (blue n) := by
  unfold blue; rw [binaryRec_eq b n (Or.inl rfl)]; simp only [bit_val, Nat.add_comm]

private lemma q4 (m n : ℕ) : blue (m ^^^ n) = blue m ^^^ blue n := by
  induction m using Nat.binaryRec generalizing n with
  | zero => simp [show blue 0 = 0 from rfl]
  | bit mb m ih =>
    cases n using Nat.bitCasesOn with
    | bit nb n =>
      simp only [Nat.xor_bit, q2, ih]
      rw [show ∀ a b c d : ℕ, (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) by intros; ac_rfl, Nat.xor_bit]

private lemma q5 (n : ℕ) : blue (blue n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih => rw [q2, q4, q2, ih, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private lemma q3 (k n : ℕ) (hn : n < 2 ^ k) : blue n < 2 ^ k := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    simp [hn0, show blue 0 = 0 from rfl]
  | succ k ih =>
    cases n using Nat.bitCasesOn with
    | bit b n =>
      have hs := ih n (by rw [pow_succ, Nat.bit_val] at hn; omega)
      rw [q2]; apply Nat.xor_lt_two_pow (by rw [pow_succ]; omega)
      rw [pow_succ, Nat.bit_val]; cases b <;> simp <;> omega

private lemma q7 (k : ℕ) : blue (2 ^ k) = bit true (blue (2 ^ k - 1)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have he : 2 ^ (k + 1) = bit false (2 ^ k) := by simp [pow_succ, Nat.bit_val, Nat.mul_comm]
    have hm : 2 ^ (k + 1) - 1 = bit true (2 ^ k - 1) := by
      rw [pow_succ, Nat.bit_val]; have := Nat.two_pow_pos k; simp; omega
    conv_lhs => rw [he, q2]
    rw [hm, q2, ih, Nat.xor_bit]; rfl

private lemma q0 (k x : ℕ) (hlo : 2 ^ k ≤ x) (hhi : x < 2 ^ (k + 1)) : 2 ^ k ^^^ x = x - 2 ^ k := by
  have hp := Nat.two_pow_pos k
  have q : x / 2 ^ k = 1 := Nat.div_eq_of_lt_le (by simpa using hlo) (by simpa [pow_succ, Nat.mul_comm] using hhi)
  have zq : (2 ^ k ^^^ x) / 2 ^ k = 0 := by rw [Nat.xor_div_two_pow, q, Nat.div_self hp, Nat.xor_self]
  have zr : (2 ^ k ^^^ x) % 2 ^ k = x % 2 ^ k := by rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.zero_xor]
  have hz := Nat.mod_add_div (2 ^ k ^^^ x) (2 ^ k); have hx := Nat.mod_add_div x (2 ^ k)
  rw [zq, zr, Nat.mul_zero, Nat.add_zero] at hz; rw [q, Nat.mul_one] at hx; omega

theorem OMA.solution : type_of% @OMA.S_mo_455844.main := fun n hn => by
  let f := leadingPower n
  have nLo : f ≤ n := Nat.log2_self_le (by omega)
  have nHi : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have bLo : f ≤ blue n := by
    by_contra! h; exact (Nat.not_lt_of_ge nLo) (by simpa [q5, show 2 ^ n.log2 = f from rfl] using q3 n.log2 (blue n) h)
  have tB : f ^^^ blue n = blue n - f := q0 n.log2 (blue n) bLo (q3 (n.log2 + 1) n nHi)
  have tN : f ^^^ n = n - f := q0 n.log2 n nLo nHi
  have gF (x : ℕ) (hx : leadingPower x = f) : g x = f + (blue f ^^^ x) := by
    simp only [g, hx]
    rw [show blue f = bit true (blue (f - 1)) from q7 n.log2]
    cases x using Nat.bitCasesOn with
    | bit b m =>
      rw [Nat.xor_bit, Nat.bit_div_two, Nat.mod_two_of_bodd, Nat.bodd_bit, Nat.bit_val]
      cases b <;> simp [Nat.add_comm]
  change blue n = blue (g n - f) + f ∧ blue n = g (blue (n - f) + f)
  refine ⟨by rw [gF n rfl, Nat.add_sub_cancel_left, q4, q5, tB]; omega, ?_⟩
  let y := blue (n - f) + f
  have hbs : blue (n - f) < f := q3 n.log2 (n - f) (by rw [pow_succ] at nHi; change n < f * 2 at nHi; change n - f < f; omega)
  have yLo : f ≤ y := by dsimp [y]; omega
  have yHi : y < 2 ^ (n.log2 + 1) := by rw [pow_succ]; change y < f * 2; dsimp [y]; omega
  have yF : leadingPower y = f := by
    simp [leadingPower, (Nat.log2_eq_iff (by have := Nat.two_pow_pos n.log2; change 0 < f at this; omega)).mpr ⟨yLo, yHi⟩, f]
  have hy : f ^^^ y = blue (n - f) := (q0 n.log2 y yLo yHi).trans (Nat.add_sub_cancel _ _)
  have he : f ^^^ (blue f ^^^ y) = blue n := by
    calc _ = blue f ^^^ (f ^^^ y) := by ac_rfl
      _ = _ := by rw [hy, ← q4, ← tN, Nat.xor_xor_cancel_left]
  have hb : blue f ^^^ y = f ^^^ blue n := by rw [← he, Nat.xor_xor_cancel_left]
  change blue n = g y; rw [gF y yF, hb, tB]; omega
