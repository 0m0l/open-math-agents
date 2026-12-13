import OMAReductions.R_oeis_a007377_R1_H1_R1
import Mathlib
/-! `2^500 ≡ 1 (mod 5^4)`; for `k ≥ d` the last `d` digits of `2^k` are periodic. -/
lemma OMA.P89A007377.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 10 ^ i → x / 10 ^ i % 10 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 10 ^ (i + 1) = x / 10 / 10 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 10) hx)

lemma OMA.P89A007377.period (d P : ℕ) (hP : 2 ^ P % 5 ^ d = 1) (r : ℕ) (hr : d ≤ r) :
    ∀ q : ℕ, 2 ^ (P * q + r) % 10 ^ d = 2 ^ r % 10 ^ d := by
  have h10 : (10 : ℕ) ^ d = 2 ^ d * 5 ^ d := by rw [← mul_pow]; norm_num
  have key : ∀ B : ℕ, (2 ^ d * (B * 2 ^ P)) % 10 ^ d = (2 ^ d * B) % 10 ^ d := by
    intro B
    rw [h10, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mul_mod, hP, mul_one, Nat.mod_mod]
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ]
    calc 2 ^ (P * q + P + r) % 10 ^ d = (2 ^ d * (2 ^ (P * q + r - d) * 2 ^ P)) % 10 ^ d := by
          rw [← pow_add, ← pow_add]; congr 2; omega
      _ = (2 ^ d * 2 ^ (P * q + r - d)) % 10 ^ d := key _
      _ = 2 ^ (P * q + r) % 10 ^ d := by rw [← pow_add]; congr 2; omega
      _ = 2 ^ r % 10 ^ d := ih

private def coveredClasses : List ℕ :=
  [7, 8, 9, 29, 48, 52, 53, 87, 96, 97, 101, 113, 114, 115, 138, 144, 145, 166, 167,
   177, 178, 199, 218, 219, 220, 250, 284, 325, 326, 333, 371, 435, 436, 460, 474, 480,
   481, 489, 490, 491, 492]

private theorem suffixes_checked :
    coveredClasses.all (fun r => decide (2 ^ (500 + r) % 10000 < 1000)) = true := by
  decide +kernel

private theorem mod_period : (2 : ℕ) ^ 500 % 5 ^ 4 = 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a007377_R1_H1_R1.H2 := by
  intro k hk _ hr
  let r := k % 500
  have hr' : r ∈ coveredClasses := hr
  have hb : (2 : ℕ) ^ (500 + r) % 10000 < 1000 :=
    of_decide_eq_true (List.all_eq_true.mp suffixes_checked r hr')
  have hk_repr : k = 500 * (k / 500 - 1) + (500 + r) := by
    dsimp [r]
    omega
  have hm : (2 : ℕ) ^ k % 10 ^ 4 = 2 ^ (500 + r) % 10 ^ 4 := by
    calc
      _ = 2 ^ (500 * (k / 500 - 1) + (500 + r)) % 10 ^ 4 :=
        congrArg (fun j : ℕ => 2 ^ j % 10 ^ 4) hk_repr
      _ = _ := OMA.P89A007377.period 4 500 mod_period (500 + r) (by omega) _
  have hsmall : (2 : ℕ) ^ k % 10 ^ 4 < 10 ^ 3 := by
    rw [hm]
    exact hb
  have hz : (2 : ℕ) ^ k / 10 ^ 3 % 10 = 0 := by
    rw [← Nat.mod_mul_right_div_self]
    exact Nat.div_eq_of_lt hsmall
  have hbig : (10 : ℕ) ^ 3 ≤ 2 ^ k :=
    (by norm_num : (10 : ℕ) ^ 3 ≤ 2 ^ 10).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 10 ≤ k by omega))
  exact hz ▸ OMA.P89A007377.digit 3 (2 ^ k) (Nat.div_pos hbig (by decide))
