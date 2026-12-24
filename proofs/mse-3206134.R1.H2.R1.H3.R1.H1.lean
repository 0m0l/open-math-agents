import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1

-- Step mse-3206134.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction mse-3206134.R1.H2.R1.H3.R1
-- Credit: @lee-pedri

open OMA.S_mse_3206134

namespace ProgressionCheck

private def prodAP (a d : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodAP a d n * (a + n * d)

private def decimal : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => if x = 0 then [] else x % 10 :: decimal k (x / 10)

private def test (x : ℕ) : Bool :=
  if x < 10 ^ 12 then true else
    let ds := decimal 16 x
    !(ds.reverse == ds)

private def scan (f : ℕ → ℕ) (ok : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, start =>
    if 10 ^ 16 ≤ f start then true
    else ok start && scan f ok fuel (start + 1)

-- The indices are the length n, the step parameter t with d = 10t+5,
-- and the first term a. We also check first terms divisible by five.
private def row (n t : ℕ) : Bool :=
  let f := fun a => prodAP a (10*t+5) n
  scan f (fun a => test (f a)) 460 1

private def layer (n : ℕ) : Bool :=
  scan (fun t => prodAP 1 (10*t+5) n) (row n) 65 0

private def checkAll : Bool :=
  scan (prodAP 1 5) layer 8 6

private theorem decimal_eq (k x : ℕ) (h : x < 10 ^ k) :
    decimal k x = Nat.digits 10 x := by
  induction k generalizing x with
  | zero =>
    have hx : x = 0 := by simp at h; exact h
    simp [hx, decimal]
  | succ k ih =>
    by_cases hx : x = 0
    · simp [hx, decimal]
    rw [decimal, if_neg hx, Nat.digits_eq_cons_digits_div (by decide) hx,
      ih (x / 10) ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at h))]

private theorem prod_eq (a d n : ℕ) :
    prodAP a d n = ∏ i ∈ Finset.range n, (a + i * d) := by
  induction n with
  | zero => simp [prodAP]
  | succ n ih => rw [prodAP, ih, Finset.prod_range_succ]

private theorem mono_args {a b d e : ℕ} (ha : a ≤ b) (hd : d ≤ e) (n : ℕ) :
    prodAP a d n ≤ prodAP b e n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [prodAP, prodAP]
    exact Nat.mul_le_mul ih (Nat.add_le_add ha (Nat.mul_le_mul_left n hd))

private theorem mono_length (d : ℕ) : Monotone (prodAP 1 d) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [prodAP]
  exact Nat.le_mul_of_pos_right _ (by omega)

-- Reaching zero fuel fails the check. A successful scan can only stop
-- after the lower bound has crossed the cutoff.
private theorem scan_sound {f : ℕ → ℕ} {ok : ℕ → Bool} {fuel start i : ℕ}
    (h : scan f ok fuel start = true) (hi : start ≤ i)
    (hb : ∀ j, j ≤ i → f j < 10 ^ 16) : ok i = true := by
  induction fuel generalizing start with
  | zero => simp [scan] at h
  | succ fuel ih =>
    rw [scan, if_neg (not_le.mpr (hb start hi)), Bool.and_eq_true] at h
    rcases hi.eq_or_lt with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

private theorem noPalindrome (hc : checkAll = true) (n a t : ℕ) (hn : 6 ≤ n) (ha : 1 ≤ a)
    (lo : 10 ^ 12 ≤ prodAP a (10*t+5) n) (hi : prodAP a (10*t+5) n < 10 ^ 16) :
    ¬ IsPalindrome (prodAP a (10*t+5) n) := by
  have hn' : layer n = true :=
    scan_sound hc hn fun j hj =>
      lt_of_le_of_lt ((mono_length 5 hj).trans (mono_args ha (by omega) n)) hi
  have ht : row n t = true :=
    scan_sound hn' (Nat.zero_le t) fun j hj =>
      lt_of_le_of_lt (mono_args ha (by omega) n) hi
  have htest : test (prodAP a (10*t+5) n) = true :=
    scan_sound (i := a) (ok := fun j => test (prodAP j (10*t+5) n)) ht ha fun j hj =>
      lt_of_le_of_lt (mono_args hj le_rfl n) hi
  intro hp
  unfold IsPalindrome at hp
  rw [test, if_neg (not_lt.mpr lo)] at htest
  simp [decimal_eq 16 _ hi, hp] at htest

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem checked : checkAll = true := by decide +kernel

end ProgressionCheck

open ProgressionCheck

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1.H1 := by
  intro n a d hn ha _hd hd5 _ha5
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, d = 10 * t + 5 := ⟨d / 10, by omega⟩
  simpa only [prod_eq] using noPalindrome checked n a t hn ha
