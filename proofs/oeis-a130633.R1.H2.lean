import OMAReductions.R_oeis_a130633_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a130633.lean (author @luizhferreira)
-- The namespace OeisA130633 below is copied verbatim from that proof (the conjecture for all n > 15).
-- New here: odd-index Fibonacci numbers are the only solutions of y^2 = 5x^2 - 4 (Pell descent),
-- and a sum of at most nine powers of ten has digit sum equal to the number of terms, so H2 follows.

namespace OeisA130633

/-- Base-10 digit sum of a natural number. -/
def digitSum (n : ℕ) : ℕ :=
  (Nat.digits 10 n).sum

/-- The `i`-th base-10 digit of `m` (0-indexed from least significant). -/
def dig (m i : ℕ) : ℕ :=
  (m / 10 ^ i) % 10

lemma digitSum_zero : digitSum 0 = 0 := by
  simp [digitSum]

lemma digitSum_eq_div_add_mod (m : ℕ) :
    digitSum m = digitSum (m / 10) + m % 10 := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [digitSum]
  · unfold digitSum
    rw [Nat.digits_def' (by omega : 1 < 10) hm, List.sum_cons, Nat.add_comm]

lemma digitSum_of_lt_ten {m : ℕ} (h : m < 10) : digitSum m = m := by
  rw [digitSum_eq_div_add_mod, Nat.div_eq_of_lt h, digitSum_zero, Nat.mod_eq_of_lt h,
      Nat.zero_add]

lemma digitSum_le_self (m : ℕ) : digitSum m ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 10
    · rw [digitSum_of_lt_ten h]
    · rw [digitSum_eq_div_add_mod]
      have hdiv : m / 10 < m := Nat.div_lt_self (by omega) (by omega)
      have := ih (m / 10) hdiv
      omega

lemma digitSum_lt_self {m : ℕ} (h : 10 ≤ m) : digitSum m < m := by
  rw [digitSum_eq_div_add_mod]
  have := digitSum_le_self (m / 10)
  omega

lemma digitSum_pos {m : ℕ} (h : 0 < m) : 0 < digitSum m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h10 : m < 10
    · rw [digitSum_of_lt_ten h10]; exact h
    · rw [digitSum_eq_div_add_mod]
      have hdiv : 0 < m / 10 := by omega
      have hlt : m / 10 < m := Nat.div_lt_self h (by omega)
      have := ih (m / 10) hlt hdiv
      omega

-- Use the official A130633 definition of additive persistence.
open OMA.S_oeis_a130633 (persistence)

private lemma exists_iterate_digitSum_lt_ten (m : ℕ) : ∃ j : ℕ, digitSum^[j] m < 10 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 10
    · exact ⟨0, hm⟩
    · obtain ⟨j, hj⟩ := ih (digitSum m) (digitSum_lt_self (Nat.le_of_not_lt hm))
      exact ⟨j + 1, by simpa only [Function.iterate_succ_apply] using hj⟩

lemma one_lt_persistence_of_ten_le_digitSum {m : ℕ} (h : 10 ≤ digitSum m) :
    1 < persistence m := by
  have hmem : digitSum^[persistence m] m < 10 :=
    Nat.sInf_mem (s := {j : ℕ | digitSum^[j] m < 10}) (exists_iterate_digitSum_lt_ten m)
  have hm : 10 ≤ m := h.trans (digitSum_le_self m)
  have hcases : persistence m ≤ 1 → persistence m = 0 ∨ persistence m = 1 := by omega
  apply Nat.lt_of_not_ge
  intro hle
  rcases hcases hle with hzero | hone
  · rw [hzero, Function.iterate_zero_apply] at hmem
    exact (Nat.not_lt_of_ge hm) hmem
  · rw [hone, Function.iterate_one] at hmem
    exact (Nat.not_lt_of_ge h) hmem

/-! ### Lemma 1: Base-10 Splitting -/

lemma digitSum_split (m k : ℕ) :
    digitSum m = digitSum (m / 10 ^ k) + digitSum (m % 10 ^ k) := by
  induction k generalizing m with
  | zero =>
    simp [digitSum_zero, Nat.mod_one]
  | succ k ih =>
    rw [digitSum_eq_div_add_mod m, ih (m / 10)]
    have hdiv : m / 10 / 10 ^ k = m / 10 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    have hmod_div : (m % 10 ^ (k + 1)) / 10 = (m / 10) % 10 ^ k := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have hmod_mod : (m % 10 ^ (k + 1)) % 10 = m % 10 := by
      rw [pow_succ', Nat.mod_mul_right_mod]
    rw [hdiv, digitSum_eq_div_add_mod (m % 10 ^ (k + 1)), hmod_div, hmod_mod]
    omega

lemma digitSum_mod_lt {m k : ℕ} (h : 10 ^ k ≤ m) :
    digitSum (m % 10 ^ k) < digitSum m := by
  rw [digitSum_split m k]
  have hq : 0 < m / 10 ^ k := Nat.div_pos h (by positivity)
  have := digitSum_pos hq
  omega

lemma dig_mod_pow {m t d : ℕ} (ht : t < d) :
    dig (m % 10 ^ d) t = dig m t := by
  unfold dig
  have h1 : 10 ^ d = 10 ^ t * 10 ^ (d - t) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt ht)]
  have h2 : 10 ∣ 10 ^ (d - t) := by
    obtain ⟨k, hk⟩ : ∃ k, d - t = k + 1 := ⟨d - t - 1, by omega⟩
    rw [hk, pow_succ']
    exact dvd_mul_right 10 _
  rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h2]

/-! ### Lemma 2: No-Carry Addition -/

lemma mod_ten_le_digitSum (m : ℕ) : m % 10 ≤ digitSum m := by
  rw [digitSum_eq_div_add_mod]
  omega

lemma digitSum_add_of_le_nine {a b : ℕ} (h : digitSum a + digitSum b ≤ 9) :
    digitSum (a + b) = digitSum a + digitSum b := by
  induction hn : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases ha : a = 0
    · simp [← hn, ha, digitSum_zero]
    by_cases hb : b = 0
    · simp [← hn, hb, digitSum_zero]
    have ha0 : a % 10 ≤ digitSum a := mod_ten_le_digitSum a
    have hb0 : b % 10 ≤ digitSum b := mod_ten_le_digitSum b
    have hsum0 : a % 10 + b % 10 < 10 := by omega
    have hdiv : (a + b) / 10 = a / 10 + b / 10 := by omega
    have hmod : (a + b) % 10 = a % 10 + b % 10 := by omega
    have hda : digitSum a = digitSum (a / 10) + a % 10 := digitSum_eq_div_add_mod a
    have hdb : digitSum b = digitSum (b / 10) + b % 10 := digitSum_eq_div_add_mod b
    have hlt : a / 10 + b / 10 < n := by omega
    have hle : digitSum (a / 10) + digitSum (b / 10) ≤ 9 := by omega
    rw [← hn, digitSum_eq_div_add_mod (a + b), hdiv, hmod, ih (a / 10 + b / 10) hlt hle rfl]
    omega

lemma dig_add_of_le_nine {a b : ℕ} (h : digitSum a + digitSum b ≤ 9) (t : ℕ) :
    dig (a + b) t = dig a t + dig b t := by
  induction t generalizing a b with
  | zero =>
    have ha0 : a % 10 ≤ digitSum a := mod_ten_le_digitSum a
    have hb0 : b % 10 ≤ digitSum b := mod_ten_le_digitSum b
    simp only [dig, pow_zero, Nat.div_one]
    omega
  | succ t ih =>
    have ha0 : a % 10 ≤ digitSum a := mod_ten_le_digitSum a
    have hb0 : b % 10 ≤ digitSum b := mod_ten_le_digitSum b
    have hdiv : (a + b) / 10 = a / 10 + b / 10 := by omega
    have hda : digitSum a = digitSum (a / 10) + a % 10 := digitSum_eq_div_add_mod a
    have hdb : digitSum b = digitSum (b / 10) + b % 10 := digitSum_eq_div_add_mod b
    have hle : digitSum (a / 10) + digitSum (b / 10) ≤ 9 := by omega
    have hstep : ∀ x, dig x (t + 1) = dig (x / 10) t := by
      intro x
      simp only [dig, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hstep (a + b), hstep a, hstep b, hdiv, ih hle]

lemma add_lt_pow_of_le_nine {a b d : ℕ} (h : digitSum a + digitSum b ≤ 9)
    (ha : a < 10 ^ d) (hb : b < 10 ^ d) : a + b < 10 ^ d := by
  induction d generalizing a b with
  | zero =>
    simp at ha hb ⊢; omega
  | succ d ih =>
    have ha0 : a % 10 ≤ digitSum a := mod_ten_le_digitSum a
    have hb0 : b % 10 ≤ digitSum b := mod_ten_le_digitSum b
    have hda : digitSum a = digitSum (a / 10) + a % 10 := digitSum_eq_div_add_mod a
    have hdb : digitSum b = digitSum (b / 10) + b % 10 := digitSum_eq_div_add_mod b
    have hle : digitSum (a / 10) + digitSum (b / 10) ≤ 9 := by omega
    have ha' : a / 10 < 10 ^ d := by
      rw [pow_succ'] at ha; omega
    have hb' : b / 10 < 10 ^ d := by
      rw [pow_succ'] at hb; omega
    have ih_res := ih hle ha' hb'
    rw [pow_succ']
    omega

/-! ### Lemma 3: No-Carry Folding Modulo `10^d - 1` -/

lemma digitSum_pow_sub_one (d : ℕ) : digitSum (10 ^ d - 1) = 9 * d := by
  induction d with
  | zero => simp [digitSum_zero]
  | succ d ih =>
    have hpos : 1 ≤ 10 ^ d := Nat.one_le_pow d 10 (by omega)
    have hdiv : (10 ^ (d + 1) - 1) / 10 = 10 ^ d - 1 := by
      rw [pow_succ']; omega
    have hmod : (10 ^ (d + 1) - 1) % 10 = 9 := by
      rw [pow_succ']; omega
    rw [digitSum_eq_div_add_mod, hdiv, hmod, ih]
    omega

lemma lt_pow_sub_one_of_digitSum_le_nine {d x : ℕ} (hd : 2 ≤ d)
    (hx : x < 10 ^ d) (hs : digitSum x ≤ 9) : x < 10 ^ d - 1 := by
  have hne : x ≠ 10 ^ d - 1 := by
    intro heq
    rw [heq, digitSum_pow_sub_one] at hs
    omega
  omega

lemma fold_mod_pow_sub_one {d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m) (hs : digitSum m ≤ 9) :
    0 < m % (10 ^ d - 1) ∧
    digitSum (m % (10 ^ d - 1)) = digitSum m ∧
    ∀ t < d, dig m t ≤ dig (m % (10 ^ d - 1)) t := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hlt : m < 10 ^ d
    · have hlt' : m < 10 ^ d - 1 := lt_pow_sub_one_of_digitSum_le_nine hd hlt hs
      rw [Nat.mod_eq_of_lt hlt']
      exact ⟨hm, rfl, fun _ _ => le_refl _⟩
    · push_neg at hlt
      set q := m / 10 ^ d
      set r := m % 10 ^ d
      have h10d : 100 ≤ 10 ^ d := by
        calc 100 = 10 ^ 2 := by norm_num
          _ ≤ 10 ^ d := Nat.pow_le_pow_right (by omega) hd
      have hq_pos : 0 < q := Nat.div_pos hlt (by omega)
      have hq_lt : q < m := Nat.div_lt_self hm (by omega)
      have hsplit : digitSum m = digitSum q + digitSum r := digitSum_split m d
      have hsq : digitSum q ≤ 9 := by omega
      obtain ⟨hq'_pos, hsq', _⟩ := ih q hq_lt hq_pos hsq
      set q' := q % (10 ^ d - 1)
      have hq'_lt : q' < 10 ^ d - 1 := Nat.mod_lt q (by omega)
      have hr_lt : r < 10 ^ d := Nat.mod_lt m (by omega)
      have hsum_le : digitSum r + digitSum q' ≤ 9 := by omega
      set X := r + q'
      have hsX : digitSum X = digitSum m := by
        rw [digitSum_add_of_le_nine hsum_le]; omega
      have hX_lt : X < 10 ^ d :=
        add_lt_pow_of_le_nine hsum_le hr_lt (by omega)
      have hX_lt' : X < 10 ^ d - 1 :=
        lt_pow_sub_one_of_digitSum_le_nine hd hX_lt (by omega)
      have hX_pos : 0 < X := by omega
      have hmod_eq : m % (10 ^ d - 1) = X := by
        have hdecomp : m = (10 ^ d - 1) * q + (r + q) := by
          calc
            m = 10 ^ d * q + r := (Nat.div_add_mod m (10 ^ d)).symm
            _ = ((10 ^ d - 1) + 1) * q + r := by
              rw [Nat.sub_add_cancel (by omega : 1 ≤ 10 ^ d)]
            _ = (10 ^ d - 1) * q + (r + q) := by
              rw [Nat.add_mul, Nat.one_mul]
              ac_rfl
        calc m % (10 ^ d - 1)
            = ((10 ^ d - 1) * q + (r + q)) % (10 ^ d - 1) := by rw [← hdecomp]
          _ = (r + q) % (10 ^ d - 1) := by rw [Nat.mul_add_mod]
          _ = (r + q') % (10 ^ d - 1) := by exact (Nat.add_mod_mod _ _ _).symm
          _ = X := Nat.mod_eq_of_lt hX_lt'
      rw [hmod_eq]
      refine ⟨hX_pos, hsX, fun t ht => ?_⟩
      rw [dig_add_of_le_nine hsum_le t]
      have hr : dig r t = dig m t := dig_mod_pow ht
      rw [hr]
      omega

/-! ### Lemma 4: Modular Periodicity of `Nat.fib` and Fast Kernel Checker -/

lemma fib_add_period_mod (M P : ℕ)
    (h0 : Nat.fib P % M = 0) (h1 : Nat.fib (P + 1) % M = 1 % M) :
    ∀ k, Nat.fib (P + k) % M = Nat.fib k % M := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | k + 2 =>
      rw [show P + (k + 2) = (P + k) + 2 by omega, Nat.fib_add_two, Nat.fib_add_two,
          Nat.add_mod, ih k (by omega),
          show P + k + 1 = P + (k + 1) by omega, ih (k + 1) (by omega), ← Nat.add_mod]

lemma fib_mod_period (M P : ℕ)
    (h0 : Nat.fib P % M = 0) (h1 : Nat.fib (P + 1) % M = 1 % M) (n : ℕ) :
    Nat.fib n % M = Nat.fib (n % P) % M := by
  have hmul : ∀ q r, Nat.fib (q * P + r) % M = Nat.fib r % M := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm P r, ← Nat.add_assoc,
          Nat.add_comm (q * P + r) P, fib_add_period_mod M P h0 h1, ih r]
  have := hmul (n / P) (n % P)
  rwa [Nat.mul_comm, Nat.div_add_mod] at this

/-- Tail-recursive modular Fibonacci step function. -/
def fibPairMod (M : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => (a, b)
  | k + 1, a, b => fibPairMod M k b ((a + b) % M)

lemma fibPairMod_spec (M : ℕ) :
    ∀ k i, fibPairMod M k (Nat.fib i % M) (Nat.fib (i + 1) % M) =
      (Nat.fib (i + k) % M, Nat.fib (i + k + 1) % M)
  | 0, i => by simp [fibPairMod]
  | k + 1, i => by
    simp only [fibPairMod]
    have h2 : (Nat.fib i % M + Nat.fib (i + 1) % M) % M = Nat.fib (i + 2) % M := by
      rw [← Nat.add_mod, Nat.fib_add_two]
    rw [h2, fibPairMod_spec M k (i + 1)]
    rw [show i + 1 + k = i + (k + 1) by omega]

lemma fib_period_of_pair (M P : ℕ)
    (h : fibPairMod M P (0 % M) (1 % M) = (0, 1 % M)) :
    Nat.fib P % M = 0 ∧ Nat.fib (P + 1) % M = 1 % M := by
  have hs := fibPairMod_spec M P 0
  simp only [Nat.fib_zero, Nat.fib_one, Nat.zero_add] at hs
  rw [hs] at h
  exact Prod.mk.inj h

/-- Tail-recursive universal checker over `N` consecutive modular Fibonacci values. -/
def fibAllLoop (M : ℕ) (P : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, i, a, b => P i a && fibAllLoop M P k (i + 1) b ((a + b) % M)

lemma fibAllLoop_sound (M : ℕ) (P : ℕ → ℕ → Bool) :
    ∀ N i, fibAllLoop M P N i (Nat.fib i % M) (Nat.fib (i + 1) % M) = true →
      ∀ j, i ≤ j → j < i + N → P j (Nat.fib j % M) = true
  | 0, i, _, j, h1, h2 => by omega
  | k + 1, i, h, j, h1, h2 => by
    simp only [fibAllLoop, Bool.and_eq_true] at h
    rcases h with ⟨hi, hrest⟩
    by_cases hj : j = i
    · subst hj; exact hi
    · have h2' : (Nat.fib i % M + Nat.fib (i + 1) % M) % M = Nat.fib (i + 2) % M := by
        rw [← Nat.add_mod, Nat.fib_add_two]
      rw [h2'] at hrest
      exact fibAllLoop_sound M P k (i + 1) hrest j (by omega) (by omega)

/-- Paired tail-recursive checker for two moduli `(M1, M2)` simultaneously. -/
def fibAllLoop2 (M1 M2 : ℕ) (P : ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | k + 1, i, a1, b1, a2, b2 =>
    P i a1 a2 && fibAllLoop2 M1 M2 P k (i + 1) b1 ((a1 + b1) % M1) b2 ((a2 + b2) % M2)

lemma fibAllLoop2_sound (M1 M2 : ℕ) (P : ℕ → ℕ → ℕ → Bool) :
    ∀ N i,
      fibAllLoop2 M1 M2 P N i
        (Nat.fib i % M1) (Nat.fib (i + 1) % M1)
        (Nat.fib i % M2) (Nat.fib (i + 1) % M2) = true →
      ∀ j, i ≤ j → j < i + N → P j (Nat.fib j % M1) (Nat.fib j % M2) = true
  | 0, i, _, j, h1, h2 => by omega
  | k + 1, i, h, j, h1, h2 => by
    simp only [fibAllLoop2, Bool.and_eq_true] at h
    rcases h with ⟨hi, hrest⟩
    by_cases hj : j = i
    · subst hj; exact hi
    · have ha : (Nat.fib i % M1 + Nat.fib (i + 1) % M1) % M1 = Nat.fib (i + 2) % M1 := by
        rw [← Nat.add_mod, Nat.fib_add_two]
      have hb : (Nat.fib i % M2 + Nat.fib (i + 1) % M2) % M2 = Nat.fib (i + 2) % M2 := by
        rw [← Nat.add_mod, Nat.fib_add_two]
      rw [ha, hb] at hrest
      exact fibAllLoop2_sound M1 M2 P k (i + 1) hrest j (by omega) (by omega)

/-! ### Finite Computations (Discharged by Pure Kernel `decide`) -/

/-- Fast computable digit sum for small numbers (< 10^5). -/
def dsum5 (x : ℕ) : ℕ :=
  x % 10 + (x / 10) % 10 + (x / 100) % 10 + (x / 1000) % 10 + (x / 10000) % 10

lemma dsum5_eq_digitSum {x : ℕ} (hx : x < 100000) : dsum5 x = digitSum x := by
  unfold dsum5
  rw [digitSum_eq_div_add_mod x,
      digitSum_eq_div_add_mod (x / 10),
      digitSum_eq_div_add_mod (x / 10 / 10),
      digitSum_eq_div_add_mod (x / 10 / 10 / 10),
      digitSum_eq_div_add_mod (x / 10 / 10 / 10 / 10)]
  have h0 : x / 10 / 10 / 10 / 10 / 10 = 0 := by omega
  rw [h0, digitSum_zero]
  have d2 : x / 10 / 10 = x / 100 := by omega
  have d3 : x / 10 / 10 / 10 = x / 1000 := by omega
  have d4 : x / 10 / 10 / 10 / 10 = x / 10000 := by omega
  rw [d4, d3, d2]
  omega

-- 1. Verify the 4 Pisano periods: (9999, 600), (100, 600), (99999, 1080), (32, 48).
set_option maxRecDepth 8192 in
private lemma per_9999 : fibPairMod 9999 600 (0 % 9999) (1 % 9999) = (0, 1 % 9999) := by decide
set_option maxRecDepth 8192 in
private lemma per_100  : fibPairMod 100 600 (0 % 100) (1 % 100) = (0, 1 % 100) := by decide
set_option maxRecDepth 8192 in
private lemma per_99999 : fibPairMod 99999 1080 (0 % 99999) (1 % 99999) = (0, 1 % 99999) := by decide
private lemma per_32   : fibPairMod 32 48 (0 % 32) (1 % 32) = (0, 1 % 32) := by decide

-- 2. Step 1: candidate residues modulo 600.
def step1List : List (ℕ × ℕ × ℕ) :=
  [(12, 144, 44), (13, 233, 33), (15, 610, 10), (101, 1112, 1),
   (107, 1124, 13), (150, 2222, 0), (312, 144, 44), (493, 1124, 13),
   (499, 1112, 1), (585, 610, 10), (587, 233, 33)]

def predStep1 (k R4 T2 : ℕ) : Bool :=
  if 0 < R4 && dsum5 R4 ≤ 9 && dsum5 T2 < dsum5 R4 &&
     T2 % 10 ≤ R4 % 10 && (T2 / 10) % 10 ≤ (R4 / 10) % 10 then
    step1List.contains (k, R4, T2)
  else true

set_option maxRecDepth 8192 in
private lemma check_step1 :
    fibAllLoop2 9999 100 predStep1 600 0 (0 % 9999) (1 % 9999) (0 % 100) (1 % 100) = true := by
  decide

-- 3. Step 2: candidate residues modulo 1080.
def allowedMod120 : List ℕ := [12, 13, 15, 19, 30, 72, 101, 105, 107]

def step2List : List (ℕ × ℕ) :=
  [(12, 144), (13, 233), (15, 610), (252, 12321), (255, 610), (312, 2070),
   (492, 20070), (552, 5022), (825, 610), (972, 16011), (1065, 610), (1067, 233)]

def predStep2 (j R5 : ℕ) : Bool :=
  if allowedMod120.contains (j % 120) && 0 < R5 && dsum5 R5 ≤ 9 then
    step2List.contains (j, R5)
  else true

set_option maxRecDepth 8192 in
private lemma check_step2 :
    fibAllLoop 99999 predStep2 1080 0 (0 % 99999) (1 % 99999) = true := by
  decide

-- 4. Step 3 + Step 4: verify the 48-entry table of `F_r % 32` and eliminate all pairs.
def fib32Table : List ℕ :=
  [0, 1, 1, 2, 3, 5, 8, 13, 21, 2, 23, 25, 16, 9, 25, 2,
   27, 29, 24, 21, 13, 2, 15, 17, 0, 17, 17, 2, 19, 21, 8, 29,
   5, 2, 7, 9, 16, 25, 9, 2, 11, 13, 24, 5, 29, 2, 31, 1]

def predFib32 (r v : ℕ) : Bool :=
  fib32Table.getD r 99 == v

private lemma check_fib32 :
    fibAllLoop 32 predFib32 48 0 (0 % 32) (1 % 32) = true := by
  decide

/-- For every `(k, R4, T2) ∈ step1List`, `k % 120 ∈ allowedMod120`. -/
private lemma step1_mod120 :
    step1List.all (fun x => allowedMod120.contains (x.1 % 120)) = true := by
  decide

/-- Every compatible pair `(k, R4, T2) ∈ step1List` and `(j, R5) ∈ step2List`
    has `R5 < 1000` and is incompatible modulo 32 for all valid `c2 ≤ (R5 / 100) % 10`. -/
def pairEliminated : (ℕ × ℕ × ℕ) → (ℕ × ℕ) → Bool
  | (k, R4, T2), (j, R5) =>
    if k % 120 == j % 120 && dsum5 R5 == dsum5 R4 &&
       T2 % 10 ≤ R5 % 10 && (T2 / 10) % 10 ≤ (R5 / 10) % 10 then
      (R5 < 1000) &&
      (List.range ((R5 / 100) % 10 + 1)).all (fun c2 =>
        if dsum5 T2 + c2 < dsum5 R4 then
          ((T2 + 100 * c2) % 32 != fib32Table.getD (k % 24) 99) &&
          ((T2 + 100 * c2) % 32 != fib32Table.getD (k % 24 + 24) 99)
        else true)
    else true

private lemma check_all_pairs :
    step1List.all (fun x => step2List.all (fun y => pairEliminated x y)) = true := by
  decide

/-! ### Main Theorem -/

lemma fib_ge_1000 {n : ℕ} (hn : 17 ≤ n) : 1000 ≤ Nat.fib n := by
  calc 1000 ≤ Nat.fib 17 := by decide
    _ ≤ Nat.fib n := Nat.fib_mono hn

theorem main : ∀ n : ℕ, 15 < n → 1 < persistence (Nat.fib n) := by
  intro n hn
  apply one_lt_persistence_of_ten_le_digitSum
  -- Handle n = 16 directly
  by_cases h16 : n = 16
  · subst h16
    rw [← dsum5_eq_digitSum (x := Nat.fib 16) (by decide)]
    decide
  have h17 : 17 ≤ n := by omega
  have hm1000 : 1000 ≤ Nat.fib n := fib_ge_1000 h17
  apply Nat.le_of_not_gt
  intro hlt
  have hs9 : digitSum (Nat.fib n) ≤ 9 := by omega
  set m := Nat.fib n
  set R4 := m % 9999
  set R5 := m % 99999
  set T2 := m % 100
  -- Apply Lemma 3 for d = 4 (9999) and d = 5 (99999)
  obtain ⟨hR4_pos, hR4_sum, hR4_dig⟩ :=
    fold_mod_pow_sub_one (d := 4) (m := m) (by omega) (by omega) hs9
  obtain ⟨hR5_pos, hR5_sum, hR5_dig⟩ :=
    fold_mod_pow_sub_one (d := 5) (m := m) (by omega) (by omega) hs9
  -- Apply Lemma 1 for k = 2 (100) and k = 3 (1000)
  have hT2_lt : digitSum T2 < digitSum m := digitSum_mod_lt (k := 2) (by omega)
  have hT3_lt : digitSum (m % 1000) < digitSum m := digitSum_mod_lt (k := 3) (by omega)
  -- Convert digitSum to dsum5 on R4, R5, T2
  have hR4_lt : R4 < 100000 := lt_trans (Nat.mod_lt m (by omega)) (by omega)
  have hR5_lt : R5 < 100000 := lt_trans (Nat.mod_lt m (by omega)) (by omega)
  have hT2_lt100 : T2 < 100000 := lt_trans (Nat.mod_lt m (by omega)) (by omega)
  have hdR4 : dsum5 R4 = digitSum m := (dsum5_eq_digitSum hR4_lt).trans hR4_sum
  have hdR5 : dsum5 R5 = digitSum m := (dsum5_eq_digitSum hR5_lt).trans hR5_sum
  have hdT2 : dsum5 T2 = digitSum T2 := dsum5_eq_digitSum hT2_lt100
  -- Relate modular values to periods 600, 1080, 48
  obtain ⟨h9999_0, h9999_1⟩ := fib_period_of_pair 9999 600 per_9999
  obtain ⟨h100_0, h100_1⟩ := fib_period_of_pair 100 600 per_100
  obtain ⟨h99999_0, h99999_1⟩ := fib_period_of_pair 99999 1080 per_99999
  obtain ⟨h32_0, h32_1⟩ := fib_period_of_pair 32 48 per_32
  set k := n % 600
  set j := n % 1080
  have hR4_eq : R4 = Nat.fib k % 9999 := fib_mod_period 9999 600 h9999_0 h9999_1 n
  have hT2_eq : T2 = Nat.fib k % 100 := fib_mod_period 100 600 h100_0 h100_1 n
  have hR5_eq : R5 = Nat.fib j % 99999 := fib_mod_period 99999 1080 h99999_0 h99999_1 n
  have h32_eq : m % 32 = Nat.fib (n % 48) % 32 := fib_mod_period 32 48 h32_0 h32_1 n
  -- Step 1: (k, R4, T2) ∈ step1List
  have hstep1_b : predStep1 k R4 T2 = true := by
    rw [hR4_eq, hT2_eq]
    exact fibAllLoop2_sound 9999 100 predStep1 600 0 check_step1 k (Nat.zero_le _)
      (Nat.mod_lt n (by omega))
  have hT2_d0_R4 : T2 % 10 ≤ R4 % 10 := by
    have := hR4_dig 0 (by omega)
    simpa [dig, T2] using this
  have hT2_d1_R4 : (T2 / 10) % 10 ≤ (R4 / 10) % 10 := by
    have := hR4_dig 1 (by omega)
    have h1 : (T2 / 10) % 10 = dig m 1 := by
      simpa [dig] using dig_mod_pow (m := m) (t := 1) (d := 2) (by omega)
    simpa [dig, h1] using this
  have hmem1 : (k, R4, T2) ∈ step1List := by
    unfold predStep1 at hstep1_b
    have hcond : (0 < R4 && dsum5 R4 ≤ 9 && dsum5 T2 < dsum5 R4 &&
        T2 % 10 ≤ R4 % 10 && (T2 / 10) % 10 ≤ (R4 / 10) % 10) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨hR4_pos, by omega⟩, by omega⟩, hT2_d0_R4⟩, hT2_d1_R4⟩
    simp only [if_pos hcond] at hstep1_b
    exact List.mem_of_elem_eq_true hstep1_b
  -- Step 2: (j, R5) ∈ step2List
  have hk120 : allowedMod120.contains (k % 120) = true :=
    List.all_eq_true.mp step1_mod120 (k, R4, T2) hmem1
  have hkj120 : k % 120 = j % 120 := by
    have h1 : k % 120 = n % 120 := Nat.mod_mod_of_dvd n (by decide : 120 ∣ 600)
    have h2 : j % 120 = n % 120 := Nat.mod_mod_of_dvd n (by decide : 120 ∣ 1080)
    omega
  have hstep2_b : predStep2 j R5 = true := by
    rw [hR5_eq]
    exact fibAllLoop_sound 99999 predStep2 1080 0 check_step2 j (Nat.zero_le _)
      (Nat.mod_lt n (by omega))
  have hmem2 : (j, R5) ∈ step2List := by
    unfold predStep2 at hstep2_b
    have hcond : (allowedMod120.contains (j % 120) && 0 < R5 && dsum5 R5 ≤ 9) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by rw [← hkj120]; exact hk120, hR5_pos⟩, by omega⟩
    simp only [if_pos hcond] at hstep2_b
    exact List.mem_of_elem_eq_true hstep2_b
  -- Step 3 + Step 4: apply pairEliminated
  have hpair : pairEliminated (k, R4, T2) (j, R5) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp check_all_pairs (k, R4, T2) hmem1) (j, R5) hmem2
  have hT2_d0_R5 : T2 % 10 ≤ R5 % 10 := by
    have := hR5_dig 0 (by omega)
    simpa [dig, T2] using this
  have hT2_d1_R5 : (T2 / 10) % 10 ≤ (R5 / 10) % 10 := by
    have := hR5_dig 1 (by omega)
    have h1 : (T2 / 10) % 10 = dig m 1 := by
      simpa [dig] using dig_mod_pow (m := m) (t := 1) (d := 2) (by omega)
    simpa [dig, h1] using this
  have hcond3 : (k % 120 == j % 120 && dsum5 R5 == dsum5 R4 &&
      T2 % 10 ≤ R5 % 10 && (T2 / 10) % 10 ≤ (R5 / 10) % 10) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨hkj120, by omega⟩, hT2_d0_R5⟩, hT2_d1_R5⟩
  rw [pairEliminated, if_pos hcond3, Bool.and_eq_true, decide_eq_true_eq] at hpair
  rcases hpair with ⟨hR5_lt1000, hc2_all⟩
  -- Since R5 < 1000, digits 3 and 4 of m vanish, so m % 100000 = T2 + 100 * c2
  set c2 := dig m 2
  have hc2_le : c2 ≤ (R5 / 100) % 10 := by
    have := hR5_dig 2 (by omega)
    simpa [c2, dig] using this
  have hd3_zero : dig m 3 = 0 := by
    have hle : dig m 3 ≤ dig R5 3 := hR5_dig 3 (by omega)
    have hzero : dig R5 3 = 0 := by
      unfold dig
      omega
    exact Nat.le_zero.mp (hzero ▸ hle)
  have hd4_zero : dig m 4 = 0 := by
    have hle : dig m 4 ≤ dig R5 4 := hR5_dig 4 (by omega)
    have hzero : dig R5 4 = 0 := by
      unfold dig
      omega
    exact Nat.le_zero.mp (hzero ▸ hle)
  have hm_mod1000 : m % 1000 = T2 + 100 * c2 := by
    unfold T2 c2 dig
    omega
  have hm_mod100000 : m % 100000 = T2 + 100 * c2 := by
    unfold dig at hd3_zero hd4_zero
    unfold T2 c2 dig
    omega
  have hm_mod32 : m % 32 = (T2 + 100 * c2) % 32 := by
    have hdiv32 : (m % 100000) % 32 = m % 32 := Nat.mod_mod_of_dvd m (by decide : 32 ∣ 100000)
    rw [← hdiv32, hm_mod100000]
  -- Digit sum of m % 1000 is dsum5 T2 + c2 < dsum5 R4
  have hc2_dsum : dsum5 T2 + c2 < dsum5 R4 := by
    have hsplit3 : digitSum (m % 1000) = digitSum ((m % 1000) / 100) + digitSum ((m % 1000) % 100) :=
      digitSum_split (m % 1000) 2
    have hq3 : (m % 1000) / 100 = c2 := by
      rw [hm_mod1000]; unfold T2; omega
    have hr3 : (m % 1000) % 100 = T2 := by
      rw [hm_mod1000]; unfold T2; omega
    have hc2_lt10 : c2 < 10 := Nat.mod_lt _ (by omega)
    rw [hq3, hr3, digitSum_of_lt_ten hc2_lt10] at hsplit3
    omega
  -- Instantiate hc2_all at c2
  have hc2_mem : c2 ∈ List.range ((R5 / 100) % 10 + 1) :=
    List.mem_range.mpr (by omega)
  have hc2_bad := List.all_eq_true.mp hc2_all c2 hc2_mem
  rw [if_pos hc2_dsum, Bool.and_eq_true, bne_iff_ne, bne_iff_ne] at hc2_bad
  rcases hc2_bad with ⟨hne1, hne2⟩
  -- Finally, n % 48 is either k % 24 or k % 24 + 24, giving a contradiction with fib32Table
  have hk24 : k % 24 = n % 24 := Nat.mod_mod_of_dvd n (by decide : 24 ∣ 600)
  have hn48_cases : n % 48 = k % 24 ∨ n % 48 = k % 24 + 24 := by
    have h24 : (n % 48) % 24 = n % 24 := Nat.mod_mod_of_dvd n (by decide : 24 ∣ 48)
    have hlt48 : n % 48 < 48 := Nat.mod_lt n (by omega)
    omega
  have hfib32_eq : fib32Table.getD (n % 48) 99 = m % 32 := by
    have hchk := fibAllLoop_sound 32 predFib32 48 0 check_fib32 (n % 48) (Nat.zero_le _)
      (Nat.mod_lt n (by omega))
    unfold predFib32 at hchk
    rw [beq_iff_eq] at hchk
    rw [hchk, ← h32_eq]
  rcases hn48_cases with hcase | hcase
  · rw [← hcase, hfib32_eq, hm_mod32] at hne1; exact hne1 rfl
  · rw [← hcase, hfib32_eq, hm_mod32] at hne2; exact hne2 rfl

end OeisA130633

namespace A130633H2
open OeisA130633

/-- Solutions of `y^2 = 5x^2 ± 4` in naturals are consecutive-Fibonacci pairs:
`x = F n` and `y = L n = 2 F (n+1) - F n`. Descent: `(x, y) ↦ ((y-x)/2, 2x - (y-x)/2)`. -/
theorem pell_fib (x : ℕ) : ∀ y : ℕ, (y^2 + 4 = 5*x^2 ∨ y^2 = 5*x^2 + 4) →
    ∃ n, x = Nat.fib n ∧ y + x = 2 * Nat.fib (n+1) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro y hy
  rcases Nat.lt_or_ge x 2 with hx | hx
  · have hyb : y ≤ 3 := by
      by_contra hc
      have h16 : 16 ≤ y^2 := by nlinarith
      interval_cases x <;> rcases hy with h | h <;> (try norm_num at h) <;> omega
    interval_cases x <;> interval_cases y <;> (try norm_num at hy) <;>
      first
        | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
  · have hx4 : 4 ≤ x^2 := by nlinarith
    have hxy : x < y := by
      have hsq : x^2 < y^2 := by rcases hy with h | h <;> omega
      by_contra hc
      have := Nat.pow_le_pow_left (Nat.le_of_not_lt hc) 2
      omega
    have hy3 : y < 3*x := by
      have hsq : y^2 < (3*x)^2 := by
        have e9 : (3*x)^2 = 9*x^2 := by ring
        rw [e9]; rcases hy with h | h <;> omega
      by_contra hc
      have := Nat.pow_le_pow_left (Nat.le_of_not_lt hc) 2
      omega
    have hpar : y % 2 = x % 2 := by
      rcases Nat.even_or_odd' y with ⟨a, ha | ha⟩ <;> rcases Nat.even_or_odd' x with ⟨b, hb | hb⟩ <;>
        subst ha hb <;> rcases hy with h | h <;> (try ring_nf at h) <;> omega
    obtain ⟨u, hu⟩ : ∃ u, y = x + 2*u := ⟨(y - x)/2, by omega⟩
    obtain ⟨z, hz⟩ : ∃ z, 2*x = z + u := ⟨2*x - u, by omega⟩
    have hux : u < x := by omega
    have hz' : z^2 + 4 = 5*u^2 ∨ z^2 = 5*u^2 + 4 := by
      subst hu
      rcases hy with h | h
      · right
        have h' : ((x:ℤ) + 2*u)^2 + 4 = 5*(x:ℤ)^2 := by exact_mod_cast h
        have hz2 : (2:ℤ)*x = z + u := by exact_mod_cast hz
        have : (z:ℤ)^2 = 5*(u:ℤ)^2 + 4 := by linear_combination (-1:ℤ)*h' - ((z:ℤ) + 2*x - u)*hz2
        exact_mod_cast this
      · left
        have h' : ((x:ℤ) + 2*u)^2 = 5*(x:ℤ)^2 + 4 := by exact_mod_cast h
        have hz2 : (2:ℤ)*x = z + u := by exact_mod_cast hz
        have : (z:ℤ)^2 + 4 = 5*(u:ℤ)^2 := by linear_combination (-1:ℤ)*h' - ((z:ℤ) + 2*x - u)*hz2
        exact_mod_cast this
    obtain ⟨n, hn1, hn2⟩ := ih u hux z hz'
    refine ⟨n+1, ?_, ?_⟩
    · omega
    · have h2 : Nat.fib (n+1+1) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
      rw [h2]
      omega

lemma digitSum_pow_ten (k : ℕ) : digitSum (10^k) = 1 := by
  induction k with
  | zero => rw [pow_zero]; exact digitSum_of_lt_ten (by norm_num)
  | succ k ih =>
    rw [digitSum_eq_div_add_mod, pow_succ]
    simp [ih]

lemma digitSum_sparse (e : List ℕ) (he : e.length ≤ 9) :
    digitSum ((e.map (fun k => (10:ℕ)^k)).sum) = e.length := by
  induction e with
  | nil => simp [digitSum]
  | cons j e ih =>
    simp only [List.length_cons] at he
    have ih' := ih (by omega)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hs := digitSum_add_of_le_nine (a := 10^j) (b := (e.map (fun k => (10:ℕ)^k)).sum)
      (by rw [digitSum_pow_ten, ih']; omega)
    rw [hs, digitSum_pow_ten, ih']
    omega

lemma persistence_le_one {m : ℕ} (h : digitSum m < 10) : OMA.S_oeis_a130633.persistence m ≤ 1 := by
  unfold OMA.S_oeis_a130633.persistence
  apply Nat.sInf_le
  show OMA.S_oeis_a130633.digitSum^[1] m < 10
  exact h

end A130633H2

theorem OMA.solution : OMA.R_oeis_a130633_R1.H2 := by
  intro e hlen x hx _ _ y hy
  have hlen8 : e.length ≤ 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen
    omega
  have hY : y.natAbs^2 + 4 = 5*x^2 := by
    have h : ((y.natAbs:ℕ):ℤ)^2 + 4 = 5*(x:ℤ)^2 := by
      rw [Int.natAbs_sq]; linarith
    exact_mod_cast h
  obtain ⟨n, hn, -⟩ := A130633H2.pell_fib x y.natAbs (Or.inl hY)
  have hn15 : 15 < n := by
    by_contra hle
    have h1 : Nat.fib n ≤ Nat.fib 15 := Nat.fib_mono (by omega)
    have h2 : Nat.fib 15 = 610 := by decide
    have h3 : (610:ℕ) < 10^20 := by norm_num
    omega
  have hp := OeisA130633.main n hn15
  have hd : OeisA130633.digitSum x = e.length := A130633H2.digitSum_sparse e (by omega)
  rw [← hn] at hp
  have := A130633H2.persistence_le_one (m := x) (by omega)
  omega
