import OMAStatements.S_mo_212062
import Mathlib

namespace OMA.P_mo_212062

open Finset Filter

/-- coefficient: divisible by every prime at most j, and at least 2^(j^2) -/
def c (j : ℕ) : ℕ := j.factorial * 2 ^ (j ^ 2)

/-- truncated sum -/
def F (N n : ℕ) : ℕ := ∑ j ∈ range N, c j * (n / 2 ^ j)

/-- the sequence a(n) = n + sum over j of j! 2^(j^2) floor(n / 2^j) -/
def a (n : ℕ) : ℕ := n + F n n

lemma F_mono_right (N : ℕ) {m n : ℕ} (h : m ≤ n) : F N m ≤ F N n := by
  unfold F
  apply sum_le_sum
  intro j _
  exact Nat.mul_le_mul_left _ (Nat.div_le_div_right h)

lemma F_mono_left {M N : ℕ} (h : M ≤ N) (n : ℕ) : F M n ≤ F N n := by
  unfold F
  apply sum_le_sum_of_subset_of_nonneg
  · exact range_subset_range.2 h
  · intros; exact Nat.zero_le _

lemma F_stable {N n : ℕ} (h : n ≤ N) : F N n = F n n := by
  unfold F
  symm
  apply sum_subset (range_subset_range.2 h)
  intro j _ hj
  have hj' : n ≤ j := by simpa using hj
  have : n < 2 ^ j := lt_of_le_of_lt hj' Nat.lt_two_pow_self
  rw [Nat.div_eq_of_lt this, mul_zero]

lemma a_eq {N n : ℕ} (h : n ≤ N) : a n = n + F N n := by
  rw [a, F_stable h]

lemma a_strictMono : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h1 : F n n ≤ F (n + 1) (n + 1) :=
    le_trans (F_mono_right n (Nat.le_succ n)) (F_mono_left (Nat.le_succ n) _)
  unfold a
  omega

lemma term_le_a {j n : ℕ} (hj : j < n) : c j * (n / 2 ^ j) ≤ a n := by
  have : c j * (n / 2 ^ j) ≤ F n n := by
    unfold F
    exact single_le_sum (f := fun j => c j * (n / 2 ^ j)) (fun _ _ => Nat.zero_le _)
      (mem_range.2 hj)
  unfold a
  omega

lemma lower (k : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ k < a n := by
  rw [eventually_atTop]
  refine ⟨2 ^ (2 * k + 3), fun n hn => ?_⟩
  set L := Nat.log 2 n with hL
  have hn0 : n ≠ 0 := by
    have : 0 < 2 ^ (2 * k + 3) := by positivity
    omega
  have hLk : 2 * k + 3 ≤ L := Nat.le_log_of_pow_le (by norm_num) hn
  have h1 : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn0
  have h2 : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hLn : L < n := lt_of_lt_of_le Nat.lt_two_pow_self h1
  have h3 : c L * (n / 2 ^ L) ≤ a n := term_le_a hLn
  have h4 : 1 ≤ n / 2 ^ L := (Nat.one_le_div_iff (by positivity)).2 h1
  have h5 : 2 ^ (L ^ 2) ≤ c L := by
    unfold c
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos L)
  have h6 : 2 ^ (L ^ 2) ≤ a n := by
    calc 2 ^ (L ^ 2) ≤ c L := h5
      _ = c L * 1 := (mul_one _).symm
      _ ≤ c L * (n / 2 ^ L) := Nat.mul_le_mul_left _ h4
      _ ≤ a n := h3
  have h7 : n ^ (k + 1) < (2 ^ (L + 1)) ^ (k + 1) :=
    Nat.pow_lt_pow_left h2 (by omega)
  have h8 : (2 ^ (L + 1)) ^ (k + 1) ≤ 2 ^ (L ^ 2) := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by norm_num)
    nlinarith
  have h9 : n ^ k ≤ n ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

lemma cube_le_two_pow : ∀ L : ℕ, 10 ≤ L → L ^ 3 ≤ 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    rw [pow_succ 2 L]
    have h1 : 10 * L ^ 2 ≤ L ^ 3 := by
      have : L ^ 3 = L * L ^ 2 := by ring
      rw [this]; exact Nat.mul_le_mul_right _ hL
    have h2 : L ≤ L ^ 2 := by nlinarith
    have h3 : (L + 1) ^ 3 = L ^ 3 + 3 * L ^ 2 + 3 * L + 1 := by ring
    omega

lemma a_upper (n : ℕ) (hn0 : n ≠ 0) :
    a n < 2 ^ (2 * (Nat.log 2 n) ^ 2 + 2 * Nat.log 2 n + 3) := by
  set L := Nat.log 2 n with hL
  have h2 : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hterm : ∀ j ∈ range n, c j * (n / 2 ^ j) ≤ 2 ^ (2 * L ^ 2) * n := by
    intro j _
    by_cases hj : j ≤ L
    · have e1 : j.factorial ≤ 2 ^ (j ^ 2) := by
        calc j.factorial ≤ j ^ j := Nat.factorial_le_pow j
          _ ≤ (2 ^ j) ^ j := Nat.pow_le_pow_left Nat.lt_two_pow_self.le j
          _ = 2 ^ (j ^ 2) := by rw [← pow_mul, sq]
      have e2 : c j ≤ 2 ^ (2 * L ^ 2) := by
        unfold c
        calc j.factorial * 2 ^ (j ^ 2) ≤ 2 ^ (j ^ 2) * 2 ^ (j ^ 2) :=
              Nat.mul_le_mul_right _ e1
          _ = 2 ^ (2 * j ^ 2) := by rw [← pow_add, two_mul]
          _ ≤ 2 ^ (2 * L ^ 2) := by
              apply Nat.pow_le_pow_right (by norm_num)
              have : j ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hj 2
              omega
      exact Nat.mul_le_mul e2 (Nat.div_le_self _ _)
    · have hj' : L + 1 ≤ j := by omega
      have : n < 2 ^ j := lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) hj')
      rw [Nat.div_eq_of_lt this, mul_zero]
      exact Nat.zero_le _
  have hF : F n n ≤ n * (2 ^ (2 * L ^ 2) * n) := by
    unfold F
    have := sum_le_card_nsmul (range n) (fun j => c j * (n / 2 ^ j)) _ hterm
    simpa using this
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
  have hp : 1 ≤ 2 ^ (2 * L ^ 2) := Nat.one_le_two_pow
  have h3 : a n ≤ 2 * (n * n) * 2 ^ (2 * L ^ 2) := by
    unfold a
    have : n ≤ n * n * 2 ^ (2 * L ^ 2) := by
      calc n = n * 1 * 1 := by ring
        _ ≤ n * n * 2 ^ (2 * L ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn1) hp
    nlinarith
  have h4 : n * n < 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_lt_mul'' h2 h2
  have h5 : 2 * (n * n) * 2 ^ (2 * L ^ 2) < 2 * (2 ^ (L + 1) * 2 ^ (L + 1)) * 2 ^ (2 * L ^ 2) := by
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    omega
  have h6 : 2 * (2 ^ (L + 1) * 2 ^ (L + 1)) * 2 ^ (2 * L ^ 2) = 2 ^ (2 * L ^ 2 + 2 * L + 3) := by
    ring
  omega

lemma upper (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (a n : ℝ) < (1 + ε) ^ n := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 : ℝ) (show (1 : ℝ) < 1 + ε by linarith)
  rw [eventually_atTop]
  refine ⟨2 ^ (7 * m + 10), fun n hn => ?_⟩
  set L := Nat.log 2 n with hL
  have hn0 : n ≠ 0 := by
    have : 0 < 2 ^ (7 * m + 10) := by positivity
    omega
  have hLk : 7 * m + 10 ≤ L := Nat.le_log_of_pow_le (by norm_num) hn
  have h1 : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn0
  have hcube : L ^ 3 ≤ 2 ^ L := cube_le_two_pow L (by omega)
  set E := 2 * L ^ 2 + 2 * L + 3 with hE
  have hmE : m * E ≤ n := by
    have : m * E ≤ L ^ 3 := by
      have e1 : E ≤ 7 * L ^ 2 := by rw [hE]; nlinarith
      have e2 : 7 * m ≤ L := by omega
      calc m * E ≤ m * (7 * L ^ 2) := Nat.mul_le_mul_left _ e1
        _ = (7 * m) * L ^ 2 := by ring
        _ ≤ L * L ^ 2 := Nat.mul_le_mul_right _ e2
        _ = L ^ 3 := by ring
    omega
  have hup : a n < 2 ^ E := a_upper n hn0
  have h1e : (1 : ℝ) ≤ 1 + ε := by linarith
  calc (a n : ℝ) < ((2 ^ E : ℕ) : ℝ) := by exact_mod_cast hup
    _ = (2 : ℝ) ^ E := by push_cast; rfl
    _ ≤ ((1 + ε) ^ m) ^ E := pow_le_pow_left₀ (by norm_num) hm.le E
    _ = (1 + ε) ^ (m * E) := by rw [← pow_mul]
    _ ≤ (1 + ε) ^ n := pow_le_pow_right₀ h1e hmE

lemma F_trunc (p : ℕ) (hp : 0 < p) {N : ℕ} (h : p ≤ N) (n : ℕ) :
    ((F N n : ℕ) : ZMod p) = ((F p n : ℕ) : ZMod p) := by
  unfold F
  push_cast
  symm
  apply sum_subset (range_subset_range.2 h)
  intro j _ hj
  have hj' : p ≤ j := by simpa using hj
  have hd : p ∣ c j := by
    unfold c
    exact Dvd.dvd.mul_right (Nat.dvd_factorial hp hj') _
  have : ((c j : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  rw [this, zero_mul]

lemma F_shift (p n : ℕ) :
    ((F p (n + p * 2 ^ p) : ℕ) : ZMod p) = ((F p n : ℕ) : ZMod p) := by
  unfold F
  push_cast
  apply sum_congr rfl
  intro j hj
  have hj' : j < p := mem_range.1 hj
  have e : (n + p * 2 ^ p) / 2 ^ j = n / 2 ^ j + p * 2 ^ (p - j) := by
    have : p * 2 ^ p = 2 ^ j * (p * 2 ^ (p - j)) := by
      have : 2 ^ p = 2 ^ j * 2 ^ (p - j) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [this, Nat.add_mul_div_left _ _ (by positivity)]
  rw [e]
  push_cast
  simp

lemma periodic (p : ℕ) (hp : 0 < p) (n : ℕ) : a (n + p * 2 ^ p) ≡ a n [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [a_eq (N := n + p * 2 ^ p + p) (n := n + p * 2 ^ p) (by omega),
    a_eq (N := n + p) (n := n) (by omega)]
  push_cast
  rw [F_trunc p hp (by omega), F_trunc p hp (by omega : p ≤ n + p), F_shift]
  simp

end OMA.P_mo_212062

theorem OMA.solution : type_of% @OMA.S_mo_212062.main := by
  refine ⟨OMA.P_mo_212062.a, OMA.P_mo_212062.a_strictMono, OMA.P_mo_212062.lower,
    OMA.P_mo_212062.upper, 0, ?_⟩
  intro p _ hp
  exact ⟨p * 2 ^ p, Nat.mul_pos hp.pos (by positivity), fun n => OMA.P_mo_212062.periodic p hp.pos n⟩
