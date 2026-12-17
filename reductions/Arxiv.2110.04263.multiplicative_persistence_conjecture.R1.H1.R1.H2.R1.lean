import OMAReductions.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1

/-!
A finite check controls small even products after the first step. A digit
budget also handles decimal strings with at most fourteen digits different
from one, irrespective of their length. The remaining cases distinguish
orbits that hit zero from those that do not.
-/

open Arxiv.«2110.04263»

namespace OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1_H2_R1

private theorem prod_digits_of_pos {n : ℕ} (h : 0 < n) :
    digitProduct n = (Nat.digits 10 n).prod := by
  cases n with
  | zero => omega
  | succ _ => rfl

private theorem even_step {n : ℕ} (he : 2 ∣ n) : 2 ∣ digitProduct n := by
  by_cases hz : n = 0
  · simp [hz, digitProduct]
  have hn : 0 < n := Nat.pos_of_ne_zero hz
  rw [prod_digits_of_pos hn, Nat.digits_def' (by decide) hn, List.prod_cons]
  exact dvd_mul_of_dvd_left (by omega) _

private theorem even_iterate {n : ℕ} (h : 2 ∣ n) (j : ℕ) : 2 ∣ (digitProduct^[j]) n := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact even_step ih

private theorem zero_step_of_digit {n : ℕ} (h : 0 ∈ Nat.digits 10 n) : digitProduct n = 0 := by
  by_cases hz : n = 0
  · simp [hz, digitProduct]
  rw [prod_digits_of_pos (Nat.pos_of_ne_zero hz)]
  exact List.prod_eq_zero h

private theorem zero_of_ten_dvd {n : ℕ} (h : 10 ∣ n) : digitProduct n = 0 := by
  by_cases hz : n = 0
  · simp [hz, digitProduct]
  have hn : 0 < n := Nat.pos_of_ne_zero hz
  rw [prod_digits_of_pos hn, Nat.digits_def' (by decide) hn,
    Nat.mod_eq_zero_of_dvd h, List.prod_cons, zero_mul]

private theorem zero_after_five {n : ℕ} (he : 2 ∣ n) (h : 5 ∈ Nat.digits 10 n) :
    digitProduct (digitProduct n) = 0 := by
  by_cases hz : n = 0
  · simp [hz, digitProduct]
  have h5 : 5 ∣ digitProduct n := by
    rw [prod_digits_of_pos (Nat.pos_of_ne_zero hz)]
    exact List.dvd_prod h
  apply zero_of_ten_dvd
  exact (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd (even_step he) h5

private theorem zero_persists {n j t : ℕ} (h : (digitProduct^[j]) n = 0) (hle : j ≤ t) :
    (digitProduct^[t]) n = 0 := by
  rw [show t = t - j + j by omega, Function.iterate_add_apply, h]
  exact (show Function.IsFixedPt digitProduct 0 from rfl).iterate _

private theorem smooth_budget (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10)
    (h0 : 0 ∉ ds) (h5 : 5 ∉ ds) :
    ∃ a b c : ℕ, ds.prod = 2 ^ a * 3 ^ b * 7 ^ c ∧
      2 * a + 3 * b + 6 * c ≤ 6 * ds.countP (fun d => d != 1) := by
  induction ds with
  | nil => exact ⟨0, 0, 0, by decide, by decide⟩
  | cons d ds ih =>
    obtain ⟨a, b, c, he, hbudget⟩ := ih
      (fun x hx => hd x (List.mem_cons_of_mem _ hx))
      (fun hx => h0 (List.mem_cons_of_mem _ hx))
      (fun hx => h5 (List.mem_cons_of_mem _ hx))
    have hlt := hd d List.mem_cons_self
    have hne0 : d ≠ 0 := fun hz => h0 (hz ▸ List.mem_cons_self)
    have hne5 : d ≠ 5 := fun hz => h5 (hz ▸ List.mem_cons_self)
    rw [List.prod_cons, he, List.countP_cons]
    interval_cases d
    · exact (hne0 rfl).elim
    · exact ⟨a, b, c, by ring, by simpa using hbudget⟩
    · exact ⟨a + 1, b, c, by ring, by simp; omega⟩
    · exact ⟨a, b + 1, c, by ring, by simp; omega⟩
    · exact ⟨a + 2, b, c, by ring, by simp; omega⟩
    · exact (hne5 rfl).elim
    · exact ⟨a + 1, b + 1, c, by ring, by simp; omega⟩
    · exact ⟨a, b, c + 1, by ring, by simp; omega⟩
    · exact ⟨a + 3, b, c, by ring, by simp; omega⟩
    · exact ⟨a, b + 2, c, by ring, by simp; omega⟩

private theorem prod_le_digit_budget (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    ds.prod ≤ 9 ^ ds.countP (fun d => d != 1) := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have hd' := hd d List.mem_cons_self
    have ht := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    rw [List.prod_cons, List.countP_cons]
    by_cases he : d = 1
    · simpa [he] using ht
    · simpa [he, pow_succ, Nat.mul_comm] using
        Nat.mul_le_mul (show d ≤ 9 by omega) ht

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
private theorem smooth_table (a : ℕ) (ha : a < 43) :
    ∀ b : Fin 29, ∀ c : Fin 15, 0 < a →
      (2 ^ a * 3 ^ b.val * 7 ^ c.val ≤ 9 ^ 13 ∨
        (2 ^ a * 3 ^ b.val * 7 ^ c.val ≤ 9 ^ 14 ∧
          2 * a + 3 * b.val + 6 * c.val ≤ 84)) →
      (digitProduct^[9]) (2 ^ a * 3 ^ b.val * 7 ^ c.val) < 10 := by
  interval_cases a <;> decide +kernel

private theorem exp_lt_of_pow_le {p a limit bound : ℕ} (hp : 0 < p)
    (hbig : bound < p ^ limit) (h : p ^ a ≤ bound) : a < limit := by
  by_contra! hn
  exact (not_le_of_gt hbig) ((Nat.pow_le_pow_right hp hn).trans h)

private theorem bounded_smooth {a b c : ℕ} (ha : 0 < a)
    (h : 2 ^ a * 3 ^ b * 7 ^ c ≤ 9 ^ 13 ∨
      (2 ^ a * 3 ^ b * 7 ^ c ≤ 9 ^ 14 ∧ 2 * a + 3 * b + 6 * c ≤ 84)) :
    (digitProduct^[9]) (2 ^ a * 3 ^ b * 7 ^ c) < 10 := by
  have hbounds : a < 43 ∧ b < 29 ∧ c < 15 := by
    rcases h with hs | ⟨_, hbudget⟩
    · have h2 : 2 ^ a ≤ 2 ^ a * 3 ^ b * 7 ^ c :=
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < 3 ^ b)).trans
          (Nat.le_mul_of_pos_right _ (by positivity))
      have h3 : 3 ^ b ≤ 2 ^ a * 3 ^ b * 7 ^ c :=
        (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ a)).trans
          (Nat.le_mul_of_pos_right _ (by positivity))
      have h7 : 7 ^ c ≤ 2 ^ a * 3 ^ b * 7 ^ c :=
        Nat.le_mul_of_pos_left _ (by positivity)
      exact ⟨exp_lt_of_pow_le (by decide) (by decide) (h2.trans hs),
        exp_lt_of_pow_le (by decide) (by decide) (h3.trans hs),
        exp_lt_of_pow_le (by decide) (by decide) (h7.trans hs)⟩
    · omega
  exact smooth_table a hbounds.1 ⟨b, hbounds.2.1⟩ ⟨c, hbounds.2.2⟩ ha h

private theorem bounded_successor {n : ℕ} (hn : 0 < n) (he : 2 ∣ n)
    (h0 : 0 ∉ Nat.digits 10 n) (h5 : 5 ∉ Nat.digits 10 n)
    (h : digitProduct n ≤ 9 ^ 13 ∨ (Nat.digits 10 n).countP (fun d => d != 1) ≤ 14) :
    (digitProduct^[9]) (digitProduct n) < 10 := by
  have hdigits (d : ℕ) (hd : d ∈ Nat.digits 10 n) : d < 10 :=
    Nat.digits_lt_base (by decide) hd
  obtain ⟨a, b, c, heq, hbudget⟩ := smooth_budget _ hdigits h0 h5
  rw [← prod_digits_of_pos hn] at heq
  have heven := even_step he
  have ha : 0 < a := by
    by_contra! h'
    have ha0 : a = 0 := by omega
    rw [heq, ha0, pow_zero, one_mul] at heven
    rcases Nat.prime_two.dvd_mul.mp heven with h3 | h7
    · exact (by decide : ¬ 2 ∣ (3 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow h3)
    · exact (by decide : ¬ 2 ∣ (7 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow h7)
  rw [heq]
  apply bounded_smooth ha
  rcases h with hsize | hcount
  · exact Or.inl (heq ▸ hsize)
  · have hsize := prod_le_digit_budget (Nat.digits 10 n) hdigits
    rw [← prod_digits_of_pos hn, heq] at hsize
    exact Or.inr ⟨hsize.trans (Nat.pow_le_pow_right (by decide) hcount), by omega⟩

/-- The eventual-zero case beyond the certified cutoff and digit budget. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a →
    let n := 2 ^ a * 3 ^ b * 7 ^ c
    let m := digitProduct n
    0 ∉ Nat.digits 10 n → 5 ∉ Nat.digits 10 n →
    9 ^ 13 < m → 14 < (Nat.digits 10 n).countP (fun d => d != 1) →
    (∀ j < 9, 0 ∉ Nat.digits 10 ((digitProduct^[j]) m)) →
    (∀ j < 8, 5 ∉ Nat.digits 10 ((digitProduct^[j]) m)) →
    (∃ j, (digitProduct^[j]) m = 0) → (digitProduct^[9]) m = 0

/-- The nonzero even orbits beyond the certified cutoff and digit budget. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 0 < a →
    let n := 2 ^ a * 3 ^ b * 7 ^ c
    let m := digitProduct n
    0 ∉ Nat.digits 10 n → 5 ∉ Nat.digits 10 n →
    9 ^ 13 < m → 14 < (Nat.digits 10 n).countP (fun d => d != 1) →
    (∀ j < 9, 0 ∉ Nat.digits 10 ((digitProduct^[j]) m)) →
    (∀ j < 8, 5 ∉ Nat.digits 10 ((digitProduct^[j]) m)) →
    (∀ j, (digitProduct^[j]) m ≠ 0) → (digitProduct^[9]) m < 10

theorem main : H1 → H2 → OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1.H2 := by
  intro hzero hnonzero a b c ha h0 h5
  let n := 2 ^ a * 3 ^ b * 7 ^ c
  let m := digitProduct n
  have hn : 0 < n := by dsimp [n]; positivity
  have he : 2 ∣ n := by
    dsimp [n]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _) _
  change (digitProduct^[10]) n < 10
  rw [show (10 : ℕ) = Nat.succ 9 from rfl, Function.iterate_succ_apply]
  change (digitProduct^[9]) m < 10
  by_cases hsmall : m ≤ 9 ^ 13 ∨ (Nat.digits 10 n).countP (fun d => d != 1) ≤ 14
  · exact bounded_successor hn he h0 h5 hsmall
  push Not at hsmall
  by_contra hfail
  have hp0 (j : ℕ) (hj : j < 9) : 0 ∉ Nat.digits 10 ((digitProduct^[j]) m) := by
    intro h
    have hz : (digitProduct^[j + 1]) m = 0 := by
      rw [Function.iterate_succ_apply']
      exact zero_step_of_digit h
    apply hfail
    rw [zero_persists hz (by omega)]
    decide
  have hp5 (j : ℕ) (hj : j < 8) : 5 ∉ Nat.digits 10 ((digitProduct^[j]) m) := by
    intro h
    have hz : (digitProduct^[j + 2]) m = 0 := by
      rw [show j + 2 = j.succ.succ by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      exact zero_after_five (even_iterate (even_step he) j) h
    apply hfail
    rw [zero_persists hz (by omega)]
    decide
  by_cases hz : ∃ j, (digitProduct^[j]) m = 0
  · have hf := hzero a b c ha h0 h5 hsmall.1 hsmall.2 hp0 hp5 hz
    apply hfail
    rw [show (digitProduct^[9]) m = 0 from hf]
    decide
  · exact hfail (hnonzero a b c ha h0 h5 hsmall.1 hsmall.2 hp0 hp5 (fun j h => hz ⟨j, h⟩))

end OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1_H2_R1
