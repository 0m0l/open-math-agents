import OMAReductions.R_oeis_a278833_R1

-- Step oeis-a278833.R1.H1: hypothesis H1 of reduction oeis-a278833.R1
-- Credit: @58trgrgy2s-oss
-- Iterate n = 1..2619 carrying (F n, F (n+1), running max of v): Bool checker (decide +kernel) with a digit sum computed in base-10^9 chunks, proved equal to (Nat.digits 10 ·).sum.

namespace OMA.P_oeis_a278833_R1_H1
open OMA.S_oeis_a278833

def S10 (n : ℕ) : ℕ := (Nat.digits 10 n).sum

theorem S10_step (n : ℕ) : S10 n = n % 10 + S10 (n / 10) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [S10]
  · simp [S10, Nat.digits_def' (by norm_num : 1 < 10) hn]

theorem S10_split : ∀ (k n : ℕ), S10 n = S10 (n % 10 ^ k) + S10 (n / 10 ^ k) := by
  intro k
  induction k with
  | zero => intro n; simp [S10, Nat.mod_one]
  | succ k ih =>
    intro n
    rw [S10_step n, ih (n / 10), S10_step (n % 10 ^ (k + 1))]
    have h1 : n % 10 ^ (k + 1) % 10 = n % 10 := by
      rw [pow_succ', Nat.mod_mul_right_mod]
    have h2 : n % 10 ^ (k + 1) / 10 = n / 10 % 10 ^ k := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have h3 : n / 10 / 10 ^ k = n / 10 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    rw [h1, h2, h3]; ring

/-- chunked digit sum, fuel-based -/
def ds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else n % 10 + ds f (n / 10)

def cs : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else ds 9 (n % 10 ^ 9) + cs f (n / 10 ^ 9)

theorem ds_eq : ∀ (f n : ℕ), n < 10 ^ f → ds f n = S10 n := by
  intro f
  induction f with
  | zero => intro n hn; have : n = 0 := by simpa using hn
            subst this; simp [ds, S10]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [ds, S10]
    · simp only [ds, h0, if_false]
      rw [S10_step n, ih (n / 10) (by rw [pow_succ] at hn; omega)]

theorem cs_eq : ∀ (f n : ℕ), n ≤ f → cs f n = S10 n := by
  intro f
  induction f with
  | zero => intro n hn; have : n = 0 := by omega
            subst this; simp [cs, S10]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [cs, S10]
    · simp only [cs, h0, if_false]
      rw [S10_split 9 n, ds_eq 9 _ (Nat.mod_lt _ (by positivity)),
        ih _ (by have := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (show 1 < 10 ^ 9 by norm_num); omega)]

def w (n a : ℕ) : ℤ := (cs a a : ℤ) - n

theorem w_eq (n : ℕ) : w n (Nat.fib n) = v n := by
  simp only [w, v, cs_eq _ _ le_rfl, S10]

def inZ (n : ℕ) : Bool :=
  n == 0 || n == 6 || n == 11 || n == 16 || n == 58 || n == 178 || n == 195 || n == 273 ||
    n == 695 || n == 862 || n == 989 || n == 2477 || n == 2619

def chk : ℕ → ℕ → ℕ → ℕ → ℤ → Bool
  | 0, _, _, _, _ => true
  | k + 1, n, a, b, best =>
    (decide (best < w n a) == inZ n) && chk k (n + 1) b (a + b) (max best (w n a))

theorem chk_spec : ∀ (k n : ℕ) (best : ℤ), 1 ≤ n →
    (∀ m < n, v m ≤ best) → (∃ m < n, v m = best) →
    chk k n (Nat.fib n) (Nat.fib (n + 1)) best = true →
    ∀ i < k, ((∀ m < n + i, v m < v (n + i)) ↔ inZ (n + i) = true) := by
  intro k
  induction k with
  | zero => intro n _ _ _ _ _ i hi; omega
  | succ k ih =>
    intro n best hn hle hex h i hi
    simp only [chk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    rw [w_eq] at h1 h2
    rw [show Nat.fib n + Nat.fib (n + 1) = Nat.fib (n + 2) from (Nat.fib_add_two).symm] at h2
    rcases i with _ | i
    · simp only [Nat.add_zero]
      rw [← h1, decide_eq_true_iff]
      constructor
      · intro H; obtain ⟨m, hm, rfl⟩ := hex; exact H m hm
      · intro H m hm; exact lt_of_le_of_lt (hle m hm) H
    · have := ih (n + 1) (max best (v n)) (by omega)
        (by
          intro m hm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
          · exact le_trans (hle m hm) (le_max_left _ _)
          · exact le_max_right _ _)
        (by
          rcases le_total best (v n) with hb | hb
          · exact ⟨n, by omega, (max_eq_right hb).symm⟩
          · obtain ⟨m, hm, he⟩ := hex
            exact ⟨m, by omega, by rw [max_eq_left hb, he]⟩)
        h2 i (by omega)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

theorem chk_run : chk 2619 1 1 1 0 = true := by decide +kernel

theorem main : OMA.R_oeis_a278833_R1.H1 := by
  intro n hn
  have hmem : n ∈ ({0, 6, 11, 16, 58, 178, 195, 273, 695, 862, 989, 2477, 2619} : Set ℕ) ↔
      inZ n = true := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, inZ, Bool.or_eq_true, beq_iff_eq]
    tauto
  rw [hmem]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [inZ]
  · have hv0 : v 0 = 0 := by simp [v]
    have := chk_spec 2619 1 0 le_rfl
      (by intro m hm; have : m = 0 := by omega
          subst this; rw [hv0])
      ⟨0, by omega, hv0⟩ (by simpa using chk_run) (n - 1) (by omega)
    rwa [show 1 + (n - 1) = n by omega] at this

end OMA.P_oeis_a278833_R1_H1

theorem OMA.solution : OMA.R_oeis_a278833_R1.H1 := OMA.P_oeis_a278833_R1_H1.main

