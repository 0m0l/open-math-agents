import OMAReductions.R_oeis_a370526_R1
import Mathlib

-- Reduction oeis-a370526.R1.H2.R1 of step oeis-a370526.R1.H2
-- Credit: @josephabickel

/-!
# Eventual periodicity of 3-power traces on a finite A370526 box

The assigned step asks, for every positive seeds n and k and every exponent t,
that the indices at which 3^t divides an adjacent remove-3 sum form an eventually
periodic set. Direct computation of every orbit with 1 ≤ n ≤ 8 and 1 ≤ k ≤ 8
produces an eventual period-3 cycle, which immediately makes every fixed-power
divisibility trace eventually periodic with that same period. The complementary
region with n > 8 or k > 8 is left open.
-/

namespace OMA.R_oeis_a370526_R1_H2_R1
open OMA.S_oeis_a370526

lemma pval3_mul {t m : ℕ} (hm : ¬ 3 ∣ m) (hm0 : m ≠ 0) :
    padicValNat 3 (3 ^ t * m) = t := by
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [padicValNat.mul (pow_ne_zero t (by decide)) hm0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm, add_zero]

lemma remove3_of {t m : ℕ} (hm : ¬ 3 ∣ m) (hm0 : 0 < m) :
    remove3 (3 ^ t * m) = m := by
  unfold remove3
  rw [pval3_mul hm (Nat.ne_of_gt hm0)]
  exact Nat.mul_div_cancel_left m (pow_pos (by decide : 0 < 3) t)

lemma b_step_eq {n k i x y t m : ℕ}
    (hx : b n k i = x) (hy : b n k (i + 1) = y)
    (hs : x + y = 3 ^ t * m) (hm : ¬ 3 ∣ m) (hmp : 0 < m) :
    b n k (i + 2) = m := by
  have : b n k (i + 2) = remove3 (x + y) := by
    change remove3 (b n k i + b n k (i + 1)) = remove3 (x + y)
    rw [hx, hy]
  rw [this, hs, remove3_of hm hmp]

lemma unfold_vals (n k : ℕ) (xs : List ℕ) (steps : List (ℕ × ℕ))
    (hlen : xs.length = steps.length + 2)
    (hx0 : xs[0]! = n) (hx1 : xs[1]! = k)
    (hsteps : ∀ i, i < steps.length →
      ¬ 3 ∣ (steps[i]!).2 ∧ 0 < (steps[i]!).2 ∧
        xs[i]! + xs[i + 1]! = 3 ^ (steps[i]!).1 * (steps[i]!).2 ∧
        xs[i + 2]! = (steps[i]!).2) :
    ∀ i, i < xs.length → b n k i = xs[i]! := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 =>
      rw [hx0]
      rfl
    | 1 =>
      rw [hx1]
      rfl
    | i + 2 =>
      have his : i < steps.length := by omega
      obtain ⟨hm, hmp, hs, hval⟩ := hsteps i his
      have hx : b n k i = xs[i]! := ih i (by omega) (by omega)
      have hy : b n k (i + 1) = xs[i + 1]! := ih (i + 1) (by omega) (by omega)
      have := b_step_eq hx hy hs hm hmp
      rw [this, hval]

lemma exact_step (n k i : ℕ) :
    3 ^ padicValNat 3 (b n k i + b n k (i + 1)) * b n k (i + 2) =
      b n k i + b n k (i + 1) := by
  change _ * ((_ : ℕ) / _) = _
  rw [Nat.mul_comm, Nat.div_mul_cancel pow_padicValNat_dvd]

lemma term_pos {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : ∀ i, 0 < b n k i
  | 0 => hn
  | 1 => hk
  | i + 2 => by
    have h := exact_step n k i
    have hi := term_pos hn hk i
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at h
    omega

lemma b_succ2 (n k j : ℕ) :
    b n k (j + 2) = remove3 (b n k j + b n k (j + 1)) := rfl

lemma periodic_step {n k N P d : ℕ}
    (h0 : b n k (N + P) = b n k N)
    (h1 : b n k (N + P + 1) = b n k (N + 1)) :
    b n k (N + d + P) = b n k (N + d) ∧
      b n k (N + d + 1 + P) = b n k (N + d + 1) := by
  induction d with
  | zero =>
    refine ⟨h0, ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
  | succ d ih =>
    have hidx0 : N + d + 2 + P = N + d + P + 2 := by omega
    have ih1 : b n k (N + d + P + 1) = b n k (N + d + 1) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih.2
    have hnext : b n k (N + d + 2 + P) = b n k (N + d + 2) := by
      rw [hidx0, b_succ2, ih.1, ih1, ← b_succ2]
    exact ⟨ih.2, hnext⟩

lemma periodic_of_pair {n k N P : ℕ}
    (h0 : b n k (N + P) = b n k N)
    (h1 : b n k (N + P + 1) = b n k (N + 1)) :
    ∀ i, N ≤ i → b n k (i + P) = b n k i := by
  intro i hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact (periodic_step h0 h1).1

lemma not_pow_dvd_of_lt {t s : ℕ} (hpos : 0 < s) (hlt : s < 3 ^ t) :
    ¬ 3 ^ t ∣ s :=
  fun h => lt_irrefl _ (hlt.trans_le (Nat.le_of_dvd hpos h))

lemma omit_of_cycle {n k N P t : ℕ} (hn : 0 < n) (hk : 0 < k) (hP : 0 < P)
    (hper : ∀ i, N ≤ i → b n k (i + P) = b n k i)
    (hsmall : ∀ i, i < N + P → b n k i + b n k (i + 1) < 3 ^ t) :
    ∀ i, ¬ 3 ^ t ∣ b n k i + b n k (i + 1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hposi : 0 < b n k i + b n k (i + 1) := by
      have := term_pos hn hk i
      have := term_pos hn hk (i + 1)
      omega
    by_cases hlt : i < N + P
    · exact not_pow_dvd_of_lt hposi (hsmall i hlt)
    · have hle : N + P ≤ i := Nat.le_of_not_gt hlt
      have hsub : N ≤ i - P := by omega
      have hiP : i - P + P = i := Nat.sub_add_cancel (le_trans (Nat.le_add_left P N) hle)
      have h1 : i - P + 1 + P = i + 1 := by omega
      have hA := hper (i - P) hsub
      have hB := hper (i - P + 1) (le_trans hsub (Nat.le_succ _))
      have hsum : b n k i + b n k (i + 1) = b n k (i - P) + b n k (i - P + 1) := by
        calc
          b n k i + b n k (i + 1)
              = b n k (i - P + P) + b n k (i - P + 1 + P) := by simp only [hiP, h1]
          _ = b n k (i - P) + b n k (i - P + 1) := by rw [hA, hB]
      rw [hsum]
      exact ih (i - P) (by omega)

lemma pred_periodic {n k N P : ℕ} (hP : 0 < P)
    (hper : ∀ i, N ≤ i → b n k (i + P) = b n k i) :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b n k (i + q) + b n k (i + q + 1) ↔
        3 ^ t ∣ b n k i + b n k (i + 1)) := by
  intro t
  refine ⟨N, P, hP, ?_⟩
  intro i hi
  have hA := hper i hi
  have hB := hper (i + 1) (le_trans hi (Nat.le_succ _))
  have hB' : b n k (i + P + 1) = b n k (i + 1) := by
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hB
  rw [hA, hB']

lemma settled_omit (n k : ℕ) (xs : List ℕ) (steps : List (ℕ × ℕ)) (N P t : ℕ)
    (hn : 0 < n) (hk : 0 < k) (hP : 0 < P)
    (hlen : xs.length = steps.length + 2)
    (hlenN : xs.length = N + P + 2)
    (hx0 : xs[0]! = n) (hx1 : xs[1]! = k)
    (hsteps : ∀ i, i < steps.length →
      ¬ 3 ∣ (steps[i]!).2 ∧ 0 < (steps[i]!).2 ∧
        xs[i]! + xs[i + 1]! = 3 ^ (steps[i]!).1 * (steps[i]!).2 ∧
        xs[i + 2]! = (steps[i]!).2)
    (hrep0 : xs[N + P]! = xs[N]!)
    (hrep1 : xs[N + P + 1]! = xs[N + 1]!)
    (hsmall : ∀ i, i < N + P → xs[i]! + xs[i + 1]! < 3 ^ t) :
    ∃ t' : ℕ, ∀ i, ¬ 3 ^ t' ∣ b n k i + b n k (i + 1) := by
  have hvals := unfold_vals n k xs steps hlen hx0 hx1 hsteps
  have h0 : b n k (N + P) = b n k N := by
    have hA : N + P < xs.length := by omega
    have hB : N < xs.length := by omega
    rw [hvals (N + P) hA, hvals N hB, hrep0]
  have h1eq : b n k (N + P + 1) = b n k (N + 1) := by
    have hA : N + P + 1 < xs.length := by omega
    have hB : N + 1 < xs.length := by omega
    rw [hvals (N + P + 1) hA, hvals (N + 1) hB, hrep1]
  have hper := periodic_of_pair h0 h1eq
  refine ⟨t, omit_of_cycle hn hk hP hper ?_⟩
  intro i hi
  have hi0 : i < xs.length := by omega
  have hi1 : i + 1 < xs.length := by omega
  rw [hvals i hi0, hvals (i + 1) hi1]
  exact hsmall i hi

lemma settled_period (n k : ℕ) (xs : List ℕ) (steps : List (ℕ × ℕ)) (N P : ℕ)
    (hP : 0 < P)
    (hlen : xs.length = steps.length + 2)
    (hlenN : xs.length = N + P + 2)
    (hx0 : xs[0]! = n) (hx1 : xs[1]! = k)
    (hsteps : ∀ i, i < steps.length →
      ¬ 3 ∣ (steps[i]!).2 ∧ 0 < (steps[i]!).2 ∧
        xs[i]! + xs[i + 1]! = 3 ^ (steps[i]!).1 * (steps[i]!).2 ∧
        xs[i + 2]! = (steps[i]!).2)
    (hrep0 : xs[N + P]! = xs[N]!)
    (hrep1 : xs[N + P + 1]! = xs[N + 1]!) :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b n k (i + q) + b n k (i + q + 1) ↔
        3 ^ t ∣ b n k i + b n k (i + 1)) := by
  have hvals := unfold_vals n k xs steps hlen hx0 hx1 hsteps
  have h0 : b n k (N + P) = b n k N := by
    have hA : N + P < xs.length := by omega
    have hB : N < xs.length := by omega
    rw [hvals (N + P) hA, hvals N hB, hrep0]
  have h1eq : b n k (N + P + 1) = b n k (N + 1) := by
    have hA : N + P + 1 < xs.length := by omega
    have hB : N + 1 < xs.length := by omega
    rw [hvals (N + P + 1) hA, hvals (N + 1) hB, hrep1]
  exact pred_periodic hP (periodic_of_pair h0 h1eq)

lemma period_1_1 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 1 1 (i + q) + b 1 1 (i + q + 1) ↔
        3 ^ t ∣ b 1 1 i + b 1 1 (i + 1)) :=
  settled_period 1 1 [1, 1, 2, 1, 1] [(0, 2), (1, 1), (1, 1)] 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_1_2 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 1 2 (i + q) + b 1 2 (i + q + 1) ↔
        3 ^ t ∣ b 1 2 i + b 1 2 (i + 1)) :=
  settled_period 1 2 [1, 2, 1, 1, 2] [(1, 1), (1, 1), (0, 2)] 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_1_3 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 1 3 (i + q) + b 1 3 (i + q + 1) ↔
        3 ^ t ∣ b 1 3 i + b 1 3 (i + 1)) :=
  settled_period 1 3 [1, 3, 4, 7, 11, 2, 13, 5, 2, 7, 1, 8, 1, 1, 2, 1, 1] [(0, 4), (0, 7), (0, 11), (2, 2), (0, 13), (1, 5), (2, 2), (0, 7), (2, 1), (0, 8), (2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 12 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_1_4 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 1 4 (i + q) + b 1 4 (i + q + 1) ↔
        3 ^ t ∣ b 1 4 i + b 1 4 (i + 1)) :=
  settled_period 1 4 [1, 4, 5, 1, 2, 1, 1, 2] [(0, 5), (2, 1), (1, 2), (1, 1), (1, 1), (0, 2)] 3 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_1_5 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 1 5 (i + q) + b 1 5 (i + q + 1) ↔
        3 ^ t ∣ b 1 5 i + b 1 5 (i + 1)) :=
  settled_period 1 5 [1, 5, 2, 7, 1, 8, 1, 1, 2, 1, 1] [(1, 2), (0, 7), (2, 1), (0, 8), (2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 6 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_1_6 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 1 6 (i + q) + b 1 6 (i + q + 1) ↔
        3 ^ t ∣ b 1 6 i + b 1 6 (i + 1)) :=
  settled_period 1 6 [1, 6, 7, 13, 20, 11, 31, 14, 5, 19, 8, 1, 1, 2, 1, 1] [(0, 7), (0, 13), (0, 20), (1, 11), (0, 31), (1, 14), (2, 5), (0, 19), (1, 8), (3, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 11 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_1_7 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 1 7 (i + q) + b 1 7 (i + q + 1) ↔
        3 ^ t ∣ b 1 7 i + b 1 7 (i + 1)) :=
  settled_period 1 7 [1, 7, 8, 5, 13, 2, 5, 7, 4, 11, 5, 16, 7, 23, 10, 11, 7, 2, 1, 1, 2, 1] [(0, 8), (1, 5), (0, 13), (2, 2), (1, 5), (0, 7), (1, 4), (0, 11), (1, 5), (0, 16), (1, 7), (0, 23), (1, 10), (1, 11), (1, 7), (2, 2), (2, 1), (1, 1), (0, 2), (1, 1)] 17 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_1_8 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 1 8 (i + q) + b 1 8 (i + q + 1) ↔
        3 ^ t ∣ b 1 8 i + b 1 8 (i + 1)) :=
  settled_period 1 8 [1, 8, 1, 1, 2, 1, 1] [(2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_2_1 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 2 1 (i + q) + b 2 1 (i + q + 1) ↔
        3 ^ t ∣ b 2 1 i + b 2 1 (i + 1)) :=
  settled_period 2 1 [2, 1, 1, 2, 1] [(1, 1), (0, 2), (1, 1)] 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_2_2 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 2 2 (i + q) + b 2 2 (i + q + 1) ↔
        3 ^ t ∣ b 2 2 i + b 2 2 (i + 1)) :=
  settled_period 2 2 [2, 2, 4, 2, 2] [(0, 4), (1, 2), (1, 2)] 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_2_3 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 2 3 (i + q) + b 2 3 (i + q + 1) ↔
        3 ^ t ∣ b 2 3 i + b 2 3 (i + 1)) :=
  settled_period 2 3 [2, 3, 5, 8, 13, 7, 20, 1, 7, 8, 5, 13, 2, 5, 7, 4, 11, 5, 16, 7, 23, 10, 11, 7, 2, 1, 1, 2, 1] [(0, 5), (0, 8), (0, 13), (1, 7), (0, 20), (3, 1), (1, 7), (0, 8), (1, 5), (0, 13), (2, 2), (1, 5), (0, 7), (1, 4), (0, 11), (1, 5), (0, 16), (1, 7), (0, 23), (1, 10), (1, 11), (1, 7), (2, 2), (2, 1), (1, 1), (0, 2), (1, 1)] 24 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_2_4 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 2 4 (i + q) + b 2 4 (i + q + 1) ↔
        3 ^ t ∣ b 2 4 i + b 2 4 (i + 1)) :=
  settled_period 2 4 [2, 4, 2, 2, 4] [(1, 2), (1, 2), (0, 4)] 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_2_5 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 2 5 (i + q) + b 2 5 (i + q + 1) ↔
        3 ^ t ∣ b 2 5 i + b 2 5 (i + 1)) :=
  settled_period 2 5 [2, 5, 7, 4, 11, 5, 16, 7, 23, 10, 11, 7, 2, 1, 1, 2, 1] [(0, 7), (1, 4), (0, 11), (1, 5), (0, 16), (1, 7), (0, 23), (1, 10), (1, 11), (1, 7), (2, 2), (2, 1), (1, 1), (0, 2), (1, 1)] 12 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_2_6 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 2 6 (i + q) + b 2 6 (i + q + 1) ↔
        3 ^ t ∣ b 2 6 i + b 2 6 (i + 1)) :=
  settled_period 2 6 [2, 6, 8, 14, 22, 4, 26, 10, 4, 14, 2, 16, 2, 2, 4, 2, 2] [(0, 8), (0, 14), (0, 22), (2, 4), (0, 26), (1, 10), (2, 4), (0, 14), (2, 2), (0, 16), (2, 2), (2, 2), (0, 4), (1, 2), (1, 2)] 12 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_2_7 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 2 7 (i + q) + b 2 7 (i + q + 1) ↔
        3 ^ t ∣ b 2 7 i + b 2 7 (i + 1)) :=
  settled_period 2 7 [2, 7, 1, 8, 1, 1, 2, 1, 1] [(2, 1), (0, 8), (2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 4 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_2_8 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 2 8 (i + q) + b 2 8 (i + q + 1) ↔
        3 ^ t ∣ b 2 8 i + b 2 8 (i + 1)) :=
  settled_period 2 8 [2, 8, 10, 2, 4, 2, 2, 4] [(0, 10), (2, 2), (1, 4), (1, 2), (1, 2), (0, 4)] 3 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_3_1 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 3 1 (i + q) + b 3 1 (i + q + 1) ↔
        3 ^ t ∣ b 3 1 i + b 3 1 (i + 1)) :=
  settled_period 3 1 [3, 1, 4, 5, 1, 2, 1, 1, 2] [(0, 4), (0, 5), (2, 1), (1, 2), (1, 1), (1, 1), (0, 2)] 4 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_3_2 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 3 2 (i + q) + b 3 2 (i + q + 1) ↔
        3 ^ t ∣ b 3 2 i + b 3 2 (i + 1)) :=
  settled_period 3 2 [3, 2, 5, 7, 4, 11, 5, 16, 7, 23, 10, 11, 7, 2, 1, 1, 2, 1] [(0, 5), (0, 7), (1, 4), (0, 11), (1, 5), (0, 16), (1, 7), (0, 23), (1, 10), (1, 11), (1, 7), (2, 2), (2, 1), (1, 1), (0, 2), (1, 1)] 13 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_3_3 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 3 3 (i + q) + b 3 3 (i + q + 1) ↔
        3 ^ t ∣ b 3 3 i + b 3 3 (i + 1)) :=
  settled_period 3 3 [3, 3, 2, 5, 7, 4, 11, 5, 16, 7, 23, 10, 11, 7, 2, 1, 1, 2, 1] [(1, 2), (0, 5), (0, 7), (1, 4), (0, 11), (1, 5), (0, 16), (1, 7), (0, 23), (1, 10), (1, 11), (1, 7), (2, 2), (2, 1), (1, 1), (0, 2), (1, 1)] 14 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_3_4 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 3 4 (i + q) + b 3 4 (i + q + 1) ↔
        3 ^ t ∣ b 3 4 i + b 3 4 (i + 1)) :=
  settled_period 3 4 [3, 4, 7, 11, 2, 13, 5, 2, 7, 1, 8, 1, 1, 2, 1, 1] [(0, 7), (0, 11), (2, 2), (0, 13), (1, 5), (2, 2), (0, 7), (2, 1), (0, 8), (2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 11 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_3_5 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 3 5 (i + q) + b 3 5 (i + q + 1) ↔
        3 ^ t ∣ b 3 5 i + b 3 5 (i + 1)) :=
  settled_period 3 5 [3, 5, 8, 13, 7, 20, 1, 7, 8, 5, 13, 2, 5, 7, 4, 11, 5, 16, 7, 23, 10, 11, 7, 2, 1, 1, 2, 1] [(0, 8), (0, 13), (1, 7), (0, 20), (3, 1), (1, 7), (0, 8), (1, 5), (0, 13), (2, 2), (1, 5), (0, 7), (1, 4), (0, 11), (1, 5), (0, 16), (1, 7), (0, 23), (1, 10), (1, 11), (1, 7), (2, 2), (2, 1), (1, 1), (0, 2), (1, 1)] 23 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_3_6 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 3 6 (i + q) + b 3 6 (i + q + 1) ↔
        3 ^ t ∣ b 3 6 i + b 3 6 (i + 1)) :=
  settled_period 3 6 [3, 6, 1, 7, 8, 5, 13, 2, 5, 7, 4, 11, 5, 16, 7, 23, 10, 11, 7, 2, 1, 1, 2, 1] [(2, 1), (0, 7), (0, 8), (1, 5), (0, 13), (2, 2), (1, 5), (0, 7), (1, 4), (0, 11), (1, 5), (0, 16), (1, 7), (0, 23), (1, 10), (1, 11), (1, 7), (2, 2), (2, 1), (1, 1), (0, 2), (1, 1)] 19 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_3_7 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 3 7 (i + q) + b 3 7 (i + q + 1) ↔
        3 ^ t ∣ b 3 7 i + b 3 7 (i + 1)) :=
  settled_period 3 7 [3, 7, 10, 17, 1, 2, 1, 1, 2] [(0, 10), (0, 17), (3, 1), (2, 2), (1, 1), (1, 1), (0, 2)] 4 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_3_8 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 3 8 (i + q) + b 3 8 (i + q + 1) ↔
        3 ^ t ∣ b 3 8 i + b 3 8 (i + 1)) :=
  settled_period 3 8 [3, 8, 11, 19, 10, 29, 13, 14, 1, 5, 2, 7, 1, 8, 1, 1, 2, 1, 1] [(0, 11), (0, 19), (1, 10), (0, 29), (1, 13), (1, 14), (3, 1), (1, 5), (1, 2), (0, 7), (2, 1), (0, 8), (2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 14 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_4_1 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 4 1 (i + q) + b 4 1 (i + q + 1) ↔
        3 ^ t ∣ b 4 1 i + b 4 1 (i + 1)) :=
  settled_period 4 1 [4, 1, 5, 2, 7, 1, 8, 1, 1, 2, 1, 1] [(0, 5), (1, 2), (0, 7), (2, 1), (0, 8), (2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 7 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_4_2 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 4 2 (i + q) + b 4 2 (i + q + 1) ↔
        3 ^ t ∣ b 4 2 i + b 4 2 (i + 1)) :=
  settled_period 4 2 [4, 2, 2, 4, 2] [(1, 2), (0, 4), (1, 2)] 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_4_3 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 4 3 (i + q) + b 4 3 (i + q + 1) ↔
        3 ^ t ∣ b 4 3 i + b 4 3 (i + 1)) :=
  settled_period 4 3 [4, 3, 7, 10, 17, 1, 2, 1, 1, 2] [(0, 7), (0, 10), (0, 17), (3, 1), (2, 2), (1, 1), (1, 1), (0, 2)] 5 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_4_4 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 4 4 (i + q) + b 4 4 (i + q + 1) ↔
        3 ^ t ∣ b 4 4 i + b 4 4 (i + 1)) :=
  settled_period 4 4 [4, 4, 8, 4, 4] [(0, 8), (1, 4), (1, 4)] 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_4_5 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 4 5 (i + q) + b 4 5 (i + q + 1) ↔
        3 ^ t ∣ b 4 5 i + b 4 5 (i + 1)) :=
  settled_period 4 5 [4, 5, 1, 2, 1, 1, 2] [(2, 1), (1, 2), (1, 1), (1, 1), (0, 2)] 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_4_6 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 4 6 (i + q) + b 4 6 (i + q + 1) ↔
        3 ^ t ∣ b 4 6 i + b 4 6 (i + 1)) :=
  settled_period 4 6 [4, 6, 10, 16, 26, 14, 40, 2, 14, 16, 10, 26, 4, 10, 14, 8, 22, 10, 32, 14, 46, 20, 22, 14, 4, 2, 2, 4, 2] [(0, 10), (0, 16), (0, 26), (1, 14), (0, 40), (3, 2), (1, 14), (0, 16), (1, 10), (0, 26), (2, 4), (1, 10), (0, 14), (1, 8), (0, 22), (1, 10), (0, 32), (1, 14), (0, 46), (1, 20), (1, 22), (1, 14), (2, 4), (2, 2), (1, 2), (0, 4), (1, 2)] 24 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_4_7 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 4 7 (i + q) + b 4 7 (i + q + 1) ↔
        3 ^ t ∣ b 4 7 i + b 4 7 (i + 1)) :=
  settled_period 4 7 [4, 7, 11, 2, 13, 5, 2, 7, 1, 8, 1, 1, 2, 1, 1] [(0, 11), (2, 2), (0, 13), (1, 5), (2, 2), (0, 7), (2, 1), (0, 8), (2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 10 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_4_8 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 4 8 (i + q) + b 4 8 (i + q + 1) ↔
        3 ^ t ∣ b 4 8 i + b 4 8 (i + 1)) :=
  settled_period 4 8 [4, 8, 4, 4, 8] [(1, 4), (1, 4), (0, 8)] 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_5_1 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 5 1 (i + q) + b 5 1 (i + q + 1) ↔
        3 ^ t ∣ b 5 1 i + b 5 1 (i + 1)) :=
  settled_period 5 1 [5, 1, 2, 1, 1, 2] [(1, 2), (1, 1), (1, 1), (0, 2)] 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_5_2 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 5 2 (i + q) + b 5 2 (i + q + 1) ↔
        3 ^ t ∣ b 5 2 i + b 5 2 (i + 1)) :=
  settled_period 5 2 [5, 2, 7, 1, 8, 1, 1, 2, 1, 1] [(0, 7), (2, 1), (0, 8), (2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 5 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_5_3 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 5 3 (i + q) + b 5 3 (i + q + 1) ↔
        3 ^ t ∣ b 5 3 i + b 5 3 (i + 1)) :=
  settled_period 5 3 [5, 3, 8, 11, 19, 10, 29, 13, 14, 1, 5, 2, 7, 1, 8, 1, 1, 2, 1, 1] [(0, 8), (0, 11), (0, 19), (1, 10), (0, 29), (1, 13), (1, 14), (3, 1), (1, 5), (1, 2), (0, 7), (2, 1), (0, 8), (2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 15 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_5_4 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 5 4 (i + q) + b 5 4 (i + q + 1) ↔
        3 ^ t ∣ b 5 4 i + b 5 4 (i + 1)) :=
  settled_period 5 4 [5, 4, 1, 5, 2, 7, 1, 8, 1, 1, 2, 1, 1] [(2, 1), (0, 5), (1, 2), (0, 7), (2, 1), (0, 8), (2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 8 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_5_5 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 5 5 (i + q) + b 5 5 (i + q + 1) ↔
        3 ^ t ∣ b 5 5 i + b 5 5 (i + 1)) :=
  settled_period 5 5 [5, 5, 10, 5, 5] [(0, 10), (1, 5), (1, 5)] 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_5_6 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 5 6 (i + q) + b 5 6 (i + q + 1) ↔
        3 ^ t ∣ b 5 6 i + b 5 6 (i + 1)) :=
  settled_period 5 6 [5, 6, 11, 17, 28, 5, 11, 16, 1, 17, 2, 19, 7, 26, 11, 37, 16, 53, 23, 76, 11, 29, 40, 23, 7, 10, 17, 1, 2, 1, 1, 2] [(0, 11), (0, 17), (0, 28), (2, 5), (1, 11), (0, 16), (3, 1), (0, 17), (2, 2), (0, 19), (1, 7), (0, 26), (1, 11), (0, 37), (1, 16), (0, 53), (1, 23), (0, 76), (2, 11), (1, 29), (0, 40), (1, 23), (2, 7), (1, 10), (0, 17), (3, 1), (2, 2), (1, 1), (1, 1), (0, 2)] 27 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_5_7 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 5 7 (i + q) + b 5 7 (i + q + 1) ↔
        3 ^ t ∣ b 5 7 i + b 5 7 (i + 1)) :=
  settled_period 5 7 [5, 7, 4, 11, 5, 16, 7, 23, 10, 11, 7, 2, 1, 1, 2, 1] [(1, 4), (0, 11), (1, 5), (0, 16), (1, 7), (0, 23), (1, 10), (1, 11), (1, 7), (2, 2), (2, 1), (1, 1), (0, 2), (1, 1)] 11 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_5_8 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 5 8 (i + q) + b 5 8 (i + q + 1) ↔
        3 ^ t ∣ b 5 8 i + b 5 8 (i + 1)) :=
  settled_period 5 8 [5, 8, 13, 7, 20, 1, 7, 8, 5, 13, 2, 5, 7, 4, 11, 5, 16, 7, 23, 10, 11, 7, 2, 1, 1, 2, 1] [(0, 13), (1, 7), (0, 20), (3, 1), (1, 7), (0, 8), (1, 5), (0, 13), (2, 2), (1, 5), (0, 7), (1, 4), (0, 11), (1, 5), (0, 16), (1, 7), (0, 23), (1, 10), (1, 11), (1, 7), (2, 2), (2, 1), (1, 1), (0, 2), (1, 1)] 22 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_6_1 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 6 1 (i + q) + b 6 1 (i + q + 1) ↔
        3 ^ t ∣ b 6 1 i + b 6 1 (i + 1)) :=
  settled_period 6 1 [6, 1, 7, 8, 5, 13, 2, 5, 7, 4, 11, 5, 16, 7, 23, 10, 11, 7, 2, 1, 1, 2, 1] [(0, 7), (0, 8), (1, 5), (0, 13), (2, 2), (1, 5), (0, 7), (1, 4), (0, 11), (1, 5), (0, 16), (1, 7), (0, 23), (1, 10), (1, 11), (1, 7), (2, 2), (2, 1), (1, 1), (0, 2), (1, 1)] 18 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_6_2 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 6 2 (i + q) + b 6 2 (i + q + 1) ↔
        3 ^ t ∣ b 6 2 i + b 6 2 (i + 1)) :=
  settled_period 6 2 [6, 2, 8, 10, 2, 4, 2, 2, 4] [(0, 8), (0, 10), (2, 2), (1, 4), (1, 2), (1, 2), (0, 4)] 4 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_6_3 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 6 3 (i + q) + b 6 3 (i + q + 1) ↔
        3 ^ t ∣ b 6 3 i + b 6 3 (i + 1)) :=
  settled_period 6 3 [6, 3, 1, 4, 5, 1, 2, 1, 1, 2] [(2, 1), (0, 4), (0, 5), (2, 1), (1, 2), (1, 1), (1, 1), (0, 2)] 5 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_6_4 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 6 4 (i + q) + b 6 4 (i + q + 1) ↔
        3 ^ t ∣ b 6 4 i + b 6 4 (i + 1)) :=
  settled_period 6 4 [6, 4, 10, 14, 8, 22, 10, 32, 14, 46, 20, 22, 14, 4, 2, 2, 4, 2] [(0, 10), (0, 14), (1, 8), (0, 22), (1, 10), (0, 32), (1, 14), (0, 46), (1, 20), (1, 22), (1, 14), (2, 4), (2, 2), (1, 2), (0, 4), (1, 2)] 13 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_6_5 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 6 5 (i + q) + b 6 5 (i + q + 1) ↔
        3 ^ t ∣ b 6 5 i + b 6 5 (i + 1)) :=
  settled_period 6 5 [6, 5, 11, 16, 1, 17, 2, 19, 7, 26, 11, 37, 16, 53, 23, 76, 11, 29, 40, 23, 7, 10, 17, 1, 2, 1, 1, 2] [(0, 11), (0, 16), (3, 1), (0, 17), (2, 2), (0, 19), (1, 7), (0, 26), (1, 11), (0, 37), (1, 16), (0, 53), (1, 23), (0, 76), (2, 11), (1, 29), (0, 40), (1, 23), (2, 7), (1, 10), (0, 17), (3, 1), (2, 2), (1, 1), (1, 1), (0, 2)] 23 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_6_6 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 6 6 (i + q) + b 6 6 (i + q + 1) ↔
        3 ^ t ∣ b 6 6 i + b 6 6 (i + 1)) :=
  settled_period 6 6 [6, 6, 4, 10, 14, 8, 22, 10, 32, 14, 46, 20, 22, 14, 4, 2, 2, 4, 2] [(1, 4), (0, 10), (0, 14), (1, 8), (0, 22), (1, 10), (0, 32), (1, 14), (0, 46), (1, 20), (1, 22), (1, 14), (2, 4), (2, 2), (1, 2), (0, 4), (1, 2)] 14 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_6_7 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 6 7 (i + q) + b 6 7 (i + q + 1) ↔
        3 ^ t ∣ b 6 7 i + b 6 7 (i + 1)) :=
  settled_period 6 7 [6, 7, 13, 20, 11, 31, 14, 5, 19, 8, 1, 1, 2, 1, 1] [(0, 13), (0, 20), (1, 11), (0, 31), (1, 14), (2, 5), (0, 19), (1, 8), (3, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 10 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_6_8 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 6 8 (i + q) + b 6 8 (i + q + 1) ↔
        3 ^ t ∣ b 6 8 i + b 6 8 (i + 1)) :=
  settled_period 6 8 [6, 8, 14, 22, 4, 26, 10, 4, 14, 2, 16, 2, 2, 4, 2, 2] [(0, 14), (0, 22), (2, 4), (0, 26), (1, 10), (2, 4), (0, 14), (2, 2), (0, 16), (2, 2), (2, 2), (0, 4), (1, 2), (1, 2)] 11 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_7_1 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 7 1 (i + q) + b 7 1 (i + q + 1) ↔
        3 ^ t ∣ b 7 1 i + b 7 1 (i + 1)) :=
  settled_period 7 1 [7, 1, 8, 1, 1, 2, 1, 1] [(0, 8), (2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 3 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_7_2 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 7 2 (i + q) + b 7 2 (i + q + 1) ↔
        3 ^ t ∣ b 7 2 i + b 7 2 (i + 1)) :=
  settled_period 7 2 [7, 2, 1, 1, 2, 1] [(2, 1), (1, 1), (0, 2), (1, 1)] 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_7_3 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 7 3 (i + q) + b 7 3 (i + q + 1) ↔
        3 ^ t ∣ b 7 3 i + b 7 3 (i + 1)) :=
  settled_period 7 3 [7, 3, 10, 13, 23, 4, 1, 5, 2, 7, 1, 8, 1, 1, 2, 1, 1] [(0, 10), (0, 13), (0, 23), (2, 4), (3, 1), (0, 5), (1, 2), (0, 7), (2, 1), (0, 8), (2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 12 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_7_4 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 7 4 (i + q) + b 7 4 (i + q + 1) ↔
        3 ^ t ∣ b 7 4 i + b 7 4 (i + 1)) :=
  settled_period 7 4 [7, 4, 11, 5, 16, 7, 23, 10, 11, 7, 2, 1, 1, 2, 1] [(0, 11), (1, 5), (0, 16), (1, 7), (0, 23), (1, 10), (1, 11), (1, 7), (2, 2), (2, 1), (1, 1), (0, 2), (1, 1)] 10 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_7_5 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 7 5 (i + q) + b 7 5 (i + q + 1) ↔
        3 ^ t ∣ b 7 5 i + b 7 5 (i + 1)) :=
  settled_period 7 5 [7, 5, 4, 1, 5, 2, 7, 1, 8, 1, 1, 2, 1, 1] [(1, 4), (2, 1), (0, 5), (1, 2), (0, 7), (2, 1), (0, 8), (2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 9 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_7_6 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 7 6 (i + q) + b 7 6 (i + q + 1) ↔
        3 ^ t ∣ b 7 6 i + b 7 6 (i + 1)) :=
  settled_period 7 6 [7, 6, 13, 19, 32, 17, 49, 22, 71, 31, 34, 65, 11, 76, 29, 35, 64, 11, 25, 4, 29, 11, 40, 17, 19, 4, 23, 1, 8, 1, 1, 2, 1, 1] [(0, 13), (0, 19), (0, 32), (1, 17), (0, 49), (1, 22), (0, 71), (1, 31), (1, 34), (0, 65), (2, 11), (0, 76), (1, 29), (1, 35), (0, 64), (2, 11), (1, 25), (2, 4), (0, 29), (1, 11), (0, 40), (1, 17), (1, 19), (2, 4), (0, 23), (3, 1), (1, 8), (2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 29 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_7_7 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 7 7 (i + q) + b 7 7 (i + q + 1) ↔
        3 ^ t ∣ b 7 7 i + b 7 7 (i + 1)) :=
  settled_period 7 7 [7, 7, 14, 7, 7] [(0, 14), (1, 7), (1, 7)] 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_7_8 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 7 8 (i + q) + b 7 8 (i + q + 1) ↔
        3 ^ t ∣ b 7 8 i + b 7 8 (i + 1)) :=
  settled_period 7 8 [7, 8, 5, 13, 2, 5, 7, 4, 11, 5, 16, 7, 23, 10, 11, 7, 2, 1, 1, 2, 1] [(1, 5), (0, 13), (2, 2), (1, 5), (0, 7), (1, 4), (0, 11), (1, 5), (0, 16), (1, 7), (0, 23), (1, 10), (1, 11), (1, 7), (2, 2), (2, 1), (1, 1), (0, 2), (1, 1)] 16 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_8_1 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 8 1 (i + q) + b 8 1 (i + q + 1) ↔
        3 ^ t ∣ b 8 1 i + b 8 1 (i + 1)) :=
  settled_period 8 1 [8, 1, 1, 2, 1, 1] [(2, 1), (0, 2), (1, 1), (1, 1)] 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_8_2 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 8 2 (i + q) + b 8 2 (i + q + 1) ↔
        3 ^ t ∣ b 8 2 i + b 8 2 (i + 1)) :=
  settled_period 8 2 [8, 2, 10, 4, 14, 2, 16, 2, 2, 4, 2, 2] [(0, 10), (1, 4), (0, 14), (2, 2), (0, 16), (2, 2), (2, 2), (0, 4), (1, 2), (1, 2)] 7 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_8_3 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 8 3 (i + q) + b 8 3 (i + q + 1) ↔
        3 ^ t ∣ b 8 3 i + b 8 3 (i + 1)) :=
  settled_period 8 3 [8, 3, 11, 14, 25, 13, 38, 17, 55, 8, 7, 5, 4, 1, 5, 2, 7, 1, 8, 1, 1, 2, 1, 1] [(0, 11), (0, 14), (0, 25), (1, 13), (0, 38), (1, 17), (0, 55), (2, 8), (2, 7), (1, 5), (1, 4), (2, 1), (0, 5), (1, 2), (0, 7), (2, 1), (0, 8), (2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 19 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_8_4 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 8 4 (i + q) + b 8 4 (i + q + 1) ↔
        3 ^ t ∣ b 8 4 i + b 8 4 (i + 1)) :=
  settled_period 8 4 [8, 4, 4, 8, 4] [(1, 4), (0, 8), (1, 4)] 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_8_5 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 8 5 (i + q) + b 8 5 (i + q + 1) ↔
        3 ^ t ∣ b 8 5 i + b 8 5 (i + 1)) :=
  settled_period 8 5 [8, 5, 13, 2, 5, 7, 4, 11, 5, 16, 7, 23, 10, 11, 7, 2, 1, 1, 2, 1] [(0, 13), (2, 2), (1, 5), (0, 7), (1, 4), (0, 11), (1, 5), (0, 16), (1, 7), (0, 23), (1, 10), (1, 11), (1, 7), (2, 2), (2, 1), (1, 1), (0, 2), (1, 1)] 15 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_8_6 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 8 6 (i + q) + b 8 6 (i + q + 1) ↔
        3 ^ t ∣ b 8 6 i + b 8 6 (i + 1)) :=
  settled_period 8 6 [8, 6, 14, 20, 34, 2, 4, 2, 2, 4] [(0, 14), (0, 20), (0, 34), (3, 2), (2, 4), (1, 2), (1, 2), (0, 4)] 5 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_8_7 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 8 7 (i + q) + b 8 7 (i + q + 1) ↔
        3 ^ t ∣ b 8 7 i + b 8 7 (i + 1)) :=
  settled_period 8 7 [8, 7, 5, 4, 1, 5, 2, 7, 1, 8, 1, 1, 2, 1, 1] [(1, 5), (1, 4), (2, 1), (0, 5), (1, 2), (0, 7), (2, 1), (0, 8), (2, 1), (2, 1), (0, 2), (1, 1), (1, 1)] 10 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma period_8_8 :
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b 8 8 (i + q) + b 8 8 (i + q + 1) ↔
        3 ^ t ∣ b 8 8 i + b 8 8 (i + 1)) :=
  settled_period 8 8 [8, 8, 16, 8, 8] [(0, 16), (1, 8), (1, 8)] 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma box_period : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → n ≤ 8 → k ≤ 8 →
    ∀ t, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
      (3 ^ t ∣ b n k (i + q) + b n k (i + q + 1) ↔
        3 ^ t ∣ b n k i + b n k (i + 1)) := by
  intro n k hn hk hn8 hk8
  interval_cases n
  all_goals interval_cases k
  · exact period_1_1
  · exact period_1_2
  · exact period_1_3
  · exact period_1_4
  · exact period_1_5
  · exact period_1_6
  · exact period_1_7
  · exact period_1_8
  · exact period_2_1
  · exact period_2_2
  · exact period_2_3
  · exact period_2_4
  · exact period_2_5
  · exact period_2_6
  · exact period_2_7
  · exact period_2_8
  · exact period_3_1
  · exact period_3_2
  · exact period_3_3
  · exact period_3_4
  · exact period_3_5
  · exact period_3_6
  · exact period_3_7
  · exact period_3_8
  · exact period_4_1
  · exact period_4_2
  · exact period_4_3
  · exact period_4_4
  · exact period_4_5
  · exact period_4_6
  · exact period_4_7
  · exact period_4_8
  · exact period_5_1
  · exact period_5_2
  · exact period_5_3
  · exact period_5_4
  · exact period_5_5
  · exact period_5_6
  · exact period_5_7
  · exact period_5_8
  · exact period_6_1
  · exact period_6_2
  · exact period_6_3
  · exact period_6_4
  · exact period_6_5
  · exact period_6_6
  · exact period_6_7
  · exact period_6_8
  · exact period_7_1
  · exact period_7_2
  · exact period_7_3
  · exact period_7_4
  · exact period_7_5
  · exact period_7_6
  · exact period_7_7
  · exact period_7_8
  · exact period_8_1
  · exact period_8_2
  · exact period_8_3
  · exact period_8_4
  · exact period_8_5
  · exact period_8_6
  · exact period_8_7
  · exact period_8_8


def H1 : Prop := ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → 8 < n →
  ∀ t : ℕ, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
    (3 ^ t ∣ b n k (i + q) + b n k (i + q + 1) ↔
      3 ^ t ∣ b n k i + b n k (i + 1))

def H2 : Prop := ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → n ≤ 8 → 8 < k →
  ∀ t : ℕ, ∃ Nq q : ℕ, 0 < q ∧ ∀ i ≥ Nq,
    (3 ^ t ∣ b n k (i + q) + b n k (i + q + 1) ↔
      3 ^ t ∣ b n k i + b n k (i + 1))

theorem main : H1 → H2 → OMA.R_oeis_a370526_R1.H2 := by
  intro hbig_n hbig_k n k hn hk
  by_cases hn8 : n ≤ 8
  · by_cases hk8 : k ≤ 8
    · exact box_period n k hn hk hn8 hk8
    · exact hbig_k n k hn hk hn8 (lt_of_not_ge hk8)
  · exact hbig_n n k hn hk (lt_of_not_ge hn8)

end OMA.R_oeis_a370526_R1_H2_R1
