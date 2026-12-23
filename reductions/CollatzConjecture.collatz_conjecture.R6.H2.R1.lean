import OMAReductions.R_CollatzConjecture_collatz_conjecture_R6

/-!
# Inverse branches and weighted returns

Combine the odd step with the following halving. The inverse branches at b
are 2b and, only when b is 2 modulo 3, (2b-1)/3. Give them weights 1/2 and
3/2. These weights telescope to at most b/n along a path from n to b.

The first input concerns iterates of a positive operator on residue classes.
The second controls repeated visits along the single orbit starting at b.
A first visit decomposes the weight at any other starting point into the
initial path weight and the return sum. This permits summing whole levels
of the inverse tree even when the target is periodic.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R6_H2_R1

open Finset CollatzConjecture
open scoped Classical

private def branch (b : ℕ) := (2*b-1)/3

private def coeff (b : ℕ) : ℚ := if b % 3 = 2 then 3/2 else 0

private def transfer (f : ℕ → ℚ) (b : ℕ) : ℚ :=
  (1/2) * f (2*b) + coeff b * f (branch b)

private def step (n : ℕ) : ℕ := if n % 2 = 0 then n/2 else (3*n+1)/2

private def weight (n : ℕ) : ℚ := if n % 2 = 0 then 1/2 else 3/2

private def forward (f : ℕ → ℚ) (n : ℕ) : ℚ := weight n * f (step n)

private def atom (b n : ℕ) : ℚ := if n = b then 1 else 0

private def hit (b k n : ℕ) : ℚ := (forward^[k] (atom b)) n

private lemma hit_next (b k n : ℕ) : hit b (k+1) n = weight n * hit b k (step n) := by
  rw [hit, Function.iterate_succ_apply']
  rfl

private lemma hit_split (b k n : ℕ) :
    hit b (k+1) n = (1/2) * hit (2*b) k n + coeff b * hit (branch b) k n := by
  induction k generalizing n with
  | zero =>
    rw [hit_next]
    simp only [hit, Function.iterate_zero_apply, weight, atom, coeff, branch, step]
    split_ifs <;> first | omega | norm_num
  | succ k ih =>
    rw [hit_next, ih, hit_next (2*b), hit_next (branch b)]
    ring

private lemma level (b k X : ℕ) (hb : 0 < b) (hx : 2^k*b < X) :
    ∑ n ∈ Ico 1 X, hit b k n = (transfer^[k] (fun _ => 1)) b := by
  induction k generalizing b with
  | zero =>
    rw [pow_zero, one_mul] at hx
    simp [hit, atom, mem_Ico, hb.ne', hx]
  | succ k ih =>
    rw [pow_succ, mul_assoc] at hx
    simp_rw [hit_split]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ih _ (by omega) hx,
      Function.iterate_succ_apply', transfer]
    by_cases h : b % 3 = 2
    · have hp : 0 < branch b := by unfold branch; omega
      have hl : branch b ≤ 2*b := by unfold branch; omega
      rw [ih _ hp ((Nat.mul_le_mul_left _ hl).trans_lt hx)]
    · simp [coeff, h]

private lemma step_pos (n : ℕ) (hn : 0 < n) : 0 < step n := by
  unfold step
  split <;> omega

private lemma step_path (n : ℕ) : ∃ t : ℕ, collatzStep^[t] n = step n := by
  by_cases he : n % 2 = 0
  · exact ⟨1, by simp [collatzStep, step, Nat.even_iff, he]⟩
  · have h : (3*n+1) % 2 = 0 := by omega
    refine ⟨2, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_one]
    simp [collatzStep, step, Nat.even_iff, he, h]

private lemma slope (n : ℕ) : (n : ℚ) * weight n ≤ step n := by
  unfold weight step
  split
  · have e : 2 * (n/2 : ℕ) = n := by omega
    have h : (2 : ℚ) * ((n/2 : ℕ) : ℚ) = n := by exact_mod_cast e
    linarith
  · have e : 2 * ((3*n+1)/2 : ℕ) = 3*n+1 := by omega
    have h : (2 : ℚ) * (((3*n+1)/2 : ℕ) : ℚ) = 3*n+1 := by exact_mod_cast e
    linarith

private lemma hit_nonneg (b k n : ℕ) : 0 ≤ hit b k n := by
  induction k generalizing n with
  | zero => simp [hit, atom]; split <;> norm_num
  | succ k ih =>
    rw [hit_next]
    exact mul_nonneg (by unfold weight; split <;> norm_num) (ih _)

private lemma hit_zero (b k n : ℕ) (h : ¬ ∃ t : ℕ, collatzStep^[t] n = b) :
    hit b k n = 0 := by
  induction k generalizing n with
  | zero =>
    have hne : n ≠ b := fun e => h ⟨0, e⟩
    simp [hit, atom, hne]
  | succ k ih =>
    rw [hit_next, ih, mul_zero]
    rintro ⟨t, ht⟩
    obtain ⟨s, hs⟩ := step_path n
    exact h ⟨t+s, by rw [Function.iterate_add_apply, hs, ht]⟩

/-- Charge each starting point only for the segment up to its first visit.
The whole remaining sum is then a return sum at b. -/
private lemma charge (b C : ℕ)
    (hc : ∀ K : ℕ, (b : ℚ) * ∑ k ∈ range K, hit b k b ≤ C)
    (K n : ℕ) (hn : 0 < n) :
    (n : ℚ) * ∑ k ∈ range K, hit b k n ≤ C := by
  induction K generalizing n with
  | zero => simp
  | succ K ih =>
    by_cases he : n = b
    · subst n
      exact hc _
    have hz : hit b 0 n = 0 := by simp [hit, atom, he]
    rw [sum_range_succ', hz, add_zero]
    simp_rw [hit_next]
    rw [← mul_sum, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (slope n)
      (sum_nonneg fun k _ => hit_nonneg b k (step n))).trans (ih _ (step_pos n hn))

private lemma mass_bound (b C K X : ℕ) (hb : 0 < b) (hx : 2^K*b < X)
    (hc : ∀ L : ℕ, (b : ℚ) * ∑ k ∈ range L, hit b k b ≤ C) :
    ∑ k ∈ range K, (transfer^[k] (fun _ => 1)) b ≤
      (C : ℚ) * ∑ n ∈ (Ico 1 X).filter
        (fun n => ∃ t : ℕ, collatzStep^[t] n = b), (1 : ℚ) / n := by
  have hlev (k : ℕ) (hk : k ∈ range K) :
      (transfer^[k] (fun _ => 1)) b = ∑ n ∈ Ico 1 X, hit b k n := by
    have hpow : (2:ℕ)^k ≤ 2^K := Nat.pow_le_pow_right (by decide) (mem_range.mp hk).le
    exact (level b k X hb ((Nat.mul_le_mul_right _ hpow).trans_lt hx)).symm
  rw [sum_congr rfl hlev, sum_comm, sum_filter, mul_sum]
  apply sum_le_sum
  intro n hn
  split
  · have hn' : 0 < n := (mem_Ico.mp hn).1
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (Nat.cast_pos.mpr hn'), mul_comm]
    exact charge b C hc K n hn'
  · rename_i h
    simp [hit_zero b _ n h]

private lemma dyadic (K b : ℕ) :
    ∑ n ∈ Ico 1 (2^K*(b+1)), (1 : ℚ) / n ≤ (b : ℚ) + K := by
  induction K with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, add_zero]
    calc
      _ ≤ ∑ _n ∈ Ico 1 (b+1), (1 : ℚ) := by
        apply sum_le_sum
        intro n hn
        exact div_le_self (by norm_num) (by exact_mod_cast (mem_Ico.mp hn).1)
      _ = _ := by simp
  | succ K ih =>
    let Y := 2^K*(b+1)
    have hy : 0 < Y := by unfold Y; positivity
    have ht : ∑ n ∈ Ico Y (Y+Y), (1 : ℚ) / n ≤ 1 := by
      calc
        _ ≤ ∑ _n ∈ Ico Y (Y+Y), (1 : ℚ) / Y := by
          apply sum_le_sum
          intro n hn
          exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hy)
            (by exact_mod_cast (mem_Ico.mp hn).1)
        _ = _ := by
          rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
          have : (Y : ℚ) ≠ 0 := by positivity
          field_simp
    rw [show 2^(K+1)*(b+1) = Y+Y by unfold Y; ring,
      ← sum_Ico_consecutive _ hy (show Y ≤ Y+Y by omega), Nat.cast_succ, ← add_assoc]
    exact add_le_add ih ht

/-- Positive upper Cesàro mean for the iterated inverse-branch weights. -/
def H1 : Prop :=
  let L := fun (f : ℕ → ℚ) (y : ℕ) =>
    (1/2) * f (2*y) + (if y % 3 = 2 then 3/2 else 0) * f ((2*y-1)/3)
  ∀ b : ℕ, 0 < b → ¬ 3 ∣ b → ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, ∃ K : ℕ, N ≤ K ∧
    (K : ℚ) ≤ d * ∑ k ∈ range K, (L^[k] (fun _ => 1)) b

/-- Bounded sum of the slope products over return times at the target. -/
def H2 : Prop :=
  let A := fun (f : ℕ → ℚ) (x : ℕ) =>
    (if x % 2 = 0 then 1/2 else 3/2) * f (if x % 2 = 0 then x/2 else (3*x+1)/2)
  ∀ b : ℕ, 0 < b → ¬ 3 ∣ b → ∃ C : ℕ, 0 < C ∧ ∀ K : ℕ,
    (b : ℚ) * ∑ k ∈ range K, (A^[k] (fun x => if x = b then 1 else 0)) b ≤ C

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R6.H2 := by
  intro h1 h2 b hb h3
  obtain ⟨d, hd, hd'⟩ := h1 b hb h3
  obtain ⟨C, hC, hc⟩ := h2 b hb h3
  refine ⟨2*d*C, by positivity, ?_⟩
  intro N
  obtain ⟨K, hK, hmass⟩ := hd' (N+b)
  let X := 2^K*(b+1)
  have hx : 2^K*b < X := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have hkx : K < X := (Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨X, by omega, ?_⟩
  have hbk : (b : ℚ) ≤ K := by exact_mod_cast (show b ≤ K by omega)
  have hm := mass_bound b C K X hb hx hc
  push_cast
  calc
    _ ≤ (b : ℚ) + K := dyadic K b
    _ ≤ 2 * (K : ℚ) := by linarith
    _ ≤ 2 * ((d : ℚ) * _) := mul_le_mul_of_nonneg_left hmass (by norm_num)
    _ ≤ 2 * ((d : ℚ) * ((C : ℚ) * _)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity)) (by norm_num)
    _ = _ := by ring

end OMA.R_CollatzConjecture_collatz_conjecture_R6_H2_R1
