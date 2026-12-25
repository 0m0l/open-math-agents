import OMAReductions.R_oeis_a085068_R3
import Mathlib

/-!
# A085068. A bound on repeated binary blocks in the 7 mod 36 progression

Credit: @pankajarm. Source: https://oeis.org/A085068.
This treats the first progression in @bdharris26's #205409, using
the integer ceiling map of @Maticfu, #172151. The original rational
statement was formalized by @Dugongue.

Write x for the integer orbit and u = x+1. Until a multiple of three
appears, 3 u(n+1) = 4 u(n) + b(n) with b(n) either zero or one.
The prefix congruences below encode this recurrence in both directions.

If a length k block of b appears at i and again at j > i, then
3^k divides the positive difference u(j) - u(i). The growth bound gives
3^(j+k) < 4^j (u(0)+1). In particular, if u(0)+1 ≤ 2^d and k ≥ 3d,
the blocks of length k starting at 0,1,...,3k are pairwise distinct.
This uses 81^3 > 2 * 64^3. It rules out every ultimately periodic word.

We check the first 32768 starts by kernel computation. H4 leaves open
whether a binary word satisfying the prefix congruences and this strong
nonrepetition property exists for a larger start.
-/

namespace OMA.R_oeis_a085068_R3_H1_R1

def H1 : Prop :=
  ∀ (s : ℕ) (b : ℕ → ℕ),
    (∀ k : ℕ, 3^k ∣ 4^k*s + ∑ i ∈ Finset.range k, 4^(k-1-i) * 3^i * b i) ↔
    ∃ u : ℕ → ℕ, u 0 = s ∧ ∀ n, 3 * u (n+1) = 4 * u n + b n

def H2 : Prop :=
  ∀ (u b : ℕ → ℕ), (∀ n, 3 * u (n+1) = 4 * u n + b n) →
    ∀ i j k : ℕ, (∀ r < k, b (i+r) = b (j+r)) → 3^k ∣ u j - u i

def H3 : Prop :=
  ∀ (u b : ℕ → ℕ), 0 < u 0 → (∀ n, b n ≤ 1) →
    (∀ n, 3 * u (n+1) = 4 * u n + b n) →
    StrictMono u ∧ ∀ j : ℕ, 3^j * (u j + 1) ≤ 4^j * (u 0 + 1)

def H4 : Prop :=
  ∀ (t : ℕ), 32768 ≤ t → ∀ (b : ℕ → ℕ), (∀ n, b n ≤ 1) →
    (∀ k : ℕ, 3^k ∣ 4^k*(36*t+8) + ∑ i ∈ Finset.range k, 4^(k-1-i) * 3^i * b i) →
    (∀ d k i j : ℕ, 36*t+9 ≤ 2^d → 3*d ≤ k → i < j → j ≤ 3*k →
      ∃ r < k, b (i+r) ≠ b (j+r)) → False

private theorem threshold (d k : ℕ) (hk : 3*d ≤ k) : 64^k * 2^d ≤ 81^k := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := Nat.pow_le_pow_left (show 64^3 * 2 ≤ (81:ℕ)^3 by decide) d
  rw [mul_pow] at h
  rw [pow_add, pow_add 81, pow_mul, pow_mul 81, mul_right_comm]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) e)

theorem distinct_blocks (rep : H2) (grow : H3)
    (u b : ℕ → ℕ) (hu : 0 < u 0) (hb : ∀ n, b n ≤ 1)
    (step : ∀ n, 3 * u (n+1) = 4 * u n + b n)
    (d k i j : ℕ) (hd : u 0 + 1 ≤ 2^d) (hk : 3*d ≤ k)
    (hi : i < j) (hj : j ≤ 3*k) : ∃ r < k, b (i+r) ≠ b (j+r) := by
  by_contra! same
  obtain ⟨mono, bound⟩ := grow u b hu hb step
  have hdiv := rep u b step i j k same
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt (mono hi)) hdiv
  have lt : 3^j * 3^k < 4^j * 2^d := by
    calc
      _ < 3^j * (u j + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ ≤ 4^j * (u 0 + 1) := bound j
      _ ≤ _ := Nat.mul_le_mul_left _ hd
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hj
  have up : 3^(3*k) * 3^k < 4^(3*k) * 2^d := by
    rw [he,pow_add,pow_add 4,mul_right_comm,mul_right_comm (4^j)]
    exact Nat.mul_lt_mul_of_lt_of_le lt (Nat.pow_le_pow_left (by decide) e) (by positivity)
  rw [pow_mul, pow_mul 4, ← mul_pow] at up
  exact (threshold d k hk).not_gt up

private def hits (x : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => x % 3 == 0 || hits ((4*x+2)/3) k

private theorem hits_sound (x k : ℕ) (h : hits x k = true) :
    ∃ j : ℕ, j < k ∧ 3 ∣ (fun z : ℕ => (4*z+2)/3)^[j] x := by
  induction k generalizing x with
  | zero => simp [hits] at h
  | succ k ih =>
    rw [hits, Bool.or_eq_true] at h
    rcases h with hz|hs
    · exact ⟨0, by omega, Nat.dvd_iff_mod_eq_zero.mpr (eq_of_beq hz)⟩
    obtain ⟨j, hj, he⟩ := ih _ hs
    exact ⟨j+1, by omega, by rw [Function.iterate_succ_apply]; exact he⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
private theorem small_table :
    (List.range 32768).all (fun t => hits (36*t+7) 39) = true := by
  decide +kernel

theorem small (t : ℕ) (ht : t < 32768) :
    ∃ j : ℕ, j < 39 ∧ 3 ∣ (fun z : ℕ => (4*z+2)/3)^[j] (36*t+7) :=
  hits_sound _ _ (List.all_eq_true.mp small_table t (List.mem_range.mpr ht))

-- No spurious solutions of the prefix tests: reconstruct the same orbit.
theorem converse (encode : H1) (hit : OMA.R_oeis_a085068_R3.H1) : H4 := by
  intro t _ b hb hprefix _
  obtain ⟨u,hu,rec⟩ := (encode (36*t+8) b).mp hprefix
  let x (n : ℕ) := (fun z : ℕ => (4*z+2)/3)^[n] (36*t+7)
  have shift (n : ℕ) : u n = x n + 1 := by
    induction n with
    | zero => change u 0 = 36*t+7+1; omega
    | succ n ih =>
      have step : x (n+1) = (4*x n+2)/3 := Function.iterate_succ_apply' _ _ _
      have := rec n
      have := hb n
      omega
  obtain ⟨n,hn⟩ := hit t
  change 3 ∣ x n at hn
  have := shift n
  have := hb n
  have := rec n
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085068_R3.H1 := by
  intro encode rep grow finish t
  by_cases ht : t < 32768
  · obtain ⟨j, _, hj⟩ := small t ht
    exact ⟨j,hj⟩
  by_contra! bad
  let x (n : ℕ) := (fun z : ℕ => (4*z+2)/3)^[n] (36*t+7)
  let u (n : ℕ) := x n + 1
  let b (n : ℕ) := 2 - x n % 3
  have init : u 0 = 36*t+8 := rfl
  have nz (n : ℕ) : ¬ 3 ∣ x n := bad n
  have hb (n : ℕ) : b n ≤ 1 := by
    unfold b
    have := nz n
    omega
  have step (n : ℕ) : 3*u (n+1) = 4*u n + b n := by
    have eq : x (n+1) = (4*x n+2)/3 := Function.iterate_succ_apply' _ _ _
    have := nz n
    unfold u b
    omega
  apply finish t (by omega) b hb
  · exact (encode _ _).mpr ⟨u,init,step⟩
  intro d k i j hd
  exact distinct_blocks rep grow u b (by omega) hb step d k i j (by omega)

end OMA.R_oeis_a085068_R3_H1_R1
