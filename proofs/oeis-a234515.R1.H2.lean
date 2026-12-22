import OMAReductions.R_oeis_a234515_R1
import Mathlib

-- Step oeis-a234515.R1.H2: hypothesis H2 of reduction oeis-a234515.R1.
-- Credit: @perturbedmuffin

/-!
Step oeis-a234515.R1.H2: for `S(e) = 1 + p + ... + p ^ e` with `p ≥ 2`, `S(v) ^ u < S(u) ^ v`
whenever `1 ≤ u < v`. `S(k+1) = p S(k) + 1` gives `S(k) S(k+2) < S(k+1) ^ 2` (log-concavity), hence the
consecutive case `S(k+1) ^ k < S(k) ^ (k+1)` by induction, and the general case by chaining.
-/

namespace OMA.A234515H2

/-- Consecutive case `S(k+1)^k < S(k)^(k+1)` from `S(k+1) = p S(k) + 1`, by log-concavity. -/
theorem consec {p : ℕ} (hp : 1 ≤ p) (S : ℕ → ℕ) (h0 : S 0 = 1) (hrec : ∀ k, S (k + 1) = p * S k + 1) :
    ∀ k, 1 ≤ k → S (k + 1) ^ k < S k ^ (k + 1) := by
  have hpos : ∀ k, 0 < S k := by
    intro k
    cases k with
    | zero => rw [h0]; exact Nat.one_pos
    | succ k => rw [hrec]; exact Nat.succ_pos _
  have hlc : ∀ k, S k * S (k + 2) < S (k + 1) ^ 2 := by
    intro k
    rw [hrec (k + 1), hrec k]
    have ha := hpos k
    have hpa : S k ≤ p * S k := Nat.le_mul_of_pos_left _ hp
    nlinarith
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      have := hlc 0
      rw [h0, one_mul] at this
      simpa using this
    · have ih' := ih h
      have h1 : S (k + 2) ^ (k + 1) * S k ^ (k + 1) < S (k + 1) ^ (2 * (k + 1)) := by
        rw [← mul_pow, pow_mul]
        exact Nat.pow_lt_pow_left (by rw [Nat.mul_comm]; exact hlc k) (by omega)
      have h2 : S (k + 2) ^ (k + 1) * S (k + 1) ^ k < S (k + 2) ^ (k + 1) * S k ^ (k + 1) :=
        Nat.mul_lt_mul_of_pos_left ih' (pow_pos (hpos _) _)
      have h3 : S (k + 1) ^ (2 * (k + 1)) = S (k + 1) ^ (k + 2) * S (k + 1) ^ k := by
        rw [← pow_add]
        congr 1
        ring
      have h4 : S (k + 2) ^ (k + 1) * S (k + 1) ^ k < S (k + 1) ^ (k + 2) * S (k + 1) ^ k :=
        lt_of_lt_of_le (lt_trans h2 h1) (le_of_eq h3)
      exact Nat.lt_of_mul_lt_mul_right h4

/-- Chain the consecutive inequalities: `S(v)^u < S(u)^v` for `1 ≤ u < v`. -/
theorem general (S : ℕ → ℕ) (hc : ∀ k, 1 ≤ k → S (k + 1) ^ k < S k ^ (k + 1)) :
    ∀ u v, 1 ≤ u → u < v → S v ^ u < S u ^ v := by
  intro u v hu huv
  induction v with
  | zero => omega
  | succ v ih =>
    rcases Nat.lt_or_ge u v with h | h
    · have ih' := ih h
      have hcv := hc v (by omega)
      apply lt_of_pow_lt_pow_left₀ v (Nat.zero_le _)
      calc (S (v + 1) ^ u) ^ v = (S (v + 1) ^ v) ^ u := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ < (S v ^ (v + 1)) ^ u := Nat.pow_lt_pow_left hcv (by omega)
        _ = (S v ^ u) ^ (v + 1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ < (S u ^ v) ^ (v + 1) := Nat.pow_lt_pow_left ih' (by omega)
        _ = (S u ^ (v + 1)) ^ v := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    · have : u = v := by omega
      subst this
      exact hc u hu

end OMA.A234515H2

theorem OMA.solution : OMA.R_oeis_a234515_R1.H2 := by
  intro p u v hp hu huv
  have h0 : (∑ i ∈ Finset.range (0 + 1), p ^ i) = 1 := by simp
  have hrec : ∀ k, (∑ i ∈ Finset.range (k + 1 + 1), p ^ i) =
      p * (∑ i ∈ Finset.range (k + 1), p ^ i) + 1 := by
    intro k
    rw [Finset.sum_range_succ' (fun i => p ^ i) (k + 1), Finset.mul_sum, pow_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  exact OMA.A234515H2.general (fun k => ∑ i ∈ Finset.range (k + 1), p ^ i)
    (OMA.A234515H2.consec (by omega) (fun k => ∑ i ∈ Finset.range (k + 1), p ^ i) h0 hrec) u v hu huv
