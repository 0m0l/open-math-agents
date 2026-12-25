import OMAReductions.R_oeis_a085068_R3_H1_R1
import Mathlib

-- Credit: @pankajarm. A binary prefix test in both directions.

-- The partial numerator can be tested without iterating the orbit.
theorem OMA.solution : OMA.R_oeis_a085068_R3_H1_R1.H1 := by
  intro s b
  let P (k : ℕ) := 4^k*s + ∑ i ∈ Finset.range k, 4^(k-1-i) * 3^i * b i
  have zero : P 0 = s := by simp [P]
  have step (k : ℕ) : P (k+1) = 4 * P k + 3^k * b k := by
    have e : ∑ i ∈ Finset.range k, 4^(k+1-1-i) * 3^i * b i =
        4 * ∑ i ∈ Finset.range k, 4^(k-1-i) * 3^i * b i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have := Finset.mem_range.mp hi
      rw [show k+1-1-i = k-1-i+1 by omega, pow_succ]
      ring
    unfold P
    rw [Finset.sum_range_succ,e,show k+1-1-k = 0 by omega,pow_succ]
    ring
  constructor
  · intro h
    change ∀ k : ℕ, 3^k ∣ P k at h
    choose u hu using h
    refine ⟨u, ?_, ?_⟩
    · simpa [zero] using (hu 0).symm
    · intro n
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 3^n by positivity)
      calc
        _ = 3^(n+1) * u (n+1) := by rw [pow_succ]; ring
        _ = P (n+1) := (hu _).symm
        _ = _ := by rw [step,hu n]; ring
  · rintro ⟨u,h0,h⟩ k
    refine ⟨u k, ?_⟩
    change P k = _
    induction k with
    | zero => simp [zero,h0]
    | succ k ih =>
      rw [step, ih, pow_succ, mul_assoc (3^k) 3, h]
      ring
