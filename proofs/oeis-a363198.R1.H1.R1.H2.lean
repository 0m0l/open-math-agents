import OMAReductions.R_oeis_a363198_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27e49af5d5533844ff8ac2ad2115b78a694ce4c8/proofs/oeis-a363198.R1.H1.R1.H2.lean
-- The incumbent proves common divisibility using minFac. Here the entire gcd is invariant.
open OMA.S_oeis_a363198

theorem OMA.solution : OMA.R_oeis_a363198_R1_H1_R1.H2 := by
  classical
  intro f hf n hn ho he
  have q := (hf.2 n hn).1
  have g := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).gcd_mul_right_cancel (f n / 2)
  rw [Nat.div_mul_cancel he] at g
  by_contra h
  have hle : f n ≤ f n / 2 := (hf.2 n hn).2
    ⟨by have := q.1; omega, fun j hj hjn e => h ⟨j, hj, hjn, e⟩, by rw [← g]; exact q.2.2⟩
  have := q.1
  omega
