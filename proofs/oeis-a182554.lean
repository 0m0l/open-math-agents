import OMAStatements.S_oeis_a182554

/-!
# OEIS A182554: nonsquarefree terms are divisible by the square of a Fibonacci-Wieferich prime

AI-assisted (Claude). Credit @timlantin.
Statement credit: @mradon1337.

Proof: a nonsquarefree `k` has a prime `p` with `p^2 ∣ k`. Take `j = k+1` or `j = k-1`,
whichever has `k ∣ fib j`; then `p^2 ∣ fib j`, and `p ∤ j` since `p ∣ k` and `p ∤ 1`.
-/

-- p divides both j and k, hence their difference 1 (Nat.dvd_sub, then omega for the arithmetic).
theorem OMA.solution : type_of% @OMA.S_oeis_a182554.main := by
  rintro k ⟨_, -, h | h⟩ s <;> simp [Nat.squarefree_iff_prime_squarefree] at s <;>
    have ⟨p, q, b⟩ := s <;> have a := dvd_of_mul_left_dvd b <;> rw [← sq] at b <;>
    refine ⟨p, ⟨q, _, fun d => q.not_dvd_one ?_, b.trans h⟩, b⟩
  · convert Nat.dvd_sub d a; omega
  · convert Nat.dvd_sub a d; omega
