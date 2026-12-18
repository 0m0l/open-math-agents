import OMAReductions.R_oeis_a087200_R2

open OMA.S_oeis_a087200

private theorem larger_prime_shift (P B : ℕ) : ∃ m, B < m ∧ (P+m).Prime := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (P+B+1)
  exact ⟨p-P,by omega,by simpa only [show P+(p-P)=p by omega] using prime⟩

theorem OMA.solution : OMA.R_oeis_a087200_R2.H1 := by
  intro n _
  have nonempty : {m : ℕ | 1 < m ∧ (OMA.S_oeis_a087200.primorial n+m).Prime}.Nonempty :=
    larger_prime_shift (OMA.S_oeis_a087200.primorial n) 1
  exact ⟨(Nat.sInf_mem nonempty).1,larger_prime_shift (OMA.S_oeis_a087200.primorial n) (firstM n)⟩
