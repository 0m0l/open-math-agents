import OMAStatements.S_oeis_a258454

/-!
# A258454: the conjecture "a prime p has φ(p) = 2 φ(p-2) iff p is a Fermat prime" is false

Counterexample: p = 83623937, which is prime and not of the form 2^(2^k) + 1, while
p - 2 = 83623935 = 3 · 5 · 17 · 353 · 929 has φ(p - 2) = 2 · 4 · 16 · 352 · 928 = 41811968 = (p - 1) / 2.
(83623935 is the known sixth solution of 2 φ(m) = m + 1, OEIS A050474.)
It is not a Fermat number: 2^(2^k) = 83623936 = 11 · 7602176 would make the prime 11 divide 2.

Original proof: MattGaiser (git author); this is a shorter version of it.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a258454.main) := fun h => by
  obtain ⟨k, hk⟩ := (h 83623937 (by norm_num)).1 (by
    rw [show 83623937 - 2 = 3 * 5 * 17 * 353 * 929 from rfl]
    simp (disch := norm_num) only [Nat.totient_mul, Nat.totient_prime])
  exact absurd ((by norm_num : Nat.Prime 11).dvd_of_dvd_pow (⟨7602176, by omega⟩ : 11 ∣ 2 ^ 2 ^ k))
    (by decide)
