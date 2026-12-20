import OMAStatements.S_oeis_a270776
import Mathlib

/-- The set of non-Wieferich primes to base `n` is nonempty: any prime factor `q` of `n`
divides `n ^ (q - 1)`, hence also its remainder modulo `q ^ 2`, which therefore is not `1`.
The ABC hypothesis is not needed. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a270776.main := by
  intro n k ε hn _ _ _ _
  classical
  have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hne : ∃ q, q ∈ {q : ℕ | q.Prime ∧ n ^ (q - 1) % q ^ 2 ≠ 1} := by
    refine ⟨n.minFac, hq, ?_⟩
    intro h
    have h1 : n.minFac ∣ n ^ (n.minFac - 1) :=
      dvd_pow (Nat.minFac_dvd n) (by have := hq.two_le; omega)
    have h2 : n.minFac ∣ n ^ (n.minFac - 1) % n.minFac ^ 2 :=
      (Nat.dvd_mod_iff (dvd_pow_self n.minFac two_ne_zero)).mpr h1
    rw [h] at h2
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  exact ⟨Nat.find hne, Nat.find_spec hne, fun q hq' => Nat.find_min' hne hq'⟩
