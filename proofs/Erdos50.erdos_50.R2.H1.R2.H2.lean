import OMAReductions.R_Erdos50_erdos_50_R2_H1_R2

-- Step Erdos50.erdos_50.R2.H1.R2.H2
-- r = the product of the distinct primes of d is squarefree, divides d, and by Euler's product
-- formula φ(r)/r = ∏(p-1)/∏p = φ(d)/d.
open UniqueFactorizationMonoid in

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H1_R2.H2 := by
  intro d hd
  set r := ∏ p ∈ d.primeFactors, p with hr
  have hsq : Squarefree r := by
    have := squarefree_radical (a := d)
    rwa [Nat.radical_eq_prod_primeFactors] at this
  have hr0 : 0 < r := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hrd : r ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
  refine ⟨r, hsq, hr0, hrd, ?_⟩
  have e1 := Nat.totient_mul_prod_primeFactors d
  have e2 := Nat.totient_mul_prod_primeFactors r
  rw [Nat.primeFactors_prod_primeFactors] at e2
  rw [← hr] at e1 e2
  -- e2 : φ r * r = r * Q ; e1 : φ d * r = d * Q
  have e1' : (Nat.totient d : ℝ) * r = d * (∏ p ∈ d.primeFactors, (p - 1) : ℕ) := by exact_mod_cast e1
  have e2' : (Nat.totient r : ℝ) * r = r * (∏ p ∈ d.primeFactors, (p - 1) : ℕ) := by exact_mod_cast e2
  have hrR : (0:ℝ) < r := by exact_mod_cast hr0
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_eq_div_iff hrR.ne' hdR.ne']
  have : (Nat.totient r : ℝ) = (∏ p ∈ d.primeFactors, (p - 1) : ℕ) := by
    have h := e2'; rw [mul_comm (r:ℝ) _] at h; exact mul_right_cancel₀ hrR.ne' h
  rw [this]
  nlinarith [e1']
