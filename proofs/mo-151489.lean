import OMAStatements.S_mo_151489

-- Problem: Generating function for the characteristic function of prime numbers
-- Upstream: formal-conjectures statements/mo-151489.lean:0 (declaration OMA.S_mo_151489.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_151489.main := by
  intro F ⟨P, Q, hQ0, hQF⟩
  let M := max P.natDegree Q.natDegree + 2
  let a := (M + 2).factorial + 2
  have hcomp : ∀ j ≤ M, ¬ (a + j).Prime := by
    intro j hj hp
    have hdvd : j + 2 ∣ a + j := by
      have h1 : j + 2 ∣ (M + 2).factorial := Nat.dvd_factorial (by omega) (by omega)
      have h2 : a + j = (M + 2).factorial + (j + 2) := by dsimp [a]; omega
      rw [h2]
      exact dvd_add h1 (dvd_refl _)
    have hfac : 0 < (M + 2).factorial := Nat.factorial_pos (M + 2)
    rcases hp.eq_one_or_self_of_dvd (j + 2) hdvd with h | h <;> omega
  let hinf := Nat.exists_infinite_primes a
  let p := Nat.find hinf
  have hp_spec : a ≤ p ∧ p.Prime := Nat.find_spec hinf
  have hap : a ≤ p := hp_spec.1
  have hp : p.Prime := hp_spec.2
  have haM : a + M < p := by
    by_contra hle
    have hj : p - a ≤ M := by omega
    have heq : a + (p - a) = p := by omega
    rw [← heq] at hp
    exact hcomp (p - a) hj hp
  have hP : P.natDegree < p := by omega
  have hnotp : ∀ k, 1 ≤ k → k ≤ Q.natDegree → ¬ (p - k).Prime := by
    intro k hk1 hk2 hpk
    have hlt : p - k < p := by omega
    have hge : a ≤ p - k := by omega
    exact Nat.find_min hinf hlt ⟨hge, hpk⟩
  have hcoeff := congrArg (PowerSeries.coeff p) hQF
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hP] at hcoeff
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, p)] at hcoeff
  · simp only [Polynomial.coeff_coe, F, PowerSeries.coeff_mk, hp, ↓reduceIte, mul_one] at hcoeff
    exact hQ0 hcoeff
  · intro x hx hne
    simp at hx
    have hx1 : 1 ≤ x.1 := by
      by_contra h0
      apply hne
      ext <;> simp <;> omega
    rw [Polynomial.coeff_coe]
    by_cases hdeg : Q.natDegree < x.1
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
    · have hx2 : x.2 = p - x.1 := by omega
      have hnp : ¬ x.2.Prime := hx2 ▸ hnotp x.1 hx1 (by omega)
      simp [F, hnp]
  · simp
