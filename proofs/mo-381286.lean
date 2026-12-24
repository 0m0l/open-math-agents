import OMAStatements.S_mo_381286

-- Credit: @bigdegenenergy

open Polynomial OMA.S_mo_381286

private theorem potential_derivative (n : ℕ) : (potential n).derivative = X ^ n := by
  have h : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  rw [potential, derivative_C_mul, derivative_X_pow, ← mul_assoc, ← map_mul]
  simp [Nat.cast_add, h]

private theorem mul_head (n : ℕ) (p : Polynomial ℂ) (hp : p ≠ 0) :
    (X ^ n * p).degree = ↑(n + p.natDegree) ∧
      (X ^ n * p).leadingCoeff = p.leadingCoeff := by
  constructor
  · rw [degree_mul, degree_X_pow, degree_eq_natDegree hp, Nat.cast_add]
  · rw [mul_comm, leadingCoeff_mul_X_pow]

private theorem twist_head (n : ℕ) (p : Polynomial ℂ) (hp : p ≠ 0) :
    (twistedDiff n p).degree = ↑(n + p.natDegree) ∧
      (twistedDiff n p).leadingCoeff = p.leadingCoeff := by
  change (p.derivative + (potential n).derivative * p).degree = _ ∧
    (p.derivative + (potential n).derivative * p).leadingCoeff = _
  rw [potential_derivative]
  obtain ⟨hd, hc⟩ := mul_head n p hp
  have hlt : p.derivative.degree < (X ^ n * p).degree := by
    rw [hd]
    by_cases h : p.natDegree = 0
    · simp [derivative_of_natDegree_zero h]
    · rw [degree_derivative h, Nat.cast_lt]
      omega
  exact ⟨(degree_add_eq_right_of_degree_lt hlt).trans hd,
    (leadingCoeff_add_of_degree_lt hlt).trans hc⟩

private theorem mulDiff_head (n : ℕ) (p : Polynomial ℂ) (hp : p ≠ 0) :
    (mulDiff n p).degree = ↑(n + p.natDegree) ∧
      (mulDiff n p).leadingCoeff = p.leadingCoeff := by
  change ((potential n).derivative * p).degree = _ ∧
    ((potential n).derivative * p).leadingCoeff = _
  rw [potential_derivative]
  exact mul_head n p hp

-- A map with this leading term has precisely the polynomials of degree < n as a complement.
private theorem range_complement (n : ℕ) (D : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
    (head : ∀ p ≠ 0, (D p).degree = ↑(n + p.natDegree) ∧
        (D p).leadingCoeff = p.leadingCoeff) :
    LinearMap.ker D = ⊥ ∧ IsCompl (LinearMap.range D) (degreeLT ℂ n) := by
  have hdeg : ∀ p ≠ 0, (n : WithBot ℕ) ≤ (D p).degree := by
    intro p hp
    rw [(head p hp).1, Nat.cast_le]
    omega
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · rw [LinearMap.ker_eq_bot']
    intro p hp
    by_contra hne
    have h := hdeg p hne
    simpa [hp] using h
  · rw [Submodule.disjoint_def]
    intro p hp hlo
    obtain ⟨q, rfl⟩ := LinearMap.mem_range.mp hp
    by_cases hq : q = 0
    · simp [hq]
    exact False.elim ((not_lt_of_ge (hdeg q hq)) (mem_degreeLT.mp hlo))
  · apply codisjoint_iff.mpr
    apply top_unique
    intro p _
    suffices h : ∀ k (q : Polynomial ℂ), q.natDegree = k →
        q ∈ LinearMap.range D ⊔ degreeLT ℂ n from h p.natDegree p rfl
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro q hq
      by_cases hlo : q.degree < (n : WithBot ℕ)
      · exact (le_sup_right : degreeLT ℂ n ≤ _) (mem_degreeLT.mpr hlo)
      have hq0 : q ≠ 0 := by intro h; simp [h] at hlo
      have hnk : n ≤ k := by
        rw [degree_eq_natDegree hq0, hq, Nat.cast_lt] at hlo
        omega
      let t := monomial (k - n) q.leadingCoeff
      have ht0 : t ≠ 0 := by
        intro ht
        have hc := leadingCoeff_ne_zero.mpr hq0
        apply hc
        simpa [t] using congrArg leadingCoeff ht
      have htd : t.natDegree = k - n :=
        natDegree_eq_of_degree_eq_some (degree_monomial _ (leadingCoeff_ne_zero.mpr hq0))
      have heq : q.degree = (D t).degree := by
        rw [degree_eq_natDegree hq0, (head t ht0).1, htd, hq, Nat.add_sub_of_le hnk]
      have hlc : q.leadingCoeff = (D t).leadingCoeff := by rw [(head t ht0).2]; simp [t]
      have hdrop := degree_sub_lt_left heq hq0 hlc
      have hrem : q - D t ∈ LinearMap.range D ⊔ degreeLT ℂ n := by
        by_cases hz : q - D t = 0
        · rw [hz]; exact Submodule.zero_mem _
        · apply ih (q - D t).natDegree _ _ rfl
          rw [← hq]
          exact natDegree_lt_natDegree hz hdrop
      have him : D t ∈ LinearMap.range D ⊔ degreeLT ℂ n :=
        (le_sup_left : LinearMap.range D ≤ _) (LinearMap.mem_range_self D t)
      simpa using Submodule.add_mem _ hrem him

theorem OMA.solution : type_of% @OMA.S_mo_381286.main := by
  intro n
  obtain ⟨ht, htc⟩ := range_complement n (twistedDiff n) (twist_head n)
  obtain ⟨hm, hmc⟩ := range_complement n (mulDiff n) (mulDiff_head n)
  let et := Submodule.quotientEquivOfIsCompl _ _ htc
  let em := Submodule.quotientEquivOfIsCompl _ _ hmc
  refine ⟨ht, ?_, hm, ⟨et.trans em.symm⟩⟩
  rw [et.finrank_eq, (degreeLTEquiv ℂ n).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]
