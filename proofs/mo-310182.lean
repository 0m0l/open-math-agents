import OMAStatements.S_mo_310182

/- Crux. Let coefficients : Fin 1 → CyclicSummand be constantly primary 3 1,
and let targetMonomial : Monomial coefficients 2 4 have exponent vectors
(Finsupp.single (Factor.torsion 0) 2, 0). Then
  ∀ c : Chains coefficients 2 5,
    (6 : ℤ) ∣ differential coefficients 2 4 c targetMonomial.
-/

open OMA.S_mo_310182

namespace Counterexample

private def coefficients : Fin 1 → CyclicSummand := fun _ => .primary 3 1

private def t : Factor := .torsion 0

private theorem t_admissible : admissibleFactor coefficients 2 t := by
  exact ⟨by decide, 3, 1, rfl⟩

private theorem t_degree : lowerDegree 2 t = 2 := rfl

private theorem t_scalar : differentialScalar coefficients 2 t = -3 := rfl

private theorem t_prime : factorPrime coefficients t = some 3 := rfl

private theorem valid_target : validMonomial coefficients 2 4
    (Finsupp.single t 2, 0) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [monomialDegree, Finsupp.sum_single_index, t_degree]
  · intro a ha
    have : a = t := by simpa using ha
    subst a
    exact t_admissible
  · intro a ha
    by_cases hat : a = t
    · subst a
      norm_num [t_degree] at ha
    · simp [hat]
  · simp
  · simp

private theorem valid_source : validMonomial coefficients 2 5
    (Finsupp.single t 1, Finsupp.single t 1) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [monomialDegree, Finsupp.sum_single_index, t_degree]
  · intro a ha
    have : a = t := by simpa using ha
    subst a
    exact t_admissible
  · intro a _
    by_cases hat : a = t <;> simp [hat]
  · intro a _
    by_cases hat : a = t <;> simp [hat]
  · intro i
    simp [t]

private noncomputable def targetMonomial : Monomial coefficients 2 4 :=
  ⟨(Finsupp.single t 2, 0), valid_target⟩

private noncomputable def sourceMonomial : Monomial coefficients 2 5 :=
  ⟨(Finsupp.single t 1, Finsupp.single t 1), valid_source⟩

private noncomputable def targetChain : Chains coefficients 2 4 :=
  Finsupp.single targetMonomial 1

private noncomputable def sourceChain : Chains coefficients 2 5 :=
  Finsupp.single sourceMonomial 1

private theorem target_cycle : targetChain ∈ cycles coefficients 2 4 := by
  classical
  change differential coefficients 2 3 targetChain = 0
  simp [targetChain, differential, targetMonomial]

private theorem target_primes : monomialPrimes targetMonomial = {3} := by
  classical
  simp [monomialPrimes, targetMonomial, t_prime]

private theorem source_boundary :
    differential coefficients 2 4 sourceChain = (-6 : ℤ) • targetChain := by
  classical
  have updated : (Finsupp.single t (1 : ℕ)).update t 0 = 0 := by
    ext a
    by_cases ha : a = t <;> simp [Finsupp.update_apply, ha]
  have added : (Finsupp.single t (1 : ℕ)) + Finsupp.single t 1 = Finsupp.single t 2 := by
    rw [← Finsupp.single_add]
  simp [sourceChain, differential, sourceMonomial, updated, added, valid_target, targetChain,
    targetMonomial, precedingDegree, Finsupp.sum_single_index, t_degree, t_scalar]

private theorem basis_boundary_coefficient (m : Monomial coefficients 2 5) :
    (6 : ℤ) ∣ differential coefficients 2 4 (Finsupp.single m 1) targetMonomial := by
  classical
  simp only [differential, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
    one_smul, Finsupp.finsetSum_apply]
  apply Finset.dvd_sum
  intro a _
  split
  · rename_i hv
    by_cases hit : (⟨(m.val.1 + Finsupp.single a 1,
        m.val.2.update a (m.val.2 a - 1)), hv⟩ : Monomial coefficients 2 4) = targetMonomial
    · simp only [hit, Finsupp.single_eq_same]
      -- The lower exponent at a determines both the factor and its multiplicity.
      have he := congrArg (fun u : Monomial coefficients 2 4 => u.val.1 a) hit
      change m.val.1 a + (Finsupp.single a 1) a = (Finsupp.single t 2) a at he
      rw [Finsupp.single_eq_same] at he
      have hat : a = t := by
        by_contra hne
        rw [Finsupp.single_eq_of_ne hne] at he
        omega
      subst a
      rw [Finsupp.single_eq_same] at he
      have hx : m.val.1 t = 1 := by omega
      refine ⟨-((-1 : ℤ) ^ (precedingDegree 2 m.val t + 2)), ?_⟩
      norm_num [t_degree, t_scalar, hx]
      ring
    · rw [Finsupp.single_eq_of_ne' hit]
      exact dvd_zero 6
  · exact dvd_zero 6

private theorem boundary_coefficient (c : Chains coefficients 2 5) :
    (6 : ℤ) ∣ differential coefficients 2 4 c targetMonomial := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ =>
      rw [map_add, Finsupp.add_apply]
      exact dvd_add h₁ h₂
  | single m z =>
      rw [← Finsupp.smul_single_one m z, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_of_dvd_right (basis_boundary_coefficient m) z

private noncomputable def baseCycle : cycles coefficients 2 4 :=
  ⟨targetChain, target_cycle⟩

private noncomputable def witnessCycle : cycles coefficients 2 4 :=
  (-3 : ℤ) • baseCycle

private noncomputable def witnessClass : Homology coefficients 2 4 :=
  (boundaries coefficients 2 4).mkQ witnessCycle

private theorem witness_not_boundary : witnessCycle ∉ boundaries coefficients 2 4 := by
  intro hb
  obtain ⟨c, hc⟩ : ∃ c, differential coefficients 2 4 c = (-3 : ℤ) • targetChain := hb
  have hd := boundary_coefficient c
  rw [hc] at hd
  norm_num [targetChain, Finsupp.smul_single] at hd

private theorem witness_ne_zero : witnessClass ≠ 0 := by
  simpa [witnessClass] using witness_not_boundary

private theorem witness_torsion : witnessClass ∈ primaryComponent (Homology coefficients 2 4) 2 := by
  refine ⟨1, ?_⟩
  change (2 : ℕ) • (boundaries coefficients 2 4).mkQ witnessCycle = 0
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨sourceChain, ?_⟩
  change differential coefficients 2 4 sourceChain = (2 : ℕ) • ((-3 : ℤ) • targetChain)
  rw [source_boundary, two_nsmul, ← add_smul]
  norm_num

private theorem witness_summand : witnessClass ∈ homologySummand coefficients 2 4 {3} := by
  unfold witnessClass homologySummand
  apply Submodule.mem_map_of_mem
  change (-3 : ℤ) • targetChain ∈ Submodule.span ℤ _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨targetMonomial, target_primes, rfl⟩)

private theorem witness_kernel : witnessClass ∈ comparisonKernel coefficients 2 4 := by
  unfold comparisonKernel
  apply Submodule.mem_sup_right
  apply Submodule.mem_iSup_of_mem (⟨3, by decide⟩ : {p : ℕ // p.Prime})
  apply Submodule.mem_iSup_of_mem (⟨2, by decide⟩ : {q : ℕ // q.Prime ∧ q ≠ 3})
  exact ⟨witness_summand, witness_torsion⟩

end Counterexample

open Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310182.main) := by
  intro h
  have coefficientCondition : ∀ i p e, coefficients i = .primary p e → p.Prime ∧ 1 ≤ e := by
    intro i p e he
    change CyclicSummand.primary 3 1 = CyclicSummand.primary p e at he
    cases he
    decide
  have hinj := (h 1 coefficients coefficientCondition 2 (by decide) 4).1
  apply witness_ne_zero
  apply hinj
  rw [map_zero]
  simpa [comparison] using witness_kernel
