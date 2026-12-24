import OMAStatements.S_mo_310182

open OMA.S_mo_310182


private def s : Fin 1 → CyclicSummand := fun _ => .primary 3 1
private def a : Factor := .torsion 0

private theorem ha : admissibleFactor s 2 a := by
  exact ⟨by decide, 3, 1, rfl⟩

private noncomputable def m : Monomial s 2 4 :=
  ⟨(Finsupp.single a 2, 0), by
    classical
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [monomialDegree, a, lowerDegree]
    · intro b hb
      have : b = a := by simpa using hb
      subst b
      exact ha
    · intro b hb
      by_cases h : b = a
      · subst b
        simp [a, lowerDegree] at hb
      · simp [Finsupp.single_eq_of_ne h]
    · simp
    · simp⟩

private noncomputable def u : Monomial s 2 5 :=
  ⟨(Finsupp.single a 1, Finsupp.single a 1), by
    classical
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [monomialDegree, a, lowerDegree]
    · intro b hb
      have : b = a := by simpa using hb
      subst b
      exact ha
    · intro b _
      by_cases h : b = a
      · simp [h]
      · simp [Finsupp.single_eq_of_ne h]
    · intro b _
      by_cases h : b = a
      · simp [h]
      · simp [Finsupp.single_eq_of_ne h]
    · intro i
      simp [a]⟩

private noncomputable def z : cycles s 2 4 :=
  ⟨Finsupp.single m 1, by
    change differential s 2 3 (Finsupp.single m 1) = 0
    classical
    simp [differential, Finsupp.lift_apply, m]⟩

private theorem du : differential s 2 4 (Finsupp.single u 1) = (-6 : ℤ) • z.val := by
  classical
  have hp : (u.val.1 + Finsupp.single a 1, u.val.2.update a (u.val.2 a - 1)) = m.val := by
    apply Prod.ext
    · ext b
      by_cases h : b = a <;> simp [u, m, h, Finsupp.single_eq_of_ne]
    · ext b
      by_cases h : b = a <;> simp [u, m, h, Finsupp.single_eq_of_ne, Finsupp.update_apply]
  have hv : validMonomial s 2 4 (u.val.1 + Finsupp.single a 1, u.val.2.update a (u.val.2 a - 1)) :=
    hp ▸ m.property
  simp only [differential, Finsupp.lift_apply, Finsupp.sum_single_index, one_smul, zero_smul]
  have hs : u.val.2.support = {a} := by simp [u]
  rw [hs, Finset.sum_singleton, dif_pos hv]
  have he : (⟨_, hv⟩ : Monomial s 2 4) = m := Subtype.ext hp
  rw [he]
  simp [u, z, precedingDegree, differentialScalar, s, a, lowerDegree, Finsupp.smul_single]

private theorem even_boundary (c : Chains s 2 5) :
    (2 : ℤ) ∣ (differential s 2 4 c) m := by
  classical
  simp only [differential, Finsupp.lift_apply, Finsupp.sum, Finset.sum_apply',
    Finsupp.smul_apply]
  apply Finset.dvd_sum
  intro v _
  rw [zsmul_eq_mul]
  apply dvd_mul_of_dvd_right
  apply Finset.dvd_sum
  intro b _
  split
  next h =>
    rw [Finsupp.single_apply]
    split
    next he =>
      have hp := congrArg Subtype.val he
      have hl := congrArg Prod.fst hp
      have hb : b = a := by
        by_contra hn
        have hh := congrArg (fun f : Exponents => f b) hl
        simp [m, hn, Finsupp.single_eq_of_ne] at hh
      subst b
      have hh := congrArg (fun f : Exponents => f a) hl
      have hval : v.val.1 a = 1 := by
        simp [m] at hh
        omega
      rw [hval]
      simp [a, lowerDegree]
    next => simp
  next => simp

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310182.main) := by
  intro h
  have hs : ∀ i p e, s i = .primary p e → p.Prime ∧ 1 ≤ e := by
    intro i p e he
    simp [s] at he
    obtain ⟨rfl, rfl⟩ := he
    decide
  have hi := (h 1 s hs 2 (by decide) 4).1
  let x : Homology s 2 4 := (boundaries s 2 4).mkQ (3 • z)
  have hx : x ≠ 0 := by
    intro hz
    have hb : 3 • z ∈ boundaries s 2 4 := by
      change Submodule.Quotient.mk (3 • z) = (0 : Homology s 2 4) at hz
      exact (Submodule.Quotient.mk_eq_zero (boundaries s 2 4)).mp hz
    obtain ⟨c, hc⟩ := hb
    have he := even_boundary c
    rw [hc] at he
    norm_num [z, Finsupp.smul_apply] at he
  have ht : x ∈ primaryComponent (Homology s 2 4) 2 := by
    refine ⟨1, ?_⟩
    change (2 : ℕ) ^ 1 • (boundaries s 2 4).mkQ (3 • z) = 0
    rw [pow_one, ← map_nsmul]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [smul_smul]
    change (6 : ℕ) • z ∈ boundaries s 2 4
    refine ⟨-Finsupp.single u 1, ?_⟩
    rw [map_neg, du]
    norm_num [zsmul_eq_mul, nsmul_eq_mul, Finsupp.smul_apply, z]
  have hm : x ∈ homologySummand s 2 4 {3} := by
    refine ⟨3 • z, ?_, rfl⟩
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨m, ?_, rfl⟩
    classical
    simp [monomialPrimes, m, a, factorPrime, s, summandPrime]
  have hk : x ∈ comparisonKernel s 2 4 := by
    have hsub : homologySummand s 2 4 {3} ⊓ primaryComponent (Homology s 2 4) 2 ≤ comparisonKernel s 2 4 := by
      unfold comparisonKernel
      refine le_trans ?_ le_sup_right
      let p : {p : ℕ // p.Prime} := ⟨3, by decide⟩
      let q : {q : ℕ // q.Prime ∧ q ≠ p.val} := ⟨2, by decide⟩
      refine le_iSup_of_le p ?_
      exact le_iSup_of_le q le_rfl
    exact hsub ⟨hm, ht⟩
  apply hx
  apply hi
  rw [map_zero]
  change Submodule.Quotient.mk x = _
  exact (Submodule.Quotient.mk_eq_zero (comparisonKernel s 2 4)).mpr hk

