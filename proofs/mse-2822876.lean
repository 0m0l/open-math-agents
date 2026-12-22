import OMAStatements.S_mse_2822876

/- The prime-avoidance argument is due to Will Sawin and tj_, formalized by
lucasfreund2-cmd and shortened by sbassibot and rodolfoquint. Taking a
normalized factor of the common divisor lets us use it in the finite cover
directly: divisibility gives inclusion of the multisets of factors. -/
open UniqueFactorizationMonoid MvPolynomial

private theorem nonconstant {σ : Type*} (p : MvPolynomial σ ℂ) :
    0 < p.totalDegree ↔ p ≠ 0 ∧ ¬ IsUnit p := by
  by_cases h : p.totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C.mp h]
    simp [isUnit_iff_ne_zero]
  · have hp : p ≠ 0 := by rintro rfl; simp at h
    simp [Nat.pos_iff_ne_zero, h, hp, isUnit_iff_totalDegree_of_isReduced]

theorem OMA.solution : type_of% @OMA.S_mse_2822876.main := by
  classical
  intro n I pair
  by_cases zero : I = ⊥
  · subst I
    obtain ⟨d, hd, _, _⟩ := pair 0 (by simp) 0 (by simp)
    exact ⟨d, hd, by simp⟩
  obtain ⟨a, ha, ha0⟩ := I.ne_bot_iff.mp zero
  let : StrongNormalizationMonoid (MvPolynomial (Fin n) ℂ) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let S := (normalizedFactors a).toFinset
  have prime (p) (hp : p ∈ S) := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  suffices cover : (I : Set (MvPolynomial (Fin n) ℂ)) ⊆
      ⋃ p ∈ (S : Set _), (Ideal.span ({p} : Set (MvPolynomial (Fin n) ℂ)) : Set _) by
    obtain ⟨p, hp, hI⟩ := (Ideal.subset_union_prime 0 0
      (fun p hp _ _ => Ideal.isPrime_span_singleton_of_prime (prime p hp))).mp cover
    exact ⟨p, (nonconstant p).2 ⟨(prime p hp).ne_zero, (prime p hp).not_isUnit⟩,
      fun _ hb => Ideal.mem_span_singleton.mp (hI hb)⟩
  intro b hb
  obtain ⟨d, hd, hda, hdb⟩ := pair a ha b hb
  obtain ⟨hd0, hdu⟩ := (nonconstant d).1 hd
  obtain ⟨p, hp⟩ := exists_mem_normalizedFactors hd0 hdu
  have inc := (dvd_iff_normalizedFactors_le_normalizedFactors hd0 ha0).1 hda
  simp only [Set.mem_iUnion, Finset.mem_coe]
  exact ⟨p, Multiset.mem_toFinset.mpr (Multiset.mem_of_le inc hp),
    Ideal.mem_span_singleton.mpr ((dvd_of_mem_normalizedFactors hp).trans hdb)⟩
