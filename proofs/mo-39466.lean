import OMAStatements.S_mo_39466

open MvPolynomial OMA.S_mo_39466
open scoped BigOperators

private theorem common_zero_iff_proper {σ : Type*} [Finite σ]
    (I : Ideal (MvPolynomial σ ℂ)) : (zeroLocus ℂ I).Nonempty ↔ I ≠ ⊤ := by
  constructor
  · rintro ⟨y, hy⟩ rfl
    simp only [zeroLocus_top, Set.bot_eq_empty, Set.notMem_empty] at hy
  · intro hI
    -- adapted from `principal_open_in_image` in proofs/Arxiv.0805.3777.isGenericRank_cube.R1.H2.lean
    obtain ⟨M, hM, hle⟩ := I.exists_le_maximal hI
    obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
    refine ⟨y, fun p hp => (mem_vanishingIdeal_singleton_iff y p).mp ?_⟩
    exact hy ▸ hle hp

private theorem mem_system_zeroLocus {n k : ℕ} (a : Fin k → ℕ) (c : Fin k → Fin n → ℂ)
    (torus : Bool) (s : Finset (Fin n)) (u : Fin n → ℂ) (y : Option (Fin n) → ℂ) :
    y ∈ zeroLocus ℂ (systemIdeal a c torus s u) ↔
      (∀ j, ∑ i, c j i * y (some i) ^ a j = 0) ∧
      (∀ i ∈ s, y (some i) = u i) ∧
      (torus = true → y none * (∏ i : Fin n, y (some i)) = 1) := by
  simp only [systemIdeal, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_union, or_imp, forall_and,
    Set.forall_mem_range, Set.forall_mem_image, and_assoc]
  cases torus <;>
    simp [equation, map_prod, sub_eq_zero]

theorem OMA.solution : type_of% @OMA.S_mo_39466.main := by
  intro n k a c torus s u
  rw [← common_zero_iff_proper]
  constructor
  · rintro ⟨x, hfix, heq, hnonzero⟩
    -- In the torus case the extra coordinate is the inverse of the product of the coordinates.
    let y : Option (Fin n) → ℂ := fun i => i.elim ((∏ j, x j)⁻¹) x
    refine ⟨y, (mem_system_zeroLocus a c torus s u y).mpr ⟨heq, hfix, ?_⟩⟩
    intro ht
    exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => hnonzero ht i)
  · rintro ⟨y, hy⟩
    obtain ⟨heq, hfix, htorus⟩ := (mem_system_zeroLocus a c torus s u y).mp hy
    refine ⟨fun i => y (some i), hfix, heq, fun ht => ?_⟩
    have hprod : (∏ i : Fin n, y (some i)) ≠ 0 := by
      intro hp
      simpa [hp] using htorus ht
    exact fun i => Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
