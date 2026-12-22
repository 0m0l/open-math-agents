import OMAStatements.S_mo_102023

open Matrix

private lemma dotProduct_mulVec_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (y : Fin m → ℚ) (x : Fin n → ℚ) :
    dotProduct y (A.mulVec x) = dotProduct (A.transpose.mulVec y) x := by
  rw [dotProduct_mulVec, ← mulVec_transpose]

private lemma exists_orth_of_not_mem {m : ℕ} (W : Submodule ℚ (Fin m → ℚ))
    (b : Fin m → ℚ) (hb : b ∉ W) :
    ∃ y : Fin m → ℚ, (∀ w ∈ W, dotProduct y w = 0) ∧ dotProduct y b ≠ 0 := by
  have h1 : ∃ f : (Fin m → ℚ) →ₗ[ℚ] ℚ, (∀ w ∈ W, f w = 0) ∧ f b ≠ 0 := by
    have hq : Submodule.Quotient.mk (p := W) b ≠ 0 := by
      intro h0
      exact hb ((Submodule.Quotient.mk_eq_zero W).mp h0)
    let B := Module.Basis.ofVectorSpace ℚ ((Fin m → ℚ) ⧸ W)
    have hrepr : B.repr (Submodule.Quotient.mk (p := W) b) ≠ 0 := by
      intro h0
      exact hq (B.repr.map_eq_zero_iff.mp h0)
    have hex : ∃ i, B.repr (Submodule.Quotient.mk (p := W) b) i ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hrepr
      ext i
      exact hall i
    obtain ⟨i, hi⟩ := hex
    refine ⟨(B.coord i).comp W.mkQ, ?_, ?_⟩
    · intro w hw
      simp [(Submodule.Quotient.mk_eq_zero W).mpr hw]
    · simpa [Module.Basis.coord_apply] using hi
  obtain ⟨f, hfW, hfb⟩ := h1
  refine ⟨fun i => f (Pi.single i 1), ?_, ?_⟩
  · intro w hw
    have : dotProduct (fun i => f (Pi.single i 1)) w = f w := by
      rw [dotProduct]
      calc ∑ i, f (Pi.single i 1) * w i
          = ∑ i, f (w i • Pi.single i 1) := by
            congr 1; ext i; rw [map_smul, smul_eq_mul, mul_comm]
        _ = f (∑ i, w i • Pi.single i 1) := (map_sum f _ _).symm
        _ = f w := by congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact hfW w hw
  · have : dotProduct (fun i => f (Pi.single i 1)) b = f b := by
      rw [dotProduct]
      calc ∑ i, f (Pi.single i 1) * b i
          = ∑ i, f (b i • Pi.single i 1) := by
            congr 1; ext i; rw [map_smul, smul_eq_mul, mul_comm]
        _ = f (∑ i, b i • Pi.single i 1) := (map_sum f _ _).symm
        _ = f b := by congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact hfb

theorem OMA.solution : type_of% @OMA.S_mo_102023.main := by
  intro m n A b
  constructor
  · rintro ⟨x, rfl⟩ y hy
    rw [dotProduct_mulVec_eq, hy, zero_dotProduct]
  · intro h
    by_contra hne
    set W : Submodule ℚ (Fin m → ℚ) := LinearMap.range A.mulVecLin
    have hb : b ∉ W := by
      intro hmem
      exact hne hmem
    obtain ⟨y, hyW, hyb⟩ := exists_orth_of_not_mem W b hb
    have hy0 : A.transpose.mulVec y = 0 := by
      ext j
      have hmem : A.mulVec (Pi.single j 1) ∈ W := ⟨Pi.single j 1, rfl⟩
      have h0 := hyW _ hmem
      rw [dotProduct_mulVec_eq] at h0
      simpa [dotProduct, Pi.single_apply] using h0
    exact hyb (h y hy0)
