import OMAStatements.S_mo_481313

private lemma hermitian_preserved {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (u v : Fin n → ℂ) :
    ∑ i : Fin n, (U.1.mulVec u i) * starRingEnd ℂ (U.1.mulVec v i) =
      ∑ i : Fin n, u i * starRingEnd ℂ (v i) := by
  have hU : U.1.conjTranspose * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  calc
    ∑ i : Fin n, (U.1.mulVec u i) * starRingEnd ℂ (U.1.mulVec v i)
        = ∑ i : Fin n, (∑ j : Fin n, U.1 i j * u j) *
            (∑ k : Fin n, starRingEnd ℂ (U.1 i k) * starRingEnd ℂ (v k)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    _ = ∑ j : Fin n, ∑ k : Fin n,
          (∑ i : Fin n, U.1.conjTranspose k i * U.1 i j) * (u j * starRingEnd ℂ (v k)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.conjTranspose_apply]
          ring
    _ = ∑ j : Fin n, ∑ k : Fin n,
          ((U.1.conjTranspose * U.1) k j) * (u j * starRingEnd ℂ (v k)) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          simp [Matrix.mul_apply]
    _ = ∑ j : Fin n, ∑ k : Fin n,
          (1 : Matrix (Fin n) (Fin n) ℂ) k j * (u j * starRingEnd ℂ (v k)) := by
          rw [hU]
    _ = ∑ j : Fin n, u j * starRingEnd ℂ (v j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Matrix.one_apply]

theorem OMA.solution : type_of% @OMA.S_mo_481313.main := by
  intro n
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro U u v
    have h := congrArg Complex.re (hermitian_preserved U u v)
    simpa [Complex.re_sum] using h
  · intro U u
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  · intro U u v
    have hJ : ∀ i : Fin n, Complex.I * U.1.mulVec u i = U.1.mulVec (fun j => Complex.I * u j) i := by
      intro i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hJ]
    have h := congrArg Complex.re (hermitian_preserved U (fun j => Complex.I * u j) v)
    simpa [Complex.re_sum] using h
  · intro u
    refine Finset.sum_eq_zero fun i _ => ?_
    have h : (Complex.I * u i * starRingEnd ℂ (u i)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
      ring
    exact h
  · intro u h
    ext i
    have h1 := h (fun j => Complex.I * u j)
    have hsum : ∑ j : Fin n, ((u j).re ^ 2 + (u j).im ^ 2) = 0 := by
      have h2 : ∀ j : Fin n,
          (Complex.I * u j * starRingEnd ℂ (Complex.I * u j)).re =
            (u j).re ^ 2 + (u j).im ^ 2 := by
        intro j
        simp [Complex.mul_re, Complex.mul_im]
        ring
      simp_rw [h2] at h1
      exact h1
    have hterm : (u i).re ^ 2 + (u i).im ^ 2 = 0 := by
      have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (u j).re ^ 2 + (u j).im ^ 2 := by
        intro j _
        positivity
      exact (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum i (Finset.mem_univ i)
    have hre : (u i).re = 0 := by nlinarith
    have him : (u i).im = 0 := by nlinarith
    exact Complex.ext hre him
