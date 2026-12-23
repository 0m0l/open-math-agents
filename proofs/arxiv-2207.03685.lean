import OMAStatements.S_arxiv_2207_03685

open OMA.S_arxiv_2207_03685 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03685.main := by
  intro r hr μ hsum hdiff
  have : NeZero r := ⟨by omega⟩
  have hr0 : (0:ℤ) < r := by exact_mod_cast (by omega : 0 < r)
  choose a ha using fun i => hdiff i 0
  set K : ℤ := -∑ i, a i with hK
  have hμ0 : (r:ℚ) * μ 0 = K := by
    have : ∑ i, μ i = ∑ i, (μ 0 + (a i : ℚ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      linarith [ha i]
    rw [hsum, Finset.sum_add_distrib] at this
    simp at this
    rw [hK]; push_cast; linarith
  have hKnn : 0 ≤ K % r := Int.emod_nonneg _ (by omega)
  have hKlt : K % r < r := Int.emod_lt_of_pos _ hr0
  let c : Fin r := ⟨(K % r).toNat, by omega⟩
  have hval : ∀ i : Fin r, (((i + c : Fin r).val : ℕ) : ℤ) = ((i.val : ℤ) + K) % r := by
    intro i
    rw [Fin.val_add]
    push_cast
    simp only [c]
    rw [Int.toNat_of_nonneg hKnn, Int.add_emod_emod]
  have key : ∀ i, (r : ℚ) * μ i - weylVector r i + weylVector r ((Equiv.addRight c).symm.symm i)
      = r * (((fun i => a i + ((i.val : ℤ) + K) / r) i : ℤ) : ℚ) := by
    intro i
    simp only [Equiv.symm_symm, Equiv.coe_addRight, weylVector]
    have h1 := hval i
    have h2 : ((i.val : ℤ) + K) % r + r * (((i.val : ℤ) + K) / r) = (i.val : ℤ) + K := by rw [Int.emod_def]; ring
    have h3 : ((((i + c : Fin r).val : ℕ) : ℤ) : ℚ) = (((((i.val : ℤ) + K) % r) : ℤ) : ℚ) := by
      rw [h1]
    have h4 : (((((i.val : ℤ) + K) % r) : ℤ) : ℚ) + (r:ℚ) * ((((i.val : ℤ) + K) / r : ℤ) : ℚ)
        = (i.val : ℚ) + K := by exact_mod_cast h2
    push_cast at h3 ⊢
    have := ha i
    have : (r:ℚ) * μ i = r * μ 0 + r * a i := by rw [show μ i = μ 0 + a i by linarith]; ring
    rw [this, hμ0]
    linarith
  refine ⟨(Equiv.addRight c).symm, fun i => a i + ((i.val : ℤ) + K) / r, ?_, key⟩
  have hs : ((r:ℚ)) * (((∑ i, (a i + ((i.val : ℤ) + K) / r) : ℤ)) : ℚ) = 0 := by
    have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => key i)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Equiv.sum_comp (Equiv.addRight c).symm.symm (fun j => weylVector r j), ← Finset.mul_sum] at this
    simp only [] at this
    push_cast at this ⊢
    linarith
  have hr' : (r:ℚ) ≠ 0 := by positivity
  exact_mod_cast (mul_eq_zero.mp hs).resolve_left hr'
