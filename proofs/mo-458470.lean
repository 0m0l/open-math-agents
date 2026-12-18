import OMAStatements.S_mo_458470
import Mathlib

-- Problem: Commutant of irrep of $S_n$ (over local field)
-- Upstream: formal-conjectures statements/mo-458470.lean:0 (declaration OMA.S_mo_458470.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_458470.main := by
  intro k _ n hn2 hn
  set one : Fin n → k := fun _ => 1 with hone
  have sum_comp : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), ∑ i, (v ∘ σ) i = ∑ i, v i :=
    fun σ v => Equiv.sum_comp σ v
  have formula : ∀ (M : Matrix (Fin n) (Fin n) k) (a b : k), M.mulVec one = a • one →
      (∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v) →
      ∀ v, M.mulVec v = b • v + ((a - b) / n * ∑ i, v i) • one := by
    intro M a b h1 h0 v
    set s := ∑ i, v i with hs
    have hw : ∑ i, (v - (s / n) • one) i = 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hone, mul_one, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← hs]
      field_simp
      ring
    have h := h0 _ hw
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h1] at h
    funext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hone, mul_one, Pi.add_apply] at hi ⊢
    linear_combination hi
  have comm_of : ∀ (M : Matrix (Fin n) (Fin n) k) (a b : k), M.mulVec one = a • one →
      (∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v) →
      ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ := by
    intro M a b h1 h0 σ v
    rw [formula M a b h1 h0, formula M a b h1 h0, sum_comp]
    funext i
    simp [hone]
  refine ⟨fun M => ⟨fun hc => ?_, fun ⟨a, b, h1, h0⟩ => comm_of M a b h1 h0⟩, fun a b => ?_⟩
  · have H : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n), M i (σ.symm j) = M (σ i) j := by
      intro σ i j
      have := congrFun (hc σ (Pi.single j 1)) i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Equiv.apply_eq_iff_eq_symm_apply] using this
    set i0 : Fin n := ⟨0, by omega⟩ with hi0
    set i1 : Fin n := ⟨1, by omega⟩ with hi1
    have h01 : i0 ≠ i1 := by rw [hi0, hi1]; simp [Fin.ext_iff]
    have hM1 : ∀ i, M.mulVec one i = M.mulVec one i0 := by
      intro i
      have := congrFun (hc (Equiv.swap i0 i) one) i0
      simp only [Function.comp, hone, Equiv.swap_apply_left] at this
      exact this.symm
    have hdiag : ∀ i, M i i = M i0 i0 := by
      intro i
      have := H (Equiv.swap i0 i) i0 i
      simp only [Equiv.symm_swap, Equiv.swap_apply_right, Equiv.swap_apply_left] at this
      exact this.symm
    have hoff : ∀ i j, i ≠ j → M i j = M i1 i0 := by
      intro i j hij
      set i' := Equiv.swap i0 j i with hi'
      have hi'0 : i' ≠ i0 := by
        intro h
        apply hij
        have := congrArg (Equiv.swap i0 j) h
        simpa [hi'] using this
      set σ : Equiv.Perm (Fin n) := (Equiv.swap i1 i').trans (Equiv.swap i0 j) with hσ
      have hσ1 : σ i1 = i := by
        simp [hσ, hi']
      have hσ0 : σ i0 = j := by
        simp only [hσ, Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne h01 hi'0.symm, Equiv.swap_apply_left]
      have h2 := H σ i1 j
      have hsj : σ.symm j = i0 := by rw [Equiv.symm_apply_eq]; exact hσ0.symm
      rw [hsj, hσ1] at h2
      exact h2.symm
    refine ⟨M.mulVec one i0, M i0 i0 - M i1 i0, ?_, ?_⟩
    · funext i
      rw [hM1 i]
      simp [hone]
    · intro v hv
      funext i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      have hentry : ∀ j, M i j = M i1 i0 + if i = j then M i0 i0 - M i1 i0 else 0 := by
        intro j
        split_ifs with h
        · subst h; rw [hdiag]; ring
        · rw [hoff i j h]; ring
      simp_rw [hentry, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hv, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
  · set M : Matrix (Fin n) (Fin n) k := b • 1 + ((a - b) / n) • Matrix.of (fun _ _ => (1 : k)) with hM
    have hMv : ∀ v, M.mulVec v = b • v + ((a - b) / n * ∑ i, v i) • one := by
      intro v
      funext i
      simp [hM, Matrix.mulVec, dotProduct, hone, Finset.mul_sum]
      simp only [add_mul, Finset.sum_add_distrib, Matrix.one_apply, mul_ite, ite_mul, mul_one,
        mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h1 : M.mulVec one = a • one := by
      rw [hMv]
      funext i
      simp only [hone, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    have h0 : ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v := by
      intro v hv
      rw [hMv, hv]
      simp
    exact ⟨M, comm_of M a b h1 h0, h1, h0⟩

