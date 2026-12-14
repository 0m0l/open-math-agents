import OMAStatements.S_arxiv_2108_03049
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03049.main := by
  classical
  intro F _ m G _ b
  obtain ⟨k, S⟩ := G.smithNormalForm b
  have hkm : k ≤ m := by simpa using Fintype.card_le_of_embedding S.f
  let e1 : {x : Fin m // x ∈ Set.range (Fin.castLE hkm)} ≃ {x // x ∈ Set.range S.f} :=
    (Equiv.ofInjective _ (Fin.castLE_injective hkm)).symm.trans
      (Equiv.ofInjective _ S.f.injective)
  let σ : Equiv.Perm (Fin m) := e1.extendSubtype
  have hσ : ∀ i, σ (Fin.castLE hkm i) = S.f i := by
    intro i
    have h := Equiv.extendSubtype_apply_of_mem e1 (Fin.castLE hkm i) ⟨i, rfl⟩
    rw [h]
    have h2 : (Equiv.ofInjective _ (Fin.castLE_injective hkm)).symm
        ⟨Fin.castLE hkm i, ⟨i, rfl⟩⟩ = i := by
      apply (Equiv.ofInjective _ (Fin.castLE_injective hkm)).injective
      simp
    simp only [e1, Equiv.trans_apply, h2, Equiv.ofInjective_apply]
  have ha : ∀ i, S.a i ≠ 0 := by
    intro i h
    have h1 := S.snf i
    rw [h, zero_smul] at h1
    exact S.bN.ne_zero i (Subtype.ext h1)
  let u : Fin k → ℤˣ := fun i => if 0 ≤ S.a i then 1 else -1
  refine ⟨k, hkm, S.bM.reindex σ.symm, S.bN.unitsSMul u, fun i => (S.a i).natAbs,
    fun i => Int.natAbs_pos.2 (ha i), fun i => ?_⟩
  have h3 : ((S.bN.unitsSMul u i : G) : F) = (u i : ℤ) • (S.bN i : F) := by
    rw [Module.Basis.unitsSMul_apply]
    rfl
  rw [h3, Module.Basis.reindex_apply, Equiv.symm_symm, hσ, S.snf i, smul_smul]
  congr 1
  rw [Int.natCast_natAbs]
  simp only [u]
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]
