import OMAStatements.S_arxiv_2108_03049
import Mathlib

open Module

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03049.main := by
  intro F _ m G _ b
  obtain ⟨k, o, hko, bTop, bG, a, hsnf⟩ :=
    Submodule.exists_smith_normal_form_of_le b G ⊤ le_top
  let bF : Basis (Fin o) ℤ F := bTop.map (LinearEquiv.ofTop _ rfl)
  have hom : o = m := by
    simpa using Fintype.card_congr (bF.indexEquiv b)
  subst hom
  have ha : ∀ i, a i ≠ 0 := by
    intro i hi
    apply bG.ne_zero i
    ext1
    simpa [hi] using hsnf i
  let u : Fin k → ℤˣ := fun i => if 0 < a i then 1 else -1
  let bG' : Basis (Fin k) ℤ G := bG.unitsSMul u
  refine ⟨k, hko, bF, bG', fun i => (a i).natAbs, ?_, ?_⟩
  · intro i
    exact Int.natAbs_pos.mpr (ha i)
  · intro i
    have hbG' : (bG' i : F) = (u i : ℤ) • (bG i : F) := by
      simp [bG', Basis.unitsSMul_apply, Units.smul_def]
    rw [hbG', hsnf i, smul_smul]
    have h1 : (bF (Fin.castLE hko i) : F) = (bTop (Fin.castLE hko i) : F) := rfl
    rw [← h1]
    congr 1
    dsimp [u]
    split_ifs with hpos
    · simp [Int.natAbs_of_nonneg hpos.le]
    · have hneg : a i ≤ 0 := le_of_not_gt hpos
      rw [Int.ofNat_natAbs_of_nonpos hneg]
      simp
