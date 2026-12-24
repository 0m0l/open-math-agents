import OMAStatements.S_mo_218425
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_218425.main := by
  classical
  intro m T inv
  have htri : T.IsUpperTriangular := by
    intro i j h
    change j < i at h
    exact if_neg (not_le.mpr h)
  have hdet : T.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [T]
  have hsum (x : Fin m → ℝ) (i : Fin m) :
      T.mulVec x i = ∑ k ∈ Finset.Ici i, x k := by
    simp only [Matrix.mulVec, dotProduct, T, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_le_eq_Ici]
  have hdiff (x : Fin m → ℝ) (i j : Fin m) (hij : i ≤ j) :
      T.mulVec x i - T.mulVec x j = ∑ k ∈ Finset.Ico i j, x k := by
    have hsub : Finset.Ici j ⊆ Finset.Ici i := by
      intro k hk
      exact Finset.mem_Ici.mpr (hij.trans (Finset.mem_Ici.mp hk))
    have hico : Finset.Ici i \ Finset.Ici j = Finset.Ico i j := by
      ext k
      simp [Finset.mem_sdiff]
    have h := Finset.sum_sdiff (f := x) hsub
    rw [hico] at h
    rw [hsum, hsum, ← h, add_sub_cancel_right]
  have hleft (x : Fin m → ℝ) : inv (T.mulVec x) = x := by
    funext i
    change (if h : i.val + 1 < m then
      T.mulVec x i - T.mulVec x ⟨i.val + 1, h⟩ else T.mulVec x i) = x i
    split
    · rename_i h
      rw [hdiff x i ⟨i.val + 1, h⟩ (by exact Nat.le_succ _)]
      have hs : Finset.Ico i (⟨i.val + 1, h⟩ : Fin m) = {i} := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_singleton, Fin.ext_iff, Fin.le_def, Fin.lt_def]
        omega
      simp [hs]
    · rename_i h
      have hs : Finset.Ici i = {i} := by
        ext k
        have := k.isLt
        simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
        omega
      simp [hsum, hs]
  have hright (σ : Fin m → ℝ) : T.mulVec (inv σ) = σ := by
    have hunit : IsUnit T.det := by simp [hdet]
    have hpre : T.mulVec (T⁻¹.mulVec σ) = σ := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hunit, Matrix.one_mulVec]
    calc
      T.mulVec (inv σ) = T.mulVec (inv (T.mulVec (T⁻¹.mulVec σ))) :=
        congrArg (fun y => T.mulVec (inv y)) hpre.symm
      _ = σ := by rw [hleft, hpre]
  refine ⟨hdet, hleft, hright, ?_, hdiff⟩
  intro x
  constructor
  · intro hx
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [hsum]
      exact Finset.sum_nonneg fun k _ => hx k
    · apply sub_nonneg.mp
      rw [hdiff x i j hij]
      exact Finset.sum_nonneg fun k _ => hx k
  · rintro ⟨hnonneg, hanti⟩ i
    rw [← congrFun (hleft x) i]
    change 0 ≤ (if h : i.val + 1 < m then
      T.mulVec x i - T.mulVec x ⟨i.val + 1, h⟩ else T.mulVec x i)
    split
    · exact sub_nonneg.mpr (hanti (show i ≤ ⟨i.val + 1, _⟩ from Nat.le_succ _))
    · exact hnonneg i
