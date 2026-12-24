import OMAStatements.S_mo_300954
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable

open Polynomial Module.End

theorem OMA.solution : type_of% @OMA.S_mo_300954.main := by
  intro n m A hm hA
  have hT : A.toLin' ^ m = 1 := by
    rw [← Matrix.toLin'_pow, hA, Matrix.toLin'_one]
    rfl
  have hs : (X ^ m - 1 : ℂ[X]).Separable := by
    simpa using separable_X_pow_sub_C (n := m) (1 : ℂ)
      (Nat.cast_ne_zero.mpr hm.ne') one_ne_zero
  have hd : minpoly ℂ A ∣ X ^ m - 1 := by
    apply minpoly.dvd
    simp [hA]
  refine ⟨?_, ⟨hd, (hs.of_dvd hd).squarefree⟩, ?_⟩
  · intro μ v hv he
    have heig : HasUnifEigenvector A.toLin' μ 1 v :=
      ⟨mem_eigenspace_iff.mpr he, hv⟩
    have hp : μ ^ m = 1 := by
      apply smul_left_injective ℂ hv
      change μ ^ m • v = (1 : ℂ) • v
      rw [← heig.pow_apply m, hT, Module.End.one_apply, one_smul]
    exact ⟨hp, Complex.norm_eq_one_of_pow_eq_one hp hm.ne'⟩
  · apply IsSemisimple.iSup_eigenspace_eq_top
    apply isSemisimple_of_squarefree_aeval_eq_zero hs.squarefree
    simp [hT]
