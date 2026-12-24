import OMAStatements.S_mo_136266
import Mathlib.LinearAlgebra.Basis.VectorSpace

open OMA.S_mo_136266

theorem OMA.solution : type_of% @OMA.S_mo_136266.main := by
  constructor
  · intro K V _ _ _
    infer_instance
  intro K _
  constructor
  · intro f
    refine ⟨fun n => (f n)⁻¹, ?_⟩
    funext n
    change f n * (f n)⁻¹ * f n = f n
    by_cases h : f n = 0 <;> simp [h]
  rintro ⟨s, hs⟩
  let q := Submodule.mkQ (finSuppIdeal K)
  have hz : s (q 1) = 0 := by
    funext n
    let e : ℕ → K := fun i => if i = n then 1 else 0
    have he : q e = 0 := by
      apply (Submodule.Quotient.mk_eq_zero (finSuppIdeal K)).mpr
      change (Function.support e).Finite
      apply (Set.finite_singleton n).subset
      intro i hi
      by_contra h
      exact hi (if_neg (show i ≠ n from h))
    have h : e • s (q 1) = 0 := by
      rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, he, map_zero]
    have hn := congrFun h n
    change e n * s (q 1) n = 0 at hn
    simpa [e] using hn
  have hq : q (s (q 1)) = q 1 := DFunLike.congr_fun hs (q 1)
  rw [hz, map_zero] at hq
  have hf : (Function.support (1 : ℕ → K)).Finite :=
    (Submodule.Quotient.mk_eq_zero (finSuppIdeal K)).mp hq.symm
  exact Set.infinite_univ (by simpa [Function.support] using hf : (Set.univ : Set ℕ).Finite)
