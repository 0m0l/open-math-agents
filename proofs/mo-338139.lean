import OMAStatements.S_mo_338139
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open OMA.S_mo_338139

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338139.main) := by
  intro h
  let A := Polynomial ℤ
  let M := Fin 2 → A
  let E := ExteriorAlgebra A M
  let u : M := ![1, 0]
  let v : M := ![0, 1]
  let i : M →ₗ[A] E := ExteriorAlgebra.ι A
  let a : E := algebraMap A E Polynomial.X
  obtain ⟨D, hext, _, _, hmul⟩ :=
    h ℤ A M (Polynomial.mkDerivation ℤ u)
  have ha : a ∈ (LinearMap.range i) ^ (0 : ℕ) := by
    rw [pow_zero, Submodule.mem_one]
    exact ⟨Polynomial.X, rfl⟩
  have hv : i v ∈ (LinearMap.range i) ^ (1 : ℕ) := by
    rw [pow_one]
    exact ⟨v, rfl⟩
  have hd : D a = i u := by
    exact (hext Polynomial.X).trans (congrArg i (Polynomial.mkDerivation_X ℤ u))
  have hl := hmul 0 1 a (i v) ha hv
  have hr := hmul 1 0 (i v) a hv ha
  simp only [Nat.zero_mul, Nat.mul_zero, pow_zero, one_smul, hd] at hl hr
  have he : i u * i v = i v * i u := by
    rw [show a * i v = i v * a from Algebra.commutes _ _, hr,
      ← (show a * D (i v) = D (i v) * a from Algebra.commutes _ _),
      add_comm (a * D (i v))] at hl
    exact add_right_cancel hl.symm
  let f : ∀ n, M [⋀^Fin n]→ₗ[A] A := fun n =>
    if hn : n = 2 then hn.symm ▸ Matrix.detRowAlternating (n := Fin 2) else 0
  have hf (w : Fin 2 → M) :
      ExteriorAlgebra.liftAlternating f (i (w 0) * i (w 1)) =
        Matrix.det (n := Fin 2) w := by
    have hprod : ExteriorAlgebra.ιMulti A 2 w = i (w 0) * i (w 1) := by
      simp [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, Matrix.vecTail, i]
    rw [← hprod, ExteriorAlgebra.liftAlternating_apply_ιMulti]
    simp [f, Matrix.det]
  have hc := congrArg (ExteriorAlgebra.liftAlternating f) he
  change ExteriorAlgebra.liftAlternating f (i (![u, v] 0) * i (![u, v] 1)) =
    ExteriorAlgebra.liftAlternating f (i (![v, u] 0) * i (![v, u] 1)) at hc
  rw [hf, hf] at hc
  change Matrix.det !![(1 : A), 0; 0, 1] = Matrix.det !![(0 : A), 1; 1, 0] at hc
  rw [Matrix.det_fin_two_of, Matrix.det_fin_two_of] at hc
  have hz := congrArg (Polynomial.constantCoeff (R := ℤ)) hc
  simp only [map_sub, map_mul, map_one, map_zero] at hz
  norm_num at hz
