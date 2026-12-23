import OMAReductions.R_mo_364707_R1

-- Credit: @bigdegenenergy

open scoped BigOperators

namespace OMA.MassSimple

open OMA.S_mo_364707 (mass simpleNorm)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private lemma norm_exteriorPower_simple {p : ℕ} (v : Fin p → V) :
    ‖exteriorPower.ιMulti ℝ p v‖ = simpleNorm v := by
  unfold simpleNorm
  change ‖exteriorPower.ιMulti ℝ p v‖ = Real.sqrt (Matrix.gram ℝ v).det
  rw [← exteriorPower.inner_ιMulti_self, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

-- Every decomposition has cost at least the exterior power norm. For a
-- simple vector, the one-term decomposition attains this bound.
private lemma mass_simple {p : ℕ} (c : ℝ) (v : Fin p → V) :
    mass p (c • ExteriorAlgebra.ιMulti ℝ p v) = |c| * simpleNorm v := by
  classical
  let a : ⋀[ℝ]^p V := c • exteriorPower.ιMulti ℝ p v
  let A : Set ℝ := {r | ∃ (m : ℕ) (d : Fin m → ℝ) (w : Fin m → Fin p → V),
    c • ExteriorAlgebra.ιMulti ℝ p v = ∑ k, d k • ExteriorAlgebra.ιMulti ℝ p (w k) ∧
      r = ∑ k, |d k| * simpleNorm (w k)}
  change sInf A = _
  have ha : ‖a‖ = |c| * simpleNorm v := by
    simp only [a, norm_smul, Real.norm_eq_abs, norm_exteriorPower_simple]
  have hmem : |c| * simpleNorm v ∈ A := by
    refine ⟨1, fun _ => c, fun _ => v, ?_, ?_⟩ <;> simp
  have hlower (r : ℝ) (hr : r ∈ A) : |c| * simpleNorm v ≤ r := by
    rcases hr with ⟨m, d, w, he, rfl⟩
    have hsum : a = ∑ k, d k • exteriorPower.ιMulti ℝ p (w k) := by
      apply Subtype.ext
      simpa only [a, Submodule.coe_smul, Submodule.coe_sum,
        exteriorPower.ιMulti_apply_coe] using he
    rw [← ha, hsum]
    simpa only [norm_smul, Real.norm_eq_abs, norm_exteriorPower_simple] using
      (norm_sum_le Finset.univ (fun k => d k • exteriorPower.ιMulti ℝ p (w k)))
  exact le_antisymm (csInf_le ⟨_, hlower⟩ hmem)
    (le_csInf ⟨_, hmem⟩ hlower)

private lemma simpleNorm_append {p q : ℕ} (v : Fin p → V) (w : Fin q → V)
    (h : ∀ i j, inner ℝ (v i) (w j) = 0) :
    simpleNorm (Fin.append v w) = simpleNorm v * simpleNorm w := by
  classical
  let e : Fin p ⊕ Fin q ≃ Fin (p + q) := finSumFinEquiv
  have hblock : (Matrix.gram ℝ (Fin.append v w)).submatrix e e =
      Matrix.fromBlocks (Matrix.gram ℝ v) 0 0 (Matrix.gram ℝ w) := by
    ext i j
    have h' (i : Fin q) (j : Fin p) : inner ℝ (w i) (v j) = 0 :=
      (real_inner_comm _ _).trans (h j i)
    cases i <;> cases j <;>
      simp [e, Matrix.gram, Matrix.submatrix_apply, h, h']
  have hdet : (Matrix.gram ℝ (Fin.append v w)).det =
      (Matrix.gram ℝ v).det * (Matrix.gram ℝ w).det := by
    rw [← Matrix.det_submatrix_equiv_self e (Matrix.gram ℝ (Fin.append v w)),
      hblock, Matrix.det_fromBlocks_zero₂₁]
  have hnonneg : 0 ≤ (Matrix.gram ℝ v).det := by
    rw [← exteriorPower.inner_ιMulti_self, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  change Real.sqrt (Matrix.gram ℝ (Fin.append v w)).det =
    Real.sqrt (Matrix.gram ℝ v).det * Real.sqrt (Matrix.gram ℝ w).det
  rw [hdet, Real.sqrt_mul hnonneg]

end OMA.MassSimple

open OMA.MassSimple in
theorem OMA.solution : OMA.R_mo_364707_R1.H1 := by
  intro V _ _ _ S T h p q c d v w hv hw
  rw [smul_mul_assoc, mul_smul_comm, ← mul_smul, ExteriorAlgebra.ιMulti_mul_ιMulti,
    mass_simple, mass_simple, mass_simple, abs_mul,
    simpleNorm_append v w (fun i j => h.inner_eq (hv i) (hw j))]
  ring
