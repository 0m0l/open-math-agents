import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1
/- References:
open-math-agents contributors, lemma p514 (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R2.H1.R1.H1.R4.H2.R1.H2.R1.H1.lean
-/

open EuclideanGeometry MvPolynomial
open scoped Classical Affine

namespace Erdos101LinearZero
lemma affine_form {F : MvPolynomial (Fin 2) ℝ} (hd : F.totalDegree ≤ 1) :
    ∃ a b c : ℝ, F = C c + C a * X 0 + C b * X 1 := by
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hu : u ≠ 0 := by simp [u]
  have hv : v ≠ 0 := by simp [v]
  have huv : u ≠ v := by
    intro he
    have := DFunLike.congr_fun he 0
    simp [u, v] at this
  refine ⟨F.coeff u, F.coeff v, F.coeff 0, ?_⟩
  apply MvPolynomial.ext
  intro w
  rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial]
  simp only [C_apply, coeff_add, coeff_monomial]
  change F.coeff w = (if 0 = w then F.coeff 0 else 0) +
    (if u = w then F.coeff u else 0) + (if v = w then F.coeff v else 0)
  by_cases h0 : w = 0
  · simp [h0, hu, hv]
  by_cases h1 : w = u
  · simp [h1, hu.symm, huv.symm]
  by_cases h2 : w = v
  · simp [h2, hv.symm, huv]
  simp only [if_neg (Ne.symm h0), if_neg (Ne.symm h1), if_neg (Ne.symm h2), add_zero]
  by_contra hne
  have he := (le_totalDegree (mem_support_iff.mpr hne)).trans hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at he
  have hcases : (w 0 = 0 ∧ w 1 = 0) ∨ (w 0 = 1 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 1 = 1) := by omega
  rcases hcases with h | h | h
  · apply h0
    ext i
    fin_cases i <;> simp [h]
  · apply h1
    ext i
    fin_cases i <;> simp [u, h]
  · apply h2
    ext i
    fin_cases i <;> simp [v, h]

end Erdos101LinearZero

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1.H2 := by
  classical
  intro f _ hd p hp
  obtain ⟨a, b, c, rfl⟩ := Erdos101LinearZero.affine_form hd
  simp only [map_add, map_mul, eval_C, eval_X] at hp ⊢
  obtain ⟨u, v, hne, hdir⟩ :
      ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ a * u + b * v = 0 := by
    by_cases ha : a = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha]⟩
    · exact ⟨-b, a, Or.inr ha, by ring⟩
  let y : ℝ² := !₂[p 0 + u, p 1 + v]
  have hy0 : y 0 = p 0 + u := by simp [y]
  have hy1 : y 1 = p 1 + v := by simp [y]
  refine ⟨p, y, ?_, left_mem_affineSpan_pair ℝ p y, ?_⟩
  · intro h
    have h0 := congrArg (fun z : ℝ² => z 0) h
    have h1 := congrArg (fun z : ℝ² => z 1) h
    change p 0 = y 0 at h0
    change p 1 = y 1 at h1
    rw [hy0] at h0
    rw [hy1] at h1
    rcases hne with hu | hv
    · exact hu (by linarith)
    · exact hv (by linarith)
  · intro q hq
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, hy0, hy1]
    linear_combination hp + t * hdir
