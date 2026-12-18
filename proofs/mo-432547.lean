import OMAStatements.S_mo_432547

/-
In dimension two, small matrices form a family stable under brackets.
Adjoin matrices near the identity whose powers tend to zero. For any
proposed basis, a rescaled conjugate of a diagonal matrix yields a member
with first diagonal entry one in that basis.
-/

open Filter Matrix
open scoped Topology Matrix.Norms.Operator

namespace LieSetExample

private abbrev M := Matrix (Fin 2) (Fin 2) ℝ

private def decays (A : M) : Prop := Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 0)

-- The noncentral part of each member has small operator norm.
private def family : Set M :=
  {A | decays A ∧ ∃ U : M, ‖U‖ ≤ 1 / 2 ∧ (A = U ∨ A = 1 + U)}

private lemma bracket_mem (A : M) (hA : A ∈ family) (B : M) (hB : B ∈ family) :
    A * B - B * A ∈ family := by
  obtain ⟨_, U, hU, hAU⟩ := hA
  obtain ⟨_, V, hV, hBV⟩ := hB
  have hUV : ‖U‖ * ‖V‖ ≤ (1 / 2 : ℝ) * (1 / 2) :=
    mul_le_mul hU hV (norm_nonneg _) (by norm_num)
  have bound : ‖U * V - V * U‖ ≤ 1 / 2 := by
    calc
      _ ≤ ‖U * V‖ + ‖V * U‖ := norm_sub_le _ _
      _ ≤ ‖U‖ * ‖V‖ + ‖V‖ * ‖U‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 / 2 := by linarith [mul_comm ‖V‖ ‖U‖]
  have eq : A * B - B * A = U * V - V * U := by
    rcases hAU with rfl | rfl <;> rcases hBV with rfl | rfl <;> noncomm_ring
  rw [eq]
  exact ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one (lt_of_le_of_lt bound (by norm_num)),
    _, bound, Or.inl rfl⟩

private noncomputable def basis : Mˣ :=
  ⟨!![2, 1; 1, 1], !![1, -1; -1, 2], by norm_num; exact one_fin_two.symm, by norm_num; exact one_fin_two.symm⟩

private noncomputable def D : M := diagonal ![1, 2]

private lemma diag_decay (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 4) : decays (1 - t • D) := by
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  have eq : (1 : M) - t • D = diagonal ![1 - t, 1 - 2*t] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D] <;> ring
  rw [eq, linfty_opNorm_diagonal, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)]
  intro i
  fin_cases i <;> simp [Real.norm_eq_abs, abs_lt] <;> constructor <;> linarith

private lemma conjugate_affine (u : Mˣ) (t : ℝ) (X : M) :
    (↑u : M) * (1 - t • X) * ↑u⁻¹ = 1 - t • ((↑u : M) * X * ↑u⁻¹) := by
  simp only [mul_sub, sub_mul, mul_one, Units.mul_inv, mul_smul_comm, smul_mul_assoc]

private lemma conjugate_decay (u : Mˣ) {X : M} (hX : decays X) :
    decays ((↑u : M) * X * ↑u⁻¹) := by
  unfold decays at *
  simp only [Units.conj_pow]
  simpa using ((tendsto_const_nhds (x := (↑u : M))).mul hX).mul
    (tendsto_const_nhds (x := (↑u⁻¹ : M)))

private lemma obstruction (P : Mˣ) :
    ∃ A ∈ family, ((↑P : M) * A * ↑P⁻¹) 0 0 = 1 := by
  let T : M := (↑basis : M) * D * ↑basis⁻¹
  have hT : T 0 0 = 0 := by
    change ((!![2, 1; 1, 1] : M) * D * (!![1, -1; -1, 2] : M) : M) 0 0 = 0
    norm_num [D, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]
  let B : M := (↑P⁻¹ : M) * T * ↑P
  let t : ℝ := 1 / (4 * (1 + ‖B‖))
  have den : 0 < 4 * (1 + ‖B‖) := by positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t ≤ 1 / 4 := by
    change 1 / (4 * (1 + ‖B‖)) ≤ _
    rw [div_le_iff₀ den]
    linarith [norm_nonneg B]
  have small : ‖-(t • B)‖ ≤ 1 / 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    change 1 / (4 * (1 + ‖B‖)) * ‖B‖ ≤ _
    rw [div_mul_eq_mul_div, div_le_iff₀ den]
    linarith [norm_nonneg B]
  have h1 : decays (1 - t • T) := by
    rw [show (1 : M) - t • T = (↑basis : M) * (1 - t • D) * ↑basis⁻¹ from
      (conjugate_affine basis t D).symm]
    exact conjugate_decay _ (diag_decay t ht ht')
  have h2 : decays (1 - t • B) := by
    have h := conjugate_decay P⁻¹ h1
    rw [conjugate_affine] at h
    simpa [B] using h
  refine ⟨1 - t • B, ⟨h2, -(t • B), small, Or.inr (sub_eq_add_neg _ _)⟩, ?_⟩
  rw [conjugate_affine]
  have undo : (↑P : M) * B * ↑P⁻¹ = T := by
    simp [B, mul_assoc]
  rw [undo]
  simp [Matrix.sub_apply, Matrix.smul_apply, hT]

end LieSetExample

open LieSetExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432547.main) := by
  intro allFamilies
  obtain ⟨P, hp⟩ := allFamilies 2 family (by
    intro A hA v
    have hc : Continuous (fun X : M => X.mulVec v) :=
      continuous_id.matrix_mulVec continuous_const
    simpa only [Function.comp_def, zero_mulVec] using (hc.tendsto (0 : M)).comp hA.1) bracket_mem
  obtain ⟨A, hA, h⟩ := obstruction P
  have impossible := hp A hA 0 0 le_rfl
  rw [h] at impossible
  norm_num at impossible
