import OMAStatements.S_mo_201867
import Mathlib

open Matrix

namespace OMA.P201867

theorem col_bound {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) (hQ : Qᵀ * Q = 1) (b j : Fin k) :
    |Q b j| ≤ 1 := by
  have h := congrFun (congrFun hQ j) j
  rw [mul_apply, one_apply_eq] at h
  simp only [transpose_apply] at h
  have : Q b j * Q b j ≤ ∑ c, Q c j * Q c j :=
    Finset.single_le_sum (f := fun c => Q c j * Q c j) (fun c _ => mul_self_nonneg _)
      (Finset.mem_univ b)
  rw [h] at this
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem DQ_bound {n k : ℕ} (D : Matrix (Fin n) (Fin k) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (hQ : Qᵀ * Q = 1) (i : Fin n) (j : Fin k) : |(D * Q) i j| ≤ ∑ a, ∑ b, |D a b| := by
  rw [mul_apply]
  calc |∑ b, D i b * Q b j| ≤ ∑ b, |D i b * Q b j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, |D i b| := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul]
        have := col_bound Q hQ b j
        nlinarith [abs_nonneg (D i b), abs_nonneg (Q b j)]
    _ ≤ ∑ a, ∑ b, |D a b| :=
        Finset.single_le_sum (f := fun a => ∑ b, |D a b|)
          (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i)

theorem dot_U {k : ℕ} (U : Matrix (Fin k) (Fin k) ℝ) (hU : Uᵀ * U = 1) (x y : Fin k → ℝ) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hU, vecMul_one]

theorem frob {n k : ℕ} (D : Matrix (Fin n) (Fin k) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (hQ : Qᵀ * Q = 1) : ∑ i, ∑ j, ((D * Q) i j) ^ 2 = ∑ a, ∑ b, (D a b) ^ 2 := by
  have hQ' : Qᵀᵀ * Qᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hQ
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := dot_U Qᵀ hQ' (D i) (D i)
  have e : ∀ j, (D * Q) i j = (Qᵀ *ᵥ D i) j := by
    intro j; simp [mul_apply, mulVec, dotProduct, mul_comm]
  simp only [e, sq]
  simpa [dotProduct] using h

end OMA.P201867

open Matrix OMA.P201867 in
theorem OMA.solution : type_of% @OMA.S_mo_201867.main := by
  intro n k _ D
  set B : ℝ := (∑ a, ∑ b, (D a b) ^ 2) + (∑ a, ∑ b, |D a b|) + 1 with hB
  have hS2 : 0 ≤ ∑ a, ∑ b, (D a b) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hS1 : 0 ≤ ∑ a, ∑ b, |D a b| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  let K : Set (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) :=
    (⋂ i, ⋂ j, ⋂ i', ⋂ j', ⋂ (_ : ((i : Fin n).val : ℤ) - (j : Fin k).val =
        ((i' : Fin n).val : ℤ) - (j' : Fin k).val), {p | p.1 i j = p.1 i' j'}) ∩
      (⋂ i, ⋂ j, {p | |p.1 i j| ≤ B}) ∩ {p | p.2ᵀ * p.2 = 1}
  have hmemK : ∀ p, p ∈ K ↔ OMA.S_mo_201867.Toeplitz p.1 ∧ (∀ i j, |p.1 i j| ≤ B) ∧
      OMA.S_mo_201867.Orthogonal p.2 := by
    intro p
    simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq,
      OMA.S_mo_201867.Toeplitz, OMA.S_mo_201867.Orthogonal]
    tauto
  have hclosed : IsClosed K := by
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun i' =>
        isClosed_iInter fun j' => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (by fun_prop) continuous_const
    · exact isClosed_eq (continuous_snd.matrix_transpose.matrix_mul continuous_snd) continuous_const
  have hbox : IsCompact ((Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin k =>
      Set.Icc (-B) B) ×ˢ (Set.pi Set.univ fun _ : Fin k => Set.pi Set.univ fun _ : Fin k =>
      Set.Icc (-1 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub : K ⊆ (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin k =>
      Set.Icc (-B) B) ×ˢ (Set.pi Set.univ fun _ : Fin k => Set.pi Set.univ fun _ : Fin k =>
      Set.Icc (-1 : ℝ) 1) := by
    intro p hp
    rw [hmemK] at hp
    refine ⟨fun i _ j _ => abs_le.mp (hp.2.1 i j), fun i _ j _ => abs_le.mp (col_bound _ hp.2.2 i j)⟩
  have hK : IsCompact K := hbox.of_isClosed_subset hclosed hsub
  have hcont : Continuous (fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ =>
      OMA.S_mo_201867.loss D p.1 p.2) := by
    unfold OMA.S_mo_201867.loss
    simp only [mul_apply]
    fun_prop
  have h0K : ((0 : Matrix (Fin n) (Fin k) ℝ), (1 : Matrix (Fin k) (Fin k) ℝ)) ∈ K := by
    rw [hmemK]
    refine ⟨fun _ _ _ _ _ => rfl, fun i j => by simp; linarith, by simp [OMA.S_mo_201867.Orthogonal]⟩
  obtain ⟨⟨T, Q⟩, hmem, hmin⟩ := hK.exists_isMinOn ⟨_, h0K⟩ hcont.continuousOn
  have hmem' := (hmemK _).mp hmem
  refine ⟨T, Q, hmem'.1, hmem'.2.2, hmem'.2.1, col_bound Q hmem'.2.2, ?_⟩
  intro U V hU hV
  by_cases hUb : ∀ i j, |U i j| ≤ B
  · exact isMinOn_iff.mp hmin (U, V) ((hmemK _).mpr ⟨hU, hUb, hV⟩)
  · push Not at hUb
    obtain ⟨i, j, hij⟩ := hUb
    have h0 := isMinOn_iff.mp hmin ((0 : Matrix (Fin n) (Fin k) ℝ), Q)
      ((hmemK _).mpr ⟨fun _ _ _ _ _ => rfl, fun i j => by simp; linarith, hmem'.2.2⟩)
    have h0' : OMA.S_mo_201867.loss D 0 Q = ∑ a, ∑ b, (D a b) ^ 2 := by
      unfold OMA.S_mo_201867.loss
      rw [← frob D Q hmem'.2.2]
      simp [neg_sq]
    have hL : (U i j - (D * V) i j) ^ 2 ≤ OMA.S_mo_201867.loss D U V := by
      unfold OMA.S_mo_201867.loss
      refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (U a b - (D * V) a b) ^ 2)
        (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun b => (U i b - (D * V) i b) ^ 2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ j)
    have hDV := DQ_bound D V hV i j
    have habs : (∑ a, ∑ b, (D a b) ^ 2) + 1 ≤ |U i j - (D * V) i j| := by
      have := abs_sub_abs_le_abs_sub (U i j) ((D * V) i j)
      linarith
    have hsq : (U i j - (D * V) i j) ^ 2 = |U i j - (D * V) i j| ^ 2 := (sq_abs _).symm
    show OMA.S_mo_201867.loss D T Q ≤ OMA.S_mo_201867.loss D U V
    nlinarith
