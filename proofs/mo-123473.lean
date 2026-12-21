import OMAStatements.S_mo_123473
import Mathlib

namespace OMA.P_mo_123473

open scoped BigOperators
open OMA.S_mo_123473

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_nonneg_of_row_dominance (M : Matrix ι ι ℝ)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖M i j‖ ≤ M i i) : 0 ≤ M.det := by
  let f (t : ℝ) := (t • M + (1 - t) • (1 : Matrix ι ι ℝ)).det
  have hpath : Continuous (fun t : ℝ => t • M + (1 - t) • (1 : Matrix ι ι ℝ)) := by
    fun_prop
  have hcont : Continuous f := hpath.matrix_det
  have h0 : f 0 = 1 := by simp [f]
  have h1 : f 1 = M.det := by simp [f]
  by_contra! hneg
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by
    rw [h0, h1]
    exact ⟨hneg.le, zero_le_one⟩
  obtain ⟨t, ht, hzero⟩ :=
    intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hcont.continuousOn hmem
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
    rintro rfl
    rw [h1] at hzero
    exact hneg.ne hzero)
  let N := t • M + (1 - t) • (1 : Matrix ι ι ℝ)
  refine det_ne_zero_of_sum_row_lt_diag (A := N) (fun i => ?_) hzero
  have hdiag : N i i = t * M i i + (1 - t) := by
    simp [N, Matrix.add_apply, Matrix.smul_apply]
  calc
    ∑ j ∈ Finset.univ.erase i, ‖N i j‖ =
        t * ∑ j ∈ Finset.univ.erase i, ‖M i j‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [N, Matrix.add_apply, Matrix.smul_apply, hij, norm_mul,
        Real.norm_of_nonneg ht.1]
    _ ≤ t * M i i := mul_le_mul_of_nonneg_left (hdom i) ht.1
    _ < ‖N i i‖ := by
      rw [hdiag]
      exact (by linarith : t * M i i < t * M i i + (1 - t)).trans_le
        (Real.le_norm_self _)

private theorem principal_minor_nonneg (L : Matrix ι ι ℝ)
    (hoff : ∀ i j, i ≠ j → L i j ≤ 0) (hrow : ∀ i, ∑ j, L i j = 0)
    (s : Finset ι) : 0 ≤ (L.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  apply det_nonneg_of_row_dominance
  intro i
  change ∑ j ∈ Finset.univ.erase i, ‖L i.val j.val‖ ≤ L i.val i.val
  have hnorm : ∀ j ∈ Finset.univ.erase i, ‖L i.val j.val‖ = -L i.val j.val := by
    intro j hj
    apply Real.norm_of_nonpos
    exact hoff _ _ (fun h => (Finset.ne_of_mem_erase hj).symm (Subtype.ext h))
  rw [Finset.sum_congr rfl hnorm]
  let emb : s ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have hsubset : (Finset.univ.erase i).map emb ⊆ Finset.univ.erase i.val := by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_erase.mpr
      ⟨fun h => Finset.ne_of_mem_erase ha (Subtype.ext h), Finset.mem_univ _⟩
  calc
    ∑ j ∈ Finset.univ.erase i, -L i.val j.val ≤
        ∑ j ∈ Finset.univ.erase i.val, -L i.val j := by
      calc
        _ = ∑ j ∈ (Finset.univ.erase i).map emb, -L i.val j :=
          (Finset.sum_map (Finset.univ.erase i) emb (fun j => -L i.val j)).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubset
          (fun j hj _ => neg_nonneg.mpr (hoff _ _ (Finset.ne_of_mem_erase hj).symm))
    _ = L i.val i.val := by
      rw [Finset.sum_neg_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ i.val), hrow]
      ring

private theorem spectralSum_eq_sum_minors (L : Matrix ι ι ℝ)
    (k : ℕ) (hk : k ≤ Fintype.card ι) :
    spectralSum L k = ∑ s ∈ Finset.univ.powersetCard k,
      (L.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  let B := L.map (algebraMap ℝ ℂ)
  have hv := Polynomial.coeff_eq_esymm_roots_of_splits
    (IsAlgClosed.splits B.charpoly) (k := Fintype.card ι - k)
    (by rw [B.charpoly_natDegree_eq_dim]; exact Nat.sub_le _ _)
  rw [B.charpoly_monic.leadingCoeff, B.charpoly_natDegree_eq_dim,
    Nat.sub_sub_self hk, one_mul] at hv
  have hc := Matrix.charpoly_coeff_eq_sum_minors L k hk
  have hmap : B.charpoly = L.charpoly.map (algebraMap ℝ ℂ) := L.charpoly_map _
  rw [hmap, Polynomial.coeff_map, hc, map_mul, map_pow, map_neg, map_one] at hv
  have hroots := mul_left_cancel₀ (pow_ne_zero k (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0))) hv
  rw [← hmap] at hroots
  simpa [spectralSum, B] using congrArg Complex.re hroots.symm

private theorem scaled_minor (L : Matrix ι ι ℝ) (d : ι → ℝ) (s : Finset ι) :
    ((Matrix.diagonal d * L).submatrix (Subtype.val : s → ι) Subtype.val).det =
      (∏ i : s, d i.val) * (L.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  have h : (Matrix.diagonal d * L).submatrix (Subtype.val : s → ι) Subtype.val =
      Matrix.diagonal (fun i : s => d i.val) * L.submatrix Subtype.val Subtype.val := by
    ext
    simp [Matrix.diagonal_mul]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]

theorem comparison (L : Matrix ι ι ℝ) (d : ι → ℝ) (l u : ℝ)
    (hoff : ∀ i j, i ≠ j → L i j ≤ 0) (hrow : ∀ i, ∑ j, L i j = 0)
    (hl : 0 < l) (hd : ∀ i, l ≤ d i ∧ d i ≤ u) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    l ^ k * spectralSum L k ≤ spectralSum (Matrix.diagonal d * L) k ∧
      spectralSum (Matrix.diagonal d * L) k ≤ u ^ k * spectralSum L k := by
  rw [spectralSum_eq_sum_minors L k hk, spectralSum_eq_sum_minors _ k hk]
  simp_rw [Finset.mul_sum, scaled_minor]
  have hfactor : ∀ s ∈ (Finset.univ : Finset ι).powersetCard k,
      l ^ k ≤ (∏ i : s, d i.val) ∧ (∏ i : s, d i.val) ≤ u ^ k := by
    intro s hs
    have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    constructor
    · have hprod : (∏ _i : s, l) ≤ ∏ i : s, d i.val :=
        Finset.prod_le_prod (fun _ _ => hl.le) (fun i _ => (hd i.val).1)
      simpa [hcard] using hprod
    · have hprod : (∏ i : s, d i.val) ≤ ∏ _i : s, u :=
        Finset.prod_le_prod (fun i _ => hl.le.trans (hd i.val).1)
          (fun i _ => (hd i.val).2)
      simpa [hcard] using hprod
  constructor
  · exact Finset.sum_le_sum fun s hs =>
      mul_le_mul_of_nonneg_right (hfactor s hs).1 (principal_minor_nonneg L hoff hrow s)
  · exact Finset.sum_le_sum fun s hs =>
      mul_le_mul_of_nonneg_right (hfactor s hs).2 (principal_minor_nonneg L hoff hrow s)

end OMA.P_mo_123473

theorem OMA.solution : type_of% @OMA.S_mo_123473.main := by
  intro ι _ _ _ L d l u hoff hrow _hconn hl hd k hk
  exact OMA.P_mo_123473.comparison L d l u hoff hrow hl hd k hk
