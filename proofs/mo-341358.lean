import OMAStatements.S_mo_341358
import Mathlib

namespace OMA_H_S
open OMA.S_mo_341358 Matrix

lemma skew_iff (p1 v1 p2 v2 : Fin 3 → ℝ) :
    IsSkew p1 v1 p2 v2 ↔ Matrix.det ![p2 - p1, v1, v2] ≠ 0 := by
  have h : Matrix.det ![p2 - p1, v1, v2] ≠ 0 ↔ LinearIndependent ℝ ![p2 - p1, v1, v2] := by
    rw [← isUnit_iff_ne_zero]
    exact ((Matrix.isUnit_iff_isUnit_det (Matrix.of ![p2 - p1, v1, v2])).symm.trans
      Matrix.linearIndependent_rows_iff_isUnit.symm)
  rw [h]
  constructor
  · rintro ⟨hd, hv⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp [Fin.sum_univ_three] at hg
    have hv' := LinearIndependent.pair_iff.mp hv
    have h0 : g 0 = 0 := by
      by_contra h0
      have : p1 + (-(g 1 / g 0)) • v1 ∈ affLine p1 v1 ∩ affLine p2 v2 := by
        refine ⟨⟨_, rfl⟩, g 2 / g 0, ?_⟩
        funext k
        have := congrFun hg k
        simp at this ⊢
        field_simp
        linear_combination -this
      rw [hd] at this
      exact this
    rw [h0, zero_smul, zero_add] at hg
    have := hv' _ _ hg
    intro i
    fin_cases i
    exacts [h0, this.1, this.2]
  · intro hl
    rw [Fintype.linearIndependent_iff] at hl
    constructor
    · rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨t, ht⟩, ⟨s, hs⟩⟩
      have := hl ![1, -t, s] (by
        funext k
        have a := congrFun ht k
        have b := congrFun hs k
        simp [Fin.sum_univ_three] at a b ⊢
        linear_combination a - b) 0
      simp at this
    · rw [LinearIndependent.pair_iff]
      intro s t hst
      have := hl ![0, s, t] (by simpa [Fin.sum_univ_three] using hst)
      exact ⟨by simpa using this 1, by simpa using this 2⟩

def q (σ : ℝ) : Fin 3 → Fin 3 → ℝ := ![![0,0,1], ![σ,0,0], ![0,1,0]]

lemma key (p v : Fin 3 → Fin 3 → ℝ) (hv : LinearIndependent ℝ v)
    (hs : ∀ i j : Fin 3, i ≠ j → IsSkew (p i) (v i) (p j) (v j)) :
    ∃ K : ℝ, K ≠ 0 ∧ ∀ σ : ℝ, σ ≠ 0 → ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ),
      A.det = σ * K ∧ ∀ i, (fun x => A.mulVec x + b) '' affLine (p i) (v i)
        = affLine (q σ i) (Pi.single i 1) := by
  set W : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of v)ᵀ with hW
  have hWu : IsUnit W.det := by
    rw [hW, det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_rows_iff_isUnit.mp hv
  set c : Fin 3 → Fin 3 → ℝ := fun i => W⁻¹.mulVec (p i) with hc
  have hWc : ∀ i, W.mulVec (c i) = p i := fun i => by
    simp [hc, mulVec_mulVec, mul_nonsing_inv _ hWu]
  have hWe : ∀ i, W.mulVec (Pi.single i 1) = v i := fun i => by
    funext k; simp [hW]
  have hiv : ∀ i, W⁻¹.mulVec (v i) = Pi.single i 1 := fun i => by
    rw [← hWe, mulVec_mulVec, nonsing_inv_mul _ hWu, one_mulVec]
  have hd : ∀ i j : Fin 3, i ≠ j →
      (Matrix.of ![c j - c i, Pi.single i 1, Pi.single j 1]).det ≠ 0 := by
    intro i j hij h
    have h1 := (skew_iff _ _ _ _).mp (hs i j hij)
    apply h1
    have : Matrix.of ![p j - p i, v i, v j] =
        Matrix.of ![c j - c i, Pi.single i 1, Pi.single j 1] * Wᵀ := by
      ext a k
      rw [mul_apply_eq_vecMul, vecMul_transpose]
      fin_cases a
      · change p j k - p i k = (W.mulVec (c j - c i)) k
        simp [mulVec_sub, hWc]
      · change v i k = (W.mulVec (Pi.single i 1)) k
        rw [hWe]
      · change v j k = (W.mulVec (Pi.single j 1)) k
        rw [hWe]
    change (Matrix.of ![p j - p i, v i, v j]).det = 0
    rw [this, det_mul, h, zero_mul]
  have d0 : c 1 0 - c 2 0 ≠ 0 := by
    have := hd 1 2 (by decide)
    simp [det_fin_three] at this
    intro h; apply this; linarith
  have d1 : c 2 1 - c 0 1 ≠ 0 := by
    have := hd 2 0 (by decide)
    simp [det_fin_three] at this
    intro h; apply this; linarith
  have d2 : c 0 2 - c 1 2 ≠ 0 := by
    have := hd 0 1 (by decide)
    simp [det_fin_three] at this
    intro h; apply this; linarith
  refine ⟨(c 1 0 - c 2 0)⁻¹ * (c 2 1 - c 0 1)⁻¹ * (c 0 2 - c 1 2)⁻¹ * (W.det)⁻¹, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero d0) (inv_ne_zero d1)) (inv_ne_zero d2))
      (inv_ne_zero hWu.ne_zero)
  intro σ hσ
  set l : Fin 3 → ℝ := ![σ / (c 1 0 - c 2 0), 1 / (c 2 1 - c 0 1), 1 / (c 0 2 - c 1 2)] with hl
  set b : Fin 3 → ℝ := ![-(l 0 * c 2 0), -(l 1 * c 0 1), -(l 2 * c 1 2)] with hb
  have hl0 : ∀ i, l i ≠ 0 := by
    intro i; fin_cases i <;> simp [hl, hσ, d0, d1, d2]
  refine ⟨diagonal l * W⁻¹, b, ?_, ?_⟩
  · rw [det_mul, det_diagonal, det_nonsing_inv, Ring.inverse_eq_inv', Fin.prod_univ_three]
    simp [hl]; ring
  intro i
  have hf : ∀ t : ℝ, (diagonal l * W⁻¹).mulVec (p i + t • v i) + b
      = q σ i + (l i * c i i + b i + t * l i) • Pi.single i 1 := by
    intro t
    have e : W⁻¹.mulVec (p i) = c i := rfl
    rw [← mulVec_mulVec, mulVec_add, mulVec_smul, hiv, e]
    funext k
    rw [Pi.add_apply, mulVec_diagonal]
    have e0 : l 0 * (c 1 0 - c 2 0) = σ := by simp [hl]; field_simp
    have e1 : l 1 * (c 2 1 - c 0 1) = 1 := by simp [hl]; field_simp
    have e2 : l 2 * (c 0 2 - c 1 2) = 1 := by simp [hl]; field_simp
    have b0 : b 0 = -(l 0 * c 2 0) := rfl
    have b1 : b 1 = -(l 1 * c 0 1) := rfl
    have b2 : b 2 = -(l 2 * c 1 2) := rfl
    fin_cases i <;> fin_cases k <;> simp [q, b0, b1, b2] <;>
      first | ring1 | linear_combination e0 | linear_combination e1 | linear_combination e2
  ext x
  constructor
  · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
    exact ⟨_, hf t⟩
  · rintro ⟨s, rfl⟩
    refine ⟨p i + ((s - (l i * c i i + b i)) / l i) • v i, ⟨_, rfl⟩, ?_⟩
    have := hl0 i
    simp only [hf]
    congr 2
    field_simp
    ring

lemma std_eq (i : Fin 3) : stdLine i = affLine (q 1 i) (Pi.single i 1) := by
  fin_cases i <;> simp only [stdLine, q] <;> congr 1 <;> funext k <;> fin_cases k <;> simp

lemma mir_eq (i : Fin 3) : mirrorLine i = affLine (q (-1) i) (Pi.single i 1) := by
  fin_cases i <;> simp only [mirrorLine, q] <;> congr 1 <;> funext k <;> fin_cases k <;> simp

lemma no (A : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3))
    (hA : 0 < A.det) (h : ∀ i : Fin 3, (fun x => A.mulVec x + b) '' stdLine i = mirrorLine (σ i)) : False := by
  have hm : ∀ i (t : ℝ), ∀ j, j ≠ σ i →
      (A.mulVec (q 1 i + t • Pi.single i 1) + b) j = q (-1) (σ i) j := by
    intro i t j hj
    have : A.mulVec (q 1 i + t • Pi.single i 1) + b ∈ mirrorLine (σ i) := by
      rw [← h i, std_eq]
      exact ⟨_, ⟨t, rfl⟩, rfl⟩
    rw [mir_eq] at this
    obtain ⟨s, hs⟩ := this
    rw [hs]
    simp [hj]
  have hp : ∀ i j, j ≠ σ i → (A.mulVec (q 1 i)) j + b j = q (-1) (σ i) j := by
    intro i j hj
    simpa using hm i 0 j hj
  have hc : ∀ i j, j ≠ σ i → A j i = 0 := by
    intro i j hj
    have a := hm i 1 j hj
    rw [one_smul, mulVec_add, Pi.add_apply, Pi.add_apply, mulVec_single_one] at a
    have := hp i j hj
    simp only [col_apply] at a
    linarith
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  have p0 := hp 0
  have p1 := hp 1
  have p2 := hp 2
  generalize σ 0 = x at *
  generalize σ 1 = y at *
  generalize σ 2 = z at *
  rw [det_fin_three] at hA
  fin_cases x <;> fin_cases y <;> fin_cases z <;> (try exact absurd rfl h01) <;>
    (try exact absurd rfl h02) <;> (try exact absurd rfl h12) <;>
    simp [Fin.forall_fin_succ, q, mulVec, dotProduct, Fin.sum_univ_three] at c0 c1 c2 p0 p1 p2 <;>
    obtain ⟨u1, u2⟩ := c0 <;> obtain ⟨u3, u4⟩ := c1 <;> obtain ⟨u5, u6⟩ := c2 <;>
    obtain ⟨w1, w2⟩ := p0 <;> obtain ⟨w3, w4⟩ := p1 <;> obtain ⟨w5, w6⟩ := p2 <;>
    simp [u1, u2, u3, u4, u5, u6] at hA w1 w2 w3 w4 w5 w6 <;>
    (try rw [eq_sub_of_add_eq w1] at hA) <;>
    (try rw [eq_sub_of_add_eq w2] at hA) <;>
    (try rw [eq_sub_of_add_eq w3] at hA) <;>
    (try rw [eq_sub_of_add_eq w4] at hA) <;>
    (try rw [eq_sub_of_add_eq w5] at hA) <;>
    (try rw [eq_sub_of_add_eq w6] at hA) <;>
    (try rw [w1] at hA) <;>
    (try rw [w2] at hA) <;>
    (try rw [w3] at hA) <;>
    (try rw [w4] at hA) <;>
    (try rw [w5] at hA) <;>
    (try rw [w6] at hA) <;>
    norm_num at hA

end OMA_H_S

open OMA.S_mo_341358 OMA_H_S Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_341358.main := by
  refine ⟨fun p1 v1 p2 v2 _ _ => skew_iff _ _ _ _, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of ![![(1:ℝ), 0, 0], ![0, 1, 0], ![0, 0, 1]])
      simp [det_fin_three]
    all_goals
      rw [skew_iff]
      refine (det_fin_three _).trans_ne ?_
      norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · intro p v hv hs
    obtain ⟨K, hK, h⟩ := key p v hv hs
    obtain ⟨A, b, hA, hi⟩ := h 1 one_ne_zero
    have : A.det ≠ 0 := by rw [hA]; simpa using hK
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A this, b, fun i => ?_⟩
    rw [std_eq]; exact hi i
  · intro p v hv hs
    obtain ⟨K, hK, h⟩ := key p v hv hs
    rcases lt_or_gt_of_ne hK with hn | hp
    · obtain ⟨A, b, hA, hi⟩ := h (-1) (by norm_num)
      have : 0 < A.det := by rw [hA]; linarith
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A this.ne', b, this, Or.inr fun i => ?_⟩
      rw [mir_eq]; exact hi i
    · obtain ⟨A, b, hA, hi⟩ := h 1 one_ne_zero
      have : 0 < A.det := by rw [hA]; linarith
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A this.ne', b, this, Or.inl fun i => ?_⟩
      rw [std_eq]; exact hi i
  · rintro ⟨A, b, σ, hA, h⟩
    exact no A.1 b σ hA h
