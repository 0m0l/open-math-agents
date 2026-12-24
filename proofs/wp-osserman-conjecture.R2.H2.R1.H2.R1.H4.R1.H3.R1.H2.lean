import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H3_R1_H2

open Matrix
open scoped BigOperators
open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H3_R1

private abbrev V := Fin 4 → ℝ
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

private def next (i : Fin 3) : Fin 3 := i + 1

private def gap (μ : Fin 3 → ℝ) (i : Fin 3) : ℝ := μ (next i) - μ (next (next i))

private def gapProduct (μ : Fin 3 → ℝ) : ℝ := gap μ 0 * gap μ 1 * gap μ 2

private def QuaternionFrame (J : Fin 3 → Mat) : Prop :=
  (∀ i, (J i).transpose = -J i) ∧ (∀ i, J i * J i = -1) ∧
  (∀ i j, i ≠ j → J i * J j = -(J j * J i)) ∧
  (∀ i, J i * J (next i) = J (next (next i)))

private def curvatureEquation (μ : Fin 3 → ℝ) (J : Fin 3 → Mat) (b : V) (S : Mat) (i : Fin 3) :
    Prop :=
  let j := next i
  let k := next j
  (gap μ i)⁻¹ • (J i * S + S.transpose * J i) +
    (4 * (gap μ j)⁻¹ * (gap μ k)⁻¹) •
      (vecMulVec (J k *ᵥ b) (J j *ᵥ b) - vecMulVec (J j *ᵥ b) (J k *ᵥ b)) =
    μ i • J i

private lemma gap_ne (μ : Fin 3 → ℝ) (hm : Function.Injective μ) (i : Fin 3) :
    gap μ i ≠ 0 := by
  intro h
  have hne : ∀ j : Fin 3, next j ≠ next (next j) := by decide +kernel
  exact hne i (hm (sub_eq_zero.mp h))

private lemma sum_gap (μ : Fin 3 → ℝ) : gap μ 0 + gap μ 1 + gap μ 2 = 0 := by
  change (μ 1 - μ 2) + (μ 2 - μ 0) + (μ 0 - μ 1) = 0
  ring

private lemma weighted_gap (μ : Fin 3 → ℝ) :
    μ 0 * gap μ 0 + μ 1 * gap μ 1 + μ 2 * gap μ 2 = 0 := by
  change μ 0 * (μ 1 - μ 2) + μ 1 * (μ 2 - μ 0) + μ 2 * (μ 0 - μ 1) = 0
  ring



private lemma next_three (i : Fin 3) : next (next (next i)) = i := by
  have h : ∀ i : Fin 3, next (next (next i)) = i := by decide +kernel
  exact h i

private lemma next_ne (i : Fin 3) : i ≠ next i := by
  have h : ∀ i : Fin 3, i ≠ next i := by decide +kernel
  exact h i

private lemma perm_gaps (μ : Fin 3 → ℝ) (i : Fin 3) :
    gap μ i * gap μ (next i) * gap μ (next (next i)) = gapProduct μ := by
  fin_cases i
  · rfl
  · change gap μ 1 * gap μ 2 * gap μ 0 = gap μ 0 * gap μ 1 * gap μ 2
    ring
  · change gap μ 2 * gap μ 0 * gap μ 1 = gap μ 0 * gap μ 1 * gap μ 2
    ring

private lemma skew_dot {A : Mat} (hA : A.transpose = -A) (u w : V) :
    A *ᵥ u ⬝ᵥ w = -(u ⬝ᵥ A *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec,
    neg_dotProduct, neg_neg]

private lemma skew_self {A : Mat} (hA : A.transpose = -A) (u : V) :
    u ⬝ᵥ A *ᵥ u = 0 := by
  have h := skew_dot hA u u
  rw [dotProduct_comm] at h
  linarith

private lemma orth {J : Fin 3 → Mat} (hJ : QuaternionFrame J) (u : V) (s t : Fin 3) :
    J s *ᵥ u ⬝ᵥ J t *ᵥ u = if s = t then u ⬝ᵥ u else 0 := by
  rw [skew_dot (hJ.1 s), Matrix.mulVec_mulVec]
  split_ifs with h
  · subst h
    rw [hJ.2.1, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, neg_neg]
  · rw [skew_self, neg_zero]
    rw [Matrix.transpose_mul, hJ.1, hJ.1, neg_mul_neg, hJ.2.2.1 s t h, neg_neg]

private def rows (J : Fin 3 → Mat) (u : V) : Matrix (Option (Fin 3)) (Fin 4) ℝ :=
  fun o => o.elim u (fun s => J s *ᵥ u)

private lemma rows_mul {J : Fin 3 → Mat} (hJ : QuaternionFrame J) (u : V) :
    rows J u * (rows J u).transpose = (u ⬝ᵥ u) • 1 := by
  ext o p
  change rows J u o ⬝ᵥ rows J u p = ((u ⬝ᵥ u) • (1 : Matrix (Option (Fin 3)) _ ℝ)) o p
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  cases o <;> cases p <;> simp [rows, orth hJ u, skew_self (hJ.1 _), dotProduct_comm u,
    mul_ite]
  rw [dotProduct_comm]
  exact skew_self (hJ.1 _) u

private lemma rows_mul_rev {J : Fin 3 → Mat} (hJ : QuaternionFrame J) {u : V}
    (hu : u ⬝ᵥ u ≠ 0) :
    (rows J u).transpose * rows J u = (u ⬝ᵥ u) • 1 := by
  let q := u ⬝ᵥ u
  let B := rows J u
  have h : B * (q⁻¹ • B.transpose) = 1 := by
    rw [Matrix.mul_smul, rows_mul hJ, smul_smul, inv_mul_cancel₀ hu, one_smul]
  have h' := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp))).1 h
  have h'' := congrArg (fun M : Mat => q • M) h'
  have hq : q * q⁻¹ = 1 := mul_inv_cancel₀ hu
  simp only [Matrix.smul_mul, smul_smul, hq, one_smul] at h''
  exact h''

private lemma trace_in_frame {J : Fin 3 → Mat} (hJ : QuaternionFrame J) (S : Mat) {b : V}
    (hb : b ⬝ᵥ b ≠ 0) :
    (b ⬝ᵥ b) * S.trace = (S *ᵥ b ⬝ᵥ b) + ∑ i, (S *ᵥ (J i *ᵥ b) ⬝ᵥ J i *ᵥ b) := by
  let B := rows J b
  have hl : (B * (S * B.transpose)).trace = (b ⬝ᵥ b) * S.trace := by
    have hh : B.transpose * B = (b ⬝ᵥ b) • 1 := rows_mul_rev hJ hb
    rw [trace_mul_cycle', ← Matrix.mul_assoc, hh, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
  have hr (o : Option (Fin 3)) : (B * (S * B.transpose)) o o = S *ᵥ (B o) ⬝ᵥ B o :=
    dotProduct_comm _ _
  change (∑ o : Option (Fin 3), (B * (S * B.transpose)) o o) = _ at hl
  rw [Fintype.sum_option] at hl
  simpa only [hr, B, rows, Option.elim] using hl.symm

private lemma mul_trans_self {J : Fin 3 → Mat} (hJ : QuaternionFrame J) (i : Fin 3) :
    (J i).transpose * J i = 1 := by
  rw [hJ.1, Matrix.neg_mul, hJ.2.1, neg_neg]

private lemma self_mul_trans {J : Fin 3 → Mat} (hJ : QuaternionFrame J) (i : Fin 3) :
    J i * (J i).transpose = 1 := by
  rw [hJ.1, Matrix.mul_neg, hJ.2.1, neg_neg]

private lemma trace_eq {μ : Fin 3 → ℝ} {J : Fin 3 → Mat} {b : V} {S : Mat}
    (hμ : Function.Injective μ) (hJ : QuaternionFrame J) (i : Fin 3)
    (h : curvatureEquation μ J b S i) :
    2 * μ i * gap μ i * gapProduct μ =
    gapProduct μ * S.trace + 4 * (gap μ i)^2 * (b ⬝ᵥ b) := by
  let j := next i
  let k := next j
  have hJij : (J i).transpose * J j = -J k := by rw [hJ.1, Matrix.neg_mul, hJ.2.2.2]
  have hJki : J k * J i = J j := by
    have e := hJ.2.2.2 k
    change J (next (next i)) * J (next (next (next i))) =
      J (next (next (next (next i)))) at e
    rw [next_three i] at e
    exact e
  have hJik : (J i).transpose * J k = J j := by
    have hne : i ≠ k := by
      have hn : ∀ s : Fin 3, s ≠ next (next s) := by decide +kernel
      exact hn i
    rw [hJ.1, Matrix.neg_mul, hJ.2.2.1 _ _ hne, neg_neg, hJki]
  have hS : ((J i).transpose * (J i * S + S.transpose * J i)).trace = 2 * S.trace := by
    rw [Matrix.mul_add, trace_add, ← Matrix.mul_assoc _ (J i) S, mul_trans_self hJ, Matrix.one_mul,
      trace_mul_cycle', ← Matrix.mul_assoc, self_mul_trans hJ, Matrix.one_mul, trace_transpose]
    ring
  have hB : ((J i).transpose * (vecMulVec (J k *ᵥ b) (J j *ᵥ b) -
      vecMulVec (J j *ᵥ b) (J k *ᵥ b))).trace = 2 * (b ⬝ᵥ b) := by
    rw [Matrix.mul_sub, trace_sub, mul_vecMulVec, mul_vecMulVec, trace_vecMulVec, trace_vecMulVec]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hJik, hJij, Matrix.neg_mulVec, neg_dotProduct]
    simp only [orth hJ, if_true]
    ring
  have htrace := congrArg (fun M : Mat => ((J i).transpose * M).trace) h
  change ((J i).transpose * ((gap μ i)⁻¹ • (J i * S + S.transpose * J i) +
    (4 * (gap μ j)⁻¹ * (gap μ k)⁻¹) •
      (vecMulVec (J k *ᵥ b) (J j *ᵥ b) - vecMulVec (J j *ᵥ b) (J k *ᵥ b)))).trace =
      ((J i).transpose * (μ i • J i)).trace at htrace
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, trace_add,
    trace_smul, trace_smul, trace_smul, hS, hB, mul_trans_self hJ, trace_one] at htrace
  norm_num at htrace
  rw [← perm_gaps μ i]
  change 2 * μ i * gap μ i * (gap μ i * gap μ j * gap μ k) =
    gap μ i * gap μ j * gap μ k * S.trace + 4 * (gap μ i)^2 * (b ⬝ᵥ b)
  field_simp [gap_ne μ hμ] at htrace
  linear_combination -(gap μ i / 2) * htrace

private lemma diagonal_eq {μ : Fin 3 → ℝ} {J : Fin 3 → Mat} {b : V} {S : Mat}
    (hμ : Function.Injective μ) (hJ : QuaternionFrame J) (i : Fin 3)
    (h : curvatureEquation μ J b S i)
    (hb : ∀ u : V, S *ᵥ u ⬝ᵥ b = 0) :
    S *ᵥ (J i *ᵥ b) ⬝ᵥ J i *ᵥ b = (μ i * gap μ i) * (b ⬝ᵥ b) := by
  let j := next i
  let k := next j
  have htrace := congrArg (fun M : Mat => M *ᵥ b ⬝ᵥ J i *ᵥ b) h
  change (((gap μ i)⁻¹ • (J i * S + S.transpose * J i) +
    (4 * (gap μ j)⁻¹ * (gap μ k)⁻¹) •
      (vecMulVec (J k *ᵥ b) (J j *ᵥ b) -
        vecMulVec (J j *ᵥ b) (J k *ᵥ b))) *ᵥ b ⬝ᵥ J i *ᵥ b) =
    (μ i • J i) *ᵥ b ⬝ᵥ J i *ᵥ b at htrace
  have hz (s : Fin 3) : J s *ᵥ b ⬝ᵥ b = 0 := by rw [dotProduct_comm]; exact skew_self (hJ.1 s) b
  have hw : (vecMulVec (J k *ᵥ b) (J j *ᵥ b) -
        vecMulVec (J j *ᵥ b) (J k *ᵥ b)) *ᵥ b = 0 := by
    simp [sub_mulVec, vecMulVec_mulVec, hz]
  rw [add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, hw,
    smul_zero, add_zero, smul_dotProduct, smul_dotProduct, add_mulVec, add_dotProduct,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, orth hJ, if_pos (Eq.refl i)] at htrace
  have h0 : J i *ᵥ (S *ᵥ b) ⬝ᵥ J i *ᵥ b = 0 := by
    rw [skew_dot (hJ.1 i), Matrix.mulVec_mulVec, hJ.2.1, Matrix.neg_mulVec, one_mulVec,
      dotProduct_neg, neg_neg, hb]
  have hT (u : V) : S.transpose *ᵥ u ⬝ᵥ u = S *ᵥ u ⬝ᵥ u := by
    rw [dotProduct_comm (S.transpose *ᵥ u) u, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
  rw [h0, zero_add, hT, smul_eq_mul, smul_eq_mul] at htrace
  field_simp [gap_ne μ hμ] at htrace
  linear_combination htrace

theorem solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro μ J b S hμ hJ he
  change QuaternionFrame J at hJ
  change (∀ i, curvatureEquation μ J b S i) at he
  change (∀ i, 2 * μ i * gap μ i * gapProduct μ =
    gapProduct μ * S.trace + 4 * (gap μ i)^2 * (b ⬝ᵥ b)) ∧
    (b ⬝ᵥ b ≠ 0 → (∀ u : V, S *ᵥ u ⬝ᵥ b = 0) → S.trace = 0)
  refine ⟨fun i => trace_eq hμ hJ i (he i), ?_⟩
  intro h0 hb
  have h := trace_in_frame hJ S h0
  rw [hb b, zero_add] at h
  simp only [diagonal_eq hμ hJ _ (he _) hb, ← Finset.sum_mul, Fin.sum_univ_three,
    weighted_gap, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left h0

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H3_R1.H2 :=
  OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H3_R1_H2.solution
