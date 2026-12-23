import OMAStatements.S_mo_441214
import Mathlib

-- Problem: mo-441214
-- Upstream: https://mathoverflow.net/questions/441214
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_441214

namespace OMA.Aux_mo_441214

variable {m n : ℕ}

lemma nn (x : Fin n → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma zero (x : Fin n → ℝ) (h : sqNorm x = 0) : x = 0 := by
  funext i
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h i
    (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp he

lemma expandRow (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    frobSq (A - rankOne u v) = frobSq A +
      ∑ i, (sqNorm v * u i ^ 2 - 2 * u i * A.mulVec v i) := by
  unfold frobSq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [sqNorm, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Matrix.sub_apply, rankOne, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intros
  ring

lemma expandCol (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    frobSq (A - rankOne u v) = frobSq A +
      ∑ j, (sqNorm u * v j ^ 2 - 2 * v j * A.transpose.mulVec u j) := by
  rw [← show frobSq A.transpose = frobSq A from Finset.sum_comm,
    ← expandRow]
  unfold frobSq
  rw [Finset.sum_comm]
  simp [rankOne, mul_comm]

lemma bestV : (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ),
      sqNorm u ≠ 0 →
      frobSq (A - rankOne u v) =
        frobSq (A - rankOne u (optV A u)) + sqNorm u * sqNorm (v - optV A u) ∧
      frobSq (A - rankOne u (optV A u)) =
        frobSq A - sqNorm (A.transpose.mulVec u) / sqNorm u ∧
      frobSq (A - rankOne u (optV A u)) ≤ frobSq (A - rankOne u v) ∧
      (frobSq (A - rankOne u v) = frobSq (A - rankOne u (optV A u)) ↔ v = optV A u)) := by
  intro m n A u v hu
  have idn : frobSq (A - rankOne u v) =
      frobSq (A - rankOne u (optV A u)) + sqNorm u * sqNorm (v - optV A u) := by
    rw [expandCol, expandCol, add_assoc, add_right_inj]
    unfold sqNorm
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.sub_apply, optV, sqNorm]
    unfold sqNorm at hu
    field_simp
    ring
  refine ⟨idn, ?_, ?_, ?_⟩
  · rw [expandCol, sub_eq_add_neg, add_right_inj]
    unfold sqNorm at *
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [optV, sqNorm]
    field_simp
    ring
  · rw [idn]
    exact le_add_of_nonneg_right (mul_nonneg (nn _) (nn _))
  · constructor
    · intro h
      rw [h] at idn
      exact sub_eq_zero.mp (zero _ ((mul_eq_zero.mp (add_left_cancel
        (idn.symm.trans (add_zero _).symm))).resolve_left hu))
    · rintro rfl
      rfl

lemma bestU : (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ),
      sqNorm v ≠ 0 →
      (∀ i : Fin m, 2 * sqNorm v * optU A v i - optMu A v i = 2 * A.mulVec v i) ∧
      (∀ i : Fin m, 0 ≤ optU A v i) ∧
      (∀ i : Fin m, 0 ≤ optMu A v i) ∧
      (∑ i : Fin m, optMu A v i * optU A v i = 0) ∧
      (∀ u : Fin m → ℝ, (∀ i : Fin m, 0 ≤ u i) →
        frobSq (A - rankOne u v) =
          frobSq (A - rankOne (optU A v) v) + sqNorm v * sqNorm (u - optU A v) +
            ∑ i : Fin m, optMu A v i * u i ∧
        frobSq (A - rankOne (optU A v) v) ≤ frobSq (A - rankOne u v)) ∧
      (∀ u μ : Fin m → ℝ,
        (∀ i : Fin m, 2 * sqNorm v * u i - μ i = 2 * A.mulVec v i) →
        (∀ i : Fin m, 0 ≤ u i) →
        (∀ i : Fin m, 0 ≤ μ i) →
        (∑ i : Fin m, μ i * u i = 0) →
        u = optU A v ∧ μ = optMu A v)) := by
  intro m n A v hv
  have hp := lt_of_le_of_ne (nn v) (Ne.symm hv)
  have st : ∀ i, 2 * sqNorm v * optU A v i - optMu A v i = 2 * A.mulVec v i := by
    intro i
    unfold optU optMu
    rw [mul_assoc 2, mul_div_cancel₀ _ hv]
    rcases le_total 0 (A.mulVec v i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
  have un : ∀ i, 0 ≤ optU A v i := fun i => div_nonneg (le_max_right _ _) hp.le
  have mn : ∀ i, 0 ≤ optMu A v i := fun i => mul_nonneg (by norm_num) (le_max_right _ _)
  have cp : ∀ i, optMu A v i * optU A v i = 0 := by
    intro i
    unfold optMu optU
    rcases le_total 0 (A.mulVec v i) with h | h
    · simp [max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h]
  refine ⟨st, un, mn, Finset.sum_eq_zero (fun i _ => cp i), ?_, ?_⟩
  · intro u hu
    constructor
    · rw [expandRow, expandRow, add_assoc, add_assoc, add_right_inj]
      change _ = _ + (sqNorm v * (∑ i, ((u - optU A v) i)^2) + _)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.sub_apply]
      linear_combination (u i - optU A v i) * st i - cp i
    · rw [expandRow, expandRow]
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro i _
      nlinarith [mul_nonneg hp.le (sq_nonneg (u i - optU A v i)),
        mul_nonneg (mn i) (hu i), cp i, congrArg (fun x => x * (u i - optU A v i)) (st i)]
  · intro u μ hs hu hm hz
    have eq : u = optU A v := by
      funext i
      have hc := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hm j) (hu j))).mp hz i (Finset.mem_univ i)
      by_contra h
      have pos := mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
      nlinarith [hc, cp i, mul_nonneg (hm i) (un i), mul_nonneg (mn i) (hu i),
        congrArg (fun x => x * (u i - optU A v i)) ((hs i).trans (st i).symm)]
    subst u
    exact ⟨rfl, funext fun i => by linarith [hs i, st i]⟩

lemma scaleNorm (x : Fin n → ℝ) (c : ℝ) : sqNorm (c • x) = c^2 * sqNorm x := by
  simp [sqNorm, Finset.mul_sum, mul_pow]

lemma quotient (x y c : ℝ) (hc : 0 < c) : c*x / (c^2*y) = c⁻¹ * (x/y) := by
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

lemma scaleV (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (c : ℝ) (hc : 0 < c) :
    optV A (c • u) = c⁻¹ • optV A u := by
  funext j
  simp only [optV, Matrix.mulVec_smul, scaleNorm, Pi.smul_apply, smul_eq_mul]
  exact quotient _ _ _ hc

lemma scaleU (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (c : ℝ) (hc : 0 < c) :
    optU A (c • v) = c⁻¹ • optU A v := by
  funext i
  simp only [optU, Matrix.mulVec_smul, scaleNorm, Pi.smul_apply, smul_eq_mul]
  rw [← quotient _ _ _ hc, mul_max_of_nonneg _ _ hc.le, mul_zero]

lemma scaleRank (u : Fin m → ℝ) (v : Fin n → ℝ) (c : ℝ) (hc : 0 < c) :
    rankOne (c • u) (c⁻¹ • v) = rankOne u v := by
  ext i j
  simp only [rankOne, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

end OMA.Aux_mo_441214

open OMA.Aux_mo_441214

theorem OMA.solution : type_of% @OMA.S_mo_441214.main := by
  refine ⟨@bestV, @bestU, ⟨?_, ?_⟩, ?_⟩
  · intro m n A u v hu hv hw
    exact ⟨(bestV A _ v hw).2.2.1, ((bestU A v hv).2.2.2.2.1 u hu).2⟩
  · intro m n A u v c hc
    refine ⟨scaleRank u v c hc, scaleV A u c hc, scaleU A v c hc, ?_⟩
    rw [scaleU A v c hc]
    simpa using scaleRank (optU A v) v c⁻¹ (inv_pos.mpr hc)
  · intro m n u w v hu hn hd
    have hv : sqNorm v ≠ 0 := by
      intro h
      rw [zero v h] at hd
      simp at hd
    let c := (∑ j, w j * v j) / sqNorm v
    have hc : 0 < c := div_pos hd (lt_of_le_of_ne (nn v) (Ne.symm hv))
    have step : optU (rankOne u w) v = c • u := by
      funext i
      have prod : (rankOne u w).mulVec v i = u i * ∑ j, w j * v j := by
        simp [Matrix.mulVec, dotProduct, rankOne, Finset.mul_sum, mul_assoc]
      unfold optU
      rw [prod, max_eq_left (mul_nonneg (hu i) hd.le), Pi.smul_apply, smul_eq_mul]
      unfold c
      ring
    have fixed : optV (rankOne u w) u = w := by
      funext j
      apply (div_eq_iff hn).mpr
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rankOne, Matrix.of_apply,
        sqNorm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    dsimp only
    rw [step, scaleV _ _ _ hc, fixed, scaleRank _ _ _ hc, sub_self]
    simp [frobSq]
