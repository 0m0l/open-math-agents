import OMAReductions.R_mo_388758_R1

-- Step mo-388758.R1.H4: hypothesis H4 of reduction mo-388758.R1
-- Credit: @para1lel
-- H4 := ∀ (V : Type) [Fintype V] [DecidableEq V], 0 < Fintype.card V →     ∀ (k d : ℕ) (E : Finset (Finset V)), IsUniformRegular E k d →     ∀ S T : Finset V,     let n : ℝ := Fintype.card V     let r : ℝ := ((k - 1 : ℕ) : ℝ) * d     let f : V → ℂ := fun v => (if v ∈ S then 1 else 0) - ((S.card : ℝ) / n : ℝ)     let g : V → ℂ := fun v => (if v ∈ T then 1 else 0) - ((T.card : ℝ) / n : ℝ)     (∑ v, g v) = 0 ∧     n * probL2Norm f * probL2Norm g =       Real.sqrt ((S.card : ℝ) * (T.card : ℝ) * (1 - S.card / n) * (1 - T.card / n)) ∧     (∑ v, f v * adjOp E g v) =       ((((∑ e ∈ E, ∑ u ∈ e ∩ S, ((e.erase u) ∩ T).card : ℕ) : ℝ) -         r / n * S.card * T.card : ℝ) : ℂ)

open Finset OMA.S_mo_388758

namespace CenteredPairs

variable {V : Type} [Fintype V] [DecidableEq V]

-- Related facts in @kent234535's proof of mo-388758 (via LTS Wiki)
-- https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-388758.lean#L561-L603
-- Expand the square pointwise, counting the indicator only once.
private theorem moments (hn : 0 < Fintype.card V) (S : Finset V) :
    let n : ℝ := Fintype.card V
    let p : ℝ := S.card / n
    let f : V → ℂ := fun v => (if v ∈ S then 1 else 0) - (p : ℂ)
    (∑ v, f v) = 0 ∧ n * probL2Norm f ^ 2 = S.card * (1 - p) := by
  intro n p f
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hnp : n * p = S.card := mul_div_cancel₀ _ hn'.ne'
  constructor
  · unfold f
    rw [sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ,
      nsmul_eq_mul, nsmul_eq_mul, mul_one, sub_eq_zero]
    simpa [n] using congrArg Complex.ofReal hnp.symm
  · have hsq (v : V) : ‖f v‖ ^ 2 = (if v ∈ S then 1 - 2 * p else 0) + p ^ 2 := by
      by_cases hv : v ∈ S
      · rw [show f v = ((1 - p : ℝ) : ℂ) by simp [f, hv], Complex.norm_real,
          Real.norm_eq_abs, sq_abs, if_pos hv]
        ring
      · rw [show f v = ((-p : ℝ) : ℂ) by simp [f, hv], Complex.norm_real,
          Real.norm_eq_abs, sq_abs, neg_sq, if_neg hv, zero_add]
    unfold probL2Norm
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hn'.ne']
    simp_rw [hsq]
    rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ,
      nsmul_eq_mul, nsmul_eq_mul, ← hnp]
    change n * p * (1 - 2 * p) + n * p ^ 2 = n * p * (1 - p)
    ring

-- Reverse both incidence relations, including the exclusion of the diagonal.
-- This also works when k = 0 because the inner sum is then empty.
private theorem centered_adj {E : Finset (Finset V)} {k d : ℕ}
    (h : IsUniformRegular E k d) {g : V → ℂ} (hg : (∑ v, g v) = 0) :
    (∑ u, adjOp E g u) = 0 := by
  calc
    _ = ∑ e ∈ E, ∑ u ∈ e, ∑ v ∈ e.erase u, g v := by
      unfold adjOp
      apply sum_comm'
      intro u e
      simp [and_comm]
    _ = ∑ e ∈ E, ∑ v ∈ e, ((k - 1 : ℕ) : ℂ) * g v := by
      refine sum_congr rfl fun e he => ?_
      calc
        _ = ∑ v ∈ e, ∑ _u ∈ e.erase v, g v := by
          apply sum_comm'
          intro u v
          simp only [mem_erase, ne_comm (a := v)]
          tauto
        _ = _ := by
          refine sum_congr rfl fun v hv => ?_
          rw [sum_const, card_erase_of_mem hv, h.1 e he, nsmul_eq_mul]
    _ = ∑ v, ∑ _e ∈ E.filter (fun e => v ∈ e), ((k - 1 : ℕ) : ℂ) * g v := by
      apply sum_comm'
      intro e v
      simp
    _ = 0 := by
      simp_rw [sum_const, h.2, nsmul_eq_mul, ← mul_sum, hg, mul_zero]

-- Evaluate the row sum over S before interchanging vertex and edge sums.
private theorem count_pairs {E : Finset (Finset V)} {k d : ℕ}
    (h : IsUniformRegular E k d) (S T : Finset V) (p : ℂ) :
    (∑ u ∈ S, adjOp E (fun v => (if v ∈ T then 1 else 0) - p) u) =
      (∑ e ∈ E, ∑ u ∈ e ∩ S, (((e.erase u) ∩ T).card : ℂ)) -
      S.card * (d * (((k - 1 : ℕ) : ℂ) * p)) := by
  have row (u : V) : adjOp E (fun v => (if v ∈ T then 1 else 0) - p) u =
      (∑ e ∈ E.filter (fun e => u ∈ e), (((e.erase u) ∩ T).card : ℂ)) -
      d * (((k - 1 : ℕ) : ℂ) * p) := by
    unfold adjOp
    calc
      _ = ∑ e ∈ E.filter (fun e => u ∈ e),
          ((((e.erase u) ∩ T).card : ℂ) - ((k - 1 : ℕ) : ℂ) * p) := by
        refine sum_congr rfl fun e he => ?_
        obtain ⟨heE, hu⟩ := mem_filter.mp he
        rw [sum_sub_distrib, sum_ite_mem, sum_const, sum_const, card_erase_of_mem hu,
          h.1 e heE, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      _ = _ := by rw [sum_sub_distrib, sum_const, h.2 u, nsmul_eq_mul]
  simp_rw [row]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  congr 1
  apply sum_comm'
  intro u e
  simp [and_comm, and_assoc]

end CenteredPairs

open CenteredPairs in
theorem OMA.solution : OMA.R_mo_388758_R1.H4 := by
  intro V _ _ hn k d E h S T n r f g
  obtain ⟨hg, hT⟩ := moments hn T
  have hS := (moments hn S).2
  refine ⟨hg, ?_, ?_⟩
  · have hsq : (n * probL2Norm f * probL2Norm g) ^ 2 =
        (S.card : ℝ) * T.card * (1 - S.card / n) * (1 - T.card / n) := by
      calc
        _ = (n * probL2Norm f ^ 2) * (n * probL2Norm g ^ 2) := by ring
        _ = ((S.card : ℝ) * (1 - S.card / n)) * (T.card * (1 - T.card / n)) :=
          congrArg₂ (· * ·) hS hT
        _ = _ := by ring
    rw [← hsq, Real.sqrt_sq]
    unfold probL2Norm n
    positivity
  · have hadj : (∑ v, adjOp E g v) = 0 := centered_adj h hg
    unfold f
    simp_rw [sub_mul, ite_mul, one_mul, zero_mul]
    rw [sum_sub_distrib, ← mul_sum, hadj, mul_zero, sub_zero, sum_ite_mem, univ_inter]
    unfold g r
    rw [count_pairs h]
    push_cast
    ring

