import OMAStatements.S_mo_178758
import Mathlib
open Complex
/-!
# MathOverflow 178758: regular polygons maximise the sum of chord lengths

John Jiang, https://mathoverflow.net/questions/178758. Adapted from
lefttosolve2/open-math-agents #142516 and #38967, with the statement by
@connoranderson. Subtract each regular angle from the sorted argument.
The offsets cancel in the sum over a cyclic shift of the vertices.
-/

open Finset
namespace OMA.Aux178758

lemma eper (x : ℝ) :
    exp (I * ((x + 2 * Real.pi : ℝ) : ℂ)) = exp (I * (x : ℂ)) := by
  push_cast
  rw [mul_add, exp_add]
  have h : I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * I := by ring
  rw [h, exp_two_pi_mul_I, mul_one]

lemma chord (a b : ℝ) (h0 : b ≤ a) (h1 : a ≤ b + 2 * Real.pi) :
    ‖exp (I * (a : ℂ)) - exp (I * (b : ℂ))‖
      = 2 * Real.sin ((a - b) / 2) := by
  have e : exp (I * (a : ℂ)) - exp (I * (b : ℂ)) =
      exp ((b : ℂ) * I) *
        (exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← exp_add, mul_one]
    congr 2
    · push_cast; ring
    · ring
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := (a - b) / 2) (by linarith) (by linarith)
  rw [e, norm_mul, norm_exp_I_mul_ofReal_sub_one, norm_exp_ofReal_mul_I,
    one_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

variable {n : ℕ} [NeZero n]

noncomputable def angle (i : Fin n) : ℝ := 2 * Real.pi * i.val / n

noncomputable def arc (t : Fin n → ℝ) (i k : Fin n) : ℝ :=
  ((t (i+k) - angle (i+k)) - (t i - angle i) + angle k) / 2

-- The forward half-angle lies in the concavity interval even across the cut.
lemma step (t : Fin n → ℝ) (hm : Monotone t) (hd : ∀ i j, t i ≤ t j + 2 * Real.pi)
    (i k : Fin n) :
    arc t i k ∈ Set.Icc 0 Real.pi ∧
    ‖exp (I * (t (i+k) : ℂ)) - exp (I * (t i : ℂ))‖ = 2 * Real.sin (arc t i k) := by
  let x := if n ≤ i.val + k.val then t (i+k) + 2 * Real.pi else t (i+k)
  have hx : t i ≤ x ∧ x ≤ t i + 2 * Real.pi := by
    have hv := Fin.val_add_eq_ite i k
    unfold x
    by_cases h : n ≤ i.val + k.val
    · rw [if_pos h] at hv ⊢
      have he : i+k ≤ i := by rw [Fin.le_def, hv]; omega
      exact ⟨hd _ _, add_le_add_left (hm he) _⟩
    · rw [if_neg h] at hv ⊢
      exact ⟨hm (by rw [Fin.le_def, hv]; omega), hd _ _⟩
  have he : arc t i k = (x - t i) / 2 := by
    have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
    unfold arc angle x
    rw [Fin.val_add_eq_ite]
    by_cases h : n ≤ i.val + k.val
    · rw [if_pos h, if_pos h, Nat.cast_sub h, Nat.cast_add]
      field_simp
      ring
    · rw [if_neg h, if_neg h, Nat.cast_add]
      ring
  rw [he]
  refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
  have hc := chord _ _ hx.1 hx.2
  unfold x at hc ⊢
  split_ifs at hc ⊢
  · rwa [eper] at hc
  · exact hc

lemma cyclic (w : Fin n → ℂ) :
    ∑ i, ∑ j, ‖w j - w i‖ = ∑ k, ∑ i, ‖w (i+k) - w i‖ := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ =>
    (Equiv.sum_comp (Equiv.addLeft i) (fun j => ‖w j - w i‖)).symm

end OMA.Aux178758

open OMA.Aux178758 OMA.S_mo_178758 in
theorem OMA.solution : type_of% @OMA.S_mo_178758.main := by
  intro n hn z hz
  let : NeZero n := ⟨hn.ne'⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let σ := Tuple.sort (fun i => arg (z i))
  let t (i : Fin n) := arg (z (σ i))
  have hm : Monotone t := Tuple.monotone_sort (fun i => arg (z i))
  have hd (i j) : t i ≤ t j + 2 * Real.pi := by
    unfold t
    linarith [arg_le_pi (z (σ i)), neg_pi_lt_arg (z (σ j))]
  have ht (i) : z (σ i) = exp (I * (t i : ℂ)) := by
    have h := norm_mul_exp_arg_mul_I (z (σ i))
    rw [hz, ofReal_one, one_mul] at h
    rw [mul_comm]
    exact h.symm
  have hL : ∑ i, ∑ j, ‖z j - z i‖ = ∑ i, ∑ j, ‖z (σ j) - z (σ i)‖ := by
    rw [← Equiv.sum_comp σ]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ]
  unfold distanceSum
  rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2), hL,
    cyclic (fun i => z (σ i)), cyclic (regular n)]
  refine sum_le_sum fun k _ => ?_
  have hmR : Monotone (angle (n := n)) := by
    intro i j hij
    have h : i.val ≤ j.val := hij
    unfold angle
    gcongr
  have hdR (i j : Fin n) : angle i ≤ angle j + 2 * Real.pi := by
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    exact le_trans ((div_le_iff₀ hn').mpr (mul_le_mul_of_nonneg_left hi
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi))) (le_add_of_nonneg_left (by unfold angle; positivity))
  have hR (i : Fin n) : ‖regular n (i+k) - regular n i‖ = 2 * Real.sin (angle k / 2) := by
    simpa only [regular, arc, angle, sub_self, zero_add] using (step angle hmR hdR i k).2
  have hC (i) : ‖z (σ (i+k)) - z (σ i)‖ = 2 * Real.sin (arc t i k) := by
    rw [ht, ht]
    exact (step t hm hd i k).2
  have hj := strictConcaveOn_sin_Icc.concaveOn.le_map_sum
    (t := univ) (w := fun _ => (1 : ℝ) / n) (p := fun i => arc t i k)
    (fun _ _ => by positivity) (by simp) (fun i _ => (step t hm hd i k).1)
  have mean : ∑ i, (1 : ℝ) / n * arc t i k = angle k / 2 := by
    have rot : ∑ i, (t (i+k) - angle (i+k)) = ∑ i, (t i - angle i) :=
      Equiv.sum_comp (Equiv.addRight k) (fun i => t i - angle i)
    unfold arc
    rw [← mul_sum, ← sum_div, sum_add_distrib, sum_sub_distrib, rot, sub_self, zero_add,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp only [smul_eq_mul] at hj
  rw [mean, ← mul_sum] at hj
  have he := mul_le_mul_of_nonneg_left hj hn'.le
  rw [← mul_assoc, mul_one_div_cancel hn'.ne', one_mul] at he
  simp only [hC, hR, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum]
  linarith
