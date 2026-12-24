import OMAStatements.S_mo_355240
import Mathlib

namespace OMA_H_O
open Complex Filter OMA.S_mo_355240
open scoped Topology

lemma u1 (a b : ℕ → ℂ) (s₀ : ℂ) (σ₁ : ℝ) (ha : LSeriesSummable a s₀) (hb : LSeriesSummable b s₀)
    (h : ∀ σ : ℝ, σ₁ < σ → LSeries a (σ : ℂ) = LSeries b (σ : ℂ)) (n : ℕ) (hn : 1 ≤ n) :
    a n = b n := by
  refine LSeries.eq_of_LSeries_eventually_eq
    (lt_of_le_of_lt ha.abscissaOfAbsConv_le (EReal.coe_lt_top _))
    (lt_of_le_of_lt hb.abscissaOfAbsConv_le (EReal.coe_lt_top _)) ?_ (by omega)
  filter_upwards [eventually_gt_atTop σ₁] with x hx using h x hx

lemma u2 (a b : ℕ → ℂ) (h : ∀ n : ℕ, 1 ≤ n → a n = b n) (p : ℕ) (s : ℂ) :
    LSeries (localPart a p) s = LSeries (localPart b p) s := by
  unfold LSeries
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    unfold localPart
    rw [h n (by omega)]

lemma u3 (a b : ℕ → ℂ) (p : ℕ) (P Q : Polynomial ℂ) (ε : ℝ) (hp : 1 ≤ p) (he : 0 < ε)
    (h : ∀ n : ℕ, 1 ≤ n → a n = b n)
    (H : ∀ z : ℂ, ‖z‖ < ε →
        (∑' k : ℕ, a (p ^ k) * z ^ k) * P.eval z = 1 ∧
        (∑' k : ℕ, b (p ^ k) * z ^ k) * Q.eval z = 1) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (infinite_of_mem_nhds (0:ℂ) (Metric.ball_mem_nhds 0 he)).mono ?_
  intro z hz
  obtain ⟨h1, h2⟩ := H z (by simpa using hz)
  have e : (∑' k : ℕ, a (p ^ k) * z ^ k) = ∑' k : ℕ, b (p ^ k) * z ^ k :=
    tsum_congr fun k => by rw [h _ (Nat.one_le_pow _ _ hp)]
  rw [e] at h1
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)

lemma u4 (p : ℕ) (α β : ℂ) (s : ℂ) (hp : 1 ≤ p) (hab : α ≠ β) :
    euler1 α p s ≠ euler1 β p s := by
  intro h
  have h1 := inv_injective h
  have h2 : (p : ℂ) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h, -⟩
    have : p = 0 := by exact_mod_cast h
    omega
  exact hab (mul_right_cancel₀ h2 (sub_right_injective h1))

lemma u5 (α β : ℂ) (k : ℕ) : (∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i)) =
          ∑ i ∈ Finset.range (k + 1), β ^ i * α ^ (k - i) := by
  rw [← Finset.sum_flip]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [Nat.sub_sub_self (by omega), mul_comm]

lemma e1 : euler1 1 5 1 = 5 / 4 := by
  unfold euler1
  rw [Complex.cpow_neg_one]
  norm_num

lemma e2 : euler1 (-1) 5 1 = 5 / 6 := by
  unfold euler1
  rw [Complex.cpow_neg_one]
  norm_num

lemma u6 (a : ℕ → ℂ) (s : ℂ) : starRingEnd ℂ (LSeries a s) =
        LSeries (fun n ↦ starRingEnd ℂ (a n)) (starRingEnd ℂ s) := by
  unfold LSeries
  rw [Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
      Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm),
      Complex.conj_natCast]

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_355240.main := by
  refine ⟨OMA_H_O.u1, fun a b s t ha hb h p hp =>
    ⟨OMA_H_O.u1 a b s t ha hb h p hp.one_le, OMA_H_O.u2 a b (OMA_H_O.u1 a b s t ha hb h) p⟩,
    OMA_H_O.u3, ⟨fun p α β s hp hab _ _ => ⟨OMA_H_O.u4 p α β s hp hab, mul_comm _ _, OMA_H_O.u5 α β⟩,
    OMA_H_O.e1, OMA_H_O.e2, ?_, ?_⟩, fun a s _ => OMA_H_O.u6 a s⟩
  · rw [OMA_H_O.e1, OMA_H_O.e2]; norm_num
  · rw [OMA_H_O.e1, OMA_H_O.e2]; norm_num
