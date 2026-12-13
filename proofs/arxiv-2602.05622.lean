import OMAStatements.S_arxiv_2602_05622
import Mathlib

namespace OMA.P_arxiv_2602_05622

-- The logarithmic series times the geometric series has harmonic coefficients.
private lemma harmonic_series {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasSum (fun n : ℕ => x ^ (n + 1) * (1 - x) * (harmonic (n + 1) : ℝ))
      (-Real.log (1 - x)) := by
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hx])
  have hgeom := hasSum_geometric_of_lt_one hx hx'
  have hlogNorm : Summable (fun n : ℕ => ‖x ^ (n + 1) / (n + 1)‖) := by
    convert hlog.summable using 1
    ext n
    exact Real.norm_of_nonneg (by positivity)
  have hgeomNorm : Summable (fun n : ℕ => ‖x ^ n‖) := by
    convert hgeom.summable using 1
    ext n
    exact Real.norm_of_nonneg (pow_nonneg hx _)
  have h := hasSum_sum_range_mul_of_summable_norm hlogNorm hgeomNorm
  rw [hlog.tsum_eq, hgeom.tsum_eq] at h
  have h' := h.mul_right (1 - x)
  rw [mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hx'.ne'), mul_one] at h'
  refine h'.congr_fun fun n => ?_
  change x ^ (n + 1) * (1 - x) * (harmonic (n + 1) : ℝ) =
    (∑ k ∈ Finset.range (n + 1), x ^ (k + 1) / (k + 1) * x ^ (n - k)) * (1 - x)
  have hsum : (∑ k ∈ Finset.range (n + 1), x ^ (k + 1) / (k + 1) * x ^ (n - k)) =
      x ^ (n + 1) * (harmonic (n + 1) : ℝ) := by
    rw [harmonic, Rat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    simp only [Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Nat.cast_add,
      Nat.cast_one]
    have hexponent : k + 1 + (n - k) = n + 1 := by omega
    rw [div_eq_mul_inv, mul_right_comm, ← pow_add, hexponent]
  rw [hsum]
  ring

private lemma geometric_tail {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasSum (fun n : ℕ => x ^ (n + 1)) (x / (1 - x)) := by
  simpa only [pow_succ', div_eq_mul_inv] using
    (hasSum_geometric_of_lt_one hx hx').mul_left x

end OMA.P_arxiv_2602_05622

open OMA.P_arxiv_2602_05622 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_05622.main := by
  intro p α τ hp hp' hlo hhi hα _
  have hq : 0 < 1 - p := sub_pos.mpr hp'
  have hq' : 1 - p < 1 := by linarith
  have hsub : 1 - (1 - p) = p := by ring
  refine ⟨?_, ?_, ?_⟩
  · have h := ((harmonic_series hp.le hp').sub (harmonic_series hq.le hq')).mul_left τ
    have hlog : Real.log (p / (1 - p)) = -Real.log (1 - p) - -Real.log p := by
      rw [Real.log_div hp.ne' hq.ne', sub_neg_eq_add]
      exact sub_eq_neg_add _ _
    rw [hlog]
    rw [hsub] at h
    exact h.congr_fun fun n => by ring
  · have h := (geometric_tail hp.le hp').add (geometric_tail hq.le hq')
    rwa [hsub] at h
  · have hd := sub_pos.mpr hα
    have h₁ := div_le_div_of_nonneg_left hp.le hd (show 1 - α ≤ 1 - p by linarith)
    have h₂ := div_le_div_of_nonneg_left hq.le hd hlo
    apply add_le_add_right
    calc
      _ ≤ p / (1 - α) + (1 - p) / (1 - α) := add_le_add h₁ h₂
      _ = _ := by rw [← add_div]; congr 1 <;> ring
