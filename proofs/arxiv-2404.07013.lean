import OMAStatements.S_arxiv_2404_07013
import Mathlib

private lemma small {x y p : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hp : 0 ≤ p) (hp' : p ≤ 1) : y ^ p - x ^ p ≤ (y-x)^p := by
  have h := Real.rpow_add_le_add_rpow hx (sub_nonneg.mpr hxy) hp hp'
  rw [add_sub_cancel] at h
  linarith

private lemma big {x y T p : ℝ} (hx : 0 ≤ x) (hy : y ≤ T) (hxy : x < y) (hp : 1 < p) : y^p - x^p ≤ p * T^(p-1) * (y-x) := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (f := fun z : ℝ => z^p) (f' := fun z => p*z^(p-1)) hxy (Real.continuous_rpow_const (by positivity : 0 ≤ p)).continuousOn (fun z hz => Real.hasDerivAt_rpow_const (Or.inr hp.le))
  have h := Real.rpow_le_rpow (hx.trans hc.1.le) (hc.2.le.trans hy) (by linarith : 0 ≤ p-1)
  apply (div_le_iff₀ (sub_pos.mpr hxy)).mp
  rw [← he]
  exact mul_le_mul_of_nonneg_left h (by linarith)

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07013.main := by
  intro H T t s hH ht hs
  wlog h : s ≤ t generalizing t s
  · simpa only [abs_sub_comm t s, abs_sub_comm (t ^ (2*H)) (s ^ (2*H))] using this s t hs ht (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hs.1 h (by positivity : 0 ≤ 2*H)))]
  constructor
  · intro hh
    exact small hs.1 h (by positivity) (by linarith)
  · intro hh
    rcases h.eq_or_lt with rfl | h
    · simp
    · exact big hs.1 ht.2 h (by linarith)
