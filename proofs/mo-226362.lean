import OMAStatements.S_mo_226362
import Mathlib

/-!
Generalize @ivillar's construction (#72137) with one scalar c.
Write x = a / (1 + √ε). The first integrand is one and the second
integral is 2c(a - x)(1/√ε - 1/√x). Since (a - x)/√ε = x, the
limit is a - 2ca. In particular c = 0 and c = 1 give opposite signs.
-/

namespace OMA.MO226362Proof

open OMA.S_mo_226362 Filter Topology Set

noncomputable def xf (a ε : ℝ) : ℝ := a / (1 + Real.sqrt ε)

noncomputable def F (p : ℝ × ℝ) : ℝ := |p.1 - p.2| ^ (3 / 2 : ℝ)

def G (a c : ℝ) (p : ℝ × ℝ) : ℝ := c * (a - p.1)

theorem xf_mem {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) : 0 < xf a ε ∧ xf a ε < a := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  unfold xf
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos ha hs]

theorem xf_cont (a : ℝ) : Continuous (xf a) := by
  exact continuous_const.div (continuous_const.add Real.continuous_sqrt) (fun _ => by positivity)

theorem intF (x b : ℝ) (hx : 0 < x) (hb : b < x) :
    ∫ z in (0 : ℝ)..b, F (x, z) / (x - z) ^ (3 / 2 : ℝ) = b := by
  have h : ∀ z ∈ uIcc (0 : ℝ) b, F (x, z) / (x - z) ^ (3 / 2 : ℝ) = 1 := by
    intro z hz
    have hz' : z < x := by
      rcases Set.mem_uIcc.mp hz with h | h <;> linarith [h.2]
    have hpos : 0 < x - z := by linarith
    unfold F
    simp only
    rw [abs_of_pos hpos]
    exact div_self (Real.rpow_pos_of_pos hpos _).ne'
  rw [intervalIntegral.integral_congr h]
  simp

theorem intG (c y ε : ℝ) (hy : 0 < y) (hε : 0 < ε) :
    ∫ z in (0 : ℝ)..(y - ε), c / (y - z) ^ (3 / 2 : ℝ) =
      c * ((y ^ (-(3 / 2 : ℝ) + 1) - ε ^ (-(3 / 2 : ℝ) + 1)) / (-(3 / 2 : ℝ) + 1)) := by
  have hc : ∀ z : ℝ, c / (y - z) ^ (3 / 2 : ℝ) = c * (1 / (y - z) ^ (3 / 2 : ℝ)) :=
    fun z => by ring
  simp_rw [hc]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => (1 : ℝ) / u ^ (3 / 2 : ℝ)) y]
  simp only [sub_sub_cancel, sub_zero]
  have hcongr : ∀ u ∈ uIcc ε y, (1 : ℝ) / u ^ (3 / 2 : ℝ) = u ^ (-(3 / 2 : ℝ)) := by
    intro u hu
    have hu' : 0 < u := by
      rcases Set.mem_uIcc.mp hu with h | h <;> linarith [h.1]
    rw [Real.rpow_neg hu'.le, one_div]
  rw [intervalIntegral.integral_congr hcongr]
  apply integral_rpow
  right
  refine ⟨by norm_num, ?_⟩
  intro h0
  rcases Set.mem_uIcc.mp h0 with h | h <;> linarith [h.1]

theorem family {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Hyp a (xf a) (xf a) F (G a c) ∧
    Tendsto (I F (G a c) (xf a) (xf a)) (𝓝[>] 0) (𝓝 (a - 2*c*a)) := by
  have hx0 : xf a 0 = a := by simp [xf]
  have hx : Tendsto (xf a) (𝓝[>] 0) (𝓝 a) := by
    simpa only [hx0] using ((xf_cont a).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  constructor
  · refine ⟨?_, hx.prodMk_nhds hx, ?_, ?_, ?_, ?_⟩
    · intro ε hε
      obtain ⟨hl, hu⟩ := xf_mem ha hε
      exact ⟨⟨hl.le, hu⟩, ⟨hl.le, hu⟩⟩
    · exact (((continuous_fst.sub continuous_snd).abs).rpow_const
        (fun _ => Or.inr (by norm_num))).continuousOn
    · unfold G
      fun_prop
    · intro z hz
      simp only [F, G, sub_self, mul_zero]
      exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hz.2.ne')) _
    · simp [F, G, Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
  · have ht : ContinuousAt (fun ε => xf a ε - ε -
        2*c*(xf a ε - (a - xf a ε)*(Real.sqrt (xf a ε))⁻¹)) 0 := by
      have hn : Real.sqrt (xf a 0) ≠ 0 := by rw [hx0]; positivity
      have hxf := xf_cont a
      fun_prop (disch := exact hn)
    have h := ht.continuousWithinAt (s := Ioi 0) |>.tendsto
    simp only [hx0, sub_zero, sub_self, zero_mul] at h
    refine h.congr' (eventually_nhdsWithin_of_forall ?_)
    intro ε hε
    have he : 0 < ε := hε
    have hm := (xf_mem ha he).1
    have key : (a - xf a ε) * (Real.sqrt ε)⁻¹ = xf a ε := by
      have hs := Real.sqrt_pos.mpr he
      unfold xf
      field_simp
      ring
    simp only [I, G]
    rw [intF _ _ hm (by linarith), intG _ _ _ hm he,
      show -(3/2:ℝ) + 1 = -(1/2) by norm_num, Real.rpow_neg hm.le, Real.rpow_neg he.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    linear_combination 2*c*key

end OMA.MO226362Proof

open OMA.MO226362Proof in
theorem OMA.solution : type_of% @OMA.S_mo_226362.main := by
  intro a ha
  exact ⟨⟨_, _, _, _, _, (family ha.1 0).1, (family ha.1 0).2, by linarith [ha.1]⟩,
    ⟨_, _, _, _, _, (family ha.1 1).1, (family ha.1 1).2, by linarith [ha.1]⟩⟩
