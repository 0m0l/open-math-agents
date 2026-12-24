import OMAStatements.S_mo_331014
import Mathlib

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_331014.main := by
  have hm : OMA.S_mo_331014.repCurves2.map (fun c ↦ (OMA.S_mo_331014.wPts2 c, OMA.S_mo_331014.wAut2 c)) =
      [(3, 2), (5, 4), (1, 4), (4, 2), (2, 2)] := by decide
  have h := hm
  simp only [OMA.S_mo_331014.repCurves2, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩⟩ := h
  have key : ∀ p : ℕ, 2 ≤ p → (6:ℝ) ≤ (p:ℝ)^3 - p := by
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    nlinarith [mul_le_mul this this (by norm_num) (by positivity)]
  have h3 : ∀ c : OMA.S_mo_331014.WCurve2, OMA.S_mo_331014.wDisc2 c ≠ 0 →
      ∃ r ∈ OMA.S_mo_331014.repCurves2, ∃ g : ZMod 2 × ZMod 2 × ZMod 2, OMA.S_mo_331014.wAct2 g r = c := by
    simp only [OMA.S_mo_331014.repCurves2, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rintro ⟨a, b, c, d, e⟩
    revert a b c d e
    decide
  have h4 : ∀ r₁ ∈ OMA.S_mo_331014.repCurves2, ∀ r₂ ∈ OMA.S_mo_331014.repCurves2,
      (∃ g : ZMod 2 × ZMod 2 × ZMod 2, OMA.S_mo_331014.wAct2 g r₁ = r₂) → r₁ = r₂ := by
    simp only [OMA.S_mo_331014.repCurves2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first
      | exact fun _ => trivial
      | exact fun _ => rfl
      | exact fun h => absurd h (by decide)
  refine ⟨by decide, hm, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 4
    simp only [OMA.S_mo_331014.repCurves2, List.map_cons, List.map_nil, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
    norm_num
  · intro p hp
    have h6 := key p hp
    refine ⟨by ring, ?_, ?_⟩
    · have : 1 / ((p:ℝ)^3 - p) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      linarith
    · have : 0 < 1 / ((p:ℝ)^3 - p) := by
        apply div_pos one_pos; linarith
      linarith
  · have h1 : Filter.Tendsto (fun p : ℕ ↦ (p:ℝ)^3 - p) Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R := ℝ))
      filter_upwards [Filter.eventually_ge_atTop 2] with p hp
      have : (2:ℝ) ≤ p := by exact_mod_cast hp
      nlinarith [mul_le_mul this this (by norm_num) (by positivity), key p hp]
    have h2 := h1.inv_tendsto_atTop
    have h3 := h2.const_sub (1:ℝ)
    simpa [one_div] using h3
  · intro p t hp ht
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp
    have hp0 : (0:ℝ) < p := by linarith
    set q : ℝ := (p:ℝ) ^ ((1:ℝ)/2) with hq
    have hq0 : 0 < q := Real.rpow_pos_of_pos hp0 _
    have hq1 : 1 < q := Real.one_lt_rpow (by linarith) (by norm_num)
    have hqq : q * q = p := by
      rw [hq, ← Real.rpow_add hp0]; norm_num
    set r := q⁻¹ with hr
    have hr0 : 0 < r := inv_pos.2 hq0
    have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hq1
    have hs : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * 2 * r ^ (k+1)) := by
      have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
      have A := summable_pow_mul_geometric_of_norm_lt_one 1 hn
      have B := summable_geometric_of_norm_lt_one hn
      have C := (A.mul_left (2*r)).add (B.mul_left (4*r))
      refine C.congr (fun k => ?_)
      push_cast; ring
    refine Summable.of_norm_bounded hs (fun k => ?_)
    have e : (p:ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) = q ^ (k+1) := by
      rw [hq, ← Real.rpow_natCast ((p:ℝ) ^ ((1:ℝ)/2)), ← Real.rpow_mul hp0.le]
      congr 1; ring
    have hk := ht k
    rw [e] at hk
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp0 _), div_le_iff₀ (pow_pos hp0 _)]
    refine hk.trans (le_of_eq ?_)
    rw [← hqq, mul_pow, hr, inv_pow]
    field_simp
