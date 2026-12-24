import OMAStatements.S_mo_461691
import Mathlib

namespace OMA.MO461691

open UniformSpace

universe u

theorem main' : ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V],
      (∀ K : Set V, K.Nonempty → IsClosed K → Convex ℝ K →
        ∃! x : V, x ∈ K ∧ ∀ v ∈ K, ‖x‖ ≤ ‖v‖) →
      CompleteSpace V := by
  intro V _ _ H
  have hsurj : Function.Surjective ((↑) : V → Completion V) := by
    intro xh
    by_contra hx
    have hx' : ∀ a : V, (a : Completion V) ≠ xh := fun a ha => hx ⟨a, ha⟩
    have hx0 : xh ≠ 0 := fun h0 => hx' 0 (by rw [h0, Completion.coe_zero])
    have hxpos : 0 < ‖xh‖ := norm_pos_iff.mpr hx0
    obtain ⟨g, hg1, hgx⟩ := exists_dual_vector ℝ xh (ne_of_gt hxpos)
    have hgx' : g xh = ‖xh‖ := by simpa using hgx
    have hgle : ∀ c : Completion V, g c ≤ ‖c‖ := by
      intro c
      have h := g.le_opNorm c
      rw [hg1, one_mul, Real.norm_eq_abs] at h
      exact le_trans (le_abs_self _) h
    let C : Set (Completion V) := {c | ‖c - xh‖ ^ 2 + ‖xh‖ ≤ g c}
    have hCclosed : IsClosed C :=
      isClosed_le (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
        g.continuous
    have hCconv : Convex ℝ C := by
      intro c1 h1 c2 h2 a b ha hb hab
      have h1' : ‖c1 - xh‖ ^ 2 + ‖xh‖ ≤ g c1 := h1
      have h2' : ‖c2 - xh‖ ^ 2 + ‖xh‖ ≤ g c2 := h2
      show ‖a • c1 + b • c2 - xh‖ ^ 2 + ‖xh‖ ≤ g (a • c1 + b • c2)
      obtain rfl : b = 1 - a := by linarith
      have e1 : a • c1 + (1 - a) • c2 - xh = a • (c1 - xh) + (1 - a) • (c2 - xh) := by
        simp only [smul_sub, sub_smul, one_smul]
        abel
      have e2 : ‖a • (c1 - xh) + (1 - a) • (c2 - xh)‖ ≤
          a * ‖c1 - xh‖ + (1 - a) * ‖c2 - xh‖ := by
        calc ‖a • (c1 - xh) + (1 - a) • (c2 - xh)‖
            ≤ ‖a • (c1 - xh)‖ + ‖(1 - a) • (c2 - xh)‖ := norm_add_le _ _
          _ = a * ‖c1 - xh‖ + (1 - a) * ‖c2 - xh‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
              abs_of_nonneg hb]
      rw [e1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hp := norm_nonneg (c1 - xh)
      have hq := norm_nonneg (c2 - xh)
      have hn := norm_nonneg (a • (c1 - xh) + (1 - a) • (c2 - xh))
      have hsq := mul_le_mul e2 e2 hn (le_trans hn e2)
      have hab2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖c1 - xh‖ - ‖c2 - xh‖))
      have hg1' := mul_le_mul_of_nonneg_left h1' ha
      have hg2' := mul_le_mul_of_nonneg_left h2' hb
      nlinarith
    let K : Set V := {v | (v : Completion V) ∈ C}
    have hKclosed : IsClosed K := hCclosed.preimage (Completion.continuous_coe V)
    have hKconv : Convex ℝ K := by
      intro v1 h1 v2 h2 a b ha hb hab
      show ((a • v1 + b • v2 : V) : Completion V) ∈ C
      rw [Completion.coe_add, Completion.coe_smul, Completion.coe_smul]
      exact hCconv h1 h2 ha hb hab
    have hnear : ∀ ε > 0, ∃ v ∈ K, ‖v‖ < ‖xh‖ + ε := by
      intro ε hε
      obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t * ‖xh‖ < 1 ∧ t * (‖xh‖ + 1) < ε := by
        refine ⟨min (1 / (2 * ‖xh‖)) (ε / (2 * (‖xh‖ + 1))),
          lt_min (by positivity) (by positivity), ?_, ?_⟩
        · calc min (1 / (2 * ‖xh‖)) (ε / (2 * (‖xh‖ + 1))) * ‖xh‖
              ≤ 1 / (2 * ‖xh‖) * ‖xh‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) hxpos.le
            _ = 1 / 2 := by field_simp
            _ < 1 := by norm_num
        · calc min (1 / (2 * ‖xh‖)) (ε / (2 * (‖xh‖ + 1))) * (‖xh‖ + 1)
              ≤ ε / (2 * (‖xh‖ + 1)) * (‖xh‖ + 1) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
            _ = ε / 2 := by field_simp
            _ < ε := by linarith
      have hOopen : IsOpen ({c : Completion V | ‖c - xh‖ ^ 2 + ‖xh‖ < g c} ∩
          Metric.ball ((1 + t) • xh) t) :=
        (isOpen_lt (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
          g.continuous).inter Metric.isOpen_ball
      have hOne : ({c : Completion V | ‖c - xh‖ ^ 2 + ‖xh‖ < g c} ∩
          Metric.ball ((1 + t) • xh) t).Nonempty := by
        refine ⟨(1 + t) • xh, ?_, Metric.mem_ball_self ht0⟩
        show ‖(1 + t) • xh - xh‖ ^ 2 + ‖xh‖ < g ((1 + t) • xh)
        have e : (1 + t) • xh - xh = t • xh := by
          rw [add_smul, one_smul, add_sub_cancel_left]
        rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, map_smul, smul_eq_mul, hgx']
        nlinarith [mul_pos ht0 hxpos, mul_pos (mul_pos ht0 hxpos) (sub_pos.mpr ht1)]
      obtain ⟨v, hv⟩ := Completion.denseRange_coe.exists_mem_open hOopen hOne
      refine ⟨v, show ‖(v : Completion V) - xh‖ ^ 2 + ‖xh‖ ≤ g (v : Completion V) from le_of_lt hv.1, ?_⟩
      have hd : ‖(v : Completion V) - (1 + t) • xh‖ < t := by
        have h := hv.2
        rwa [Metric.mem_ball, dist_eq_norm] at h
      have hnorm : ‖(v : Completion V)‖ ≤
          ‖(v : Completion V) - (1 + t) • xh‖ + ‖(1 + t) • xh‖ := by
        have h := norm_add_le ((v : Completion V) - (1 + t) • xh) ((1 + t) • xh)
        rwa [sub_add_cancel] at h
      rw [Completion.norm_coe, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0 : ℝ) < 1 + t)] at hnorm
      nlinarith
    obtain ⟨v1, hv1, -⟩ := hnear 1 one_pos
    obtain ⟨v0, ⟨hv0K, hv0min⟩, -⟩ := H K ⟨v1, hv1⟩ hKclosed hKconv
    have hv0C : ‖(v0 : Completion V) - xh‖ ^ 2 + ‖xh‖ ≤ g (v0 : Completion V) := hv0K
    have hne : (v0 : Completion V) - xh ≠ 0 := sub_ne_zero.mpr (hx' v0)
    have hpos : 0 < ‖(v0 : Completion V) - xh‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
    have hgv := hgle (v0 : Completion V)
    rw [Completion.norm_coe] at hgv
    have hbig : ‖xh‖ < ‖v0‖ := by linarith
    obtain ⟨v2, hv2K, hv2⟩ := hnear (‖v0‖ - ‖xh‖) (sub_pos.mpr hbig)
    have hmin := hv0min v2 hv2K
    linarith
  exact ((Completion.isUniformInducing_coe V).completeSpace_congr hsurj).mpr inferInstance

end OMA.MO461691

theorem OMA.solution : type_of% @OMA.S_mo_461691.main := by
  exact OMA.MO461691.main'
