import OMAStatements.S_mo_232546
import Mathlib

open Set Metric OMA.S_mo_232546

lemma OMA.conv_aux_232546 {M : Type*} [MetricSpace M] (hC : CATZero (M := M)) (T : Set M) (r : ℝ) :
    GeodesicallyConvex {y : M | ∀ a ∈ T, dist y a ≤ r} := by
  intro x y z hx hy hxyz a ha
  have hxa : dist x a ≤ r := hx a ha
  have hya : dist y a ≤ r := hy a ha
  by_cases h0 : dist x y = 0
  · have hxy : x = y := dist_eq_zero.mp h0
    subst hxy
    have hz0 : dist x z = 0 := by
      linarith [dist_nonneg (x := x) (y := z), dist_nonneg (x := z) (y := x)]
    have hz : x = z := dist_eq_zero.mp hz0
    subst hz
    exact hxa
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
    set t := dist x z / dist x y with ht
    have ht0 : 0 ≤ t := div_nonneg dist_nonneg dist_nonneg
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one hpos]; linarith [dist_nonneg (x := z) (y := y)]
    have h1 : dist x z = t * dist x y := by rw [ht]; field_simp
    have h2 : dist z y = (1 - t) * dist x y := by rw [sub_mul, ← h1]; linarith
    have key := hC.2 x y z a t ht0 ht1 h1 h2
    have hr : 0 ≤ r := le_trans dist_nonneg hxa
    have hxa2 : dist x a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hxa 2
    have hya2 : dist y a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hya 2
    have e1 : (1 - t) * dist x a ^ 2 ≤ (1 - t) * r ^ 2 :=
      mul_le_mul_of_nonneg_left hxa2 (sub_nonneg.mpr ht1)
    have e2 : t * dist y a ^ 2 ≤ t * r ^ 2 := mul_le_mul_of_nonneg_left hya2 ht0
    have e3 : 0 ≤ t * (1 - t) * dist x y ^ 2 :=
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
    have hsq : dist z a ^ 2 ≤ r ^ 2 := by nlinarith
    by_contra hcon
    push_neg at hcon
    nlinarith [dist_nonneg (x := z) (y := a)]

theorem OMA.solution : type_of% @OMA.S_mo_232546.main := by
  intro M _ _ hC S
  apply le_antisymm
  · rcases eq_or_ne (ediam S) ⊤ with h | h
    · rw [h]; exact le_top
    · set r := (ediam S).toReal with hr
      have hSr : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ r := by
        intro a ha b hb
        have := edist_le_ediam_of_mem ha hb
        rw [edist_dist] at this
        exact (ENNReal.ofReal_le_iff_le_toReal h).mp this
      have hA : geodesicHull S ⊆ {y | ∀ a ∈ S, dist y a ≤ r} :=
        sInter_subset_of_mem (show _ ∈ {K | S ⊆ K ∧ GeodesicallyConvex K} from
          ⟨fun y hy a ha => hSr y hy a ha, OMA.conv_aux_232546 hC S r⟩)
      have hB : geodesicHull S ⊆ {y | ∀ a ∈ geodesicHull S, dist y a ≤ r} := by
        apply sInter_subset_of_mem (show _ ∈ {K | S ⊆ K ∧ GeodesicallyConvex K} from ?_)
        refine ⟨fun s hs a ha => ?_, OMA.conv_aux_232546 hC _ r⟩
        rw [dist_comm]; exact hA ha s hs
      apply ediam_le
      intro x hx y hy
      rw [edist_dist, ← ENNReal.ofReal_toReal h]
      exact ENNReal.ofReal_le_ofReal (hB hx y hy)
  · exact ediam_mono (subset_sInter fun K hK => hK.1)
