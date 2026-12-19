import OMAStatements.S_mo_189050
import Mathlib

namespace OMA.MO189050

open OMA.S_mo_189050

open OMA.S_mo_189050

open Filter Topology
open OMA.S_mo_189050
theorem main' : 
    ¬ ∃ (f : Plane → Plane) (L : Plane →L[ℂ] Plane),
      f 0 = 0 ∧ HasFDerivAt f L 0 ∧ Function.Surjective L ∧
      ∀ᶠ p in 𝓝 (0 : Plane), boundary p → (f p).1 * (f p).2 = 0
    := by
  rintro ⟨f, L, hf0, hfd, hsurj, hev⟩
  have key : ∀ v : Plane, boundary v → (L v).1 * (L v).2 = 0 := by
    intro v hv
    have hbd : ∀ t : ℂ, boundary (t • v) := by
      intro t
      rcases hv with h | h | h
      · exact Or.inl (show t * v.1 = 0 by rw [h, mul_zero])
      · exact Or.inr (Or.inl (show t * v.2 = 0 by rw [h, mul_zero]))
      · exact Or.inr (Or.inr (show t * v.1 = t * v.2 by rw [h]))
    have ht : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun t : ℂ => t • v := continuous_id.smul continuous_const
      have h0 := hc.tendsto 0
      simpa using h0
    have h1 : HasDerivAt (fun t : ℂ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have h2 : HasFDerivAt f L ((0 : ℂ) • v) := by
      rw [zero_smul]
      exact hfd
    have hg : HasDerivAt (fun t : ℂ => f (t • v)) (L v) 0 := h2.comp_hasDerivAt 0 h1
    have g1 : HasDerivAt (fun t : ℂ => (f (t • v)).1) (L v).1 0 := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hg
    have g2 : HasDerivAt (fun t : ℂ => (f (t • v)).2) (L v).2 0 := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hg
    have s := (hasDerivAt_iff_tendsto_slope.mp g1).mul (hasDerivAt_iff_tendsto_slope.mp g2)
    have hz : (fun t : ℂ => slope (fun t : ℂ => (f (t • v)).1) 0 t * slope (fun t : ℂ => (f (t • v)).2) 0 t) =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => (0 : ℂ) := by
      filter_upwards [(ht.eventually hev).filter_mono nhdsWithin_le_nhds] with t htt
      have e := htt (hbd t)
      rw [slope_def_field, slope_def_field]
      simp only [zero_smul, hf0, Prod.fst_zero, Prod.snd_zero, sub_zero]
      rw [div_mul_div_comm, e, zero_div]
    exact tendsto_nhds_unique (s.congr' hz) tendsto_const_nhds
  have hLin : ∀ u : Plane, L u = u.1 • L (1, 0) + u.2 • L (0, 1) := by
    intro u
    rw [← map_smul L, ← map_smul L, ← map_add L]
    congr 1
    ext <;> simp
  obtain ⟨p, hp⟩ := hsurj (1, 0)
  obtain ⟨q, hq⟩ := hsurj (0, 1)
  have k1 := key (1, 0) (Or.inr (Or.inl rfl))
  have k2 := key (0, 1) (Or.inl rfl)
  have k3 := key (1, 1) (Or.inr (Or.inr rfl))
  have e31 : (L (1, 1)).1 = 1 * (L (1, 0)).1 + 1 * (L (0, 1)).1 := congrArg Prod.fst (hLin (1, 1))
  have e32 : (L (1, 1)).2 = 1 * (L (1, 0)).2 + 1 * (L (0, 1)).2 := congrArg Prod.snd (hLin (1, 1))
  have hp1 : p.1 * (L (1, 0)).1 + p.2 * (L (0, 1)).1 = 1 := congrArg Prod.fst ((hLin p).symm.trans hp)
  have hp2 : p.1 * (L (1, 0)).2 + p.2 * (L (0, 1)).2 = 0 := congrArg Prod.snd ((hLin p).symm.trans hp)
  have hq2 : q.1 * (L (1, 0)).2 + q.2 * (L (0, 1)).2 = 1 := congrArg Prod.snd ((hLin q).symm.trans hq)
  have hsum : (L (1, 0)).1 * (L (0, 1)).2 + (L (0, 1)).1 * (L (1, 0)).2 = 0 := by
    linear_combination k3 - (L (1, 1)).2 * e31 - ((L (1, 0)).1 + (L (0, 1)).1) * e32 - k1 - k2
  have hsq : ((L (1, 0)).1 * (L (0, 1)).2) ^ 2 = 0 := by
    linear_combination ((L (1, 0)).1 * (L (0, 1)).2) * hsum - ((L (0, 1)).1 * (L (0, 1)).2) * k1
  have H1 : (L (1, 0)).1 * (L (0, 1)).2 = 0 := (pow_eq_zero_iff two_ne_zero).mp hsq
  have H2 : (L (0, 1)).1 * (L (1, 0)).2 = 0 := by
    linear_combination hsum - H1
  have h10 : (1 : ℂ) = 0 := by
    linear_combination (-(q.1 * (L (1, 0)).2 + q.2 * (L (0, 1)).2)) * hp1 - hq2 + (q.1 * (L (1, 0)).1 + q.2 * (L (0, 1)).1) * hp2 + (p.1 * q.2 - p.2 * q.1) * H1 - (p.1 * q.2 - p.2 * q.1) * H2
  exact one_ne_zero h10

end OMA.MO189050

theorem OMA.solution : type_of% @OMA.S_mo_189050.main := by
  exact OMA.MO189050.main'
