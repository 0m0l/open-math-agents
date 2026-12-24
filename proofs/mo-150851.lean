import OMAStatements.S_mo_150851
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Filter Set Topology OMA.S_mo_150851

theorem OMA.solution : type_of% @OMA.S_mo_150851.main := by
  intro C F δ v L hd hv hc hf
  have inv (h : ℝ) (hh : h ∈ Ico 0 (v*δ)) : inverseClock C h = h/v := by
    have hu : h/v < δ := (div_lt_iff₀ hv).mpr (by rw [mul_comm]; exact hh.2)
    have hl := div_nonneg hh.1 hv.le
    let S := {s : ℝ | 0 ≤ s ∧ h < C s}
    have ne : S.Nonempty := ⟨δ, hd.le, by rw [hc δ ⟨hd.le, le_rfl⟩]; exact hh.2⟩
    have lb : ∀ s ∈ S, h/v ≤ s := by
      intro s hs
      by_cases hsd : s ≤ δ
      · apply (div_le_iff₀ hv).mpr
        rw [mul_comm, ← hc s ⟨hs.1, hsd⟩]
        exact hs.2.le
      exact hu.le.trans (le_of_not_ge hsd)
    change sInf S = h/v
    refine le_antisymm ?_ (le_csInf ne lb)
    by_contra! hlt
    obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hu hlt)
    have hs0 := hl.trans hs.le
    have mem : s ∈ S := by
      refine ⟨hs0, ?_⟩
      rw [hc s ⟨hs0, (lt_min_iff.mp hs').1.le⟩, mul_comm]
      exact (div_lt_iff₀ hv).mp hs
    exact (lt_min_iff.mp hs').2.not_ge (csInf_le ⟨h/v, lb⟩ mem)
  refine ⟨inv, ?_⟩
  have ht : Tendsto (fun h : ℝ => h/v) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [id_eq, zero_div] using
        (tendsto_nhdsWithin_of_tendsto_nhds (a := 0) (s := Ioi (0 : ℝ)) (tendsto_id.div_const v))
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact div_pos hh hv
  have pos := mul_pos hv hd
  refine ((hf.comp ht).div_const v).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds pos)]
    with h hh hu
  have hp : 0 < h := hh
  simp only [Function.comp_apply, inv h ⟨hp.le,hu⟩, inv 0 ⟨le_rfl,pos⟩, zero_div]
  field_simp
