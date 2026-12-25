import OMAStatements.S_mo_308744
import Mathlib.Topology.Homeomorph.Lemmas

open OMA.S_mo_308744

theorem OMA.solution : type_of% @OMA.S_mo_308744.main := by
  refine ⟨?_, ⟨strictMono_id, continuous_id, Function.bijective_id⟩, ?_, ?_⟩
  · intro f hf hb
    obtain ⟨x, hx⟩ := hb.2 0
    obtain ⟨y, hy⟩ := hb.2 1
    constructor
    · apply le_antisymm _ unitInterval.nonneg'
      calc
        f 0 ≤ f x := hf.monotone unitInterval.nonneg'
        _ = 0 := hx
    · apply le_antisymm unitInterval.le_one'
      calc
        1 = f y := hy.symm
        _ ≤ f 1 := hf.monotone unitInterval.le_one'
  · rintro f g ⟨hf, hfc, hfb⟩ ⟨hg, hgc, hgb⟩
    exact ⟨hf.comp hg, hfc.comp hgc, hfb.comp hgb⟩
  · rintro f ⟨hf, hc, hb⟩
    let e := Equiv.ofBijective f hb
    have he : Continuous e := hc
    refine ⟨e.symm, ⟨?_, he.continuous_symm_of_equiv_compact_to_t2, e.symm.bijective⟩,
      e.symm_apply_apply, e.apply_symm_apply⟩
    intro x y hxy
    apply hf.lt_iff_lt.mp
    change e (e.symm x) < e (e.symm y)
    simpa only [Equiv.apply_symm_apply] using hxy
