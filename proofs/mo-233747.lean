import OMAStatements.S_mo_233747
import Mathlib

open OMA.S_mo_233747
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_233747.main := by
  intro A _ B _ E M U V h1 h2
  unfold IsOFS at h1 h2 ⊢
  obtain ⟨hf1, hl1⟩ := h1
  obtain ⟨hf2, hl2⟩ := h2
  refine ⟨?_, ?_⟩
  · intro X Y f
    obtain ⟨Z1, e1, m1, he1, hm1, hc1⟩ := hf1 f.1
    obtain ⟨Z2, e2, m2, he2, hm2, hc2⟩ := hf2 f.2
    exact ⟨(Z1, Z2), (e1, e2), (m1, m2), ⟨he1, he2⟩, ⟨hm1, hm2⟩, Prod.ext hc1 hc2⟩
  · intro X Y Z W e m u v he hm hsq
    have hsq1 : e.1 ≫ v.1 = u.1 ≫ m.1 := congrArg Prod.fst hsq
    have hsq2 : e.2 ≫ v.2 = u.2 ≫ m.2 := congrArg Prod.snd hsq
    obtain ⟨d1, ⟨hd1a, hd1b⟩, hu1⟩ := hl1 e.1 m.1 u.1 v.1 he.1 hm.1 hsq1
    obtain ⟨d2, ⟨hd2a, hd2b⟩, hu2⟩ := hl2 e.2 m.2 u.2 v.2 he.2 hm.2 hsq2
    refine ⟨(d1, d2), ⟨Prod.ext hd1a hd2a, Prod.ext hd1b hd2b⟩, ?_⟩
    rintro d ⟨k1, k2⟩
    exact Prod.ext (hu1 d.1 ⟨congrArg Prod.fst k1, congrArg Prod.fst k2⟩)
      (hu2 d.2 ⟨congrArg Prod.snd k1, congrArg Prod.snd k2⟩)
