import OMAReductions.R_mo_260431_R1
import Mathlib

/-!
Take four points `a < b < c < d` of `P` (via `Finset.orderEmbOfFin`) and suppose `s ∈ D` cuts out
`{a, c}`, so `a, c ∈ s` and `b, d ∉ s`. If `s` is order-connected it contains `b`, between `a` and
`c`; if `[0, 1] \ s` is order-connected it contains `b` and `d`, hence `c`. Either way a
contradiction, so `{a, c}` is not cut out and `P` is not shattered.
-/


open OMA.S_mo_260431 in
theorem OMA.solution : OMA.R_mo_260431_R1.H2 := by
  intro P hP hsub hsh
  obtain ⟨T, hTP, hT⟩ : ∃ T ⊆ P, T.card = 4 := by
    exact Finset.exists_subset_card_eq hP
  set e := T.orderEmbOfFin hT with he
  have hmem : ∀ i, e i ∈ (P : Set ℝ) := fun i => Finset.mem_coe.mpr (hTP (Finset.orderEmbOfFin_mem T hT i))
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  have h23 : e 2 < e 3 := e.strictMono (by decide)
  obtain ⟨s, ⟨-, hsoc⟩, hsP⟩ := hsh {e 0, e 2} (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hmem 0
    · exact hmem 2)
  have h := Set.ext_iff.mp hsP
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  have ha : e 0 ∈ s := ((h (e 0)).mpr (Or.inl rfl)).1
  have hc : e 2 ∈ s := ((h (e 2)).mpr (Or.inr rfl)).1
  have hb : e 1 ∉ s := by
    intro hb
    rcases (h (e 1)).mp ⟨hb, hmem 1⟩ with h' | h'
    · exact absurd h' h01.ne'
    · exact absurd h' h12.ne
  have hd : e 3 ∉ s := by
    intro hd
    rcases (h (e 3)).mp ⟨hd, hmem 3⟩ with h' | h'
    · exact absurd h' (h01.trans (h12.trans h23)).ne'
    · exact absurd h' h23.ne'
  rcases hsoc with hs | hs
  · exact hb (hs.out ha hc ⟨h01.le, h12.le⟩)
  · have hb' : e 1 ∈ Set.Icc 0 1 \ s := ⟨hsub (hmem 1), hb⟩
    have hd' : e 3 ∈ Set.Icc 0 1 \ s := ⟨hsub (hmem 3), hd⟩
    exact (hs.out hb' hd' ⟨h12.le, h23.le⟩).2 hc
