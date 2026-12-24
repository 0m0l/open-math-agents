import OMAStatements.S_mo_86094
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_86094.main := by
  intro L H R M K T _ _ _ _ _ _ a b c d l f r h1 h2 hl hr
  obtain ⟨ha, hb, hab⟩ := h1
  obtain ⟨hc, hd, hcd⟩ := h2
  constructor
  · rintro ⟨fi, fs⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      apply ha
      apply fi
      rw [hl, hl, hxy]
    · intro t
      obtain ⟨k, rfl⟩ := hd t
      obtain ⟨y, rfl⟩ := fs k
      exact ⟨b y, (hr y).symm⟩
    · intro m
      obtain ⟨y, hy⟩ := fs (c m)
      refine ⟨b y, ⟨y, rfl, hy⟩, ?_⟩
      rintro z ⟨y', rfl, hy'⟩
      rw [fi (hy'.trans hy.symm)]
  · rintro ⟨li, rs, hz⟩
    constructor
    · rw [injective_iff_map_eq_zero]
      intro y hy
      have h0 : b y = 0 := (hz 0).unique ⟨y, rfl, by rw [hy, map_zero]⟩
        ⟨0, map_zero b, by rw [map_zero, map_zero]⟩
      obtain ⟨x, rfl⟩ := (hab y).1 h0
      have h3 : l x = 0 := hc (by rw [← hl, hy, map_zero])
      have h4 : x = 0 := li (by rw [h3, map_zero])
      rw [h4, map_zero]
    · intro k
      obtain ⟨z, hz'⟩ := rs (d k)
      obtain ⟨y, rfl⟩ := hb z
      obtain ⟨m, hm⟩ := (hcd (k - f y)).1 (by rw [map_sub, hr, hz', sub_self])
      obtain ⟨_, ⟨y', _, hy'⟩, _⟩ := hz m
      exact ⟨y' + y, by rw [map_add, hy', hm, sub_add_cancel]⟩
