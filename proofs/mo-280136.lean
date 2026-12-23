import OMAStatements.S_mo_280136
import Mathlib

-- Problem: mo-280136
-- Upstream: https://mathoverflow.net/questions/280136
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_280136.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro k M Y _ _ _ _ _ dM dY hm hy
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro s f m
      simp [map_zsmul, hm, hy]
    · simp [sub_eq_zero]
    · simp [sub_neg_eq_add]
  · intro X A M T _ _ _ _ dx ex da ea dm r l t he hx hd hm hr her hl
    dsimp only
    constructor
    · intro x m
      simp [hx, hd, he, hm]
    · intro x a m
      simp only [hr, her, hl, map_add, AddMonoidHom.add_apply]
      abel
  · intro I J A _ B _ X _ M _ Y _ dx ex dm dy ax ml mr ay bal adj cur unc
    refine ⟨?_, ?_, fun _ => rfl, fun _ => rfl⟩
    · intro f h
      refine ⟨h.1, h.2.1, ?_⟩
      intro a b x m
      exact eq_sub_iff_add_eq.mpr (h.2.2 a b x m).symm
    · intro g h
      refine ⟨h.1, h.2.1, ?_⟩
      intro a b x m
      exact (eq_sub_iff_add_eq.mp (h.2.2 a b x m)).symm
  · intro I J i A _ B _ M _ Y _ ident comp da ea dm dy ml mr ay hi hu hc hr hd he hm bal mor ev extend
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f h
      refine ⟨fun b c m t => h.2.1 i b c (ident i) m t, ?_⟩
      intro b m
      simpa [ev, hd, he] using h.2.2 i b (ident i) m
    · intro g h
      refine ⟨?_, ?_, ?_⟩
      · intro a c b u v m
        exact congrArg (g b) (hc a c b u v m)
      · intro a b c u m t
        exact (congrArg (g c) (hr a b c u m t)).trans (h.1 b c (ml u m) t)
      · intro a b u m
        change dy b (g b (ml u m)) = g b _ + g b _
        rw [h.2, hm, map_add]
    · intro f h
      funext a b
      apply AddMonoidHom.ext
      intro u
      apply AddMonoidHom.ext
      intro m
      simpa [extend, ev, hi] using (h.1 a i b (ident i) u m).symm
    · intro g
      funext b
      apply AddMonoidHom.ext
      intro m
      exact congrArg (g b) (hu b m)
  · intro k M Y Z _ _ _ _ _ _ _ dm dy dz p hp
    dsimp only
    intro s f m
    simp [hp, map_zsmul]
  · intro E F _ _ de df p he _ hp sur ac
    constructor
    · intro z hz
      obtain ⟨x, hx⟩ := sur z
      obtain ⟨y, hy, hdy⟩ := ac (de x) (he x) (by rw [← hp, hx, hz])
      exact ⟨x - y, by rw [map_sub, hdy, sub_self], by rw [map_sub, hx, hy, sub_zero]⟩
    · rintro e he' ⟨w, hw⟩
      obtain ⟨x, hx⟩ := sur w
      obtain ⟨y, _, hy⟩ := ac (e - de x) (by rw [map_sub, he', he, sub_self])
        (by rw [map_sub, ← hp, hx, hw, sub_self])
      exact ⟨y + x, by rw [map_add, hy, sub_add_cancel]⟩
