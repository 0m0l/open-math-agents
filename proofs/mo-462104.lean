import OMAStatements.S_mo_462104

theorem OMA.solution : type_of% @OMA.S_mo_462104.main := by
  intro k G U V W H _ _ _ _ _ _ _ _ _ _ R D E q a b c _ hq hz hd he h1 hm hr
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  obtain ⟨p, hp⟩ := q.exists_extend
  have sectionQ (x : H) : q (s x) = x := DFunLike.congr_fun hs x
  have extQ (x : LinearMap.ker E) : p x.val = q x := DFunLike.congr_fun hp x
  let t (g : G) (x : LinearMap.ker E) : LinearMap.ker E :=
    ⟨b g x.val, by
      rw [LinearMap.mem_ker, he, LinearMap.mem_ker.mp x.property, map_zero]⟩
  let r (g : G) := p.comp ((b g).comp ((LinearMap.ker E).subtype.comp s))
  have desc (g : G) (x : LinearMap.ker E) : r g (q x) = q (t g x) := by
    change p (t g (s (q x))).val = _
    rw [extQ, ← sub_eq_zero, ← map_sub, hz]
    obtain ⟨u, hu⟩ := (hz (s (q x) - x)).mp (by rw [map_sub, sectionQ, sub_self])
    refine ⟨a g u, ?_⟩
    rw [← hd, hu]
    exact map_sub (b g) _ _
  refine ⟨r, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g x y e
    rw [desc, show t g x = y from Subtype.ext e]
  · intro x
    obtain ⟨v, rfl⟩ := hq x
    rw [desc, show t 1 v = v from Subtype.ext (h1 _)]
  · intro g h x
    obtain ⟨v, rfl⟩ := hq x
    rw [desc, desc, desc, show t (g * h) v = t g (t h v) from Subtype.ext (hm _ _ _)]
  · intro x l
    exact hr (s x).val (l.comp p)
  · intro r' h
    funext g
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := hq x
    exact (h.1 g v (t g v) rfl).trans (desc g v).symm
