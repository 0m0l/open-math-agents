import OMAStatements.S_mo_317248

open OMA.S_mo_317248

theorem OMA.solution : type_of% @OMA.S_mo_317248.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C L M N u v s t a b c hu hv ha hb hc q
    obtain ⟨x, hx, hax⟩ := ha q.val.1
    obtain ⟨y, hy, hby⟩ := hb q.val.2
    have hxy : u x = v y := by
      apply hc
      rw [← hu x, ← hv y, hx, hy]
      exact q.property
    refine ⟨⟨(x, y), hxy⟩, Subtype.ext (Prod.ext hx hy), ?_⟩
    intro p hp
    apply Subtype.ext
    apply Prod.ext
    · exact hax _ (congrArg (fun z : D s t => z.val.1) hp)
    · exact hby _ (congrArg (fun z : D s t => z.val.2) hp)
  · intro A B C u v
    constructor
    · intro hv x
      obtain ⟨y, hy, huy⟩ := hv (u x)
      refine ⟨⟨(x, y), hy.symm⟩, rfl, ?_⟩
      intro p hp
      apply Subtype.ext
      exact Prod.ext hp (huy _ (p.property.symm.trans (congrArg u hp)))
    · intro hu y
      obtain ⟨x, hx, hvx⟩ := hu (v y)
      refine ⟨⟨(x, y), hx⟩, rfl, ?_⟩
      intro p hp
      apply Subtype.ext
      exact Prod.ext (hvx _ (p.property.trans (congrArg v hp))) hp
  · intro G I mul e heRight heLeft ρ σ
    constructor
    · rintro ⟨f, hf, hmul, hequiv⟩
      have hfix (x : G) : f x = x := by
        simpa only [heLeft, hf] using hmul e x
      funext i
      simpa only [hfix, heRight] using hequiv i e
    · rintro rfl
      exact ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
