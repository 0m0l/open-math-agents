import OMAStatements.S_mo_233747

open CategoryTheory OMA.S_mo_233747

theorem OMA.solution : type_of% @OMA.S_mo_233747.main := by
  intro A _ B _ E M U V hA hB
  constructor
  · intro X Y f
    obtain ⟨ZA, ea, ma, hea, hma, ha⟩ := hA.1 f.1
    obtain ⟨ZB, eb, mb, heb, hmb, hb⟩ := hB.1 f.2
    exact ⟨(ZA, ZB), (ea, eb), (ma, mb), ⟨hea, heb⟩, ⟨hma, hmb⟩,
      Prod.ext ha hb⟩
  · intro X Y Z W e m u v he hm hs
    obtain ⟨da, ⟨ha₁, ha₂⟩, hua⟩ :=
      hA.2 e.1 m.1 u.1 v.1 he.1 hm.1 (congrArg Prod.fst hs)
    obtain ⟨db, ⟨hb₁, hb₂⟩, hub⟩ :=
      hB.2 e.2 m.2 u.2 v.2 he.2 hm.2 (congrArg Prod.snd hs)
    refine ⟨(da, db), ⟨Prod.ext ha₁ hb₁, Prod.ext ha₂ hb₂⟩, ?_⟩
    intro d hd
    exact Prod.ext
      (hua d.1 ⟨congrArg Prod.fst hd.1, congrArg Prod.fst hd.2⟩)
      (hub d.2 ⟨congrArg Prod.snd hd.1, congrArg Prod.snd hd.2⟩)
