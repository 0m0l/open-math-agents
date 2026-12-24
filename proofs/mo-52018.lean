import OMAStatements.S_mo_52018

/-!
Source: https://mathoverflow.net/questions/52018
Credit: @Kay0k1

Opposite-algebra mechanism at the level of coefficient sets: flipping left and right tests gives a homeomorphism for finite simultaneous approximation neighborhoods. Conditional on this presentation and a bijective flip; no factor construction or nonisomorphism proof.
-/

theorem OMA.solution : type_of% @OMA.S_mo_52018.main := by
  intro X Y T _ _ A B e flip basis ha hb U
  rw [ha,hb]
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨f,hf,S,r,hr,k⟩ := h x hy
    classical
    refine ⟨Function.swap f,(flip x f).mp hf,S.image Prod.swap,r,hr,?_⟩
    rintro w ⟨g,hg,d⟩
    obtain ⟨v,rfl⟩ := e.surjective w
    exact k v ⟨Function.swap g,(flip v _).mpr hg,fun t ht => d t.swap (Finset.mem_image_of_mem _ ht)⟩
  · intro h x hx
    obtain ⟨f,hf,S,r,hr,k⟩ := h (e x) hx
    classical
    refine ⟨Function.swap f,(flip x _).mpr hf,S.image Prod.swap,r,hr,?_⟩
    rintro w ⟨g,hg,d⟩
    exact k (e w) ⟨Function.swap g,(flip w g).mp hg,fun t ht => d t.swap (Finset.mem_image_of_mem _ ht)⟩
