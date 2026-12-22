import OMAStatements.S_mo_340242
import Mathlib

-- Problem: mo-340242
-- Upstream: https://mathoverflow.net/questions/340242
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_340242.main := by
  have hinj : ∀ (E : OMA.S_mo_340242.EtSiteData) (G : OMA.S_mo_340242.AbelianSchemeData E)
      (T : OMA.S_mo_340242.EtaleGTorsor G) (V : E.Obj) (s₁ s₂ : T.Sect V),
      T.toGen s₁ = T.toGen s₂ → s₁ = s₂ := by
    intro E G T V s₁ s₂ h
    obtain ⟨a, ha⟩ := T.act_surj s₁ s₂
    have h1 : T.genAct (T.toGen s₁) (G.toGen a) = T.genAct (T.toGen s₁) G.genOne := by
      rw [← T.toGen_act, ha, T.genAct_one, h]
    have h2 : G.toGen a = G.toGen G.one := by
      rw [T.genAct_inj _ h1, G.toGen_one]
    have h3 : a = G.one := G.toGen_inj h2
    rw [← ha, h3, T.act_one]
  have hadj : ∀ (E : OMA.S_mo_340242.EtSiteData) (G : OMA.S_mo_340242.AbelianSchemeData E)
      (T : OMA.S_mo_340242.EtaleGTorsor G) (V : E.Obj) (t : T.Sect V) (z : T.GenSect V),
      ∃ s : T.Sect V, T.toGen s = z := by
    intro E G T V t z
    obtain ⟨g, hg⟩ := T.genAct_surj (T.toGen t) z
    obtain ⟨a, ha⟩ := G.weil_ext g
    exact ⟨T.act t a, by rw [T.toGen_act, ha, hg]⟩
  have hglue : ∀ (E : OMA.S_mo_340242.EtSiteData) (G : OMA.S_mo_340242.AbelianSchemeData E)
      (T : OMA.S_mo_340242.EtaleGTorsor G) (P V : E.Obj) (p : E.Hom P V) (s : T.Sect P),
      E.isEtaleCover p →
      (∀ (W : E.Obj) (q1 q2 : E.Hom W P), E.comp q1 p = E.comp q2 p →
        T.toGen (T.res q1 s) = T.toGen (T.res q2 s)) → Nonempty (T.Sect V) := by
    intro E G T P V p s hp hc
    obtain ⟨t, -⟩ := T.sheaf_glue p s hp (fun q1 q2 hq => hinj E G T _ _ _ (hc _ q1 q2 hq))
    exact ⟨t⟩
  have hcov : ∀ (E : OMA.S_mo_340242.EtSiteData) (G : OMA.S_mo_340242.AbelianSchemeData E)
      (T : OMA.S_mo_340242.EtaleGTorsor G) (V : E.Obj),
      ∃ (P : E.Obj) (p : E.Hom P V), E.isEtaleCover p ∧ Nonempty (T.Sect P) := by
    intro E G T V
    obtain ⟨U, u, hu, ⟨x⟩⟩ := T.etale_nonempty
    obtain ⟨P, p1, p2, -, hp2⟩ := E.etale_pullback u (E.toBase V) hu
    exact ⟨P, p2, hp2, ⟨T.res p1 x⟩⟩
  have hex : ∀ (E : OMA.S_mo_340242.EtSiteData) (G : OMA.S_mo_340242.AbelianSchemeData E)
      (T : OMA.S_mo_340242.EtaleGTorsor G) (V : E.Obj) (z : T.GenSect V),
      ∃ s : T.Sect V, T.toGen s = z := by
    intro E G T V z
    obtain ⟨P, p, hp, ⟨x⟩⟩ := hcov E G T V
    obtain ⟨sP, hsP⟩ := hadj E G T P x (T.genRes p z)
    obtain ⟨t⟩ := hglue E G T P V p sP hp (by
      intro W q1 q2 hq
      rw [← T.toGen_nat, ← T.toGen_nat, hsP, T.genRes_comp, T.genRes_comp, hq])
    exact hadj E G T V t z
  have hφinj : ∀ (E : OMA.S_mo_340242.EtSiteData) (G : OMA.S_mo_340242.AbelianSchemeData E)
      (T₁ T₂ : OMA.S_mo_340242.EtaleGTorsor G) (φ : OMA.S_mo_340242.GenericTorsorMor T₁ T₂)
      (V : E.Obj) (z z' : T₁.GenSect V), φ.map z = φ.map z' → z = z' := by
    intro E G T₁ T₂ φ V z z' h
    obtain ⟨g, hg⟩ := T₁.genAct_surj z z'
    have h1 : T₂.genAct (φ.map z) g = T₂.genAct (φ.map z) G.genOne := by
      rw [← φ.map_act, hg, T₂.genAct_one, h]
    rw [← hg, T₂.genAct_inj _ h1, T₁.genAct_one]
  refine ⟨?_, ?_, ?_⟩
  · intro E G T
    refine ⟨hinj E G T, ?_, ?_⟩
    · intro V sη
      obtain ⟨s, hs⟩ := hex E G T V sη
      exact ⟨s, hs, fun s' hs' => hinj E G T V _ _ (hs'.trans hs.symm)⟩
    · constructor
      · rintro ⟨s⟩
        exact ⟨T.toGen s⟩
      · rintro ⟨z⟩
        obtain ⟨s, -⟩ := hex E G T E.base z
        exact ⟨s⟩
  · intro E G T₁ T₂ φ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro V x
      obtain ⟨y, hy⟩ := hex E G T₂ V (φ.map (T₁.toGen x))
      exact ⟨y, hy, fun y' hy' => hinj E G T₂ V _ _ (hy'.trans hy.symm)⟩
    · intro V y
      obtain ⟨P, p, hp, ⟨x⟩⟩ := hcov E G T₁ V
      obtain ⟨g, hg⟩ := T₂.genAct_surj (φ.map (T₁.toGen x)) (T₂.toGen (T₂.res p y))
      obtain ⟨a, ha⟩ := G.weil_ext g
      have hx' : φ.map (T₁.toGen (T₁.act x a)) = T₂.toGen (T₂.res p y) := by
        rw [T₁.toGen_act, φ.map_act, ha, hg]
      obtain ⟨t⟩ := hglue E G T₁ P V p (T₁.act x a) hp (by
        intro W q1 q2 hq
        apply hφinj E G T₁ T₂ φ W
        rw [← T₁.toGen_nat, ← T₁.toGen_nat, φ.map_nat, φ.map_nat, hx', T₂.toGen_nat,
          T₂.toGen_nat, T₂.res_comp, T₂.res_comp, hq])
      obtain ⟨g', hg'⟩ := T₂.genAct_surj (φ.map (T₁.toGen t)) (T₂.toGen y)
      obtain ⟨b, hb⟩ := G.weil_ext g'
      refine ⟨T₁.act t b, ?_, ?_⟩
      · rw [T₁.toGen_act, φ.map_act, hb, hg']
      · intro x' hx''
        apply hinj E G T₁ V
        apply hφinj E G T₁ T₂ φ V
        rw [← hx'', T₁.toGen_act, φ.map_act, hb, hg']
    · intro U V f x y h
      rw [← T₂.toGen_nat, h, ← φ.map_nat, T₁.toGen_nat]
    · intro V x y a h
      rw [T₂.toGen_act, h, ← φ.map_act, T₁.toGen_act]
  · intro A a ha
    refine ⟨⟨fun _ => A.one⟩, ?_⟩
    rintro ⟨f, hc, hf⟩
    apply ha
    have h1 : f false = A.mul (f false) a := by rw [← hf, hc true false]
    calc a = A.mul (A.mul (A.inv (f false)) (f false)) a := by rw [A.inv_mul, A.one_mul]
      _ = A.mul (A.inv (f false)) (A.mul (f false) a) := A.mul_assoc _ _ _
      _ = A.mul (A.inv (f false)) (f false) := by rw [← h1]
      _ = A.one := A.inv_mul _
