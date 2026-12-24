import OMAReductions.R_opg_direct_proof_of_a_theorem_about_compact_funcoids_R1

open OMA.S_opg_direct_proof_of_a_theorem_about_compact_funcoids Set Filter

theorem OMA.solution : OMA.R_opg_direct_proof_of_a_theorem_about_compact_funcoids_R1.H1 := by
  rintro A δ g - hT1 hComp hReflG hSymG hTransG rfl
  have hP := (le_generate_iff.2 fun _ ⟨F, hF, G, hG, e⟩ => ⟨_, inter_mem (hSymG.le hF) hG, fun p ⟨b, h1, h2⟩ => e ▸ ⟨b, h1.1, h2.2⟩⟩ :
      (⟨{V | ∃ S ∈ g, relComp S (Prod.swap ⁻¹' S) ⊆ V}, ⟨_, univ_mem, subset_univ _⟩, fun ⟨S, hS, h⟩ e => ⟨S, hS, h.trans e⟩,
        fun ⟨S, hS, h⟩ ⟨T, hT, k⟩ => ⟨_, inter_mem hS hT, fun p ⟨b, h1, h2⟩ => ⟨h ⟨b, h1.1, h2.1⟩, k ⟨b, h1.2, h2.2⟩⟩⟩⟩ : Filter _) ≤ rldComp g g).trans hTransG
  have hlim : ∀ u : Ultrafilter A, ∃ x, (∀ W ∈ g, {y | (y, x) ∈ W} ∈ u) ∧ FilterRel (fcdOfRld g) (pure x) u := by
    intro u
    obtain ⟨x, hx⟩ := principal_neBot_iff.1 ⟨hComp.2 u (NeBot.ne (u.neBot.mono (le_generate_iff.2 fun T ⟨X, hX, hd⟩ => mem_of_superset hX fun y hy => of_not_not fun h => hd fun V hV => ⟨(y, y), ⟨h, hy⟩, hReflG hV rfl⟩)))⟩
    have H : FilterRel (fcdOfRld g) (pure x) u := fun X hX Y hY => of_not_not fun h => mem_ker.1 hx Xᶜ (mem_generate_of_mem ⟨Y, hY, by rwa [compl_compl]⟩) hX
    refine ⟨x, fun W hW => (u.mem_or_compl_mem _).resolve_right fun h => ?_, H⟩
    obtain ⟨⟨_, y⟩, ⟨rfl, hy⟩, hw⟩ := H {x} rfl _ h _ (hSymG.le hW)
    exact hy hw
  refine le_antisymm (le_generate_iff.2 fun T hT => mem_iff_ultrafilter.2 fun b hb => (b.mem_or_compl_mem T).resolve_right fun hTc => hT ?_) fun V hV => ?_
  · obtain ⟨x, hx, hx'⟩ := hlim (b.map Prod.fst)
    obtain ⟨z, hz, hz'⟩ := hlim (b.map Prod.snd)
    obtain rfl : z = x := hT1 _ _ fun V hV => by
      obtain ⟨S, hS, hSV⟩ := hP hV
      obtain ⟨S', hS', hS'S⟩ := hP hS
      obtain ⟨⟨y₁, y₂⟩, ⟨h1, h2⟩, h3⟩ := b.nonempty_of_mem (inter_mem (inter_mem (hx S' hS') (hz S hS)) (hb hS'))
      exact ⟨(z, x), ⟨rfl, rfl⟩, hSV ⟨_, h2, hS'S ⟨_, h3, h1⟩⟩⟩
    exact ⟨pure (z, z), b, rfl, hTc, hx', hz'⟩
  · obtain ⟨S, hS, hSV⟩ := hP hV
    obtain ⟨S', hS', hS'S⟩ := hP hS
    refine mem_generate_of_mem fun ⟨a, b, hd, hVc, h1, h2⟩ => ?_
    obtain ⟨x, hx, -⟩ := hlim (a.map Prod.fst)
    have key : ∀ m : A × A → A, {y | (y, x) ∈ S'} ∈ map m a → FilterRel (fcdOfRld g) (map m a) (map m b) → {p | (x, m p) ∈ S} ∈ b := fun m hF hr => (b.mem_or_compl_mem _).resolve_right fun hc => by
      obtain ⟨⟨z, y⟩, ⟨hz, hy⟩, hzy⟩ := hr _ hF {y | (x, y) ∈ S}ᶜ hc S' hS'
      exact hy (hS'S ⟨z, hz, hzy⟩)
    obtain ⟨⟨p, q⟩, ⟨h1, h2⟩, h3⟩ := b.nonempty_of_mem (inter_mem (inter_mem (key _ (hx S' hS') h1) (key _ (mem_map.2 (mem_of_superset (inter_mem hd (hx S' hS')) (by rintro ⟨p, q⟩ ⟨⟨⟩, h⟩; exact h))) h2)) hVc)
    exact h3 (hSV ⟨x, h1, h2⟩)
