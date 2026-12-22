import OMAStatements.S_arxiv_1803_01377

open OMA.S_arxiv_1803_01377

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01377.main := by
  classical
  intro S A _ hw B _
  obtain ⟨w, hw⟩ := hw
  obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat (α := B)
  let φ : FreeSemigroup B →ₙ* FreeSemigroup A := FreeSemigroup.lift (w ∘ idx)
  refine ⟨fun u n => φ (u n), fun u => ⟨?_, ?_⟩⟩
  · intro hu v
    obtain ⟨p, hp⟩ := hu v
    let E (n : ℕ) : S :=
      if h : ∃ b, idx b = n then p (FreeSemigroup.of h.choose) else v 0
    obtain ⟨q, hq⟩ := hw E
    have he : q.comp φ = p := by
      apply FreeSemigroup.hom_ext
      funext b
      have hb : ∃ b', idx b' = idx b := ⟨b, rfl⟩
      change q (φ (FreeSemigroup.of b)) = p (FreeSemigroup.of b)
      rw [show φ (FreeSemigroup.of b) = w (idx b) from rfl, hq]
      dsimp only [E]
      rw [dif_pos hb,
        hidx hb.choose_spec]
    exact ⟨q, fun n => (DFunLike.congr_fun he (u n)).trans (hp n)⟩
  · intro hu v
    obtain ⟨q, hq⟩ := hu v
    exact ⟨q.comp φ, hq⟩
