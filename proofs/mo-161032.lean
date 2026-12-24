import OMAStatements.S_mo_161032

open OMA.S_mo_161032

theorem OMA.solution : type_of% @OMA.S_mo_161032.main := by
  intro T D R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α t
    exact ⟨⟨fun h s hs x => h x s hs, fun h x s hs => h s hs x⟩,
      ⟨fun h s hs x => h x s hs, fun h x s hs => h s hs x⟩⟩
  · constructor
    · intro h t
      obtain ⟨s, hts, _⟩ := h (fun _ => True) t (fun _ _ => True.intro)
      exact ⟨s, hts⟩
    · intro h φ t hg
      obtain ⟨s, hts⟩ := h t
      exact ⟨s, hts, hg s hts⟩
  · constructor
    · intro h t
      obtain ⟨s, hst, _⟩ := h (fun _ => True) t (fun _ _ => True.intro)
      exact ⟨s, hst⟩
    · intro h φ t hh
      obtain ⟨s, hst⟩ := h t
      exact ⟨s, hst, hh s hst⟩
  · constructor
    · intro h a b c hab hbc
      exact h (R a) a (fun _ hs => hs) b hab c hbc
    · intro h φ a hg b hab c hbc
      exact hg c (h a b c hab hbc)
  · constructor
    · intro h a b c hab hbc
      exact h (fun s => R s c) c (fun _ hs => hs) b hbc a hab
    · intro h φ c hh b hbc a hab
      exact hh a (h a b c hab hbc)
  · constructor
    · intro h t a b hta htb
      obtain ⟨c, hbc, hac⟩ := h (R a) t ⟨a, hta, fun _ hs => hs⟩ b htb
      exact ⟨c, hac, hbc⟩
    · intro h φ t hf b htb
      obtain ⟨a, hta, hg⟩ := hf
      obtain ⟨c, hac, hbc⟩ := h t a b hta htb
      exact ⟨c, hbc, hg c hac⟩
  · constructor
    · intro h t a b hat hbt
      obtain ⟨c, hcb, hca⟩ :=
        h (fun s => R s a) t ⟨a, hat, fun _ hs => hs⟩ b hbt
      exact ⟨c, hca, hcb⟩
    · intro h φ t hp b hbt
      obtain ⟨a, hat, hh⟩ := hp
      obtain ⟨c, hca, hcb⟩ := h t a b hat hbt
      exact ⟨c, hcb, hh c hca⟩
