import OMAStatements.S_mo_419963

open OMA.S_mo_419963 TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_419963.main := by
  intro k _
  have mulu : ∀ (x : A k) (w : k × k), x * inr w = inr (x.fst • w) := by
    intro x w
    ext <;> simp
  have hU : ∀ x : A k, x ∈ U k ↔ ∃ c : k, x = inr (c, 0) := by
    intro x
    unfold U
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a.fst, ?_⟩
      unfold u
      rw [mulu]; simp
    · rintro ⟨c, rfl⟩
      refine ⟨inl c, ?_⟩
      unfold u
      rw [mulu]; simp
  have hV : ∀ x : A k, x ∈ V k ↔ ∃ c : k, x = inr (0, c) := by
    intro x
    unfold V
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a.fst, ?_⟩
      unfold v
      rw [mulu]; simp
    · rintro ⟨c, rfl⟩
      refine ⟨inl c, ?_⟩
      unfold v
      rw [mulu]; simp
  have uU : u k ∈ U k := (hU _).2 ⟨1, rfl⟩
  have vV : v k ∈ V k := (hV _).2 ⟨1, rfl⟩
  have u0 : u k ≠ 0 := by
    intro h
    have := congrArg (fun x : A k => (snd x).1) h
    simp [u] at this
  have v0 : v k ≠ 0 := by
    intro h
    have := congrArg (fun x : A k => (snd x).2) h
    simp [v] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun h => u0 ?_, fun b hb => ?_⟩
    · have : u k ∈ (⊥ : Ideal (A k)) := h ▸ uU
      simpa using this
    · by_contra hne
      obtain ⟨x, hxb, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      obtain ⟨c, rfl⟩ := (hU x).1 (hb.le hxb)
      have hc : c ≠ 0 := by
        rintro rfl
        apply hx0
        ext <;> simp
      have : u k ∈ b := by
        have := b.mul_mem_left (inl c⁻¹) hxb
        convert this using 1
        unfold u
        rw [mulu]; simp [hc]
      have : U k ≤ b := by
        unfold U; rw [Ideal.span_le]; simpa using this
      exact absurd hb (not_lt_of_ge this)
  · refine ⟨fun h => v0 ?_, fun b hb => ?_⟩
    · have : v k ∈ (⊥ : Ideal (A k)) := h ▸ vV
      simpa using this
    · by_contra hne
      obtain ⟨x, hxb, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      obtain ⟨c, rfl⟩ := (hV x).1 (hb.le hxb)
      have hc : c ≠ 0 := by
        rintro rfl
        apply hx0
        ext <;> simp
      have : v k ∈ b := by
        have := b.mul_mem_left (inl c⁻¹) hxb
        convert this using 1
        unfold v
        rw [mulu]; simp [hc]
      have : V k ≤ b := by
        unfold V; rw [Ideal.span_le]; simpa using this
      exact absurd hb (not_lt_of_ge this)
  · rw [Submodule.disjoint_def]
    intro x h1 h2
    obtain ⟨c, rfl⟩ := (hU x).1 h1
    obtain ⟨d, hd⟩ := (hV _).1 h2
    have e1 := congrArg (fun x : A k => (snd x).1) hd
    simp at e1
    subst e1
    ext <;> simp
  · rintro ⟨e, he, himg⟩
    have h1 : e.fst * e.fst = e.fst := by
      have := congrArg fst he.eq
      simpa using this
    have h2 : e.fst • e.snd + e.fst • e.snd = e.snd := by
      have := congrArg snd he.eq
      simpa using this
    rcases mul_eq_zero.mp (show e.fst * (e.fst - 1) = 0 by rw [mul_sub, h1]; simp) with h0 | h1'
    · have : e = 0 := by
        refine TrivSqZeroExt.ext ?_ ?_
        · simpa using h0
        · have : e.snd = 0 := by simpa [h0] using h2.symm
          simp [this]
      subst this
      have : u k ∈ (fun x : A k => x * 0) '' ((U k ⊔ V k : Ideal (A k)) : Set (A k)) := by
        rw [himg]; exact uU
      obtain ⟨x, _, hx⟩ := this
      simp at hx
      exact u0 hx.symm
    · have h1'' : e.fst = 1 := sub_eq_zero.mp h1'
      have : e = 1 := by
        refine TrivSqZeroExt.ext ?_ ?_
        · simpa using h1''
        · have : e.snd + e.snd = e.snd := by simpa [h1''] using h2
          have : e.snd = 0 := by
            have := congrArg (fun z => z - e.snd) this
            simpa using this
          simp [this]
      subst this
      have : v k ∈ (fun x : A k => x * 1) '' ((U k ⊔ V k : Ideal (A k)) : Set (A k)) :=
        ⟨v k, Ideal.mem_sup_right vV, by simp⟩
      rw [himg] at this
      obtain ⟨c, hc⟩ := (hU _).1 this
      have := congrArg (fun x : A k => (snd x).2) hc
      simp [v] at this
