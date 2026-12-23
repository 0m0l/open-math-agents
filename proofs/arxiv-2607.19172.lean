import OMAStatements.S_arxiv_2607_19172

open OMA.S_arxiv_2607_19172 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_19172.main := by
  intro F S _ _ _ h A L C left middle right
  have hL : ∀ a b, L a b = a * b := fun _ _ => rfl
  have p1 : left ↔ ∃ a, A = L a ∧ ∀ b c, a * (b * c) = (a * b) * c := by
    constructor
    · intro hl
      obtain ⟨a, ha⟩ := hl 1
      have hAc : ∀ c, A c = a * c := by
        intro c
        have := LinearMap.congr_fun ha c
        simp only [hL, LinearMap.comp_apply, one_mul] at this
        exact this.symm
      refine ⟨a, LinearMap.ext hAc, fun b c => ?_⟩
      obtain ⟨d, hd⟩ := hl b
      have hdx : ∀ x, d * x = a * (b * x) := by
        intro x
        have := LinearMap.congr_fun hd x
        simp only [hL, LinearMap.comp_apply] at this
        rw [this, hAc]
      have hd1 : d = a * b := by simpa using hdx 1
      rw [← hdx, hd1]
    · rintro ⟨a, hA, ha⟩ b
      refine ⟨a * b, LinearMap.ext fun c => ?_⟩
      simp only [hL, LinearMap.comp_apply, hA]
      rw [ha]
  have p2 : middle ↔ ∃ a, A = L a ∧ ∀ b c, b * (a * c) = (b * a) * c := by
    constructor
    · intro hm
      obtain ⟨a, ha⟩ := hm 1
      have hAc : ∀ c, A c = a * c := by
        intro c
        have := LinearMap.congr_fun ha c
        simp only [hL, LinearMap.comp_apply, one_mul] at this
        exact this.symm
      refine ⟨a, LinearMap.ext hAc, fun b c => ?_⟩
      obtain ⟨d, hd⟩ := hm b
      have hdx : ∀ x, d * x = b * (a * x) := by
        intro x
        have := LinearMap.congr_fun hd x
        simp only [hL, LinearMap.comp_apply] at this
        rw [this, hAc]
      have hd1 : d = b * a := by simpa using hdx 1
      rw [← hdx, hd1]
    · rintro ⟨a, hA, ha⟩ b
      refine ⟨b * a, LinearMap.ext fun c => ?_⟩
      simp only [hL, LinearMap.comp_apply, hA]
      rw [ha]
  have p3 : right ↔ ∃ a, (∀ b, A b = b * a) ∧ ∀ b c, b * (c * a) = (b * c) * a := by
    constructor
    · intro hr
      have hAb : ∀ b, A b = b * A 1 := by
        intro b
        have := LinearMap.congr_fun (hr b) 1
        simpa [hL] using this
      refine ⟨A 1, hAb, fun b c => ?_⟩
      have := LinearMap.congr_fun (hr b) c
      simp only [hL, LinearMap.comp_apply] at this
      rw [← hAb, ← this, hAb]
    · rintro ⟨a, ha, hn⟩ b
      refine LinearMap.ext fun c => ?_
      simp only [hL, LinearMap.comp_apply]
      rw [ha, ha, hn]
  refine ⟨p1, p2, p3, ?_⟩
  constructor
  · rintro ⟨hl, hr⟩
    obtain ⟨a, hA, hln⟩ := p1.1 hl
    obtain ⟨a', hA', hrn⟩ := p3.1 hr
    have hAc : ∀ c, A c = a * c := fun c => by rw [hA]; rfl
    have haa : a' = a := by
      have := hA' 1
      rw [hAc, one_mul, mul_one] at this
      exact this.symm
    subst haa
    have hcomm : ∀ b, a' * b = b * a' := fun b => by rw [← hAc, hA']
    refine ⟨a', hA, hcomm, hln, fun b c => ?_, hrn⟩
    rw [hcomm c, hrn, ← hcomm b, ← hln, hcomm (b * c)]
  · rintro ⟨a, hA, hcomm, hln, hmn, hrn⟩
    have hAc : ∀ c, A c = a * c := fun c => by rw [hA]; rfl
    refine ⟨p1.2 ⟨a, hA, hln⟩, p3.2 ⟨a, fun b => by rw [hAc, hcomm], hrn⟩⟩
