import OMAStatements.S_arxiv_2611_19679

open OMA.S_arxiv_2611_19679 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19679.main := by
  intro Z T hid hflow hcont s x hdom k hk0 hkt
  obtain ⟨hs0, hsT, hx1, c, hc⟩ := hdom
  have httc : ∀ s' x' c', firstContact Z T s' x' c' → ttc Z T s' x' = c' - s' := by
    rintro s' x' c' ⟨hl, hcT, hc2⟩
    unfold ttc
    congr 1
    apply IsLeast.csInf_eq
    refine ⟨Set.mem_insert_of_mem _ ⟨hl.1.1, hl.1.2, hc2⟩, ?_⟩
    rintro r (rfl | ⟨hr1, hr2, _⟩)
    · exact hcT.le
    · exact hl.2 ⟨hr1, hr2⟩
  have hc' := hc
  rw [httc s x c hc] at hkt
  obtain ⟨hl, hcT, hc2⟩ := hc
  have hcs : s ≤ c := hl.1.1.1
  have hcT' : c ≤ T := hl.1.1.2
  have hsI : s ∈ Set.Icc 0 (T + 1) := ⟨hs0, by linarith⟩
  have hskI : s + k ∈ Set.Icc 0 (T + 1) := ⟨by linarith, by linarith⟩
  have hZ : ∀ u ∈ Set.Icc 0 (T + 1), Z (s + k) (Z s x (s + k)) u = Z s x u :=
    fun u hu => hflow s hsI x (s + k) hskI u hu
  have hfc : firstContact Z T (s + k) (Z s x (s + k)) c := by
    refine ⟨⟨⟨⟨by linarith, hcT'⟩, ?_⟩, ?_⟩, hcT, ?_⟩
    · rw [hZ c ⟨by linarith, by linarith⟩]; exact hl.1.2
    · rintro r ⟨⟨hr1, hr2⟩, hr3⟩
      rw [hZ r ⟨by linarith, by linarith⟩] at hr3
      exact hl.2 ⟨⟨by linarith, hr2⟩, hr3⟩
    · rw [hZ c ⟨by linarith, by linarith⟩]; exact hc2
  have hpos : 0 < (Z s x (s + k)).1 := by
    by_contra hneg
    push Not at hneg
    have hsub : Set.Icc s (s + k) ⊆ Set.Icc 0 (T + 1) := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hf := (hcont s hsI x).mono hsub
    have h0 : (0 : ℝ) ∈ Set.Icc ((Z s x (s + k)).1) ((Z s x s).1) := by
      rw [hid s hsI x]; exact ⟨hneg, hx1.le⟩
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' (by linarith : s ≤ s + k) hf h0
    have := hl.2 ⟨⟨hr.1, by linarith [hr.2]⟩, hr0⟩
    linarith [hr.2]
  refine ⟨⟨by linarith, by linarith, hpos, c, hfc⟩, ?_⟩
  rw [httc _ _ c hfc, httc s x c hc']
  ring
