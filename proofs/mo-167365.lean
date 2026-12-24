import OMAStatements.S_mo_167365

open OMA.S_mo_167365

theorem OMA.solution : type_of% @OMA.S_mo_167365.main := by
  intro a b c d ell
  rcases ell with neg|⟨rfl,rfl,rfl,_⟩
  · have hb : b ≠ 0 := by
      intro h
      rw [h] at neg
      nlinarith [sq_nonneg (a-d)]
    have span (x y z w : ℝ) (h : Central a b c d x y z w) :
        ∃ r s : ℝ, x = r+s*a ∧ y = s*b ∧ z = s*c ∧ w = r+s*d := by
      refine ⟨x-y/b*a, y/b, by ring, by field_simp, ?_, ?_⟩
      · field_simp
        linear_combination h.1
      · field_simp
        linear_combination h.2.1
    refine ⟨⟨fun _ => span, fun _ => neg⟩, ⟨?_, fun _ => neg⟩⟩
    intro _ x y z w h nonzero
    obtain ⟨r,s,rfl,rfl,rfl,rfl⟩ := span x y z w h
    by_cases hs : s = 0
    · have hr : r ≠ 0 := by intro hr; simp [hr,hs] at nonzero
      simpa [hs, sq] using sq_pos_of_ne_zero hr
    have k := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hs) neg
    linarith [sq_nonneg (2*r+s*(a+d))]
  · constructor
    · constructor
      · intro h; norm_num at h
      · intro h
        obtain ⟨r,s,_,e,_⟩ := h 0 1 0 0 (by simp [Central])
        norm_num at e
    · constructor
      · intro h; norm_num at h
      · intro h
        have k := h 1 0 0 (-1) (by simp [Central]) (by norm_num)
        norm_num at k
