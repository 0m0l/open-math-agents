import OMAStatements.S_mo_6309

open OMA.S_mo_6309

theorem OMA.solution : type_of% @OMA.S_mo_6309.main := by
  constructor
  · intro X _ hX ι _ A hc h x y
    classical
    funext i j
    have hint (z : X) : ∃ k : ℤ, A z i j = k := by
      obtain ⟨k, hk⟩ := h z i (fun l => if l = j then 1 else 0)
      exact ⟨k, by simpa using hk⟩
    choose f hf using hint
    have cf : Continuous f := by
      apply Real.isClosedEmbedding_intCast.isEmbedding.continuous_iff.mpr
      change Continuous (fun z => (f z : ℝ))
      simp_rw [← hf]
      exact hc i j
    rw [hf x, hf y, show f x = f y from hX.constant cf]
  · intro a
    refine ⟨⟨?_, ?_⟩, (1, 0), by simp, by simp [shear]⟩
    · intro h
      obtain ⟨m, hm⟩ := (h (0, 1) (0, 0) ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩).1
      exact ⟨m, by simpa [shear] using hm⟩
    · rintro ⟨k, rfl⟩ x y ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
      refine ⟨⟨m + k * n, ?_⟩, n, hn⟩
      simp only [shear, Int.cast_add, Int.cast_mul, ← hm, ← hn]
      ring
