import OMAStatements.S_mo_474344

open MeasureTheory intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_474344.main := by
  intro 𝕜 X _ _ _ _ _ _ A T hT f s t hs ht hInt
  have hcomm := (T t).intervalIntegral_comp_comm hInt
  refine ⟨hcomm, ?_⟩
  intro u hu
  have hsle : s ≤ t + s := by linarith
  have htotal : 0 ≤ t + s := add_nonneg ht hs
  obtain ⟨_, hus⟩ := hu s ⟨hs, hsle⟩
  obtain ⟨hwhole, hufull⟩ := hu (t + s) ⟨htotal, le_rfl⟩
  have hmono {a b : ℝ} (hab : a ≤ b) (ha : a ∈ Set.Icc 0 (t + s)) (hb : b ∈ Set.Icc 0 (t + s)) :
      IntervalIntegrable (fun σ => T (t + s - σ) (f σ)) volume a b :=
    hwhole.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le htotal]
      exact Set.Icc_subset_Icc ha.1 hb.2)
  have hfirst := hmono hs ⟨le_rfl, htotal⟩ ⟨hs, hsle⟩
  have hsecond := hmono hsle ⟨hs, hsle⟩ ⟨htotal, le_rfl⟩
  have hfactor :
      (∫ σ in 0..s, T (t + s - σ) (f σ)) = ∫ σ in 0..s, T t (T (s - σ) (f σ)) := by
    apply integral_congr
    intro σ hσ
    rw [Set.uIcc_of_le hs] at hσ
    change T (t + s - σ) (f σ) = T t (T (s - σ) (f σ))
    rw [show t + s - σ = t + (s - σ) by ring,
      hT.add_apply t (s - σ) ht (sub_nonneg.mpr hσ.2)]
  have hshift :
      (∫ σ in 0..t, T (t - σ) (f (s + σ))) = ∫ σ in s..(t + s), T (t + s - σ) (f σ) := by
    calc
      _ = ∫ σ in 0..t, T (t + s - (s + σ)) (f (s + σ)) := by
        apply integral_congr
        intro σ _
        change T (t - σ) (f (s + σ)) = T (t + s - (s + σ)) (f (s + σ))
        congr 2
        ring
      _ = _ := by
        simpa [add_comm s t] using
          integral_comp_add_left (a := 0) (b := t)
            (fun σ => T (t + s - σ) (f σ)) s
  rw [hufull, hT.add_apply t s ht hs,
    ← integral_add_adjacent_intervals hfirst hsecond,
    hfactor, hcomm, ← hshift, hus, map_add, add_assoc]

