import OMAReductions.R_oeis_a003016_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_oeis_a003016_R1_H2_R1.H1 := by
  intro n s hs
  have h : s.card ≤ (Icc (3 : ℕ) 16).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro rk hrk
      obtain ⟨h3, h16, _, _⟩ := hs rk hrk
      exact mem_Icc.mpr ⟨h3, h16⟩
    · rintro ⟨r, k⟩ h1 ⟨r', k'⟩ h2 hkk'
      change k = k' at hkk'
      subst k'
      obtain ⟨h3, _, hhalf, hv⟩ := hs (r, k) h1
      obtain ⟨_, _, hhalf', hv'⟩ := hs (r', k) h2
      exact Prod.ext
        (OMA.R_oeis_a003016_R1.choose_row_inj (by omega) (by omega) (by omega) (hv.trans hv'.symm))
        rfl
  simpa using h
