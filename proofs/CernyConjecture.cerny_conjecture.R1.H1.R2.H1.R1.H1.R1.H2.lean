import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H1_R1_H1_R1

-- Credit: @pankajarm
-- Shorter proof by KoaOkano.

open Finset

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H1_R1_H1_R1.H2 := by
  classical
  intro α σ inst M a u d w S hb hw hd hu
  let f : σ → σ := fun q => M.evalFrom (M.step q a) w
  let T := univ.filter fun q => f q ∈ S
  have mem (q : σ) : q ∈ T ↔ f q ∈ S := by simp [T]
  have hit : S ⊆ (T.erase u).image f := by
    intro z hz
    obtain ⟨v, hv⟩ := hw.2 z
    change M.evalFrom v w = z at hv
    have hvd : v ≠ d := by
      rintro rfl
      exact hd (hv.symm ▸ hz)
    obtain ⟨q,hq,hqv⟩ := hb.surjOn (show v ∈ ({d} : Set σ)ᶜ from hvd)
    change M.step q a = v at hqv
    have e : f q = z := by simp only [f,hqv,hv]
    exact mem_image.mpr ⟨q, mem_erase.mpr ⟨hq, (mem q).mpr (e.symm ▸ hz)⟩, e⟩
  refine ⟨T, ?_, fun q hq => ?_⟩
  · exact lt_of_le_of_lt ((card_le_card hit).trans card_image_le)
      (card_erase_lt_of_mem ((mem u).mpr hu))
  · simpa only [DFA.evalFrom_cons, f] using (mem q).mp hq
