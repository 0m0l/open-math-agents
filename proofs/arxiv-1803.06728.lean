import OMAStatements.S_arxiv_1803_06728
import Mathlib

namespace OMA.Aux1803
open OMA.S_arxiv_1803_06728

theorem core (x y a1 b1 a2 b2 : ℤ)
    (F1 : (a1 + hdir b1 = x + hdir y ∧ b1 = y) ∨ (a1 = x + hdir y ∧ b1 + vdir a1 = y))
    (F2 : (a2 + hdir b2 = x ∧ b2 = y + vdir x) ∨ (a2 = x ∧ b2 + vdir a2 = y + vdir x))
    (ne1 : ¬ (a1 = x ∧ b1 = y)) (ne2 : ¬ (a2 = x ∧ b2 = y)) : a1 = a2 ∧ b1 = b2 := by
  unfold hdir vdir at *
  split_ifs at * <;> omega

theorem hv_ne (x y : ℤ) : ¬ (x + hdir y = x ∧ y = y + vdir x) := by
  unfold hdir vdir
  split_ifs <;> omega

theorem dist_h (p : ℤ × ℤ) : |p.1 - (hstep p).1| + |p.2 - (hstep p).2| = 1 := by
  unfold hstep hdir
  split_ifs <;> simp

theorem dist_v (p : ℤ × ℤ) : |p.1 - (vstep p).1| + |p.2 - (vstep p).2| = 1 := by
  unfold vstep vdir
  split_ifs <;> simp

end OMA.Aux1803

open OMA.S_arxiv_1803_06728 OMA.Aux1803 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_06728.main := by
  intro n ω hstp hinj h1 h2
  obtain ⟨i1, hi1, h1⟩ := h1
  obtain ⟨i2, hi2, h2⟩ := h2
  have key : i1 = 0 ∨ i2 = 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h10, h20⟩ := hcon
    obtain ⟨j1, rfl⟩ : ∃ j1, i1 = j1 + 1 := ⟨i1 - 1, by omega⟩
    obtain ⟨j2, rfl⟩ : ∃ j2, i2 = j2 + 1 := ⟨i2 - 1, by omega⟩
    have s1 := hstp j1 (by omega)
    have s2 := hstp j2 (by omega)
    have ne1 : ω j1 ≠ ω n := fun h => by
      have h3 := hinj j1 (by omega) n le_rfl h
      omega
    have ne2 : ω j2 ≠ ω n := fun h => by
      have h3 := hinj j2 (by omega) n le_rfl h
      omega
    rw [h1] at s1
    rw [h2] at s2
    have hq : ω j1 = ω j2 := by
      have hc := core (ω n).1 (ω n).2 (ω j1).1 (ω j1).2 (ω j2).1 (ω j2).2
        (by
          rcases s1 with h | h
          · left
            have ha := congrArg Prod.fst h
            have hb := congrArg Prod.snd h
            simp only [hstep] at ha hb
            exact ⟨ha.symm, hb.symm⟩
          · right
            have ha := congrArg Prod.fst h
            have hb := congrArg Prod.snd h
            simp only [hstep, vstep] at ha hb
            exact ⟨ha.symm, hb.symm⟩)
        (by
          rcases s2 with h | h
          · left
            have ha := congrArg Prod.fst h
            have hb := congrArg Prod.snd h
            simp only [hstep, vstep] at ha hb
            exact ⟨ha.symm, hb.symm⟩
          · right
            have ha := congrArg Prod.fst h
            have hb := congrArg Prod.snd h
            simp only [vstep] at ha hb
            exact ⟨ha.symm, hb.symm⟩)
        (fun h => ne1 (Prod.ext h.1 h.2))
        (fun h => ne2 (Prod.ext h.1 h.2))
      exact Prod.ext hc.1 hc.2
    have hj := hinj j1 (by omega) j2 (by omega) hq
    subst hj
    rw [h1] at h2
    have ha := congrArg Prod.fst h2
    have hb := congrArg Prod.snd h2
    simp only [hstep, vstep] at ha hb
    exact hv_ne (ω n).1 (ω n).2 ⟨ha, hb⟩
  rcases key with rfl | rfl
  · refine ⟨Or.inl h1.symm, ?_⟩
    rw [h1]
    exact dist_h (ω n)
  · refine ⟨Or.inr h2.symm, ?_⟩
    rw [h2]
    exact dist_v (ω n)
