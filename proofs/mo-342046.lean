import OMAStatements.S_mo_342046
import Mathlib
open OMA.S_mo_342046
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342046.main) := by
  intro h
  obtain ⟨e⟩ := h (-1) (by simp)
  have hb : IntermediateField.adjoin K (coords (-1)) = ⊥ := le_bot_iff.1 <| IntermediateField.adjoin_le_iff.2 fun z ⟨x, y, he, hy, hz⟩ => by
    subst hy
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, z = n := by
      rcases hz with rfl | rfl
      · have : z * (z - 1) * (z + 1) = 0 := by push_cast at he; linear_combination -he
        simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at this
        rcases this with (rfl | rfl) | rfl
        exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨-1, by simp⟩]
      · exact ⟨0, by simp⟩
    exact intCast_mem _ n
  rw [hb] at e
  have : Subsingleton ((⊥ : IntermediateField K ℂ) ≃ₐ[K] (⊥ : IntermediateField K ℂ)) := ⟨fun f g => AlgEquiv.ext fun x => by obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 x.2; rw [show x = algebraMap K _ y from Subtype.ext hy.symm, f.commutes, g.commutes]⟩
  have := congrArg Units.val (e.symm.injective (Subsingleton.elim (e.symm ⟨Ideal.Quotient.mk _ ⟨0, 1⟩, Ideal.Quotient.mk _ ⟨0, -1⟩, by rw [← map_mul]; rfl, by rw [← map_mul]; rfl⟩) (e.symm 1)))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (this.trans (map_one _).symm))
  have := congrArg Zsqrtd.im hc
  simp at this
  omega
