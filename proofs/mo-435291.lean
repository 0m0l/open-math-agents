import OMAStatements.S_mo_435291

/-!
Source: https://mathoverflow.net/questions/435291
Credit: @Kay0k1

Finite reciprocity quotient model: killing the uniformizer and reducing units modulo a descending filtration recovers nested kernels and identifies each quotient with the unit quotient. No local existence theorem or field identification.
-/

open OMA.S_mo_435291

theorem OMA.solution : type_of% @OMA.S_mo_435291.main := by
  intro U _ V h
  let F := fun n => (QuotientGroup.mk' (V n)).comp (MonoidHom.snd (Multiplicative ℤ) U)
  have k : ∀ n x, x ∈ (F n).ker ↔ x.2 ∈ V n := by
    intro n x
    change (QuotientGroup.mk' (V n)) x.2 = 1 ↔ _
    exact QuotientGroup.eq_one_iff _
  refine ⟨F, ?_, ?_, k⟩
  · intro n y
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (V n) y
    exact ⟨(1,u), rfl⟩
  · intro i j hij x hx
    exact (k i x).mpr (h hij ((k j x).mp hx))
