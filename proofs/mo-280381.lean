import OMAStatements.S_mo_280381

open OMA.S_mo_280381

namespace OMA.P_mo_280381

lemma sub (m : ℕ) : Subsingleton (Mon 1 (m * 0) (m * 1)) := by
  constructor
  rintro ⟨⟨a1, a2, a3, a4⟩, ha1, ha2⟩ ⟨⟨b1, b2, b3, b4⟩, hb1, hb2⟩
  simp only [mul_zero, mul_one, one_mul] at ha1 ha2 hb1 hb2
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  omega

end OMA.P_mo_280381

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280381.main) := by
  intro h
  obtain ⟨m, hm⟩ := h 1 0 1 ⟨⟨(0, 0, 1, 0), by simp, by simp⟩⟩ Nat.one_pos
  haveI := OMA.P_mo_280381.sub m
  haveI : Fintype (Mon 1 (m * 0) (m * 1)) := Fintype.ofSubsingleton ⟨(0, 0, m, 0), by simp, by simp⟩
  rw [Module.finrank_finsupp_self] at hm
  have := Fintype.card_le_one_iff_subsingleton.mpr (OMA.P_mo_280381.sub m)
  omega
