import OMAStatements.S_mo_495341

open OMA.S_mo_495341

namespace OMA.P_mo_495341

theorem negOne_eq_zero {k : Type} [Field k] (s : GlobalSections k (-1)) :
    s.val = (0, 0) := by
  apply Prod.ext
  · apply Polynomial.ext
    intro m
    have h := s.property ((m : ℤ) + 1)
    have hindex : (m : ℤ) + 1 + (-1) = (m : ℤ) := by omega
    have hpos : ¬ ((m : ℤ) + 1 ≤ 0) := by omega
    simpa [hindex, hpos] using h
  · apply Polynomial.ext
    intro m
    have h := s.property (-(m : ℤ))
    have hneg : ¬ (0 ≤ -(m : ℤ) + (-1)) := by omega
    have hle : -(m : ℤ) ≤ 0 := by omega
    simpa [hneg, hle] using h.symm

end OMA.P_mo_495341

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495341.main) := by
  rintro ⟨k, hk, h⟩
  letI : Field k := hk
  obtain ⟨a, b, hab⟩ := (h (-1)).exists_pair_ne
  exact hab (Subtype.ext ((OMA.P_mo_495341.negOne_eq_zero a).trans
    (OMA.P_mo_495341.negOne_eq_zero b).symm))
