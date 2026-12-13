import OMAStatements.S_mo_357689
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_357689.main := by
  intro K _ n m d orders points
  set J := OMA.S_mo_357689.jet orders points with hJ
  have hspan : Submodule.span K ((fun a : Fin n →₀ ℕ => J (monomial a 1)) ''
      {a | a.sum (fun _ e => e) ≤ d}) = (restrictTotalDegree (Fin n) K d).map J := by
    rw [restrictTotalDegree, restrictSupport_eq_span, Submodule.map_span, Set.image_image]
  constructor
  · intro h
    have htop : (restrictTotalDegree (Fin n) K d).map J = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨p, hp, hpv⟩ := h v
      exact Submodule.mem_map.2 ⟨p, by rw [mem_restrictTotalDegree]; exact hp, hpv⟩
    rw [hspan, htop, finrank_top, Module.finrank_fin_fun]
  · intro h
    have htop : (restrictTotalDegree (Fin n) K d).map J = ⊤ := by
      rw [← hspan]
      apply Submodule.eq_top_of_finrank_eq
      rw [h, Module.finrank_fin_fun]
    intro v
    have hv : v ∈ (restrictTotalDegree (Fin n) K d).map J := by rw [htop]; trivial
    obtain ⟨p, hp, hpv⟩ := Submodule.mem_map.1 hv
    exact ⟨p, by rw [mem_restrictTotalDegree] at hp; exact hp, hpv⟩
