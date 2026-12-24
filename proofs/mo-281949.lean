import OMAStatements.S_mo_281949
import Mathlib

universe uY

theorem Y_surj {R : Type uY} [CommRing R] (I : Ideal R) (x : R) :
    ∃ φ : OMA.S_mo_281949.rees I →+*
        OMA.S_mo_281949.rees (Ideal.map (Ideal.Quotient.mk (Ideal.span {x})) I),
      Function.Surjective φ ∧
      ∀ r : R, φ (OMA.S_mo_281949.constants I r) =
        OMA.S_mo_281949.constants _ (Ideal.Quotient.mk (Ideal.span {x}) r) := by
  set q := Ideal.Quotient.mk (Ideal.span {x})
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hmem : ∀ p ∈ OMA.S_mo_281949.rees I,
      Polynomial.mapRingHom q p ∈ OMA.S_mo_281949.rees (Ideal.map q I) := by
    intro p hp
    have hp' : ∀ n, p.coeff n ∈ I ^ n := hp
    show ∀ n, ((Polynomial.mapRingHom q) p).coeff n ∈ (Ideal.map q I) ^ n
    intro n
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (hp' n)
  refine ⟨(Polynomial.mapRingHom q).restrict _ _ hmem, ?_, ?_⟩
  · rintro ⟨p', hp'⟩
    have hp'' : ∀ n, p'.coeff n ∈ (Ideal.map q I) ^ n := hp'
    have hl : ∀ n, ∃ a ∈ I ^ n, q a = p'.coeff n := by
      intro n
      have := hp'' n
      rw [← Ideal.map_pow] at this
      exact (Ideal.mem_map_iff_of_surjective q hq).mp this
    choose L hLI hLq using hl
    let p : Polynomial R := ∑ n ∈ p'.support, Polynomial.monomial n (L n)
    have hc : ∀ k, p.coeff k = if k ∈ p'.support then L k else 0 := by
      intro k
      simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
    have hpI : p ∈ OMA.S_mo_281949.rees I := by
      show ∀ n, p.coeff n ∈ I ^ n
      intro n
      rw [hc]
      split_ifs
      · exact hLI n
      · exact Ideal.zero_mem _
    refine ⟨⟨p, hpI⟩, ?_⟩
    apply Subtype.ext
    show Polynomial.map q p = p'
    ext k
    rw [Polynomial.coeff_map, hc]
    split_ifs with hk
    · exact hLq k
    · rw [map_zero]
      exact (Polynomial.notMem_support_iff.mp hk).symm
  · intro r
    apply Subtype.ext
    show Polynomial.map q (Polynomial.C r) = Polynomial.C (q r)
    simp

theorem OMA.solution : type_of% @OMA.S_mo_281949.main := by
  intro R _ _ I x _
  intro q m
  obtain ⟨φ, hφ, hc⟩ := Y_surj I x
  have hle : Ideal.map (OMA.S_mo_281949.constants I) m ≤
      Ideal.comap φ (Ideal.map (OMA.S_mo_281949.constants (Ideal.map q I)) (Ideal.map q m)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_comap, hc]
    exact Ideal.mem_map_of_mem (OMA.S_mo_281949.constants (Ideal.map q I)) (Ideal.mem_map_of_mem q hr)
  exact ringKrullDim_le_of_surjective (Ideal.quotientMap _ φ hle)
    (Ideal.quotientMap_surjective hφ)
