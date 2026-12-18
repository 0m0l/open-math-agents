import OMAStatements.S_mo_78777
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_78777.main := by
  intro p
  set I := OMA.S_mo_78777.swappedIdeal p
  have hrad : ∀ g : MvPolynomial (Fin 2) ℂ,
      g ∈ I.radical ↔ ∀ z ∈ zeroLocus ℂ I, aeval z g = 0 := by
    intro g
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, mem_vanishingIdeal_iff]
  have hprod : ∀ (q : MvPolynomial (Fin 2) ℂ) (s : Finset ℝ) (z : Fin 2 → ℂ),
      aeval z (OMA.S_mo_78777.realFactorProduct q s) = 0 ↔ ∃ r ∈ s, aeval z q = (r : ℂ) := by
    intro q s z
    simp [OMA.S_mo_78777.realFactorProduct, map_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  have hI2 : (1:ℂ) / (2 * Complex.I) = -Complex.I / 2 := by
    rw [div_eq_div_iff (by simp) (by norm_num)]
    ring_nf
    simp [Complex.I_sq]
  have hsym : ∀ z : Fin 2 → ℂ,
      aeval z OMA.S_mo_78777.symmetricCoordinate = (1/2) * (z 0 + z 1) := by
    intro z; simp [OMA.S_mo_78777.symmetricCoordinate]
  have hanti : ∀ z : Fin 2 → ℂ,
      aeval z OMA.S_mo_78777.antisymmetricCoordinate = (-Complex.I/2) * (z 0 - z 1) := by
    intro z; rw [← hI2]; simp [OMA.S_mo_78777.antisymmetricCoordinate]
  constructor
  · rintro ⟨hfin, hconj⟩
    refine ⟨hfin.toFinset.image (fun z => ((1/2) * (z 0 + z 1)).re),
      hfin.toFinset.image (fun z => ((-Complex.I/2) * (z 0 - z 1)).re), ?_, ?_⟩
    · rw [hrad]; intro z hz; rw [hprod]
      refine ⟨_, Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hz), ?_⟩
      rw [hsym]
      have h := hconj z hz
      apply Complex.ext
      · simp
      · simp [h]
    · rw [hrad]; intro z hz; rw [hprod]
      refine ⟨_, Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hz), ?_⟩
      rw [hanti]
      have h := hconj z hz
      apply Complex.ext
      · simp
      · simp [h]
  · rintro ⟨s, t, hs, ht⟩
    rw [hrad] at hs ht
    have key : ∀ z ∈ zeroLocus ℂ I, ∃ a ∈ s, ∃ b ∈ t,
        z 0 = a + b * Complex.I ∧ z 1 = a - b * Complex.I := by
      intro z hz
      obtain ⟨a, ha, hza⟩ := (hprod _ _ _).mp (hs z hz)
      obtain ⟨b, hb, hzb⟩ := (hprod _ _ _).mp (ht z hz)
      rw [hsym] at hza
      rw [hanti] at hzb
      refine ⟨a, ha, b, hb, ?_, ?_⟩
      · rw [← hza, ← hzb]; ring_nf; simp [Complex.I_sq]; ring
      · rw [← hza, ← hzb]; ring_nf; simp [Complex.I_sq]; ring
    refine ⟨?_, ?_⟩
    · apply ((s ×ˢ t).finite_toSet.image (fun ab : ℝ × ℝ =>
        (![(ab.1 : ℂ) + ab.2 * Complex.I, ab.1 - ab.2 * Complex.I] : Fin 2 → ℂ))).subset
      intro z hz
      obtain ⟨a, ha, b, hb, h0, h1⟩ := key z hz
      refine ⟨(a, b), by simp [ha, hb], ?_⟩
      funext i
      fin_cases i <;> simp [h0, h1]
    · intro z hz
      obtain ⟨a, ha, b, hb, h0, h1⟩ := key z hz
      rw [h0, h1]
      apply Complex.ext <;> simp
