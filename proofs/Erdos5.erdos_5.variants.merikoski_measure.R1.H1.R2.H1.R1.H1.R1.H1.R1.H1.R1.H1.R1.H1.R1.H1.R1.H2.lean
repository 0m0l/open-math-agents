import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

lemma card_three : Fintype.card (DirichletCharacter ℂ 3) = 2 := by
  rw [← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 3,
    Nat.totient_prime Nat.prime_three]

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  have hcard := OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.card_three
  obtain ⟨χ, hχ⟩ := Fintype.exists_ne_of_one_lt_card (by rw [hcard]; norm_num)
    (1 : DirichletCharacter ℂ 3)
  refine ⟨χ, ?_, ?_⟩
  · rw [DirichletCharacter.isPrimitive_def]
    have hd := DirichletCharacter.conductor_dvd_level χ
    have hne : χ.conductor ≠ 1 := fun h =>
      hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mpr h)
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · exact absurd h hne
    · exact h
  · have h2 := pow_card_eq_one (x := χ)
    rwa [hcard] at h2
