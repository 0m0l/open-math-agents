import OMAStatements.S_mo_510493
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510493.main := by
  intro G k A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g hu hf hg hinj hsurj hex
  refine ⟨?_, ?_, ?_⟩
  · intro a ha h
    rw [← hf, ha]
  · intro b hb
    constructor
    · intro hz
      obtain ⟨a, rfl⟩ := (hex b).mp hz
      refine ⟨a, ?_, rfl⟩
      intro h
      apply hinj
      rw [hf, hb]
    · rintro ⟨a, _, ha⟩
      exact (hex b).mpr ⟨a, ha⟩
  · intro c hc
    obtain ⟨b, hb⟩ := hsurj c
    obtain ⟨u, hu⟩ := hu
    refine ⟨(↑u⁻¹ : k) • ∑ t : G, t • b, ?_, ?_⟩
    · intro h
      rw [smul_comm h, Finset.smul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun t => (mul_smul h t b).symm)
    · rw [map_smul, map_sum]
      simp only [hg, hb, hc, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul k, ← hu, smul_smul, Units.inv_mul, one_smul]
