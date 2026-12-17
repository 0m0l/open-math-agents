import OMAStatements.S_mo_510493
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.GroupAction.Defs

theorem OMA.solution : type_of% @OMA.S_mo_510493.main := by
  intro G k A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g hu hf_eq hg_eq hf_inj hg_surj hexact
  refine ⟨?_, ?_, ?_⟩
  · intro a ha h
    rw [← hf_eq, ha h]
  · intro b hb
    constructor
    · intro hgb
      obtain ⟨a, ha⟩ := (hexact b).mp hgb
      refine ⟨a, fun h => ?_, ha⟩
      apply hf_inj
      rw [hf_eq, ha, hb h]
    · rintro ⟨a, -, rfl⟩
      exact (hexact (f a)).mpr ⟨a, rfl⟩
  · intro c hc
    obtain ⟨b, rfl⟩ := hg_surj c
    obtain ⟨u, hu'⟩ := hu
    let b' : B := ((u⁻¹ : kˣ) : k) • ∑ h : G, h • b
    refine ⟨b', ?_, ?_⟩
    · intro x
      dsimp only [b']
      rw [smul_comm]
      congr 1
      have hsmul : x • ∑ h : G, h • b = ∑ h : G, x • (h • b) :=
        map_sum (DistribSMul.toAddMonoidHom B x) (fun h : G => h • b) Finset.univ
      rw [hsmul]
      have hre : ∑ h : G, x • (h • b) = ∑ h : G, (x * h) • b := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [mul_smul]
      rw [hre]
      let eqv : G ≃ G := ⟨(x * ·), (x⁻¹ * ·), fun h => by simp, fun h => by simp⟩
      exact Equiv.sum_comp eqv (fun h : G => h • b)
    · dsimp only [b']
      rw [g.map_smul, map_sum]
      have hsum : ∑ h : G, g (h • b) = (Fintype.card G : k) • g b := by
        have h1 : ∀ h : G, g (h • b) = g b := fun h => by rw [hg_eq, hc h]
        simp only [h1, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
      rw [hsum, smul_smul, ← hu', Units.inv_mul, one_smul]
