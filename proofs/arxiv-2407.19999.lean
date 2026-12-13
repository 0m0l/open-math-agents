import OMAStatements.S_arxiv_2407_19999
import Mathlib

namespace OMA.S_arxiv_2407_19999

private lemma main_proof : ∀ (R M N : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N],
    stableAnnihilator R (M × N) = stableAnnihilator R M ∩ stableAnnihilator R N := by
  intro R M N _ _ _ _ _ _ _ _ _
  ext r
  simp only [Set.mem_inter_iff, stableAnnihilator, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, a, b, hab⟩
    refine ⟨⟨n, a.comp (LinearMap.inl R M N), (LinearMap.fst R M N).comp b, fun x => ?_⟩,
      ⟨n, a.comp (LinearMap.inr R M N), (LinearMap.snd R M N).comp b, fun y => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.fst_apply]
      have := hab (x, 0)
      rw [this]
      simp
    · simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.snd_apply]
      have := hab (0, y)
      rw [this]
      simp
  · rintro ⟨⟨n1, a1, b1, h1⟩, ⟨n2, a2, b2, h2⟩⟩
    let e : ((Fin n1 → R) × (Fin n2 → R)) ≃ₗ[R] (Fin (n1 + n2) → R) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin n1) (Fin n2) R R).symm.trans
        (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)
    let a : M × N →ₗ[R] (Fin (n1 + n2) → R) := e.toLinearMap.comp (LinearMap.prodMap a1 a2)
    let b : (Fin (n1 + n2) → R) →ₗ[R] M × N := (LinearMap.prodMap b1 b2).comp e.symm.toLinearMap
    refine ⟨n1 + n2, a, b, fun ⟨x, y⟩ => ?_⟩
    simp only [a, b, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.prodMap_apply, h1 x, h2 y, Prod.smul_mk]

end OMA.S_arxiv_2407_19999

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_19999.main := OMA.S_arxiv_2407_19999.main_proof
