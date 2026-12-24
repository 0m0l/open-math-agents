import OMAReductions.R_mo_199122_R1
import Mathlib

-- Step mo-199122.R1.H2: the approximation property transfers along a group isomorphism.
-- Pull each predual functional on K back to G along the inverse isomorphism; the
-- contractive Schur multipliers correspond under composition, so the pulled-back
-- functionals are again predual. The finitely supported approximant on G is pushed
-- forward to K.
-- Credit: @shayan621993

open OMA.S_mo_199122

theorem OMA.solution : OMA.R_mo_199122_R1.H2 := by
  intro G K _ _ e hG m l hl ε hε
  let L : Fin m → ((G → ℂ) →ₗ[ℂ] ℂ) := fun i => (l i).comp (LinearMap.funLeft ℂ ℂ (e.symm : K → G))
  have hL : ∀ i, IsPredualFunctional (L i) := by
    intro i δ hδ
    obtain ⟨a, ha⟩ := hl i δ hδ
    refine ⟨Finsupp.mapDomain e.symm a, fun f hf => ?_⟩
    have hf' : ContractiveSchurMultiplier (fun k => f (e.symm k)) := by
      intro n x M
      have := hf n (x.trans e.symm.toEquiv.toEmbedding) M
      simpa [map_mul, map_inv] using this
    have hsum : (Finsupp.mapDomain e.symm a).sum (fun g c => c * f g)
        = a.sum (fun k c => c * f (e.symm k)) := by
      rw [Finsupp.sum_mapDomain_index]
      · intro b; simp
      · intro b c₁ c₂; ring
    rw [hsum]
    exact ha _ hf'
  obtain ⟨u, hu⟩ := hG m L hL ε hε
  refine ⟨Finsupp.equivMapDomain e.toEquiv u, fun i => ?_⟩
  have h1 : ((Finsupp.equivMapDomain e.toEquiv u : K →₀ ℂ) : K → ℂ) - 1
      = LinearMap.funLeft ℂ ℂ (e.symm : K → G) ((u : G → ℂ) - 1) := by
    funext k
    simp [LinearMap.funLeft_apply, Finsupp.equivMapDomain_apply]
  rw [h1]
  exact hu i
