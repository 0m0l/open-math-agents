import OMAStatements.S_mo_404007
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_404007.main := by
  intro B _ _ V _ _ _ G _ _ r hsurj hsep
  have part1 : ∀ t, ∀ᶠ u in 𝓝 t, Module.finrank ℂ (V t) ≤ Module.finrank ℂ (V u) := by
    intro t
    let good : Submodule ℂ (∀ u, V u →ₗ[ℂ] ℂ) :=
      { carrier := {e | ∀ g, ContinuousAt (fun u => e u (r u g)) t}
        add_mem' := fun {a b} ha hb g => (ha g).add (hb g)
        zero_mem' := fun g => by simpa using (continuousAt_const : ContinuousAt (fun _ : B => (0:ℂ)) t)
        smul_mem' := fun c e he g => (he g).const_smul c }
    let W : Submodule ℂ (Module.Dual ℂ (V t)) := good.map (LinearMap.proj t)
    have hW : W = ⊤ := by
      have h1 : W.dualCoannihilator = ⊥ := by
        rw [eq_bot_iff]
        intro v hv
        rw [Submodule.mem_bot]
        by_contra hne
        obtain ⟨e, he1, he2⟩ := hsep t v hne
        have hmem : e t ∈ W := ⟨e, he2, rfl⟩
        exact he1 ((Submodule.mem_dualCoannihilator _).1 hv (e t) hmem)
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), h1,
        Submodule.dualAnnihilator_bot]
    let b := Module.finBasis ℂ (V t)
    have hmem : ∀ j, ∃ e ∈ good, e t = b.dualBasis j := by
      intro j
      have : b.dualBasis j ∈ W := by rw [hW]; trivial
      obtain ⟨e, he, hee⟩ := this
      exact ⟨e, he, hee⟩
    choose e he het using hmem
    choose g hg using fun i => hsurj t (b i)
    let M : B → Matrix (Fin (Module.finrank ℂ (V t))) (Fin (Module.finrank ℂ (V t))) ℂ :=
      fun u i j => e j u (r u (g i))
    have hMc : ContinuousAt M t :=
      continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => he j (g i)
    have hMt : (M t).det = 1 := by
      have : M t = 1 := by
        ext i j
        simp only [M, hg, het, b.dualBasis_apply_self, Matrix.one_apply]
      rw [this, Matrix.det_one]
    have hdet : ∀ᶠ u in 𝓝 t, (M u).det ≠ 0 := by
      have hc : ContinuousAt (fun u => (M u).det) t :=
        ((continuous_id.matrix_det).continuousAt).comp hMc
      exact hc.eventually_ne (by rw [hMt]; exact one_ne_zero)
    filter_upwards [hdet] with u hu
    have hli : LinearIndependent ℂ (fun i => r u (g i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hv : Matrix.vecMul c (M u) = 0 := by
        funext j
        have := congrArg (e j u) hc
        simp only [map_sum, map_smul, map_zero, smul_eq_mul] at this
        simpa [Matrix.vecMul, dotProduct, M] using this
      have := Matrix.eq_zero_of_vecMul_eq_zero hu hv
      intro i
      exact congrFun this i
    have := hli.fintype_card_le_finrank
    simpa using this
  refine ⟨part1, ?_⟩
  intro hup t u
  have hlc : IsLocallyConstant (fun t => Module.finrank ℂ (V t)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [part1 x, hup x] with y h1 h2
    exact le_antisymm h2 h1
  exact hlc.apply_eq_of_preconnectedSpace t u
