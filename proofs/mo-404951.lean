import OMAStatements.S_mo_404951
import Mathlib

namespace OMA_mo_404951_proof

universe u

private lemma doubleDual_equiv (k V : Type u) [Field k]
    [TopologicalSpace k] [DiscreteTopology k]
    [AddCommGroup V] [Module k V] [TopologicalSpace V] [DiscreteTopology V] :
    letI tCO : TopologicalSpace (Module.Dual k V) :=
      TopologicalSpace.induced (fun f : Module.Dual k V => (⟨f, continuous_of_discreteTopology⟩ : C(V, k))) inferInstance
    tCO = TopologicalSpace.induced (fun f : Module.Dual k V => (f : V → k)) inferInstance ∧
    ∃ (e : V ≃ₗ[k] (Module.Dual k V →L[k] k)), ∀ (v : V) (f : Module.Dual k V), e v f = f v := by
  let tCO : TopologicalSpace (Module.Dual k V) :=
    TopologicalSpace.induced (fun f : Module.Dual k V => (⟨f, continuous_of_discreteTopology⟩ : C(V, k))) inferInstance
  let tPt : TopologicalSpace (Module.Dual k V) :=
    TopologicalSpace.induced (fun f : Module.Dual k V => (f : V → k)) inferInstance
  have htop : tCO = tPt := by
    apply le_antisymm
    · -- `tCO ≤ tPt`: every `tPt`-open set is `tCO`-open
      rw [TopologicalSpace.le_def]
      intro U hU
      rw [isOpen_induced_iff] at hU
      rcases hU with ⟨W, hW_open, rfl⟩
      rw [@isOpen_iff_forall_mem_open _ tCO]
      intro f hf
      rw [isOpen_pi_iff] at hW_open
      rcases hW_open (f : V → k) hf with ⟨S, t, ht, hsub⟩
      let Vopen : Set C(V, k) := ⋂ v ∈ S, {g : C(V, k) | Set.MapsTo g {v} (t v)}
      have hVopen : IsOpen Vopen := by
        refine isOpen_biInter_finset fun v hv => ?_
        rw [ContinuousMap.compactOpen_eq]
        exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨{v}, isCompact_singleton, t v, (ht v hv).1, rfl⟩
      refine ⟨(fun h : Module.Dual k V => (⟨h, continuous_of_discreteTopology⟩ : C(V, k))) ⁻¹' Vopen,
        ?_, ⟨Vopen, hVopen, rfl⟩, ?_⟩
      · intro h hh
        apply hsub
        intro v hv
        have := Set.mem_iInter₂.mp hh v hv
        exact this rfl
      · exact Set.mem_iInter₂.mpr fun v hv x hx => by
          rw [Set.mem_singleton_iff.mp hx]; exact (ht v hv).2
    · -- `tPt ≤ tCO`: every `tCO`-open set is `tPt`-open
      apply continuous_iff_le_induced.mp
      rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
      rintro _ ⟨K, hK, U, hU, rfl⟩
      have hKfin : K.Finite := isCompact_iff_finite.mp hK
      have hEq : (fun f : Module.Dual k V => (⟨f, continuous_of_discreteTopology⟩ : C(V, k))) ⁻¹'
          {g : C(V, k) | Set.MapsTo g K U} =
          ⋂ v ∈ hKfin.toFinset, (fun f : Module.Dual k V => f v) ⁻¹' U := by
        ext f; simp [Set.MapsTo]
      rw [hEq]
      refine isOpen_biInter_finset fun v _ => ?_
      have hv : @Continuous _ _ tPt _ (fun f : Module.Dual k V => f v) :=
        (continuous_apply v).comp (@continuous_induced_dom _ _ (fun f : Module.Dual k V => (f : V → k)) _)
      exact @IsOpen.preimage _ _ tPt _ _ hv U hU
  have hcont_eval : ∀ v : V, @Continuous _ _ tCO _ (fun f : Module.Dual k V => f v) := fun v => by
    rw [continuous_def]
    intro s hs
    have hv : @Continuous _ _ tPt _ (fun f : Module.Dual k V => f v) :=
      (continuous_apply v).comp (@continuous_induced_dom _ _ (fun f : Module.Dual k V => (f : V → k)) _)
    rw [htop]
    exact @IsOpen.preimage _ _ tPt _ _ hv s hs
  let : TopologicalSpace (Module.Dual k V) := tCO
  let ev : V →ₗ[k] (Module.Dual k V →L[k] k) :=
    { toFun := fun v =>
        { toFun := fun f => f v
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          cont := hcont_eval v }
      map_add' := fun _ _ => ContinuousLinearMap.ext fun f => map_add f _ _
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun f => map_smul f _ _ }
  refine ⟨htop, ?_⟩
  have hbij : Function.Bijective ev := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hne
      let B := Module.Basis.ofVectorSpace k V
      have hrep : B.repr v ≠ 0 := fun h => hne (B.repr.injective (h.trans (map_zero _).symm))
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrep
      let f : Module.Dual k V := B.coord i
      have h0 : f v = 0 := congrArg (fun g : Module.Dual k V →L[k] k => g f) hv
      exact hi h0
    · intro Φ
      have h0_open : @IsOpen _ tCO (Φ ⁻¹' {(0 : k)}) :=
        (isOpen_discrete _).preimage Φ.continuous
      have h0_pt : @IsOpen _ tPt (Φ ⁻¹' {(0 : k)}) := by
        rw [← htop]; exact h0_open
      have h0_mem : (0 : Module.Dual k V) ∈ Φ ⁻¹' {(0 : k)} := by simp
      rw [isOpen_induced_iff] at h0_pt
      rcases h0_pt with ⟨U, hU_open, hU_eq⟩
      have hU0 : (0 : V → k) ∈ U := by
        have : (fun f : Module.Dual k V => (f : V → k)) 0 ∈ U := by
          rw [← Set.mem_preimage, hU_eq]; exact h0_mem
        exact this
      rw [isOpen_pi_iff] at hU_open
      rcases hU_open 0 hU0 with ⟨S, t, ht, hsub⟩
      let W : Submodule k V := Submodule.span k (S : Set V)
      have : FiniteDimensional k W := FiniteDimensional.span_of_finite k S.finite_toSet
      have hkill : ∀ f : Module.Dual k V, (∀ w ∈ W, f w = 0) → Φ f = 0 := by
        intro f hf
        have hmemU : (f : V → k) ∈ U := hsub fun v hv => by
          rw [hf v (Submodule.subset_span hv)]
          exact (ht v hv).2
        have : f ∈ Φ ⁻¹' {(0 : k)} := by rw [← hU_eq]; exact hmemU
        exact this
      let res : Module.Dual k V →ₗ[k] Module.Dual k W :=
        { toFun := fun f => f.comp W.subtype
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hres_surj : Function.Surjective res := fun g => by
        obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
        let eWC := Submodule.prodEquivOfIsCompl W C hC
        refine ⟨g.comp ((LinearMap.fst k W C).comp eWC.symm.toLinearMap), ?_⟩
        apply LinearMap.ext; intro w
        have h1 : eWC.symm w.1 = (w, 0) := eWC.injective (by simp [eWC])
        change g ((LinearMap.fst k W C) (eWC.symm w.1)) = g w
        rw [h1]; rfl
      have hker : LinearMap.ker res ≤ LinearMap.ker Φ.toLinearMap := fun f hf => by
        apply hkill f; intro w hw
        exact congrArg (fun g : Module.Dual k W => g ⟨w, hw⟩) hf
      let eQuot : (Module.Dual k V ⧸ LinearMap.ker res) ≃ₗ[k] Module.Dual k W :=
        LinearMap.quotKerEquivOfSurjective res hres_surj
      let Ψ : Module.Dual k (Module.Dual k W) :=
        (Submodule.liftQ (LinearMap.ker res) Φ.toLinearMap hker).comp eQuot.symm.toLinearMap
      have hΨ_res : ∀ f : Module.Dual k V, Ψ (res f) = Φ f := fun f => by
        have : eQuot.symm (res f) = Submodule.Quotient.mk f :=
          eQuot.injective (by rw [eQuot.apply_symm_apply]; rfl)
        change Submodule.liftQ (LinearMap.ker res) Φ.toLinearMap hker (eQuot.symm (res f)) = Φ f
        rw [this]; rfl
      have heval_surj : Function.Surjective (Module.Dual.eval k W) :=
        (Module.evalEquiv k W).surjective
      rcases heval_surj Ψ with ⟨w, hw⟩
      refine ⟨w.1, ContinuousLinearMap.ext fun f => ?_⟩
      change f w.1 = Φ f
      rw [← hΨ_res f, ← hw]
      rfl
  exact ⟨LinearEquiv.ofBijective ev hbij, fun _ _ => rfl⟩

private lemma alg_doubleDual_not_surj (k : Type u) [Field k] :
    ¬ Function.Surjective (Module.Dual.eval k (ℕ →₀ k)) := by
  intro hsurj
  let δ : ℕ → Module.Dual k (ℕ →₀ k) := fun n => Finsupp.lapply n
  have hli_set : LinearIndepOn k id (Set.range δ) := by
    rw [linearIndepOn_iff']
    intro s g hsub hg f hf
    rcases hsub hf with ⟨i, rfl⟩
    have h0 := congrArg (fun φ : Module.Dual k (ℕ →₀ k) => φ (Finsupp.single i (1 : k))) hg
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, id_eq, LinearMap.zero_apply] at h0
    rw [Finset.sum_eq_single (δ i)] at h0
    · simpa [δ, Finsupp.single_eq_same] using h0
    · intro f' hf' hne
      rcases hsub hf' with ⟨j, rfl⟩
      have hji : j ≠ i := fun h => hne (by rw [h])
      simp only [δ, Finsupp.lapply_apply, smul_eq_mul, mul_eq_zero]
      exact Or.inr (Finsupp.single_eq_of_ne hji)
    · intro h; exact (h hf).elim
  let B := Module.Basis.extend hli_set
  let Φ : Module.Dual k (ℕ →₀ k) →ₗ[k] k :=
    B.constr k (fun _ => (1 : k))
  rcases hsurj Φ with ⟨v, hv⟩
  have h1 : ∀ n : ℕ, v n = 1 := fun n => by
    have hmem : δ n ∈ hli_set.extend (Set.subset_univ _) :=
      Module.Basis.subset_extend hli_set ⟨n, rfl⟩
    have hBv : Φ (δ n) = 1 := by
      have : B ⟨δ n, hmem⟩ = δ n := by simp [B]
      rw [← this, Module.Basis.constr_basis]
    have hev : (Module.Dual.eval k (ℕ →₀ k) v) (δ n) = v n := rfl
    rw [hv] at hev
    rw [← hev, hBv]
  have hsupp : ∀ n : ℕ, n ∈ v.support := fun n =>
    Finsupp.mem_support_iff.mpr (by rw [h1 n]; exact one_ne_zero)
  have hfin : (Set.univ : Set ℕ).Finite :=
    v.support.finite_toSet.subset (fun n _ => hsupp n)
  exact Set.infinite_univ hfin

end OMA_mo_404951_proof

theorem OMA.solution : type_of% @OMA.S_mo_404951.main := by
  intro k _ _ _
  exact ⟨fun V _ _ _ _ => OMA_mo_404951_proof.doubleDual_equiv k V,
    OMA_mo_404951_proof.alg_doubleDual_not_surj k⟩
