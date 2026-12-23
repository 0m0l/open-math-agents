import OMAStatements.S_mo_109386
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_109386.main := by
  classical
  intro V W X Y Z L _ _ _ _ _ _ _ z ψ a m P ρ σ b hB hm hsep hker him ha hb hρ N
  obtain ⟨B, hBc, hBo, hB0⟩ := hB
  have hrel : ∀ y v, a y v - v ∈ N := by
    intro y v
    refine Submodule.mem_sup_right (Submodule.subset_span ⟨y, v, ?_⟩)
    simp
  have key : ∀ K : Set X, IsCompact K → (0 : X) ∉ K → ∃ C : Set X, IsClopen C ∧ K ⊆ C ∧
      ∀ f : X → W, IsLocallyConstant f → IsCompact (Function.support f) →
        Function.support f ⊆ C → ∃ v ∈ N, P v = f := by
    intro K hK h0
    refine hK.induction_on (p := fun s => ∃ C : Set X, IsClopen C ∧ s ⊆ C ∧
      ∀ f : X → W, IsLocallyConstant f → IsCompact (Function.support f) →
        Function.support f ⊆ C → ∃ v ∈ N, P v = f) ?_ ?_ ?_ ?_
    · refine ⟨∅, isClopen_empty, le_rfl, fun f _ _ hf => ⟨0, N.zero_mem, ?_⟩⟩
      rw [map_zero]
      exact (Function.support_eq_empty_iff.mp (Set.subset_empty_iff.mp hf)).symm
    · rintro s t hst ⟨C, h1, h2, h3⟩
      exact ⟨C, h1, hst.trans h2, h3⟩
    · rintro s t ⟨C, h1, h2, h3⟩ ⟨D, k1, k2, k3⟩
      refine ⟨C ∪ D, h1.union k1, Set.union_subset_union h2 k2, fun f hf hc hs => ?_⟩
      have hi : ∀ E : Set X, IsClopen E → IsLocallyConstant (E.indicator f) ∧
          IsCompact (Function.support (E.indicator f)) := by
        intro E hE
        refine ⟨?_, ?_⟩
        · exact (LocallyConstant.indicator ⟨f, hf⟩ hE).isLocallyConstant
        · rw [Set.support_indicator]
          exact hc.inter_left hE.isClosed
      obtain ⟨v, hv, hv'⟩ := h3 (C.indicator f) (hi C h1).1 (hi C h1).2
        Set.support_indicator_subset
      obtain ⟨w, hw, hw'⟩ := k3 (Cᶜ.indicator f) (hi _ h1.compl).1 (hi _ h1.compl).2 (by
        rw [Set.support_indicator]
        rintro x ⟨hx, hx'⟩
        exact (hs hx').resolve_left hx)
      refine ⟨v + w, N.add_mem hv hw, ?_⟩
      rw [map_add, hv', hw', Set.indicator_self_add_compl]
    · intro x hx
      obtain ⟨y, hy⟩ := hsep x (fun h => h0 (h ▸ hx))
      have hC : IsClopen {x' | m y x' = m y x} := (hm y).1.isClopen_fiber (m y x)
      refine ⟨{x' | m y x' = m y x}, mem_nhdsWithin_of_mem_nhds (hC.isOpen.mem_nhds rfl),
        _, hC, le_rfl, fun f hf hc hs => ?_⟩
      have hy' : m y x - 1 ≠ 0 := sub_ne_zero.mpr hy
      obtain ⟨v, hv⟩ := (him (fun x' => (m y x - 1)⁻¹ • f x')).mpr
        ⟨hf.comp (fun w => (m y x - 1)⁻¹ • w), by
          convert hc using 1
          ext x'
          simp [hy']⟩
      refine ⟨a y v - v, hrel y v, ?_⟩
      funext x'
      rw [map_sub, Pi.sub_apply, ha, hv]
      by_cases h : f x' = 0
      · simp [h]
      · have h2 : m y x' = m y x := hs h
        have h3 : ∀ u : W, m y x • u - u = (m y x - 1) • u := fun u => by
          rw [sub_smul, one_smul]
        dsimp only
        rw [h2, h3, smul_smul, mul_inv_cancel₀ hy', one_smul]
  let E : V →ₗ[ℂ] W := (LinearMap.proj (0 : X)).comp P
  have hE : ∀ v, E v = P v 0 := fun v => rfl
  have hN : N = LinearMap.ker E := by
    apply le_antisymm
    · refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · rw [← hker]
        intro v hv
        rw [LinearMap.mem_ker] at hv ⊢
        rw [hE, hv]; rfl
      · rintro _ ⟨y, v, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, hE, map_sub, Pi.sub_apply, ha, (hm y).2]
        simp
    · intro v hv
      rw [LinearMap.mem_ker, hE] at hv
      obtain ⟨h1, h2⟩ := (him (P v)).mp ⟨v, rfl⟩
      obtain ⟨C, _, hC, h⟩ := key _ h2 (by simp [hv])
      obtain ⟨w, hw, hw'⟩ := h (P v) h1 h2 hC
      have : v - w ∈ N := by
        refine Submodule.mem_sup_left ?_
        rw [← hker, LinearMap.mem_ker, map_sub, hw', sub_self]
      simpa using N.add_mem this hw
  have hsurj : Function.Surjective E := by
    intro w
    obtain ⟨v, hv⟩ := (him (B.indicator fun _ => w)).mpr
      ⟨(LocallyConstant.indicator (LocallyConstant.const X w) hBo).isLocallyConstant, by
        rw [Set.support_indicator]
        by_cases hw : w = 0
        · simp [hw]
        · simpa [Function.support_const hw] using hBc⟩
    exact ⟨v, by rw [hE, hv, Set.indicator_of_mem hB0]⟩
  let e := (Submodule.quotEquivOfEq _ _ hN).trans (E.quotKerEquivOfSurjective hsurj)
  have he : ∀ v, e (N.mkQ v) = P v 0 := fun v => rfl
  refine ⟨e, he, fun g v => ?_⟩
  rw [he, he, hρ, hb]
