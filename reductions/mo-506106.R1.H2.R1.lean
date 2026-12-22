import OMAReductions.R_mo_506106_R1
import Mathlib

-- Reduction mo-506106.R1.H2.R1 of step mo-506106.R1.H2
-- Credit: @qixingyiguan

namespace OMA.R_mo_506106_R1_H2_R1

open Set Topology OMA.S_mo_506106

/-- On a compact connected component it suffices to find a finite family. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M],
    LocallyEuclidean n M → ∀ K : Set M, IsOpen K → IsClosed K → IsConnected K → IsCompact K →
    ∃ C : Set (Set M), C.Finite ∧
      (∀ U ∈ C, IsOpen U ∧ U ⊆ K) ∧
      (∀ x ∈ K, ∃ U ∈ C, x ∈ U) ∧
      (∀ F : Finset (Set M), F.Nonempty → (∀ U ∈ F, U ∈ C) →
        (⋂₀ (F : Set (Set M))).Nonempty → Nonempty ((⋂₀ (F : Set (Set M))) ≃ₜ (Fin n → ℝ)))

/-- On a noncompact component require local finiteness only at its own points. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M],
    LocallyEuclidean n M → ∀ K : Set M, IsOpen K → IsClosed K → IsConnected K → ¬ IsCompact K →
    ∃ C : Set (Set M),
      (∀ x ∈ K, ∃ V ∈ 𝓝 x, {U : Set M | U ∈ C ∧ (U ∩ V).Nonempty}.Finite) ∧
      (∀ U ∈ C, IsOpen U ∧ U ⊆ K) ∧
      (∀ x ∈ K, ∃ U ∈ C, x ∈ U) ∧
      (∀ F : Finset (Set M), F.Nonempty → (∀ U ∈ F, U ∈ C) →
        (⋂₀ (F : Set (Set M))).Nonempty → Nonempty ((⋂₀ (F : Set (Set M))) ≃ₜ (Fin n → ℝ)))

/-- Open components isolate both the local finiteness test and every
nonempty intersection, even when there are infinitely many components. -/
theorem main : H1 → H2 → OMA.R_mo_506106_R1.H2 := by
  classical
  intro h₁ h₂ n M _ _ _ hM _
  have op (x : M) : IsOpen (connectedComponent x) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro y hy
    obtain ⟨U, V, hU, hyU, hV, ⟨e⟩⟩ := hM y
    letI : LocallyConnectedSpace V := hV.locallyConnectedSpace
    letI : LocallyConnectedSpace U := e.isOpenEmbedding.locallyConnectedSpace
    let u : U := ⟨y, hyU⟩
    let W : Set M := Subtype.val '' connectedComponent u
    have hw : IsOpen W := hU.isOpenMap_subtype_val _ isOpen_connectedComponent
    have hc : IsConnected W :=
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    have hyw : y ∈ W := ⟨u, mem_connectedComponent, rfl⟩
    rw [connectedComponent_eq hy]
    exact Filter.mem_of_superset (hw.mem_nhds hyw) (hc.subset_connectedComponent hyw)
  let cc : M → Set M := connectedComponent
  let k (x : M) : range cc := ⟨cc x, x, rfl⟩
  have pick (i : range cc) :
      ∃ C : Set (Set M),
        (∀ x ∈ i.val, ∃ V ∈ 𝓝 x, {U : Set M | U ∈ C ∧ (U ∩ V).Nonempty}.Finite) ∧
        (∀ U ∈ C, IsOpen U ∧ U ⊆ i.val) ∧
        (∀ x ∈ i.val, ∃ U ∈ C, x ∈ U) ∧
        (∀ F : Finset (Set M), F.Nonempty → (∀ U ∈ F, U ∈ C) →
          (⋂₀ (F : Set (Set M))).Nonempty → Nonempty ((⋂₀ (F : Set (Set M))) ≃ₜ (Fin n → ℝ))) := by
    obtain ⟨_, x, rfl⟩ := i
    by_cases h : IsCompact (cc x)
    · obtain ⟨C, hf, rest⟩ := h₁ n M hM (cc x) (op x) isClosed_connectedComponent
        isConnected_connectedComponent h
      exact ⟨C, fun _ _ => ⟨univ, Filter.univ_mem, hf.subset fun _ hU => hU.1⟩, rest⟩
    · exact h₂ n M hM (cc x) (op x) isClosed_connectedComponent isConnected_connectedComponent h
  choose C lf ho cov good using pick
  let T := ⋃ i, C i
  have piece {U : Set M} (h : U ∈ T) {x : M} (hx : x ∈ U) : U ∈ C (k x) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have he : k x = i := by
      apply Subtype.ext
      obtain ⟨_, a, rfl⟩ := i
      exact (connectedComponent_eq (show x ∈ connectedComponent a from (ho _ U hi).2 hx)).symm
    rw [he]
    exact hi
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨i, hi⟩ := mem_iUnion.mp hU
    exact (ho i U hi).1
  · intro x
    obtain ⟨U, hU, hx⟩ := cov (k x) x mem_connectedComponent
    exact ⟨U, mem_iUnion.mpr ⟨k x, hU⟩, hx⟩
  · intro x
    obtain ⟨V, hv, hf⟩ := lf (k x) x mem_connectedComponent
    refine ⟨V ∩ cc x, Filter.inter_mem hv ((op x).mem_nhds mem_connectedComponent), ?_⟩
    refine (hf.preimage (f := fun U : T => U.val) Subtype.val_injective.injOn).subset ?_
    rintro U ⟨y, hy, hyv, hyc⟩
    have he : k x = k y := Subtype.ext (connectedComponent_eq hyc)
    refine ⟨?_, y, hy, hyv⟩
    rw [he]
    exact piece U.property hy
  · intro F hF
    let A := F.image (fun U : T => U.val)
    have eq : {x : M | ∀ U ∈ F, x ∈ (U : Set M)} = ⋂₀ (A : Set (Set M)) := by
      ext x
      simp [A]
    dsimp only
    rw [eq]
    intro h
    obtain ⟨x, hx⟩ := h
    refine good (k x) A (hF.image _) ?_ ⟨x, hx⟩
    intro U hU
    have hxU := mem_sInter.mp hx U hU
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU
    exact piece V.property hxU

end OMA.R_mo_506106_R1_H2_R1
