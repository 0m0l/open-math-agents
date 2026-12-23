import OMAStatements.S_mo_471912
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Lattice.Prod
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Instances.Shrink
import Mathlib.Algebra.Group.Shrink
import Mathlib.GroupTheory.FiniteIndexNormalSubgroup

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_471912_R1

open scoped ContDiff Manifold

/-- Simultaneous separation of a finite set in a finite-rank free abelian
lattice, in integer coordinates. -/
def H1 : Prop :=
  ∀ (r : ℕ) (s : Finset (Multiplicative (Fin r → ℤ))),
    ∃ L : Subgroup (Multiplicative (Fin r → ℤ)), L.Normal ∧ L.FiniteIndex ∧
      ∀ x ∈ s, x ∈ L → x = 1

/-- The remaining input is pointwise finite-quotient separation for lattices
that are not finite-rank free abelian. It suffices to work in the base universe,
since a second-countable Hausdorff space embeds as a set into `Set ℕ`. -/
def H2 : Prop :=
  ∀ (N : Type) [Group N] [TopologicalSpace N] [T2Space N] [IsTopologicalGroup N]
    [SecondCountableTopology N] [ConnectedSpace N] [LocallyCompactSpace N]
    [Group.IsNilpotent N]
    (Γ : Subgroup N) [DiscreteTopology Γ] [CompactSpace (N ⧸ Γ)],
    (¬ ∃ r : ℕ, Nonempty (Γ ≃* Multiplicative (Fin r → ℤ))) →
    ∀ γ : Γ, γ ≠ 1 →
      ∃ Γ' : Subgroup Γ, Γ'.Normal ∧ Γ'.FiniteIndex ∧ γ ∉ Γ'

theorem finite_on_compact {N : Type*} [Group N] [TopologicalSpace N]
    [T2Space N] [IsTopologicalGroup N] (Γ : Subgroup N) [DiscreteTopology Γ]
    {K : Set N} (hK : IsCompact K) : {γ : Γ | (γ : N) ∈ K}.Finite :=
  ((Subgroup.isClosed_of_discrete (H := Γ)).isClosedEmbedding_subtypeVal.isCompact_preimage
    hK).finite_of_discrete

/-- Reduce every coordinate modulo one integer larger than every absolute
coordinate of every lattice point in the compact set. -/
theorem free_abelian_case : H1 := by
  classical
  intro r s
  let t := s ×ˢ (Finset.univ : Finset (Fin r))
  let size : Multiplicative (Fin r → ℤ) × Fin r → ℕ := fun p => (p.1.toAdd p.2).natAbs
  let b := t.sup size
  let m := b + 1
  let _ : NeZero m := ⟨Nat.succ_ne_zero b⟩
  let red : Multiplicative (Fin r → ℤ) →* Multiplicative (Fin r → ZMod m) :=
    { toFun := fun v => Multiplicative.ofAdd (fun i => (v.toAdd i : ZMod m))
      map_one' := by
        change Multiplicative.ofAdd (fun _ : Fin r => ((0 : ℤ) : ZMod m)) =
          Multiplicative.ofAdd (fun _ : Fin r => (0 : ZMod m))
        simp
      map_mul' := by
        intro x y
        change Multiplicative.ofAdd (fun i => ((x.toAdd i + y.toAdd i : ℤ) : ZMod m)) =
          Multiplicative.ofAdd (fun i => (x.toAdd i : ZMod m) + (y.toAdd i : ZMod m))
        simp only [Int.cast_add] }
  refine ⟨red.ker, inferInstance, Subgroup.finiteIndex_ker red, ?_⟩
  intro x hxs hx
  have hf : red x = 1 := MonoidHom.mem_ker.mp hx
  change (x.toAdd : Fin r → ℤ) = (fun _ => 0)
  funext i
  have hcast : (x.toAdd i : ZMod m) = 0 :=
    congrArg (fun v : Multiplicative (Fin r → ZMod m) => v.toAdd i) hf
  by_contra hi
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hcast
  have hm : m ≤ (x.toAdd i).natAbs := by
    simpa using Int.natAbs_le_of_dvd_ne_zero hd hi
  have ht : (x, i) ∈ t := Finset.mem_product.mpr ⟨hxs, Finset.mem_univ i⟩
  have hb : (x.toAdd i).natAbs ≤ b := Finset.le_sup (f := size) ht
  exact (Nat.not_succ_le_self b) (hm.trans hb)

theorem separate_finset {G : Type*} [Group G]
    (h : ∀ x : G, x ≠ 1 → ∃ L : Subgroup G, L.Normal ∧ L.FiniteIndex ∧ x ∉ L)
    (s : Finset G) : ∃ L : Subgroup G, L.Normal ∧ L.FiniteIndex ∧
      ∀ x ∈ s, x ∈ L → x = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, inferInstance, inferInstance, by simp⟩
  | insert a t _ ih =>
    obtain ⟨L, hLn, hLf, hL⟩ := ih
    by_cases ha : a = 1
    · refine ⟨L, hLn, hLf, ?_⟩
      intro x hx hxL
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact hL x hx hxL
    · obtain ⟨M, hMn, hMf, hM⟩ := h a ha
      refine ⟨L ⊓ M, inferInstance, inferInstance, ?_⟩
      intro x hx hxLM
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (hM hxLM.2).elim
      · exact hL x hx hxLM.1

private theorem small_of_second_countable (N : Type*) [TopologicalSpace N]
    [T2Space N] [SecondCountableTopology N] : Small.{0} N := by
  let _ := TopologicalSpace.encodableCountableBasis N
  let code (x : N) : Set ℕ := {k | ∃ U : TopologicalSpace.countableBasis N,
    x ∈ (U : Set N) ∧ Encodable.encode U = k}
  apply small_of_injective (f := code)
  intro x y hxy
  by_contra hne
  have hx : x ∈ ({y} : Set N)ᶜ := by simpa using hne
  obtain ⟨U, hU, hxU, hsub⟩ :=
    (TopologicalSpace.isBasis_countableBasis N).exists_subset_of_mem_open hx
      (isClosed_singleton (x := y)).isOpen_compl
  have hc : Encodable.encode (⟨U, hU⟩ : TopologicalSpace.countableBasis N) ∈ code x :=
    ⟨⟨U, hU⟩, hxU, rfl⟩
  rw [hxy] at hc
  obtain ⟨V, hyV, hV⟩ := hc
  have he := Encodable.encode_injective hV
  subst V
  simpa using hsub hyV

private theorem complementary_case (h₂ : H2) {N : Type*} [Group N] [TopologicalSpace N]
    [T2Space N] [IsTopologicalGroup N] [SecondCountableTopology N] [ConnectedSpace N]
    [LocallyCompactSpace N] [Group.IsNilpotent N]
    (Γ : Subgroup N) [DiscreteTopology Γ] [CompactSpace (N ⧸ Γ)]
    (hΓ : ¬ ∃ r : ℕ, Nonempty (Γ ≃* Multiplicative (Fin r → ℤ)))
    (γ : Γ) (hγ : γ ≠ 1) :
    ∃ L : Subgroup Γ, L.Normal ∧ L.FiniteIndex ∧ γ ∉ L := by
  let _ := small_of_second_countable N
  let S := Shrink.{0} N
  let e : N ≃* S := (Shrink.mulEquiv (α := N)).symm
  let t : N ≃ₜ S := Shrink.homeomorph N
  let _ : T2Space S := t.t2Space
  let _ : SecondCountableTopology S := t.symm.secondCountableTopology
  let _ : ConnectedSpace S := t.connectedSpace_iff.mp inferInstance
  let _ : LocallyCompactSpace S := t.locallyCompactSpace_iff.mp inferInstance
  let _ : Group.IsNilpotent S := Group.nilpotent_of_mulEquiv e
  let _ : IsTopologicalGroup S := t.symm.isInducing.topologicalGroup e.symm
  let Δ := Γ.map e.toMonoidHom
  let d : Γ ≃* Δ := e.subgroupMap Γ
  have hde : Topology.IsEmbedding (d : Γ → Δ) :=
    (Topology.IsEmbedding.of_comp_iff
      (g := (Subtype.val : Δ → S)) Topology.IsEmbedding.subtypeVal).mp
      (t.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
  let _ : DiscreteTopology Δ := (hde.toHomeomorphOfSurjective d.surjective).symm.isEmbedding.discreteTopology
  let q : N ⧸ Γ → S ⧸ Δ := Quotient.map' e (by
    intro x y hxy
    apply QuotientGroup.leftRel_apply.mpr
    rw [← map_inv, ← map_mul]
    exact ⟨x⁻¹ * y, QuotientGroup.leftRel_apply.mp hxy, rfl⟩)
  have hq : Continuous q := by
    apply (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr
    exact QuotientGroup.continuous_mk.comp t.continuous
  have hqs : Function.Surjective q := by
    intro z
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨QuotientGroup.mk x, rfl⟩
  let _ : CompactSpace (S ⧸ Δ) := Function.Surjective.compactSpace hq hqs
  have hΔ : ¬ ∃ r : ℕ, Nonempty (Δ ≃* Multiplicative (Fin r → ℤ)) := by
    rintro ⟨r, ⟨i⟩⟩
    exact hΓ ⟨r, ⟨d.trans i⟩⟩
  have hδ : d γ ≠ 1 := by
    intro he
    exact hγ (d.injective (he.trans (map_one d).symm))
  obtain ⟨L, hLn, hLf, hL⟩ := h₂ S Δ hΔ (d γ) hδ
  let P := (FiniteIndexNormalSubgroup.ofSubgroup L).comap d.toMonoidHom
  exact ⟨P.toSubgroup, inferInstance, inferInstance, hL⟩

/-- The free abelian branch uses the integer coordinates. In the other branch
intersect the pointwise separators for the finitely many points in the compact set. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_471912.main := by
  classical
  intro h₁ h₂ n N _ _ _ _ _ _ _ _ Γ _ _ K hK
  let _ : IsTopologicalGroup N := topologicalGroup_of_lieGroup
    (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
  have hs := finite_on_compact Γ hK
  by_cases hΓ : ∃ r : ℕ, Nonempty (Γ ≃* Multiplicative (Fin r → ℤ))
  · obtain ⟨r, ⟨e⟩⟩ := hΓ
    obtain ⟨L, hLn, hLf, hL⟩ := h₁ r (hs.toFinset.map e.toEquiv.toEmbedding)
    let P := (FiniteIndexNormalSubgroup.ofSubgroup L).comap e.toMonoidHom
    refine ⟨P.toSubgroup, inferInstance, inferInstance, ?_⟩
    intro γ hγ hγK
    apply e.injective
    rw [map_one]
    exact hL (e γ) (Finset.mem_map.mpr ⟨γ, hs.mem_toFinset.mpr hγK, rfl⟩) hγ
  · let _ : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace
      (EuclideanSpace ℝ (Fin n)) N
    obtain ⟨L, hLn, hLf, hL⟩ := separate_finset (complementary_case h₂ Γ hΓ) hs.toFinset
    exact ⟨L, hLn, hLf, fun γ hγ hγK => hL γ (hs.mem_toFinset.mpr hγK) hγ⟩

end OMA.R_mo_471912_R1
