import OMAStatements.S_mo_116956

open CategoryTheory TopologicalSpace

namespace OMA.Mo116956Helper

private lemma locallyFinite_comp {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {g : α → β} (hg : Continuous g) {s : ι → Set β} (hs : LocallyFinite s) :
    LocallyFinite (fun i => g ⁻¹' s i) := by
  intro x
  obtain ⟨t, ht, hfin⟩ := hs (g x)
  refine ⟨g ⁻¹' t, hg.continuousAt.preimage_mem_nhds ht, hfin.subset ?_⟩
  rintro i ⟨y, hy1, hy2⟩
  exact ⟨g y, hy1, hy2⟩

private lemma tsupport_comp_subset {α γ : Type*} [TopologicalSpace α] [TopologicalSpace γ]
    (f : C(α, ℝ)) (g : C(γ, α)) :
    tsupport (f.comp g) ⊆ g ⁻¹' tsupport f := by
  have hcl : IsClosed (g ⁻¹' tsupport f) := (isClosed_tsupport f).preimage g.continuous
  exact closure_minimal (fun _ hx => subset_closure hx) hcl

private def restrictPartitionOfUnity {X : Type} [TopologicalSpace X]
    {U W : Opens X} (h : W ⟶ U) {ι : Type} (f : PartitionOfUnity ι U) :
    PartitionOfUnity ι W :=
  let incl : C(W, U) := ⟨fun x => ⟨x.1, h.le x.2⟩, continuous_subtype_val.subtype_mk _⟩
  { toFun := fun i => (f i).comp incl
    locallyFinite' := locallyFinite_comp incl.continuous f.locallyFinite
    nonneg' := fun i x => f.nonneg i (incl x)
    sum_eq_one' := fun x _ => f.sum_eq_one (Set.mem_univ (incl x))
    sum_le_one' := fun x => f.sum_le_one (incl x) }

private def numerableCoverage (X : Type) [TopologicalSpace X] : Coverage (Opens X) where
  coverings U := {R : Presieve U | OMA.S_mo_116956.IsNumerablePresieve R}
  pullback := by
    intro U W h S hS
    rcases hS with ⟨ι, f, hf⟩
    let T : Presieve W := fun {V'} (_ : V' ⟶ W) =>
      ∃ (V : Opens X) (g : V ⟶ U), S g ∧ V' ≤ V
    refine ⟨T, ?_, ?_⟩
    · refine ⟨ι, restrictPartitionOfUnity h f, ?_⟩
      intro i
      obtain ⟨V, g, hg, hts⟩ := hf i
      refine ⟨V ⊓ W, homOfLE inf_le_right, ⟨V, g, hg, inf_le_left⟩, ?_⟩
      intro x hx
      have hx' := tsupport_comp_subset (f i)
        ⟨fun y : W => (⟨y.1, h.le y.2⟩ : U), continuous_subtype_val.subtype_mk _⟩ hx
      exact ⟨hts hx', x.2⟩
    · rintro V' k ⟨V, g, hg, hle⟩
      exact ⟨V, homOfLE hle, g, hg, Subsingleton.elim _ _⟩

private lemma numerableCoverage_toGrothendieck_le (X : Type) [TopologicalSpace X] :
    (numerableCoverage X).toGrothendieck ≤ Opens.grothendieckTopology X := by
  rw [← Coverage.toGrothendieck_toPrecoverage, Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
  intro U R hR
  rw [GrothendieckTopology.mem_toPrecoverage_iff, Opens.mem_grothendieckTopology]
  rcases hR with ⟨ι, f, hf⟩
  intro x hx
  have hsum : (∑ᶠ i : ι, f i ⟨x, hx⟩) = 1 := f.sum_eq_one (Set.mem_univ _)
  have hex : ∃ i : ι, f i ⟨x, hx⟩ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    simp [hnone] at hsum
  obtain ⟨i, hi⟩ := hex
  obtain ⟨V, g, hg, hts⟩ := hf i
  exact ⟨V, g, Sieve.le_generate R _ g hg, hts (subset_closure hi)⟩

end OMA.Mo116956Helper

theorem OMA.solution : type_of% @OMA.S_mo_116956.main := by
  intro X _
  refine ⟨OMA.Mo116956Helper.numerableCoverage X, ?_,
    OMA.Mo116956Helper.numerableCoverage_toGrothendieck_le X, ?_⟩
  · intro U R
    rfl
  · intro hT2 hPara
    apply le_antisymm (OMA.Mo116956Helper.numerableCoverage_toGrothendieck_le X)
    intro U S hS
    rw [Opens.mem_grothendieckTopology] at hS
    have hcov : ∀ x : U, ∃ (V : Opens X) (g : V ⟶ U), S.arrows g ∧ (x : X) ∈ V :=
      fun x => hS x.1 x.2
    choose V g hg hmem using hcov
    have hParaU : ParacompactSpace U := hPara U
    let W : U → Set U := fun x => {y : U | (y : X) ∈ V x}
    have hWopen : ∀ x : U, IsOpen (W x) :=
      fun x => (V x).isOpen.preimage continuous_subtype_val
    have hWcov : (Set.univ : Set U) ⊆ ⋃ x : U, W x :=
      fun x _ => Set.mem_iUnion.mpr ⟨x, hmem x⟩
    obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate (s := (Set.univ : Set U))
      isClosed_univ W hWopen hWcov
    have hSnum : OMA.S_mo_116956.IsNumerablePresieve S.arrows :=
      ⟨U, f, fun x => ⟨V x, g x, hg x, hf x⟩⟩
    have hgen : Sieve.generate S.arrows = S := le_antisymm
      ((Sieve.generate_le_iff S.arrows S).mpr le_rfl)
      (Sieve.le_generate S.arrows)
    rw [Coverage.mem_toGrothendieck, ← hgen]
    exact Coverage.Saturate.of U S.arrows hSnum
