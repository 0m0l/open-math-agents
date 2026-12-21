import OMAStatements.S_mo_492011

open Filter Function Set Topology
open scoped Pointwise

namespace OMA.P_mo_492011

noncomputable section

abbrev R := TrivSqZeroExt ℤ (ℝ → ℤ)

abbrev Index := {s : Set ℝ // s.Countable}

def emptyIndex : Index := ⟨∅, countable_empty⟩

def singleIndex (i : ℝ) : Index := ⟨{i}, countable_singleton i⟩

instance : Nonempty Index := ⟨emptyIndex⟩

abbrev Slice (s : Index) := TrivSqZeroExt ℤ (s.val → ℤ)

/-- Restrict the square-zero component to a countable set of coordinates. -/
def restrict (s : Index) : R →+* Slice s :=
  (TrivSqZeroExt.map (LinearMap.funLeft ℤ ℤ (Subtype.val : s.val → ℝ))).toRingHom

lemma restrict_fst (s : Index) (x : R) : (restrict s x).fst = x.fst :=
  TrivSqZeroExt.fst_map _ _

lemma restrict_snd (s : Index) (x : R) (i : s.val) :
    (restrict s x).snd i = x.snd i :=
  congrFun (TrivSqZeroExt.snd_map _ _) i

def ideal (s : Index) : Ideal R := RingHom.ker (restrict s)

lemma mem_ideal {s : Index} {x : R} :
    x ∈ ideal s ↔ x.fst = 0 ∧ ∀ i ∈ s.val, x.snd i = 0 := by
  change restrict s x = 0 ↔ _
  constructor
  · intro h
    refine ⟨?_, fun i hi ↦ ?_⟩
    · simpa only [restrict_fst, TrivSqZeroExt.fst_zero] using congrArg TrivSqZeroExt.fst h
    · have he := congrArg (fun y : Slice s ↦ y.snd ⟨i, hi⟩) h
      simpa only [restrict_snd, TrivSqZeroExt.snd_zero, Pi.zero_apply] using he
  · rintro ⟨hfst, hsnd⟩
    apply TrivSqZeroExt.ext
    · simpa only [restrict_fst, TrivSqZeroExt.fst_zero]
    · funext i
      simpa only [restrict_snd, TrivSqZeroExt.snd_zero, Pi.zero_apply] using hsnd i i.property

lemma sub_mem_ideal {s : Index} {x y : R} :
    x - y ∈ ideal s ↔ restrict s x = restrict s y := by
  change restrict s (x - y) = 0 ↔ _
  rw [map_sub, sub_eq_zero]

/-- Neighbourhoods of zero fix the first component and countably many coordinates. -/
theorem basis : RingSubgroupsBasis (fun s : Index ↦ (ideal s).toAddSubgroup) :=
  RingSubgroupsBasis.of_comm _ (by
    intro s t
    refine ⟨⟨s.val ∪ t.val, s.property.union t.property⟩, ?_⟩
    intro x hx
    obtain ⟨hfst, hsnd⟩ := mem_ideal.mp hx
    exact ⟨mem_ideal.mpr ⟨hfst, fun i hi ↦ hsnd i (Or.inl hi)⟩,
      mem_ideal.mpr ⟨hfst, fun i hi ↦ hsnd i (Or.inr hi)⟩⟩) (by
    intro s
    refine ⟨s, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (ideal s).mul_mem_left x hy) (by
    intro x s
    exact ⟨s, fun y hy ↦ (ideal s).mul_mem_left x hy⟩)

local instance ringTopology : TopologicalSpace R := basis.topology

local instance ringIsTopological : IsTopologicalRing R := basis.toRingFilterBasis.isTopologicalRing

lemma nhdsBasis (a : R) :
    (𝓝 a).HasBasis (fun _ : Index ↦ True) (fun s ↦ {b : R | b - a ∈ ideal s}) :=
  basis.hasBasis_nhds a

lemma zeroBasis : (𝓝 (0 : R)).HasBasis (fun _ : Index ↦ True)
    (fun s ↦ (ideal s : Set R)) :=
  basis.hasBasis_nhds_zero

lemma idealOpen (s : Index) : IsOpen (ideal s : Set R) :=
  (ideal s).toAddSubgroup.isOpen_of_mem_nhds (zeroBasis.mem_of_mem trivial)

lemma restrictContinuous (s : Index) : @Continuous R (Slice s) ringTopology ⊥ (restrict s) := by
  let : TopologicalSpace (Slice s) := ⊥
  have : DiscreteTopology (Slice s) := discreteTopology_bot _
  apply continuous_iff_continuousAt.2
  intro x
  rw [ContinuousAt, nhds_discrete (Slice s)]
  apply tendsto_pure.2
  exact (nhdsBasis x).mem_iff.2 ⟨s, trivial, fun y hy ↦ sub_mem_ideal.mp hy⟩

local instance ringHausdorff : T2Space R := by
  apply IsTopologicalAddGroup.t2Space_of_zero_sep
  intro x hx
  by_contra! h
  have hmem (s : Index) : x ∈ ideal s :=
    h (ideal s) (zeroBasis.mem_of_mem trivial)
  apply hx
  apply TrivSqZeroExt.ext
  · exact (mem_ideal.mp (hmem emptyIndex)).1
  · funext i
    exact (mem_ideal.mp (hmem (singleIndex i))).2 i (mem_singleton i)

local instance ringUniform : UniformSpace R := IsTopologicalAddGroup.rightUniformSpace R

lemma ringComplete : CompleteSpace R where
  complete {f} hf := by
    have : f.NeBot := hf.1
    have hstable (s : Index) : ∃ c : R, ∀ᶠ y in f, restrict s y = restrict s c := by
      have he : ∀ᶠ p : R × R in f ×ˢ f, p.2 - p.1 ∈ ideal s :=
        hf.2 (preimage_mem_comap (m := fun p : R × R ↦ p.2 - p.1)
          (zeroBasis.mem_of_mem (i := s) trivial))
      obtain ⟨c, hc⟩ := he.curry.exists
      exact ⟨c, hc.mono fun y hy ↦ sub_mem_ideal.mp hy⟩
    -- The eventually constant restrictions agree on common coordinates.
    choose center hc using hstable
    let a : R := ⟨(center emptyIndex).fst, fun i ↦ (center (singleIndex i)).snd i⟩
    refine ⟨a, (nhdsBasis a).ge_iff.2 ?_⟩
    intro s _
    have hfst : (center s).fst = a.fst := by
      obtain ⟨y, hys, hye⟩ := ((hc s).and (hc emptyIndex)).exists
      have hs : y.fst = (center s).fst := by
        simpa only [restrict_fst] using congrArg TrivSqZeroExt.fst hys
      have he : y.fst = (center emptyIndex).fst := by
        simpa only [restrict_fst] using congrArg TrivSqZeroExt.fst hye
      exact hs.symm.trans he
    have hsnd (i : s.val) : (center s).snd i = a.snd i := by
      let j : (singleIndex i).val := ⟨i, mem_singleton i.val⟩
      obtain ⟨y, hys, hyj⟩ := ((hc s).and (hc (singleIndex i))).exists
      have hs : y.snd i = (center s).snd i := by
        simpa only [restrict_snd] using congrArg (fun z : Slice s ↦ z.snd i) hys
      have hj : y.snd i = (center (singleIndex i)).snd i := by
        simpa only [restrict_snd] using congrArg (fun z : Slice (singleIndex i) ↦ z.snd j) hyj
      exact hs.symm.trans hj
    have ha : restrict s (center s) = restrict s a := by
      apply TrivSqZeroExt.ext
      · simpa only [restrict_fst] using hfst
      · funext i
        simpa only [restrict_snd] using hsnd i
    exact (hc s).mono fun y hy ↦ sub_mem_ideal.mpr (hy.trans ha)

lemma admissible : OMA.S_mo_492011.Admissible R := by
  refine ⟨ringHausdorff, ringComplete, ?_, ?_⟩
  · intro U hU
    obtain ⟨s, -, hs⟩ := zeroBasis.mem_iff.1 hU
    exact ⟨ideal s, idealOpen s, hs⟩
  · refine ⟨ideal emptyIndex, idealOpen emptyIndex, fun U hU ↦ ⟨2, ?_⟩⟩
    have hker : ideal emptyIndex = TrivSqZeroExt.kerIdeal ℤ (ℝ → ℤ) := by
      ext x
      rw [mem_ideal, TrivSqZeroExt.kerIdeal, RingHom.mem_ker]
      simp [emptyIndex]
    rw [hker, TrivSqZeroExt.kerIdeal_sq]
    intro x hx
    rw [show x = 0 from Ideal.mem_bot.mp hx]
    exact mem_of_mem_nhds hU

/-- A square-zero element supported at just one coordinate. -/
def spike (i : ℝ) : R := by
  classical
  exact TrivSqZeroExt.inr fun j ↦ if j = i then 1 else 0

lemma spike_snd (i j : ℝ) : (spike i).snd j = if j = i then 1 else 0 := by
  classical
  rfl

lemma zero_mem_closure_spikes : (0 : R) ∈ closure (range spike) := by
  classical
  apply (mem_closure_iff_nhds_basis zeroBasis).2
  intro s _
  obtain ⟨i, hi⟩ : ∃ i, i ∉ s.val := by
    by_contra! h
    exact not_countable_univ (s.property.mono fun i _ ↦ h i)
  refine ⟨spike i, mem_range_self i, mem_ideal.mpr ⟨rfl, ?_⟩⟩
  intro j hj
  have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
  rw [spike_snd, if_neg hne]

lemma zero_not_mem_spikes : (0 : R) ∉ range spike := by
  rintro ⟨i, hi⟩
  have he := congrArg (fun x : R ↦ x.snd i) hi
  simp [spike_snd] at he

lemma finite_spikes_inter_compact {K : Set R} (hK : IsCompact K) :
    (range spike ∩ K).Finite := by
  classical
  let A := spike ⁻¹' K
  have hA : A.Finite := by
    by_contra hA
    have hinf : A.Infinite := hA
    let emb := hinf.natEmbedding A
    let idx : ℕ → ℝ := fun n ↦ (emb n).val
    -- One discrete restriction retains all of the selected support coordinates.
    let s : Index := ⟨range idx, countable_range idx⟩
    let : TopologicalSpace (Slice s) := ⊥
    have : DiscreteTopology (Slice s) := discreteTopology_bot _
    have hfin : (restrict s '' K).Finite :=
      (hK.image (restrictContinuous s)).finite (isDiscrete_univ_iff.2 inferInstance |>.mono
        (subset_univ _))
    let g (n : ℕ) := restrict s (spike (idx n))
    have hg : Injective g := by
      intro n m h
      have he := congrArg (fun y : Slice s ↦ y.snd ⟨idx n, mem_range_self n⟩) h
      change (restrict s (spike (idx n))).snd ⟨idx n, mem_range_self n⟩ =
        (restrict s (spike (idx m))).snd ⟨idx n, mem_range_self n⟩ at he
      have hidx : idx n = idx m := by
        by_contra hne
        simp [restrict_snd, spike_snd, hne] at he
      exact emb.injective (Subtype.ext hidx)
    exact (infinite_range_iff hg).2 inferInstance |>.not_finite (hfin.subset (by
      rintro _ ⟨n, rfl⟩
      exact ⟨spike (idx n), (emb n).property, rfl⟩))
  have hf := hA.image spike
  apply hf.subset
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  exact ⟨i, hi, rfl⟩

lemma not_compactlyGenerated : ¬ CompactlyGeneratedSpace R := by
  intro h
  have hclosed : IsClosed (range spike) :=
    CompactlyGeneratedSpace.isClosed fun _ hK ↦ (finite_spikes_inter_compact hK).isClosed
  exact zero_not_mem_spikes (hclosed.closure_eq ▸ zero_mem_closure_spikes)

end

end OMA.P_mo_492011

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492011.main) := by
  intro h
  exact OMA.P_mo_492011.not_compactlyGenerated
    (@h OMA.P_mo_492011.R inferInstance OMA.P_mo_492011.ringTopology
      OMA.P_mo_492011.ringIsTopological OMA.P_mo_492011.admissible)
