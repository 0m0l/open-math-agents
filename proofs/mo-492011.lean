import OMAStatements.S_mo_492011

open Filter Function Set Topology
open scoped Pointwise

namespace OMA.P_mo_492011

noncomputable section

abbrev R := TrivSqZeroExt ℤ (ℝ → ℤ)

abbrev Index := {s : Set ℝ // s.Countable}

instance : Inhabited Index := ⟨∅, countable_empty⟩

def J (s : Set ℝ) : Ideal R where
  carrier := {x | x.fst = 0 ∧ ∀ i ∈ s, x.snd i = 0}
  zero_mem' := by simp
  add_mem' hx hy := by simp_all
  smul_mem' a x hx := by simp_all

theorem basis : RingSubgroupsBasis (fun s : Index ↦ (J s.1).toAddSubgroup) :=
  .of_comm _ (fun s t ↦ ⟨⟨_, s.2.union t.2⟩, fun _ h ↦
      ⟨⟨h.1, fun i hi ↦ h.2 i (.inl hi)⟩, h.1, fun i hi ↦ h.2 i (.inr hi)⟩⟩)
    (fun s ↦ ⟨s, by
      rintro _ ⟨x, -, y, hy, rfl⟩
      exact (J s.1).mul_mem_left x hy⟩)
    fun x s ↦ ⟨s, fun _ hy ↦ (J s.1).mul_mem_left x hy⟩

local instance : TopologicalSpace R := basis.topology

local instance : IsTopologicalRing R := basis.toRingFilterBasis.isTopologicalRing

local instance : UniformSpace R := IsTopologicalAddGroup.rightUniformSpace R

lemma idealOpen (s : Index) : IsOpen (J s.1 : Set R) :=
  (J s.1).toAddSubgroup.isOpen_of_mem_nhds (basis.hasBasis_nhds_zero.mem_of_mem (i := s) trivial)

local instance : T2Space R := by
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx ↦ ?_
  by_contra! h
  have hm (s : Index) : x ∈ J s.1 := h _ (basis.hasBasis_nhds_zero.mem_of_mem trivial)
  exact hx <| TrivSqZeroExt.ext (hm default).1 <| funext fun i ↦
    (hm ⟨{i}, countable_singleton i⟩).2 i rfl

lemma admissible : OMA.S_mo_492011.Admissible R := by
  refine ⟨inferInstance, ⟨fun {f} hf ↦ ?_⟩, fun U hU ↦ ?_, J ∅, idealOpen default, fun U hU ↦ ⟨2, ?_⟩⟩
  · have := hf.1
    have hc (s : Index) : ∃ c : R, ∀ᶠ y in f, y - c ∈ J s.1 :=
      (show ∀ᶠ p : R × R in f ×ˢ f, p.2 - p.1 ∈ J s.1 from
        hf.2 (preimage_mem_comap (basis.hasBasis_nhds_zero.mem_of_mem (i := s) trivial))).curry.exists
    choose c hc using hc
    refine ⟨⟨(c default).fst, fun i ↦ (c ⟨{i}, countable_singleton i⟩).snd i⟩,
      (basis.hasBasis_nhds _).ge_iff.2 fun s _ ↦ ?_⟩
    have key (t : Index) : ∀ᶠ y in f, y.fst = (c t).fst ∧ ∀ i ∈ t.1, y.snd i = (c t).snd i :=
      (hc t).mono fun y h ↦ ⟨sub_eq_zero.1 h.1, fun i hi ↦ sub_eq_zero.1 (h.2 i hi)⟩
    refine (key s).mono fun y hy ↦ ⟨?_, fun i hi ↦ ?_⟩
    · obtain ⟨z, hz, hz'⟩ := ((key s).and (key default)).exists
      exact sub_eq_zero.2 (hy.1.trans (hz.1.symm.trans hz'.1))
    · obtain ⟨z, hz, hz'⟩ := ((key s).and (key ⟨{i}, countable_singleton i⟩)).exists
      exact sub_eq_zero.2 ((hy.2 i hi).trans ((hz.2 i hi).symm.trans (hz'.2 i rfl)))
  · obtain ⟨s, -, hs⟩ := basis.hasBasis_nhds_zero.mem_iff.1 hU
    exact ⟨J s.1, idealOpen s, hs⟩
  · have : J ∅ ^ 2 = ⊥ := by
      rw [pow_two, eq_bot_iff, Ideal.mul_le]
      intro x hx y hy
      exact TrivSqZeroExt.ext (by simp [hx.1]) (by simp [hx.1, hy.1])
    simpa [this] using mem_of_mem_nhds hU

def spike (i : ℝ) : R := .inr (Pi.single i 1)

lemma not_compactlyGenerated : ¬ CompactlyGeneratedSpace R := by
  intro h
  have hclosed : IsClosed (range spike) := by
    refine CompactlyGeneratedSpace.isClosed fun K hK ↦ Set.Finite.isClosed ?_
    rw [← image_preimage_eq_range_inter]
    refine Set.Finite.image _ (by_contra fun hA ↦ ?_)
    let e := Set.Infinite.natEmbedding _ hA
    let s : Index := ⟨range fun n ↦ (e n).1, countable_range _⟩
    have := QuotientAddGroup.discreteTopology (N := (J s.1).toAddSubgroup) (idealOpen s)
    refine infinite_range_of_injective (Subtype.val_injective.comp e.injective)
      (Set.Finite.of_finite_image (f := fun i ↦ (spike i : R ⧸ (J s.1).toAddSubgroup))
        ((hK.image QuotientAddGroup.continuous_mk).finite_of_discrete.subset ?_) fun i hi j _ hij ↦ ?_)
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact mem_image_of_mem _ (e n).2
    · by_contra hne
      have := (QuotientAddGroup.eq.1 hij).2 i hi
      simp [spike, hne] at this
  have : (0 : R) ∈ closure (range spike) := by
    refine (mem_closure_iff_nhds_basis basis.hasBasis_nhds_zero).2 fun s _ ↦ ?_
    obtain ⟨i, hi⟩ := (ne_univ_iff_exists_notMem s.1).1 fun h ↦ not_countable_univ (h ▸ s.2)
    exact ⟨_, mem_range_self i, rfl, fun j hj ↦ Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi) _⟩
  obtain ⟨i, hi⟩ := hclosed.closure_eq ▸ this
  simpa [spike] using congrArg (fun x : R ↦ x.snd i) hi

end

end OMA.P_mo_492011

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492011.main) := fun h ↦
  OMA.P_mo_492011.not_compactlyGenerated (@h _ _ OMA.P_mo_492011.basis.topology
    OMA.P_mo_492011.basis.toRingFilterBasis.isTopologicalRing OMA.P_mo_492011.admissible)
