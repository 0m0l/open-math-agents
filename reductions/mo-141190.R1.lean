import OMAStatements.S_mo_141190

/-!
# Comparing spaces of marked groups at adjacent ranks

A clopen set away from the free marking can be absorbed by a clopen
neighborhood of the free marking if that neighborhood contains countably
many copies accumulating only at the free marking. This turns a clopen copy
of one free marking neighborhood at a lower rank into a homeomorphism of the
two whole spaces.
-/

/-! The clopen inclusion obtained by adjoining an identity generator.
See Thomas, *The bi-embeddability relation for finitely generated groups II*. -/

namespace OMA.S_mo_141190

private def addIdentity (k : ℕ) : FreeGroup (Fin (k + 1)) →* FreeGroup (Fin k) :=
  FreeGroup.lift (Fin.lastCases 1 FreeGroup.of)

private def includeGenerators (k : ℕ) : FreeGroup (Fin k) →* FreeGroup (Fin (k + 1)) :=
  FreeGroup.map Fin.castSucc

private def pullback {k l : ℕ} (f : FreeGroup (Fin k) →* FreeGroup (Fin l))
    (N : MarkedGroups l) : MarkedGroups k :=
  letI : N.1.Normal := N.2
  ⟨N.1.comap f, inferInstance⟩

private theorem continuous_coordinate {k : ℕ} (w : FreeGroup (Fin k)) :
    @Continuous (MarkedGroups k) Prop inferInstance ⊥ (fun N => w ∈ N.1) :=
  continuous_iInf_dom (i := w) continuous_induced_dom

private theorem continuous_pullback {k l : ℕ} (f : FreeGroup (Fin k) →* FreeGroup (Fin l)) :
    Continuous (pullback f) := by
  apply continuous_iInf_rng.mpr
  intro w
  exact continuous_induced_rng.mpr (continuous_coordinate (f w))

private def extraGeneratorTrivial (k : ℕ) : Set (MarkedGroups (k + 1)) :=
  {N | FreeGroup.of (Fin.last k) ∈ N.1}

theorem isClopen_extraGeneratorTrivial (k : ℕ) : IsClopen (extraGeneratorTrivial k) := by
  let : TopologicalSpace Prop := ⊥
  let : DiscreteTopology Prop := ⟨rfl⟩
  simpa [extraGeneratorTrivial] using
    (isClopen_discrete ({True} : Set Prop)).preimage
      (continuous_coordinate (FreeGroup.of (Fin.last k)))

/-- Padding by the identity gives a homeomorphism onto a clopen set. -/
private def homeomorphExtraGeneratorTrivial (k : ℕ) :
    MarkedGroups k ≃ₜ extraGeneratorTrivial k where
  toFun N := ⟨pullback (addIdentity k) N, by
    change addIdentity k (FreeGroup.of (Fin.last k)) ∈ N.1
    simp [addIdentity]⟩
  invFun N := pullback (includeGenerators k) N.1
  left_inv N := by
    have h : (addIdentity k).comp (includeGenerators k) = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro i
      simp [addIdentity, includeGenerators, FreeGroup.map.of]
    apply Subtype.ext
    ext w
    change (addIdentity k).comp (includeGenerators k) w ∈ N.1 ↔ w ∈ N.1
    rw [h]
    rfl
  right_inv N := by
    let P := N.1.1
    let : P.Normal := N.1.2
    let π := QuotientGroup.mk' P
    have hlast : FreeGroup.of (Fin.last k) ∈ P := N.2
    have h : π.comp ((includeGenerators k).comp (addIdentity k)) = π := by
      apply FreeGroup.ext_hom
      intro i
      induction i using Fin.lastCases with
      | last =>
        simpa [addIdentity, π] using (QuotientGroup.eq_one_iff _).2 hlast |>.symm
      | cast i =>
        simp [addIdentity, includeGenerators, FreeGroup.map.of]
    apply Subtype.ext
    apply Subtype.ext
    ext w
    change (includeGenerators k) (addIdentity k w) ∈ P ↔ w ∈ P
    rw [← QuotientGroup.ker_mk' P]
    change π.comp ((includeGenerators k).comp (addIdentity k)) w = 1 ↔ π w = 1
    rw [h]
  continuous_toFun := (continuous_pullback (addIdentity k)).subtype_mk _
  continuous_invFun := (continuous_pullback (includeGenerators k)).comp continuous_subtype_val

end OMA.S_mo_141190


open Set Topology

namespace OMA.S_mo_141190

local instance : TopologicalSpace Prop := ⊥
local instance : DiscreteTopology Prop := ⟨rfl⟩

private def membershipCoordinates {k : ℕ} (N : MarkedGroups k) : FreeGroup (Fin k) → Prop :=
  fun w => w ∈ N.1

private theorem isEmbedding_membershipCoordinates (k : ℕ) :
    IsEmbedding (@membershipCoordinates k) := by
  refine ⟨⟨?_⟩, ?_⟩
  · rw [induced_to_pi]
    rfl
  · intro N M h
    apply Subtype.ext
    ext w
    exact Iff.of_eq (congrFun h w)

private theorem isClosed_coordinatesImp {G : Type*} {A B : Set (G → Prop)}
    (hA : IsClopen A) (hB : IsClopen B) :
    IsClosed {f | f ∈ A → f ∈ B} := by
  convert hA.isOpen.isClosed_compl.union hB.isClosed using 1
  ext x
  simp [imp_iff_not_or]

private theorem isClosed_range_membershipCoordinates (k : ℕ) :
    IsClosed (range (@membershipCoordinates k)) := by
  let G := FreeGroup (Fin k)
  let U (a : G) : Set (G → Prop) := {f | f a}
  have hc (a : G) : IsClopen (U a) := by
    simpa [U] using
      (isClopen_discrete ({True} : Set Prop)).preimage
        (continuous_apply a : Continuous fun f : G → Prop => f a)
  have hr : range (@membershipCoordinates k) =
      U 1 ∩ (⋂ a : G, ⋂ b : G, {f | f ∈ U a ∩ U b → f ∈ U (a * b)}) ∩
      (⋂ a : G, {f | f ∈ U a → f ∈ U a⁻¹}) ∩
      (⋂ a : G, ⋂ b : G, {f | f ∈ U a → f ∈ U (b * a * b⁻¹)}) := by
    ext f
    simp only [mem_range, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨N, rfl⟩
      exact ⟨⟨⟨N.1.one_mem, fun a b h => N.1.mul_mem h.1 h.2⟩,
        fun a h => N.1.inv_mem h⟩, fun a b h => N.2.conj_mem a h b⟩
    · rintro ⟨⟨⟨h1, hm⟩, hi⟩, hc⟩
      let N : Subgroup G :=
        { carrier := {w | f w}
          one_mem' := h1
          mul_mem' := fun ha hb => hm _ _ ⟨ha, hb⟩
          inv_mem' := fun ha => hi _ ha }
      exact ⟨⟨N, ⟨fun a ha b => hc a b ha⟩⟩, rfl⟩
  rw [hr]
  exact (((hc 1).isClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_coordinatesImp ((hc a).inter (hc b)) (hc (a * b)))).inter
      (isClosed_iInter fun a => isClosed_coordinatesImp (hc a) (hc a⁻¹))).inter
      (isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_coordinatesImp (hc a) (hc (b * a * b⁻¹)))

theorem markedGroups_t2 (k : ℕ) : T2Space (MarkedGroups k) :=
  (isEmbedding_membershipCoordinates k).t2Space

theorem markedGroups_compact (k : ℕ) : CompactSpace (MarkedGroups k) := by
  constructor
  rw [(isEmbedding_membershipCoordinates k).isCompact_iff, image_univ]
  exact (isClosed_range_membershipCoordinates k).isCompact

end OMA.S_mo_141190


open Set Topology

namespace MarkedGroupClopenAbsorption

variable {X C : Type*} [TopologicalSpace X] [TopologicalSpace C]

private def copiesMap (R : Set X) (V : ℕ → Set X) (e : ∀ n, C ≃ₜ V n) :
    R ⊕ (ℕ × C) → X :=
  Sum.elim Subtype.val (fun nc => (e nc.1 nc.2).1)

private theorem copiesMap_injective {R : Set X} {V : ℕ → Set X} (e : ∀ n, C ≃ₜ V n)
    (hR : ∀ n, Disjoint R (V n)) (hV : Pairwise (fun i j => Disjoint (V i) (V j))) :
    Function.Injective (copiesMap R V e) := by
  intro a b hab
  rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩
  · exact congrArg Sum.inl (Subtype.ext hab)
  · change a.1 = (e j b).1 at hab
    exact (Set.disjoint_left.1 (hR j) a.2 (hab.symm ▸ (e j b).2)).elim
  · change (e i a).1 = b.1 at hab
    exact (Set.disjoint_left.1 (hR i) b.2 (hab ▸ (e i a).2)).elim
  · have hij : i = j := by
      by_contra h
      change (e i a).1 = (e j b).1 at hab
      exact Set.disjoint_left.1 (hV h) (e i a).2 (hab.symm ▸ (e j b).2)
    subst j
    exact congrArg (fun c => Sum.inr (i, c)) ((e i).injective (Subtype.ext hab))

private theorem copiesMap_range (R : Set X) (V : ℕ → Set X) (e : ∀ n, C ≃ₜ V n) :
    range (copiesMap R V e) = R ∪ ⋃ n, V n := by
  ext x
  constructor
  · rintro ⟨a | ⟨n, c⟩, rfl⟩
    · exact Or.inl a.2
    · exact Or.inr (mem_iUnion.2 ⟨n, (e n c).2⟩)
  · rintro (hx | hx)
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      exact ⟨Sum.inr (n, (e n).symm ⟨x, hn⟩), congrArg Subtype.val ((e n).apply_symm_apply _)⟩

private theorem isOpenEmbedding_copiesMap {R : Set X} {V : ℕ → Set X}
    (e : ∀ n, C ≃ₜ V n) (hR : ∀ n, Disjoint R (V n)) (hV : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hRo : IsOpen R) (hVo : ∀ n, IsOpen (V n)) :
    IsOpenEmbedding (copiesMap R V e) := by
  let f (n : ℕ) (c : C) : X := (e n c).1
  have hc : ∀ n, Continuous (f n) := fun n =>
    continuous_subtype_val.comp (e n).continuous
  have ho : ∀ n, IsOpenMap (f n) := fun n =>
    (hVo n).isOpenMap_subtype_val.comp (e n).isOpenMap
  have hc' : Continuous (fun p : ℕ × C => f p.1 p.2) :=
    continuous_prod_of_discrete_left.mpr hc
  have ho' : IsOpenMap (fun p : ℕ × C => f p.1 p.2) := by
    intro U hU
    have H : (fun p : ℕ × C => f p.1 p.2) '' U =
        ⋃ n, f n '' (fun c => (n, c)) ⁻¹' U := by
      ext x
      simp only [mem_image, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨⟨n, c⟩, hc, rfl⟩
        exact ⟨n, c, hc, rfl⟩
      · rintro ⟨n, c, hc, rfl⟩
        exact ⟨(n,c), hc, rfl⟩
    rw [H]
    exact isOpen_iUnion (fun n => ho n _ (hU.preimage (continuous_const.prodMk continuous_id)))
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_subtype_val.sumElim hc') (copiesMap_injective e hR hV)
    (hRo.isOpenMap_subtype_val.sumElim ho')


private def natTimesSplit : (ℕ × C) ≃ₜ C ⊕ (ℕ × C) where
  toFun nc := match nc.1 with
    | 0 => Sum.inl nc.2
    | n + 1 => Sum.inr (n, nc.2)
  invFun := Sum.elim (fun c => (0, c)) (fun nc => (nc.1 + 1, nc.2))
  left_inv := by
    rintro ⟨n, c⟩
    cases n <;> rfl
  right_inv := by rintro (c | ⟨n, c⟩) <;> rfl
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro n
    cases n
    · exact continuous_inl
    · exact continuous_inr.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := by
    apply Continuous.sumElim
    · exact continuous_const.prodMk continuous_id
    · exact ((continuous_of_discreteTopology : Continuous Nat.succ).comp
        continuous_fst).prodMk continuous_snd

/-- A compact Hausdorff space absorbs a compact space when its puncture
has an open partition into countably many copies and an open remainder. -/
private noncomputable def absorb [T2Space X] [CompactSpace X] [T2Space C] [CompactSpace C]
    (p : X) (R : Set X) (V : ℕ → Set X) (e : ∀ n, C ≃ₜ V n)
    (hR : ∀ n, Disjoint R (V n)) (hV : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hRo : IsOpen R) (hVo : ∀ n, IsOpen (V n))
    (hcover : R ∪ ⋃ n, V n = {p}ᶜ) :
    C ⊕ X ≃ₜ X := by
  let f := copiesMap R V e
  have hf := isOpenEmbedding_copiesMap e hR hV hRo hVo
  have hr : range f = {p}ᶜ := (copiesMap_range R V e).trans hcover
  let A := R ⊕ (ℕ × C)
  let split : A ≃ₜ C ⊕ A :=
    ((Homeomorph.refl R).sumCongr natTimesSplit).trans
      ((Homeomorph.sumAssoc R C (ℕ × C)).symm.trans
        (((Homeomorph.sumComm R C).sumCongr (Homeomorph.refl (ℕ × C))).trans
          (Homeomorph.sumAssoc C R (ℕ × C))))
  let g := Sum.map id f ∘ split
  have hg : IsEmbedding g := by
    have hmap : IsOpenEmbedding (Sum.map (@id C) f) :=
      IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_id.sumMap hf.continuous)
        (Function.Injective.sumMap Function.injective_id hf.injective)
        (IsOpenMap.id.sumMap hf.isOpenMap)
    exact hmap.isEmbedding.comp split.isEmbedding
  have hgr : range g = {Sum.inr p}ᶜ := by
    have hRange : range g = range (Sum.map (@id C) f) :=
      split.surjective.range_comp _
    rw [hRange]
    ext v
    cases v with
    | inl c => simp only [mem_range, mem_compl_iff, mem_singleton_iff, Sum.inl_ne_inr, not_false_eq_true,
        iff_true]; exact ⟨Sum.inl c, rfl⟩
    | inr x =>
      rw [mem_compl_iff, mem_singleton_iff, Sum.inr.injEq]
      change (∃ z : C ⊕ A, Sum.map id f z = Sum.inr x) ↔ x ≠ p
      rw [← mem_compl_singleton_iff, ← hr]
      constructor
      · rintro ⟨z | z, hz⟩
        · cases hz
        · exact ⟨z, Sum.inr.inj hz⟩
      · rintro ⟨z, rfl⟩
        exact ⟨Sum.inr z, rfl⟩
  exact (OnePoint.equivOfIsEmbeddingOfRangeEq (Sum.inr p) g hg hgr).symm.trans
    (OnePoint.equivOfIsEmbeddingOfRangeEq p f hf.isEmbedding hr)

end MarkedGroupClopenAbsorption


namespace OMA.R_mo_141190_R1

open OMA.S_mo_141190 Set

private def freePoint (k : ℕ) : MarkedGroups k := ⟨⊥, inferInstance⟩

private noncomputable def sumClopen {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {S : Set X} (hS : IsClopen S) : S ⊕ (Sᶜ : Set X) ≃ₜ X := by
  classical
  letI := isCompact_iff_compactSpace.mp hS.isClosed.isCompact
  letI := isCompact_iff_compactSpace.mp hS.compl.isClosed.isCompact
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.sumCompl S)
  exact continuous_subtype_val.sumElim continuous_subtype_val

/-- At some adjacent ranks at least two, a clopen neighborhood of the free
marking of higher rank has a clopen copy in the lower rank. -/
def H1 : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∃ (U : Set (MarkedGroups (k + 1))) (V : Set (MarkedGroups k)),
    IsClopen U ∧ IsClopen V ∧ freePoint (k + 1) ∈ U ∧ Nonempty (U ≃ₜ V)

/-- In each clopen neighborhood of the free marking, a clopen set avoiding
that marking has disjoint copies with no other accumulation outside them. -/
def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (A B : Set (MarkedGroups k)),
    IsClopen A → IsClopen B → freePoint k ∉ A → ∀ hB : freePoint k ∈ B,
    ∃ (R : Set B) (V : ℕ → Set B),
      IsOpen R ∧ (∀ n, IsOpen (V n)) ∧ (∀ n, Disjoint R (V n)) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (R ∪ ⋃ n, V n) = {⟨freePoint k, hB⟩}ᶜ ∧
      ∀ n, Nonempty (A ≃ₜ V n)

theorem absorption (h₂ : H2) {k : ℕ} (hk : 2 ≤ k)
    {A B : Set (MarkedGroups k)} (hA : IsClopen A) (hB : IsClopen B)
    (hpA : freePoint k ∉ A) (hpB : freePoint k ∈ B) :
    Nonempty (A ⊕ B ≃ₜ B) := by
  classical
  let : T2Space (MarkedGroups k) := markedGroups_t2 k
  let : CompactSpace (MarkedGroups k) := markedGroups_compact k
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA.isClosed.isCompact
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB.isClosed.isCompact
  obtain ⟨R, V, hRo, hVo, hR, hV, hcover, he⟩ := h₂ k hk A B hA hB hpA hpB
  let e := fun n => Classical.choice (he n)
  exact ⟨MarkedGroupClopenAbsorption.absorb ⟨freePoint k, hpB⟩ R V e
    hR hV hRo hVo hcover⟩

private theorem homeomorph_of_free_mem (h₂ : H2) {k : ℕ} (hk : 2 ≤ k)
    {B : Set (MarkedGroups k)} (hB : IsClopen B) (hp : freePoint k ∈ B) :
    Nonempty (B ≃ₜ MarkedGroups k) := by
  let : T2Space (MarkedGroups k) := markedGroups_t2 k
  let : CompactSpace (MarkedGroups k) := markedGroups_compact k
  have hp' : freePoint k ∉ Bᶜ := by simpa using hp
  obtain ⟨e⟩ := absorption h₂ hk hB.compl hB hp' hp
  exact ⟨(e.symm.trans (Homeomorph.sumComm _ _)).trans (sumClopen hB)⟩

private theorem absorb_clopen_away (h₂ : H2) {k : ℕ} (hk : 2 ≤ k)
    {A : Set (MarkedGroups k)} (hA : IsClopen A) (hp : freePoint k ∉ A) :
    Nonempty (A ⊕ MarkedGroups k ≃ₜ MarkedGroups k) := by
  have hu : freePoint k ∈ (univ : Set (MarkedGroups k)) := mem_univ _
  obtain ⟨e⟩ := absorption h₂ hk hA isClopen_univ hp hu
  obtain ⟨g⟩ := homeomorph_of_free_mem h₂ hk isClopen_univ hu
  exact ⟨((Homeomorph.refl A).sumCongr g.symm).trans (e.trans g)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_141190.main := by
  intro h₁ h₂
  obtain ⟨k, hk, U, V, hU, hV, hpU, ⟨e⟩⟩ := h₁
  have hk' : 2 ≤ k + 1 := by omega
  obtain ⟨f⟩ := homeomorph_of_free_mem h₂ hk' hU hpU
  refine ⟨k, k + 1, by omega, ?_⟩
  by_cases hpV : freePoint k ∈ V
  · obtain ⟨g⟩ := homeomorph_of_free_mem h₂ hk hV hpV
    exact ⟨g.symm.trans (e.symm.trans f)⟩
  · obtain ⟨g⟩ := absorb_clopen_away h₂ hk hV hpV
    have hp : freePoint (k + 1) ∉ extraGeneratorTrivial k := by
      change FreeGroup.of (Fin.last k) ∉ (⊥ : Subgroup (FreeGroup (Fin (k + 1))))
      simp
    obtain ⟨j⟩ := absorb_clopen_away h₂ hk' (isClopen_extraGeneratorTrivial k) hp
    let swap := Homeomorph.sumComm (MarkedGroups (k + 1)) (MarkedGroups k)
    exact ⟨g.symm.trans
      (((e.symm.trans f).sumCongr (Homeomorph.refl _)).trans
        (swap.trans (((homeomorphExtraGeneratorTrivial k).sumCongr
          (Homeomorph.refl _)).trans j)))⟩

end OMA.R_mo_141190_R1
