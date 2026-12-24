import OMAStatements.S_mo_228261

/-!
# The cardinal induction argument for pointwise minimal flows

We prove that an arbitrary family of nonempty open sets is met by a single orbit.
Well-order it with initial ordinal length. At step i, meet the current open set
and all finite intersections of earlier auxiliary opens along one orbit, by
induction on cardinality. Pointwise minimality puts this entire orbit closure in
the saturation of the current open set. Enclose the orbit closure in an auxiliary
open set whose closure still lies in that saturation. This preserves the finite
intersection property, so compactness finishes the induction at any cardinal.
-/

namespace EllisArgument

open Set Cardinal

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

structure Flow (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] : Prop where
  cont : ∀ t : G, Continuous fun x : X => t • x
  trans : ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
    ∃ t : G, ((fun x => t • x) '' U ∩ V).Nonempty
  min : ∀ x y : X, y ∈ closure (MulAction.orbit G x) →
    closure (MulAction.orbit G y) = closure (MulAction.orbit G x)

def hit (G : Type) [Group G] [MulAction G X] (U : Set X) : Set X :=
  {x | ∃ t : G, t • x ∈ U}

namespace Flow

variable (D : Flow G X)
include D

lemma hit_open {U : Set X} (hu : IsOpen U) : IsOpen (hit G U) := by
  have h : hit G U = ⋃ t : G, (fun x => t • x) ⁻¹' U := by
    ext; simp [hit]
  rw [h]
  exact isOpen_iUnion fun t => hu.preimage (D.cont t)

lemma meet {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (h : U.Nonempty) (k : V.Nonempty) :
    (U ∩ hit G V).Nonempty := by
  obtain ⟨t,y,⟨x,hx,rfl⟩,hy⟩ := D.trans U V hu hv h k
  exact ⟨x,hx,t,hy⟩

lemma cover_orbit {U : Set X} (hu : IsOpen U) {x : X} (hx : x ∈ hit G U) :
    closure (MulAction.orbit G x) ⊆ hit G U := by
  obtain ⟨t,ht⟩ := hx
  intro y hy
  have h : t • x ∈ closure (MulAction.orbit G y) := by
    rw [D.min x y hy]
    exact subset_closure (MulAction.mem_orbit_iff.mpr ⟨t,rfl⟩)
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp h U hu ht
  obtain ⟨s,rfl⟩ := MulAction.mem_orbit_iff.mp hz'
  exact ⟨s,hz⟩

variable [Nonempty X]

lemma meet_finite {ι : Type} (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hn : ∀ i, (U i).Nonempty) (s : Finset ι) :
    (⋂ i ∈ s, hit G (U i)).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.set_biInter_insert,inter_comm]
    exact D.meet (isOpen_biInter_finset fun i _ => D.hit_open (ho i)) (ho a) ih (hn a)

variable [CompactSpace X] [T2Space X]

omit [Nonempty X] in
/-- The induction step for one new auxiliary open set. Only previous finite
intersections that are nonempty and open need to be met. -/
lemma shrink {ι : Type} (H : ∀ W : Option ι → Set X, (∀ i, IsOpen (W i)) →
    (∀ i, (W i).Nonempty) → ∃ x, ∀ i, x ∈ hit G (W i))
    {U : Set X} (hu : IsOpen U) (hn : U.Nonempty) (V : ι → Set X) :
    ∃ A : Set X, IsOpen A ∧ closure A ⊆ hit G U ∧
      ∀ i, IsOpen (V i) → (V i).Nonempty → (A ∩ V i).Nonempty := by
  classical
  let W : Option ι → Set X
    | none => U
    | some i => if IsOpen (V i) ∧ (V i).Nonempty then V i else U
  have hw : ∀ i, IsOpen (W i) ∧ (W i).Nonempty := by
    rintro (_|i)
    · exact ⟨hu,hn⟩
    · simp only [W]; split
      · assumption
      · exact ⟨hu,hn⟩
  obtain ⟨x,hx⟩ := H W (fun i => (hw i).1) (fun i => (hw i).2)
  obtain ⟨A,ha,hs,hc⟩ := normal_exists_closure_subset isClosed_closure
    (D.hit_open hu) (D.cover_orbit hu (hx none))
  refine ⟨A,ha,hc,?_⟩
  intro i hi hk
  obtain ⟨t,ht⟩ := hx (some i)
  have hm : t • x ∈ MulAction.orbit G x := MulAction.mem_orbit_iff.mpr ⟨t,rfl⟩
  exact ⟨_,hs (subset_closure hm),by simpa only [W,if_pos (And.intro hi hk)] using ht⟩

/-- Induct on the size of the family. This also works at singular cardinals,
since at any given step the set of all earlier indices has smaller size. -/
lemma all_hits (c : Cardinal) :
    ∀ ι : Type, #ι = c → ∀ U : ι → Set X, (∀ i, IsOpen (U i)) →
      (∀ i, (U i).Nonempty) → ∃ x, ∀ i, x ∈ hit G (U i) := by
  classical
  induction c using (wellFounded_lt (α := Cardinal.{0})).induction with
  | h c ih =>
    intro ι hι U ho hn
    by_cases hc : c < ℵ₀
    · have := mk_lt_aleph0_iff.mp (hι.trans_lt hc)
      let _ := Fintype.ofFinite ι
      obtain ⟨x,hx⟩ := D.meet_finite U ho hn Finset.univ
      exact ⟨x,by simpa using hx⟩
    let J := c.ord.ToType
    obtain ⟨e⟩ : Nonempty (J ≃ ι) := Cardinal.eq.mp ((mk_ord_toType c).trans hι.symm)
    have small (i : J) : #(Option (Finset (Iio i))) < c := by
      cases finite_or_infinite (Iio i) with
      | inl hf => exact (mk_lt_aleph0_iff.mpr inferInstance).trans_le (not_lt.mp hc)
      | inr hi =>
        rw [mk_option,mk_finset_of_infinite,Cardinal.add_one_eq (aleph0_le_mk _)]
        exact mk_Iio_toType_ord_lt i
    let past (i : J) (f : ∀ j : J, j < i → Set X) (s : Finset (Iio i)) :=
      ⋂ j ∈ s, f j.val j.property
    have step (i : J) (f : ∀ j : J, j < i → Set X) :
        ∃ A : Set X, IsOpen A ∧ closure A ⊆ hit G (U (e i)) ∧
          ∀ s, IsOpen (past i f s) → (past i f s).Nonempty → (A ∩ past i f s).Nonempty :=
      D.shrink (ih _ (small i) _ rfl) (ho _) (hn _) (past i f)
    choose F hF using step
    let V : J → Set X := wellFounded_lt.fix (C := fun _ : J => Set X) F
    have spec (i : J) : IsOpen (V i) ∧ closure (V i) ⊆ hit G (U (e i)) ∧
        ∀ s, IsOpen (past i (fun j _ => V j) s) → (past i (fun j _ => V j) s).Nonempty →
        (V i ∩ past i (fun j _ => V j) s).Nonempty := by
      have he : V i = F i (fun j _ => V j) := WellFounded.fix_eq _ _ _
      rw [he]
      exact hF _ _
    have fip (s : Finset J) : (⋂ i ∈ s, V i).Nonempty := by
      induction s using Finset.induction_on_max with
      | empty => simp
      | insert i s hi hs =>
        let t := s.subtype (· ∈ Iio i)
        have he : past i (fun j _ => V j) t = ⋂ j ∈ s, V j := by
          ext x
          simp only [past,t,mem_iInter,Finset.mem_subtype]
          exact ⟨fun h j hj => h ⟨j,hi j hj⟩ hj,fun h j hj => h j.val hj⟩
        rw [Finset.set_biInter_insert,← he]
        exact (spec i).2.2 _ (by rw [he]; exact isOpen_biInter_finset fun j _ => (spec j).1)
          (by rwa [he])
    obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty (fun i => closure (V i))
      (fun _ => isClosed_closure) (by
        intro s
        obtain ⟨x,hx⟩ := fip s
        refine ⟨x,mem_univ _,?_⟩
        simp only [mem_iInter] at hx ⊢
        exact fun i hi => subset_closure (hx i hi))
    refine ⟨x,?_⟩
    intro k
    obtain ⟨i,rfl⟩ := e.surjective k
    exact (spec i).2.1 (mem_iInter.mp hx i)

end Flow
end EllisArgument

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_228261.main) := by
  rintro ⟨G,instG,X,instX,instC,instT,instN,instA,hc,ht,hm,x,hx⟩
  have D : EllisArgument.Flow G X := ⟨hc,ht,hm⟩
  let I := {U : Set X // IsOpen U ∧ U.Nonempty}
  obtain ⟨z,hz⟩ := D.all_hits _ I rfl Subtype.val (fun i => i.property.1)
    (fun i => i.property.2)
  have dense : closure (MulAction.orbit G z) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    apply mem_closure_iff.mpr
    intro U ho hy
    obtain ⟨t,ht⟩ := hz ⟨U,ho,y,hy⟩
    exact ⟨_,ht,MulAction.mem_orbit_iff.mpr ⟨t,rfl⟩⟩
  exact hx ((hm z x (by rw [dense]; trivial)).trans dense)
