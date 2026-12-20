import OMAStatements.S_mo_216081
import Mathlib

open Finset

namespace OMA.S_mo_216081

/-- Flat deletion sets are exactly the vertex covers of the conflict relation.
The minimum is attained even for infinite interiors, since cardinals are well ordered. -/
theorem defect_le_iff_cover {A : Type} [PartialOrder A] (I : Set A) (c : Cardinal) :
    defect I ≤ c ↔ ∃ D : Set A, D ⊆ I ∧ Cardinal.mk D ≤ c ∧
      ∀ a ∈ I, ∀ b ∈ I, Conflict I a b → a ∈ D ∨ b ∈ D := by
  classical
  let sizes : Set Cardinal :=
    {k | ∃ D : Set A, D ⊆ I ∧ Flat I (I \ D) ∧ Cardinal.mk D = k}
  have hne : sizes.Nonempty := by
    refine ⟨Cardinal.mk I, I, Set.Subset.rfl, ?_, rfl⟩
    simp [Flat]
  change sInf sizes ≤ c ↔ _
  constructor
  · intro hc
    obtain ⟨D, hD, hflat, he⟩ := csInf_mem hne
    refine ⟨D, hD, he.le.trans hc, ?_⟩
    intro a ha b hb hab
    by_cases haD : a ∈ D
    · exact Or.inl haD
    · exact Or.inr (Classical.byContradiction fun hbD => hflat.2 a ⟨ha, haD⟩ b ⟨hb, hbD⟩ hab)
  · rintro ⟨D, hD, hsize, hcov⟩
    refine le_trans (csInf_le' (s := sizes) (a := Cardinal.mk D) ?_) hsize
    refine ⟨D, hD, ⟨Set.sdiff_subset, ?_⟩, rfl⟩
    rintro a ⟨ha, haD⟩ b ⟨hb, hbD⟩ hab
    exact (hcov a ha b hb hab).elim haD hbD

theorem laws : Laws := by
  intro A _ I
  refine ⟨defect_le_iff_cover I, ?_, ?_⟩
  · constructor
    · intro h a ha b hb hab
      obtain ⟨D, _, hD, hcov⟩ := (defect_le_iff_cover I 0).mp h.le
      have he := Cardinal.mk_set_eq_zero_iff.mp (le_antisymm hD zero_le)
      by_contra hne
      have hit := hcov a ha b hb ⟨hne, a, ha, Or.inl ⟨le_rfl, hab⟩⟩
      simp [he] at hit
    · intro h
      refine le_antisymm ((defect_le_iff_cover I 0).mpr ?_) zero_le
      refine ⟨∅, Set.empty_subset _, by simp, ?_⟩
      rintro a ha b hb ⟨hne, z, hz, hbound⟩
      exfalso
      apply hne
      rcases hbound with ⟨za, zb⟩ | ⟨az, bz⟩
      · exact (h z hz a ha za).symm.trans (h z hz b hb zb)
      · exact (h a ha z hz az).trans (h b hb z hz bz).symm
  · intro J hJ
    apply le_antisymm
    · obtain ⟨D, hD, hd, hcov⟩ := (defect_le_iff_cover I (defect I)).mp le_rfl
      refine (defect_le_iff_cover (I ∪ J) _).mpr
        ⟨D, hD.trans Set.subset_union_left, hd, ?_⟩
      rintro a ha b hb ⟨hne, z, hz, hbound⟩
      have hza : z ≤ a ∨ a ≤ z := hbound.imp And.left And.left
      have hzb : z ≤ b ∨ b ≤ z := hbound.imp And.right And.right
      have hzJ : z ∉ J :=
        fun h => hne ((hJ z h a ha hza).symm.trans (hJ z h b hb hzb))
      have haJ : a ∉ J := fun h => hzJ ((hJ a h z hz hza.symm) ▸ h)
      have hbJ : b ∉ J := fun h => hzJ ((hJ b h z hz hzb.symm) ▸ h)
      exact hcov a (ha.resolve_right haJ) b (hb.resolve_right hbJ)
        ⟨hne, z, hz.resolve_right hzJ, hbound⟩
    · obtain ⟨D, _, hd, hcov⟩ :=
        (defect_le_iff_cover (I ∪ J) (defect (I ∪ J))).mp le_rfl
      have hsize : Cardinal.mk (D ∩ I : Set A) ≤ Cardinal.mk D :=
        Cardinal.mk_le_mk_of_subset Set.inter_subset_left
      refine (defect_le_iff_cover I _).mpr
        ⟨D ∩ I, Set.inter_subset_right, hsize.trans hd, ?_⟩
      rintro a ha b hb ⟨hne, z, hz, hbound⟩
      exact (hcov a (Or.inl ha) b (Or.inl hb) ⟨hne, z, Or.inl hz, hbound⟩).imp
        (fun h => ⟨h, ha⟩) (fun h => ⟨h, hb⟩)

/-- In particular, for finite interiors, adding more isolated points than
there were old points makes the normalized defect strictly less than half. -/
theorem dilution {A : Type} [PartialOrder A] (I J : Set A)
    (hJ : Isolated I J) (hd : Disjoint I J) (hlt : Cardinal.mk I < Cardinal.mk J) :
    2 * defect (I ∪ J) < Cardinal.mk (I ∪ J : Set A) := by
  have h : defect I ≤ Cardinal.mk I :=
    (defect_le_iff_cover I _).mpr
      ⟨I, Set.Subset.rfl, le_rfl, fun _ ha _ _ _ => Or.inl ha⟩
  rw [(laws A I).2.2 J hJ, Cardinal.mk_union_of_disjoint hd, two_mul]
  refine lt_of_le_of_lt (add_le_add h h) ?_
  rcases lt_or_ge (Cardinal.mk I) Cardinal.aleph0 with hfin | hinf
  · exact (Cardinal.add_lt_add_iff_of_left_lt_aleph0 hfin).mpr hlt
  · rw [Cardinal.add_eq_self hinf]
    exact hlt.trans_le le_add_self

/-- For finite interiors one may count the retained points instead of the deleted points. -/
theorem finite_threshold {A : Type} [PartialOrder A] [Fintype A] (I : Set A) (k : ℕ) :
    defect I + (k : Cardinal) ≤ Cardinal.mk I ↔
      ∃ S : Finset A, k ≤ S.card ∧ Flat I (S : Set A) := by
  classical
  let sizes : Set Cardinal :=
    {c | ∃ D : Set A, D ⊆ I ∧ Flat I (I \ D) ∧ Cardinal.mk D = c}
  change sInf sizes + (k : Cardinal) ≤ Cardinal.mk I ↔ _
  constructor
  · intro h
    have hne : sizes.Nonempty := ⟨Cardinal.mk I, I, Set.Subset.rfl, by simp [Flat], rfl⟩
    obtain ⟨D, hD, hf, he⟩ := csInf_mem hne
    rw [← he, ← Cardinal.mk_sdiff_add_mk hD] at h
    simp only [Cardinal.mk_fintype, ← Nat.cast_add, Nat.cast_le] at h
    refine ⟨(I \ D).toFinset, ?_, by simpa using hf⟩
    rw [Set.toFinset_card]
    omega
  · rintro ⟨S, hk, hf⟩
    have hd : sInf sizes ≤ Cardinal.mk (I \ (S : Set A) : Set A) := by
      refine csInf_le' (s := sizes) ⟨_, Set.sdiff_subset, ?_, rfl⟩
      rwa [Set.sdiff_sdiff_cancel_left hf.1]
    have hs : (k : Cardinal) ≤ Cardinal.mk (S : Set A) := by
      simpa only [Finset.coe_sort_coe, Cardinal.mk_fintype, Fintype.card_coe, Nat.cast_le] using hk
    exact (add_le_add hd hs).trans_eq (Cardinal.mk_sdiff_add_mk hf.1)
theorem flat_lattice {L : Type} [Lattice L] [BoundedOrder L] (S : Set L) :
    Flat inside S ↔ S ⊆ inside ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a ⊓ b = ⊥ ∧ a ⊔ b = ⊤ := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro a ha b hb ne
    constructor
    · by_contra hbot
      have htop : a ⊓ b ≠ ⊤ := fun e =>
        (h.1 ha).2 (top_unique (e ▸ (inf_le_left : a ⊓ b ≤ a)))
      exact h.2 a ha b hb ⟨ne, _, ⟨hbot,htop⟩, Or.inl ⟨inf_le_left,inf_le_right⟩⟩
    · by_contra htop
      have hbot : a ⊔ b ≠ ⊥ := fun e =>
        (h.1 ha).1 (bot_unique (e ▸ (le_sup_left : a ≤ a ⊔ b)))
      exact h.2 a ha b hb ⟨ne, _, ⟨hbot,htop⟩, Or.inr ⟨le_sup_left,le_sup_right⟩⟩
  · rintro ⟨sub,h⟩
    refine ⟨sub, ?_⟩
    rintro a ha b hb ⟨ne,z,hz,⟨za,zb⟩ | ⟨az,bz⟩⟩
    · exact hz.1 (bot_unique ((le_inf za zb).trans_eq (h a ha b hb ne).1))
    · exact hz.2 (top_unique ((h a ha b hb ne).2.ge.trans (sup_le az bz)))

theorem height_three {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) : HeightThree (middle G) := by
  have sub {s t : Finset (Point V)} (hs : s.Nonempty) (ht : t ∈ middle G) (h : s ⊆ t) :
      s ∈ middle G :=
    ⟨hs,(card_le_card h).trans ht.2.1,fun x hx y hy => ht.2.2 x (h hx) y (h hy)⟩
  refine ⟨fun h => not_nonempty_empty h.1, ?_, ?_, ?_, ?_⟩
  · intro ht
    have h := ht.2.1
    simp only [card_univ, Point, Fintype.card_prod, Fintype.card_bool] at h
    have := Fintype.card_pos (α := V)
    omega
  · intro x hx y hy
    constructor
    · by_cases h : x ∩ y = ∅
      · exact Or.inl h
      exact Or.inr (sub (nonempty_iff_ne_empty.mpr h) hx inter_subset_left)
    · apply or_iff_not_imp_right.mpr
      intro h
      obtain ⟨z,hz,hxz,hyz⟩ := not_not.mp h
      exact sub (hx.1.mono subset_union_left) hz (union_subset hxz hyz)
  · let i : V := Classical.arbitrary V
    let x : Point V := (true,false,i)
    let y : Point V := (true,true,i)
    refine ⟨{x}, ?_, {x,y}, ?_, ?_⟩
    · refine ⟨singleton_nonempty _, by simp, ?_⟩
      intro a ha b hb ne
      exact (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
    · simp [middle, Link, x, y]
    · exact ssubset_iff_of_subset (by simp : ({x} : Finset _) ⊆ {x,y}) |>.mpr
        ⟨y,by simp,by simp [x,y]⟩
  · intro x hx y hy z hz hxy hyz
    have h₁ := card_pos.mpr hx.1
    have h₂ := card_lt_card hxy
    have h₃ := card_lt_card hyz
    have h₄ := hz.2.1
    omega
section Examples

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Each retained edge uses two vertices. The singletons use one vertex
each and those vertices must be independent. -/
theorem upper (k : ℕ) : HasFlat G (2 * Fintype.card V + k) →
    ∃ s : Finset V, k ≤ s.card ∧ Indep G s := by
  rintro ⟨S, hsize, hS⟩
  by_contra hnone
  have small (s : Finset V) (hs : Indep G s) : s.card < k :=
    lt_of_not_ge fun h => hnone ⟨s, h, hs⟩
  have one (x : Point V) : ({x} : Finset _) ∈ middle G := by
    refine ⟨singleton_nonempty _, by simp, ?_⟩
    intro a ha b hb ne
    exact (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  have dis : (S : Set (Finset (Point V))).PairwiseDisjoint id := by
    intro s hs t ht ne
    apply disjoint_left.mpr
    intro x hx hy
    exact hS.2 s hs t ht ⟨ne, {x}, one x, Or.inl
      ⟨singleton_subset_iff.mpr hx, singleton_subset_iff.mpr hy⟩⟩
  have space := card_le_univ (S.biUnion id)
  rw [card_biUnion dis] at space
  simp only [Point, id_eq, Fintype.card_prod, Fintype.card_bool] at space
  let R := univ.filter fun x : Point V => ({x} : Finset _) ∈ S
  have way (x : Point V) : x ∈ R ↔ ({x} : Finset _) ∈ S := by simp [R]
  have count : R.card = (S.filter fun s => s.card = 1).card := by
    apply card_bij (fun x _ => {x})
    · intro x hx
      exact mem_filter.mpr ⟨(way x).mp hx, card_singleton x⟩
    · exact fun _ _ _ _ he => singleton_injective he
    · intro s hs
      obtain ⟨h, hn⟩ := mem_filter.mp hs
      obtain ⟨x,rfl⟩ := card_eq_one.mp hn
      exact ⟨x,(way x).mpr h,rfl⟩
  have mass : 2 * S.card ≤ (∑ s ∈ S, s.card) + R.card := by
    rw [count, ← Nat.cast_id (S.filter fun s => s.card = 1).card,
      ← sum_boole, ← sum_add_distrib, mul_comm, ← sum_const_nat (s := S) (f := fun _ => 2)
        (fun _ _ => rfl)]
    refine sum_le_sum fun s hs => ?_
    have hp := card_pos.mpr (hS.1 hs).1
    split <;> omega
  have incompatible {x y : Point V} (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y)
      (hadj : Link G x y) : False := by
    have hrev : Link G y x := by
      rcases hadj with h|h|⟨h,g⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h.symm,g.symm⟩)
    have pair : ({x,y} : Finset _) ∈ middle G := by
      refine ⟨by simp, by simp [hne], ?_⟩
      simp only [mem_insert, mem_singleton]
      rintro a (rfl|rfl) b (rfl|rfl) ne
      · exact False.elim (ne rfl)
      · exact hadj
      · exact hrev
      · exact False.elim (ne rfl)
    exact hS.2 {x} ((way x).mp hx) {y} ((way y).mp hy)
      ⟨fun e => hne (singleton_injective e), {x,y}, pair, Or.inr ⟨by simp,by simp⟩⟩
  have few : R.card < 2 * k := by
    by_cases hu : ∃ x ∈ R, x.1 = true
    · obtain ⟨x,hx,hu⟩ := hu
      have sub : R ⊆ {x} := by
        intro y hy
        apply mem_singleton.mpr
        by_contra hn
        exact incompatible hx hy (Ne.symm hn) (Or.inl hu)
      have le := card_le_card sub
      have lt := small {x.2.2} (by simp [Indep])
      simp only [card_singleton] at le lt
      omega
    · let F (b : Bool) (i : V) : Point V := (false,b,i)
      let T (b : Bool) := univ.filter fun i => F b i ∈ R
      have fewT (b : Bool) : (T b).card < k := by
        apply small
        intro x hx y hy hxy
        exact incompatible (mem_filter.mp hx).2 (mem_filter.mp hy).2
          (fun he => hxy.ne (congrArg (fun z : Point V => z.2.2) he))
          (Or.inr (Or.inr ⟨rfl,hxy⟩))
      have sub : R ⊆ (T false).image (F false) ∪ (T true).image (F true) := by
        rintro ⟨b,c,i⟩ hi
        cases b with
        | true => exact False.elim (hu ⟨_,hi,rfl⟩)
        | false =>
          cases c
          · exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)
          · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)
      have hle := (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le card_image_le))
      have h₀ := fewT false
      have h₁ := fewT true
      omega
  have lim : (∑ s ∈ S, s.card) ≤ 2 * (2 * Fintype.card V) := space
  have bound := mass.trans (Nat.add_le_add lim (Nat.le_refl R.card))
  omega

end Examples
section Examples

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)


/-- Each old vertex gives a singleton if selected and otherwise pairs with
its own clique vertex. The two clique vertices left over for each selected
vertex form one extra pair. -/
theorem lower (k : ℕ) : (∃ s : Finset V, k ≤ s.card ∧ Indep G s) →
    HasFlat G (2 * Fintype.card V + k) := by
  rintro ⟨s, hks, hs⟩
  let piece : (Bool × V) ⊕ ↥s → Finset (Point V) :=
    Sum.elim (fun a => if a.2 ∈ s then {(false, a)}
                       else {(false, a), (true, a)})
      (fun x => {(true, false, x.val), (true, true, x.val)})
  let owner (x : Point V) : (Bool × V) ⊕ ↥s :=
    if h : x.2.2 ∈ s then
      if x.1 then Sum.inr ⟨x.2.2,h⟩ else Sum.inl x.2
    else Sum.inl x.2
  have unique : ∀ u, ∀ x ∈ piece u, owner x = u := by
    rintro (⟨b,v⟩ | ⟨v,hv⟩) x hx
    · by_cases hv : v ∈ s
      · simp [piece, hv] at hx
        subst x
        simp [owner, hv]
      · simp [piece, hv] at hx
        rcases hx with rfl | rfl <;> simp [owner, hv]
    · simp [piece] at hx
      rcases hx with rfl | rfl <;> simp [owner, hv]
  have valid : ∀ u, piece u ∈ middle G := by
    rintro (⟨b,v⟩ | ⟨v,hv⟩)
    · by_cases h : v ∈ s
      · cases b <;> simp [piece, h, middle]
      · simp [piece, h, middle, Link]
    · simp [piece, middle, Link]
  have inj : Function.Injective piece := by
    intro u v he
    obtain ⟨x,hx⟩ := (valid u).1
    exact (unique u x hx).symm.trans (unique v x (he ▸ hx))
  have alone (u : (Bool × V) ⊕ ↥s) (hu : (piece u).card ≤ 1) :
      ∃ b : Bool, ∃ x ∈ s, (false,b,x) ∈ piece u := by
    rcases u with ⟨b,v⟩ | ⟨v,hv⟩
    · by_cases h : v ∈ s
      · exact ⟨b,v,h,by simp [piece,h]⟩
      · simp [piece,h] at hu
    · simp [piece] at hu
  refine ⟨Finset.univ.image piece, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj]
    simpa using (Nat.add_le_add_left hks (2 * Fintype.card V))
  · intro a ha
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    exact valid u
  · intro a ha b hb
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
    rintro ⟨hne,z,hz,hl | hu⟩
    · obtain ⟨x,hx⟩ := hz.1
      exact hne (congrArg piece ((unique u x (hl.1 hx)).symm.trans (unique v x (hl.2 hx))))
    · have hd : Disjoint (piece u) (piece v) := by
        refine Finset.disjoint_left.mpr fun x hxu hxv => hne ?_
        exact congrArg piece ((unique u x hxu).symm.trans (unique v x hxv))
      have hz₂ := (Finset.card_le_card (Finset.union_subset hu.1 hu.2)).trans hz.2.1
      rw [Finset.card_union_of_disjoint hd] at hz₂
      have hu₀ := Finset.card_pos.mpr (valid u).1
      have hv₀ := Finset.card_pos.mpr (valid v).1
      obtain ⟨b,x,hx,hxu⟩ := alone u (by omega)
      obtain ⟨c,y,hy,hyv⟩ := alone v (by omega)
      have hne' : (false,b,x) ≠ (false,c,y) := fun he =>
        (Finset.disjoint_left.mp hd hxu) (he.symm ▸ hyv)
      have hlink := hz.2.2 _ (hu.1 hxu) _ (hu.2 hyv) hne'
      simp only [Link, Bool.false_eq_true, false_or] at hlink
      exact hs x hx y hy hlink.2

end Examples
end OMA.S_mo_216081

open OMA.S_mo_216081

theorem OMA.solution : type_of% @OMA.S_mo_216081.main := by
  refine ⟨laws, fun _ _ _ S => flat_lattice S, fun _ _ I J => dilution I J, ?_⟩
  intro V _ _ _ G
  refine ⟨height_three G, ?_⟩
  intro k
  rw [finite_threshold]
  exact ⟨lower G k, upper G k⟩
