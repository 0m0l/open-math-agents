import OMAReductions.R_mo_206188_R2_H2_R1_H2_R1
open Subgroup
open scoped Pointwise

/-!
## Maximal supplements to a nonsimple nonabelian chief factor

Work in the original group, adjoining factors to the intersection of the
supplement with the upper group of the section. We count successive indices
without choosing any isomorphism with an external direct product.
-/

namespace ChiefSection
variable {G : Type} [Group G] {A B D M T U V : Subgroup G}

lemma fixed_iff {g : G} : g ∈ normalizer T ↔ MulAut.conj g • T = T :=
  mem_normalizer_iff_map_conj_eq

lemma fixesInf (h : A ≤ normalizer T) (h' : A ≤ normalizer U) :
    A ≤ normalizer (↑(T ⊓ U) : Set G) := by
  intro g hg
  rw [fixed_iff, Subgroup.smul_inf, fixed_iff.mp (h hg), fixed_iff.mp (h' hg)]

lemma fixesSup (h : A ≤ normalizer T) (h' : A ≤ normalizer U) :
    A ≤ normalizer (↑(T ⊔ U) : Set G) :=
  (le_inf h h').trans (normalizer_inf_normalizer_le_normalizer_sup T U)

lemma idx_right (h : U ≤ normalizer T) : T.relIndex (U ⊔ T) = T.relIndex U := by
  let := normal_subgroupOf_sup_of_le_normalizer h
  rw [← relIndex_subgroupOf (H := T) (le_refl (U ⊔ T)),
      subgroupOf_sup le_sup_left le_sup_right, relIndex_sup_right,
      relIndex_subgroupOf le_sup_left]

variable [Finite G]

lemma idx_join (h : U ≤ normalizer T) : U.relIndex (U ⊔ T) = U.relIndex T := by
  have pos : T.relIndex U ≠ 0 := index_ne_zero_of_finite (H := T.subgroupOf U)
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero pos)
  calc
    _ = (T ⊓ U).relIndex (U ⊔ T) := by
      rw [← relIndex_mul_relIndex _ _ _ inf_le_right le_sup_left, inf_relIndex_right]
    _ = _ := by
      rw [← relIndex_mul_relIndex _ _ _ inf_le_left le_sup_right, inf_relIndex_left,
        idx_right h, mul_comm]

omit [Finite G] in
lemma suppl (m : IsCoatom M) (h : ¬ A ≤ M) : M ⊔ A = ⊤ :=
  m.lt_iff.mp (lt_of_le_of_ne le_sup_left fun e => h (e.symm ▸ le_sup_right))

lemma idx_suppl [A.Normal] (m : IsCoatom M) (h : ¬ A ≤ M) :
    (M ⊓ A).relIndex A = M.index := by
  rw [inf_relIndex_right, ← idx_join (T := A) (U := M) le_normalizer_of_normal,
    suppl m h, relIndex_top_right]

/-- A proper overgroup in A of the intersection, invariant under M,
would itself supplement M with the same intersection. -/
lemma no_middle [A.Normal] (m : IsCoatom M) (h : ¬ A ≤ M)
    (lo : M ⊓ A ≤ V) (hi : V < A) (n : M ≤ normalizer V) : V ≤ M := by
  by_contra bad
  have iv : (M ⊓ A).relIndex V = M.index := by
    have e : M ⊓ A = M ⊓ V := le_antisymm (le_inf inf_le_left lo)
      (inf_le_inf_left _ hi.le)
    rw [e, inf_relIndex_right, ← idx_join n, suppl m bad, relIndex_top_right]
  have q := relIndex_mul_relIndex _ _ _ lo hi.le
  rw [iv, idx_suppl m h] at q
  exact hi.not_ge (relIndex_eq_one.mp
    (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := M))) (q.trans (mul_one _).symm)))

end ChiefSection

namespace ChiefSection
variable {G : Type} [Group G] {A B D M T U V : Subgroup G} {F S : Finset (Subgroup G)}

def AtomOver (B A T : Subgroup G) : Prop :=
  B < T ∧ T ≤ A ∧ A ≤ normalizer T ∧
  ∀ L : Subgroup G, B < L → L ≤ T → A ≤ normalizer L → T ≤ L

lemma conjStable [A.Normal] (g : G) (h : A ≤ normalizer T) :
    A ≤ normalizer (↑(MulAut.conj g • T) : Set G) := by
  intro a ha
  have ha' := (inferInstance : A.Normal).conj_mem a ha g⁻¹
  rw [inv_inv] at ha'
  have e := fixed_iff.mp (h ha')
  rw [fixed_iff, ← mul_smul, ← map_mul, show a * g = g * (g⁻¹ * a * g) by group,
    map_mul, mul_smul, e]

lemma AtomOver.conj [A.Normal] [B.Normal] (h : AtomOver B A T) (g : G) :
    AtomOver B A (MulAut.conj g • T) := by
  have left : ∀ L : Subgroup G, B < L → B < MulAut.conj g • L := by
    intro L hL
    rw [lt_iff_le_not_ge, subset_pointwise_smul_iff, ← map_inv,
      Normal.conj_smul_eq_self, pointwise_smul_subset_iff, ← map_inv,
      Normal.conj_smul_eq_self]
    exact ⟨hL.le, hL.not_ge⟩
  refine ⟨left T h.1, ?_, conjStable g h.2.2.1, ?_⟩
  · rw [pointwise_smul_subset_iff, ← map_inv, Normal.conj_smul_eq_self]
    exact h.2.1
  intro L l u n
  rw [pointwise_smul_subset_iff, ← map_inv]
  apply h.2.2.2
  · rw [lt_iff_le_not_ge, subset_pointwise_smul_iff,
      ← map_inv, Normal.conj_smul_eq_self, pointwise_smul_subset_iff, ← map_inv,
      Normal.conj_smul_eq_self]
    exact ⟨l.le, l.not_ge⟩
  · rw [map_inv, ← subset_pointwise_smul_iff]
    exact u
  · exact conjStable _ n

lemma AtomOver.meet (h : AtomOver B A T) (j : AtomOver B A U) (hne : T ≠ U) :
    T ⊓ U ≤ B := by
  by_contra h'
  have l := lt_of_le_not_ge (le_inf h.1.le j.1.le) h'
  have n := fixesInf h.2.2.1 j.2.2.1
  exact hne (le_antisymm ((h.2.2.2 _ l inf_le_left n).trans inf_le_right)
    ((j.2.2.2 _ l inf_le_right n).trans inf_le_left))

lemma AtomOver.commute (h : AtomOver B A T) (j : AtomOver B A U) (hne : T ≠ U) :
    ⁅T, U⁆ ≤ B := by
  apply le_trans _ (h.meet j hne)
  exact le_inf (le_normalizer_iff_commutator_le_left.mp (j.2.1.trans h.2.2.1))
    (le_normalizer_iff_commutator_le_right.mp (h.2.1.trans j.2.2.1))

def spanF (S : Finset (Subgroup G)) : Subgroup G := S.sup id

lemma inSpan (h : T ∈ S) : T ≤ spanF S := Finset.le_sup (f := id) h

lemma span_le (h : ∀ T ∈ S, T ≤ U) : spanF S ≤ U := Finset.sup_le h

lemma span_mono (h : S ⊆ F) : spanF S ≤ spanF F :=
  span_le fun _ h' => inSpan (h h')

lemma moveSpan (g : G) (h : ∀ T ∈ S, MulAut.conj g • T ≤ U) :
    MulAut.conj g • spanF S ≤ U := by
  rw [pointwise_smul_subset_iff]
  exact span_le fun T hT => pointwise_smul_subset_iff.mp (h T hT)

lemma fixesSpan (h : ∀ T ∈ S, A ≤ normalizer T) :
    A ≤ normalizer (↑(spanF S) : Set G) := by
  have incl (a : G) (ha : a ∈ A) : MulAut.conj a • spanF S ≤ spanF S :=
    moveSpan a fun T hT => (fixed_iff.mp (h T hT ha)).trans_le (inSpan hT)
  intro a ha
  rw [fixed_iff]
  refine le_antisymm (incl _ ha) ?_
  rw [subset_pointwise_smul_iff, ← map_inv]
  exact incl _ (A.inv_mem ha)

structure Family (B A : Subgroup G) (F : Finset (Subgroup G)) : Prop where
  atom : ∀ T ∈ F, AtomOver B A T
  closed : ∀ g : G, ∀ T ∈ F, MulAut.conj g • T ∈ F
  trans : ∀ T ∈ F, ∀ U ∈ F, ∃ g : G, MulAut.conj g • T = U
  full : spanF F = A

lemma family_exists [Finite G] [B.Normal] [A.Normal]
    (chief : ∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N = B ∨ N = A)
    (bl : B < D) (da : D < A) (nd : A ≤ normalizer D) :
    ∃ F : Finset (Subgroup G), Family B A F ∧ 2 ≤ F.card := by
  classical
  let C := {T : Subgroup G | B < T ∧ T ≤ D ∧ A ≤ normalizer T}
  obtain ⟨T, ht⟩ := (Set.toFinite C).exists_minimal ⟨D, bl, le_rfl, nd⟩
  obtain ⟨bt, td, nt⟩ := ht.prop
  have atT : AtomOver B A T := ⟨bt, td.trans da.le, nt,
    fun _ l u n => ht.le_of_le ⟨l, u.trans td, n⟩ u⟩
  let := Fintype.ofFinite G
  let F := (Set.range fun g : G => MulAut.conj g • T).toFinset
  have mem (U : Subgroup G) : U ∈ F ↔ ∃ g : G, MulAut.conj g • T = U :=
    Set.mem_toFinset
  have tF : T ∈ F := (mem T).mpr ⟨1, by rw [map_one, one_smul]⟩
  have atom (U) (hu : U ∈ F) : AtomOver B A U := by
    obtain ⟨g, rfl⟩ := (mem _).mp hu
    exact atT.conj g
  have closed (g : G) (U) (hu : U ∈ F) : MulAut.conj g • U ∈ F := by
    obtain ⟨k, rfl⟩ := (mem _).mp hu
    exact (mem _).mpr ⟨g*k, by rw [map_mul, mul_smul]⟩
  have incl (g : G) : MulAut.conj g • spanF F ≤ spanF F :=
    moveSpan g fun U hu => inSpan (closed g U hu)
  have nn : (spanF F).Normal := by
    apply Normal.of_conjugate_fixed
    intro g
    refine le_antisymm (incl _) ?_
    rw [subset_pointwise_smul_iff, ← map_inv]
    exact incl _
  have full : spanF F = A :=
    (chief _ nn (bt.le.trans (inSpan tF)) (span_le fun U hu => (atom U hu).2.1)).resolve_left
      (fun e => bt.not_ge ((inSpan tF).trans e.le))
  refine ⟨F, ⟨atom, closed, ?_, full⟩, ?_⟩
  · intro U hu V hv
    obtain ⟨g, rfl⟩ := (mem _).mp hu
    obtain ⟨k, rfl⟩ := (mem _).mp hv
    exact ⟨k*g⁻¹, by rw [← mul_smul, ← map_mul, inv_mul_cancel_right]⟩
  · by_contra! h
    have e := Finset.card_le_one.mp (show F.card ≤ 1 by omega)
    exact da.not_ge (full.ge.trans (span_le fun U hu => (e U hu T tF).trans_le td))

end ChiefSection

namespace ChiefSection
variable {G : Type} [Group G] {A B D M T U V : Subgroup G} {F S : Finset (Subgroup G)}

lemma five_of_noncommuting [Finite G] (x y : G) (ne : x*y ≠ y*x) :
    5 ≤ Nat.card G := by
  have hx : x ≠ 1 := by rintro rfl; simp at ne
  have hy : y ≠ 1 := by rintro rfl; simp at ne
  have hxy : x ≠ y := by rintro rfl; exact ne rfl
  have h1 : x*y ≠ 1 := fun e => ne (e.trans (mul_eq_one_comm.mp e).symm)
  have h2 : y*x ≠ 1 := mt mul_eq_one_comm.mp h1
  have h := Set.ncard_le_card ({x*y, y*x, x, y, (1:G)} : Set G)
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_singleton] at h
  · exact h
  all_goals simp [hx, hy, hxy, ne, h1, h2]

lemma five_factor [Finite G] [B.Normal] (bad : ¬ ⁅T,T⁆ ≤ B) :
    5 ≤ B.relIndex T := by
  let f := QuotientGroup.mk' B
  have ker : f.ker = B := QuotientGroup.ker_mk' _
  have bad' : ¬ ⁅T.map f,T.map f⁆ = ⊥ := by
    rw [← map_commutator, Subgroup.map_eq_bot_iff, ker]
    exact bad
  rw [← ker, relIndex_ker]
  rw [eq_bot_iff, commutator_le] at bad'
  push Not at bad'
  obtain ⟨x, hx, y, hy, ne⟩ := bad'
  rw [mem_bot, commutatorElement_eq_one_iff_mul_comm] at ne
  exact five_of_noncommuting (G := T.map f) ⟨x,hx⟩ ⟨y,hy⟩ fun h => ne (congrArg Subtype.val h)

lemma Family.factor_size [B.Normal] (fam : Family B A F) (ht : T ∈ F) (hu : U ∈ F) :
    B.relIndex T = B.relIndex U := by
  obtain ⟨g, e⟩ := fam.trans _ ht _ hu
  rw [← e, ← relIndex_pointwise_smul (MulAut.conj g) B T, Normal.conj_smul_eq_self]

lemma Family.large [Finite G] [B.Normal] (fam : Family B A F) (ht : T ∈ F)
    (bad : ¬ ⁅A,A⁆ ≤ B) : 5 ≤ B.relIndex T := by
  by_contra small
  have c (U) (hu : U ∈ F) (V) (hv : V ∈ F) : ⁅U,V⁆ ≤ B := by
    by_cases e : U = V
    · subst V
      exact of_not_not fun h => small ((fam.factor_size hu ht) ▸ five_factor h)
    exact (fam.atom U hu).commute (fam.atom V hv) e
  let f := QuotientGroup.mk' B
  have commute (U V : Subgroup G) :
      ⁅U,V⁆ ≤ B ↔ U.map f ≤ centralizer (V.map f) := by
    rw [← commutator_eq_bot_iff_le_centralizer, ← map_commutator, Subgroup.map_eq_bot_iff,
      show f.ker = B from QuotientGroup.ker_mk' _]
  have span (L : Subgroup (G ⧸ B)) (h : ∀ U ∈ F, U.map f ≤ L) : A.map f ≤ L := by
    rw [← fam.full, map_le_iff_le_comap]
    exact span_le fun U hu => map_le_iff_le_comap.mp (h U hu)
  apply bad
  rw [commute]
  refine span _ fun U hu => le_centralizer_iff.mpr (span _ ?_)
  exact fun V hv => (commute V U).mp (c V hv U hu)

end ChiefSection

namespace ChiefSection
variable {G : Type} [Group G] {A B D M T U V : Subgroup G} {F S : Finset (Subgroup G)}

variable {K : Subgroup G}

noncomputable def rest (F : Finset (Subgroup G)) (T : Subgroup G) : Finset (Subgroup G) := by
  classical
  exact F.erase T

lemma mem_rest : U ∈ rest F T ↔ U ≠ T ∧ U ∈ F := by
  classical
  exact Finset.mem_erase

lemma rest_sub : rest F T ⊆ F := fun _ h => (mem_rest.mp h).2

lemma Family.upper (fam : Family B A F) (s : S ⊆ F) : spanF S ≤ A :=
  (span_mono s).trans fam.full.le

lemma Family.normal (fam : Family B A F) (s : S ⊆ F) :
    A ≤ normalizer (↑(spanF S) : Set G) :=
  fixesSpan fun U hu => (fam.atom U (s hu)).2.2.1

lemma Family.transM [A.Normal] (fam : Family B A F) (m : IsCoatom M)
    (h : ¬ A ≤ M) (ht : T ∈ F) (hu : U ∈ F) :
    ∃ g ∈ M, MulAut.conj g • T = U := by
  obtain ⟨g, e⟩ := fam.trans _ ht _ hu
  have hg : g ∈ M ⊔ A := (suppl m h).symm ▸ mem_top g
  obtain ⟨r, hr, a, ha, rfl⟩ := mem_sup_of_normal_right.mp hg
  rw [map_mul, mul_smul, fixed_iff.mp ((fam.atom T ht).2.2.1 ha)] at e
  exact ⟨r,hr,e⟩

lemma Family.same_index [A.Normal] (fam : Family B A F) (m : IsCoatom M)
    (h : ¬ A ≤ M) (ht : T ∈ F) (hu : U ∈ F) :
    (M ⊓ A).relIndex T = (M ⊓ A).relIndex U := by
  obtain ⟨g, hg, e⟩ := fam.transM m h ht hu
  rw [← e, ← relIndex_pointwise_smul (MulAut.conj g) (M ⊓ A) T, Subgroup.smul_inf,
    conj_smul_eq_self_of_mem hg, Normal.conj_smul_eq_self]

/-- Intersection in A of the inverse images of all projections of K. -/
noncomputable def hull (K : Subgroup G) (F : Finset (Subgroup G)) : Subgroup G :=
  ⨅ T ∈ F, K ⊔ spanF (rest F T)

lemma hull_le (ht : T ∈ F) : hull K F ≤ K ⊔ spanF (rest F T) :=
  iInf₂_le T ht

lemma le_hull : K ≤ hull K F := le_iInf₂ fun _ _ => le_sup_left

lemma Family.hull_fixed (fam : Family B A F) (nk : M ≤ normalizer K) :
    M ≤ normalizer (↑(hull K F) : Set G) := by
  have incl (g : G) (hg : g ∈ M) : MulAut.conj g • hull K F ≤ hull K F := by
    refine le_iInf₂ fun T ht => ?_
    have h := hull_le (K := K) (fam.closed g⁻¹ T ht)
    refine (pointwise_smul_le_pointwise_smul_iff.mpr h).trans ?_
    rw [Subgroup.smul_sup, fixed_iff.mp (nk hg)]
    refine sup_le_sup_left (moveSpan g ?_) _
    intro U hu
    obtain ⟨ne, mem⟩ := mem_rest.mp hu
    apply inSpan
    refine mem_rest.mpr ⟨fun e => ne ?_, fam.closed g _ mem⟩
    rw [← e, map_inv, inv_smul_smul]
  intro g hg
  rw [fixed_iff]
  refine le_antisymm (incl g hg) ?_
  rw [subset_pointwise_smul_iff, ← map_inv]
  exact incl _ (M.inv_mem hg)

/-- If even one projection is proper then the hull is just K. Hence
adjoining any set of other factors leaves the intersection with T unchanged. -/
lemma Family.proper [Finite G] [A.Normal] (fam : Family B A F) (m : IsCoatom M)
    (h : ¬ A ≤ M) (hu : U ∈ F) (small : M ⊓ A ⊔ spanF (rest F U) ≠ A)
    (ht : T ∈ F) (s : S ⊆ F) (miss : T ∉ S) :
    (M ⊓ A ⊔ spanF S) ⊓ T = (M ⊓ A) ⊓ T := by
  let K := M ⊓ A
  have p : K ⊔ spanF (rest F U) < A :=
    lt_of_le_of_ne (sup_le inf_le_right (fam.upper rest_sub)) small
  have n : M ≤ normalizer K := fixesInf le_normalizer le_normalizer_of_normal
  have hv : hull K F ≤ M := no_middle m h le_hull ((hull_le hu).trans_lt p) (fam.hull_fixed n)
  have st : S ⊆ rest F T := fun X hx => mem_rest.mpr
    ⟨fun e => miss (e ▸ hx), s hx⟩
  have inc : (K ⊔ spanF S) ⊓ T ≤ hull K F := by
    refine le_iInf₂ fun X hx => ?_
    by_cases e : T = X
    · subst X
      exact inf_le_left.trans (sup_le_sup_left (span_mono st) _)
    · exact inf_le_right.trans ((inSpan (mem_rest.mpr ⟨e, ht⟩)).trans le_sup_right)
  exact le_antisymm (le_inf (le_inf (inc.trans hv)
    (inf_le_right.trans (fam.atom _ ht).2.1)) inf_le_right) (inf_le_inf_right _ le_sup_left)

end ChiefSection

namespace ChiefSection
variable {G : Type} [Group G] {A B D M T U V : Subgroup G} {F S : Finset (Subgroup G)}

variable {K : Subgroup G}

/-- When all projections are onto, K and all the factors other than T
normalize the new intersection with T. Thus the intersection is an
A-normal subgroup between B and T. -/
lemma Family.onto (fam : Family B A F) (bk : B ≤ K) (ka : K ≤ A)
    (all : ∀ T ∈ F, K ⊔ spanF (rest F T) = A)
    (ht : T ∈ F) (s : S ⊆ F) :
    (K ⊔ spanF S).relIndex T = B.relIndex T ∨ (K ⊔ spanF S).relIndex T = 1 := by
  let L := (K ⊔ spanF S) ⊓ T
  have bt := fam.atom _ ht
  have bl : B ≤ L := le_inf (bk.trans le_sup_left) bt.1.le
  have lt : L ≤ T := inf_le_right
  have nl : A ≤ normalizer L := by
    rw [← all T ht]
    apply sup_le
    · exact fixesInf (fixesSup le_normalizer (ka.trans (fam.normal s)))
        (ka.trans bt.2.2.1)
    apply span_le
    intro U hu
    obtain ⟨ne, mem⟩ := mem_rest.mp hu
    rw [le_normalizer_iff_commutator_le_right]
    exact (commutator_mono le_rfl lt).trans (((fam.atom _ mem).commute bt ne).trans bl)
  rcases bl.eq_or_lt with e|e
  · left
    calc
      _ = L.relIndex T := (inf_relIndex_right _ _).symm
      _ = _ := congrArg (fun X : Subgroup G => X.relIndex T) e.symm
  · exact Or.inr (relIndex_eq_one.mpr ((bt.2.2.2 L e lt nl).trans inf_le_left))

/-- Adjoin factors in arbitrary order. A compulsory increment gives
the full exponent, an optional one gives a power with unknown exponent. -/
lemma Family.count [Finite G] (fam : Family B A F) (ka : K ≤ A)
    (d : ℕ) (strict : Prop)
    (step : ∀ T ∈ F, ∀ S ⊆ F, T ∉ S →
      (K ⊔ spanF S).relIndex T = d ∨ (¬ strict ∧ (K ⊔ spanF S).relIndex T = 1)) :
    ∃ j : ℕ, (strict → j = F.card) ∧ K.relIndex A = d^j := by
  classical
  have aux (S : Finset (Subgroup G)) (s : S ⊆ F) :
      ∃ j : ℕ, (strict → j = S.card) ∧ K.relIndex (K ⊔ spanF S) = d^j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, fun _ => rfl, by simp [spanF]⟩
    | @insert T S miss ih =>
      have ht := s (Finset.mem_insert_self T S)
      have sub := (Finset.subset_insert T S).trans s
      obtain ⟨j, hj, hj'⟩ := ih sub
      have n := (sup_le ka (fam.upper sub)).trans (fam.atom _ ht).2.2.1
      have add : K ⊔ spanF (insert T S) = (K ⊔ spanF S) ⊔ T := by
        simp only [spanF, Finset.sup_insert, id_eq, sup_assoc, sup_comm T]
      rw [add, ← relIndex_mul_relIndex K (K ⊔ spanF S) _ le_sup_left le_sup_left,
        idx_join n, hj', Finset.card_insert_of_notMem miss]
      rcases step T ht S sub miss with e|⟨ns,e⟩
      · exact ⟨j+1, fun h => by rw [hj h], by rw [e, pow_succ]⟩
      · exact ⟨j, fun h => (ns h).elim, by rw [e, mul_one]⟩
  simpa only [fam.full, sup_of_le_right ka] using aux F (Finset.Subset.refl _)

lemma Family.result [Finite G] [A.Normal] [B.Normal] (fam : Family B A F)
    (ht : T ∈ F) (m : IsCoatom M) (bm : B ≤ M) (h : ¬ A ≤ M) :
    (∃ d : ℕ, 2 ≤ d ∧ M.index = d^F.card) ∨
    (∃ j : ℕ, 1 ≤ j ∧ M.index = (B.relIndex T)^j) := by
  have ne : M.index ≠ 1 := mt index_eq_one.mp m.1
  by_cases all : ∀ U ∈ F, M ⊓ A ⊔ spanF (rest F U) = A
  · right
    have bk : B ≤ M ⊓ A := le_inf bm ((fam.atom _ ht).1.le.trans (fam.atom _ ht).2.1)
    have step : ∀ U ∈ F, ∀ S ⊆ F, U ∉ S →
        (M ⊓ A ⊔ spanF S).relIndex U = B.relIndex T ∨
          (¬ False ∧ (M ⊓ A ⊔ spanF S).relIndex U = 1) := by
      intro U hu S s _
      rw [fam.factor_size ht hu]
      exact (fam.onto bk inf_le_right all hu s).imp_right fun e => ⟨not_false,e⟩
    obtain ⟨j, _, e⟩ := fam.count inf_le_right _ False step
    rw [idx_suppl m h] at e
    refine ⟨j, Nat.pos_of_ne_zero ?_, e⟩
    rintro rfl
    exact ne (e.trans (pow_zero _))
  · left
    push Not at all
    obtain ⟨V,hv,bad⟩ := all
    let d := (M ⊓ A).relIndex T
    have step : ∀ U ∈ F, ∀ S ⊆ F, U ∉ S →
        (M ⊓ A ⊔ spanF S).relIndex U = d ∨
          (¬ True ∧ (M ⊓ A ⊔ spanF S).relIndex U = 1) := by
      intro U hu S s miss
      left
      rw [← inf_relIndex_right, fam.proper m h hv bad hu s miss, inf_relIndex_right]
      exact fam.same_index m h hu ht
    obtain ⟨j, hj, e⟩ := fam.count inf_le_right d True step
    rw [hj trivial, idx_suppl m h] at e
    have nz : d ≠ 0 := index_ne_zero_of_finite (H := (M ⊓ A).subgroupOf T)
    exact ⟨d, Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨nz,
      fun eq => ne (by rw [e, eq, one_pow])⟩, e⟩

end ChiefSection

open ChiefSection

theorem OMA.solution : OMA.R_mo_206188_R2_H2_R1_H2_R1.H1 := by
  intro G _ _ B A bn an _ chief bad witness
  obtain ⟨D, bl, da, stable⟩ := witness
  have nd : A ≤ normalizer D := by
    intro x hx
    rw [mem_normalizer_iff]
    intro y
    refine ⟨stable x hx y, fun h => ?_⟩
    have e := stable x⁻¹ (A.inv_mem hx) _ h
    simpa [mul_assoc] using e
  obtain ⟨F, fam, big⟩ := family_exists chief bl da nd
  obtain ⟨T, ht⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have noncomm : ¬ ⁅A,A⁆ ≤ B := fun h => bad (commutator_le.mp h)
  exact ⟨F.card, B.relIndex T, big, fam.large ht noncomm,
    fun _ m bm h => fam.result ht m bm h⟩
