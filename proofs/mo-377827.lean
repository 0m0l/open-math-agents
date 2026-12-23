import OMAStatements.S_mo_377827
import Mathlib

/-!
# Localizing every complete subforcing by fusion
Source: https://mathoverflow.net/questions/377827/preserving-supercompactness-in-intermediate-forcing-extensions
Credit: @Cameron-Lyons

Let V be Laver prepared at κ. The result supplies conditions
on the Boolean completion of the forcing that ensure every
regular suborder preserves supercompactness. In fact on a dense
set of cones each subforcing is equivalent to a coordinate
subforcing. Indestructibility under <κ-directed closed forcings
therefore applies on each such cone. A stronger condition forcing
failure would contradict this. The Boolean algebra argument works
even without large cardinals.

First minimize the number of coordinates sufficient to read a
given complete subalgebra C below some nonzero condition. Below
this condition, each surviving coordinate is indispensable on
every further restriction. On a front at stage i, fix two cells
with opposite i-th bits of a surviving coordinate j. Some value
in C, read on the surviving coordinates, needs j on the first
cell. The pair test gives a pure refinement on which this value
distinguishes those two cells. Directed closure handles all pairs
on the small front. Complete Boolean operations now recover the
bit from C. Fusion recovers all the bits under a single condition
q. The two algebras have equal traces on q. Projecting to their
respective least covers of q gives isomorphic cones.

Concrete example: a finite product of generalized κ-Sacks forcings
at a strongly inaccessible κ. Use pruned, downward and <κ-limit
closed perfect trees in 2^{<κ} with a club of splitting heights
on each branch, ordered by inclusion. A directed family of size
less than κ has its intersection as a lower bound. Through any
common node one builds a common branch: at a successor at least
one of the two children is common by finite directedness. Use
closure at limits. Along any common branch intersect the fewer
than κ clubs of splitting heights.

In the Boolean completion take P to be the product boxes, A(X)
the complete coordinate algebra and b(j,i) the bit of the j-th
generic branch at i. These bits completely generate A(X):
membership of the generic branch in a tree is the conjunction
of exclusion of the basic cylinders missing that tree. This gives
the tree's Boolean value since one can densely refine to lie
inside the tree or on a node outside it. Boxes below any nonzero
coordinate value are dense and <κ-directed closed.

At stage i take the front of tuples of immediate successors of
splitting nodes of rank i in each tree, numbering from zero.
These decide bit i and have size less than κ by inaccessibility.
A pure refinement keeps all these tips, hence all splitting nodes
through that rank. Intersections of small directed families of
pure refinements still keep every tip. For fusion, play the
given refinement rule, taking intersections at limits. In the
final intersection the first i+1 splitting levels stabilize for
each i < κ. Through any node one can build a branch as before,
and its stabilized splitting levels form a continuous unbounded
sequence. Thus the intersection is a condition.

For the pair test take x on coordinates X not readable without
j on the first restricted box. Below that box there are two
subboxes deciding x oppositely with identical restrictions off j.
Indeed first work in the X-subproduct. If opposite decisions
always had incompatible projections off j, the join of projections
of positive decisions would read x there. Otherwise take a common
refinement off j, leaving the remaining coordinates outside X
unchanged. Pass these refinements to the second box wherever
the two front tips agree. The j-tips are different. Refine the
second box to decide x, pass the shared refinements back, then
choose the opposite decision in the first box. In each tree
splice the chosen subtrees under their respective tips, leaving
the unused tips intact. This preserves the front and gives the
required pure refinement. All splices retain the splitting
levels through rank i and a closed unbounded tail on each branch.

This verification of the example and the application of Laver
indestructibility are in prose. Lean proves the general Boolean
criterion, including the local isomorphism and transfer of the
directed closure property.
-/

namespace OMA.S_mo_377827

open Set Function Cardinal
open scoped Classical

noncomputable section

/-! ## Least covers in complete subalgebras -/

section

variable {K J B : Type} [CompleteBooleanAlgebra B]

def proj (C : Set B) (x : B) : B := sInf {c ∈ C | x ≤ c}

lemma proj_mem {C : Set B} (hC : completeSub C) (x : B) : proj C x ∈ C :=
  hC.2.2 _ (fun _ hc => hc.1)

lemma le_proj (C : Set B) (x : B) : x ≤ proj C x := le_sInf fun _ hc => hc.2

lemma proj_le {C : Set B} {x y : B} (hy : y ∈ C) (h : x ≤ y) : proj C x ≤ y :=
  sInf_le (show y ∈ {c ∈ C | x ≤ c} from ⟨hy,h⟩)

lemma proj_mon {C : Set B} (hC : completeSub C) {x y : B} (h : x ≤ y) :
    proj C x ≤ proj C y := proj_le (proj_mem hC _) (h.trans (le_proj _ _))

lemma proj_ne {C : Set B} {x : B} (hx : x ≠ ⊥) : proj C x ≠ ⊥ :=
  fun h => hx (bot_unique ((le_proj _ _).trans h.le))

lemma cut_down {a p x y : B} (ha : a ≤ p) (he : p ⊓ x = p ⊓ y) :
    a ⊓ x = a ⊓ y := by
  rw [← inf_eq_left.mpr ha, inf_assoc, he, ← inf_assoc, inf_eq_left.mpr ha]

lemma read_down {C : Set B} {a p x : B} (h : a ≤ p) (hx : reads C p x) :
    reads C a x := by
  obtain ⟨y,hy,e⟩ := hx
  exact ⟨y,hy,cut_down h e⟩

lemma cut_compl (p x : B) : p ⊓ (p ⊓ x)ᶜ = p ⊓ xᶜ := by
  simp [compl_inf, inf_sup_left]

lemma read_compl {C : Set B} (hC : completeSub C) {p x : B} (h : reads C p x) :
    reads C p xᶜ := by
  obtain ⟨y,hy,e⟩ := h
  refine ⟨yᶜ,hC.1 _ hy, ?_⟩
  rw [← cut_compl p x, e, cut_compl]

lemma cut_proj {C : Set B} {p x : B} (h : reads C p x) :
    p ⊓ proj C (p ⊓ x) = p ⊓ x := by
  obtain ⟨y,hy,he⟩ := h
  rw [he]
  exact le_antisymm (inf_le_inf_left _ (proj_le hy inf_le_right))
    (le_inf inf_le_left (le_proj _ _))

end

/-! ## The algebra of locally recoverable values -/

section

variable {K J B : Type} [CompleteBooleanAlgebra B]

lemma read_join {C : Set B} (hC : completeSub C) {p : B} {s : Set B}
    (h : ∀ x ∈ s, reads C p x) : reads C p (sSup s) := by
  let f (x : B) := proj C (p ⊓ x)
  have hi : f '' s ⊆ C := by
    rintro _ ⟨x,hx,rfl⟩
    exact proj_mem hC _
  refine ⟨sSup (f '' s), hC.2.1 _ hi, ?_⟩
  apply le_antisymm
  · rw [inf_sSup_eq]
    refine iSup₂_le fun x hx => ?_
    rw [← cut_proj (h x hx)]
    exact inf_le_inf_left _ (le_sSup (mem_image_of_mem f hx))
  · rw [inf_sSup_eq]
    refine iSup₂_le fun y hy => ?_
    obtain ⟨x,hx,rfl⟩ := hy
    unfold f
    rw [cut_proj (h x hx)]
    exact inf_le_inf_left _ (le_sSup hx)

theorem trace_complete {C : Set B} (hC : completeSub C) (p : B) :
    completeSub {x | reads C p x} := by
  refine ⟨fun _ h => read_compl hC h, fun _ h => read_join hC (fun _ hx => h hx), ?_⟩
  intro s hs
  change reads C p (sInf s)
  rw [← compl_compl (sInf s), compl_sInf']
  apply read_compl hC
  refine read_join hC ?_
  rintro _ ⟨x,hx,rfl⟩
  exact read_compl hC (hs hx)

lemma covered {s : Set B} {a b : B} (ha : a ≤ sSup s)
    (h : ∀ u ∈ s, a ⊓ u ≤ b) : a ≤ b := by
  rw [← inf_eq_left.mpr ha, inf_sSup_eq]
  exact iSup₂_le h

end

/-! ## Recovering a bit from pairwise separation -/

section

variable {K J B : Type} [CompleteBooleanAlgebra B]

lemma negate_le {x y : B} (h : x ≤ yᶜ) : y ≤ xᶜ := by
  exact le_compl_iff_disjoint_left.mpr (le_compl_iff_disjoint_right.mp h)

lemma proj_other {C : Set B} (hC : completeSub C) {x y : B} :
    x ≤ (proj C y)ᶜ → proj C x ≤ (proj C y)ᶜ :=
  proj_le (hC.1 _ (proj_mem hC _))

lemma proj_separated {C : Set B} (hC : completeSub C) {x u v z : B}
    (hz : z ∈ C) (h : separates z u v x) :
    x ⊓ u ≤ (proj C (x ⊓ v))ᶜ := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · exact negate_le ((proj_le (hC.1 _ hz) b).trans (compl_le_compl a))
  · exact a.trans (compl_le_compl (proj_le hz b))

lemma either_cut {x v p : B} (hv : v ≤ xᶜ) :
    (p ⊓ x) ⊓ v ≤ ⊥ := by
  exact disjoint_iff_inf_le.mp
    ((le_compl_iff_disjoint_left.mp hv).mono_left inf_le_right)

theorem read_front {C : Set B} (hC : completeSub C) {x p : B} {s : Set B}
    (hp : p ≤ sSup s) (hdec : ∀ u ∈ s, u ≤ x ∨ u ≤ xᶜ)
    (hsep : ∀ u ∈ s, ∀ v ∈ s, u ≤ x → v ≤ xᶜ →
      ∃ z ∈ C, separates z u v p) :
    reads C p x := by
  let c := proj C (p ⊓ x)
  have hneg (v : B) (hv : v ∈ s) (h : v ≤ xᶜ) : p ⊓ v ≤ cᶜ := by
    refine (le_proj C _).trans (negate_le (proj_other hC ?_))
    apply covered ((inf_le_left (a := p) (b := x)).trans hp)
    intro u hu
    rcases hdec u hu with a | a
    · obtain ⟨z, hz, he⟩ := hsep u hu v hv a h
      exact (inf_le_inf_right _ inf_le_left).trans (proj_separated hC hz he)
    · exact (either_cut a).trans bot_le
  refine ⟨c, proj_mem hC _, le_antisymm (le_inf inf_le_left (le_proj C _)) ?_⟩
  refine le_inf inf_le_left (covered (inf_le_left.trans hp) ?_)
  intro v hv
  rcases hdec v hv with a | a
  · exact inf_le_right.trans a
  · have h := hneg v hv a
    rw [inf_right_comm]
    exact (disjoint_iff_inf_le.mp (le_compl_iff_disjoint_right.mp h)).trans bot_le

end

/-! ## The trace on a condition reflects order on the projected cone -/

section

variable {K J B : Type} [CompleteBooleanAlgebra B]

lemma sub_inf {C : Set B} (hC : completeSub C) {x y : B} (hx : x ∈ C) (hy : y ∈ C) :
    x ⊓ y ∈ C := by
  rw [← sInf_pair]
  apply hC.2.2
  simp [Set.insert_subset_iff, hx, hy]

lemma cone_cut_le {C : Set B} (hC : completeSub C) {p : B}
    (x y : Cone C (proj C p)) :
    p ⊓ x.val ≤ p ⊓ y.val ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h => inf_le_inf_left _ h⟩
  have hpy : p ⊓ (x.val ⊓ y.valᶜ) ≤ ⊥ := by
    rw [← inf_assoc]
    exact (inf_le_inf_right _ (h.trans inf_le_right)).trans inf_compl_eq_bot.le
  have hc := proj_le (hC.1 _ (sub_inf hC x.property.1 (hC.1 _ y.property.1)))
    (le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr hpy))
  have ha : x.val ⊓ y.valᶜ ≤ x.valᶜ :=
    negate_le (x.property.2.1.trans hc)
  have he : x.val ⊓ y.valᶜ ≤ ⊥ :=
    (le_inf inf_le_left ha).trans inf_compl_eq_bot.le
  change x.val ≤ y.val
  rw [← compl_compl y.val]
  exact le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr he)

lemma cone_cut_ne {C : Set B} (hC : completeSub C) {p : B}
    (x : Cone C (proj C p)) : p ⊓ x.val ≠ ⊥ := by
  intro he
  have hc := proj_le (hC.1 _ x.property.1)
    (le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr he.le))
  apply x.property.2.2
  apply bot_unique
  exact (le_inf le_rfl (x.property.2.1.trans hc)).trans inf_compl_eq_bot.le

end

/-! ## Isomorphism of cones from equality of traces -/

section

variable {K J B : Type} [CompleteBooleanAlgebra B]

variable {C A : Set B} {p : B}

def mapsInto (C A : Set B) (p : B) : Prop :=
  ∀ x ∈ C, reads A p x

def move (hC : completeSub C) (hA : completeSub A) (p : B)
    (x : Cone C (proj C p)) : Cone A (proj A p) :=
  ⟨proj A (p ⊓ x.val), proj_mem hA _, proj_mon hA inf_le_left, proj_ne (cone_cut_ne hC x)⟩

lemma move_cut (hC : completeSub C) (hA : completeSub A) (h : mapsInto C A p)
    (x : Cone C (proj C p)) :
    p ⊓ (move hC hA p x).val = p ⊓ x.val :=
  cut_proj (h x.val x.property.1)

lemma move_cancel (hC : completeSub C) (hA : completeSub A)
    (h : mapsInto C A p) (g : mapsInto A C p)
    (x : Cone C (proj C p)) : move hA hC p (move hC hA p x) = x := by
  have he := (move_cut hA hC g (move hC hA p x)).trans (move_cut hC hA h x)
  exact le_antisymm ((cone_cut_le hC _ _).mp he.le) ((cone_cut_le hC _ _).mp he.ge)

def coneIso (hC : completeSub C) (hA : completeSub A)
    (h : mapsInto C A p) (g : mapsInto A C p) :
    Cone C (proj C p) ≃o Cone A (proj A p) where
  toFun := move hC hA p
  invFun := move hA hC p
  left_inv := move_cancel hC hA h g
  right_inv := move_cancel hA hC g h
  map_rel_iff' := by
    intro x y
    change move hC hA p x ≤ move hC hA p y ↔ x ≤ y
    rw [← cone_cut_le hA, move_cut hC hA h, move_cut hC hA h, cone_cut_le hC]

end

/-! ## Transfer of directed closure and density -/

section

variable {K J B : Type} [CompleteBooleanAlgebra B]

theorem transport {C A : Set B} {d a : B}
    (e : Cone C d ≃o Cone A a) (h : presentation K A a) : presentation K C d := by
  obtain ⟨D,hD,hd⟩ := h
  refine ⟨e ⁻¹' D, ?_, ?_⟩
  · intro S hS hs hk hdir
    have hi : e '' S ⊆ D := by
      rintro _ ⟨x,hx,rfl⟩
      exact hS hx
    have hj : DirectedOn (· ≥ ·) (e '' S) := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      obtain ⟨z,hz,hzx,hzy⟩ := hdir x hx y hy
      exact ⟨e z,mem_image_of_mem _ hz,e.monotone hzx,e.monotone hzy⟩
    obtain ⟨u,hu,hu'⟩ := hD _ hi (hs.image e) (mk_image_le.trans_lt hk) hj
    refine ⟨e.symm u, ?_, ?_⟩
    · change e (e.symm u) ∈ D
      rwa [e.apply_symm_apply]
    · intro x hx
      rw [← e.le_iff_le, e.apply_symm_apply]
      exact hu' _ (mem_image_of_mem e hx)
  · intro x
    obtain ⟨y,hy,hxy⟩ := hd (e x)
    refine ⟨e.symm y, ?_, ?_⟩
    · change e (e.symm y) ∈ D
      rwa [e.apply_symm_apply]
    · rwa [← e.le_iff_le, e.apply_symm_apply]

lemma maps_down {C A : Set B} {p r : B} (hp : mapsInto C A p) (hr : r ≤ p) :
    mapsInto C A r := fun x hx => read_down hr (hp x hx)

end

/-! ## Minimize coordinate support below the starting condition -/

section

variable {K J B : Type} [CompleteBooleanAlgebra B]

def minimal (C : Set B) (A : Set J → Set B) (X : Set J) (p : B) : Prop :=
  mapsInto C (A X) p ∧ ∀ j ∈ X, ∀ t : B, t ≠ ⊥ → t ≤ p →
    ¬ mapsInto C (A (X \ {j})) t

theorem least_support [Finite J] {A : Set J → Set B} {b : J → K → B}
    (hA : coordinates A b) (C : Set B) {c : B} (hc : c ≠ ⊥) :
    ∃ X : Set J, ∃ p, p ≠ ⊥ ∧ p ≤ c ∧ minimal C A X p := by
  let W (n : ℕ) := ∃ X : Set J, X.ncard = n ∧
    ∃ p, p ≠ ⊥ ∧ p ≤ c ∧ mapsInto C (A X) p
  have he : ∃ n, W n := by
    refine ⟨_, Set.univ, rfl, c, hc, le_rfl, ?_⟩
    rw [hA.1]
    exact fun x _ => ⟨x,mem_univ _,rfl⟩
  obtain ⟨X,hX,p,hp,hpc,hm⟩ := Nat.find_spec he
  refine ⟨X,p,hp,hpc,hm,?_⟩
  intro j hj t ht htp hm'
  have hlt : (X \ {j}).ncard < Nat.find he :=
    (ncard_lt_ncard (sdiff_singleton_ssubset.mpr hj)).trans_eq hX
  exact (Nat.find_min he hlt) ⟨_,rfl,t,ht,htp.trans hpc,hm'⟩

lemma minimal_down {C : Set B} {A : Set J → Set B} {X : Set J} {p q : B}
    (hm : minimal C A X p) (hq : q ≤ p) : minimal C A X q :=
  ⟨maps_down hm.1 hq, fun j hj t ht he => hm.2 j hj t ht (he.trans hq)⟩

end

/-! ## Small chains and simultaneous refinements -/

section

variable {K T H : Type} [PartialOrder T]

lemma lower {D : Set T} (hD : dirClosed K D) (hd : D.Nonempty) (hk : #H < #K)
    (a : H → T) (ha : ∀ i, a i ∈ D)
    (h : ∀ i j, a i ≤ a j ∨ a j ≤ a i) :
    ∃ q ∈ D, ∀ i, q ≤ a i := by
  by_cases he : Nonempty H
  · have hj : DirectedOn (· ≥ ·) (range a) := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      rcases h i j with hi | hj
      · exact ⟨a i, mem_range_self _, le_rfl, hi⟩
      · exact ⟨a j, mem_range_self _, hj, le_rfl⟩
    obtain ⟨q,hq,hl⟩ := hD _ (range_subset_iff.mpr ha) (range_nonempty _)
      (mk_range_le.trans_lt hk) hj
    exact ⟨q,hq, fun i => hl _ (mem_range_self i)⟩
  · obtain ⟨q,hq⟩ := hd
    exact ⟨q,hq, fun i => (he ⟨i⟩).elim⟩

end

section

variable {K T H : Type} [PartialOrder T]

theorem simultaneous {D : Set T} (hD : dirClosed K D) (hd : D.Nonempty)
    (hk : #H < #K) (E : H → T → Prop)
    (hdense : ∀ i v, v ∈ D → ∃ q ∈ D, q ≤ v ∧ E i q)
    (hdown : ∀ i v q, q ≤ v → E i v → E i q) :
    ∃ q ∈ D, ∀ i, E i q := by
  obtain ⟨d,hd'⟩ := hd
  let r : H → H → Prop := WellOrderingRel
  have hw : WellFounded r := IsWellFounded.wf
  let good (i : H) (g : ∀ j, r j i → T) (v : T) :=
    v ∈ D ∧ (∀ j h, v ≤ g j h) ∧ E i v
  let step (i : H) (g : ∀ j, r j i → T) : T :=
    if h : ∃ q, good i g q then h.choose else d
  let f : H → T := hw.fix (C := fun _ => T) step
  have hf (i : H) : good i (fun j _ => f j) (f i) := by
    induction i using hw.induction with
    | h i ih =>
      let a : {j // r j i} → T := fun j => f j.val
      have ha : ∀ j k, a j ≤ a k ∨ a k ≤ a j := by
        rintro ⟨j,hj⟩ ⟨k,hk'⟩
        rcases trichotomous_of r j k with h | rfl | h
        · exact Or.inr ((ih k hk').2.1 j h)
        · exact Or.inl le_rfl
        · exact Or.inl ((ih j hj).2.1 k h)
      obtain ⟨v,hv,hva⟩ := lower hD ⟨d,hd'⟩ ((mk_subtype_le _).trans_lt hk)
        a (fun j => (ih j.val j.property).1) ha
      obtain ⟨q,hq,hle,heq⟩ := hdense i v hv
      have hex : ∃ q, good i (fun j _ => f j) q :=
        ⟨q,hq,fun j h => hle.trans (hva ⟨j,h⟩),heq⟩
      have he : f i = step i (fun j _ => f j) := WellFounded.fix_eq hw step i
      rw [he]
      unfold step
      rw [dif_pos hex]
      exact hex.choose_spec
  have hc : ∀ j k, f j ≤ f k ∨ f k ≤ f j := by
    intro j k
    rcases trichotomous_of r j k with h | rfl | h
    · exact Or.inr ((hf k).2.1 j h)
    · exact Or.inl le_rfl
    · exact Or.inl ((hf j).2.1 k h)
  obtain ⟨q,hq,hqf⟩ := lower hD ⟨d,hd'⟩ hk f (fun i => (hf i).1) hc
  exact ⟨q,hq, fun i => hdown i (f i) q (hqf i) (hf i).2.2⟩

end

/-! ## Indispensable coordinates give a separator -/

section

variable {K J B : Type} [CompleteBooleanAlgebra B]

lemma separates_down {x u v r q : B} (h : r ≤ q) (hs : separates x u v q) :
    separates x u v r := by
  rcases hs with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨(inf_le_inf_right _ h).trans a,(inf_le_inf_right _ h).trans b⟩
  · exact Or.inr ⟨(inf_le_inf_right _ h).trans a,(inf_le_inf_right _ h).trans b⟩

lemma carry {p a x y : B} (ha : a ≤ p) (he : p ⊓ x = p ⊓ y) (hy : a ≤ y) :
    a ≤ x :=
  (le_inf ha hy).trans (he.ge.trans inf_le_right)

lemma separates_change {p q u v x y : B} (hq : q ≤ p) (he : p ⊓ x = p ⊓ y)
    (hs : separates y u v q) : separates x u v q := by
  have hc : p ⊓ xᶜ = p ⊓ yᶜ := by
    rw [← cut_compl p x, he, cut_compl]
  rcases hs with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨carry (inf_le_left.trans hq) he a,carry (inf_le_left.trans hq) hc b⟩
  · exact Or.inr ⟨carry (inf_le_left.trans hq) hc a,carry (inf_le_left.trans hq) he b⟩

theorem one_pair {P : Set B} {F : K → B → Set B} {A : Set J → Set B}
    {b : J → K → B} (ht : pairTest P F A b) {X : Set J} {C : Set B}
    {i : K} {p u v q : B} (hp : p ∈ P) (hm : minimal C A X p)
    (hu : u ∈ F i p) (hv : v ∈ F i p) {j : J} (hj : j ∈ X)
    (hu' : u ≤ b j i) (hv' : v ≤ (b j i)ᶜ) (hq : q ∈ purePart P F i p) :
    ∃ r ∈ purePart P F i p, r ≤ q ∧ ∃ z ∈ C, separates z u v r := by
  have hn := hm.2 j hj (q ⊓ u) (hq.2.2 _ hu) (inf_le_left.trans hq.2.1)
  unfold mapsInto at hn
  push Not at hn
  obtain ⟨z,hz,hnz⟩ := hn
  obtain ⟨x,hx,he⟩ := hm.1 z hz
  have hnx : ¬ reads (A (X \ {j})) (q ⊓ u) x := by
    rintro ⟨y,hy,hy'⟩
    exact hnz ⟨y,hy,(cut_down (inf_le_left.trans hq.2.1) he).trans hy'⟩
  obtain ⟨r,hr,hrq,hs⟩ := ht i p hp u hu v hv X j hj hu' hv' q hq x hx hnx
  exact ⟨r,hr,hrq,z,hz,separates_change hr.2.1 he hs⟩

end

/-! ## Read one index on all surviving coordinates -/

section

variable {K J B : Type} [CompleteBooleanAlgebra B]

variable {P : Set B} {F : K → B → Set B} {A : Set J → Set B}
  {b : J → K → B} {C : Set B} {X : Set J}

lemma self_pure (hf : fronts P F b) (i : K) {p : B} (hp : p ∈ P) :
    p ∈ purePart P F i p := by
  obtain ⟨_,he,hc,_,_⟩ := hf.2 i p hp
  refine ⟨hp,le_rfl,?_⟩
  intro u hu
  have h : u ≤ p := (le_sSup hu).trans_eq he
  rw [inf_eq_right.mpr h]
  exact (hc u hu).1

theorem all_bits_at (hf : fronts P F b) (ht : pairTest P F A b)
    (hC : completeSub C) (i : K) {p : B} (hp : p ∈ P) (hm : minimal C A X p) :
    ∃ q ∈ purePart P F i p, ∀ j ∈ X, reads C q (b j i) := by
  let H := J × (F i p) × (F i p)
  let E (w : H) (q : B) := w.1 ∈ X → w.2.1.val ≤ b w.1 i → w.2.2.val ≤ (b w.1 i)ᶜ →
    ∃ z ∈ C, separates z w.2.1.val w.2.2.val q
  have hd : ∀ w : H, ∀ q ∈ purePart P F i p,
      ∃ r ∈ purePart P F i p, r ≤ q ∧ E w r := by
    rintro ⟨j,⟨u,hu⟩,⟨v,hv⟩⟩ q hq
    by_cases h : j ∈ X ∧ u ≤ b j i ∧ v ≤ (b j i)ᶜ
    · obtain ⟨r,hr,hrq,he⟩ := one_pair ht hp hm hu hv h.1 h.2.1 h.2.2 hq
      exact ⟨r,hr,hrq,fun _ _ _ => he⟩
    · exact ⟨q,hq,le_rfl,fun a b' c => (h ⟨a,b',c⟩).elim⟩
  have hl : ∀ w q r, r ≤ q → E w q → E w r := by
    intro w q r h he hj hu hv
    obtain ⟨z,hz,hs⟩ := he hj hu hv
    exact ⟨z,hz,separates_down h hs⟩
  obtain ⟨_,hc,hdec,hk,hclosed⟩ := hf.2 i p hp
  obtain ⟨q,hq,he⟩ := simultaneous hclosed ⟨p,self_pure hf i hp⟩ hk E hd hl
  refine ⟨q,hq,?_⟩
  intro j hj
  refine read_front hC (hq.2.1.trans_eq hc.symm) (fun u hu => (hdec u hu).2 j) ?_
  intro u hu v hv
  exact he (j,⟨u,hu⟩,⟨v,hv⟩) hj

end

/-! ## Use fusion and complete generation -/

section

variable {K J B : Type} [CompleteBooleanAlgebra B]

variable {P : Set B} {F : K → B → Set B} {A : Set J → Set B}
  {b : J → K → B} {C : Set B} {X : Set J}

theorem match_cones (hK : ℵ₀ ≤ #K) (hA : coordinates A b) (hf : fronts P F b)
    (hfu : fusion P F) (ht : pairTest P F A b)
    (hC : completeSub C) {p : B} (hp : p ≠ ⊥) (hm : minimal C A X p) :
    ∃ q, q ≠ ⊥ ∧ q ≤ p ∧ mapsInto C (A X) q ∧ mapsInto (A X) C q := by
  obtain ⟨s,hs,hsp⟩ := hf.1 p hp
  have hstep : ∀ i r, ∃ t : B, r ∈ P →
      t ∈ purePart P F i r ∧ (r ≤ s → ∀ j ∈ X, reads C t (b j i)) := by
    intro i r
    by_cases hr : r ∈ P
    · by_cases he : r ≤ s
      · obtain ⟨t,ht',hbits⟩ :=
          all_bits_at hf ht hC i hr (minimal_down hm (he.trans hsp))
        exact ⟨t,fun _ => ⟨ht',fun _ => hbits⟩⟩
      · exact ⟨r,fun _ => ⟨self_pure hf i hr,fun h => (he h).elim⟩⟩
    · exact ⟨r,fun h => (hr h).elim⟩
  choose f h using hstep
  obtain ⟨q,hq,hqs,hstage⟩ := hfu s hs f (fun i r hr => (h i r hr).1)
  obtain ⟨i₀⟩ := mk_ne_zero_iff.mp (aleph0_pos.trans_le hK).ne'
  refine ⟨q,(hf.2 i₀ q hq).1,hqs.trans hsp,maps_down hm.1 (hqs.trans hsp),?_⟩
  have hb : ∀ j ∈ X, ∀ i, b j i ∈ {x | reads C q x} := by
    intro j hj i
    obtain ⟨r,hr,hrs,hqr⟩ := hstage i
    exact read_down hqr ((h i r hr).2 hrs j hj)
  exact fun x hx => (hA.2 X).2.2.1 _ (trace_complete hC q) hb hx

end

end

end OMA.S_mo_377827

open OMA.S_mo_377827

theorem OMA.solution : type_of% @OMA.S_mo_377827.main := by
  intro K J B _ _ P F A b hK hA hf hfu ht C hC c hc hc0
  obtain ⟨X,p,hp,hpc,hm⟩ := least_support hA C hc0
  obtain ⟨q,hq,hqp,h,g⟩ := match_cones hK hA hf hfu ht hC hp hm
  have hX := (hA.2 X).1
  let e := coneIso hC hX h g
  have hpres := (hA.2 X).2.2.2 _ (proj_mem hX q) (proj_ne hq)
  exact ⟨proj C q, proj_mem hC q, proj_ne hq, proj_le hc (hqp.trans hpc),
    transport e hpres, X, proj (A X) q, proj_mem hX q, proj_ne hq, ⟨e⟩⟩
