import OMAStatements.S_mo_312642

/-!
# Normal unordered pairs with a nonnormal Cartesian square

Problem: https://mathoverflow.net/questions/312642
Statement: @romechenko
Credit: @Cameron-Lyons

The example is Hausdorff and works for n = 2. A basic neighborhood of
a hub asks for finitely many values of symmetric binary tests. Isolated
points carry finite lists of such requests. A comparison of two ranks
checks agreement on at least one coordinate of any two unordered pairs.
The extra integer level of an isolated point takes care of pairs with
an isolated member.

For ordered pairs the two strict orders on the hubs are closed and
inseparable. The key is to cross two rectangles, matching the first
endpoint of each with the second endpoint of the other. We thin the
requests to finite signatures, use a countable maximal antichain, and
program two designated entries of a finite matrix to outrank all others.

The set-theoretic input is a special case of strong coloring theory.
We give its proof below, adapting A. Rinot, Complicated colorings, Math.
Res. Lett. 21 (2014), 1367–1388, especially Theorems 2.4 (Todorčević),
2.6 and 3.1, https://papers.assafrinot.com/rinot15.pdf. We use two
successive reflection points for the diagonal coloring. The message
from the closest pair of codes includes a threshold, allowing the
decoder to use the first jump above it.
-/

noncomputable section
namespace Hypersquare

open Filter Topology Set OMA.S_mo_312642
open scoped Classical Cardinal

/-! ## Vietoris tubes and symmetric rectangles -/

section

variable {X : Type*}

abbrev Bags (X : Type*) := HypersymmetricPower X 2

def bag (x y : X) : Bags X :=
  ⟨{x,y}, ⟨x, by simp⟩, (finite_singleton y).insert x, by
    simpa using ncard_insert_le x ({y} : Set X)⟩

theorem bag_comm (x y : X) : bag x y = bag y x :=
  Subtype.ext (pair_comm x y)

theorem bag_exists (s : Bags X) : ∃ x y, s = bag x y := by
  have h := s.property.2.2
  rcases lt_or_eq_of_le h with hlt | he
  · obtain ⟨x,hx⟩ := s.property.1
    have heq : ∀ {a b : X}, a ∈ s.val → b ∈ s.val → a = b :=
      (ncard_le_one_iff s.property.2.1).mp (by omega)
    refine ⟨x, x, Subtype.ext (Set.ext fun a => ?_)⟩
    change a ∈ s.val ↔ a ∈ ({x,x} : Set X)
    simp only [mem_insert_iff, mem_singleton_iff, or_self]
    exact ⟨fun ha => heq ha hx, by rintro rfl; exact hx⟩
  · obtain ⟨x,y,_,hxy⟩ := ncard_eq_two.mp he
    exact ⟨x,y,Subtype.ext hxy⟩

def tube (u v : Set X) : Set (Bags X) :=
  {s | s.val ⊆ u ∪ v ∧ (s.val ∩ u).Nonempty ∧ (s.val ∩ v).Nonempty}

theorem tube_iff {x y : X} {u v : Set X} :
    bag x y ∈ tube u v ↔ x ∈ u ∧ y ∈ v ∨ y ∈ u ∧ x ∈ v := by
  change (({x,y} : Set X) ⊆ u ∪ v ∧
    (({x,y} : Set X) ∩ u).Nonempty ∧ (({x,y} : Set X) ∩ v).Nonempty) ↔ _
  simp only [insert_subset_iff, singleton_subset_iff, mem_union, Set.Nonempty, mem_inter_iff,
    mem_insert_iff, mem_singleton_iff, or_and_right, exists_or, exists_eq_left]
  tauto

variable [TopologicalSpace X]

theorem tube_open {u v : Set X} (hu : IsOpen u) (hv : IsOpen v) :
    IsOpen[hypersymmetricTopology X 2] (tube u v) := by
  let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  have a := TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen hu
  have b := TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen hv
  exact isOpen_induced_iff.mpr
    ⟨_, (hu.union hv).powerset_vietoris.inter (a.inter b), rfl⟩

theorem bag_cont :
    Continuous[_, hypersymmetricTopology X 2] (fun p : X × X => bag p.1 p.2) := by
  let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  have h := TopologicalSpace.vietoris.continuous_singleton (α := X)
  apply continuous_induced_rng.mpr
  simpa only [Function.comp_def, singleton_union, bag] using
    (TopologicalSpace.vietoris.continuous_union.comp
      ((h.comp continuous_fst).prodMk (h.comp continuous_snd)))

def RectSep (A B : Set (X × X)) : Prop :=
  ∃ W : X → X → Set X, (∀ x y, IsOpen (W x y)) ∧ (∀ x y, x ∈ W x y) ∧
    ∀ x y u v, (x,y) ∈ A → (u,v) ∈ B →
      (W x y ∩ W u v).Nonempty → (W y x ∩ W v u).Nonempty → False

def FlipClosed (A : Set (X × X)) : Prop := ∀ {x y : X}, (x,y) ∈ A → (y,x) ∈ A

theorem normal_bags
    (hs : ∀ A B : Set (X × X), IsClosed A → IsClosed B → FlipClosed A → FlipClosed B →
      Disjoint A B → RectSep A B) :
    @NormalSpace (Bags X) (hypersymmetricTopology X 2) := by
  let _ : TopologicalSpace (Bags X) := hypersymmetricTopology X 2
  constructor
  intro s t cs ct dst
  let pull (D : Set (Bags X)) := (fun p : X × X => bag p.1 p.2) ⁻¹' D
  have sym (D : Set (Bags X)) : FlipClosed (pull D) := by
    intro x y h
    change bag y x ∈ D
    rw [bag_comm]
    exact h
  obtain ⟨W,ho,hm,hd⟩ := hs _ _ (cs.preimage bag_cont) (ct.preimage bag_cont)
    (sym s) (sym t) (dst.preimage _)
  let cover (D : Set (Bags X)) := ⋃ (x : X) (y : X) (_ : bag x y ∈ D), tube (W x y) (W y x)
  have opn (D) : IsOpen (cover D) :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      tube_open (ho _ _) (ho _ _)
  have le (D) : D ⊆ cover D := by
    rintro a ha
    obtain ⟨x,y,rfl⟩ := bag_exists a
    exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨y,mem_iUnion.mpr
      ⟨ha,tube_iff.mpr (.inl ⟨hm _ _,hm _ _⟩)⟩⟩⟩
  have hit {D : Set (Bags X)} {a b : X} (h : bag a b ∈ cover D) :
      ∃ x y, (x,y) ∈ pull D ∧ a ∈ W x y ∧ b ∈ W y x := by
    simp only [cover, mem_iUnion] at h
    obtain ⟨x,y,hxy,hab⟩ := h
    rcases tube_iff.mp hab with p | p
    · exact ⟨x,y,hxy,p⟩
    · exact ⟨y,x,sym D hxy,p.2,p.1⟩
  refine ⟨_,_,opn s,opn t,le s,le t,Set.disjoint_left.mpr ?_⟩
  intro a h k
  obtain ⟨u,v,rfl⟩ := bag_exists a
  obtain ⟨x,y,hxy,hx,hy⟩ := hit h
  obtain ⟨r,z,hrz,hr,hz⟩ := hit k
  exact hd x y r z hxy hrz ⟨u,hx,hr⟩ ⟨v,hy,hz⟩

end

/-! ## Finite tests and isolated tickets -/

section

structure Test (I : Type*) where
  ev : I → I → Prop
  symm : ∀ x y, ev x y = ev y x

abbrev Probe (I : Type*) := Test I × I

variable {I : Type*} {d : I → I → ℕ}

def Compatible (d : I → I → ℕ) (x y : I) (F G : Finset (Probe I)) : Prop :=
  ∀ c p q, (c,p) ∈ F → (c,q) ∈ G →
    (p = q ∨ d x y ≤ d p q) → c.ev x p = c.ev y q

/-- An isolated point carries a finite list of requests. Two requests for the same
test at different centres must agree when the two partners are equal, or their
pair has at least as high a rank as the centres. -/
structure Ticket (d : I → I → ℕ) where
  rows : Finset (I × Probe I)
  level : ℕ
  agree : ∀ x y : I, x ≠ y → ∀ (c : Test I) (p q : I),
    (x,c,p) ∈ rows → (y,c,q) ∈ rows →
    (p = q ∨ d x y ≤ d p q) → c.ev x p = c.ev y q

inductive Point (d : I → I → ℕ)
  | hub (x : I)
  | dot (z : Ticket d)

open Point

def patch (d : I → I → ℕ) (i : I) (F : Finset (Probe I)) (m : ℕ) : Set (Point d) :=
  {p | match p with
    | .hub j => j = i
    | .dot z => m ≤ z.level ∧ ∀ t ∈ F, (i,t) ∈ z.rows}

theorem hub_patch {i j : I} {F : Finset (Probe I)} {n : ℕ} :
    hub j ∈ patch d i F n ↔ j = i := Iff.rfl

theorem dot_patch {i : I} {F : Finset (Probe I)} {n : ℕ} {z : Ticket d} :
    dot z ∈ patch d i F n ↔ n ≤ z.level ∧ ∀ t ∈ F, (i,t) ∈ z.rows := Iff.rfl

theorem patch_mono {i : I} {F G : Finset (Probe I)} {m n : ℕ}
    (hs : F ⊆ G) (hle : m ≤ n) : patch d i G n ⊆ patch d i F m := by
  rintro (j|z) h
  · exact h
  · obtain ⟨hn,hz⟩ := dot_patch.mp h
    exact dot_patch.mpr ⟨hle.trans hn,fun t ht => hz t (hs ht)⟩

instance space (d : I → I → ℕ) : TopologicalSpace (Point d) where
  IsOpen s := ∀ i, hub i ∈ s → ∃ F n, patch d i F n ⊆ s
  isOpen_univ _ _ := ⟨∅,0,Set.subset_univ _⟩
  isOpen_inter a b ha hb i hi := by
    obtain ⟨F,m,hF⟩ := ha i hi.1
    obtain ⟨G,n,hG⟩ := hb i hi.2
    exact ⟨F ∪ G,max m n,Set.subset_inter
      ((patch_mono Finset.subset_union_left (le_max_left _ _)).trans hF)
      ((patch_mono Finset.subset_union_right (le_max_right _ _)).trans hG)⟩
  isOpen_sUnion S h i hi := by
    obtain ⟨s,hs,hm⟩ := mem_sUnion.mp hi
    obtain ⟨F,m,hF⟩ := h s hs i hm
    exact ⟨F,m,hF.trans (Set.subset_sUnion_of_mem hs)⟩

theorem open_patch (i : I) (F : Finset (Probe I)) (n : ℕ) :
    IsOpen (patch d i F n) := by
  intro j hj
  exact ⟨F,n,(hub_patch.mp hj) ▸ Set.Subset.rfl⟩

theorem open_dot (z : Ticket d) : IsOpen ({dot z} : Set (Point d)) := by
  intro i hi
  cases (mem_singleton_iff.mp hi : hub i = dot z)

theorem find_patch {s : Set (Point d)} (hs : IsOpen s) {i : I} (hi : hub i ∈ s) :
    ∃ F n, patch d i F n ⊆ s := hs i hi

theorem meet_rule {i j : I} {F G : Finset (Probe I)} {m n : ℕ} (h : i ≠ j)
    (hit : (patch d i F m ∩ patch d j G n).Nonempty) :
    Compatible d i j F G := by
  rintro c p q hf hg hp
  obtain ⟨a,ha,hb⟩ := hit
  cases a with
  | hub k => exact (h ((hub_patch.mp ha).symm.trans (hub_patch.mp hb))).elim
  | dot z =>
    exact z.agree i j h c p q ((dot_patch.mp ha).2 _ hf) ((dot_patch.mp hb).2 _ hg) hp

theorem make_meet (hs : ∀ i j, d i j = d j i) {i j : I} {F G : Finset (Probe I)}
    (m n : ℕ) (h : Compatible d i j F G) :
    (patch d i F m ∩ patch d j G n).Nonempty := by
  let r := F.image (Prod.mk i) ∪ G.image (Prod.mk j)
  have mem (a : I) (c : Test I) (p : I) : (a,c,p) ∈ r ↔
      (a = i ∧ (c,p) ∈ F) ∨ (a = j ∧ (c,p) ∈ G) := by
    simp [r, and_comm, eq_comm]
  have ag : ∀ x y : I, x ≠ y → ∀ (c : Test I) (p q : I),
      (x,c,p) ∈ r → (y,c,q) ∈ r →
      (p = q ∨ d x y ≤ d p q) → c.ev x p = c.ev y q := by
    intro x y hxy c p q ha hb hr
    rcases (mem x c p).mp ha with ⟨ex,hx⟩ | ⟨ex,hx⟩ <;>
      rcases (mem y c q).mp hb with ⟨ey,hy⟩ | ⟨ey,hy⟩ <;> subst x <;> subst y
    · exact (hxy rfl).elim
    · exact h c p q hx hy hr
    · refine (h c q p hy hx ?_).symm
      rw [hs i j,hs q p,eq_comm (a := q)]
      exact hr
    · exact (hxy rfl).elim
  refine ⟨dot ⟨r,max m n,ag⟩, dot_patch.mpr ⟨le_max_left _ _,?_⟩,
    dot_patch.mpr ⟨le_max_right _ _,?_⟩⟩
  · exact fun t ht => Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)
  · exact fun t ht => Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)

end

/-! ## The closed relations given by the two orders -/

section

open Point

variable {I : Type*} {d : I → I → ℕ}

def upper (d : I → I → ℕ) (r : I → I → Prop) : Set (Point d × Point d) :=
  {a | ∃ i j, r i j ∧ a = (hub i, hub j)}

def strip (d : I → I → ℕ) : Point d → Set (Point d)
  | hub i => patch d i ∅ 0
  | dot z => {dot z}

theorem strip_open (p : Point d) : IsOpen (strip d p) := by
  cases p with
  | hub i => exact open_patch i ∅ 0
  | dot z => exact open_dot z

theorem mem_strip (p : Point d) : p ∈ strip d p := by
  cases p <;> exact rfl

theorem hub_strip {p : Point d} {i : I} (hm : hub i ∈ strip d p) : hub i = p := by
  cases p with
  | hub j => exact congrArg hub (hub_patch.mp hm)
  | dot z => exact mem_singleton_iff.mp hm

theorem upper_closed (r : I → I → Prop) : IsClosed (upper d r) := by
  apply isOpen_compl_iff.mp
  apply isOpen_prod_iff.mpr
  intro a b h
  refine ⟨_,_,strip_open a,strip_open b,mem_strip a,mem_strip b,?_⟩
  rintro _ hmem ⟨i,j,hij,rfl⟩
  exact h ⟨i,j,hij,Prod.ext (hub_strip hmem.1).symm (hub_strip hmem.2).symm⟩

theorem boxes (A : Set (Point d × Point d)) (r : I → I → Prop)
    (hA : IsOpen A) (h : upper d r ⊆ A) (i j : I) :
    ∃ F m, r i j → (patch d i F m ×ˢ patch d j F m) ⊆ A := by
  by_cases hij : r i j
  · obtain ⟨u,v,hu,hv,hi,hj,hsub⟩ := isOpen_prod_iff.mp hA _ _ (h ⟨i,j,hij,rfl⟩)
    obtain ⟨F,m,hF⟩ := find_patch hu hi
    obtain ⟨G,n,hG⟩ := find_patch hv hj
    exact ⟨F ∪ G,max m n,fun _ =>
      (Set.prod_mono ((patch_mono Finset.subset_union_left (le_max_left _ _)).trans hF)
        ((patch_mono Finset.subset_union_right (le_max_right _ _)).trans hG)).trans hsub⟩
  · exact ⟨∅,0,fun h' => (hij h').elim⟩

variable [LinearOrder I]

def Crossing (d : I → I → ℕ) : Prop :=
  ∀ F : I → I → Finset (Probe I), ∃ i j k l, i < j ∧ k < l ∧
    Compatible d i l (F i j) (F k l) ∧ Compatible d j k (F i j) (F k l)

theorem orders_inseparable (hs : ∀ i j, d i j = d j i) (hc : Crossing d) :
    ¬ NormalSpace (Fin 2 → Point d) := by
  intro h
  have _ : NormalSpace (Point d × Point d) := Homeomorph.finTwoArrow.normalSpace
  have dj : Disjoint (upper d (· < ·)) (upper d (· > ·)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,j,hij,rfl⟩ ⟨k,l,hkl,e⟩
    obtain ⟨rfl,rfl⟩ : i = k ∧ j = l := by simpa using e
    exact hij.not_gt hkl
  obtain ⟨U,V,ho,hp,hu,hv,hdis⟩ :=
    NormalSpace.normal _ _ (upper_closed _) (upper_closed _) dj
  choose f m hf using boxes U _ ho hu
  choose g n hg using boxes V _ hp hv
  obtain ⟨i,j,k,l,hij,hkl,h₁,h₂⟩ := hc (fun i j => f i j ∪ g j i)
  obtain ⟨a,ha,hb⟩ := make_meet hs (m i j) (n l k) h₁
  obtain ⟨b,hc',hd⟩ := make_meet hs (m i j) (n l k) h₂
  exact Set.disjoint_left.mp hdis
    (hf i j hij (a := (a,b)) ⟨patch_mono Finset.subset_union_left le_rfl ha,
      patch_mono Finset.subset_union_left le_rfl hc'⟩)
    (hg l k hkl ⟨patch_mono Finset.subset_union_right le_rfl hb,
      patch_mono Finset.subset_union_right le_rfl hd⟩)

end

/-! ## Separating rectangles on the three kinds of pairs -/

section

open Point

variable {I : Type*} {d : I → I → ℕ}

def flag (o : I) (p : I → Prop) : Probe I :=
  (⟨fun i j => (j = o ∧ p i) ∨ (i = o ∧ p j),fun _ _ => propext or_comm⟩,o)

theorem flag_at (o : I) (p : I → Prop) (x : I) : (flag o p).1.ev x o = p x := by
  by_cases h : x = o
  · simp [flag,h]
  · simp [flag,h]

theorem flags_equal (o : I) (p : I → Prop) {i j : I} {F G : Finset (Probe I)} {m n : ℕ}
    (hf : flag o p ∈ F) (hg : flag o p ∈ G) {a : Point d}
    (ha : a ∈ patch d i F m) (hb : a ∈ patch d j G n) : p i = p j := by
  by_cases h : i = j
  · rw [h]
  rw [← flag_at o p i,← flag_at o p j]
  exact meet_rule h ⟨a,ha,hb⟩ (flag o p).1 o o hf hg (.inl rfl)

/-- Each ticket has room for only finitely many partner indices. -/
def partners (z : Ticket d) : Finset I := z.rows.image fun t => t.2.2

def badge (i : I) : Probe I := flag i (· = i)

def sideTests (o : I) (A : Set (Point d × Point d)) (z : Ticket d) : Finset (Probe I) :=
  insert (flag o fun i => (hub i,dot z) ∈ A) ((partners z).image badge)

def top (c : Test I) (i j : I) : Finset (Probe I) := {(c,j),badge i}

theorem tag_in {i j : I} {z : Ticket d} {c : Test I}
    (h : dot z ∈ patch d j (top c j i) 0) : i ∈ partners z :=
  Finset.mem_image.mpr ⟨(j,c,i),(dot_patch.mp h).2 _ (by simp [top]),rfl⟩

structure Paint (d : I → I → ℕ) where
  o : I
  A : Set (Point d × Point d)
  flip : FlipClosed A

def Paint.test (P : Paint d) : Test I where
  ev i j := (hub i,hub j) ∈ P.A
  symm _ _ := propext ⟨P.flip,P.flip⟩

def gate (P : Paint d) : Point d → Point d → Set (Point d)
  | dot z, _ => {dot z}
  | hub i, hub j => patch d i (top P.test i j) 0
  | hub i, dot z => patch d i (sideTests P.o P.A z) (z.level+1)

theorem gate_open (P : Paint d) (x y : Point d) : IsOpen (gate P x y) := by
  cases x with
  | dot z => exact open_dot z
  | hub i => cases y <;> exact open_patch _ _ _

theorem gate_mem (P : Paint d) (x y : Point d) : x ∈ gate P x y := by
  cases x <;> cases y <;> exact rfl

variable {P : Paint d}

theorem meeting_top {i j k l : I} {a b : Point d}
    (hi : a ∈ gate P (hub i) (hub j)) (hj : b ∈ gate P (hub j) (hub i))
    (hk : a ∈ gate P (hub k) (hub l)) (hl : b ∈ gate P (hub l) (hub k)) :
    ((hub i,hub j) ∈ P.A) = ((hub k,hub l) ∈ P.A) := by
  have one {x y s t : I} {w : Point d}
      (hw : w ∈ gate P (hub x) (hub y)) (hu : w ∈ gate P (hub s) (hub t))
      (hne : x ≠ s) (hor : y = t ∨ d x s ≤ d y t) :
      P.test.ev x y = P.test.ev s t :=
    meet_rule (d := d) (F := top P.test x y) (G := top P.test s t)
      (m := 0) (n := 0) hne ⟨w,hw,hu⟩ _ _ _ (by simp [top]) (by simp [top]) hor
  change P.test.ev i j = P.test.ev k l
  by_cases hik : i = k
  · by_cases hjl : j = l
    · rw [hik,hjl]
    · rw [P.test.symm i j,P.test.symm k l]
      exact one hj hl hjl (.inl hik)
  by_cases hjl : j = l
  · exact one hi hk hik (.inl hjl)
  rcases le_total (d i k) (d j l) with h | h
  · exact one hi hk hik (.inr h)
  · rw [P.test.symm i j,P.test.symm k l]
    exact one hj hl hjl (.inr h)

theorem meeting_side {i k l : I} {z : Ticket d} {a : Point d}
    (hi : a ∈ gate P (hub i) (dot z)) (hk : a ∈ gate P (hub k) (hub l))
    (hl : dot z ∈ gate P (hub l) (hub k)) : i = k := by
  have hm := tag_in (i := k) (j := l) (c := P.test) hl
  have hf : badge k ∈ sideTests P.o P.A z := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm)
  have he := flags_equal k (· = k) (m := z.level+1) (n := 0) (i := i) (j := k)
    (G := top P.test k l) hf (by simp [badge,top]) hi hk
  exact he.mpr rfl

theorem meeting_parallel {i k : I} {z : Ticket d} {a : Point d}
    (hi : a ∈ gate P (hub i) (dot z)) (hk : a ∈ gate P (hub k) (dot z)) :
    ((hub i,dot z) ∈ P.A) = ((hub k,dot z) ∈ P.A) :=
  flags_equal P.o (fun x => (hub x,dot z) ∈ P.A)
    (m := z.level+1) (n := z.level+1) (i := i) (j := k)
    (F := sideTests P.o P.A z) (G := sideTests P.o P.A z)
    (Finset.mem_insert_self ..) (Finset.mem_insert_self ..) hi hk

theorem level_gate {i : I} {z t : Ticket d} (h : dot t ∈ gate P (hub i) (dot z)) :
    z.level < t.level :=
  (dot_patch.mp h).1

end

/-! ## Normality of the unordered square -/

section

open Point

variable {X I : Type*} {d : I → I → ℕ}

def Lands (x y u v a b : X) : Prop := (x = u ∨ x = a) ∧ (y = v ∨ y = b)

theorem Paint.symEq (P : Paint d) (x y : Point d) :
    ((x,y) ∈ P.A) = ((y,x) ∈ P.A) := propext ⟨P.flip,P.flip⟩

theorem gate_dot {P : Paint d} {z : Ticket d} {y a : Point d}
    (h : a ∈ gate P (dot z) y) : a = dot z := mem_singleton_iff.mp h

/-- Two rectangles meeting at (a,b) either give the same answer to the test
or one of their centres is forced into the other rectangle. -/
theorem gate_meeting {P : Paint d} {x y u v a b : Point d}
    (hx : a ∈ gate P x y) (hy : b ∈ gate P y x)
    (hu : a ∈ gate P u v) (hv : b ∈ gate P v u) :
    ((x,y) ∈ P.A) = ((u,v) ∈ P.A) ∨ Lands x y u v a b ∨ Lands u v x y a b := by
  cases x <;> cases y <;> cases u <;> cases v
  · exact .inl (meeting_top hx hy hu hv)
  · exact .inr (.inr ⟨.inl (congrArg hub (meeting_side hu hx (gate_dot hv ▸ hy))),
      .inr (gate_dot hv).symm⟩)
  · exact .inr (.inr ⟨.inr (gate_dot hu).symm,
      .inl (congrArg hub (meeting_side hv hy (gate_dot hu ▸ hx)))⟩)
  · exact .inr (.inr ⟨.inr (gate_dot hu).symm,.inr (gate_dot hv).symm⟩)
  · exact .inr (.inl ⟨.inl (congrArg hub (meeting_side hx hu (gate_dot hy ▸ hv))),
      .inr (gate_dot hy).symm⟩)
  · cases Point.dot.inj ((gate_dot hy).symm.trans (gate_dot hv))
    exact .inl (meeting_parallel hx hu)
  · exact (lt_asymm (level_gate (gate_dot hu ▸ hx)) (level_gate (gate_dot hy ▸ hv))).elim
  · exact .inr (.inr ⟨.inr (gate_dot hu).symm,.inr (gate_dot hv).symm⟩)
  · exact .inr (.inl ⟨.inr (gate_dot hx).symm,
      .inl (congrArg hub (meeting_side hy hv (gate_dot hx ▸ hu)))⟩)
  · exact (lt_asymm (level_gate (gate_dot hx ▸ hu)) (level_gate (gate_dot hv ▸ hy))).elim
  · cases Point.dot.inj ((gate_dot hx).symm.trans (gate_dot hu))
    left
    rw [P.symEq (dot _) (hub _),P.symEq (dot _) (hub _)]
    exact meeting_parallel hy hv
  · exact .inr (.inr ⟨.inr (gate_dot hu).symm,.inr (gate_dot hv).symm⟩)
  all_goals exact .inr (.inl ⟨.inr (gate_dot hx).symm,.inr (gate_dot hy).symm⟩)

theorem refine_pair [TopologicalSpace X] (A : Set (X × X)) (hA : IsClosed A) :
    ∃ w : X → X → Set X, (∀ x y, IsOpen (w x y)) ∧ (∀ x y, x ∈ w x y) ∧
      ∀ {x y u v}, (x,y) ∉ A → (u,v) ∈ A → u ∈ w x y → v ∈ w y x → False := by
  have h (x y : X) : ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
      ((x,y) ∉ A → U ×ˢ V ⊆ Aᶜ) := by
    by_cases hm : (x,y) ∈ A
    · exact ⟨_,_,isOpen_univ,isOpen_univ,mem_univ _,mem_univ _,fun k => (k hm).elim⟩
    obtain ⟨u,v,hu,hv,hx,hy,hsub⟩ := isOpen_prod_iff.mp hA.isOpen_compl x y hm
    exact ⟨_,_,hu,hv,hx,hy,fun _ => hsub⟩
  choose U V ho hp hi hj hv using h
  exact ⟨fun x y => U x y ∩ V y x, fun x y => (ho x y).inter (hp y x),
    fun x y => ⟨hi x y,hj y x⟩, fun {x y u v} hn hm hu hw =>
      hv x y hn (a := (u,v)) ⟨hu.1,hw.2⟩ hm⟩

theorem separate_core (d : I → I → ℕ) (o : I) :
    ∀ A B : Set (Point d × Point d), IsClosed A → IsClosed B → FlipClosed A → FlipClosed B →
      Disjoint A B → RectSep A B := by
  intro A B hA hB fA _ dj
  let P : Paint d := ⟨o,A,fA⟩
  obtain ⟨w,hw,iw,sw⟩ := refine_pair A hA
  obtain ⟨r,hr,ir,sr⟩ := refine_pair B hB
  refine ⟨fun x y => gate P x y ∩ (w x y ∩ r x y),
    fun x y => (gate_open P x y).inter ((hw x y).inter (hr x y)),
    fun x y => ⟨gate_mem P x y,iw x y,ir x y⟩,?_⟩
  rintro x y u v hxy huv ⟨a,hx,hu⟩ ⟨b,hy,hv⟩
  have ha := Set.disjoint_right.mp dj huv
  have hb := Set.disjoint_left.mp dj hxy
  rcases gate_meeting hx.1 hy.1 hu.1 hv.1 with he | hs | hs
  · exact ha (he.mp hxy)
  · apply sw ha hxy
    · exact hs.1.elim (fun h => h.symm ▸ iw u v) (fun h => h.symm ▸ hu.2.1)
    · exact hs.2.elim (fun h => h.symm ▸ iw v u) (fun h => h.symm ▸ hv.2.1)
  · apply sr hb huv
    · exact hs.1.elim (fun h => h.symm ▸ ir x y) (fun h => h.symm ▸ hx.2.2)
    · exact hs.2.elim (fun h => h.symm ▸ ir y x) (fun h => h.symm ▸ hy.2.2)

end

/-! ## Large families with fixed intersection -/

section

open Cardinal

variable {α β : Type} {μ : Cardinal.{0}}

theorem pick_class {s : Set α} (hs : μ < #s) (hm : ℵ₀ ≤ μ)
    (f : α → β) (hf : #β ≤ μ) :
    ∃ b t, t ⊆ s ∧ μ < #t ∧ ∀ x ∈ t, f x = b := by
  have reg := isRegular_succ hm
  obtain ⟨b,t,ht,hl,h⟩ := infinite_pigeonhole_set (s := s) (fun x => f x.val)
    (Order.succ μ) (Order.succ_le_iff.mpr hs) (hm.trans (Order.le_succ _))
      (by rw [reg.cof_ord]; exact Order.lt_succ_iff.mpr hf)
  exact ⟨b,t,ht,Order.succ_le_iff.mp hl,fun _ h' => h h'⟩

theorem small_sub {s t : Set α} (h : s ⊆ t) : #s ≤ #t :=
  mk_le_of_injective (Set.inclusion_injective h)

theorem small_biUnion {s : Set α} (hs : #s ≤ μ) (hm : ℵ₀ ≤ μ) (f : α → Set β)
    (h : ∀ a ∈ s, #(f a) ≤ μ) : #(⋃ a ∈ s, f a) ≤ μ := by
  refine (mk_biUnion_le f s).trans ?_
  exact (mul_le_mul' hs (ciSup_le' fun a : s => h a.val a.property)).trans (mul_eq_self hm).le

theorem small_union {s t : Set α} (hm : ℵ₀ ≤ μ) (hs : #s ≤ μ) (ht : #t ≤ μ) :
    #(s ∪ t : Set α) ≤ μ :=
  (mk_union_le s t).trans ((add_le_add hs ht).trans (add_eq_self hm).le)

theorem fin_small (s : Finset α) (hm : ℵ₀ ≤ μ) : #(s : Set α) ≤ μ :=
  (lt_aleph0_of_finite _).le.trans hm

theorem avoids {s t : Set α} (hs : μ < #s) (ht : #t ≤ μ) : ∃ a ∈ s, a ∉ t := by
  by_contra! h
  exact hs.not_ge ((small_sub h).trans ht)

theorem maximal_free (s : Set α) (r : α → α → Prop) (sym : ∀ i j, r i j → r j i) :
    ∃ t ⊆ s, t.Pairwise r ∧ ∀ a ∈ s, a ∉ t → ∃ b ∈ t, ¬r a b := by
  let M := {t : Set α | t ⊆ s ∧ t.Pairwise r}
  have hc (c : Set (Set α)) (h : c ⊆ M) (hc : IsChain (· ⊆ ·) c) :
      ∃ ub ∈ M, ∀ x ∈ c, x ⊆ ub := by
    refine ⟨⋃₀ c,⟨sUnion_subset (fun x hx => (h hx).1),?_⟩,fun x hx => subset_sUnion_of_mem hx⟩
    intro x hx y hy hxy
    obtain ⟨a,ha,hx⟩ := mem_sUnion.mp hx
    obtain ⟨b,hb,hy⟩ := mem_sUnion.mp hy
    rcases hc.total ha hb with k | k
    · exact (h hb).2 (k hx) hy hxy
    · exact (h ha).2 hx (k hy) hxy
  obtain ⟨t,ht,hmax⟩ := zorn_subset M hc
  refine ⟨t,ht.1,ht.2,?_⟩
  intro a ha hnot
  by_contra! h
  let _ : Std.Symm r := ⟨sym⟩
  exact hnot (hmax (y := insert a t) ⟨Set.insert_subset ha ht.1,
    ht.2.insert_of_symm fun b hb _ => h b hb⟩ (Set.subset_insert _ _) (mem_insert _ _))

def CoreAt (f : α → Finset β) (t : Set α) (R : Finset β) : Prop :=
  (∀ i ∈ t, R ⊆ f i) ∧
  ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∀ a ∈ f i, a ∈ f j → a ∈ R

theorem thin_fixed (hm : ℵ₀ ≤ μ) (n : ℕ) (s : Set α) (hs : μ < #s)
    (f : α → Finset β) (hsize : ∀ i ∈ s, (f i).card ≤ n) :
    ∃ t ⊆ s, μ < #t ∧ ∃ R, CoreAt f t R := by
  induction n generalizing f s with
  | zero =>
    refine ⟨s,Subset.rfl,hs,∅,fun _ _ => Finset.empty_subset _,?_⟩
    intro i hi j _ _ a ha _
    exact ((Finset.card_pos.mpr ⟨a,ha⟩).not_ge (hsize i hi)).elim
  | succ n ih =>
    obtain ⟨t,ht,hp,hmax⟩ := maximal_free s (fun i j => Disjoint (f i) (f j))
      (fun _ _ h => h.symm)
    rcases lt_or_ge μ #t with hbig | hsm
    · refine ⟨t,ht,hbig,∅,fun _ _ => Finset.empty_subset _,?_⟩
      exact fun _ hi _ hj hn _ ha hb => (Finset.disjoint_left.mp (hp hi hj hn) ha hb).elim
    let B := ⋃ i ∈ t, (f i : Set β)
    have hB : #B ≤ μ := small_biUnion hsm hm _ fun i _ => fin_small (f i) hm
    have hpiece (a : β) : μ < #{i ∈ s | a ∈ f i} → ∃ t ⊆ s, μ < #t ∧ ∃ R, CoreAt f t R := by
      intro hh
      obtain ⟨u,hu,hb,R,hr,hw⟩ := ih _ hh (fun i => (f i).erase a) (by
        intro i hi
        rw [Finset.card_erase_of_mem hi.2]
        exact Nat.sub_le_iff_le_add.mpr (hsize i hi.1))
      refine ⟨u,fun i hi => (hu hi).1,hb,insert a R,?_,?_⟩
      · intro i hi x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (hu hi).2
        · exact (Finset.mem_erase.mp (hr i hi hx)).2
      · intro i hi j hj hn x hx hy
        by_cases h : x = a
        · exact Finset.mem_insert.mpr (.inl h)
        exact Finset.mem_insert.mpr (.inr (hw i hi j hj hn x
          (Finset.mem_erase.mpr ⟨h,hx⟩) (Finset.mem_erase.mpr ⟨h,hy⟩)))
    by_cases e : ∃ a ∈ B, μ < #{i ∈ s | a ∈ f i}
    · obtain ⟨a,_,ha⟩ := e
      exact hpiece a ha
    push Not at e
    have small := small_biUnion hB hm (fun a => {i ∈ s | a ∈ f i}) e
    refine (hs.not_ge ((small_sub ?_).trans (small_union hm hsm small))).elim
    intro i hi
    by_cases h : i ∈ t
    · exact .inl h
    obtain ⟨j,hj,hnd⟩ := hmax i hi h
    obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp hnd
    exact .inr (mem_biUnion (mem_biUnion hj hb : a ∈ B) (show i ∈ {i ∈ s | a ∈ f i} from ⟨hi,ha⟩))

theorem thin_core (hm : ℵ₀ ≤ μ) {s : Set α} (hs : μ < #s) (f : α → Finset β) :
    ∃ t ⊆ s, μ < #t ∧ ∃ R, CoreAt f t R := by
  obtain ⟨n,u,hu,hb,hn⟩ := pick_class hs hm (fun i => (f i).card) (mk_le_aleph0.trans hm)
  obtain ⟨t,ht,hl,hr⟩ := thin_fixed hm n u hb f fun i hi => (hn i hi).le
  exact ⟨t,ht.trans hu,hl,hr⟩

end

/-! ## Finite partial assignments -/

section

open Cardinal

structure Scale (I : Type) [LinearOrder I] (μ : Cardinal.{0}) : Prop where
  inf : ℵ₀ ≤ μ
  large : μ < #I
  before : ∀ i : I, #(Iic i) ≤ μ

variable {I : Type} [LinearOrder I] {μ : Cardinal.{0}} {K : Type}

theorem Scale.all (L : Scale I μ) : μ < #(Set.univ : Set I) := by
  rw [mk_univ]; exact L.large

theorem Scale.above (L : Scale I μ) {s : Set I} (hs : μ < #s) (i : I) :
    ∃ x ∈ s, i < x := by
  obtain ⟨x,hx,he⟩ := avoids hs (L.before i)
  exact ⟨x,hx,lt_of_not_ge he⟩

theorem Scale.some (L : Scale I μ) : Nonempty I :=
  (aleph0_le_mk_iff.mp (L.inf.trans L.large.le)).nonempty

theorem Scale.bound (L : Scale I μ) {s : Set I} (hs : #s ≤ μ) :
    ∃ a : I, ∀ i ∈ s, i < a := by
  have h := small_biUnion hs L.inf Iic fun i _ => L.before i
  obtain ⟨a,_,ha⟩ := avoids L.all h
  exact ⟨a,fun i hi => lt_of_not_ge fun le => ha (mem_biUnion hi le)⟩

theorem CoreAt.avoid {f : I → Finset K} {t : Set I} {R : Finset K}
    (h : CoreAt f t R) (L : Scale I μ) {s : Set K} (hs : #s ≤ μ) :
    ∃ a : I, ∀ i ∈ t, a < i → ∀ k ∈ f i, k ∈ s → k ∈ R := by
  let B (k : K) := {i ∈ t | k ∈ f i ∧ k ∉ R}
  have small (k : K) (_ : k ∈ s) : #(B k) ≤ μ := by
    have hh : (B k).Subsingleton := by
      rintro i ⟨hi,hik,hn⟩ j ⟨hj,hjk,_⟩
      exact by_contra fun ne => hn (h.2 i hi j hj ne k hik hjk)
    have _ := hh.finite.to_subtype
    exact (lt_aleph0_of_finite _).le.trans L.inf
  obtain ⟨a,ha⟩ := L.bound (small_biUnion hs L.inf B small)
  refine ⟨a, fun i hi hlt k hk hs' => ?_⟩
  by_contra hn
  exact hlt.not_gt (ha i (mem_biUnion hs' (show i ∈ B k from ⟨hi,hk,hn⟩)))

abbrev Bits := Prop × Prop

structure Signature (K : Type) where
  dom : Finset K
  val : K → Bits

def Fits (a b : Signature K) : Prop :=
  ∀ k ∈ a.dom, k ∈ b.dom → a.val k = b.val k

theorem fits_anti {s : Set (Signature K)}
    (hp : s.Pairwise fun a b => ¬ Fits a b) : #s ≤ ℵ₀ := by
  by_contra! h
  obtain ⟨t,ht,hb,R,_,hcore⟩ := thin_core le_rfl h Signature.dom
  obtain ⟨q,u,hu,hc,he⟩ := pick_class hb le_rfl
    (fun a => fun i : R => a.val i.val) mk_le_aleph0
  have hne : Infinite u := aleph0_le_mk_iff.mp hc.le
  obtain ⟨i,j,hij⟩ := exists_pair_ne u
  have hn : i.val ≠ j.val := fun h => hij (Subtype.ext h)
  apply hp (ht (hu i.property)) (ht (hu j.property)) hn
  intro k hi hj
  have hk := hcore _ (hu i.property) _ (hu j.property) hn k hi hj
  exact congrFun ((he i i.property).trans (he j j.property).symm) ⟨k,hk⟩

inductive Key (X : Type)
  | read (c : Test X) (i : X)
  | diag (c : Test X)
  | edge (c : Test X)

def Key.unary : Key I → I → Prop
  | .read c i, x => c.ev x i
  | .diag c, x => c.ev x x
  | .edge _, _ => False

def Key.bits : Key I → I → I → Bits
  | .read c i, x, y => (c.ev x i,c.ev y i)
  | .diag c, x, y => (c.ev x x,c.ev y y)
  | .edge c, x, y => (c.ev x y,c.ev x y)

omit [LinearOrder I] in
theorem Key.fixed {k : Key I} {x y : I} (h : k.unary x = k.unary y) :
    (k.bits x y).1 = (k.bits x y).2 := by
  cases k with
  | read | diag => exact h
  | edge => rfl

def keys (F : Finset (Probe I)) : Finset (Key I) :=
  F.biUnion fun t => {.read t.1 t.2,.diag t.1,.edge t.1}

def nodes (F : Finset (Probe I)) (x y : I) : Finset I :=
  insert x (insert y (F.image Prod.snd))

structure Edge (I : Type) [LinearOrder I] where
  x : I
  y : I
  lt : x < y

variable (F : I → I → Finset (Probe I))

def Edge.dataKeys (e : Edge I) : Finset (Key I) := keys (F e.x e.y)
def Edge.T (e : Edge I) : Finset I := nodes (F e.x e.y) e.x e.y
def Edge.out (e : Edge I) (k : Key I) : Bits := k.bits e.x e.y

def Rich (μ : Cardinal.{0}) (s : Signature (Key I)) : Prop :=
  ∃ R : Finset I, ∀ a : I, ∀ B : Set (Key I), #B ≤ μ →
    ∃ e : Edge I, a < e.x ∧
      (∀ i ∈ e.T F, i ≤ a → i ∈ R) ∧
      (∀ k ∈ e.dataKeys F, k ∈ B → k ∈ s.dom) ∧
      ∀ k ∈ s.dom, e.out k = s.val k

end

/-! ## Matching the signatures in opposite order -/

section

open Cardinal

variable {I : Type} [LinearOrder I] {μ : Cardinal.{0}}
variable (F : I → I → Finset (Probe I))

theorem rich_on (L : Scale I μ) {V : Set I} (hv : μ < #V) {H : Set (Key I)}
    (hV : ∀ x ∈ V, ∀ y ∈ V, ∀ k ∈ H, k.unary x = k.unary y) :
    ∃ s, Rich F μ s ∧ ∀ k ∈ s.dom, k ∈ H → (s.val k).1 = (s.val k).2 := by
  have ini (i : I) : ∃ e : Edge I, i < e.x ∧ e.x ∈ V ∧ e.y ∈ V := by
    obtain ⟨x,hx,hix⟩ := L.above hv i
    obtain ⟨y,hy,hxy⟩ := L.above hv x
    exact ⟨⟨x,y,hxy⟩,hix,hx,hy⟩
  choose e he hx hy using ini
  obtain ⟨u,_,hu,R,hR⟩ := thin_core L.inf L.all (fun i => (e i).T F)
  obtain ⟨v,hvu,hv',D,hD⟩ := thin_core L.inf hu (fun i => (e i).dataKeys F)
  obtain ⟨_,w,hwv,hw,hwc⟩ := pick_class hv' L.inf (fun i => fun k : D => (e i).out k)
    (mk_le_aleph0.trans L.inf)
  obtain ⟨j,hj,_⟩ := L.above hw L.some.some
  refine ⟨⟨D,(e j).out⟩,⟨R,?_⟩,?_⟩
  · intro a B hB
    obtain ⟨b,hb⟩ := hR.avoid L (L.before a)
    obtain ⟨c,hc⟩ := hD.avoid L hB
    obtain ⟨i,hi,hlt⟩ := L.above hw (max a (max b c))
    obtain ⟨hai,hbi,hci⟩ := And.imp_right max_lt_iff.mp (max_lt_iff.mp hlt)
    refine ⟨e i,hai.trans (he i),hb i (hvu (hwv hi)) hbi,hc i (hwv hi) hci,?_⟩
    intro k hk
    exact congrFun ((hwc i hi).trans (hwc j hj).symm) ⟨k,hk⟩
  · intro k _ hk
    exact Key.fixed (hV _ (hx j) _ (hy j) k hk)

def Opposite (a b : Signature (Key I)) : Prop :=
  ∀ k ∈ a.dom, k ∈ b.dom →
    (a.val k).1 = (b.val k).2 ∧ (a.val k).2 = (b.val k).1

/-- A countable maximal antichain only mentions countably many unary tests.
On a set larger than the continuum, we can find two large families whose
shared values match even after exchanging the roles of the two ends. -/
theorem opposite_rich (L : Scale I μ) (hc : 𝔠 ≤ μ) :
    ∃ s t, Rich F μ s ∧ Rich F μ t ∧ Opposite s t := by
  obtain ⟨M,hM,ha,hmax⟩ := maximal_free {s | Rich F μ s} (fun s t => ¬Fits s t)
    (by
      intro a b h k
      exact h fun i hi hj => (k i hj hi).symm)
  let H := ⋃ s ∈ M, (s.dom : Set (Key I))
  have hH : #H ≤ ℵ₀ := small_biUnion (fits_anti ha) le_rfl _ fun _ _ => fin_small _ le_rfl
  have hC : #(Set H) ≤ μ := by
    rw [mk_set]
    exact (power_le_power_left two_ne_zero hH).trans (two_power_aleph0.le.trans hc)
  obtain ⟨_,V,_,hV,ht⟩ := pick_class L.all L.inf
    (fun i : I => {k : H | k.val.unary i}) hC
  have same : ∀ x ∈ V, ∀ y ∈ V, ∀ k ∈ H, k.unary x = k.unary y := by
    intro x hx y hy k hk
    exact congrFun ((ht x hx).trans (ht y hy).symm) ⟨k,hk⟩
  obtain ⟨s,hs,hfix⟩ := rich_on F L hV same
  have ht' : ∃ t ∈ M, Fits s t := by
    by_cases h : s ∈ M
    · exact ⟨s,h,fun _ _ _ => rfl⟩
    obtain ⟨t,ht',hnot⟩ := hmax s hs h
    exact ⟨t,ht',not_not.mp hnot⟩
  obtain ⟨t,ht',hfit⟩ := ht'
  refine ⟨s,t,hs,hM ht',?_⟩
  intro k hk hl
  have he := hfix k hk (mem_biUnion ht' hl)
  rw [← hfit k hk hl]
  exact ⟨he,he.symm⟩

end

/-! ## Programming a matrix of ranks -/

section

open Cardinal

variable {I J : Type} [LinearOrder I] {μ : Cardinal.{0}}

def Blocks (I C : Type) [LinearOrder I] (paint : I → I → C) : Prop :=
  ∀ (X : I → Finset I), (∀ i, ∀ x ∈ X i, i < x) →
    ∀ t : C, ∃ i j, i < j ∧ ∀ x ∈ X i, ∀ y ∈ X j, x < y ∧ paint x y = t

def Ranks (d : I → I → ℕ) : Prop :=
  ∀ (X : I → Finset I), (∀ i, ∀ x ∈ X i, i < x) →
    ∀ (a b c e : I → I) (m : I → ℕ), ∃ i j, i < j ∧ m i = m j ∧
      ∀ x ∈ X i, ∀ y ∈ X j,
        d x y = if (x = a i ∧ y = e j) ∨ (x = b i ∧ y = c j) then m i + 1 else 0

abbrev Window (J : Type) := Finset J × Finset J
abbrev Program (J : Type) := ℕ × Window J × Window J × Window J × Window J

theorem prog_small (hc : #J = μ) (hm : ℵ₀ ≤ μ) : #(Program J) ≤ μ := by
  have _ : Infinite J := aleph0_le_mk_iff.mp (hc ▸ hm)
  simp only [Program, Window, mk_prod, lift_id, mk_nat, mk_finset_of_infinite, hc,
    mul_eq_self hm]
  exact (mul_le_mul' hm le_rfl).trans (mul_eq_self hm).le

def reads (f : I ↪ Set J) (w : Window J) (i : I) : Prop :=
  w.1.filter (· ∈ f i) = w.2

omit [LinearOrder I] in
theorem window_for (f : I ↪ Set J) (X : Finset I) (x : I) :
    ∃ w, ∀ i ∈ X, reads f w i ↔ i = x := by
  by_cases hn : Nonempty J
  · let _ := hn
    have sep (i : I) : ∃ a : J, (a ∈ f i ↔ a ∈ f x) → i = x := by
      by_contra! h
      have eq := f.injective (Set.ext (fun a => (h a).1))
      exact (h hn.some).2 eq
    choose g hg using sep
    let u := X.image g
    refine ⟨(u,u.filter (· ∈ f x)),?_⟩
    intro i hi
    constructor
    · intro h
      have hg' : g i ∈ u := Finset.mem_image_of_mem _ hi
      have eq : u.filter (· ∈ f i) = u.filter (· ∈ f x) := h
      apply hg
      simpa only [Finset.mem_filter,hg',true_and] using
        (show g i ∈ u.filter (· ∈ f i) ↔ g i ∈ u.filter (· ∈ f x) by rw [eq])
    · rintro rfl
      rfl
  · refine ⟨(∅,∅),fun i _ => ?_⟩
    have h : i = x := f.injective (Set.ext fun a => (hn ⟨a⟩).elim)
    simp [reads,h]

def runProg (f : I ↪ Set J) (p : Program J) (x y : I) : ℕ :=
  if (reads f p.2.1 x ∧ reads f p.2.2.2.2 y) ∨
     (reads f p.2.2.1 x ∧ reads f p.2.2.2.1 y) then p.1 + 1 else 0

theorem make_ranks (L : Scale I μ) (hc : #J = μ) (f : I ↪ Set J)
    (P : I → I → Program J) (hP : Blocks I (Program J) P) :
    ∃ d : I → I → ℕ, (∀ i j, d i j = d j i) ∧ Ranks d := by
  let d := fun x y => runProg f (P (min x y) (max x y)) (min x y) (max x y)
  refine ⟨d,fun i j => by dsimp [d]; rw [min_comm,max_comm],?_⟩
  intro X hx a b c e m
  choose A ha using fun i => window_for f (X i) (a i)
  choose B hb using fun i => window_for f (X i) (b i)
  choose C he using fun i => window_for f (X i) (c i)
  choose D hd using fun i => window_for f (X i) (e i)
  let prog := fun i => (m i,A i,B i,C i,D i)
  obtain ⟨t,s,_,hs,ht⟩ := pick_class L.all L.inf prog (prog_small hc L.inf)
  choose r hr hri using L.above hs
  obtain ⟨i,j,_,h⟩ := hP (fun i => insert (r i) (X (r i))) (by
    intro i x hxi
    rcases Finset.mem_insert.mp hxi with rfl | hxi
    · exact hri i
    · exact (hri i).trans (hx _ x hxi)) t
  have hp (k : I) : (m (r k),A (r k),B (r k),C (r k),D (r k)) = t := ht _ (hr k)
  have heq := (hp i).trans (hp j).symm
  simp only [Prod.mk.injEq] at heq
  have ord : r i < r j := (h _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_self ..)).1
  refine ⟨r i,r j,ord,heq.1,?_⟩
  intro x hxi y hyj
  obtain ⟨hxy,ht'⟩ := h x (Finset.mem_insert_of_mem hxi) y (Finset.mem_insert_of_mem hyj)
  dsimp [d]
  rw [min_eq_left hxy.le,max_eq_right hxy.le,ht',← hp i]
  simp only [runProg,ha _ x hxi,hb _ x hxi,heq.2.2.2.1,heq.2.2.2.2,he _ y hyj,hd _ y hyj]

end

/-! ## The crossing property -/

section

open Cardinal

variable {I : Type} [LinearOrder I] {μ : Cardinal.{0}}
variable {F : I → I → Finset (Probe I)} {s t : Signature (Key I)}
variable {d : I → I → ℕ}

def MatchKeys (F : I → I → Finset (Probe I)) (u v : Edge I) : Prop :=
  ∀ k ∈ u.dataKeys F, k ∈ v.dataKeys F →
    (u.out k).1 = (v.out k).2 ∧ (u.out k).2 = (v.out k).1

def PartnersOnly (F : I → I → Finset (Probe I)) (d : I → I → ℕ) (u v : Edge I) : Prop :=
  ∀ p ∈ u.T F, ∀ q ∈ v.T F, (d u.x v.y ≤ d p q ∨ d u.y v.x ≤ d p q) →
    (p = u.x ∧ q = v.y) ∨ (p = u.y ∧ q = v.x)

omit [LinearOrder I] in
theorem keys_of_probe {H : Finset (Probe I)} {c : Test I} {p : I} (hp : (c,p) ∈ H) :
    Key.read c p ∈ keys H ∧ Key.diag c ∈ keys H ∧ Key.edge c ∈ keys H :=
  ⟨Finset.mem_biUnion.mpr ⟨_,hp,by simp⟩,Finset.mem_biUnion.mpr ⟨_,hp,by simp⟩,
    Finset.mem_biUnion.mpr ⟨_,hp,by simp⟩⟩

theorem node_of_probe {e : Edge I} {c : Test I} {p : I}
    (hp : (c,p) ∈ F e.x e.y) : p ∈ e.T F :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd hp))

theorem match_gives_cross (u v : Edge I) (hk : MatchKeys F u v) (hr : PartnersOnly F d u v) :
    Compatible d u.x v.y (F u.x u.y) (F v.x v.y) ∧
    Compatible d u.y v.x (F u.x u.y) (F v.x v.y) := by
  constructor
  · intro c p q hp hq hg
    rcases hg with rfl | hg
    · exact (hk (.read c p) (keys_of_probe hp).1 (keys_of_probe hq).1).1
    rcases hr p (node_of_probe hp) q (node_of_probe hq) (.inl hg) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (hk (.diag c) (keys_of_probe hp).2.1 (keys_of_probe hq).2.1).1
    · rw [c.symm v.y v.x]
      exact (hk (.edge c) (keys_of_probe hp).2.2 (keys_of_probe hq).2.2).1
  · intro c p q hp hq hg
    rcases hg with rfl | hg
    · exact (hk (.read c p) (keys_of_probe hp).1 (keys_of_probe hq).1).2
    rcases hr p (node_of_probe hp) q (node_of_probe hq) (.inr hg) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [c.symm u.y u.x]
      exact (hk (.edge c) (keys_of_probe hp).2.2 (keys_of_probe hq).2.2).2
    · exact (hk (.diag c) (keys_of_probe hp).2.1 (keys_of_probe hq).2.1).2

theorem rich_blocks (L : Scale I μ) (hs : Rich F μ s) (ht : Rich F μ t) (hop : Opposite s t) :
    ∃ (R : Finset I) (u v : I → Edge I),
      (∀ i, i < (u i).x ∧ i < (v i).x) ∧
      (∀ i, ∀ p ∈ (u i).T F ∪ (v i).T F, p ≤ i → p ∈ R) ∧
      ∀ i j, i < j → MatchKeys F (u i) (v j) := by
  obtain ⟨R,hR⟩ := hs
  obtain ⟨S,hS⟩ := ht
  choose u hu huR huK hsu using fun i => hR i t.dom (fin_small t.dom L.inf)
  let used (j : I) := ⋃ i ∈ Iic j, ((u i).dataKeys F : Set (Key I))
  have hb (j) : #(used j) ≤ μ := small_biUnion (L.before j) L.inf _ fun _ _ => fin_small _ L.inf
  choose v hv hvS hvK htv using fun j => hS j (used j) (hb j)
  refine ⟨R ∪ S,u,v,fun i => ⟨hu i,hv i⟩,?_,?_⟩
  · intro i p h hp
    rcases Finset.mem_union.mp h with hm | hm
    · exact Finset.mem_union_left _ (huR i p hm hp)
    · exact Finset.mem_union_right _ (hvS i p hm hp)
  · intro i j hij k hk hl
    have htk := hvK j k hl (mem_biUnion (show i ∈ Iic j from hij.le) hk)
    have hsk := huK i k hk htk
    rw [hsu i k hsk,htv j k htk]
    exact hop _ hsk htk

omit [LinearOrder I] in
theorem bound_ranks (d : I → I → ℕ) (R X : Finset I) :
    ∃ m : ℕ, ∀ p ∈ R, ∀ q ∈ X, d p q ≤ m := by
  obtain ⟨m,hm⟩ := ((R ×ˢ X).finite_toSet.image (fun x => d x.1 x.2)).bddAbove
  exact ⟨m,fun p hp q hq => hm (show d p q ∈ _ from
    ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,rfl⟩)⟩

theorem nodes_mem (F : I → I → Finset (Probe I)) (e : Edge I) :
    e.x ∈ e.T F ∧ e.y ∈ e.T F := by simp [Edge.T,nodes]

theorem crossing_of_ranks (L : Scale I μ) (hc : 𝔠 ≤ μ)
    (sym : ∀ x y, d x y = d y x) (H : Ranks d) : Crossing d := by
  intro F
  obtain ⟨s,t,hs,ht,hop⟩ := opposite_rich F L hc
  obtain ⟨R,u,v,hlt,hr,hk⟩ := rich_blocks L hs ht hop
  let all (i : I) := (u i).T F ∪ (v i).T F
  let X (i : I) := (all i).filter (i < ·)
  choose m hm using fun i => bound_ranks d R (all i)
  obtain ⟨i,j,hij,he,h⟩ := H X (fun _ _ hx => (Finset.mem_filter.mp hx).2)
    (fun i => (u i).x) (fun i => (u i).y) (fun j => (v j).x) (fun j => (v j).y) m
  have hix : (u i).x ∈ X i := Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (nodes_mem F _).1,(hlt i).1⟩
  have hiy : (u i).y ∈ X i := Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (nodes_mem F _).2,(hlt i).1.trans (u i).lt⟩
  have hjx : (v j).x ∈ X j := Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ (nodes_mem F _).1,(hlt j).2⟩
  have hjy : (v j).y ∈ X j := Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ (nodes_mem F _).2,(hlt j).2.trans (v j).lt⟩
  have hxy : d (u i).x (v j).y = m i + 1 := by simpa using h _ hix _ hjy
  have hyx : d (u i).y (v j).x = m i + 1 := by simpa using h _ hiy _ hjx
  refine ⟨_,_,_,_,(u i).lt,(v j).lt,match_gives_cross _ _ (hk i j hij) ?_⟩
  intro p hp q hq ho
  rw [hxy,hyx,or_self] at ho
  have hpi : p ∈ all i := Finset.mem_union_left _ hp
  have hqj : q ∈ all j := Finset.mem_union_right _ hq
  have hip : i < p := by
    by_contra! he'
    have hb := hm j p (hr i p hpi he') q hqj
    omega
  have hjq : j < q := by
    by_contra! he'
    have hb := hm i q (hr j q hqj he') p hpi
    rw [sym q p] at hb
    omega
  rw [h _ (Finset.mem_filter.mpr ⟨hpi,hip⟩) _ (Finset.mem_filter.mpr ⟨hqj,hjq⟩)] at ho
  split at ho
  · assumption
  · omega

end

/-! ## Regular initial segments and closure points -/

section

open Cardinal

variable {I J : Type} [LinearOrder I] [LinearOrder J] {μ : Cardinal.{0}}

structure Short (J : Type) [LinearOrder J] (μ : Cardinal.{0}) : Prop where
  size : #J = μ
  before : ∀ j : J, #(Iio j) < μ
  bound : ∀ s : Set J, #s < μ → ∃ j, ∀ i ∈ s, i < j

theorem small_initial {c : Cardinal.{0}} (x : c.ord.ToType) : #(Iio x) < c := by
  simpa only [mk_ord_toType] using mk_Iio_lt x (by rw [mk_ord_toType,Ordinal.type_toType])

theorem scale_succ (hm : ℵ₀ ≤ μ) : Scale (Order.succ μ).ord.ToType μ := by
  refine ⟨hm, by rw [mk_ord_toType]; exact Order.lt_succ _,?_⟩
  intro x
  have hb := Order.lt_succ_iff.mp (small_initial x)
  have h : Iic x ⊆ Iio x ∪ ({x} : Set _) := fun y h' => lt_or_eq_of_le (show y ≤ x from h')
  exact (small_sub h).trans (small_union hm hb (mk_le_aleph0.trans hm))

theorem short_cof (hJ : #J = μ) (hc : Order.cof J = μ) (hl : ∀ j : J, #(Iio j) < μ) :
    Short J μ := by
  refine ⟨hJ,hl,?_⟩
  intro S hs
  by_contra! h
  exact hs.not_ge (hc ▸ Order.cof_le (α := J) (s := S) h)

theorem short_nat : Short ℕ ℵ₀ :=
  short_cof mk_nat Order.cof_nat fun _ => lt_aleph0_of_finite _

theorem short_ord (hr : μ.IsRegular) : Short μ.ord.ToType μ :=
  short_cof (mk_ord_toType _) ((Ordinal.cof_toType _).trans hr.cof_ord) small_initial

theorem Scale.bigger {B : Type} (L : Scale I μ) (f : B → I) (h : #B ≤ μ) :
    ∃ a : I, ∀ x, f x < a := by
  obtain ⟨a,ha⟩ := L.bound ((mk_range_le (f := f)).trans h)
  exact ⟨a,fun x => ha _ ⟨x,rfl⟩⟩

theorem Scale.next (L : Scale I μ) (i : I) : ∃ j, i < j := by
  obtain ⟨j,_,hj⟩ := L.above L.all i
  exact ⟨j,hj⟩

theorem Scale.above_set (L : Scale I μ) {s : Set I} (hs : #s ≤ μ) (p : I → I) :
    ∃ a : I, ∀ x ∈ s, p x < a := by
  obtain ⟨a,ha⟩ := L.bigger (fun x : s => p x.val) hs
  exact ⟨a,fun x hx => ha ⟨x,hx⟩⟩

/-- Cofinality at least μ, in the strict form used at limit stages. -/
def High (μ : Cardinal.{0}) (δ : I) : Prop :=
  ∀ s : Set I, s ⊆ Iio δ → #s < μ → ∃ b < δ, ∀ x ∈ s, x < b

theorem High.below {δ : I} (h : High μ δ) (hm : ℵ₀ ≤ μ) : ∃ x, x < δ := by
  obtain ⟨x,hx,_⟩ := h ∅ (empty_subset _) ((lt_aleph0_of_finite _).trans_le hm)
  exact ⟨x,hx⟩

theorem High.between {δ x : I} (h : High μ δ) (hm : ℵ₀ ≤ μ) (hx : x < δ) :
    ∃ y, x < y ∧ y < δ := by
  obtain ⟨y,hy,h⟩ := h {x} (Set.singleton_subset_iff.mpr hx)
    ((lt_aleph0_of_finite _).trans_le hm)
  exact ⟨y,h x rfl,hy⟩

theorem High.bound {B : Type} {δ : I} (h : High μ δ) (hb : #B < μ) (f : B → I)
    (hf : ∀ i, f i < δ) : ∃ b < δ, ∀ i, f i < b := by
  obtain ⟨x,hx,h⟩ := h (Set.range f) (Set.range_subset_iff.mpr hf) (mk_range_le.trans_lt hb)
  exact ⟨x,hx,fun i => h _ ⟨i,rfl⟩⟩

/-- It suffices to use the club of closure points of a single function. -/
def Closes (δ : I) (f : I → I) : Prop := ∀ x < δ, f x < δ

def Frequent (S : Set I) : Prop :=
  ∀ f : I → I, ∃ δ ∈ S, Closes δ f

def Labels (μ : Cardinal.{0}) {C : Type} (lab : I → C) : Prop :=
  ∀ c, Frequent {δ | High μ δ ∧ lab δ = c}

theorem upper_chain [WellFoundedLT J] (L : Scale I μ) (D : Short J μ) (f : I → I) :
    ∃ g : J → I, ∀ i j, i < j → ∀ x ≤ g i, max (g i) (f x) < g j := by
  have step (j : J) (prev : Iio j → I) :
      ∃ a : I, ∀ i : Iio j, ∀ x ≤ prev i, max (prev i) (f x) < a := by
    choose b hb using fun i : Iio j =>
      L.above_set (L.before (prev i)) (fun x => max (prev i) (f x))
    obtain ⟨a,ha⟩ := L.bigger b (D.before j).le
    exact ⟨a,fun i x hx => (hb i x hx).trans (ha i)⟩
  choose pick hp using step
  let step' (j : J) (recFn : ∀ i : J, i < j → I) :=
    pick j fun i => recFn i.val i.property
  let g : J → I := wellFounded_lt.fix (C := fun _ : J => I) step'
  refine ⟨g,?_⟩
  intro i j hij x hx
  have he : g j = pick j (fun k => g k.val) := WellFounded.fix_eq _ _ _
  rw [he]
  exact hp j (fun k => g k.val) ⟨i,hij⟩ x hx

theorem freq_high [WellFoundedLT I] [WellFoundedLT J] (L : Scale I μ)
    (D : Short J μ) : Frequent {δ : I | High μ δ} := by
  intro f
  obtain ⟨g,hg⟩ := upper_chain L D f
  let S := {a : I | ∀ j, g j < a}
  have hn : S.Nonempty := L.bigger g D.size.le
  let δ := wellFounded_lt.min S hn
  have hub : ∀ j, g j < δ := wellFounded_lt.min_mem S hn
  have coz (x : I) (hx : x < δ) : ∃ j, x ≤ g j := by
    by_contra! h
    exact wellFounded_lt.not_lt_min S (show x ∈ S from h) hx
  refine ⟨δ,?_,?_⟩
  · change High μ δ
    intro s hs hsmall
    choose e he using fun x : s => coz x.val (hs x.property)
    obtain ⟨j,hj⟩ := D.bound (Set.range e) (mk_range_le.trans_lt hsmall)
    refine ⟨g j,hub _,?_⟩
    intro x hx
    have ha := hg _ _ (hj _ ⟨⟨x,hx⟩,rfl⟩) x (he ⟨x,hx⟩)
    exact (he ⟨x,hx⟩).trans_lt (max_lt_iff.mp ha).1
  · intro x hx
    obtain ⟨i,hi⟩ := coz x hx
    obtain ⟨j,hj⟩ := D.bound {i} ((lt_aleph0_of_finite _).trans_le L.inf)
    exact (max_lt_iff.mp (hg i j (hj i rfl) x hi)).2.trans (hub _)

end

/-! ## Splitting the stationary sets -/

section

open Cardinal

variable {I J C : Type} [LinearOrder I] {μ : Cardinal.{0}}

theorem Frequent.mono {S T : Set I} (h : Frequent S) (hs : S ⊆ T) : Frequent T := by
  intro f
  obtain ⟨δ,hδ,hf⟩ := h f
  exact ⟨δ,hs hδ,hf⟩

theorem Frequent.and_close {S : Set I} (h : Frequent S) (g : I → I) :
    Frequent {δ ∈ S | Closes δ g} := by
  intro f
  obtain ⟨δ,hδ,hf⟩ := h fun x => max (g x) (f x)
  exact ⟨δ,⟨hδ,fun x hx => (max_lt_iff.mp (hf x hx)).1⟩,
    fun x hx => (max_lt_iff.mp (hf x hx)).2⟩

theorem Frequent.fiber {S : Set I} (h : Frequent S) (L : Scale I μ)
    (lab : I → C) (hc : #C ≤ μ) :
    ∃ c, Frequent {δ ∈ S | lab δ = c} := by
  by_contra! hn
  have hbad (c : C) : ∃ f : I → I, ∀ δ ∈ S, lab δ = c → ¬ Closes δ f := by
    have k := hn c
    unfold Frequent at k
    push Not at k
    obtain ⟨f,hf⟩ := k
    exact ⟨f,fun δ hd he => hf δ ⟨hd,he⟩⟩
  choose f hf using hbad
  choose g hg using fun x => L.bigger (fun c => f c x) hc
  obtain ⟨δ,hs,hg'⟩ := h g
  exact hf (lab δ) δ hs rfl fun i hi => (hg i _).trans (hg' i hi)

theorem Frequent.beyond {S : Set I} (h : Frequent S) (L : Scale I μ)
    (hS : ∀ δ ∈ S, High μ δ) (a : I) : ∃ δ ∈ S, a < δ := by
  obtain ⟨δ,hs,hf⟩ := h fun _ => a
  obtain ⟨x,hx⟩ := (hS δ hs).below L.inf
  exact ⟨δ,hs,hf x hx⟩

theorem Frequent.after {S : Set I} (h : Frequent S) (L : Scale I μ)
    (hS : ∀ δ ∈ S, High μ δ) (a : I) : Frequent {δ ∈ S | a < δ} := by
  intro f
  obtain ⟨δ,⟨hs,hf⟩,ha⟩ := (h.and_close f).beyond L (fun δ hd => hS δ hd.1) a
  exact ⟨δ,⟨hs,ha⟩,hf⟩

/-- A weak pressing-down lemma, with a cofinal bounded preimage. -/
theorem Frequent.press {S : Set I} (h : Frequent S) (g : I → I)
    (hg : ∀ δ ∈ S, g δ < δ) :
    ∃ a : I, ∀ b : I, ∃ δ ∈ S, b < δ ∧ g δ ≤ a := by
  by_contra! hn
  choose f hf using hn
  obtain ⟨δ,hs,hd⟩ := h f
  exact (lt_irrefl _) (hf (g δ) δ hs (hd _ (hg δ hs)))

theorem numbering (L : Scale I μ) (hc : #J = μ) :
    ∃ e : I → I → J, ∀ y, Set.InjOn (e y) (Iio y) := by
  have h (y : I) : #(Iio y) ≤ #J := (small_sub Iio_subset_Iic_self).trans
    ((L.before y).trans hc.ge)
  let f := fun y => Classical.choice ((Cardinal.le_def _ _).mp (h y))
  have _ : Nonempty J := (aleph0_le_mk_iff.mp (L.inf.trans hc.ge)).nonempty
  refine ⟨fun y x => if hy : x ∈ Iio y then f y ⟨x,hy⟩ else Classical.arbitrary J,?_⟩
  intro y a ha b hb h'
  simp only [dif_pos ha,dif_pos hb] at h'
  exact congrArg Subtype.val ((f y).injective h')

/-- Ulam's matrix argument gives as many disjoint stationary level sets as
needed. We apply it twice, on two different successor cardinals. -/
theorem split_levels [WellFoundedLT I] [LinearOrder J] [WellFoundedLT J]
    [Nonempty C] (L : Scale I μ) (D : Short J μ) (hc : #C ≤ μ) :
    ∃ lab : I → C, Labels μ lab := by
  obtain ⟨e,he⟩ := numbering L D.size
  have h (a : I) : ∃ j : J, Frequent {δ : I | (High μ δ ∧ a < δ) ∧ e δ a = j} :=
    ((freq_high L D).after L (fun _ h => h) a).fiber L (fun δ => e δ a) D.size.le
  choose p hp using h
  obtain ⟨j,s,_,hs,hp'⟩ := pick_class L.all L.inf p D.size.le
  obtain ⟨r⟩ := (Cardinal.le_def _ _).mp (hc.trans hs.le)
  let S (c : C) := {δ : I | (High μ δ ∧ (r c).val < δ) ∧ e δ (r c).val = j}
  have hS (c : C) : Frequent (S c) := by
    simpa only [hp' _ (r c).property] using hp (r c).val
  let lab (δ : I) := if h : ∃ c, δ ∈ S c then h.choose else Classical.arbitrary C
  refine ⟨lab,fun c => (hS c).mono ?_⟩
  intro δ hδ
  refine ⟨hδ.1.1,?_⟩
  have ex : ∃ c, δ ∈ S c := ⟨c,hδ⟩
  have hd := ex.choose_spec
  dsimp only [lab]
  rw [dif_pos ex]
  exact r.injective (Subtype.ext (he δ hd.1.2 hδ.1.2 (hd.2.trans hδ.2.symm)))

end

/-! ## Walks with a common intermediate point -/

section

open Cardinal

variable {I J : Type} [LinearOrder I] [LinearOrder J] {μ : Cardinal.{0}}

structure Walking (I : Type) [LinearOrder I] (μ : Cardinal.{0}) where
  path : I → I → List I
  first : ∀ {x y}, x < y → ∃ l, path x y = y :: l
  split : ∀ {δ y}, High μ δ → δ < y → ∃ b < δ, ∀ x, b < x → x < δ →
    path x y = path δ y ++ path x δ

theorem paths_exist [WellFoundedLT I]
    (jump : I → I → I) (lo : ∀ x y, x < y → x ≤ jump x y)
    (hi : ∀ x y, x < y → jump x y < y)
    (stable : ∀ δ y, High μ δ → δ < y → ∃ b < δ, ∀ x, b < x → x < δ →
      jump x y = jump δ y) : Nonempty (Walking I μ) := by
  let go (x y : I) (prev : ∀ i : I, i < y → List I) :=
    if h : x < y then y :: prev (jump x y) (hi x y h) else []
  let path (x : I) := wellFounded_lt.fix (C := fun _ : I => List I) (go x)
  have eq (x y : I) : path x y =
      if x < y then y :: path x (jump x y) else [] := by
    have he : path x y = go x y (fun i _ => path x i) := WellFounded.fix_eq _ _ _
    rw [he]
    simp only [go,dite_eq_ite]
  have step (x y : I) (h : x < y) : path x y = y :: path x (jump x y) := by
    rw [eq,if_pos h]
  refine ⟨path,fun h => ⟨_,step _ _ h⟩,?_⟩
  intro δ y hδ hy
  induction y using (wellFounded_lt (α := I)).induction with
  | h y ih =>
    obtain ⟨a,ha,hs⟩ := stable δ y hδ hy
    rcases lt_or_eq_of_le (lo _ _ hy) with ht | he
    · obtain ⟨b,hb,hb'⟩ := ih _ (hi _ _ hy) ht
      refine ⟨max a b,max_lt ha hb,?_⟩
      intro x hx hxd
      obtain ⟨hx',hx''⟩ := max_lt_iff.mp hx
      rw [step _ _ (hxd.trans hy),hs _ hx' hxd,step _ _ hy,hb' x hx'' hxd,List.cons_append]
    · refine ⟨a,ha,?_⟩
      intro x hx hxd
      have a0 : path δ δ = [] := by rw [eq,if_neg (lt_irrefl _)]
      rw [step _ _ (hxd.trans hy),hs _ hx hxd,step _ _ hy,← he,a0]
      rfl

omit [LinearOrder I] in
theorem attain_min [WellFoundedLT J] (f : I → J) {s : Set I} (h : s.Nonempty) :
    ∃ a ∈ s, ∀ x ∈ s, f a ≤ f x := by
  obtain ⟨a,ha,he⟩ := wellFounded_lt.min_mem _ (h.image f)
  refine ⟨a,ha,fun x hx => ?_⟩
  rw [he]
  exact wellFounded_lt.min_le (mem_image_of_mem f hx)

/-- Number each initial segment injectively. Jump from y toward x to the
least-numbered point in [x,y). Near a high-cofinality target the jump is
constant, since fewer than μ points have priority over that target. -/
theorem walks [WellFoundedLT I] [WellFoundedLT J] (L : Scale I μ)
    (D : Short J μ) : Nonempty (Walking I μ) := by
  obtain ⟨e,he⟩ := numbering L D.size
  have h (x y : I) : ∃ a, x < y → a ∈ Ico x y ∧ ∀ i ∈ Ico x y, e y a ≤ e y i := by
    by_cases hxy : x < y
    · obtain ⟨a,h1,h2⟩ := attain_min (e y) (nonempty_Ico.mpr hxy)
      exact ⟨a,fun _ => ⟨h1,h2⟩⟩
    · exact ⟨x,fun h' => (hxy h').elim⟩
  choose j hj using h
  refine paths_exist (μ := μ) j (fun x y h => (hj x y h).1.1) (fun x y h => (hj x y h).1.2) ?_
  intro δ y hδ hy
  let B := {x | x < δ ∧ e y x < e y δ}
  have hm : #B < μ := by
    have inj : Set.InjOn (e y) B := (he y).mono fun _ hx => hx.1.trans hy
    rw [← mk_image_eq_of_injOn _ _ inj]
    exact (small_sub (show e y '' B ⊆ Iio (e y δ) from
      Set.image_subset_iff.mpr (fun _ hx => hx.2))).trans_lt (D.before _)
  obtain ⟨b,hb,hB⟩ := hδ B (fun _ h => h.1) hm
  refine ⟨b,hb,?_⟩
  intro x hb' hx
  have hxy := hx.trans hy
  obtain ⟨ha,hta⟩ := hj x y hxy
  obtain ⟨ha',htb⟩ := hj δ y hy
  have hax : δ ≤ j x y := by
    by_contra! hlt
    have le := hta δ ⟨hx.le,hy⟩
    have ne : e y (j x y) ≠ e y δ := fun eq => hlt.ne (he y ha.2 hy eq)
    exact (hB _ ⟨hlt,lt_of_le_of_ne le ne⟩).not_ge (hb'.le.trans ha.1)
  exact he y ha.2 ha'.2
    (le_antisymm (hta _ ⟨hx.le.trans ha'.1,ha'.2⟩) (htb _ ⟨hax,ha.2⟩))

end

/-! ## Common marks on each side of a cut -/

section

open Cardinal

variable {I J C : Type} [LinearOrder I] {μ : Cardinal.{0}}

/-- An abstract boundary detector for the concatenation of two finite words. -/
def Decoder (J : Type) (cut : List J → ℕ) : Prop :=
  ∀ (A : J → Finset J) (t : J → List J), (∀ i, i ∈ A i) →
    (∀ i, ∀ x ∈ t i, x ∈ A i) → ∃ i j, i ≠ j ∧
      ∀ u v : List J, i ∈ u → (∀ x ∈ u, x ∈ A i) → (∀ x ∈ v, x ∈ A j) →
        (∃ w, v = t j ++ j :: w) → cut (u ++ v) = u.length

def Through (W : Walking I μ) (X : Finset I) (δ b : I) : Prop :=
  ∀ y ∈ X, ∀ x, b < x → x < δ → W.path x y = W.path δ y ++ W.path x δ

theorem threshold (L : Scale I μ) (W : Walking I μ) {δ : I} (hd : High μ δ)
    (X : Finset I) (hX : ∀ y ∈ X, δ < y) : ∃ b < δ, Through W X δ b := by
  choose f hf ht using fun i : X => W.split hd (hX _ i.property)
  obtain ⟨b,hb,he⟩ := hd.bound ((lt_aleph0_of_finite _).trans_le L.inf) f hf
  exact ⟨b,hb,fun y hy x hx h => ht ⟨y,hy⟩ _ ((he _).trans hx) h⟩

theorem upper_marks (L : Scale I μ) (W : Walking I μ)
    {lab : I → J} (hl : Labels μ lab) (hj : #J ≤ μ)
    (X : I → Finset I) (hX : ∀ i, ∀ y ∈ X i, i < y) :
    ∃ ζ : I, ∀ i : J, ∀ ε : I, ζ < ε →
      ∃ β : I, ε < β ∧ ∀ y ∈ X β, i ∈ (W.path ε y).map lab := by
  have hδ (δ : I) : ∃ b : I, High μ δ → b < δ ∧ Through W (X δ) δ b := by
    by_cases h : High μ δ
    · obtain ⟨b,hb⟩ := threshold L W h (X δ) (hX δ)
      exact ⟨b,fun _ => hb⟩
    · exact ⟨δ,fun k => (h k).elim⟩
  choose g hg using hδ
  choose a ha using fun i => (hl i).press g (fun δ h => (hg δ h.1).1)
  obtain ⟨ζ,hζ⟩ := L.bigger a hj
  refine ⟨ζ,?_⟩
  intro i ε hε
  obtain ⟨β,⟨hd,he⟩,hp,hb⟩ := ha i ε
  refine ⟨β,hp,?_⟩
  intro y hy
  obtain ⟨p,ep⟩ := W.first hp
  rw [(hg β hd).2 y hy ε (hb.trans_lt ((hζ i).trans hε)) hp,ep,List.map_append]
  simp [he]

theorem lower_marks (L : Scale I μ) (W : Walking I μ)
    {lab : I → J} (hl : Labels μ lab) (hj : #J ≤ μ)
    (X : I → Finset I) (hX : ∀ i, ∀ y ∈ X i, i < y)
    {paint : I → C} (hp : Labels μ paint) (c : C) (ζ : I) :
    ∃ ε : I, High μ ε ∧ paint ε = c ∧ ζ < ε ∧
      ∀ i : J, ∀ b < ε, ∃ α : I, ∃ t : List J, b < α ∧ α < ε ∧
        ∀ x ∈ X α, x < ε ∧ ∃ w, (W.path x ε).map lab = t ++ i :: w := by
  choose f hf using fun a => L.bound (fin_small (X a) L.inf)
  choose p hm hu using fun i x =>
    ((hl i).and_close f).beyond L (fun _ h => h.1.1) x
  choose g hg using fun x => L.bigger (fun i => p i x) hj
  obtain ⟨ε,⟨⟨he,ec⟩,hcl⟩,hζ⟩ := ((hp c).and_close g).beyond L (fun _ h => h.1.1) ζ
  refine ⟨ε,he,ec,hζ,?_⟩
  intro i b hb
  let δ := p i b
  have hδ : δ < ε := (hg b i).trans (hcl b hb)
  obtain ⟨⟨hd,hlabel⟩,hbnd⟩ := hm i b
  obtain ⟨a,ha,hs⟩ := W.split hd hδ
  obtain ⟨α,hα,hlt⟩ := hd.between L.inf (max_lt ha (hu i b))
  refine ⟨α,(W.path δ ε).map lab,(max_lt_iff.mp hα).2,hlt.trans hδ,?_⟩
  intro x hx
  have hxd := (hf α _ hx).trans (hbnd α hlt)
  obtain ⟨l,heq⟩ := W.first hxd
  refine ⟨hxd.trans hδ,l.map lab,?_⟩
  rw [hs _ ((max_lt_iff.mp hα).1.trans (hX _ _ hx)) hxd,heq,List.map_append,List.map_cons,
    hlabel]

end

/-! ## The finite-block coloring from a boundary detector -/

section

open Cardinal

variable {I J C : Type} [LinearOrder I] {μ : Cardinal.{0}}

def paintAt (W : Walking I μ) (lab : I → J) (paint : I → C) (cut : List J → ℕ) (x y : I) : C :=
  let path := W.path x y
  paint (path[cut (path.map lab)]?.getD x)

theorem block_coloring (L : Scale I μ) (W : Walking I μ)
    {lab : I → J} (hl : Labels μ lab) (hj : #J < μ)
    {paint : I → C} (hp : Labels μ paint) {cut : List J → ℕ} (hd : Decoder J cut) :
    Blocks I C (paintAt W lab paint cut) := by
  intro X hX c
  obtain ⟨ζ,hζ⟩ := upper_marks L W hl hj.le X hX
  obtain ⟨ε,hε,hec,hlt,hγ⟩ := lower_marks L W hl hj.le X hX hp c ζ
  choose β hb hu using fun i => hζ i ε hlt
  choose r hr hthrough using fun i =>
    threshold L W hε (X (β i)) fun y hy => (hb i).trans (hX _ _ hy)
  obtain ⟨b,hb',hrb⟩ := hε.bound hj r hr
  choose α t ha ha' hv using fun i => hγ i b hb'
  let U := fun i => (X (β i)).biUnion fun y => ((W.path ε y).map lab).toFinset
  let V := fun i => (X (α i)).biUnion fun x => ((W.path x ε).map lab).toFinset
  let A := fun i => insert i ((t i).toFinset ∪ (U i ∪ V i))
  obtain ⟨i,j,_,hcut⟩ := hd A t (fun _ => Finset.mem_insert_self ..)
    (fun i x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr hx)))
  refine ⟨α j,β i,(ha' j).trans (hb i),?_⟩
  intro x hx y hy
  obtain ⟨hxe,hw⟩ := hv j x hx
  have hh := hthrough i y hy x (((hrb i).trans (ha j)).trans (hX _ _ hx)) hxe
  have hc : cut ((W.path x y).map lab) = (W.path ε y).length := by
    rw [hh,List.map_append,← List.length_map (f := lab) (as := W.path ε y)]
    refine hcut _ _ (hu i y hy) ?_ ?_ hw
    · intro a h
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨y,hy,List.mem_toFinset.mpr h⟩)))
    · intro a h
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x,hx,List.mem_toFinset.mpr h⟩)))
  refine ⟨hxe.trans ((hb i).trans (hX _ _ hy)),?_⟩
  obtain ⟨l,he⟩ := W.first hxe
  dsimp only [paintAt]
  rw [hc,hh,List.getElem?_append_right le_rfl,Nat.sub_self,he,List.getElem?_cons_zero]
  exact hec

theorem build_blocks [WellFoundedLT I] {M : Type} [LinearOrder M] [WellFoundedLT M]
    [Nonempty J] [Nonempty C] (L : Scale I μ) (D : Short M μ)
    (hj : #J < μ) (hc : #C ≤ μ) {cut : List J → ℕ} (hd : Decoder J cut) :
    ∃ P, Blocks I C P := by
  obtain ⟨W⟩ := walks L D
  obtain ⟨_,hl⟩ := split_levels L D hj.le
  obtain ⟨_,hp⟩ := split_levels L D hc
  exact ⟨_,block_coloring L W hl hj hp hd⟩

end

/-! ## Binary prefixes and first differences -/

section

open Cardinal

variable {J : Type}

def segment (f : J ↪ Set ℕ) (n : ℕ) (a : J) : Finset ℕ :=
  (Finset.range n).filter (· ∈ f a)

theorem segment_iff {f : J ↪ Set ℕ} {n : ℕ} {a b : J} :
    segment f n a = segment f n b ↔ ∀ k < n, (k ∈ f a ↔ k ∈ f b) := by
  constructor
  · intro h k hk
    simpa [segment,hk] using (show k ∈ segment f n a ↔ k ∈ segment f n b by rw [h])
  · intro h
    ext k
    by_cases h' : k < n
    · simp [segment,h',h k h']
    · simp [segment,h']

theorem segment_mono {f : J ↪ Set ℕ} {m n : ℕ} {a b : J} (hm : m ≤ n)
    (he : segment f n a = segment f n b) : segment f m a = segment f m b :=
  segment_iff.mpr fun i hi => segment_iff.mp he i (hi.trans_le hm)

theorem differs (f : J ↪ Set ℕ) {a b : J} (hne : a ≠ b) :
    ∃ n, ¬ (n ∈ f a ↔ n ∈ f b) := by
  by_contra! h
  exact hne (f.injective (Set.ext h))

def gap (f : J ↪ Set ℕ) (a b : J) : ℕ :=
  if h : a ≠ b then Nat.find (differs f h) else 0

theorem le_gap {f : J ↪ Set ℕ} {n : ℕ} {a b : J} (hne : a ≠ b) :
    n ≤ gap f a b ↔ segment f n a = segment f n b := by
  rw [gap,dif_pos hne,segment_iff]
  constructor
  · intro h k hk
    exact not_not.mp (Nat.find_min _ (hk.trans_le h))
  · intro he
    exact le_of_not_gt fun h => Nat.find_spec (differs f hne) (he _ h)

theorem gap_sym (f : J ↪ Set ℕ) (a b : J) : gap f a b = gap f b a := by
  by_cases h : a = b
  · rw [h]
  exact le_antisymm ((le_gap (Ne.symm h)).mpr ((le_gap h).mp le_rfl).symm)
    ((le_gap h).mpr ((le_gap (Ne.symm h)).mp le_rfl).symm)

def traces (f : J ↪ Set ℕ) (A : Finset J) (n : ℕ) : Finset (Finset ℕ) :=
  A.image (segment f n)

theorem trace_match {f : J ↪ Set ℕ} {A B : Finset J} {n : ℕ}
    (h : traces f A n = traces f B n) {a : J} (ha : a ∈ A) :
    ∃ b ∈ B, segment f n a = segment f n b := by
  have hm : segment f n a ∈ traces f A n := Finset.mem_image_of_mem _ ha
  rw [h] at hm
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hm
  exact ⟨b,hb,he.symm⟩

/-- Two nested matches of finite binary prefixes trap the first mismatch in
a prescribed interval. Only the right set needs internally distinct prefixes. -/
theorem trap_gap {f : J ↪ Set ℕ} {A X B : Finset J} {m r n : ℕ}
    (hs : ∀ x ∈ B, ∀ y ∈ B, gap f x y ≤ m)
    (hr : m < r) (hn : r ≤ n)
    (hh : traces f A (n+1) = traces f X (n+1)) (he : traces f X r = traces f B r)
    (sep : ∀ x ∈ X, ∀ b ∈ B, x ≠ b ∧ gap f x b ≤ n)
    {a b : J} (ha : a ∈ A) (hb : b ∈ B) (hab : a ≠ b) (hbig : m < gap f a b) :
    r ≤ gap f a b ∧ gap f a b ≤ n := by
  obtain ⟨x,hx,ex⟩ := trace_match hh ha
  obtain ⟨b',hb',eb⟩ := trace_match he hx
  have hh' := (segment_mono (Nat.le_succ_of_le hn) ex).trans eb
  have hbb : b' = b := by
    by_contra h
    have eq := (segment_mono (Nat.succ_le_of_lt hr) hh').symm.trans
      ((le_gap hab).mp (Nat.succ_le_of_lt hbig))
    exact Nat.not_succ_le_self m (((le_gap h).mpr eq).trans (hs b' hb' b hb))
  subst b'
  refine ⟨(le_gap hab).mpr hh',?_⟩
  by_contra! h
  obtain ⟨hne,hg⟩ := sep x hx b hb
  have gt := (le_gap hne).mpr (ex.symm.trans ((le_gap hab).mp (Nat.succ_le_of_lt h)))
  exact Nat.not_succ_le_self n (gt.trans hg)

end

/-! ## Reflecting finite patterns below a stationary point -/

section

open Cardinal

variable {J : Type} [LinearOrder J]

structure Signal (J : Type) [LinearOrder J] where
  f : J ↪ Set ℕ
  e : J → J → ℕ
  inj : ∀ b, Set.InjOn (e b) (Iio b)
  mark : J → ℕ × ℕ
  stationary : Labels ℵ₀ mark

def Reflects (f : J ↪ Set ℕ) (P : J → Finset J) (δ : J) : Prop :=
  (∀ a < δ, ∀ p ∈ P a, p < δ) ∧
    ∀ a < δ, ∀ b, a < b → ∀ n : ℕ, ∃ i, a < i ∧ i < δ ∧ traces f (P i) n = traces f (P b) n

/-- Reflect all countably many possible finite patterns below the same cut. -/
theorem reflection (L : Scale J ℵ₀) (D : Signal J) (P : J → Finset J)
    (c : ℕ × ℕ) : Frequent {δ | (High ℵ₀ δ ∧ D.mark δ = c) ∧ Reflects D.f P δ} := by
  let B := ℕ × Finset (Finset ℕ)
  have chooseAbove (a : J) (b : B) : ∃ i : J,
      (∃ k, a < k ∧ traces D.f (P k) b.1 = b.2) → a < i ∧ traces D.f (P i) b.1 = b.2 := by
    by_cases h : ∃ k, a < k ∧ traces D.f (P k) b.1 = b.2
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨a,fun h' => (h h').elim⟩
  choose select hsel using chooseAbove
  choose r hr using fun a => L.bigger (select a) (show #B ≤ ℵ₀ from mk_le_aleph0)
  choose s hs using fun a => L.bound (fin_small (P a) L.inf)
  apply ((D.stationary c).and_close (fun a => max (r a) (s a))).mono
  rintro δ ⟨hδ,h⟩
  refine ⟨hδ,fun a ha p hp => (hs a p hp).trans (max_lt_iff.mp (h a ha)).2,?_⟩
  intro a ha b hb n
  let t := (n,traces D.f (P b) n)
  obtain ⟨h1,h2⟩ := hsel a t ⟨b,hb,rfl⟩
  exact ⟨_,h1,(hr a t).trans (max_lt_iff.mp (h a ha)).1,h2⟩

/-- Immediately below δ the enumerators of a finite upper block avoid
every prescribed finite initial segment of the natural numbers. -/
theorem tail_avoid (D : Signal J) {δ : J} (hd : High ℵ₀ δ)
    (B : Finset J) (hb : ∀ b ∈ B, δ < b) (n : ℕ) :
    ∃ a < δ, ∀ p, a < p → p < δ → ∀ b ∈ B, n < D.e b p := by
  let bad (b : J) := {p | p < δ ∧ D.e b p ≤ n}
  have small (b : J) (h : b ∈ B) : (bad b).Finite := by
    have inj : Set.InjOn (D.e b) (bad b) := (D.inj b).mono fun _ hx => hx.1.trans (hb b h)
    have lt : #(bad b) < ℵ₀ := by
      rw [← mk_image_eq_of_injOn _ _ inj]
      exact (small_sub (show D.e b '' bad b ⊆ Iic n from
        Set.image_subset_iff.mpr fun _ hx => hx.2)).trans_lt (lt_aleph0_of_finite _)
    exact mk_lt_aleph0_iff.mp lt
  let S := ⋃ b ∈ (B : Set J), bad b
  have hS : S.Finite := B.finite_toSet.biUnion small
  have hsub : S ⊆ Iio δ := by
    intro p hp
    obtain ⟨b,_,hp'⟩ := mem_iUnion₂.mp hp
    exact hp'.1
  obtain ⟨a,ha,ht⟩ := hd S hsub (mk_lt_aleph0_iff.mpr hS.to_subtype)
  refine ⟨a,ha,?_⟩
  intro p hp hpd b hbb
  by_contra! h
  exact hp.not_gt (ht p (mem_biUnion hbb (show p ∈ bad b from ⟨hpd,h⟩)))

def Signal.color [WellFoundedLT J] (D : Signal J) (a b : J) : ℕ × ℕ :=
  let S := {x | a ≤ x ∧ x < b ∧ D.e b x ≤ gap D.f a b}
  if h : S.Nonempty then D.mark (wellFounded_lt.min S h) else (0,0)

theorem hit_color [WellFoundedLT J] (D : Signal J) {a b δ : J}
    (ha : a < δ) (hb : δ < b) (hle : D.e b δ ≤ gap D.f a b)
    (ht : ∀ p, a ≤ p → p < δ → gap D.f a b < D.e b p) :
    D.color a b = D.mark δ := by
  let S := {x | a ≤ x ∧ x < b ∧ D.e b x ≤ gap D.f a b}
  have hm : δ ∈ S := ⟨ha.le,hb,hle⟩
  have hn : S.Nonempty := ⟨δ,hm⟩
  have he : wellFounded_lt.min S hn = δ := by
    refine le_antisymm (wellFounded_lt.min_le hm) (le_of_not_gt fun h => ?_)
    have hx := wellFounded_lt.min_mem S hn
    exact (ht _ hx.1 h).not_ge hx.2.2
  dsimp only [Signal.color]
  rw [dif_pos hn,he]

end

/-! ## Simultaneous diagonal colors -/

section

open Cardinal

variable {J : Type} [LinearOrder J] [WellFoundedLT J]

/-- The diagonal coloring. Two closure points are used so that an intermediate
block can first match a short prefix and then prescribe a longer one. -/
theorem diagonal_match (L : Scale J ℵ₀) (D : Signal J) (P : J → Finset J)
    (hp : ∀ i, ∀ x ∈ P i, i < x)
    (m n : ℕ) (hs : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, gap D.f x y ≤ m) :
    ∃ i j, i < j ∧ ∀ a ∈ P i, ∀ b ∈ P j,
      a < b ∧ m < D.e b a ∧ (m < gap D.f a b → D.color a b = (m,n)) := by
  have freq := reflection L D P (m,n)
  obtain ⟨δ,⟨⟨hd,hdm⟩,hc⟩,_⟩ := freq.beyond L (fun _ h => h.1.1) L.some.some
  obtain ⟨j,⟨_,hj⟩,hdj⟩ := freq.beyond L (fun _ h => h.1.1) δ
  have db (b) (hb : b ∈ P j) := hdj.trans (hp j b hb)
  obtain ⟨k,hk⟩ := bound_ranks D.e (P j) {δ}
  let r := max (m+1) k
  have hmr : m < r := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left ..)
  obtain ⟨x,hdx,hx,ex⟩ := hj.2 δ hdj j hdj r
  obtain ⟨u,hu⟩ := bound_ranks (gap D.f) (P x) (P j)
  let N := max r u
  have hr : r ≤ N := le_max_left _ _
  obtain ⟨q,hq,havoid⟩ := tail_avoid D hd (P j) db N
  obtain ⟨i,hqi,hi,ei⟩ := hc.2 q hq x (hq.trans hdx) (N+1)
  refine ⟨i,j,hi.trans hdj,?_⟩
  intro a ha b hb
  have ad := hc.1 _ hi a ha
  have qb := db b hb
  have qa := hqi.trans (hp i a ha)
  refine ⟨ad.trans qb,(hmr.trans_le hr).trans (havoid a qa ad b hb),?_⟩
  intro hg
  have sep (v) (hv : v ∈ P x) (w) (hw : w ∈ P j) :
      v ≠ w ∧ gap D.f v w ≤ N :=
    ⟨((hj.1 x hx v hv).trans (hp j w hw)).ne,(hu _ hv _ hw).trans (le_max_right ..)⟩
  obtain ⟨h1,h2⟩ := trap_gap (hs j) hmr hr ei ex sep ha hb (ad.trans qb).ne hg
  refine (hit_color D ad qb ?_ ?_).trans hdm
  · exact (hk _ hb _ (Finset.mem_singleton_self δ)).trans ((le_max_right ..).trans h1)
  · exact fun p hap hpd => h2.trans_lt (havoid p (qa.trans_le hap) hpd b hb)

end

/-! ## Reading a message from a finite word -/

section

open Cardinal

variable {J : Type} [LinearOrder J]

def firstLoud (D : Signal J) (m : ℕ) (w : List J) : ℕ :=
  sInf {n | ∃ a ∈ w.take (n+1), ∃ b ∈ w.take (n+1), m < D.e b a}

theorem firstLoud_eq (D : Signal J) {m : ℕ} (u v : List J) (y : J)
    (hu : ∀ a ∈ u, ∀ b ∈ u, D.e b a ≤ m) (hl : ∃ a ∈ u, m < D.e y a) :
    firstLoud D m (u ++ y :: v) = u.length := by
  let S := {n | ∃ a ∈ (u ++ y :: v).take (n+1), ∃ b ∈ (u ++ y :: v).take (n+1), m < D.e b a}
  change sInf S = _
  have hm : u.length ∈ S := by
    obtain ⟨a,ha,h⟩ := hl
    simp only [S,Set.mem_ofPred_eq,List.take_length_add_append,List.take_succ_cons,List.take_zero]
    exact ⟨a,List.mem_append_left _ ha,y,List.mem_append_right _ (by simp),h⟩
  refine le_antisymm (Nat.sInf_le hm) (le_of_not_gt ?_)
  intro h
  obtain ⟨a,ha,b,hb,he⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,hm⟩)
  rw [List.take_append_of_le_length (Nat.succ_le_of_lt h)] at ha hb
  exact he.not_ge (hu a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb))

variable [WellFoundedLT J]

def Strongest (D : Signal J) (w : List J) (p : J × J) : Prop :=
  p.1 ∈ w ∧ p.2 ∈ w ∧ ∀ x ∈ w, ∀ y ∈ w, gap D.f x y ≤ gap D.f p.1 p.2

def message (D : Signal J) (w : List J) : ℕ × ℕ :=
  if h : ∃ p, Strongest D w p then
    D.color (min h.choose.1 h.choose.2) (max h.choose.1 h.choose.2)
  else (0,0)

def decode (D : Signal J) (w : List J) : ℕ :=
  firstLoud D (message D w).1 w - (message D w).2

theorem message_is (D : Signal J) (w : List J) {m n : ℕ}
    (high : ∃ x ∈ w, ∃ y ∈ w, m < gap D.f x y)
    (same : ∀ x ∈ w, ∀ y ∈ w, m < gap D.f x y →
      D.color (min x y) (max x y) = (m,n)) : message D w = (m,n) := by
  obtain ⟨x,hx,y,hy,h⟩ := high
  let ps := w.toFinset ×ˢ w.toFinset
  have hs : ∃ p, Strongest D w p := by
    obtain ⟨p,hp,hm⟩ := ps.exists_max_image (fun p => gap D.f p.1 p.2)
      ⟨(x,y),Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hx,List.mem_toFinset.mpr hy⟩⟩
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    exact ⟨p,List.mem_toFinset.mp ha,List.mem_toFinset.mp hb,fun a h₁ b h₂ =>
      hm (a,b) (Finset.mem_product.mpr ⟨List.mem_toFinset.mpr h₁,List.mem_toFinset.mpr h₂⟩)⟩
  rw [message,dif_pos hs]
  obtain ⟨ha,hb,hm⟩ := hs.choose_spec
  exact same _ ha _ hb (h.trans_le (hm x hx y hy))

def Tame (D : Signal J) (m : ℕ) (A : Finset J) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, gap D.f a b ≤ m ∧ D.e b a ≤ m

def Linked (D : Signal J) (m n : ℕ) (A B R : Finset J) : Prop :=
  ∀ a ∈ A, a ∉ R → ∀ b ∈ B, b ∉ R →
    a < b ∧ m < D.e b a ∧ (m < gap D.f a b → D.color a b = (m,n))

theorem read_linked (D : Signal J) {m n : ℕ} {A B R : Finset J}
    (hA : Tame D m A) (hB : Tame D m B) (hr : R ⊆ A) (hs : R ⊆ B)
    (link : Linked D m n A B R) (u v : List J)
    (hu : ∀ a ∈ u, a ∈ A) (hv : ∀ b ∈ v, b ∈ B)
    (high : ∃ x ∈ u, ∃ y ∈ v, m < gap D.f x y) :
    message D (u ++ v) = (m,n) := by
  have cross (x) (hx : x ∈ A) (y) (hy : y ∈ B) (h : m < gap D.f x y) :
      D.color (min x y) (max x y) = (m,n) := by
    have hxr : x ∉ R := fun ht => h.not_ge (hB _ (hs ht) _ hy).1
    have hyr : y ∉ R := fun ht => h.not_ge (hA _ hx _ (hr ht)).1
    obtain ⟨hlt,_,hc⟩ := link x hx hxr y hy hyr
    rw [min_eq_left hlt.le,max_eq_right hlt.le,hc h]
  refine message_is D _ ?_ ?_
  · obtain ⟨x,hx,y,hy,h⟩ := high
    exact ⟨x,List.mem_append_left _ hx,y,List.mem_append_right _ hy,h⟩
  intro x hx y hy h
  rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
  · exact (h.not_ge (hA _ (hu x hx) _ (hu y hy)).1).elim
  · exact cross x (hu x hx) y (hv y hy) h
  · rw [min_comm,max_comm]
    exact cross y (hu y hy) x (hv x hx) (by rwa [gap_sym])
  · exact (h.not_ge (hB _ (hv x hx) _ (hv y hy)).1).elim

end

/-! ## Locating the boundary of two words -/

section

open Cardinal

variable {J : Type}

def lead (R : Finset J) : List J → ℕ
  | [] => 0
  | x :: t => if x ∈ R then lead R t + 1 else 0

theorem lead_spec {R : Finset J} {j : J} (hj : j ∉ R) (t w : List J) :
    ∃ l b r, t ++ j :: w = l ++ b :: r ∧ l.length = lead R t ∧ (∀ x ∈ l, x ∈ R) ∧ b ∉ R := by
  induction t with
  | nil => exact ⟨[],j,w,rfl,rfl,by simp,hj⟩
  | cons x t ih =>
    by_cases h : x ∈ R
    · obtain ⟨l,b,r,he,hl,hr,hb⟩ := ih
      refine ⟨x :: l,b,r,?_,?_,?_,hb⟩
      · rw [List.cons_append,List.cons_append,he]
      · simp [lead,h,hl]
      · simpa using And.intro h hr
    · exact ⟨[],x,t ++ j :: w,rfl,by simp [lead,h],by simp,h⟩

variable [LinearOrder J] [WellFoundedLT J]

theorem decode_linked (D : Signal J) {m n : ℕ} {A B R : Finset J}
    (hA : Tame D m A) (hB : Tame D m B) (hr : R ⊆ A) (hs : R ⊆ B)
    (link : Linked D m n A B R) {i j : J} (hi : i ∉ R) (hj : j ∉ R)
    (hne : i ≠ j) (hg : segment D.f (m+1) i = segment D.f (m+1) j)
    (u v t : List J) (h : i ∈ u) (hu : ∀ a ∈ u, a ∈ A) (hv : ∀ b ∈ v, b ∈ B)
    (hw : ∃ w, v = t ++ j :: w) (hn : lead R t = n) :
    decode D (u ++ v) = u.length := by
  obtain ⟨w,rfl⟩ := hw
  have high : m < gap D.f i j := (le_gap hne).mpr hg
  have hh := read_linked D hA hB hr hs link u _ hu hv
    ⟨i,h,j,List.mem_append_right _ (List.mem_cons_self ..),high⟩
  rw [decode,hh]
  obtain ⟨l,b,r,he,hl,hr',hb⟩ := lead_spec hj t w
  rw [he] at hv
  rw [he,← List.append_assoc]
  have ha (x) (hx : x ∈ u ++ l) : x ∈ A :=
    (List.mem_append.mp hx).elim (hu x) (fun hx' => hr (hr' _ hx'))
  have hbb := hv b (List.mem_append_right _ (List.mem_cons_self ..))
  have hd := (link i (hu _ h) hi b hbb hb).2.1
  have loud := firstLoud_eq D (m := m) (u ++ l) r b
    (fun x hx y hy => (hA x (ha x hx) y (ha y hy)).2)
    ⟨i,List.mem_append_left _ h,hd⟩
  change firstLoud D m ((u ++ l) ++ b :: r) - n = _
  rw [loud,List.length_append,hl,hn,Nat.add_sub_cancel]

omit [WellFoundedLT J] in
theorem tame_exists (D : Signal J) (A : Finset J) : ∃ m, Tame D m A := by
  obtain ⟨m,hm⟩ := bound_ranks (fun a b => max (gap D.f a b) (D.e b a)) A A
  exact ⟨m,fun x hx y hy => max_le_iff.mp (hm x hx y hy)⟩

/-- Thin the finite supports to a common root. In the two selected blocks
every large jump of the enumeration crosses the boundary between petals,
and every closest pair of distinct binary codes transmits the same message. -/
theorem signal_decoder (L : Scale J ℵ₀) (D : Signal J) : Decoder J (decode D) := by
  intro A t hA _
  obtain ⟨s,_,hs,R,hr⟩ := thin_core L.inf L.all A
  choose m hm using fun i => tame_exists D (A i)
  obtain ⟨k,u,hu,hub,hu'⟩ := pick_class hs L.inf m mk_le_aleph0
  obtain ⟨n,v,hv,hvb,hv'⟩ := pick_class hub L.inf (fun i => lead R (t i)) mk_le_aleph0
  obtain ⟨q,z,hz,hzb,hz'⟩ := pick_class hvb L.inf (segment D.f (k+1)) mk_le_aleph0
  have sub : z ⊆ s := (hz.trans hv).trans hu
  have ht (i) (hi : i ∈ z) : Tame D k (A i) := by
    rw [← hu' i (hv (hz hi))]
    exact hm i
  have many (a : J) : ∃ i ∈ z, i ∉ R ∧ ∀ x ∈ A i, x ∉ R → a < x := by
    obtain ⟨b,hb⟩ := hr.avoid L (L.before a)
    obtain ⟨c,hc⟩ := L.bound (fin_small R L.inf)
    obtain ⟨i,hi,hp⟩ := L.above hzb (max b c)
    obtain ⟨h1,h2⟩ := max_lt_iff.mp hp
    exact ⟨i,hi,fun h => (hc i h).not_gt h2,
      fun x hx hn => lt_of_not_ge fun he => hn (hb i (sub hi) h1 x hx he)⟩
  choose r hrc hrf hrs using many
  let P := fun i => A (r i) \ R
  have small (i) (x) (hx : x ∈ P i) (y) (hy : y ∈ P i) : gap D.f x y ≤ k :=
    (ht _ (hrc i) _ (Finset.mem_sdiff.mp hx).1 _ (Finset.mem_sdiff.mp hy).1).1
  have beyond (i) (x) (hx : x ∈ P i) : i < x :=
    hrs i x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
  obtain ⟨a,b,_,hp⟩ := diagonal_match L D P beyond k n small
  have hlink : Linked D k n (A (r a)) (A (r b)) R :=
    fun x hx hxr y hy hyr => hp _ (Finset.mem_sdiff.mpr ⟨hx,hxr⟩)
      _ (Finset.mem_sdiff.mpr ⟨hy,hyr⟩)
  have hn := (hlink _ (hA _) (hrf a) _ (hA _) (hrf b)).1.ne
  refine ⟨r a,r b,hn,?_⟩
  intro u' v' hi hu'' hv'' hw
  exact decode_linked D (ht _ (hrc a)) (ht _ (hrc b))
    (hr.1 _ (sub (hrc a))) (hr.1 _ (sub (hrc b))) hlink (hrf a) (hrf b)
    hn ((hz' _ (hrc a)).trans (hz' _ (hrc b)).symm) u' v' (t (r b)) hi hu'' hv'' hw
    (hv' _ (hz (hrc b)))

end

/-! ## The required ranking in ZFC -/

section

open Cardinal

abbrev Letters := (Order.succ ℵ₀).ord.ToType.{0}

theorem letters_decoder : ∃ cut, Decoder Letters cut := by
  have L : Scale Letters ℵ₀ := scale_succ le_rfl
  obtain ⟨e,he⟩ := numbering L mk_nat
  obtain ⟨c,hc⟩ := split_levels L short_nat (mk_le_aleph0 (α := ℕ × ℕ))
  have hf : #Letters ≤ #(Set ℕ) := by
    rw [mk_set,mk_nat,two_power_aleph0]
    exact (mk_ord_toType _).le.trans (Order.succ_le_iff.mpr aleph0_lt_continuum)
  obtain ⟨f⟩ := (le_def _ _).mp hf
  exact ⟨_,signal_decoder L ⟨f,e,he,c,hc⟩⟩

theorem board_at {μ : Cardinal.{0}} (hr : μ.IsRegular) (hc : 𝔠 < μ) :
    ∃ d : (Order.succ μ).ord.ToType → (Order.succ μ).ord.ToType → ℕ,
      (∀ i j, d i j = d j i) ∧ Crossing d := by
  let I := (Order.succ μ).ord.ToType
  let M := μ.ord.ToType
  have hm := aleph0_le_continuum.trans hc.le
  have L : Scale I μ := scale_succ hm
  have D : Short M μ := short_ord hr
  have hj : #Letters < μ := (mk_ord_toType _).le.trans_lt
    ((Order.succ_le_iff.mpr aleph0_lt_continuum).trans_lt hc)
  have _ : Nonempty Letters := (scale_succ (μ := ℵ₀) le_rfl).some
  have hm' : #M = μ := mk_ord_toType _
  obtain ⟨cut,hd⟩ := letters_decoder
  obtain ⟨P,hP⟩ := build_blocks L D hj (prog_small hm' hm) hd
  have hcode : #I ≤ #(Set M) := by
    rw [mk_set,hm']
    exact (mk_ord_toType _).le.trans (Order.succ_le_iff.mpr (cantor μ))
  obtain ⟨f⟩ := (le_def _ _).mp hcode
  obtain ⟨d,hs,hrank⟩ := make_ranks L hm' f P hP
  exact ⟨d,hs,crossing_of_ranks L hc.le hs hrank⟩

/-- A set of hubs of size the second successor of the continuum suffices. -/
abbrev Hubs := (Order.succ (Order.succ 𝔠)).ord.ToType.{0}

theorem board : ∃ d : Hubs → Hubs → ℕ, (∀ i j, d i j = d j i) ∧ Crossing d :=
  board_at (isRegular_succ aleph0_le_continuum) (Order.lt_succ _)

end

/-! ## A Hausdorff witness in every universe -/

section

open Point

theorem separated_hubs {I : Type*} (d : I → I → ℕ) : T2Space (Point d) := by
  constructor
  rintro (x|z) (y|t) h
  · let M : Finset (Probe I) := {badge x}
    refine ⟨_,_,open_patch x M 0,open_patch y M 0,hub_patch.mpr rfl,hub_patch.mpr rfl,
      Set.disjoint_left.mpr ?_⟩
    intro a ha hb
    have e := flags_equal x (· = x) (F := M) (G := M)
      (Finset.mem_singleton.mpr rfl) (Finset.mem_singleton.mpr rfl) ha hb
    exact h (congrArg hub (e.mp rfl).symm)
  · refine ⟨_,_,open_patch x ∅ (t.level + 1),open_dot t,hub_patch.mpr rfl,rfl,
      Set.disjoint_left.mpr ?_⟩
    rintro _ ha rfl
    exact Nat.not_succ_le_self _ (dot_patch.mp ha).1
  · refine ⟨_,_,open_dot z,open_patch y ∅ (z.level + 1),rfl,hub_patch.mpr rfl,
      Set.disjoint_left.mpr ?_⟩
    rintro _ rfl hb
    exact Nat.not_succ_le_self _ (dot_patch.mp hb).1
  · exact ⟨_,_,open_dot z,open_dot t,rfl,rfl,Set.disjoint_singleton.mpr h⟩

theorem transfer {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y)
    (h : ∀ A B : Set (X × X), IsClosed A → IsClosed B → FlipClosed A → FlipClosed B →
      Disjoint A B → RectSep A B) :
    @NormalSpace (Bags Y) (hypersymmetricTopology Y 2) := by
  apply normal_bags
  intro A B hA hB sA sB dj
  let g := f.prodCongr f
  have fl (S : Set (Y × Y)) (hs : FlipClosed S) : FlipClosed (g ⁻¹' S) :=
    fun {x y} h' => hs (x := f x) (y := f y) h'
  obtain ⟨w,ho,hi,he⟩ := h _ _ (hA.preimage g.continuous) (hB.preimage g.continuous)
    (fl _ sA) (fl _ sB) (dj.preimage g)
  refine ⟨fun x y => f.symm ⁻¹' w (f.symm x) (f.symm y),
    fun x y => (ho _ _).preimage f.symm.continuous, fun x y => hi _ _, ?_⟩
  have pull {S : Set (Y × Y)} {x y : Y} (h' : (x,y) ∈ S) :
      (f.symm x,f.symm y) ∈ g ⁻¹' S := by
    change (f (f.symm x),f (f.symm y)) ∈ S
    simpa
  rintro _ _ _ _ hx hy ⟨a,h₁,h₂⟩ ⟨b,h₃,h₄⟩
  exact he _ _ _ _ (pull hx) (pull hy) ⟨f.symm a,h₁,h₂⟩ ⟨f.symm b,h₃,h₄⟩

universe u

theorem witness :
    ∃ (X : Type u) (t : TopologicalSpace X),
      let _ : TopologicalSpace X := t
      T2Space X ∧ @NormalSpace (Bags X) (hypersymmetricTopology X 2) ∧
        ¬ NormalSpace (Fin 2 → X) := by
  obtain ⟨d,hs,hc⟩ := board
  have hn : Nonempty Hubs :=
    (scale_succ (μ := Order.succ 𝔠)
      (Cardinal.aleph0_le_continuum.trans (Order.le_succ _))).some
  let X := ULift.{u} (Point d)
  let f : X ≃ₜ Point d := Homeomorph.ulift
  have _ := separated_hubs d
  refine ⟨X,inferInstance,inferInstance,transfer f.symm (separate_core d hn.some),?_⟩
  intro h
  let g : (Fin 2 → X) ≃ₜ (Fin 2 → Point d) :=
    Homeomorph.finTwoArrow.trans ((f.prodCongr f).trans Homeomorph.finTwoArrow.symm)
  exact orders_inseparable hs hc g.normalSpace

end

end Hypersquare

end

theorem OMA.solution : type_of% @OMA.S_mo_312642.main := by
  obtain ⟨X,t,_,h,k⟩ := Hypersquare.witness
  exact ⟨X,t,2,h,k⟩
