import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-! Degree-nine absorption through three incident pairs at all but one high vertex. -/

namespace E19NineWide
open Finset
open scoped Classical

abbrev Point := Fin 12
abbrev Block := Finset Point
abbrev Space := Finset Block
abbrev Paint (K : Space) := ↑(K.filter fun a => 3 ≤ a.card) → Fin 5

def T (K : Space) : Space := K.filter fun a => 3 ≤ a.card
def P (K : Space) : Space := K.filter fun a => a.card = 2
def d (K : Space) (x : Point) : Nat := (K.filter (x ∈ ·)).card
def H (K : Space) : Block := univ.filter fun x => d (P K) x = 9

structure Frame (L : Space) where
  size : ∀ a ∈ L, 2 ≤ a.card ∧ a.card ≤ 3
  linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  cover : ∀ x y : Point, x ≠ y → ∃ a ∈ L, x ∈ a ∧ y ∈ a
  full : ((T L).biUnion id).card = 12

def Proper {L : Space} (c : Paint L) :=
  ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

lemma degree_identity {L : Space} (h : Frame L) (v : Point) :
    d (P L) v + 2 * d (T L) v = 11 := by
  have hi := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L
    (fun a ha => (h.size a ha).1) h.linear h.cover (fun a ha => (h.size a ha).2) v
  simpa only [d, P, T, filter_filter, and_comm] using hi

lemma degree_pos {L : Space} (h : Frame L) (v : Point) : 0 < d (T L) v :=
  E19H4R1Analytic.deg3_pos_of_full_support_12 L h.full v

lemma high_unique {L : Space} (h : Frame L) {x : Point} (hx : x ∈ H L) :
    ∃ A : ↑(T L), x ∈ A.val ∧ ∀ B : ↑(T L), x ∈ B.val → B = A := by
  have hd := (mem_filter.mp hx).2
  have hi := degree_identity h x
  have ht : d (T L) x = 1 := by omega
  obtain ⟨a, ha⟩ := card_eq_one.mp ht
  have haf : a ∈ (T L).filter (x ∈ ·) := by rw [ha]; simp
  obtain ⟨haT, hxa⟩ := mem_filter.mp haf
  refine ⟨⟨a, haT⟩, hxa, fun B hxB => Subtype.ext ?_⟩
  have hb : B.val ∈ (T L).filter (x ∈ ·) := mem_filter.mpr ⟨B.property, hxB⟩
  rwa [ha, mem_singleton] at hb

noncomputable def home {L : Space} (h : Frame L) (x : ↑(H L)) : ↑(T L) :=
  (high_unique h x.property).choose

lemma mem_home {L : Space} (h : Frame L) (x : ↑(H L)) : x.val ∈ (home h x).val :=
  (high_unique h x.property).choose_spec.1

lemma eq_home {L : Space} (h : Frame L) (x : ↑(H L)) (A : ↑(T L))
    (hx : x.val ∈ A.val) : A = home h x :=
  (high_unique h x.property).choose_spec.2 A hx

lemma triple_card {L : Space} (h : Frame L) (A : ↑(T L)) : A.val.card = 3 := by
  have ha := mem_filter.mp A.property
  exact le_antisymm (h.size A.val ha.1).2 ha.2

lemma pair_of_outside {L : Space} (h : Frame L) (x : ↑(H L)) {y : Point}
    (hy : y ∉ (home h x).val) : ({x.val, y} : Block) ∈ P L := by
  have hn : x.val ≠ y := fun e => hy (e ▸ mem_home h x)
  obtain ⟨a, ha, hx, hay⟩ := h.cover _ _ hn
  have hs := h.size a ha
  by_cases he : a.card = 2
  · have sub : ({x.val, y} : Block) ⊆ a := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have eq := eq_of_subset_of_card_le sub (by rw [he, card_pair hn])
    exact mem_filter.mpr ⟨eq ▸ ha, card_pair hn⟩
  · let A : ↑(T L) := ⟨a, mem_filter.mpr ⟨ha, by omega⟩⟩
    exact False.elim (hy (show y ∈ (home h x).val from (eq_home h x A hx) ▸ hay))

lemma high_bound {L : Space} (h : Frame L) (ht : 7 ≤ (T L).card) : (H L).card ≤ 8 := by
  let X : Block := univ \ H L
  have hX : X.card + (H L).card = 12 := by
    simpa [X] using card_sdiff_add_card_eq_card (subset_univ (H L))
  have hs (a : Block) (ha : a ∈ T L) :
      2 ≤ (a ∩ H L).card + ((a \ H L).powersetCard 2).card := by
    have h3 := triple_card h ⟨a,ha⟩
    change a.card = 3 at h3
    have hadd := card_sdiff_add_card_eq_card (show a ∩ H L ⊆ a from inter_subset_left)
    have hset : a \ (a ∩ H L) = a \ H L := by ext x; simp
    rw [hset, h3] at hadd
    rw [card_powersetCard]
    have hle : (a \ H L).card ≤ 3 := by omega
    interval_cases he : (a \ H L).card <;>
      norm_num [Nat.choose] at * <;> omega
  have hhi :
      (∑ a ∈ T L, (a ∩ H L).card) ≤ (H L).card := by
    have hdisj : (T L : Set Block).PairwiseDisjoint (fun a => a ∩ H L) := by
      intro a ha b hb hab
      rw [Function.onFun, disjoint_left]
      intro x hax hbx
      obtain ⟨hxa,hx⟩ := mem_inter.mp hax
      let y : ↑(H L) := ⟨x,hx⟩
      exact hab (congrArg Subtype.val
        ((eq_home h y ⟨a,ha⟩ hxa).trans (eq_home h y ⟨b,hb⟩ (mem_inter.mp hbx).1).symm))
    rw [← card_biUnion hdisj]
    apply card_le_card
    intro x hx
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hx).2
  have hlo :
      (∑ a ∈ T L, ((a \ H L).powersetCard 2).card) ≤ X.card.choose 2 := by
    have hdisj : (T L : Set Block).PairwiseDisjoint (fun a => (a \ H L).powersetCard 2) := by
      intro a ha b hb hab
      rw [Function.onFun, disjoint_left]
      intro q hqa hqb
      obtain ⟨hqa, h2⟩ := mem_powersetCard.mp hqa
      obtain ⟨hqb, _⟩ := mem_powersetCard.mp hqb
      have hsub : q ⊆ a ∩ b :=
        subset_inter (hqa.trans sdiff_subset) (hqb.trans sdiff_subset)
      have hl := h.linear a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
      have hle := card_le_card hsub
      omega
    rw [← card_biUnion hdisj, ← card_powersetCard]
    apply card_le_card
    intro q hq
    obtain ⟨a,ha,hq⟩ := mem_biUnion.mp hq
    obtain ⟨hq,h2⟩ := mem_powersetCard.mp hq
    exact mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (hq hx)).2⟩,h2⟩
  have hm := sum_le_sum (fun a ha => hs a ha)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hm
  by_contra hn
  have hxle : X.card ≤ 3 := by omega
  have he : X.card.choose 2 + (H L).card ≤ 12 := by
    interval_cases hh : X.card <;> norm_num [Nat.choose] <;> omega
  omega

def Support {L : Space} (c : Paint L) (i : Fin 5) : Block :=
  (((T L).attach.filter fun A => c A = i).image Subtype.val).biUnion id

lemma mem_support {L : Space} {c : Paint L} {i : Fin 5} {x : Point} :
    x ∈ Support c i ↔ ∃ A : ↑(T L), c A = i ∧ x ∈ A.val := by
  unfold Support
  simp only [mem_biUnion, mem_image, mem_filter, mem_attach, true_and, id_eq]
  constructor
  · rintro ⟨_, ⟨A, hi, rfl⟩, hx⟩
    exact ⟨A, (mem_filter.mp hi).2, hx⟩
  · rintro ⟨A, hi, hx⟩
    exact ⟨A.val, ⟨A, mem_filter.mpr ⟨mem_attach _ _, hi⟩, rfl⟩, hx⟩

lemma free_high {L : Space} (h : Frame L) {c : Paint L} (x : ↑(H L)) {i : Fin 5}
    (hi : c (home h x) ≠ i) : x.val ∉ Support c i := by
  intro hs
  obtain ⟨A, hA, hx⟩ := mem_support.mp hs
  exact hi ((congrArg c (eq_home h x A hx)).symm.trans hA)

def Edges (C : Finset (Block × Fin 5)) : Space := C.image Prod.fst

def hits (C : Finset (Block × Fin 5)) (x : Point) : Nat := d (Edges C) x

structure Seed {L : Space} (c : Paint L) (C : Finset (Block × Fin 5)) : Prop where
  pair : ∀ e ∈ C, e.1 ∈ P L
  free : ∀ e ∈ C, Disjoint e.1 (Support c e.2)
  matching : ∀ e ∈ C, ∀ f ∈ C, e ≠ f → e.2 = f.2 → Disjoint e.1 f.1
  high : ∀ x ∈ H L, 2 ≤ hits C x
  strict : ∃ z : Point, ∀ x ∈ H L, x ≠ z → 3 ≤ hits C x

lemma high_of_sub {L M : Space} (h : Frame L) (hML : M ⊆ L) {x : Point}
    (hx : 8 ≤ d (P M) x) : x ∈ H L := by
  have hm : d (P M) x ≤ d (P L) x :=
    card_le_card (filter_subset_filter _ (filter_subset_filter _ hML))
  have hi := degree_identity h x
  have hp := degree_pos h x
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

lemma seed_finish {L M : Space} (h : Frame L) (hML : M ⊆ L) (hT : T L ⊆ M)
    {c : Paint L} (hc : Proper c) {C : Finset (Block × Fin 5)} (hC : Seed c C) :
    ∃ (f : ↑(T M) → Fin 5) (N : Fin 5 → Space),
    let E := P M \ univ.biUnion N
    (∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → f A ≠ f D) ∧
    (∀ i, N i ⊆ P M) ∧
    (∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b) ∧
    (∀ (A : ↑(T M)) e, e ∈ N (f A) → Disjoint A.val e) ∧
    (∀ v, d E v ≤ 7) ∧
    ∀ U ⊆ univ.filter (fun v => d E v = 7), U.Nonempty →
      ∃ x ∈ U, (E.filter (fun e => (∃ v ∈ e, 7 < d (P M) v) ∧ x ∈ e ∧ e ⊆ U)).card ≤ 1 := by
  let g (A : ↑(T M)) : ↑(T L) := ⟨A.val, filter_subset_filter _ hML A.property⟩
  let N (i : Fin 5) : Space := (C.filter fun e => e.2 = i).image Prod.fst ∩ P M
  let E := P M \ univ.biUnion N
  have hn (i : Fin 5) (e : Block) : e ∈ N i ↔ (e,i) ∈ C ∧ e ∈ P M := by
    simp only [N, mem_inter, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨⟨a,j⟩, ⟨ha, rfl⟩, rfl⟩, he⟩
      exact ⟨ha, he⟩
    · rintro ⟨he, hm⟩
      exact ⟨⟨(e,i), ⟨he,rfl⟩, rfl⟩,hm⟩
  have hE : E = P M \ Edges C := by
    ext e
    simp only [E, mem_sdiff, mem_biUnion, mem_univ, true_and, hn, Edges, mem_image]
    constructor
    · rintro ⟨hm, he⟩
      refine ⟨hm, ?_⟩
      rintro ⟨⟨a,i⟩, ha, rfl⟩
      exact he ⟨i, ha, hm⟩
    · rintro ⟨hm, he⟩
      exact ⟨hm, fun ⟨i, hi, _⟩ => he ⟨(e,i), hi, rfl⟩⟩
  have hsub : Edges C ⊆ P L := by
    rintro e he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp he
    exact hC.pair q hq
  have hres (v : Point) : d E v ≤ d (P L) v - hits C v := by
    have hq : E.filter (v ∈ ·) ⊆ (P L).filter (v ∈ ·) \ (Edges C).filter (v ∈ ·) := by
      intro e he
      rw [hE] at he
      obtain ⟨he, hv⟩ := mem_filter.mp he
      obtain ⟨hm, hnot⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨filter_subset_filter _ hML hm, hv⟩,
        fun ht => hnot (mem_filter.mp ht).1⟩
    exact (card_le_card hq).trans_eq (card_sdiff_of_subset (filter_subset_filter _ hsub))
  obtain ⟨z, hz⟩ := hC.strict
  have hlim (v : Point) : d E v ≤ 7 := by
    have hr := hres v
    by_cases hh : v ∈ H L
    · have h2 := hC.high v hh
      have hd := (mem_filter.mp hh).2
      omega
    · have hn : d (P L) v ≠ 9 := fun he => hh (mem_filter.mpr ⟨mem_univ _, he⟩)
      have hp := degree_pos h v
      have hi := degree_identity h v
      omega
  refine ⟨fun A => c (g A), N, ?_, fun i e he => ((hn i e).mp he).2, ?_, ?_, hlim, ?_⟩
  · intro A D hne hit
    exact hc (g A) (g D) (fun e => hne (Subtype.ext (congrArg (fun a : ↑(T L) => a.val) e))) hit
  · intro i a ha b hb he
    exact hC.matching _ ((hn i a).mp ha).1 _ ((hn i b).mp hb).1
      (fun e => he (congrArg Prod.fst e)) rfl
  · intro A e he
    apply disjoint_left.mpr
    intro v hv hve
    exact disjoint_left.mp (hC.free _ ((hn _ e).mp he).1) hve
      (mem_support.mpr ⟨g A,rfl,hv⟩)
  · intro U hu hne
    have hzonly (e : Block) (he : e ⊆ U) (v : Point) (hv : v ∈ e)
        (hd : 7 < d (P M) v) : v = z := by
      by_contra hne
      have hvH := high_of_sub h hML (show 8 ≤ d (P M) v by omega)
      have hh := hz v hvH hne
      have h9 := (mem_filter.mp hvH).2
      have hr := hres v
      have ht : d E v = 7 := (mem_filter.mp (hu (he hv))).2
      omega
    by_cases hUz : U ⊆ {z}
    · obtain ⟨x,hx⟩ := hne
      refine ⟨x,hx,?_⟩
      apply le_trans (card_le_card (t := ∅) ?_) (by simp)
      intro e he
      obtain ⟨hmem, _, _, hes⟩ := mem_filter.mp he
      have hs := card_le_card (hes.trans hUz)
      have ht := (mem_filter.mp (mem_sdiff.mp hmem).1).2
      simp at hs
      omega
    · have hex : ∃ x ∈ U, x ≠ z := by
        by_contra hn
        apply hUz
        intro x hx
        exact mem_singleton.mpr (by by_contra hh; exact hn ⟨x,hx,hh⟩)
      obtain ⟨x,hx,hxz'⟩ := hex
      refine ⟨x,hx,?_⟩
      apply le_trans (card_le_card (t := {{x,z}}) ?_) (by simp)
      intro e he
      obtain ⟨hmem, ⟨v,hv,hd⟩, hxe, hes⟩ := mem_filter.mp he
      have heq := hzonly e hes v hv hd
      subst v
      have hsub : ({x,z} : Block) ⊆ e := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have ht := (mem_filter.mp (mem_sdiff.mp hmem).1).2
      have hh := eq_of_subset_of_card_le hsub (by rw [card_pair hxz', ht])
      exact mem_singleton.mpr hh.symm

/- Group codes record the color and the number of high points on a triple.
   Each packed witness records distinct pairs and a matching in each color. -/
private def shapeAux : Nat → Nat → Nat → List (List Nat)
  | _, _, 0 => [[]]
  | 0, _, _+1 => []
  | fuel+1, lo, n+1 => (List.range' lo (15-lo)).flatMap fun k =>
      if k % 3 ≤ n then (shapeAux fuel k (n-k%3)).map (k :: ·) else []

private def shape (lo n : Nat) := shapeAux n lo n

private lemma in_shape_aux {s : List Nat} {lo n fuel : Nat}
    (hs : s.Pairwise (· ≤ ·)) (hb : ∀ k ∈ s, lo ≤ k ∧ k < 15)
    (hn : (s.map fun k => k%3+1).sum = n) (hf : n ≤ fuel) : s ∈ shapeAux fuel lo n := by
  induction s generalizing lo n fuel with
  | nil =>
    have he : n = 0 := hn.symm
    subst n
    cases fuel <;> simp [shapeAux]
  | cons k s ih =>
    obtain ⟨hklo, hkhi⟩ := hb k (by simp)
    have hsum : k%3+1 + (s.map fun k => k%3+1).sum = n := by simpa using hn
    cases n with
    | zero => omega
    | succ n =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [shapeAux]
        refine List.mem_flatMap.mpr ⟨k, List.mem_range'_1.mpr (by omega), ?_⟩
        have hk : k%3 ≤ n := by omega
        rw [if_pos hk]
        apply List.mem_map.mpr
        refine ⟨s, ih (List.pairwise_cons.mp hs).2 ?_ (by omega) (by omega), rfl⟩
        exact fun a ha => ⟨(List.pairwise_cons.mp hs).1 _ ha, (hb a (by simp [ha])).2⟩

private lemma in_shape {s : List Nat} {lo n : Nat}
    (hs : s.Pairwise (· ≤ ·)) (hb : ∀ k ∈ s, lo ≤ k ∧ k < 15)
    (hn : (s.map fun k => k%3+1).sum = n) : s ∈ shape lo n :=
  in_shape_aux hs hb hn le_rfl

private def allowed (n : Nat) (s : List Nat) : Bool :=
  if n = 4 then s.length == 4 && decide s.Nodup
  else if n = 5 then s.all (fun k => k % 3 < 2) else true

private def weight (s : List Nat) (i : Nat) : Nat :=
  (s.map fun k => if k/3 = i then 2^(4*(k%3)) else 0).sum

private def canonical (s : List Nat) : Bool :=
  (List.range 4).all fun i => decide (weight s i ≤ weight s (i+1))

private def keys (n k : Nat) : List (List Nat) :=
  ((shape k (n-(k%3+1))).map (k :: ·)).filter (fun s => allowed n s && canonical s)

private def labelsAux (i : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | k::ks => List.replicate (k%3+1) (i,k/3) ++ labelsAux (i+1) ks

private def labels := labelsAux 0

private def es (w : Nat) : List Nat :=
  ((List.range 20).map fun i => (w >>> (9*i)) &&& 511).filterMap
    fun b => if b = 0 then none else some (b-1)

private def ex (e : Nat) : Nat := e % 8
private def ey (e : Nat) : Nat := e / 8 % 8
private def ec (e : Nat) : Nat := e / 64

private def incident (x e : Nat) : Bool := ex e == x || ey e == x

private def one (n : Nat) (s : List Nat) (e : Nat) : Bool :=
  let l := labels s
  decide (ex e < ey e ∧ ey e < n ∧ ec e < 5 ∧
    (l[ex e]!).1 ≠ (l[ey e]!).1 ∧ (l[ex e]!).2 ≠ ec e ∧ (l[ey e]!).2 ≠ ec e)

private def compatible (e f : Nat) : Prop :=
    (ex e ≠ ex f ∨ ey e ≠ ey f) ∧
    (ec e ≠ ec f ∨
      (ex e ≠ ex f ∧ ex e ≠ ey f ∧ ey e ≠ ex f ∧ ey e ≠ ey f))

private instance (e f : Nat) : Decidable (compatible e f) :=
  inferInstanceAs (Decidable ((_ ∨ _) ∧ (_ ∨ (_ ∧ _ ∧ _ ∧ _))))

private def check (n : Nat) (s : List Nat) (w : Nat) : Bool :=
  let ee := es w
  ee.all (one n s) && decide (ee.Pairwise compatible) &&
    (List.range n).all (fun x => 2 ≤ ee.countP (incident x)) &&
    (List.range n).any (fun z =>
      (List.range n).all (fun x => x == z || decide (3 ≤ ee.countP (incident x))))

private def batch (n : Nat) : List (List Nat) → List Nat → Bool
  | [], [] => true
  | s::ss, w::ws => check n s w && batch n ss ws
  | _, _ => false

private lemma batch_mem {n : Nat} {ss : List (List Nat)} {ws : List Nat}
    (hb : batch n ss ws = true) {s : List Nat} (hs : s ∈ ss) :
    ∃ w, check n s w = true := by
  induction ss generalizing ws with
  | nil => simp at hs
  | cons a aa ih =>
    cases ws with
    | nil => simp [batch] at hb
    | cons w ww =>
      have hb' : check n a w = true ∧ batch n aa ww = true := by
        simpa only [batch, Bool.and_eq_true] using hb
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨w, hb'.1⟩
      · exact ih hb'.2 hs

set_option maxRecDepth 16384 in
private def w4_0 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w4_1 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w4_2 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w4_3 : List Nat := [
  0x221a89325325b
]
set_option maxRecDepth 16384 in
private def w4_4 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w4_5 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w4_6 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w4_7 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w4_8 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w4_9 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w4_10 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w4_11 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w4_12 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w4_13 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w4_14 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w5_0 : List Nat := [
  0x349429a2c98c441b
]
set_option maxRecDepth 16384 in
private def w5_1 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w5_2 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w5_3 : List Nat := [
  0x385b49951988b712,0x385b49951988b712
]
set_option maxRecDepth 16384 in
private def w5_4 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w5_5 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w5_6 : List Nat := [
  0x2c98c421a5126e24e4,0x16434235126e24e1,0x4848d971a893709,0x8434d971a893709,0x16434235126e22e1
]
set_option maxRecDepth 16384 in
private def w5_7 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w5_8 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w5_9 : List Nat := [
  0x26546612d0883712,0x50a48b4631106dc909,0x4ca48c25a1106dc709,0x48a90c2520d08dc4db,0x264c2520d08dc4db,0x244b26310869c4db
]
set_option maxRecDepth 16384 in
private def w5_10 : List Nat := [
  0x249325b3108434e3
]
set_option maxRecDepth 16384 in
private def w5_11 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w5_12 : List Nat := [
  0x68b9142922d18c441b,0x36542922d18c441b,0x34532a330968441b
]
set_option maxRecDepth 16384 in
private def w5_13 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w5_14 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w6_0 : List Nat := [
  0x1d2e24d2b4c66c158923312,0x1c2ea54a88c66c158923312
]
set_option maxRecDepth 16384 in
private def w6_1 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w6_2 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w6_3 : List Nat := [
  0x84541b51ab0d6648cc49d2e2,0x84541b51ab0d6648cc49d2e2,0x422a0dba5c4a3561acc912,0x422a0dba5c4a3561acc912,0x322215b85b4a94d9a8c712,0x422a51ab0d6648cc49d2e2
]
set_option maxRecDepth 16384 in
private def w6_4 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w6_5 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w6_6 : List Nat := [
  0x211506e331274b8956a4,0x211506e331274b8956a4,0x9118b2331274b8956a4,0x144c46c108a836ab5246624e9,0x164c46b108a836a3563a5c912,0x164c46b108a836a3563a5c912,
  0x5931084342b5528e24e9,0x164a46d1488836e3762ad4909,0xc26a1488836e3762ad4909,0xb2621086856e96daa94709,0x612d0a444e3762ad4909,0xd8621086856aa51ba5c911,
  0x622d884342b5528dd311
]
set_option maxRecDepth 16384 in
private def w6_7 : List Nat := [
  0xc26a118b2331274b8956a4
]
set_option maxRecDepth 16384 in
private def w6_8 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w6_9 : List Nat := [
  0x24554a430968d6291106e3312,0x26554a330968d6291106e24ed,0x26554a330968d6291106e24ec,0x132aa51984b46b148883712,0x61291b052220dbadc909,0x61291b052220dbadc909,
  0x1429a2c9a8c6291106dd709,0x61291b0521a11badc909,0x26554a330968d6290d88a22ec,0x132aa51984b46b148883711,0x26554a330948d8291106dd6e4,0x26554a330948d8291106dd6e4,
  0x1329230968d6291106dd4e3,0x132aa30948d8290d08dd6e4,0x9930968d6291106dd4e3
]
set_option maxRecDepth 16384 in
private def w6_10 : List Nat := [
  0x132aa291b0c2230d0a5d6e4,0x995116cc26a118a434eb,0x132aa30948d8290d08dd6e4
]
set_option maxRecDepth 16384 in
private def w6_11 : List Nat := [
  0x995528cc25a358a4441b
]
set_option maxRecDepth 16384 in
private def w6_12 : List Nat := [
  0x995528cc25a358a4441b,0x995528cc25a358a4441b,0x995528cc25a358a4441b,0x99512acc252360a43423,0x995528cc25a358a4441b
]
set_option maxRecDepth 16384 in
private def w6_13 : List Nat := [
  0x99512acc252360a43423
]
set_option maxRecDepth 16384 in
private def w6_14 : List Nat := [
  0x995528cc25a358a4441b
]
set_option maxRecDepth 16384 in
private def w7_0 : List Nat := [
  0xa94d2d4e263360a866249146de4eb,0xa94d2d4e263360a866249146de4eb,0x2a544b43898cd832158923312,0x2a544b43898cd832158923312,0x2a544b43898cd832158923312,0xb14d2b4c273360a846349146de4eb
]
set_option maxRecDepth 16384 in
private def w7_1 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w7_2 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w7_3 : List Nat := [
  0x18888586a39992431b793ad68ad,0x18888586a39992431b793ad68ad,0x188a84662399b2431b793ad68ad,0x152a35a1c8d6649146de2ea,0x162a3561a8e664793b63312,0x162a3561a8e664793b63312,
  0x152a35a1c8d66478baa3312,0x1d2e27a2c546ac391acc912,0x1d2e27a2c546ac391acc912,0x1d2e27a2c546ac391acc912,0x1d2e27a2c536ad3918cd912,0x162a3561a8c873793b63312,
  0x152a35a1c8d66478baa3312,0x188a84662399b2431b793ad68ad
]
set_option maxRecDepth 16384 in
private def w7_4 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w7_5 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w7_6 : List Nat := [
  0x34968ea31118b2451b793ad68ad,0x34968e63215892451b5a2b5e2ea,0x3898cd83215891d4f55a2b63312,0x3898cd83215891d4f55a2b63312,0x3498ce83215891e2ea59ab23312,0x38990d62a118d1e4ed59ab23312,
  0x3498ce83215891e2ea59ab23312,0x34968ea2a118d164ab5248a36f1,0x54231a2c956a48cc49e2ed,0x54231a2c956a48cc49e2ed,0x311ccd82a118d164ab5246624f1,0x34988e631118b164ab523d1db12,
  0x34988e631118b164ab523d1db12,0x34988e62a118d164ab523c5d912,0x34988e6311506d64a3563d1db12,0x54231a2c948ab8cc49e2ed,0x311ccd82a118d164ab5246624f1,0x541b1abc5c6ec592ad4909,
  0x541b1abc5c6ec592ad4909,0x52221a3c5c6ec592ad4909,0x442b1a3c5b6ed5928d5909,0x52221a3c5c6ec592ad4909,0x38988d61b1a8a958a3593d1db11,0x34988e624190ad68aa51bc5d911,
  0x38988d62a0d8d564a3563d1db11,0x188e66c1508c68b255a9232f1
]
set_option maxRecDepth 16384 in
private def w7_7 : List Nat := [
  0x36944e8350d0ade2ea59ab23312,0x3498ce83215891e2ea59ab23312
]
set_option maxRecDepth 16384 in
private def w7_8 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w7_9 : List Nat := [
  0x2a534b53898cd83215892451b,0x58a6d5a6a319d0642b1246624f5,0x2c544ac3518ce832158923312,0x54a896671319b0642b123d1db12,0x54a896671319b0642b123d1db12,0x2a544b33898cd8321589224f4,
  0x54a8966713516c6423163d1db12,0x2c544ac3518ce832158923312,0x58a8d586a2d9d4642b123d1db09,0x58a8d586a2d9d4642b123d1db09,0x58a89366a319d0642b123cdd909,0x58a89566a2d9d46423163d1db09,
  0x2c5446a319d0642b123cdd909,0x58a89565b3a9a85823193d1db11,0x2c544ab321a8e62c1908de911,0x58a89566a2d9d46423163d1db11,0x54a8966712d9b454231a3c9d6e4,0x54a8966712d9b454231a3c9d6e4,
  0x54a696671311b054231a3c9d6e4,0x54a696671311ac541b1abc9c6ec,0x54a696671311b054231a3c9d6e4,0x54a696671311ac541b1abc9c6ec,0x2a56671311b054231a3c9d6e4
]
set_option maxRecDepth 16384 in
private def w7_10 : List Nat := [
  0x2c544ac3518ce832158923312,0x2ad32b239984d42c110c5e8ed,0x2ad42b2321c4d43414889e6ec,0x2ad42b2399a4b431110b1e8ed,0x2a544b4389a8c63215891e6ec
]
set_option maxRecDepth 16384 in
private def w7_11 : List Nat := [
  0x134a1559a4c473188a846f4
]
set_option maxRecDepth 16384 in
private def w7_12 : List Nat := [
  0x74b89e6b14dab4d4633a0c85624,0x74b89e6b14dab4d4633a0c85624,0x74b69e6b1512b0d4633a0c85624,0x74b69e6b1512acd45b3a8c8462c,0x74b69e6b1512b0d4633a0c85624,0x74b69e6b1512acd45b3a8c8462c,
  0x3a5e6b1512b0d4633a0c85624
]
set_option maxRecDepth 16384 in
private def w7_13 : List Nat := [
  0x74b69e6b1512b0d4633a0c85624
]
set_option maxRecDepth 16384 in
private def w7_14 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w8_0 : List Nat := [
  0x1d8b06b298d48de2fa6dae564ad,0x1d8b06b298d48de2fa6dae564ad,0x1d8906d298d48de2fa6dae554b5,0x172b2561acf8751d8d05b299146df4f3,0x162ba521ccd87d1d8d05af9793ae451b,0x162ba521ccd87d1d8d05af9793ae451b,
  0x162ba521ccd87d1d8d05af9793ae451b,0x1f2f275ae948b6399b0fa3b1a0b63312,0x1f2f275ae948b6399b0fa3b1a0b63312,0x1f2f275aa978b5399b0fa3b1a0b63312,0x1f2f275aa968bd39990fc3b160d63312,0x1629a5f1ccd87d1d8b468f9793ae451b,
  0x162aa5e1ccd87d1d8d05af9793ae451b,0x198b07b2989491e2da7dae554b5
]
set_option maxRecDepth 16384 in
private def w8_1 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w8_2 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w8_3 : List Nat := [
  0x94c6a46f17d36d72aa5a9ece86d,0x94c6a46f17d36d72aa5a9ece86d,0x94c6a46f17d36d72a25b1ecd875,0x94c6a46f1693f172a25b1ecd875,0xc4742b121ecd87594c6a46f97936d7ab6,0xc454231e1ecd87594c8a36b95a2b5f4f3,
  0xa464231e1ecd87578be9d6b95a2b6451b,0xa464231e1ecd87578be9d6b95a2b6451b,0xa464231e1ecd87578be9d6b95a2b6451b,0x8434331f1ecd87578be9d6b956ad2451b,0xa464231e1ecd87578be9d6b95a2b6451b,0xc4742b122cd58bd3d9d0db299146df2f2,
  0x622a118f172ac5a9ece86d9146df4f6,0x622a118f172ac5a9ece86d9146df4f6,0x623a1589166ac5e9ece86d9146df2f2,0xc454231e2cd48be3d9b0eaf9793b63312,0xc454231e2cd48be3d9b0eaf9793b63312,0xc454231e2ad68bd3d9b0eaf9793b63312,
  0xc4442b1e2cd58bd3d990ecf9753d63312,0x621a118f972ac5a9ecda749146df4f6,0x622a118f166ac5e9ece86d9146df2f2,0x622a118f1f2f2722cd58bd3d9d0db12,0x622a118f1f2f2722cd58bd3d9d0db12,0x622a118f1f2f2722cd58bd3d9d0db12,
  0x6222158f1f2ea7a2cd48be3d9b0eb12,0x6222158f1f2ea7aacd58bd3d9d0db12,0xc434231f2d556bc3e9b0e6f9793b63312,0xc454241dad556bc3e9ccd8f9793b63312,0xc4442b1e2cd58bd3d990ecf9753d63312,0x6222158f166ac5e9ece86d90c69f2f2,
  0x847c1a199c8c67c78badf4b956ad2451b,0xa464231e1ecd87578be9d6b95a2b6451b
]
set_option maxRecDepth 16384 in
private def w8_4 : List Nat := [
  0x94c6a46f1693f172a25b1ecd875
]
set_option maxRecDepth 16384 in
private def w8_5 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w8_6 : List Nat := [
  0x188e8562494c6a46f97936d7ab6,0x1c4d4633e0e4642b124a6451b7d3cd7ab6,0x184b47b3b0c47423163e5e4eb9146d78b5,0x1a4b4733e8c47423163e5e4eb9146d78b5,0x188e8562494c8a36bb5a2b5f2f2,0x1c4d4633e0e4642b122ed68ad9146df4f6,
  0x1c4d4633e0e4642b122ed68ad9146df4f6,0x1a4b4733e8c4742b122ed68ad9146df2f2,0x188e856247cba9eabb5a2b63312,0x188e856247cba9eabb5a2b63312,0x188e856247cba9eabb5a2b63312,0x188e856247cb89ecbb562d63312,
  0x1c4b46b3e8e46423162ed5ab49146df4f6,0x1a4b4733e8c47423162ed68ad9146df2f2,0x188e8482b7cbc9dabd562ce3312,0x188e8482b7cbc9dabd59ab23312,0x188e856247cb89ecbb562d63312,0x164d4733e8c4442b1e2ed68ad90c69f2f2,
  0x184d4733e0c4742b122ed68ad94c8a36f9,0x1a4e4633e0c4742b122ed68ad9146df2f6,0xd272319f0623a1589176b456c8a36f9,0x1c4f463360e4642b122ed68ad7ebda3312,0x1c4f463360e4642b122ed68ad7ebda3312,0x1a4e4633e0c4742b122ed68ad7cbd63312,
  0x1c4d4633e0e4642b122ed58b57ebda3312,0xd25a399f4623a118b176b456c8a36f9,0x1a4e4633e0c4742b122ed58b57cbd1db12,0x1a4e4633e0c4742b122ed58b57cbd1db12,0x1a4e4633e0c4742b122ed58b57cbd1db12,0x1a4e45b3e8c454231e2ed48b67cbb1eb12,
  0x1a4e45b3e8c454231e2ed58b57cbd1db12,0x1c4b4633f0e4642415ad558bb7ebda3312,0x1a4e4633e0c4742415af566ac7cbd63312,0x1c4d4633e0e4642b122ed58b57ebda3312,0x1c4d4633e0e4642b123cdd8fd5dad15b09,0x1c4d4633e0e4642b123cdd8fd5dad15b09,
  0x1c4d4633e0e4642b123cdd8fd5dad15b09,0x1c4c46b3e0e454231a3cdc8fe5dab16b09,0x1c4c46b3e0e4541b1abcdd8fd5dad15b09,0x1c4c46b3e0e454231a3cdc8fe5dab16b09,0xe26a3e0e4342b1abcdd8fd5dad15b09,0xd25a399f4623a118b176b456c8a36f9,
  0x124b6753f0c47823152f556b27cbd1db11,0x1a4b6753d0c47823152f564ab7cbd1db11,0x1a4c8723d8c4782215ae946b67cbb1eb11,0x1a4e45b3e8c454231e2ed58b57cbd1db11,0xd263391f06224150ed74b3563e5eb19
]
set_option maxRecDepth 16384 in
private def w8_7 : List Nat := [
  0x18cd8713d0cc7c19112ed5ab490c69f2f2,0x1acb27a3a8cc52221e2ed68ad90c69f2f2,0x120f822327aba9f2bd562ce3312,0x168c4343b7abe5d4bd59ab23312,0x188e856247cb89ecbb562d63312,0x164d4733e8c4442b1e2ed68ad90c69f2f2
]
set_option maxRecDepth 16384 in
private def w8_8 : List Nat := [
]
set_option maxRecDepth 16384 in
private def w8_9 : List Nat := [
  0x28554bb5a1c4f463360e4642b124a6451b,0x2a534bb5a9c4f463360e4642b1248a36fe,0x1529a5dad4e27a319b0723215892451b,0x389e8c66c1c8c856248cc49faf6,0x389e8c66c1c8c856248cc49faf6,0x2a544bb5a1c4f463360e4642b1246624fd,
  0x389e8c66c1c8c856248cc49faf6,0x152925e2d4e25a3d9b47232118b2451b,0x2a544bb5a1c4f463360e4642b123f5ed12,0x2a544bb5a1c4f463360e4642b123f5ed12,0x2a544bb5a1c4f463360e4642b123f1eb12,0x2a544bb5a1c4f463360e4642b123f5ed12,
  0x2a544bb5a1c4f45b368e46423163f1eb12,0x389e8c66c1c8c8482b8cc49faf6,0x2a534b55d9c4f463360e4642415c6624fd,0x389e8c66c1c8c856248cc49faf6,0x389e8c66c1c8c856247dbd1db09,0x389e8c66c1c8c856247dbd1db09,
  0x389e8c66c1c8c856247dbd1db09,0x389a8c67c1c8c856247dbb1eb09,0x389a8b67d1c8c8462c7dbd1db09,0x389a8c67c1c8c856247dbb1eb09,0x38968d67d1c888662c7dbd1db09,0x142ba55ad0e25a3d9b47232118b2451b,
  0x22536b55f1c4f862358e46823153f5ed11,0x2a536bd591c4d8623d8e46823153f1eb11,0x2a548ba599c4f862358e4682a11bf5ed11,0x2a544bb5a1c4f45b368e46423163f1eb11,0x152a25dad0e2633d1b07224190ae32fd,0x2a544b35e1c4f463360e4642b123ede8ed,
  0x2a544b35e1c4f463360e4642b123ede8ed,0x2a544b35e1c4f463360e4642b123ede8ed,0x2a534b35e9c4d4633e0e4642b123edd8f5,0x2a544b35e1c4d45b3e8e46423163ede8ed,0x2a534b35e9c4d4633e0e4642b123edd8f5,0x2a524bc5a9c4b46b3e8e44433163ede8ed,
  0x2a544b35e1c4d45b3e8e46423163ede8ed
]
set_option maxRecDepth 16384 in
private def w8_10 : List Nat := [
  0x29162aa5d9b4a27a3a0d4721a15c6624fd,0x389e8c66c1c8c856248cc49faf6,0x24534b55f148b27d3b0cc782214bede8ed,0x24958b55c9acb47d388cc782214bede8ed,0x28d34b95b1ace8613d0cc7829113edd8f5,0x28d52b25e1ace25a3e8cc7222163ede8ed,
  0x2a534b35e9c4d4633e0e4642b123edd8f5,0x2a524bc5a9c4b46b3e8e44433163ede8ed
]
set_option maxRecDepth 16384 in
private def w8_11 : List Nat := [
  0x136bd54ac8d862389ec68231c8a9f8f5,0x136bd54ac8d862389ec68231c8a9f8f5
]
set_option maxRecDepth 16384 in
private def w8_12 : List Nat := [
  0x54a8976b4389e8c66c1c8c85624,0x54a8976b4389e8c66c1c8c85624,0x54a8976b4389e8c66c1c8c85624,0x54a8976b4389e8c66c1c8c85624,0x54a8976b4389e8b66d1c8c8462c,0x54a8976b4389e8c66c1c8c85624,
  0x54a4978b538968f66d1c888662c,0x54a8976b4389e8b66d1c8c8462c
]
set_option maxRecDepth 16384 in
private def w8_13 : List Nat := [
  0x54a8976b4389e8c66c1c8c85624,0x54a4978b538968f66d1c888662c
]
set_option maxRecDepth 16384 in
private def w8_14 : List Nat := [
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok4_0 : batch 4 (keys 4 0) w4_0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok4_1 : batch 4 (keys 4 1) w4_1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok4_2 : batch 4 (keys 4 2) w4_2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok4_3 : batch 4 (keys 4 3) w4_3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok4_4 : batch 4 (keys 4 4) w4_4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok4_5 : batch 4 (keys 4 5) w4_5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok4_6 : batch 4 (keys 4 6) w4_6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok4_7 : batch 4 (keys 4 7) w4_7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok4_8 : batch 4 (keys 4 8) w4_8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok4_9 : batch 4 (keys 4 9) w4_9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok4_10 : batch 4 (keys 4 10) w4_10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok4_11 : batch 4 (keys 4 11) w4_11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok4_12 : batch 4 (keys 4 12) w4_12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok4_13 : batch 4 (keys 4 13) w4_13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok4_14 : batch 4 (keys 4 14) w4_14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok5_0 : batch 5 (keys 5 0) w5_0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok5_1 : batch 5 (keys 5 1) w5_1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok5_2 : batch 5 (keys 5 2) w5_2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok5_3 : batch 5 (keys 5 3) w5_3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok5_4 : batch 5 (keys 5 4) w5_4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok5_5 : batch 5 (keys 5 5) w5_5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok5_6 : batch 5 (keys 5 6) w5_6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok5_7 : batch 5 (keys 5 7) w5_7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok5_8 : batch 5 (keys 5 8) w5_8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok5_9 : batch 5 (keys 5 9) w5_9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok5_10 : batch 5 (keys 5 10) w5_10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok5_11 : batch 5 (keys 5 11) w5_11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok5_12 : batch 5 (keys 5 12) w5_12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok5_13 : batch 5 (keys 5 13) w5_13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok5_14 : batch 5 (keys 5 14) w5_14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok6_0 : batch 6 (keys 6 0) w6_0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok6_1 : batch 6 (keys 6 1) w6_1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok6_2 : batch 6 (keys 6 2) w6_2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok6_3 : batch 6 (keys 6 3) w6_3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok6_4 : batch 6 (keys 6 4) w6_4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok6_5 : batch 6 (keys 6 5) w6_5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok6_6 : batch 6 (keys 6 6) w6_6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok6_7 : batch 6 (keys 6 7) w6_7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok6_8 : batch 6 (keys 6 8) w6_8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok6_9 : batch 6 (keys 6 9) w6_9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok6_10 : batch 6 (keys 6 10) w6_10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok6_11 : batch 6 (keys 6 11) w6_11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok6_12 : batch 6 (keys 6 12) w6_12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok6_13 : batch 6 (keys 6 13) w6_13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok6_14 : batch 6 (keys 6 14) w6_14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok7_0 : batch 7 (keys 7 0) w7_0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok7_1 : batch 7 (keys 7 1) w7_1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok7_2 : batch 7 (keys 7 2) w7_2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok7_3 : batch 7 (keys 7 3) w7_3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok7_4 : batch 7 (keys 7 4) w7_4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok7_5 : batch 7 (keys 7 5) w7_5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok7_6 : batch 7 (keys 7 6) w7_6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok7_7 : batch 7 (keys 7 7) w7_7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok7_8 : batch 7 (keys 7 8) w7_8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok7_9 : batch 7 (keys 7 9) w7_9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok7_10 : batch 7 (keys 7 10) w7_10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok7_11 : batch 7 (keys 7 11) w7_11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok7_12 : batch 7 (keys 7 12) w7_12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok7_13 : batch 7 (keys 7 13) w7_13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok7_14 : batch 7 (keys 7 14) w7_14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok8_0 : batch 8 (keys 8 0) w8_0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok8_1 : batch 8 (keys 8 1) w8_1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok8_2 : batch 8 (keys 8 2) w8_2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok8_3 : batch 8 (keys 8 3) w8_3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok8_4 : batch 8 (keys 8 4) w8_4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok8_5 : batch 8 (keys 8 5) w8_5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok8_6 : batch 8 (keys 8 6) w8_6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok8_7 : batch 8 (keys 8 7) w8_7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok8_8 : batch 8 (keys 8 8) w8_8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok8_9 : batch 8 (keys 8 9) w8_9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok8_10 : batch 8 (keys 8 10) w8_10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok8_11 : batch 8 (keys 8 11) w8_11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok8_12 : batch 8 (keys 8 12) w8_12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok8_13 : batch 8 (keys 8 13) w8_13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok8_14 : batch 8 (keys 8 14) w8_14 = true := by decide +kernel
private theorem wide_table {n k : Nat} (hn : 4 ≤ n ∧ n ≤ 8) (hk : k < 15)
    {s : List Nat} (hs : s ∈ keys n k) : ∃ w, check n s w = true := by
  obtain ⟨hlo,hhi⟩ := hn
  interval_cases n
  · interval_cases k
    · exact batch_mem ok4_0 hs
    · exact batch_mem ok4_1 hs
    · exact batch_mem ok4_2 hs
    · exact batch_mem ok4_3 hs
    · exact batch_mem ok4_4 hs
    · exact batch_mem ok4_5 hs
    · exact batch_mem ok4_6 hs
    · exact batch_mem ok4_7 hs
    · exact batch_mem ok4_8 hs
    · exact batch_mem ok4_9 hs
    · exact batch_mem ok4_10 hs
    · exact batch_mem ok4_11 hs
    · exact batch_mem ok4_12 hs
    · exact batch_mem ok4_13 hs
    · exact batch_mem ok4_14 hs
  · interval_cases k
    · exact batch_mem ok5_0 hs
    · exact batch_mem ok5_1 hs
    · exact batch_mem ok5_2 hs
    · exact batch_mem ok5_3 hs
    · exact batch_mem ok5_4 hs
    · exact batch_mem ok5_5 hs
    · exact batch_mem ok5_6 hs
    · exact batch_mem ok5_7 hs
    · exact batch_mem ok5_8 hs
    · exact batch_mem ok5_9 hs
    · exact batch_mem ok5_10 hs
    · exact batch_mem ok5_11 hs
    · exact batch_mem ok5_12 hs
    · exact batch_mem ok5_13 hs
    · exact batch_mem ok5_14 hs
  · interval_cases k
    · exact batch_mem ok6_0 hs
    · exact batch_mem ok6_1 hs
    · exact batch_mem ok6_2 hs
    · exact batch_mem ok6_3 hs
    · exact batch_mem ok6_4 hs
    · exact batch_mem ok6_5 hs
    · exact batch_mem ok6_6 hs
    · exact batch_mem ok6_7 hs
    · exact batch_mem ok6_8 hs
    · exact batch_mem ok6_9 hs
    · exact batch_mem ok6_10 hs
    · exact batch_mem ok6_11 hs
    · exact batch_mem ok6_12 hs
    · exact batch_mem ok6_13 hs
    · exact batch_mem ok6_14 hs
  · interval_cases k
    · exact batch_mem ok7_0 hs
    · exact batch_mem ok7_1 hs
    · exact batch_mem ok7_2 hs
    · exact batch_mem ok7_3 hs
    · exact batch_mem ok7_4 hs
    · exact batch_mem ok7_5 hs
    · exact batch_mem ok7_6 hs
    · exact batch_mem ok7_7 hs
    · exact batch_mem ok7_8 hs
    · exact batch_mem ok7_9 hs
    · exact batch_mem ok7_10 hs
    · exact batch_mem ok7_11 hs
    · exact batch_mem ok7_12 hs
    · exact batch_mem ok7_13 hs
    · exact batch_mem ok7_14 hs
  · interval_cases k
    · exact batch_mem ok8_0 hs
    · exact batch_mem ok8_1 hs
    · exact batch_mem ok8_2 hs
    · exact batch_mem ok8_3 hs
    · exact batch_mem ok8_4 hs
    · exact batch_mem ok8_5 hs
    · exact batch_mem ok8_6 hs
    · exact batch_mem ok8_7 hs
    · exact batch_mem ok8_8 hs
    · exact batch_mem ok8_9 hs
    · exact batch_mem ok8_10 hs
    · exact batch_mem ok8_11 hs
    · exact batch_mem ok8_12 hs
    · exact batch_mem ok8_13 hs
    · exact batch_mem ok8_14 hs
private lemma compatible_symm {e f : Nat} (h : compatible e f) : compatible f e := by
  unfold compatible at *
  tauto

private lemma check_seed {L : Space} {c : Paint L} {n : Nat} {s : List Nat} {w : Nat}
    (hc : check n s w = true) (f : Nat → Point)
    (hf : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (hcover : ∀ x ∈ H L, ∃ i < n, f i = x)
    (hpair : ∀ i < n, ∀ j < n, (labels s)[i]!.1 ≠ (labels s)[j]!.1 →
      ({f i, f j} : Block) ∈ P L)
    (hfree : ∀ i < n, ∀ j : Fin 5, (labels s)[i]!.2 ≠ j.val →
      f i ∉ Support c j) :
    ∃ C, Seed c C := by
  classical
  simp only [check, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hs, hp⟩, hh⟩, hstrict⟩ := hc
  have valid (e : Nat) (he : e ∈ es w) : ex e < ey e ∧ ey e < n ∧ ec e < 5 ∧
      (labels s)[ex e]!.1 ≠ (labels s)[ey e]!.1 ∧
      (labels s)[ex e]!.2 ≠ ec e ∧ (labels s)[ey e]!.2 ≠ ec e :=
    of_decide_eq_true ((List.all_eq_true.mp hs) e he)
  let F (e : Nat) : Block := {f (ex e), f (ey e)}
  let color (e : Nat) : Fin 5 := ⟨ec e % 5, Nat.mod_lt _ (by decide)⟩
  have cval (e : Nat) (he : e ∈ es w) : (color e).val = ec e :=
    Nat.mod_eq_of_lt (valid e he).2.2.1
  have hp' : (es w).Pairwise compatible := of_decide_eq_true hp
  have hcompat (e : Nat) (he : e ∈ es w) (j : Nat) (hj : j ∈ es w)
      (hn : e ≠ j) : compatible e j :=
    by
      obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp he
      obtain ⟨k,hk,hkj⟩ := List.mem_iff_getElem.mp hj
      have hn' : i ≠ k := by
        intro heq
        subst k
        exact hn (hei.symm.trans hkj)
      rcases lt_or_gt_of_ne hn' with h | h
      · exact hei ▸ hkj ▸ List.pairwise_iff_getElem.mp hp' i k hi hk h
      · exact compatible_symm (hkj ▸ hei ▸ List.pairwise_iff_getElem.mp hp' k i hk hi h)
  let C := (es w).toFinset.image fun e => (F e,color e)
  have him : Edges C = (es w).toFinset.image F := by
    simp [Edges, C, image_image, Function.comp_def]
  have keyInj : Set.InjOn F ((es w).toFinset : Set Nat) := by
    intro e he j hj heq
    by_contra hne
    have hae := valid e (List.mem_toFinset.mp he)
    have haj := valid j (List.mem_toFinset.mp hj)
    have hex : ex e = ex j := by
      have h₁ : f (ex e) = f (ex j) ∨ f (ex e) = f (ey j) := by
        have h : f (ex e) ∈ F j := heq ▸ mem_insert_self _ _
        simpa only [F, mem_insert, mem_singleton] using h
      have h₂ : f (ey e) = f (ex j) ∨ f (ey e) = f (ey j) := by
        have h : f (ey e) ∈ F j := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        simpa only [F, mem_insert, mem_singleton] using h
      rcases h₁ with h₁ | h₁
      · exact hf _ (by omega) _ (by omega) h₁
      rcases h₂ with h₂ | h₂
      · have h1 := hf _ (by omega) _ (by omega) h₁
        have h2 := hf _ (by omega) _ (by omega) h₂
        omega
      · have h1 := hf _ (by omega) _ (by omega) h₁
        have h2 := hf _ (by omega) _ (by omega) h₂
        omega
    have hey : ey e = ey j := by
      have h : f (ey e) ∈ F j := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases (show f (ey e) = f (ex j) ∨ f (ey e) = f (ey j) by
        simpa only [F, mem_insert, mem_singleton] using h) with ha | ha
      · have h1 := hf _ (by omega) _ (by omega) ha
        omega
      · exact hf _ (by omega) _ (by omega) ha
    exact (hcompat e (List.mem_toFinset.mp he) j (List.mem_toFinset.mp hj) hne).1.elim
      (fun h => h hex) (fun h => h hey)
  have hnodup : (es w).Nodup := hp'.imp fun h e => h.1.elim (fun hn => hn (congrArg ex e))
    (fun hn => hn (congrArg ey e))
  have hit_count (i : Nat) (hi : i < n) : hits C (f i) = (es w).countP (incident i) := by
    let a := (es w).filter (incident i)
    have hcard : a.toFinset.card = (es w).countP (incident i) := by
      rw [List.toFinset_card_of_nodup (hnodup.filter _), List.countP_eq_length_filter]
    rw [hits, d, him, ← hcard]
    have hEq : ((es w).toFinset.image F).filter (f i ∈ ·) = a.toFinset.image F := by
      ext r
      simp only [mem_filter, mem_image, List.mem_toFinset, a, List.mem_filter]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hr⟩
        have hv := valid e he
        refine ⟨e, ⟨he, ?_⟩, rfl⟩
        simp only [incident, Bool.or_eq_true, beq_iff_eq]
        have hm : f i = f (ex e) ∨ f i = f (ey e) := by
          simpa only [F, mem_insert, mem_singleton] using hr
        exact hm.imp (fun h => (hf _ hi _ (by omega) h).symm)
          (fun h => (hf _ hi _ (by omega) h).symm)
      · rintro ⟨e, ⟨he, ht⟩, rfl⟩
        refine ⟨⟨e,he,rfl⟩, ?_⟩
        simp only [incident, Bool.or_eq_true, beq_iff_eq] at ht
        simp only [F, mem_insert, mem_singleton]
        exact ht.imp (fun h => (congrArg f h).symm) (fun h => (congrArg f h).symm)
    rw [hEq, card_image_of_injOn]
    exact keyInj.mono (by intro e he; simpa [a] using (List.mem_filter.mp (List.mem_toFinset.mp he)).1)
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    have hv := valid e (List.mem_toFinset.mp he)
    exact hpair _ (by omega) _ hv.2.1 hv.2.2.2.1
  · rintro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    have he' := List.mem_toFinset.mp he
    have hv := valid e he'
    rw [disjoint_left]
    intro x hx hS
    change x ∈ F e at hx
    simp only [F, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hfree _ (by omega) _ (by rw [cval _ he']; exact hv.2.2.2.2.1) hS
    · exact hfree _ hv.2.1 _ (by rw [cval _ he']; exact hv.2.2.2.2.2) hS
  · rintro p hp q hq hne heq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    have he' := List.mem_toFinset.mp he
    have hj' := List.mem_toFinset.mp hj
    have hae := valid e he'
    have haj := valid j hj'
    have hcj : ec e = ec j := by
      simpa [cval _ he', cval _ hj'] using congrArg Fin.val heq
    have hneq : e ≠ j := fun h => hne (congrArg (fun e => (F e,color e)) h)
    have hcs := (hcompat e he' j hj' hneq).2.resolve_left (not_not_intro hcj)
    apply disjoint_left.mpr
    intro x he hx
    change x ∈ F e at he
    change x ∈ F j at hx
    simp only [F, mem_insert, mem_singleton] at he hx
    rcases he with he | he <;> rcases hx with hx | hx
    · exact hcs.1 (hf _ (by omega) _ (by omega) (he.symm.trans hx))
    · exact hcs.2.1 (hf _ (by omega) _ (by omega) (he.symm.trans hx))
    · exact hcs.2.2.1 (hf _ (by omega) _ (by omega) (he.symm.trans hx))
    · exact hcs.2.2.2 (hf _ (by omega) _ (by omega) (he.symm.trans hx))
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := hcover x hx
    rw [hit_count i hi]
    exact of_decide_eq_true (List.all_eq_true.mp hh i (List.mem_range.mpr hi))
  · obtain ⟨j,hj,hj3⟩ := List.any_eq_true.mp hstrict
    refine ⟨f j, fun x hx hne => ?_⟩
    obtain ⟨i,hi,rfl⟩ := hcover x hx
    rw [hit_count i hi]
    have hok := List.all_eq_true.mp hj3 i (List.mem_range.mpr hi)
    exact of_decide_eq_true (((Bool.or_eq_true_iff.mp hok)).resolve_left
      (fun he => hne (congrArg f (beq_iff_eq.mp he))))

private def fiber {L : Space} (A : ↑(T L)) : Block := A.val ∩ H L

private def groupKey {L : Space} (c : Paint L) (A : ↑(T L)) : Nat :=
  3 * (c A).val + ((fiber A).card - 1)

private noncomputable def groups {L : Space} (c : Paint L) : List ↑(T L) :=
  (((T L).attach.filter fun A => (fiber A).Nonempty).toList).mergeSort
    fun A B => decide (groupKey c A ≤ groupKey c B)

private lemma groups_mem {L : Space} {c : Paint L} {A : ↑(T L)} :
    A ∈ groups c ↔ (fiber A).Nonempty := by
  unfold groups
  rw [(List.mergeSort_perm _ _).mem_iff]
  simp

private lemma key_parts {L : Space} (h : Frame L) {c : Paint L} {A : ↑(T L)}
    (ha : A ∈ groups c) :
    groupKey c A % 3 + 1 = (fiber A).card ∧
    groupKey c A / 3 = (c A).val ∧ groupKey c A < 15 := by
  have hp := card_pos.mpr (groups_mem.mp ha)
  have hl : (fiber A).card ≤ 3 := (card_le_card inter_subset_left).trans_eq (triple_card h A)
  have hq := (c A).isLt
  unfold groupKey
  omega

private noncomputable def pointData {L : Space} (c : Paint L) (i : Nat) :
    List ↑(T L) → List (Point × (Nat × Nat))
  | [] => []
  | A::aa =>
    ((fiber A).toList.map fun x => (x, (i, (c A).val))) ++ pointData c (i+1) aa

private lemma data_labels {L : Space} (h : Frame L) {c : Paint L}
    (aa : List ↑(T L)) (hm : ∀ A ∈ aa, A ∈ groups c) (i : Nat) :
    (pointData c i aa).map Prod.snd = labelsAux i (aa.map (groupKey c)) := by
  induction aa generalizing i with
  | nil => rfl
  | cons A aa ih =>
    have hk := key_parts h (hm A (by simp))
    have hh := ih (fun A ha => hm A (by simp [ha])) (i+1)
    simp [pointData, labelsAux, hh, List.map_map, Function.comp_def, hk.1, hk.2, List.map_const']

private lemma mem_data {L : Space} {c : Paint L} {aa : List ↑(T L)} {i : Nat}
    {p : Point × (Nat × Nat)} (hp : p ∈ pointData c i aa) :
    ∃ A : ↑(T L), (A,p.2.1) ∈ aa.zipIdx i ∧ p.1 ∈ fiber A ∧ p.2.2 = (c A).val := by
  induction aa generalizing i with
  | nil => simp [pointData] at hp
  | cons A aa ih =>
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      exact ⟨A, by simp, by simpa using hx, rfl⟩
    · obtain ⟨B,hB,hp,he⟩ := ih hp
      exact ⟨B, by simpa using Or.inr hB, hp, he⟩

private lemma data_points {L : Space} {c : Paint L} (i : Nat)
    (aa : List ↑(T L)) :
    (pointData c i aa).map Prod.fst = aa.flatMap fun A => (fiber A).toList := by
  induction aa generalizing i with
  | nil => rfl
  | cons A aa ih =>
    simp [pointData, List.map_map, Function.comp_def, ih]

private noncomputable def baseGroups (L : Space) : List ↑(T L) :=
  ((T L).attach.filter fun A => (fiber A).Nonempty).toList

private noncomputable def mass {L : Space} (c : Paint L) (i : Fin 5) : Nat :=
  ((baseGroups L).map fun A =>
    if c A = i then 2^(4*((fiber A).card-1)) else 0).sum

private lemma weight_mass {L : Space} (h : Frame L) (c : Paint L) (i : Fin 5) :
    weight ((groups c).map (groupKey c)) i.val = mass c i := by
  unfold weight mass
  simp only [List.map_map, Function.comp_def]
  have he : ((groups c).map (fun A =>
      (if groupKey c A / 3 = i.val then 2 ^ (4 * (groupKey c A % 3)) else 0))) =
      (groups c).map (fun A => if c A = i then 2^(4*((fiber A).card-1)) else 0) := by
    apply List.map_congr_left
    intro A hA
    have hok := key_parts h hA
    have he : groupKey c A % 3 = (fiber A).card - 1 := by omega
    simp [he, hok.2.1, Fin.val_inj]
  rw [he]
  have hp : (groups c).Perm (baseGroups L) := List.mergeSort_perm _ _
  exact (hp.map _).sum_eq

private lemma normalize {L : Space} (h : Frame L) (c : Paint L) :
    ∃ e : Fin 5 ≃ Fin 5,
      canonical ((groups (fun A => e.symm (c A))).map (groupKey (fun A => e.symm (c A)))) = true := by
  let le (a b : Fin 5) : Bool := decide (mass c a ≤ mass c b)
  have htrans (a b d : Fin 5) (h₁ : le a b) (h₂ : le b d) : le a d :=
    decide_eq_true (Nat.le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂))
  have htot (a b : Fin 5) : le a b || le b a := by
    rw [Bool.or_eq_true]
    exact (Nat.le_total (mass c a) (mass c b)).imp decide_eq_true decide_eq_true
  let li := (List.finRange 5).mergeSort le
  have hperm : li.Perm (List.finRange 5) := List.mergeSort_perm _ _
  have hlen : li.length = 5 := by simpa using hperm.length_eq
  have hN : li.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange _)
  let f (i : Fin 5) : Fin 5 := li.get (Fin.cast hlen.symm i)
  have hinj : Function.Injective f := fun a b e =>
    (Fin.cast_injective hlen.symm) ((List.nodup_iff_injective_get.mp hN) e)
  let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩
  let u : Paint L := fun A => e.symm (c A)
  have hmass (i : Fin 5) : mass u i = mass c (e i) := by
    unfold mass
    congr 1
    apply List.map_congr_left
    intro A _
    have he : e.symm (c A) = i ↔ c A = e i := e.symm_apply_eq
    simp [u, he]
  have hsort : li.Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort (le := le) htrans htot (List.finRange 5)
  refine ⟨e,?_⟩
  apply List.all_eq_true.mpr
  intro i hi
  have hii := List.mem_range.mp hi
  let a : Fin 5 := ⟨i,by omega⟩
  let b : Fin 5 := ⟨i+1,by omega⟩
  change decide (weight ((groups u).map (groupKey u)) a.val ≤
    weight ((groups u).map (groupKey u)) b.val) = true
  rw [weight_mass h, weight_mass h, hmass, hmass]
  exact List.pairwise_iff_getElem.mp hsort i (i+1) (by omega) (by omega) (by omega)

private lemma group_seed {L : Space} (h : Frame L) {c : Paint L}
    (hn : 4 ≤ (H L).card ∧ (H L).card ≤ 8)
    (hok : allowed (H L).card ((groups c).map (groupKey c)) = true)
    (hcan : canonical ((groups c).map (groupKey c)) = true) :
    ∃ C, Seed c C := by
  classical
  let aa := groups c
  let pp := pointData c 0 aa
  let ps := pp.map Prod.fst
  let ss := aa.map (groupKey c)
  have haa : aa.Nodup := by
    exact (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_toList _)
  have hpN : ps.Nodup := by
    rw [show ps = aa.flatMap (fun A => (fiber A).toList) from data_points 0 aa, List.nodup_flatMap]
    refine ⟨fun A _ => nodup_toList _, ?_⟩
    refine haa.imp ?_
    intro A B hab
    rw [Function.onFun, List.disjoint_left]
    intro x ha hb
    have hxa : x ∈ fiber A := by simpa using ha
    have hxb : x ∈ fiber B := by simpa using hb
    let y : ↑(H L) := ⟨x, (mem_inter.mp hxa).2⟩
    exact hab ((eq_home h y A (mem_inter.mp hxa).1).trans
      (eq_home h y B (mem_inter.mp hxb).1).symm)
  have hpH : ps.toFinset = H L := by
    ext x
    rw [show ps = aa.flatMap (fun A => (fiber A).toList) from data_points 0 aa]
    simp only [List.mem_toFinset, List.mem_flatMap, mem_toList]
    constructor
    · rintro ⟨A,ha,hx⟩
      exact (mem_inter.mp hx).2
    · intro hx
      let y : ↑(H L) := ⟨x,hx⟩
      exact ⟨home h y, groups_mem.mpr ⟨x,mem_inter.mpr ⟨mem_home h y,hx⟩⟩,
        mem_inter.mpr ⟨mem_home h y,hx⟩⟩
  have hlen : ps.length = (H L).card := by
    rw [← hpH, List.toFinset_card_of_nodup hpN]
  have hlenP : pp.length = (H L).card := by simpa [ps] using hlen
  have hlab : pp.map Prod.snd = labels ss :=
    data_labels h aa (fun _ he => he) 0
  have hls (l : List Nat) (i : Nat) :
      (labelsAux i l).length = (l.map (fun k => k%3+1)).sum := by
    induction l generalizing i with
    | nil => rfl
    | cons a l ih => simp [labelsAux, ih]
  have hsum : (ss.map fun k => k%3+1).sum = (H L).card := by
    rw [← hls ss 0, ← show pp.map Prod.snd = labelsAux 0 ss from hlab]
    simpa using hlenP
  have hsort : ss.Pairwise (· ≤ ·) := by
    apply List.pairwise_map.mpr
    unfold aa groups
    have hh := List.pairwise_mergeSort
      (le := fun (A B : ↑(T L)) => decide (groupKey c A ≤ groupKey c B))
      (fun a b d h₁ h₂ => decide_eq_true (Nat.le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
      (fun a b => Bool.or_eq_true_iff.mpr ((Nat.le_total (groupKey c a) (groupKey c b)).imp decide_eq_true decide_eq_true))
      (((T L).attach.filter fun A => (fiber A).Nonempty).toList)
    simpa using hh
  have hhkeys : ∀ k ∈ ss, k < 15 := by
    rintro k hk
    obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hk
    exact (key_parts h ha).2.2
  have hsne : ss ≠ [] := by
    intro he
    rw [he] at hsum
    simp at hsum
    omega
  obtain ⟨k,ks,hsk⟩ := List.exists_cons_of_ne_nil hsne
  have hks : ks ∈ shape k ((H L).card - (k % 3 + 1)) := by
    apply in_shape (List.pairwise_cons.mp (hsk ▸ hsort)).2
    · intro a ha
      exact ⟨(List.pairwise_cons.mp (hsk ▸ hsort)).1 a ha, hhkeys a (hsk.symm ▸ List.mem_cons_of_mem _ ha)⟩
    · rw [hsk] at hsum
      simp only [List.map_cons, List.sum_cons] at hsum
      omega
  have hkey : ss ∈ keys (H L).card k := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨ks,hks,hsk.symm⟩, by rw [Bool.and_eq_true]; exact ⟨hok,hcan⟩⟩
  obtain ⟨w,hw⟩ := wide_table hn (hhkeys k (hsk.symm ▸ List.mem_cons_self)) hkey
  let f (i : Nat) : Point := ps[i]!
  have hix (i : Nat) (hi : i < (H L).card) :
      f i = pp[i]!.1 ∧ (labels ss)[i]! = pp[i]!.2 := by
    have hie : i < pp.length := by omega
    have his : i < ps.length := by omega
    refine ⟨?_, ?_⟩
    · simp [f, ps, getElem!_pos, hie, his]
    · rw [← hlab]
      simp [getElem!_pos, hie]
  have hspec (i : Nat) (hi : i < (H L).card) :
      ∃ A : ↑(T L), (A,(labels ss)[i]!.1) ∈ aa.zipIdx ∧
        f i ∈ fiber A ∧ (labels ss)[i]!.2 = (c A).val := by
    obtain ⟨hi₁,hi₂⟩ := hix i hi
    have hp : pp[i]! ∈ pp := by
      rw [getElem!_pos pp i (by omega)]
      exact List.getElem_mem _
    simpa only [hi₁, hi₂] using mem_data (i := 0) hp
  apply check_seed hw f
  · intro i hi j hj hEq
    have hi' : i < ps.length := by omega
    have hj' : j < ps.length := by omega
    have he : ps.get ⟨i,hi'⟩ = ps.get ⟨j,hj'⟩ := by
      simpa only [f, getElem!_pos, hi',hj',List.get_eq_getElem] using hEq
    exact congrArg Fin.val ((List.nodup_iff_injective_get.mp hpN) he)
  · intro x hx
    have hm : x ∈ ps := List.mem_toFinset.mp (hpH ▸ hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨i,by omega, getElem!_pos ps i hi⟩
  · intro i hi j hj hne
    obtain ⟨A,ha,hfi,_⟩ := hspec i hi
    obtain ⟨B,hb,hfj,_⟩ := hspec j hj
    let x : ↑(H L) := ⟨f i,(mem_inter.mp hfi).2⟩
    let y : ↑(H L) := ⟨f j,(mem_inter.mp hfj).2⟩
    have hA := eq_home h x A (mem_inter.mp hfi).1
    have hB := eq_home h y B (mem_inter.mp hfj).1
    apply pair_of_outside h x
    intro hhit
    have he := (eq_home h y A (hA.symm ▸ hhit)).trans hB.symm
    have ha' := List.mem_zipIdx' ha
    have hb' := List.mem_zipIdx' hb
    apply hne
    let a : Fin aa.length := ⟨(labels ss)[i]!.1,ha'.1⟩
    let b : Fin aa.length := ⟨(labels ss)[j]!.1,hb'.1⟩
    have hEq : aa.get a = aa.get b := ha'.2.symm.trans (he.trans hb'.2)
    exact congrArg Fin.val ((List.nodup_iff_injective_get.mp haa) hEq)
  · intro i hi j hj
    obtain ⟨A,_,hfi,he⟩ := hspec i hi
    let x : ↑(H L) := ⟨f i,(mem_inter.mp hfi).2⟩
    apply free_high h x
    rw [← eq_home h x A (mem_inter.mp hfi).1]
    exact fun h => hj (he.trans (congrArg Fin.val h))

private def occurrence (F : Fin 3 → Block) (I : Finset (Fin 3)) (x : Point) : Nat :=
  (I.filter fun i => x ∈ F i).card

private lemma sum_occurrence (F : Fin 3 → Block) (I : Finset (Fin 3)) (X : Block) :
    (∑ x ∈ X, occurrence F I x) = ∑ i ∈ I, (F i ∩ X).card := by
  classical
  simp only [occurrence, card_filter, Nat.cast_id]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← card_filter]
  congr 1
  ext x
  simp [and_comm]

/- A Hall matching covers every row and each point at the current degree bound.
   Dummy rows have access only to points below that bound. -/
private lemma peel_rows {F : Fin 3 → Block} {k : Nat} (hk : 0 < k)
    (hs : ∀ i, (F i).card = k) (ho : ∀ x, occurrence F univ x ≤ k) :
    ∃ f : Fin 3 → Point, Function.Injective f ∧ (∀ i, f i ∈ F i) ∧
      ∀ x, occurrence F univ x = k → x ∈ (univ : Finset (Fin 3)).image f := by
  classical
  let cast : Fin 3 ↪ Point :=
    ⟨fun i => ⟨i.val, i.isLt.trans (by decide)⟩,
      fun {_ _} h => Fin.ext (congrArg (fun x : Point => x.val) h)⟩
  let Q : Block := univ.filter fun x => occurrence F univ x = k
  let R (U : Block) := univ.filter fun i : Fin 3 => cast i ∈ U
  let G (v : Point) : Block := if hv : v.val < 3 then F ⟨v.val,hv⟩ else univ \ Q
  have hG (i : Fin 3) : G (cast i) = F i := by
    change (if hi : i.val < 3 then F ⟨i.val,hi⟩ else univ \ Q) = F i
    rw [dif_pos i.isLt]
  have hall (U : Block) : U.card ≤ (U.biUnion G).card := by
    let I := R U
    let W := I.biUnion F
    have hWI : W ⊆ U.biUnion G := by
      intro x hx
      obtain ⟨i,hi,hix⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨cast i, (mem_filter.mp hi).2, hG i ▸ hix⟩
    have hFI (i : Fin 3) (hi : i ∈ I) : F i ∩ W = F i :=
      inter_eq_left.mpr (fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩)
    have hcount : (∑ x ∈ W, occurrence F I x) = I.card * k := by
      rw [sum_occurrence, sum_congr rfl (fun i hi => (congrArg card (hFI i hi)).trans (hs i)),
        sum_const, smul_eq_mul]
    have hinj : I.card ≤ W.card := by
      have hle : (∑ x ∈ W, occurrence F I x) ≤ ∑ _x ∈ W, k :=
        sum_le_sum (fun x _ => (card_le_card (filter_subset_filter _ (subset_univ I))).trans (ho x))
      rw [hcount, sum_const, smul_eq_mul] at hle
      exact Nat.le_of_mul_le_mul_right hle hk
    by_cases hh : ∃ v ∈ U, 3 ≤ v.val
    · obtain ⟨v,hv,hv3⟩ := hh
      have hQ : univ \ Q ⊆ U.biUnion G := by
        intro x hx
        exact mem_biUnion.mpr ⟨v,hv,by simpa [G, show ¬ v.val < 3 by omega] using hx⟩
      have hmiss : Q \ W = univ \ U.biUnion G := by
        apply Subset.antisymm ?_ ?_
        · intro x hx
          obtain ⟨hxQ,hxW⟩ := mem_sdiff.mp hx
          refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
          rintro hx
          obtain ⟨y,hy,hyx⟩ := mem_biUnion.mp hx
          by_cases hy3 : y.val < 3
          · let j : Fin 3 := ⟨y.val,hy3⟩
            have he : cast j = y := Fin.ext rfl
            have hIj : j ∈ I := mem_filter.mpr ⟨mem_univ _, he.symm ▸ hy⟩
            exact hxW (mem_biUnion.mpr ⟨j,hIj,by simpa [G,hy3,j] using hyx⟩)
          · exact (mem_sdiff.mp (by simpa [G,hy3] using hyx : x ∈ univ \ Q)).2 hxQ
        · intro x hx
          have hn := (mem_sdiff.mp hx).2
          exact mem_sdiff.mpr ⟨by by_contra hh; exact hn (hQ (mem_sdiff.mpr ⟨mem_univ _,hh⟩)),
            fun hw => hn (hWI hw)⟩
      let Z : Finset (Fin 3) := univ \ I
      have hO (x : Point) (hx : x ∈ Q \ W) : occurrence F Z x = k := by
        obtain ⟨hxQ,hxW⟩ := mem_sdiff.mp hx
        have he : Z.filter (fun i => x ∈ F i) = univ.filter (fun i => x ∈ F i) := by
          ext i
          simp only [Z, mem_filter, mem_sdiff, mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨fun hi => hxW (mem_biUnion.mpr ⟨i,hi,h⟩),h⟩⟩
        exact (congrArg card he).trans (mem_filter.mp hxQ).2
      have hle := calc
        (Q \ W).card * k = ∑ x ∈ Q \ W, occurrence F Z x := by
          rw [sum_congr rfl hO, sum_const, smul_eq_mul]
        _ = ∑ i ∈ Z, (F i ∩ (Q \ W)).card := sum_occurrence ..
        _ ≤ ∑ _i ∈ Z, k := sum_le_sum (fun i _ => (card_le_card inter_subset_left).trans_eq (hs i))
        _ = Z.card * k := by rw [sum_const, smul_eq_mul]
      have hle' := Nat.le_of_mul_le_mul_right hle hk
      have hZ : Z.card + I.card = 3 := by
        simpa [Z] using card_sdiff_add_card_eq_card (subset_univ I)
      have hW : (Q \ W).card + (U.biUnion G).card = 12 := by
        rw [hmiss]
        simpa using card_sdiff_add_card_eq_card (subset_univ (U.biUnion G))
      have hUI : U.card ≤ I.card + 9 := by
        let D : Block := univ.filter fun x => 3 ≤ x.val
        have hD : D.card = 9 := by decide
        have hUsub : U ⊆ I.map cast ∪ D := by
          intro x hx
          by_cases hx3 : x.val < 3
          · let i : Fin 3 := ⟨x.val,hx3⟩
            have he : cast i = x := Fin.ext rfl
            exact mem_union_left _ (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hx⟩,he⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega⟩)
        exact (card_le_card hUsub).trans ((card_union_le _ _).trans_eq (by rw [card_map,hD]))
      omega
    · have hUsub : U ⊆ I.map cast := by
        intro x hx
        have hx3 : x.val < 3 := Nat.lt_of_not_ge (fun h => hh ⟨x,hx,h⟩)
        let i : Fin 3 := ⟨x.val,hx3⟩
        have he : cast i = x := Fin.ext rfl
        exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hx⟩,he⟩
      exact (card_le_card hUsub).trans ((card_map cast).le.trans (hinj.trans (card_le_card hWI)))
  obtain ⟨g,hg,hgG⟩ := (all_card_le_biUnion_card_iff_exists_injective G).mp hall
  refine ⟨g ∘ cast, hg.comp cast.injective, fun i => hG i ▸ hgG (cast i), ?_⟩
  intro x hx
  have hsur : Function.Surjective g := Finite.surjective_of_injective hg
  obtain ⟨v,hv⟩ := hsur x
  have hv3 : v.val < 3 := by
    by_contra hn
    have hvx : x ∈ univ \ Q := by simpa [G, hn, hv] using hgG v
    exact (mem_sdiff.mp hvx).2 (mem_filter.mpr ⟨mem_univ _,hx⟩)
  let i : Fin 3 := ⟨v.val,hv3⟩
  have he : cast i = v := Fin.ext rfl
  exact mem_image.mpr ⟨i,mem_univ _,by simpa [Function.comp_def,he] using hv⟩

private lemma complete_rows (F : Fin 3 → Block) {k : Nat}
    (hs : ∀ i, (F i).card = k) (ho : ∀ x, occurrence F univ x ≤ k) :
    ∃ g : Fin 3 → Fin k → Point,
      (∀ i, Function.Injective (g i)) ∧
      (∀ j, Function.Injective (fun i => g i j)) ∧
      ∀ i, (univ : Finset (Fin k)).image (g i) = F i := by
  classical
  induction k generalizing F with
  | zero =>
    refine ⟨fun _ i => i.elim0, fun _ i => i.elim0, fun j => j.elim0, fun i => ?_⟩
    simp [card_eq_zero.mp (hs i)]
  | succ k ih =>
    obtain ⟨f,hf,hFm,hM⟩ := peel_rows (Nat.succ_pos k) hs ho
    let R (i : Fin 3) := (F i).erase (f i)
    have hR (i : Fin 3) : (R i).card = k := by simp [R,hFm,hs]
    have hRO (x : Point) : occurrence R univ x ≤ k := by
      by_cases h : occurrence F univ x = k+1
      · obtain ⟨i,_,rfl⟩ := mem_image.mp (hM x h)
        have hsub : (univ.filter fun j => f i ∈ R j) ⊆
            (univ.filter fun j => f i ∈ F j).erase i := by
          intro j hj
          obtain ⟨_,hj⟩ := mem_filter.mp hj
          obtain ⟨hn,hm⟩ := mem_erase.mp hj
          exact mem_erase.mpr ⟨fun h => hn (congrArg f h.symm),mem_filter.mpr ⟨mem_univ _,hm⟩⟩
        have he := card_le_card hsub
        have hi : i ∈ univ.filter (fun j => f i ∈ F j) :=
          mem_filter.mpr ⟨mem_univ _, hFm i⟩
        rw [card_erase_of_mem hi] at he
        change occurrence R univ (f i) ≤ occurrence F univ (f i) - 1 at he
        omega
      · have hhi := ho x
        have hh : occurrence R univ x ≤ occurrence F univ x := by
          apply card_le_card
          intro j hj
          exact mem_filter.mpr ⟨mem_univ _, (mem_erase.mp (mem_filter.mp hj).2).2⟩
        omega
    obtain ⟨g,hgi,hgj,hge⟩ := ih R hR hRO
    let q (i : Fin 3) : Fin (k+1) → Point := Fin.cases (f i) (g i)
    refine ⟨q, ?_, ?_, ?_⟩
    · intro i a b he
      have hne (j : Fin k) : g i j ≠ f i := by
        have hj : g i j ∈ R i := hge i ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
        exact (mem_erase.mp hj).1
      revert he
      refine Fin.cases ?_ (fun a => ?_) a
      · refine Fin.cases (fun _ => rfl) (fun b he => False.elim (hne b he.symm)) b
      · refine Fin.cases (fun he => False.elim (hne a he)) (fun b he => congrArg Fin.succ (hgi i he)) b
    · exact Fin.cases hf hgj
    · intro i
      ext x
      rw [mem_image]
      constructor
      · rintro ⟨j,_,rfl⟩
        refine Fin.cases (hFm i) (fun t => ?_) j
        have ht : g i t ∈ R i := hge i ▸ mem_image.mpr ⟨t,mem_univ _,rfl⟩
        exact (mem_erase.mp ht).2
      · intro hx
        by_cases he : x = f i
        · exact ⟨0,mem_univ _,he.symm⟩
        · have hxR : x ∈ R i := mem_erase.mpr ⟨he,hx⟩
          obtain ⟨j,_,hj⟩ := mem_image.mp (hge i ▸ hxR)
          exact ⟨j.succ,mem_univ _,hj⟩

private def Outside {L : Space} (c : Paint L) (A : ↑(T L)) (i : Fin 5) : Block :=
  univ \ (A.val ∪ Support c i)

private lemma outside_three {L : Space} (h : Frame L) {c : Paint L} (hc : Proper c)
    {A : ↑(T L)} (hA : A.val ⊆ H L) {i : Fin 5} (hi : i ≠ c A)
    (hn : (Outside c A i).Nonempty) : 3 ≤ (Outside c A i).card := by
  classical
  let F : Finset ↑(T L) := (T L).attach.filter fun B => c B = i
  have hD : (F : Set ↑(T L)).PairwiseDisjoint Subtype.val := by
    intro B hB C hC hne
    apply disjoint_left.mpr
    intro v hv hw
    exact hc B C hne ⟨v,mem_inter.mpr ⟨hv,hw⟩⟩
      (((mem_filter.mp hB).2).trans ((mem_filter.mp hC).2).symm)
  have hform : Support c i = F.biUnion Subtype.val := by
    ext x
    rw [mem_support, mem_biUnion]
    constructor
    · rintro ⟨B,hi,hx⟩
      exact ⟨B,mem_filter.mpr ⟨mem_attach _ _,hi⟩,hx⟩
    · rintro ⟨B,hB,hx⟩
      exact ⟨B,(mem_filter.mp hB).2,hx⟩
  have hf : (Support c i).card = 3 * F.card := by
    rw [hform, card_biUnion hD, sum_congr rfl (fun B _ => triple_card h B),
      sum_const, smul_eq_mul, Nat.mul_comm]
  have hadd : (Outside c A i).card + (A.val ∪ Support c i).card = 12 := by
    simpa [Outside] using card_sdiff_add_card_eq_card (subset_univ (A.val ∪ Support c i))
  have hdis : Disjoint A.val (Support c i) := by
    apply disjoint_left.mpr
    intro x hx
    let y : ↑(H L) := ⟨x,hA hx⟩
    have hhome := eq_home h y A hx
    exact free_high h y (by rw [← hhome]; exact hi.symm)
  rw [card_union_of_disjoint hdis, triple_card h A, hf] at hadd
  have hp := card_pos.mpr hn
  omega

/- Three rows of free outside points supply the partners of the isolated triple. -/
private lemma isolated_seed {L : Space} (h : Frame L) {c : Paint L} (hc : Proper c)
    {A : ↑(T L)} (hA : A.val ⊆ H L)
    (hsize : 4 ≤ (H L).card ∧ (H L).card ≤ 5) : ∃ C, Seed c C := by
  classical
  let D : Block := H L \ A.val
  have hD : D.card + 3 = (H L).card := by
    simpa [D, triple_card h A] using card_sdiff_add_card_eq_card hA
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
  let X : ↑(H L) := ⟨x,(mem_sdiff.mp hx).1⟩
  let b := c (home h X)
  let I := univ.filter fun i : Fin 5 => i ≠ c A ∧ (Outside c A i).Nonempty
  let J := I.erase b
  have blocked (i : Fin 5) (hi : i ≠ c A) (hni : i ∉ I) :
      univ \ A.val ⊆ Support c i := by
    intro v hv
    by_contra hn
    have hV : v ∈ Outside c A i := mem_sdiff.mpr ⟨mem_univ _, by
      intro hh
      exact (mem_union.mp hh).elim (mem_sdiff.mp hv).2 hn⟩
    exact hni (mem_filter.mpr ⟨mem_univ _,hi,⟨v,hV⟩⟩)
  have hJ : 3 ≤ J.card := by
    let G : Finset (Fin 5) := (univ.erase (c A)).erase b
    have hG : 3 ≤ G.card := by
      have ha := card_erase_add_one (s := (univ : Finset (Fin 5))) (mem_univ (c A))
      by_cases hm : b ∈ univ.erase (c A)
      · have hd := card_erase_add_one hm
        change G.card + 1 = (univ.erase (c A)).card at hd
        have ht : #(univ : Finset (Fin 5)) = 5 := by decide
        omega
      · rw [show G = univ.erase (c A) from erase_eq_of_notMem hm]
        simpa using (show 3 ≤ #(univ.erase (c A)) by
          have ht : #(univ : Finset (Fin 5)) = 5 := by decide
          omega)
    have hsub : G ⊆ J := by
      intro i hi
      obtain ⟨hib,hiA⟩ := mem_erase.mp hi
      have hia := (mem_erase.mp hiA).1
      have hiI : i ∈ I := by
        by_contra hn
        have hm := blocked i hia hn (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩)
        exact free_high h X hib.symm hm
      exact mem_erase.mpr ⟨hib,hiI⟩
    exact hG.trans (card_le_card hsub)
  obtain ⟨K,hK,hK3⟩ := exists_subset_card_eq hJ
  let eqK := (equivFinOfCardEq hK3).symm
  let col (i : Fin 3) : Fin 5 := (eqK i).val
  have hcol (i : Fin 3) : col i ∈ J := hK (eqK i).property
  have hI (i : Fin 3) : col i ≠ c A ∧ (Outside c A (col i)).Nonempty :=
    (mem_filter.mp (mem_erase.mp (hcol i)).2).2
  have hinj : Function.Injective col := fun i j e => eqK.injective (Subtype.ext e)
  let Q (i : Fin 3) := D ∩ Outside c A (col i)
  have chooseRow (i : Fin 3) :
      ∃ F : Block, F.card = 3 ∧ Q i ⊆ F ∧ F ⊆ Outside c A (col i) := by
    have hQ : (Q i).card ≤ 2 := (card_le_card inter_subset_left).trans (by omega)
    have hOut := outside_three h hc hA (hI i).1 (hI i).2
    have hQO : Q i ⊆ Outside c A (col i) := inter_subset_right
    have hmore := card_sdiff_add_card_eq_card hQO
    obtain ⟨G,hG,hGn⟩ := exists_subset_card_eq (s := Outside c A (col i) \ Q i)
      (n := 3-(Q i).card) (by omega)
    have hdis : Disjoint (Q i) G := by
      rw [disjoint_left]
      exact fun z hz hg => (mem_sdiff.mp (hG hg)).2 hz
    refine ⟨Q i ∪ G, ?_, subset_union_left, union_subset hQO (hG.trans sdiff_subset)⟩
    rw [card_union_of_disjoint hdis,hGn]
    omega
  choose F hF using chooseRow
  obtain ⟨g,hgr,hgc,hge⟩ := complete_rows F (fun i => (hF i).1)
    (fun z => (card_le_card (filter_subset _ _)).trans_eq (by decide))
  let aeq := (equivFinOfCardEq (triple_card h A)).symm
  let a (j : Fin 3) : Point := (aeq j).val
  have ha (j : Fin 3) : a j ∈ A.val := (aeq j).property
  have haj : Function.Injective a := fun _ _ e => aeq.injective (Subtype.ext e)
  have haex (v : Point) (hv : v ∈ A.val) : ∃ j, a j = v :=
    ⟨aeq.symm ⟨v,hv⟩, congrArg Subtype.val (aeq.apply_symm_apply _)⟩
  have hg (i j : Fin 3) : g i j ∈ Outside c A (col i) :=
    (hF i).2.2 (hge i ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  have hgA (i j : Fin 3) : g i j ∉ A.val :=
    fun h => (mem_sdiff.mp (hg i j)).2 (mem_union_left _ h)
  let edge (p : Fin 3 × Fin 3) : Block := {a p.2, g p.1 p.2}
  have hin : Function.Injective edge := by
    rintro ⟨i,j⟩ ⟨k,t⟩ he
    have hh : a j ∈ edge (k,t) := he ▸ mem_insert_self _ _
    have hEq : a j = a t := by
      rcases (show a j = a t ∨ a j = g k t by simpa [edge] using hh) with h | h
      · exact h
      · exact False.elim (hgA k t (h ▸ ha j))
    have heq := haj hEq
    subst t
    have hh : g i j ∈ edge (k,j) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    have hEq : g i j = g k j := by
      rcases (show g i j = a j ∨ g i j = g k j by simpa [edge] using hh) with h | h
      · exact False.elim (hgA i j (h.symm ▸ ha j))
      · exact h
    exact Prod.ext (hgc j hEq) rfl
  let C := univ.image fun p : Fin 3 × Fin 3 => (edge p, col p.1)
  have hEd : Edges C = univ.image edge := by simp [Edges,C,image_image,Function.comp_def]
  have hitA (v : Point) (hv : v ∈ A.val) : 3 ≤ hits C v := by
    obtain ⟨j,rfl⟩ := haex v hv
    have hsubset : (univ : Finset (Fin 3)).image (fun i => edge (i,j)) ⊆
        (Edges C).filter (a j ∈ ·) := by
      rintro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨hEd ▸ mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩,mem_insert_self _ _⟩
    have hi : Function.Injective (fun i => edge (i,j)) := fun _ _ h => congrArg Prod.fst (hin h)
    simpa [hits,d,card_image_of_injective _ hi] using card_le_card hsubset
  have hitD (v : Point) (hv : v ∈ D) :
      (univ.filter fun i => v ∈ Outside c A (col i)).card ≤ hits C v := by
    let W : Finset (Fin 3) := univ.filter fun i => v ∈ Outside c A (col i)
    have hvF (i : ↑W) : v ∈ F i.val :=
      (hF i.val).2.1 (mem_inter.mpr ⟨hv,(mem_filter.mp i.property).2⟩)
    have hvG (i : ↑W) : ∃ j, g i.val j = v := by
      obtain ⟨j,_,hj⟩ := mem_image.mp ((hge i.val).symm ▸ hvF i)
      exact ⟨j,hj⟩
    choose j hj using hvG
    let E (i : ↑W) := edge (i.val,j i)
    have heinj : Function.Injective E := fun _ _ h => Subtype.ext (congrArg Prod.fst (hin h))
    have hSub : (univ : Finset ↑W).image E ⊆ (Edges C).filter (v ∈ ·) := by
      intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      refine mem_filter.mpr ⟨hEd ▸ mem_image.mpr ⟨(i.val,j i),mem_univ _,rfl⟩,?_⟩
      exact hj i ▸ mem_insert_of_mem (mem_singleton_self _)
    simpa only [hits,d,card_image_of_injective _ heinj,card_univ,Fintype.card_coe] using card_le_card hSub
  have hvc (v : Point) (hv : v ∈ D) (i : Fin 3) :
      v ∈ Outside c A (col i) ↔ col i ≠ c (home h ⟨v,(mem_sdiff.mp hv).1⟩) := by
    let y : ↑(H L) := ⟨v,(mem_sdiff.mp hv).1⟩
    constructor
    · intro hh he
      exact (mem_sdiff.mp hh).2 (mem_union_right _ (mem_support.mpr ⟨home h y,he.symm,mem_home h y⟩))
    · intro hn
      exact mem_sdiff.mpr ⟨mem_univ _, fun hm =>
        (mem_union.mp hm).elim (mem_sdiff.mp hv).2 (free_high h y hn.symm)⟩
  have hitD2 (v : Point) (hv : v ∈ D) : 2 ≤ hits C v := by
    let E : Finset (Fin 3) := univ.filter fun i => v ∈ Outside c A (col i)
    have hE : (univ \ E).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      have hi' := (hvc v hv i).not.mp (show v ∉ Outside c A (col i) from
        fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
      have hj' := (hvc v hv j).not.mp (show v ∉ Outside c A (col j) from
        fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
      exact hinj ((not_ne_iff.mp hi').trans (not_ne_iff.mp hj').symm)
    have hc := card_sdiff_add_card_eq_card (subset_univ E)
    have hh := hitD v hv
    change E.card ≤ hits C v at hh
    have ht : #(univ : Finset (Fin 3)) = 3 := by decide
    omega
  have hitx : 3 ≤ hits C x := by
    have he : (univ.filter fun i => x ∈ Outside c A (col i)) = univ :=
      filter_true_of_mem (fun i _ => (hvc x hx i).mpr (mem_erase.mp (hcol i)).1)
    have ht := hitD x hx
    rwa [he,card_univ,Fintype.card_fin] at ht
  obtain ⟨z,hz⟩ : ∃ z : Point, ∀ v ∈ D, v ≠ z → v = x := by
    by_cases h : ∃ z ∈ D, z ≠ x
    · obtain ⟨z,hz,hzx⟩ := h
      refine ⟨z, fun v hv hvz => ?_⟩
      by_contra hvx
      have he : ({v,z,x} : Block) ⊆ D := by
        intro t ht
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      have hle := card_le_card he
      simp [card_insert_of_notMem, hvz,hvx,hzx] at hle
      omega
    · exact ⟨x, fun v hv _ => by by_contra e; exact h ⟨v,hv,e⟩⟩
  refine ⟨C, ?_, ?_, ?_, ?_, ⟨z,?_⟩⟩
  · intro e he
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp he
    let y : ↑(H L) := ⟨a j,hA (ha j)⟩
    apply pair_of_outside h y
    rw [← eq_home h y A (ha j)]
    exact hgA i j
  · intro e he
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp he
    rw [disjoint_left]
    intro v hv hS
    rcases (show v = a j ∨ v = g i j by simpa [edge] using hv) with rfl | rfl
    · let y : ↑(H L) := ⟨a j,hA (ha j)⟩
      exact free_high h y (by rw [←eq_home h y A (ha j)]; exact (hI i).1.symm) hS
    · exact (mem_sdiff.mp (hg i j)).2 (mem_union_right _ hS)
  · intro e he f hf hne heq
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp he
    obtain ⟨⟨k,t⟩,_,rfl⟩ := mem_image.mp hf
    have heik : i = k := hinj heq
    subst k
    have hne' : j ≠ t := fun h => hne (by rw [h])
    apply disjoint_left.mpr
    intro y hy hz
    have h1 : y = a j ∨ y = g i j := by simpa [edge] using hy
    have h2 : y = a t ∨ y = g i t := by simpa [edge] using hz
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hne' (haj (h1.symm.trans h2))
    · exact hgA i t ((h1.symm.trans h2) ▸ ha j)
    · exact hgA i j ((h2.symm.trans h1) ▸ ha t)
    · exact hne' (hgr i (h1.symm.trans h2))
  · intro v hv
    by_cases hm : v ∈ A.val
    · exact (by decide : 2 ≤ 3).trans (hitA v hm)
    · exact hitD2 v (mem_sdiff.mpr ⟨hv,hm⟩)
  · intro v hv hne
    by_cases hm : v ∈ A.val
    · exact hitA v hm
    · exact (hz v (mem_sdiff.mpr ⟨hv,hm⟩) hne).symm ▸ hitx

private lemma allowed_four {L : Space} (h : Frame L) {c : Paint L}
    (h4 : (H L).card = 4) (hs : ∀ i : Fin 5, ((H L) ∩ Support c i).card ≤ 1) :
    allowed (H L).card ((groups c).map (groupKey c)) = true := by
  have hsub (A : ↑(T L)) : fiber A ⊆ H L ∩ Support c (c A) := by
    intro x hx
    obtain ⟨ha,hh⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hh,mem_support.mpr ⟨A,rfl,ha⟩⟩
  have hf (A : ↑(T L)) (hA : A ∈ groups c) : (fiber A).card = 1 := by
    have hl := (card_le_card (hsub A)).trans (hs (c A))
    have hp := card_pos.mpr (groups_mem.mp hA)
    omega
  have hi (A B : ↑(T L)) (hA : A ∈ groups c) (hB : B ∈ groups c)
      (he : groupKey c A = groupKey c B) : A = B := by
    have hc : c A = c B := Fin.ext ((key_parts h hA).2.1.symm.trans
      ((congrArg (fun n : Nat => n/3) he).trans (key_parts h hB).2.1))
    obtain ⟨x,hx⟩ := groups_mem.mp hA
    obtain ⟨y,hy⟩ := groups_mem.mp hB
    have heq : x = y := card_le_one.mp (hs (c A)) x (hsub A hx) y (hc.symm ▸ hsub B hy)
    subst y
    let X : ↑(H L) := ⟨x,(mem_inter.mp hx).2⟩
    exact (eq_home h X A (mem_inter.mp hx).1).trans (eq_home h X B (mem_inter.mp hy).1).symm
  have hnodup : (groups c).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_toList _)
  have hcert : ((groups c).map (groupKey c)).Nodup := by
    exact List.Nodup.map_on (fun A hA B hB => hi A B hA hB) hnodup
  have Hcover : ((groups c).toFinset.biUnion fiber) = H L := by
    ext x
    constructor
    · rintro hx
      obtain ⟨A,_,hA⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hA).2
    · intro hx
      let y : ↑(H L) := ⟨x,hx⟩
      have hm : x ∈ fiber (home h y) := mem_inter.mpr ⟨mem_home h y,hx⟩
      exact mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (groups_mem.mpr ⟨x,hm⟩),hm⟩
  have Hdis : ((groups c).toFinset : Set ↑(T L)).PairwiseDisjoint fiber := by
    intro A hA B hB hne
    rw [Function.onFun,disjoint_left]
    intro x hx hy
    let X : ↑(H L) := ⟨x,(mem_inter.mp hx).2⟩
    exact hne ((eq_home h X A (mem_inter.mp hx).1).trans (eq_home h X B (mem_inter.mp hy).1).symm)
  have hlen : (groups c).length = 4 := by
    rw [← List.toFinset_card_of_nodup hnodup, ← h4, ← Hcover, card_biUnion Hdis]
    simp [sum_congr rfl (fun A hA => hf A (List.mem_toFinset.mp hA))]
  simp [allowed,h4,hlen,hcert]

private lemma allowed_five {L : Space} (h : Frame L) {c : Paint L}
    (h5 : (H L).card = 5) (hs : ∀ A : ↑(T L), ¬ A.val ⊆ H L) :
    allowed (H L).card ((groups c).map (groupKey c)) = true := by
  rw [h5]
  simp only [allowed, show 5 ≠ 4 by decide, if_false, if_true, List.all_eq_true]
  intro k hk
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hk
  have hle : (fiber A).card ≤ 3 := (card_le_card inter_subset_left).trans_eq (triple_card h A)
  have hne : (fiber A).card ≠ 3 := by
    intro he
    have hh : fiber A = A.val :=
      eq_of_subset_of_card_le inter_subset_left (by rw [he,triple_card h A])
    exact hs A (hh ▸ inter_subset_right)
  have hq := (key_parts h hA).1
  exact decide_eq_true (by omega)

end E19NineWide

open E19NineWide Finset

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
  classical
  intro L M _T _P _d _V c _S _B hsize hlin hcover hcards hno4 hML hT hc h9 hb hno hpat
  let fr : Frame L := ⟨hsize,hlin,hcover,hcards.2.2.2⟩
  let V := univ.filter fun v : Point => 8 ≤ d (P M) v
  have hVH : V ⊆ H L := fun _ hv => high_of_sub fr hML (mem_filter.mp hv).2
  have hvh := card_le_card hVH
  have hhi := high_bound fr hcards.2.1
  change (5 ≤ V.card ∨ (∃ A : ↑(T L), A.val ⊆ V) ∨
    (V.card = 4 ∧ ∃ j : Fin 5, Disjoint V (Support c j) ∧
      ∀ i, i ≠ j → (V ∩ Support c i).card = 1)) at hpat
  have hlow : 4 ≤ (H L).card := by
    rcases hpat with hh | ⟨A,hA⟩ | ⟨hh,_⟩
    · omega
    · have h3 := triple_card fr A
      have hm := card_le_card hA
      by_contra hn
      have eq : A.val = V := eq_of_subset_of_card_le hA (by omega)
      exact hno ⟨A, by change V ⊆ A.val; rw [eq]⟩
    · omega
  obtain ⟨e,he⟩ := normalize fr c
  let u : Paint L := fun A => e.symm (c A)
  have hu : Proper u := fun A B hne hhit heq => hc A B hne hhit (e.symm.injective heq)
  have heS (i : Fin 5) : Support u i = Support c (e i) := by
    ext x
    simp only [mem_support, u, e.symm_apply_eq]
  suffices hh : ∃ C, Seed u C by
    obtain ⟨C,hC⟩ := hh
    exact seed_finish fr hML hT hu hC
  by_cases hlarge : 6 ≤ (H L).card
  · refine group_seed fr ⟨hlow,hhi⟩ ?_ he
    simp [allowed, show (H L).card ≠ 4 by omega, show (H L).card ≠ 5 by omega]
  by_cases hwhole : ∃ A : ↑(T L), A.val ⊆ H L
  · obtain ⟨A,hA⟩ := hwhole
    exact isolated_seed fr hu hA ⟨hlow,by omega⟩
  have hnot (A : ↑(T L)) : ¬ A.val ⊆ H L := fun hA => hwhole ⟨A,hA⟩
  by_cases h5 : (H L).card = 5
  · exact group_seed fr ⟨hlow,hhi⟩ (allowed_five fr h5 hnot) he
  have h4 : (H L).card = 4 := by omega
  rcases hpat with hh | ⟨A,hA⟩ | ⟨hv4,j,hj,hi⟩
  · omega
  · exact (hnot A (hA.trans hVH)).elim
  · have hEq : V = H L := eq_of_subset_of_card_le hVH (by omega)
    refine group_seed fr ⟨hlow,hhi⟩ ?_ he
    apply allowed_four fr h4
    intro i
    rw [heS i, ← hEq]
    by_cases hij : e i = j
    · rw [hij, disjoint_iff_inter_eq_empty.mp hj, card_empty]
      decide
    · rw [hi _ hij]

