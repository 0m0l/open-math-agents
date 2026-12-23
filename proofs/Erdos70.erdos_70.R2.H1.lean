import OMAReductions.R_Erdos70_erdos_70_R2

-- Credit: @longvvy

/-!
# Two infinite blocks and a final point

The ultrafilter induction adapts the finite-tail argument of
proofs/Erdos70.erdos_70.R3.H1.lean to stationary sets of countable ordinals.

In the absence of a blue n-set, every stationary set supplies a countably
supported ultrafilter U whose double limit is red at stationarily many points.
We maintain this property with an auxiliary graph G, requiring the first block
to see the later points along G. The induction on the size of a blue G-clique
allows us to impose finitely many extra conditions on edges of G.

Diagonal closure then gives a single point z and an ultrafilter V below z.
We test both the individual vertices of the first block and U itself. This
controls the two possible orders of mixed limits independently. Finally the
supremum of the filters lets us alternate the two blocks in a single recursion.
-/
open Set Filter Ordinal Cardinal OMA.Erdos70Lane
open scoped Cardinal
namespace OMA.Jones

abbrev I := (aleph.{0} 1).ord.ToType
lemma initial (i : I) : (Iic i).Countable := by
  rw [← Iio_insert]
  apply Set.Countable.insert
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lt_aleph_one_iff.mp
  simpa [I] using (Cardinal.mk_Iio_lt i (by simp [I]))

lemma unc : ¬ (univ : Set I).Countable := by
  intro h
  have e := Cardinal.mk_le_aleph0_iff.mpr h
  rw [Cardinal.mk_univ] at e
  exact (lt_irrefl (aleph.{0} 1) (by simpa [I] using Cardinal.lt_aleph_one_iff.mpr e))

lemma least {s : Set I} (h : s.Nonempty) : ∃ a ∈ s, ∀ i < a, i ∉ s :=
  ⟨wellFounded_lt.min s h, wellFounded_lt.min_mem s h, fun _i hi hi' =>
    wellFounded_lt.not_lt_min s hi' hi⟩

noncomputable local instance : OrderBot I := by
  have h : (univ : Set I).Nonempty := nonempty_iff_ne_empty.mpr fun e => unc (e ▸ countable_empty)
  exact { bot := (least h).choose
          bot_le := fun i => not_lt.mp fun l => (least h).choose_spec.2 i l (mem_univ _) }

/-- A small set misses the closure points of a countable-valued function. -/
def Small (S : Set I) := ∃ F : I → Set I, (∀ i, (F i).Countable) ∧
  ∀ z ∈ S, ∃ i, (i = ⊥ ∨ i < z) ∧ ¬ F i ⊆ Iio z

lemma Small.mono {S T : Set I} (h : Small T) (s : S ⊆ T) : Small S :=
  let ⟨F,c,k⟩ := h
  ⟨F,c,fun z hz => k z (s hz)⟩

lemma Small.diag {E : I → Set I} (h : ∀ i, Small (E i)) :
    Small {z | ∃ i < z, z ∈ E i} := by
  unfold Small at h
  choose F c k using h
  refine ⟨fun i => ⋃ a ∈ Iic i, ⋃ b ∈ Iic i, F a b,
    fun i => (initial i).biUnion fun a _ => (initial i).biUnion fun b _ => c a b, ?_⟩
  rintro z ⟨i,hi,hz⟩
  obtain ⟨j,hj,bad⟩ := k i z hz
  exact ⟨max i j, Or.inr (max_lt hi (hj.elim (fun e => e.symm ▸ (bot_le.trans_lt hi)) id)), fun s => bad fun _ hx =>
    s (mem_biUnion (mem_Iic.mpr (le_max_left i j))
      (mem_biUnion (mem_Iic.mpr (le_max_right i j)) hx))⟩

lemma Small.all {α : Type} {A : Set α} (ca : A.Countable) {E : α → Set I}
    (h : ∀ i ∈ A, Small (E i)) : Small (⋃ i ∈ A, E i) := by
  have := ca.to_subtype
  unfold Small at h
  choose F c k using fun i : A => h i i.2
  refine ⟨fun j => ⋃ i : A, F i j, fun j => countable_iUnion fun i => c i j, ?_⟩
  intro z hz
  obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
  obtain ⟨j,hj,bad⟩ := k ⟨i,hi⟩ z hz
  exact ⟨j,hj,fun s => bad fun _ x => s (mem_iUnion.mpr ⟨⟨i,hi⟩,x⟩)⟩

lemma Small.union {A B : Set I} (a : Small A) (b : Small B) : Small (A ∪ B) := by
  obtain ⟨F,c,k⟩ := a
  obtain ⟨G,d,l⟩ := b
  refine ⟨fun i => F i ∪ G i, fun i => (c i).union (d i), ?_⟩
  rintro z (hz|hz)
  · obtain ⟨i,h,n⟩ := k z hz
    exact ⟨i,h,fun s => n (subset_union_left.trans s)⟩
  · obtain ⟨i,h,n⟩ := l z hz
    exact ⟨i,h,fun s => n (subset_union_right.trans s)⟩

lemma smallCnt {s : Set I} (h : s.Countable) : Small s :=
  ⟨fun _ => s, fun _ => h, fun z hz => ⟨⊥, Or.inl rfl, fun e => lt_irrefl z (e hz)⟩⟩

lemma largeUniv : ¬ Small univ := by
  rintro ⟨F,c,k⟩
  let B : ℕ → Set I := Nat.rec {⊥} fun _ s => s ∪ ⋃ i ∈ s, (Iic i ∪ F i)
  have ct (n) : (B n).Countable := by
    induction n with
    | zero => exact countable_singleton _
    | succ n ih => exact ih.union (ih.biUnion fun i _ => (initial i).union (c i))
  let D := ⋃ n, B n
  have d : D.Countable := countable_iUnion ct
  let L := ⋃ i ∈ D, Iic i
  have l : L.Countable := d.biUnion fun i _ => initial i
  obtain ⟨z,hz,minz⟩ := least (show (Lᶜ).Nonempty from
    nonempty_iff_ne_empty.mpr fun h => unc (l.mono fun x _ => Classical.byContradiction fun hx => show x ∈ (∅ : Set I) from h ▸ (show x ∈ Lᶜ from hx)))
  obtain ⟨i,hi,bad⟩ := k z (mem_univ _)
  have di : i ∈ D := by
    rcases hi with e|e
    · exact mem_iUnion.mpr ⟨0,e⟩
    obtain ⟨a,ha,ia⟩ := mem_iUnion₂.mp (show i ∈ L from not_not.mp (minz i e))
    obtain ⟨n,hn⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨n+1, Or.inr (mem_biUnion hn (Or.inl ia))⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp di
  apply bad
  intro y hy
  by_contra h
  have dy : y ∈ D := mem_iUnion.mpr ⟨n+1, Or.inr (mem_biUnion hn (Or.inr hy))⟩
  exact hz (mem_biUnion dy (mem_Iic.mpr (not_lt.mp h)))

abbrev Colour := I → I → I → Prop

def Sym (r : Colour) : Prop :=
  ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
    (r x y z ↔ r y x z) ∧ (r x y z ↔ r x z y)

def Blue (r : Colour) (A : Finset I) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z → ¬ r x y z

def HasBlue (r : Colour) (n : ℕ) (S : Set I) : Prop :=
  ∃ A : Finset I, ↑A ⊆ S ∧ A.card = n ∧ Blue r A

def Link (r : Colour) (A : Finset I) (z : I) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x < y → ¬ r x y z

variable {r : Colour} {n : ℕ} {S : Set I}
lemma sorted {s : Set I} (sym : Sym r)
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z → r x y z) :
    s.Triplewise r := by
  have all3 : Triplewise (fun x y z : s => r x y z) :=
    sortedTriplewise _ (fun x y z a b c =>
      sym _ _ _ (Subtype.val_injective.ne a) (Subtype.val_injective.ne b)
        (Subtype.val_injective.ne c))
      (fun x y z => h x x.2 y y.2 z z.2)
  intro x hx y hy z hz a b c
  exact all3 (i := ⟨x, hx⟩) (j := ⟨y, hy⟩) (k := ⟨z, hz⟩)
    (fun e => a (congrArg Subtype.val e)) (fun e => b (congrArg Subtype.val e))
    (fun e => c (congrArg Subtype.val e))

lemma extendBlue {A : Finset I} {y : I} (h : Blue r A)
    (lt : ∀ x ∈ A, x < y) (link : Link r A y) : Blue r (insert y A) := by
  intro a ha b hb c hc hab hbc
  simp only [Finset.mem_insert] at ha hb hc
  have by' : b < y := hbc.trans_le (hc.elim le_of_eq fun e => (lt c e).le)
  have ha' := ha.resolve_left (hab.trans by').ne
  have hb' := hb.resolve_left by'.ne
  rcases hc with rfl | hc
  · exact link a ha' b hb' hab
  · exact h a ha' b hb' c hc hab hbc

/-- Close countably many tests under intersections and the colour profiles
of points in the chosen countable supports. -/
lemma cells (r : Colour) (S : Set I) (D : Set I → Set I) (dc : ∀ W, (D W).Countable) :
    ∃ C : Set (Set I), C.Countable ∧ S ∈ C ∧
      (∀ V ∈ C, ∀ W ∈ C, V ∩ W ∈ C) ∧
      ∀ x ∈ ⋃ W ∈ C, D W, ∀ y ∈ ⋃ W ∈ C, D W, ∀ p : Prop, {z | r x y z ↔ p} ∈ C := by
  classical
  let pts (B : Set (Set I)) := ⋃ W ∈ B, D W
  let F (B : Set (Set I)) := B ∪
    (⋃ V ∈ B, ⋃ W ∈ B, ({V ∩ W} : Set (Set I))) ∪
    (⋃ x ∈ pts B, ⋃ y ∈ pts B, ({ {z | r x y z}, {z | ¬ r x y z} } : Set (Set I)))
  let B₀ := ({S} : Set (Set I))
  let B : ℕ → Set (Set I) := fun i => F^[i] B₀
  have step (i) : B (i+1) = F (B i) := Function.iterate_succ_apply' ..
  have up : Monotone B := monotone_nat_of_le_succ fun i => by
    rw [step]; exact fun _ h => Or.inl (Or.inl h)
  have ct (i) : (B i).Countable := by
    induction i with
    | zero => exact countable_singleton _
    | succ i ih =>
      rw [step]
      have d : (pts (B i)).Countable := ih.biUnion fun W _ => dc W
      exact (ih.union (ih.biUnion fun V _ => ih.biUnion fun W _ => countable_singleton _)).union
        (d.biUnion fun x _ => d.biUnion fun y _ => (countable_singleton _).insert _)
  refine ⟨⋃ i, B i, countable_iUnion ct, mem_iUnion.mpr ⟨0, rfl⟩, ?_, ?_⟩
  · intro V hv W hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp hv
    obtain ⟨j, hj⟩ := mem_iUnion.mp hw
    refine mem_iUnion.mpr ⟨max i j + 1, ?_⟩
    rw [step]
    exact Or.inl (Or.inr (mem_biUnion (up (le_max_left i j) hi)
      (mem_biUnion (up (le_max_right i j) hj) rfl)))
  · intro x hx y hy p
    obtain ⟨V, hv, xx⟩ := mem_iUnion₂.mp hx
    obtain ⟨W, hw, yy⟩ := mem_iUnion₂.mp hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hv
    obtain ⟨j, hj⟩ := mem_iUnion.mp hw
    have a : x ∈ pts (B (max i j)) := mem_biUnion (up (le_max_left i j) hi) xx
    have b : y ∈ pts (B (max i j)) := mem_biUnion (up (le_max_right i j) hj) yy
    refine mem_iUnion.mpr ⟨max i j + 1, ?_⟩
    rw [step]
    refine Or.inr (mem_biUnion a (mem_biUnion b ?_))
    by_cases h : p <;> simp [h]
lemma approach {C : Set (Set I)} (sc : S ∈ C)
    (meet : ∀ V ∈ C, ∀ W ∈ C, V ∩ W ∈ C)
    {b : I} (bs : b ∈ S)
    (near : ∀ V ∈ C, b ∈ V → ¬ Small V)
    (U : Set I → Ultrafilter I)
    (inside : ∀ W, W ⊆ S → ¬ Small W → W ∈ U W) :
    ∃ V : Ultrafilter I, (∀ T ∈ C, b ∈ T → T ∈ V) ∧
      ∀ X ∈ V, ∃ W ∈ C, W ⊆ S ∧ ¬ Small W ∧ X ∈ U W := by
  let F : Filter I := {
    sets := {X | ∃ T ∈ C, b ∈ T ∧
      ∀ W ∈ C, W ⊆ S → W ⊆ T → ¬ Small W → X ∈ U W}
    univ_sets := ⟨S, sc, bs, fun _ _ _ _ _ => univ_mem⟩
    sets_of_superset := by
      rintro X Y ⟨T, ht, bt, h⟩ xy
      exact ⟨T, ht, bt, fun W w s t u => mem_of_superset (h W w s t u) xy⟩
    inter_sets := by
      rintro X Y ⟨T, ht, bt, h⟩ ⟨R, hr, br, k⟩
      refine ⟨_, meet T ht R hr, ⟨bt, br⟩, fun W w s t u => inter_mem
        (h W w s (fun x hx => (t hx).1) u)
        (k W w s (fun x hx => (t hx).2) u)⟩ }
  have : F.NeBot := by
    constructor
    intro e
    have no : (∅ : Set I) ∈ F := by rw [e]; simp
    obtain ⟨T, ht, bt, h⟩ := no
    have hw := meet S sc T ht
    exact empty_notMem (U (S ∩ T) : Filter I)
      (h _ hw inter_subset_left inter_subset_right (near _ hw ⟨bs,bt⟩))
  obtain ⟨V, le⟩ := Ultrafilter.exists_le F
  refine ⟨V, ?_, ?_⟩
  · intro T ht bt
    exact le (show T ∈ F from ⟨T, ht, bt, fun W _ ws sub big =>
      mem_of_superset (inside W ws big) sub⟩)
  · intro X hx
    by_contra! fail
    have h : Xᶜ ∈ F :=
      ⟨S, sc, bs, fun W hw ws _ big => Ultrafilter.compl_mem_iff_notMem.mpr (fail W hw ws big)⟩
    exact Ultrafilter.compl_mem_iff_notMem.mp (le h) hx

/-- In every large subset, a blue k-set can be made compatible with any
finite list of later points outside E. -/
def Rich (r : Colour) (S : Set I) (k : ℕ) (U : Ultrafilter I) (E : Set I) : Prop :=
  ∀ X ∈ U, ∀ Z : Finset I,
    (∀ z ∈ Z, z ∈ S ∧ z ∉ E ∧ ∀ᶠ x in U, x < z) →
    ∃ A : Finset I, ↑A ⊆ X ∧ A.card = k ∧ Blue r A ∧ ∀ z ∈ Z, Link r A z

/-- A countably supported first block with stationarily many possible endpoints. -/
def Seed (r : Colour) (S : Set I) (G : I → I → Prop) :=
  ∃ (V : Ultrafilter I) (P : Set I), P.Countable ∧ P ∈ V ∧ S ∈ V ∧
    (∀ᶠ x in (V : Filter I), ∀ᶠ y in (V : Filter I), x < y) ∧
    ¬ Small {z ∈ S | (∀ᶠ x in V, G x z) ∧ ∀ᶠ x in V, ∀ᶠ y in V, r x y z}

lemma liftRich (nr : ¬ Seed r S (fun _ _ => True)) (k : ℕ) :
    ∀ T ⊆ S, ¬ Small T →
      ∃ (U : Ultrafilter I) (D E : Set I), D.Countable ∧ Small E ∧
        D ∈ U ∧ T ∈ U ∧ Rich r S k U E := by
  classical
  induction k with
  | zero =>
    intro T _ ht
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr (show T ≠ ∅ from
      fun e => ht (smallCnt (e ▸ countable_empty)))
    obtain ⟨U, le⟩ := Ultrafilter.exists_le (pure x : Filter I)
    refine ⟨U, {x}, ∅, countable_singleton _, smallCnt countable_empty,
      le (by simp), le (by simpa using hx), ?_⟩
    intro X _ Z _
    exact ⟨∅, by simp, rfl, by simp [Blue], by simp [Link]⟩
  | succ k prev =>
    intro T ts big
    have choices (W : Set I) :
        ∃ (U : Ultrafilter I) (D E : Set I), D.Countable ∧ Small E ∧
          (W ⊆ T → ¬ Small W → D ∈ U ∧ W ∈ U ∧ Rich r S k U E) := by
      by_cases h : W ⊆ T ∧ ¬ Small W
      · obtain ⟨U, D, E, d, e, g⟩ := prev W (h.1.trans ts) h.2
        exact ⟨U, D, E, d, e, fun _ _ => g⟩
      · obtain ⟨U, D, E, d, e, _⟩ := prev T ts big
        exact ⟨U, D, E, d, e, fun a b => (h ⟨a, b⟩).elim⟩
    choose U D E dc ec old using choices
    let R (x y z : I) := if x = y then x < z else r x y z
    obtain ⟨C, ct, tc, meet, tests⟩ := cells R T D dc
    let P := ⋃ W ∈ C, D W
    let Q := ⋃ W ∈ C, E W
    have pc : P.Countable := ct.biUnion fun W _ => dc W
    have qc : Small Q := Small.all ct fun W _ => ec W
    let L := ⋃ i ∈ P, Iic i
    have lc := smallCnt (pc.biUnion fun i _ => initial i)
    let J := {W ∈ C | Small W}
    have jc : Small (⋃ W ∈ J, W) := Small.all (ct.mono (show J ⊆ C from fun _ h => h.1))
      (E := id) fun _ h => h.2
    obtain ⟨b,bt,bad⟩ := Set.not_subset.mp (show ¬ T ⊆ Q ∪ L ∪ ⋃ W ∈ J, W from
      fun s => big (((qc.union lc).union jc).mono s))
    have bq : b ∉ Q := fun e => bad (Or.inl (Or.inl e))
    have pb : P ⊆ Iio b := fun x hx => mem_Iio.mpr (lt_of_not_ge fun e =>
      bad (Or.inl (Or.inr (mem_biUnion hx (mem_Iic.mpr e)))))
    have near : ∀ W ∈ C, b ∈ W → ¬ Small W := fun W hw bw sm =>
      bad (Or.inr (mem_biUnion (show W ∈ J from ⟨hw,sm⟩) bw))
    obtain ⟨V, test, reflect⟩ := approach tc meet bt near U
      (fun W wt w => (old W wt w).2.1)
    have tv : T ∈ V := test T tc bt
    have pv : P ∈ V := by
      by_contra miss
      obtain ⟨W, hw, wt, w, hn⟩ := reflect Pᶜ (Ultrafilter.compl_mem_iff_notMem.mpr miss)
      apply Ultrafilter.compl_mem_iff_notMem.mp hn
      exact mem_of_superset (old W wt w).1 fun _ h => mem_biUnion hw h
    have below : Iio b ∈ V := mem_of_superset pv pb
    have gt (x : I) (hx : x ∈ P) : ∀ᶠ y in V, x < y := by
      have h := test _ (tests x hx x hx (R x x b)) Iff.rfl
      simpa [R, show x < b from pb hx] using (eventually_mem_set.mpr h)
    have inc : ∀ᶠ x in (V : Filter I), ∀ᶠ y in (V : Filter I), x < y := (eventually_mem_set.mpr pv).mono gt
    let badSet := {z ∈ S | (∀ᶠ _x in (V : Filter I), True) ∧ ∀ᶠ x in V, ∀ᶠ y in V, r x y z}
    have bc : Small badSet := by
      by_contra h
      exact nr ⟨V,P,pc,pv,mem_of_superset tv ts,inc,h⟩
    refine ⟨V, P, Q ∪ badSet, pc, qc.union bc, pv, tv, ?_⟩
    intro X hx Z hz
    have good : ∀ᶠ x in V, ∀ z ∈ Z, x < z ∧ ∀ᶠ y in V, ¬ r x y z := by
      refine Z.finite_toSet.eventually_all.mpr fun z zm => ?_
      obtain ⟨zs, zn, zl⟩ := hz z zm
      have h : ¬ ∀ᶠ x in V, ∀ᶠ y in V, r x y z := fun e => zn (Or.inr ⟨zs, Eventually.of_forall fun _ => trivial, e⟩)
      exact zl.and ((Ultrafilter.eventually_not.mpr h).mono fun _ e =>
        Ultrafilter.eventually_not.mpr e)
    let Y := {x ∈ X | x ∈ P ∧ x < b ∧ ∀ z ∈ Z, x < z ∧ ∀ᶠ y in V, ¬ r x y z}
    have yv : Y ∈ V := inter_mem hx (inter_mem pv (inter_mem below good))
    obtain ⟨W, hw, wt, w, yw⟩ := reflect Y yv
    have ze : ∀ z ∈ insert b Z, z ∈ S ∧ z ∉ E W ∧ ∀ᶠ x in U W, x < z := by
      intro z zm
      rcases Finset.mem_insert.mp zm with rfl | zm
      · exact ⟨ts bt, fun e => bq (mem_biUnion hw e),
          (eventually_mem_set.mpr yw).mono fun _ h => h.2.2.1⟩
      · exact ⟨(hz z zm).1, fun e => (hz z zm).2.1 (Or.inl (mem_biUnion hw e)),
          (eventually_mem_set.mpr yw).mono fun _ h => (h.2.2.2 z zm).1⟩
    obtain ⟨A, sub, card, blue, links⟩ := (old W wt w).2.2 Y yw (insert b Z) ze
    have lift : ∀ᶠ y in V, Link r A y := by
      refine A.finite_toSet.eventually_all.mpr fun a ha =>
        A.finite_toSet.eventually_all.mpr fun c hc => ?_
      have h := test _ (tests a (sub ha).2.1 c (sub hc).2.1 (R a c b)) Iff.rfl
      exact (eventually_mem_set.mpr h).mono fun _ hy ac e =>
        links b (Finset.mem_insert_self ..) a ha c hc ac (by simpa [R, ac.ne] using (show R a c b from hy.mp (by simpa [R, ac.ne] using e)))
    have cross : ∀ᶠ y in V, ∀ a ∈ A, a < y ∧ ∀ z ∈ Z, ¬ r a y z :=
      A.finite_toSet.eventually_all.mpr fun a ha => (gt a (sub ha).2.1).and
        (Z.finite_toSet.eventually_all.mpr fun z h => ((sub ha).2.2.2 z h).2)
    obtain ⟨y, yx, yl, yc⟩ := ((eventually_mem_set.mpr hx).and (lift.and cross)).exists
    have lt : ∀ a ∈ A, a < y := fun a ha => (yc a ha).1
    have yn : y ∉ A := fun h => (lt y h).false
    refine ⟨insert y A, ?_, by rw [Finset.card_insert_of_notMem yn, card],
      extendBlue blue lt yl, ?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset yx fun _ h => (sub h).1
    · intro z zm a ha c hc ac
      simp only [Finset.mem_insert] at ha hc
      have ay := ac.trans_le (hc.elim le_of_eq fun h => (lt c h).le)
      have aa := ha.resolve_left ay.ne
      rcases hc with rfl | hc
      · exact (yc a aa).2 z zm
      · exact links z (Finset.mem_insert_of_mem zm) a aa c hc ac

abbrev Graph := I → I → Prop

def Core (r : Colour) (S : Set I) (G : Graph) :=
  ∀ T ⊆ S, ¬ Small T → Seed r T G

def Clique (r : Colour) (S : Set I) (G : Graph) (n : ℕ) :=
  ∃ A : Finset I, ↑A ⊆ S ∧ A.card = n ∧ Blue r A ∧
    ∀ x ∈ A, ∀ y ∈ A, x < y → G x y

def Ob (r : Colour) (G : Graph) (X : Ultrafilter I) (y z : I) :=
  ∀ᶠ x in X, x < y ∧ G x y ∧ G x z ∧ y < z ∧ ¬ r x y z

variable {G : Graph}

lemma addVertex {T : Set I} {X : Ultrafilter I} (sub : T ⊆ S) (xs : S ∈ X)
    (good : ∀ y ∈ T, ∀ᶠ x in X, x < y ∧ G x y)
    (h : Clique r T (fun y z => G y z ∧ Ob r G X y z) n) :
    Clique r S G (n+1) := by
  classical
  obtain ⟨A,at',hc,bl,p⟩ := h

  have links : ∀ᶠ x in X, ∀ y ∈ A, ∀ z ∈ A, y < z → ¬ r x y z := by
    refine A.finite_toSet.eventually_all.mpr fun y hy =>
      A.finite_toSet.eventually_all.mpr fun z hz => ?_
    by_cases e : y < z
    · exact (p y hy z hz e).2.mono fun _ t _ => t.2.2.2.2
    · exact Eventually.of_forall fun _ h' => (e h').elim
  have lower : ∀ᶠ x in X, ∀ y ∈ A, x < y ∧ G x y :=
    A.finite_toSet.eventually_all.mpr fun y hy => good y (at' hy)
  obtain ⟨x,hx,l,k⟩ := ((eventually_mem_set.mpr xs).and (lower.and links)).exists
  have xn : x ∉ A := fun h' => (l x h').1.false
  refine ⟨insert x A, by rw [Finset.coe_insert]; exact insert_subset hx (at'.trans sub),
    by rw [Finset.card_insert_of_notMem xn,hc], ?_, ?_⟩
  · intro a ha b hb c hc' ab bc
    simp only [Finset.mem_insert] at ha hb hc'
    have xb := (ha.elim (fun e => e.symm.le) fun h' => (l a h').1.le).trans_lt ab
    have bb := hb.resolve_left xb.ne'
    have cc := hc'.resolve_left (xb.trans bc).ne'
    rcases ha with rfl | ha
    · exact k b bb c cc bc
    · exact bl _ ha _ bb _ cc ab bc
  · intro a ha b hb ab
    simp only [Finset.mem_insert] at ha hb
    have xb := (ha.elim (fun e => e.symm.le) fun h' => (l a h').1.le).trans_lt ab
    have bb := hb.resolve_left xb.ne'
    rcases ha with rfl | ha
    · exact (l b bb).2
    · exact (p _ ha _ bb ab).1

def Step (r : Colour) (n : ℕ) :=
  ∀ (S : Set I) (G : Graph), ¬ Small S → Core r S G → Clique r S G n

/-- Forbid a finite list of blue links while preserving the seed property. -/
lemma avoid (ih : Step r n) (no : ¬ Clique r S G (n+1))
    (core : Core r S G) (F : Finset (Ultrafilter I)) (fs : ∀ X ∈ F, S ∈ X) :
    Core r S (fun y z => G y z ∧ ∀ X ∈ F, ¬ Ob r G X y z) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa [Core] using core
  | @insert X F _ prev =>
    intro T ts big
    let B := {y ∈ T | ∀ᶠ x in X, x < y ∧ G x y}
    have refineT : ∃ W ⊆ T, ¬ Small W ∧ ¬ Seed r W (fun y z => G y z ∧ Ob r G X y z) := by
      by_contra! fail
      have c : Core r T (fun y z => G y z ∧ Ob r G X y z) := fun w a b => fail w a b
      have b : ¬ Small B := by
        obtain ⟨V,P,_,_,_,_,large⟩ := c T subset_rfl big
        intro h
        apply large
        refine h.mono ?_
        intro z hz
        obtain ⟨_y,_,o⟩ := hz.2.1.exists
        exact ⟨hz.1,o.mono fun x e => ⟨e.1.trans e.2.2.2.1,e.2.2.1⟩⟩
      exact no (addVertex (show B ⊆ S from fun _ e => ts e.1) (fs X (by simp))
        (fun _ e => e.2) (ih B _ b fun w a => c w (a.trans (fun _ e => e.1))))
    obtain ⟨W,wt,w,miss⟩ := refineT
    obtain ⟨V,P,hp,pv,wv,inc,large⟩ := prev (fun a h => fs a (by simp [h])) W (wt.trans ts) w
    have sm : Small {z ∈ W | (∀ᶠ y in V, G y z ∧ Ob r G X y z) ∧
        ∀ᶠ x in V, ∀ᶠ y in V, r x y z} := by
      by_contra h
      exact miss ⟨V,P,hp,pv,wv,inc,h⟩
    refine ⟨V,P,hp,pv,mem_of_superset wv wt,inc,fun h => large ((sm.union h).mono ?_)⟩
    intro z hz
    by_cases o : ∀ᶠ y in V, Ob r G X y z
    · exact Or.inl ⟨hz.1,(hz.2.1.and o).mono fun _ e => ⟨e.1.1,e.2⟩,hz.2.2⟩
    · refine Or.inr ⟨wt hz.1,?_,hz.2.2⟩
      filter_upwards [hz.2.1,Ultrafilter.eventually_not.mpr o] with y hy ey
      exact ⟨hy.1,fun A ha => (Finset.mem_insert.mp ha).elim (fun e => e.symm ▸ ey) (hy.2 A)⟩

/-- Simultaneously reflect unary tests and avoid countably many blue links. -/
lemma reflect {T : Set I} (big : ¬ Small T) (ts : T ⊆ S)
    (ih : Step r n) (no : ¬ Clique r S G (n+1)) (core : Core r S G)
    (D : Set (Ultrafilter I)) (dc : D.Countable) (ds : ∀ X ∈ D, S ∈ X)
    (C : I → Set (Set I)) (ct : ∀ i, (C i).Countable) (up : Monotone C) :
    ∃ z ∈ T, ∃ V : Ultrafilter I, T ∈ V ∧ Iio z ∈ V ∧
      (∀ i < z, ∀ W ∈ C i, z ∈ W → W ∈ V) ∧
      (∀ X ∈ D, ∀ᶠ y in V, ¬ Ob r G X y z) := by
  classical
  have := dc.to_subtype
  let E (F : Finset D) (y z : I) := y < z ∧ ∀ X ∈ F, ¬ Ob r G X.val y z
  let B (A : Set (Set I)) (F : Finset D) :=
    {z ∈ T ∩ ⋂₀ A | ¬ ∃ y ∈ T ∩ ⋂₀ A, E F y z}
  have small (A F) : Small (B A F) := by
    by_contra b
    have sub : B A F ⊆ S := fun _ h => ts h.1.1
    have h := avoid ih no core (F.image Subtype.val) (by
      intro X hx
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
      exact ds x x.2)
    obtain ⟨U,P,c,p,hU,_,large⟩ := h _ sub b
    apply large
    refine (smallCnt (c.biUnion fun i _ => initial i)).mono ?_
    intro z hz
    obtain ⟨y,yp,yb,_,good⟩ := ((eventually_mem_set.mpr p).and
      ((eventually_mem_set.mpr hU).and hz.2.1)).exists
    by_cases e : y < z
    · exact (hz.1.2 ⟨y,yb.1,e,fun X hx => good _ (Finset.mem_image_of_mem _ hx)⟩).elim
    · exact mem_biUnion yp (mem_Iic.mpr (not_lt.mp e))
  let J (i : I) := {A | Set.Finite A ∧ A ⊆ C i}
  let L (i : I) := ⋃ A ∈ J i, ⋃ F ∈ (univ : Set (Finset D)), B A F
  have lc (i) : Small (L i) := Small.all (countable_ofPred_finite_subset (ct i))
    fun A _ => Small.all countable_univ fun F _ => small A F
  obtain ⟨z,zt,out⟩ := Set.not_subset.mp (show ¬ T ⊆ Iic (⊥ : I) ∪ {z | ∃ i < z, z ∈ L i}
    from fun s => big (((smallCnt (initial _)).union (Small.diag lc)).mono s))
  have lo : (⊥ : I) < z := lt_of_not_ge fun e => out (Or.inl e)
  let R (A : Set (Set I)) (F : Finset D) := {y ∈ T ∩ ⋂₀ A | E F y z}
  let f : Filter I := {
    sets := {W | ∃ i < z, ∃ A ∈ J i, z ∈ ⋂₀ A ∧ ∃ F, R A F ⊆ W}
    univ_sets := ⟨⊥,lo,∅,⟨finite_empty,empty_subset _⟩,by simp,∅,subset_univ _⟩
    sets_of_superset := by
      rintro _ _ ⟨i,l,A,a,za,F,u⟩ v
      exact ⟨i,l,A,a,za,F,u.trans v⟩
    inter_sets := by
      rintro _ _ ⟨i,l,A,a,za,F,u⟩ ⟨j,m,H,h,zh,K,v⟩
      refine ⟨max i j,max_lt l m,A ∪ H,⟨a.1.union h.1,union_subset
        (a.2.trans (up (le_max_left i j))) (h.2.trans (up (le_max_right i j)))⟩,
        by rw [sInter_union]; exact ⟨za,zh⟩, F ∪ K, ?_⟩
      rintro y ⟨⟨yt,ym⟩,e,g⟩
      rw [sInter_union] at ym
      exact ⟨u ⟨⟨yt,ym.1⟩,e,fun x b => g x (Finset.mem_union_left _ b)⟩,
        v ⟨⟨yt,ym.2⟩,e,fun x b => g x (Finset.mem_union_right _ b)⟩⟩ }
  have : f.NeBot := by
    constructor
    intro eq
    have e : (∅ : Set I) ∈ f := by rw [eq]; simp
    obtain ⟨i,l,A,a,za,F,u⟩ := e
    apply out
    refine Or.inr ⟨i,l,mem_biUnion a (mem_biUnion (mem_univ F) ?_)⟩
    exact ⟨⟨zt,za⟩,fun ⟨_,hy,g⟩ => u ⟨hy,g⟩⟩
  obtain ⟨V,le⟩ := Ultrafilter.exists_le f
  have base (F : Finset D) : R ∅ F ∈ V :=
    le (show R ∅ F ∈ f from ⟨⊥,lo,∅,⟨finite_empty,empty_subset _⟩,by simp,F,subset_rfl⟩)
  refine ⟨z,zt,V,mem_of_superset (base ∅) fun _ h => h.1.1,
    mem_of_superset (base ∅) fun _ h => h.2.1,?_,?_⟩
  · intro i l W w zw
    exact le (show W ∈ f from ⟨i,l,{W},⟨finite_singleton _,singleton_subset_iff.mpr w⟩,
      by simpa using zw,∅,fun _ hy => mem_sInter.mp hy.1.2 W (mem_singleton _)⟩)
  · intro X hx
    exact (eventually_mem_set.mpr (base {⟨X,hx⟩})).mono fun _ h =>
      h.2.2 ⟨X,hx⟩ (Finset.mem_singleton_self _)

/-- Realize iterated limits along a sequence with prescribed frequent sets. -/
lemma diag (L : Filter I) (W : ℕ → Set I)
    (freq : ∀ i, ∃ᶠ x in L, x ∈ W i) (p : I → I → Prop) (q : Colour)
    (hp : ∀ᶠ x in L, ∀ᶠ y in L, p x y)
    (hq : ∀ᶠ x in L, ∀ᶠ y in L, ∀ᶠ z in L, q x y z) :
    ∃ f : ℕ → I, (∀ i, f i ∈ W i) ∧ (∀ i j, i < j → p (f i) (f j)) ∧
      ∀ i j k, i < j → j < k → q (f i) (f j) (f k) := by
  classical
  let B x y := p x y ∧ ∀ᶠ z in L, q x y z
  let A x := ∀ᶠ y in L, B x y
  have a : ∀ᶠ x in L, A x := (hp.and hq).mono fun _ h => h.1.and h.2
  let State := {s : Finset I // ∀ x ∈ s, A x}
  have pick (i : ℕ) (s : State) : ∃ z ∈ W i, A z ∧ (∀ x ∈ s.val, B x z) ∧
      ∀ x ∈ s.val, ∀ y ∈ s.val, B x y → q x y z := by
    have e : ∀ᶠ z in L, ∀ x ∈ s.val, ∀ y ∈ s.val, B x y → q x y z := by
      refine s.val.finite_toSet.eventually_all.mpr fun x _ =>
        s.val.finite_toSet.eventually_all.mpr fun y _ => ?_
      by_cases h : B x y
      · exact h.2.mono fun _ k _ => k
      · exact Eventually.of_forall fun _ k => (h k).elim
    exact ((freq i).and_eventually (a.and
      ((s.val.finite_toSet.eventually_all.mpr s.property).and e))).exists
  choose g gw ga gb gc using pick
  let next (i) (s : State) : State := ⟨insert (g i s) s.val,fun x hx =>
    (Finset.mem_insert.mp hx).elim (fun h => h.symm ▸ ga i s) (s.property x)⟩
  let t : ℕ → State := Nat.rec ⟨∅,by simp⟩ next
  have mono : Monotone fun i => (t i).val :=
    monotone_nat_of_le_succ fun i => Finset.subset_insert _ _
  have mem {i j : ℕ} (l : i < j) : g i (t i) ∈ (t j).val :=
    mono (show i+1 ≤ j from l) (Finset.mem_insert_self ..)
  refine ⟨fun i => g i (t i), fun i => gw i _, fun i j l => (gb j _ _ (mem l)).1, ?_⟩
  exact fun i j k l m => gc k _ _ (mem (l.trans m)) _ (mem m) (gb j _ _ (mem l))

lemma limitRed (hb : ¬ HasBlue r n univ) (U : Ultrafilter I)
    (inc : ∀ᶠ x in (U : Filter I), ∀ᶠ y in (U : Filter I), x < y) :
    ∀ᶠ x in U, ∀ᶠ y in U, ∀ᶠ z in U, r x y z := by
  by_contra fail
  obtain ⟨f,_,lt,bl⟩ := diag U (fun _ => univ)
    (fun _ => (Eventually.of_forall fun _ => mem_univ _).frequently)
    (· < ·) (fun x y z => ¬ r x y z) inc (by
      simpa only [Ultrafilter.eventually_not] using fail)
  have m : StrictMono f := fun _ _ => lt _ _
  obtain ⟨A,sub,c⟩ := (infinite_range_of_injective m.injective).exists_subset_card_eq n
  apply hb
  refine ⟨A,subset_univ _,c,?_⟩
  intro x hx y hy z hz h k
  obtain ⟨i,rfl⟩ := sub hx
  obtain ⟨j,rfl⟩ := sub hy
  obtain ⟨l,rfl⟩ := sub hz
  exact bl _ _ _ (m.lt_iff_lt.mp h) (m.lt_iff_lt.mp k)

def Red (r : Colour) := ∃ s : Set I, typeLT s = ω * 2 + 1 ∧ s.Triplewise r

local instance : IsWellOrder (ℕ ⊕ₗ ℕ) (· < ·) :=
  inferInstanceAs (IsWellOrder (ℕ ⊕ ℕ) (Sum.Lex (· < · : ℕ → ℕ → Prop) (· < · : ℕ → ℕ → Prop)))

local instance : IsWellOrder ((ℕ ⊕ₗ ℕ) ⊕ₗ Fin 1) (· < ·) :=
  inferInstanceAs (IsWellOrder ((ℕ ⊕ₗ ℕ) ⊕ Fin 1)
    (Sum.Lex (· < · : (ℕ ⊕ₗ ℕ) → _ → Prop) (· < · : Fin 1 → _ → Prop)))

lemma rows (sym : Sym r) (L : Filter I) (P : Set I) (z : I)
    (freq : ∃ᶠ x in L, x ∈ P ∧ x < z)
    (freq' : ∃ᶠ x in L, (∀ a ∈ P, a < x) ∧ x ∉ P ∧ x < z)
    (hp : ∀ᶠ x in L, ∀ᶠ y in L, ((x ∈ P ↔ y ∈ P) → x < y) ∧ r x y z)
    (hq : ∀ᶠ x in L, ∀ᶠ y in L, ∀ᶠ t in L, r x y t) : Red r := by
  classical
  let W (i : ℕ) := if i % 2 = 0 then {x ∈ P | x < z} else
    {x | (∀ a ∈ P, a < x) ∧ x ∉ P ∧ x < z}
  obtain ⟨f,h,p,q⟩ := diag L W (by intro i; unfold W; split <;> assumption) _ _ hp hq
  have left (i : ℕ) : f (2*i) ∈ P ∧ f (2*i) < z := by simpa [W] using h (2*i)
  have right (i : ℕ) : (∀ a ∈ P, a < f (2*i+1)) ∧ f (2*i+1) ∉ P ∧ f (2*i+1) < z := by
    simpa [W, Nat.add_mod] using h (2*i+1)
  have top (i) : f i < z := by
    have e := h i
    unfold W at e
    split at e
    · exact e.2
    · exact e.2.2
  have inj : Function.Injective f := by
    intro i j e
    have a (i j) (l : i < j) (d : f i = f j) : False :=
      ((p i j l).1 (by rw [d])).ne d
    exact le_antisymm (not_lt.mp fun l => a j i l e.symm) (not_lt.mp fun l => a i j l e)
  let u : ℕ → I := fun i => f (2*i)
  let w : ℕ → I := fun i => f (2*i+1)
  have um : StrictMono u := fun i j l =>
    (p (2*i) (2*j) (by omega)).1 (iff_of_true (left i).1 (left j).1)
  have wm : StrictMono w := fun i j l =>
    (p (2*i+1) (2*j+1) (by omega)).1 (iff_of_false (right i).2.1 (right j).2.1)
  let v : ℕ ⊕ₗ ℕ → I := Sum.elim u w
  have vm : StrictMono v := by
    rintro (i|i) (j|j) l
    · exact um (Sum.Lex.inl_lt_inl_iff.mp l)
    · exact (right j).1 _ (left i).1
    · exact (Sum.Lex.not_inr_lt_inl l).elim
    · exact wm (Sum.Lex.inr_lt_inr_iff.mp l)
  let g : (ℕ ⊕ₗ ℕ) ⊕ₗ Fin 1 → I := Sum.elim v (fun _ => z)
  have gm : StrictMono g := by
    rintro (i|i) (j|j) l
    · exact vm (Sum.Lex.inl_lt_inl_iff.mp l)
    · rcases i with i|i <;> exact top _
    · exact (Sum.Lex.not_inr_lt_inl l).elim
    · exact ((Sum.Lex.inr_lt_inr_iff.mp l).ne (Subsingleton.elim i j)).elim
  refine ⟨range g, ?_, ?_⟩
  · have e : typeLT (range g) = typeLT ((ℕ ⊕ₗ ℕ) ⊕ₗ Fin 1) :=
      by
        let emb : (· < · : ((ℕ ⊕ₗ ℕ) ⊕ₗ Fin 1) → _ → Prop) ↪r (· < · : range g → _ → Prop) :=
          { toFun := fun x => ⟨g x,mem_range_self _⟩
            inj' := fun _ _ e => gm.injective (congrArg Subtype.val e)
            map_rel_iff' := gm.lt_iff_lt }
        exact Ordinal.type_eq.mpr ⟨(RelIso.ofSurjective emb (fun ⟨_,x,hx⟩ =>
          ⟨x,Subtype.ext hx⟩)).symm⟩
    rw [e]
    change type (Sum.Lex (· < · : (ℕ ⊕ₗ ℕ) → _ → Prop) (· < · : Fin 1 → _ → Prop)) = _
    rw [type_sum_lex,type_fin, Nat.cast_one,Ordinal.mul_two]
    congr 1
    change type (Sum.Lex (· < · : ℕ → ℕ → Prop) (· < · : ℕ → ℕ → Prop)) = _
    rw [type_sum_lex,type_nat_lt]
  · have all : Triplewise (fun i j k => r (f i) (f j) (f k)) :=
      sortedTriplewise _ (fun _ _ _ a b c => sym _ _ _ (inj.ne a) (inj.ne b) (inj.ne c)) q
    have sub : range g ⊆ insert z (range f) := by
      rintro _ ⟨((i|i)|i),rfl⟩
      · exact Or.inr (mem_range_self _)
      · exact Or.inr (mem_range_self _)
      · exact Or.inl rfl
    apply sorted sym
    intro a ha b hb c hc ab bc
    have hi (x) (hx : x ∈ range g) : x ≤ z := (sub hx).elim le_of_eq
      fun ⟨i,e⟩ => e ▸ (top i).le
    obtain ⟨i,rfl⟩ := (sub ha).resolve_left (ab.trans_le (hi b hb)).ne
    obtain ⟨j,rfl⟩ := (sub hb).resolve_left (bc.trans_le (hi c hc)).ne
    rcases sub hc with rfl|⟨k,rfl⟩
    · rcases lt_or_gt_of_ne (show i ≠ j from fun e => ab.ne (by rw [e])) with l|l
      · exact (p _ _ l).2
      · exact (sym _ _ _ ab.ne (top j).ne (top i).ne).1.mpr (p _ _ l).2
    · exact all (i := i) (j := j) (k := k) (fun e => ab.ne (by rw [e]))
        (fun e => bc.ne (by rw [e])) (fun e => (ab.trans bc).ne (by rw [e]))

lemma force (sym : Sym r) (hb : ¬ HasBlue r n univ) (nr : ¬ Red r)
    (k : ℕ) : Step r k := by
  classical
  induction k with
  | zero => exact fun _ _ _ _ => ⟨∅,by simp,rfl,by simp [Blue],by simp⟩
  | succ k ih =>
    intro S G big core
    by_contra no
    obtain ⟨U,A,ac,au,su,inc,h⟩ := core S subset_rfl big
    let P := A ∩ S
    have pc : P.Countable := ac.mono inter_subset_left
    have pu : P ∈ U := inter_mem au su
    let T := {z ∈ S | ((∀ᶠ x in U, G x z) ∧ ∀ᶠ x in U, ∀ᶠ y in U, r x y z) ∧
      ∀ x ∈ P, x < z}
    have large : ¬ Small T := by
      intro sm
      apply h
      refine (sm.union (smallCnt (pc.biUnion fun x _ => initial x))).mono ?_
      intro z hz
      by_cases a : ∀ x ∈ P, x < z
      · exact Or.inl ⟨hz.1,hz.2,a⟩
      push Not at a
      obtain ⟨x,hx,l⟩ := a
      exact Or.inr (mem_biUnion hx (mem_Iic.mpr l))
    let D := insert U ((fun x : I => (pure x : Ultrafilter I)) '' P)
    have dc : D.Countable := (pc.image _).insert _
    have ds : ∀ X ∈ D, S ∈ X := by
      rintro X (rfl|⟨x,hx,rfl⟩)
      · exact su
      · simpa using hx.2
    let J (x y : I) : Set (Set I) := {Ioi x, {t | G x t}, {t | r x y t}, {t | ¬ r x y t},
      {t | ∀ᶠ a in U, r a x t}, {t | ∀ᶠ a in U, r x a t}}
    let C (i : I) := ⋃ x ∈ Iic i, ⋃ y ∈ Iic i, J x y
    have ct (i) : (C i).Countable := (initial i).biUnion fun x _ =>
      (initial i).biUnion fun y _ => by unfold J; simp
    have up : Monotone C := by
      intro i j l W hw
      obtain ⟨x,hx,m⟩ := mem_iUnion₂.mp hw
      obtain ⟨y,hy,o⟩ := mem_iUnion₂.mp m
      exact mem_biUnion (Iic_subset_Iic.mpr l hx) (mem_biUnion (Iic_subset_Iic.mpr l hy) o)
    obtain ⟨z,zt,V,tv,below,test,avoid'⟩ :=
      reflect large (fun _ e => e.1) ih no core D dc ds C ct up
    have tests {x y : I} (a : x < z) (b : y < z) {W : Set I} (w : W ∈ J x y) (m : z ∈ W) :
        W ∈ V := test _ (max_lt a b) _ (mem_biUnion (mem_Iic.mpr (le_max_left x y))
          (mem_biUnion (mem_Iic.mpr (le_max_right x y)) w)) m
    have vu : ∀ᶠ y in V, ∀ᶠ x in U, r x y z := by
      filter_upwards [tv,below,avoid' U (mem_insert _ _)] with y yt yz o
      by_contra e
      apply o
      filter_upwards [pu,yt.2.1.1,zt.2.1.1,Ultrafilter.eventually_not.mpr e] with x xp g g' ne
      exact ⟨yt.2.2 x xp,g,g',yz,ne⟩
    have uv : ∀ᶠ x in U, ∀ᶠ y in V, r x y z := by
      filter_upwards [pu,zt.2.1.1] with x xp g
      have a := zt.2.2 x xp
      have gx : {y | G x y} ∈ V := tests a a (by simp [J]) g
      filter_upwards [tv,below,gx,avoid' (pure x) (Or.inr ⟨x,xp,rfl⟩)] with y yt yz gy o
      by_contra e
      apply o
      change ∀ᶠ a in (pure x : Filter I), a < y ∧ G a y ∧ G a z ∧ y < z ∧ ¬ r a y z
      exact eventually_pure.mpr ⟨yt.2.2 x xp,gy,g,yz,e⟩
    have vi : ∀ᶠ x in (V : Filter I), ∀ᶠ y in (V : Filter I), x < y := by
      filter_upwards [below] with x hx
      exact tests hx hx (W := Ioi x) (by simp [J]) hx
    have vvv := limitRed hb V vi
    have vv : ∀ᶠ x in V, ∀ᶠ y in V, r x y z := by
      filter_upwards [below,vvv] with x hx hxy
      filter_upwards [below,hxy] with y hy e
      by_contra ne
      exact Ultrafilter.eventually_not.mp
        (show ∀ᶠ t in V, ¬ r x y t from tests hx hy (W := {t | ¬ r x y t}) (by simp [J]) ne) e
    have uz : ∀ᶠ x in U, x < z := (eventually_mem_set.mpr pu).mono zt.2.2
    have unp : ∀ᶠ y in V, y ∉ P := (eventually_mem_set.mpr tv).mono fun y yt e =>
      (yt.2.2 y e).false
    let L : Filter I := (U : Filter I) ⊔ (V : Filter I)
    have split {p : I → Prop} : (∀ᶠ x in L, p x) ↔ (∀ᶠ x in U, p x) ∧ (∀ᶠ x in V, p x) := Iff.rfl
    have vu' : ∀ᶠ y in V, ∀ᶠ x in U, r y x z := by
      filter_upwards [tv,below,vu] with y yt yz e
      filter_upwards [pu,e] with x xp col
      exact (sym x y z (yt.2.2 x xp).ne (show y < z from yz).ne (zt.2.2 x xp).ne).1.mp col
    have top : ∀ᶠ x in L, ∀ᶠ y in L, r x y z :=
      split.mpr ⟨(zt.2.1.2.and uv).mono fun _ e => split.mpr e,
        (vu'.and vv).mono fun _ e => split.mpr e⟩
    have lt : ∀ᶠ x in L, ∀ᶠ y in L, (x ∈ P ↔ y ∈ P) → x < y := by
      apply split.mpr
      constructor
      · filter_upwards [pu,inc] with x xp e
        exact split.mpr ⟨e.mono fun _ l _ => l,unp.mono fun _ l d => (l (d.mp xp)).elim⟩
      · filter_upwards [unp,vi] with x xp e
        exact split.mpr ⟨(eventually_mem_set.mpr pu).mono fun _ l d => (xp (d.mpr l)).elim,
          e.mono fun _ l _ => l⟩
    apply nr
    apply rows sym L P z
    · exact ((eventually_mem_set.mpr pu).and uz).frequently.filter_mono le_sup_left
    · exact (((eventually_mem_set.mpr tv).mono (fun _ e => e.2.2)).and
        (unp.and (eventually_mem_set.mpr below))).frequently.filter_mono le_sup_right
    · exact (lt.and top).mono fun _ e => e.1.and e.2
    have uvu : ∀ᶠ x in U, ∀ᶠ y in V, ∀ᶠ a in U, r x a y := by
      filter_upwards [uz,zt.2.1.2] with x hx e
      exact tests hx hx (W := {t | ∀ᶠ a in U, r x a t}) (by simp [J]) e
    have vvu : ∀ᶠ x in V, ∀ᶠ y in V, ∀ᶠ a in U, r a x y := by
      filter_upwards [below,vu] with x hx e
      exact tests hx hx (W := {t | ∀ᶠ a in U, r a x t}) (by simp [J]) e
    have lastU : ∀ᶠ x in L, ∀ᶠ y in L, ∀ᶠ a in U, r x y a := by
      apply split.mpr
      constructor
      · filter_upwards [pu,inc,limitRed hb U inc,uvu] with x xp l e d
        refine split.mpr ⟨e,?_⟩
        filter_upwards [tv,d] with y yt o
        filter_upwards [pu,l,o] with a ap xa col
        exact (sym x a y xa.ne (yt.2.2 _ ap).ne (yt.2.2 _ xp).ne).2.mp col
      · filter_upwards [tv,vi,vvu] with x xt l d
        apply split.mpr
        constructor
        · filter_upwards [pu,inc,xt.2.1.2] with y yp ylt o
          filter_upwards [pu,ylt,o] with a ap ya col
          have yx := xt.2.2 _ yp
          have ax := xt.2.2 _ ap
          exact (sym y x a yx.ne ax.ne' ya.ne).1.mp
            ((sym y a x ya.ne ax.ne yx.ne).2.mp col)
        · filter_upwards [tv,l,d] with y yt xy o
          filter_upwards [pu,o] with a ap col
          have ax := xt.2.2 _ ap
          have ay := yt.2.2 _ ap
          exact (sym x a y ax.ne' ay.ne xy.ne).2.mp
            ((sym a x y ax.ne xy.ne ay.ne).1.mp col)
    have low : ∀ᶠ x in L, x < z := split.mpr ⟨uz,below⟩
    filter_upwards [low,top,lastU] with x xz pair last
    filter_upwards [low,pair,last] with y yz col e
    exact split.mpr ⟨e,tests xz yz (W := {t | r x y t}) (by simp [J]) col⟩

lemma result (r : Colour) (sym : Sym r) (n : ℕ) : Red r ∨ HasBlue r n univ := by
  by_cases red : Red r
  · exact Or.inl red
  right
  by_contra hb
  have core : Core r univ (fun _ _ => True) := by
    intro T _ big
    by_contra miss
    obtain ⟨U,_,_,_,_,_,tu,rich⟩ := liftRich miss n T subset_rfl big
    obtain ⟨A,_,c,b,_⟩ := rich T tu ∅ (by simp)
    exact hb ⟨A,subset_univ _,c,b⟩
  obtain ⟨A,s,c,b,_⟩ := force sym hb red n univ _ largeUniv core
  exact hb ⟨A,s,c,b⟩

end OMA.Jones

open OMA.Jones in
theorem OMA.solution : OMA.R_Erdos70_erdos_70_R2.H1 := by
  intro n _ r sym
  rcases result r sym n with red|⟨A,_,hc,b⟩
  · exact Or.inl red
  · refine Or.inr ⟨↑A, ?_, sorted (r := fun x y z => ¬ r x y z)
      (fun x y z a b c => ⟨not_congr (sym x y z a b c).1, not_congr (sym x y z a b c).2⟩) b⟩
    rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset, hc]
