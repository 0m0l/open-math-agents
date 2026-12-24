import OMAReductions.R_Erdos70_erdos_70_R3

-- Credit: @longvvy
/-!
# Finite tails in the triple partition relation

This proves the real-order case of the finite-tail theorem of A. L. Jones,
*Partitioning triples and partially ordered sets* (Proc. AMS 136, 2008).
The argument uses a countable family of test sets to take limits of ultrafilters.
The ordinal embedding follows the sum construction in the repository's
`proofs/Erdos70.erdos_70.variants.erdos_rado.lean`.
-/

open Set Filter Ordinal Cardinal
open scoped Cardinal
open OMA.R_Erdos70_erdos_70_R3

namespace OMA.E70Tail

abbrev Colour := ℝ → ℝ → ℝ → Prop

def Sym (r : Colour) : Prop :=
  ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
    (r x y z ↔ r y x z) ∧ (r x y z ↔ r x z y)

def Blue (r : Colour) (A : Finset ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z → ¬ r x y z

def HasBlue (r : Colour) (n : ℕ) (S : Set ℝ) : Prop :=
  ∃ A : Finset ℝ, ↑A ⊆ S ∧ A.card = n ∧ Blue r A

def Link (r : Colour) (A : Finset ℝ) (z : ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x < y → ¬ r x y z

def Tail (r : Colour) (m : ℕ) : Prop :=
  ∃ (f : ℕ → ℝ) (A : Finset ℝ), StrictMono f ∧ A.card = m ∧
    (∀ i, ∀ a ∈ A, f i < a) ∧ (range f ∪ (A : Set ℝ)).Triplewise r

variable {r : Colour} {n m : ℕ} {S : Set ℝ}

lemma sorted {s : Set ℝ} (sym : Sym r)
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

lemma extendBlue {A : Finset ℝ} {y : ℝ} (h : Blue r A)
    (lt : ∀ x ∈ A, x < y) (link : Link r A y) : Blue r (insert y A) := by
  intro a ha b hb c hc hab hbc
  simp only [Finset.mem_insert] at ha hb hc
  have by' : b < y := hbc.trans_le (hc.elim le_of_eq fun e => (lt c e).le)
  have ha' := ha.resolve_left (hab.trans by').ne
  have hb' := hb.resolve_left by'.ne
  rcases hc with rfl | hc
  · exact link a ha' b hb' hab
  · exact h a ha' b hb' c hc hab hbc

/-- Thin any sequence of distinct points, without assuming it is in real order. -/
lemma thin (sym : Sym r) (hb : ¬ HasBlue r n S)
    (f : ℕ → ℝ) (fi : Function.Injective f) (fs : ∀ i, f i ∈ S) :
    ∃ g : ℕ ↪o ℕ, (range (f ∘ g)).Triplewise r := by
  have hs : ∀ g : ℕ ↪o ℕ, ∀ i j k : ℕ, i ≠ j → j ≠ k → i ≠ k →
      (r (f (g i)) (f (g j)) (f (g k)) ↔ r (f (g j)) (f (g i)) (f (g k))) ∧
      (r (f (g i)) (f (g j)) (f (g k)) ↔ r (f (g i)) (f (g k)) (f (g j))) :=
    fun g i j k a b c => sym _ _ _ (fi.ne (g.injective.ne a)) (fi.ne (g.injective.ne b))
      (fi.ne (g.injective.ne c))
  rcases ramseyTriples (fun i j k => r (f i) (f j) (f k)) with ⟨g, h⟩ | ⟨g, h⟩
  · have hr := sortedTriplewise (fun i j k => r (f (g i)) (f (g j)) (f (g k))) (hs g) h
    refine ⟨g, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ a b c
    exact hr (i := i) (j := j) (k := k) (fun e => a (by rw [e])) (fun e => b (by rw [e]))
      (fun e => c (by rw [e]))
  · have hbl := sortedTriplewise (fun i j k => ¬ r (f (g i)) (f (g j)) (f (g k)))
      (fun i j k a b c => ⟨not_congr (hs g i j k a b c).1, not_congr (hs g i j k a b c).2⟩) h
    obtain ⟨A, hA, hc⟩ :=
      (Set.infinite_range_of_injective (fi.comp g.injective)).exists_subset_card_eq n
    exfalso
    apply hb
    refine ⟨A, hA.trans (Set.range_subset_iff.mpr fun i => fs _), hc, ?_⟩
    intro x hx y hy z hz hxy hyz
    obtain ⟨i, rfl⟩ := hA hx
    obtain ⟨j, rfl⟩ := hA hy
    obtain ⟨k, rfl⟩ := hA hz
    exact hbl (i := i) (j := j) (k := k) (fun e => hxy.ne (by rw [e]))
      (fun e => hyz.ne (by rw [e])) (fun e => (hxy.trans hyz).ne (by rw [e]))

/-- If no uncountable independent set exists, an infinite clique can be chosen. -/
lemma pairClique (G : ℝ → ℝ → Prop) (sg : ∀ x y, G x y → G y x)
    (T : Set ℝ) (ht : ¬ T.Countable)
    (ind : ∀ A ⊆ T, A.Pairwise (fun x y => ¬ G x y) → A.Countable) :
    ∃ f : ℕ → ℝ, Function.Injective f ∧ (∀ i, f i ∈ T) ∧
      ∀ i j, i ≠ j → G (f i) (f j) := by
  classical
  let R := {A : Set ℝ // A ⊆ T ∧ ¬ A.Countable}
  have pick (A : R) : ∃ x ∈ A.val, ¬ {y ∈ A.val | x ≠ y ∧ G x y}.Countable := by
    by_contra! sm
    let P := {B : Set ℝ | B ⊆ A.val ∧ B.Pairwise (fun x y => ¬ G x y)}
    obtain ⟨B, hB, hmax⟩ := zorn_subset P (by
      intro c hc hchain
      refine ⟨⋃₀ c, ⟨sUnion_subset fun a ha => (hc ha).1, ?_⟩, fun a ha => subset_sUnion_of_mem ha⟩
      intro x hx y hy hne
      obtain ⟨u, hu, xu⟩ := mem_sUnion.mp hx
      obtain ⟨v, hv, yv⟩ := mem_sUnion.mp hy
      rcases hchain.total hu hv with h | h
      · exact (hc hv).2 (h xu) yv hne
      · exact (hc hu).2 xu (h yv) hne)
    have bc := ind B (hB.1.trans A.2.1) hB.2
    apply A.2.2
    refine (bc.union (bc.biUnion fun x hx => sm x (hB.1 hx))).mono ?_
    intro y hy
    by_contra no
    have yn : y ∉ B := fun h => no (Or.inl h)
    have ng (x) (hx : x ∈ B) (ne : y ≠ x) : ¬ G x y :=
      fun g => no (Or.inr (mem_biUnion hx ⟨hy, ne.symm, g⟩))
    have hi : insert y B ∈ P := ⟨insert_subset hy hB.1,
      hB.2.insert fun x hx ne => ⟨fun e => ng x hx ne (sg _ _ e), ng x hx ne⟩⟩
    exact yn (hmax hi (subset_insert _ _) (mem_insert _ _))
  choose p hp hbig using pick
  let step : R → R := fun A => ⟨_, fun _ h => A.2.1 (show _ ∈ A.val from h.1), hbig A⟩
  let a : ℕ → R := fun i => step^[i] ⟨T, subset_rfl, ht⟩
  have sub : Antitone (fun i => (a i).val) := by
    apply antitone_nat_of_succ_le
    intro i
    change (a (i+1)).val ⊆ (a i).val
    rw [show a (i+1) = step (a i) from Function.iterate_succ_apply' ..]
    exact fun _ h => h.1
  have good (i j : ℕ) (h : i < j) : p (a i) ≠ p (a j) ∧ G (p (a i)) (p (a j)) := by
    have k : p (a j) ∈ (a (i+1)).val := sub h (hp _)
    rw [show a (i+1) = step (a i) from Function.iterate_succ_apply' ..] at k
    exact k.2
  refine ⟨fun i => p (a i), ?_, fun i => (a i).2.1 (hp _), ?_⟩
  · intro i j e
    exact le_antisymm (not_lt.mp fun h => (good j i h).1 e.symm)
      (not_lt.mp fun h => (good i j h).1 e)
  · intro i j h
    exact (lt_or_gt_of_ne h).elim (fun l => (good i j l).2) (fun l => sg _ _ (good j i l).2)

/-- A finite red tail with two suitable mixed colours extends downwards. -/
lemma finishRed (sym : Sym r) (hb : ¬ HasBlue r n S)
    (U : Ultrafilter ℝ) (hs : S ∈ U)
    (A : Finset ℝ) (hc : A.card = m) (ha : (A : Set ℝ).Triplewise r)
    (h1 : ∀ᶠ x in U, (∀ a ∈ A, x < a) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r x a b))
    (h2 : ∀ᶠ x in U, ∀ᶠ y in U, x < y ∧ ∀ a ∈ A, r x y a) : Tail r m := by
  let P (x : ℝ) := x ∈ S ∧ ((∀ a ∈ A, x < a) ∧
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r x a b)) ∧
    ∀ᶠ y in U, x < y ∧ ∀ a ∈ A, r x y a
  have hp : ∀ᶠ x in U, P x := (eventually_mem_set.mpr hs).and (h1.and h2)
  obtain ⟨f, hf, rel⟩ := exists_seq_of_forall_finset_exists P
    (fun x y => x < y ∧ ∀ a ∈ A, r x y a) (by
      intro B hB
      exact (hp.and (B.finite_toSet.eventually_all.mpr fun i hi => (hB i hi).2.2)).exists)
  have inc : StrictMono f := fun i j h => (rel i j h).1
  obtain ⟨g, hg⟩ := thin sym hb f inc.injective fun i => (hf i).1
  have mono : StrictMono (f ∘ g) := inc.comp g.strictMono
  have sep : ∀ i, ∀ a ∈ A, (f ∘ g) i < a := fun i => (hf (g i)).2.1.1
  refine ⟨f ∘ g, A, mono, hc, sep, sorted sym ?_⟩
  intro x hx y hy z hz a b
  rcases hz with ⟨k, rfl⟩ | hz
  · have mem (t : ℝ) (ht : t ∈ range (f ∘ g) ∪ (A : Set ℝ)) (lt : t < (f ∘ g) k) :
        t ∈ range (f ∘ g) := ht.resolve_right fun e => (sep k t e).not_ge lt.le
    exact hg (mem x hx (a.trans b)) (mem y hy b) (mem_range_self k) a.ne b.ne (a.trans b).ne
  · rcases hy with ⟨j, rfl⟩ | hy
    · rcases hx with ⟨i, rfl⟩ | hx
      · exact (rel _ _ (g.strictMono (mono.lt_iff_lt.mp a))).2 z hz
      · exact (a.not_ge (sep j x hx).le).elim
    · rcases hx with ⟨i, rfl⟩ | hx
      · exact (hf (g i)).2.1.2 y hy z hz b.ne
      · exact ha hx hy hz a.ne b.ne (a.trans b).ne

/-- A red double limit cannot hold for uncountably many possible top points.
The graph of red single limits either has an infinite clique or lets us extend
a blue set from the outer induction. -/
lemma scarce (sym : Sym r) (nr : ¬ Tail r m) (hb : ¬ HasBlue r (n+1) S)
    (ih : ∀ T ⊆ S, ¬ T.Countable → HasBlue r n T)
    (U : Ultrafilter ℝ) (hs : S ∈ U) (inc : ∀ᶠ x in (U : Filter ℝ), ∀ᶠ y in (U : Filter ℝ), x < y) :
    {z ∈ S | (∀ᶠ x in U, x < z) ∧ ∀ᶠ x in U, ∀ᶠ y in U, r x y z}.Countable := by
  classical
  let T := {z ∈ S | (∀ᶠ x in U, x < z) ∧ ∀ᶠ x in U, ∀ᶠ y in U, r x y z}
  let G (a b : ℝ) := ∀ᶠ x in U, r x a b ∨ r x b a
  by_contra big
  have ind : ∀ B ⊆ T, B.Pairwise (fun a b => ¬ G a b) → B.Countable := by
    intro B hB hpair
    by_contra hbig
    obtain ⟨A, sub, hc, blue⟩ := ih B (fun _ h => (hB h).1) hbig
    have low : ∀ᶠ x in U, ∀ a ∈ A, x < a :=
      A.finite_toSet.eventually_all.mpr fun a ha => (hB (sub ha)).2.1
    have links : ∀ᶠ x in U, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ r x a b := by
      refine A.finite_toSet.eventually_all.mpr fun a ha =>
        A.finite_toSet.eventually_all.mpr fun b hb' => ?_
      by_cases h : a = b
      · exact Eventually.of_forall fun _ ne => (ne h).elim
      · exact (Ultrafilter.eventually_not.mpr (show ¬ G a b from
          hpair (sub ha) (sub hb') h)).mono fun _ e _ f => e (Or.inl f)
    obtain ⟨x, xs, xlo, xl⟩ := ((eventually_mem_set.mpr hs).and (low.and links)).exists
    have xn : x ∉ A := fun h => (xlo x h).false
    apply hb
    refine ⟨insert x A, by rw [Finset.coe_insert]; exact insert_subset xs (fun _ h =>
      (hB (sub h)).1), by rw [Finset.card_insert_of_notMem xn, hc], ?_⟩
    intro a ha b hb' c hc' ab bc
    simp only [Finset.mem_insert] at ha hb' hc'
    have xb := (ha.elim (fun e => e.symm.le) fun h => (xlo a h).le).trans_lt ab
    have bb := hb'.resolve_left xb.ne'
    have cc := hc'.resolve_left (xb.trans bc).ne'
    rcases ha with rfl | ha
    · exact xl b bb c cc bc.ne
    · exact blue _ ha _ bb _ cc ab bc
  obtain ⟨f, fi, ft, fg⟩ := pairClique G
    (fun _ _ h => h.mono fun _ e => e.symm) T big ind
  obtain ⟨g, red⟩ := thin sym hb f fi (fun i => (ft i).1)
  obtain ⟨A, sub, hc⟩ := (infinite_range_of_injective (fi.comp g.injective)).exists_subset_card_eq m
  have atT : (A : Set ℝ) ⊆ T := sub.trans (range_subset_iff.mpr fun _ => ft _)
  apply nr
  apply finishRed sym hb U hs A hc (red.mono sub)
  · have lo : ∀ᶠ x in U, ∀ a ∈ A, x < a :=
      A.finite_toSet.eventually_all.mpr fun a ha => (atT ha).2.1
    refine lo.and (A.finite_toSet.eventually_all.mpr fun a ha =>
      A.finite_toSet.eventually_all.mpr fun b hb' => ?_)
    by_cases e : a = b
    · exact Eventually.of_forall fun _ ne => (ne e).elim
    have edge : G a b := by
      obtain ⟨i, rfl⟩ := sub ha
      obtain ⟨j, rfl⟩ := sub hb'
      exact fg _ _ fun h => e (congrArg f h)
    filter_upwards [lo, edge] with x hx hr ne
    exact hr.elim id ((sym x a b (hx a ha).ne ne (hx b hb').ne).2.mpr)
  · have e : ∀ᶠ x in U, ∀ a ∈ A, ∀ᶠ y in U, r x y a :=
      A.finite_toSet.eventually_all.mpr fun a ha => (atT ha).2.2
    exact inc.and e |>.mono fun _ h => h.1.and (A.finite_toSet.eventually_all.mpr h.2)

/-- Close countably many tests under intersections and the colour profiles
of points in the chosen countable supports. -/
lemma cells (r : Colour) (S : Set ℝ) (D : Set ℝ → Set ℝ) (dc : ∀ W, (D W).Countable) :
    ∃ C : Set (Set ℝ), C.Countable ∧ S ∈ C ∧
      (∀ q : ℚ, Iio (q : ℝ) ∈ C ∧ Ioi (q : ℝ) ∈ C) ∧
      (∀ V ∈ C, ∀ W ∈ C, V ∩ W ∈ C) ∧
      ∀ x ∈ ⋃ W ∈ C, D W, ∀ y ∈ ⋃ W ∈ C, D W, ∀ p : Prop, {z | r x y z ↔ p} ∈ C := by
  classical
  let pts (B : Set (Set ℝ)) := ⋃ W ∈ B, D W
  let F (B : Set (Set ℝ)) := B ∪
    (⋃ V ∈ B, ⋃ W ∈ B, ({V ∩ W} : Set (Set ℝ))) ∪
    (⋃ x ∈ pts B, ⋃ y ∈ pts B, ({ {z | r x y z}, {z | ¬ r x y z} } : Set (Set ℝ)))
  let B₀ := ({S} : Set (Set ℝ)) ∪ range (fun q : ℚ => Iio (q : ℝ)) ∪
    range (fun q : ℚ => Ioi (q : ℝ))
  let B : ℕ → Set (Set ℝ) := fun i => F^[i] B₀
  have step (i) : B (i+1) = F (B i) := Function.iterate_succ_apply' ..
  have up : Monotone B := monotone_nat_of_le_succ fun i => by
    rw [step]; exact fun _ h => Or.inl (Or.inl h)
  have ct (i) : (B i).Countable := by
    induction i with
    | zero => exact ((countable_singleton S).union (countable_range _)).union (countable_range _)
    | succ i ih =>
      rw [step]
      have d : (pts (B i)).Countable := ih.biUnion fun W _ => dc W
      exact (ih.union (ih.biUnion fun V _ => ih.biUnion fun W _ => countable_singleton _)).union
        (d.biUnion fun x _ => d.biUnion fun y _ => (countable_singleton _).insert _)
  refine ⟨⋃ i, B i, countable_iUnion ct, mem_iUnion.mpr ⟨0, Or.inl (Or.inl rfl)⟩, ?_, ?_, ?_⟩
  · intro q
    exact ⟨mem_iUnion.mpr ⟨0, Or.inl (Or.inr ⟨q, rfl⟩)⟩, mem_iUnion.mpr ⟨0, Or.inr ⟨q, rfl⟩⟩⟩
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

/-- Choose a point outside the exceptions with uncountably many predecessors
in each test set containing it. Only the first point left in a test can fail. -/
lemma anchor {C : Set (Set ℝ)} (ct : C.Countable)
    (cuts : ∀ q : ℚ, Iio (q : ℝ) ∈ C ∧ Ioi (q : ℝ) ∈ C)
    (meet : ∀ V ∈ C, ∀ W ∈ C, V ∩ W ∈ C) (big : ¬ S.Countable)
    (E : Set ℝ) (ec : E.Countable) :
    ∃ b ∈ S, b ∉ E ∧ ∀ V ∈ C, b ∈ V → ∃ W ∈ C, W ⊆ V ∩ Iio b ∧ ¬ W.Countable := by
  let small := {V ∈ C | V.Countable}
  let L := E ∪ ⋃₀ small
  have lc : L.Countable := ec.union ((ct.mono (show small ⊆ C from fun _ h => h.1)).sUnion
    fun _ h => h.2)
  let first (V : Set ℝ) := {x ∈ V \ L | ∀ y ∈ V \ L, x ≤ y}
  have fc (V) : (first V).Countable :=
    Set.Subsingleton.countable (fun _ hx _ hy => le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1))
  obtain ⟨b, bs, bn⟩ := Set.not_subset.mp (show ¬ S ⊆ L ∪ ⋃ V ∈ C, first V from
    fun h => big ((lc.union (ct.biUnion fun V _ => fc V)).mono h))
  have bl : b ∉ L := fun h => bn (Or.inl h)
  refine ⟨b, bs, fun e => bl (Or.inl e), ?_⟩
  intro V hv bv
  have hn : ¬ ∀ y ∈ V \ L, b ≤ y := fun h =>
    bn (Or.inr (mem_biUnion hv (show b ∈ first V from ⟨⟨bv, bl⟩, h⟩)))
  push Not at hn
  obtain ⟨y, ⟨yv, yl⟩, yb⟩ := hn
  obtain ⟨q, yq, qb⟩ := exists_rat_btwn yb
  have h := meet V hv _ (cuts q).1
  refine ⟨_, h, fun x hx => ⟨hx.1, lt_trans hx.2 qb⟩, ?_⟩
  intro bad
  exact yl (Or.inr (mem_sUnion.mpr ⟨_, ⟨h, bad⟩, yv, yq⟩))

/-- Approximate b from below. A set in the limiting ultrafilter is large
for some earlier ultrafilter, and every test at b persists in the limit. -/
lemma approach {C : Set (Set ℝ)} (sc : S ∈ C)
    (meet : ∀ V ∈ C, ∀ W ∈ C, V ∩ W ∈ C)
    {b : ℝ} (bs : b ∈ S)
    (near : ∀ V ∈ C, b ∈ V → ∃ W ∈ C, W ⊆ V ∩ Iio b ∧ ¬ W.Countable)
    (U : Set ℝ → Ultrafilter ℝ)
    (inside : ∀ W, W ⊆ S → ¬ W.Countable → W ∈ U W) :
    ∃ V : Ultrafilter ℝ, Iio b ∈ V ∧ (∀ T ∈ C, b ∈ T → T ∈ V) ∧
      ∀ X ∈ V, ∃ W ∈ C, W ⊆ S ∧ ¬ W.Countable ∧ X ∈ U W := by
  let F : Filter ℝ := {
    sets := {X | ∃ T ∈ C, b ∈ T ∧
      ∀ W ∈ C, W ⊆ S → W ⊆ T ∩ Iio b → ¬ W.Countable → X ∈ U W}
    univ_sets := ⟨S, sc, bs, fun _ _ _ _ _ => univ_mem⟩
    sets_of_superset := by
      rintro X Y ⟨T, ht, bt, h⟩ xy
      exact ⟨T, ht, bt, fun W w s t u => mem_of_superset (h W w s t u) xy⟩
    inter_sets := by
      rintro X Y ⟨T, ht, bt, h⟩ ⟨R, hr, br, k⟩
      refine ⟨_, meet T ht R hr, ⟨bt, br⟩, fun W w s t u => inter_mem
        (h W w s (fun x hx => ⟨(t hx).1.1, (t hx).2⟩) u)
        (k W w s (fun x hx => ⟨(t hx).1.2, (t hx).2⟩) u)⟩ }
  have : F.NeBot := by
    constructor
    intro e
    have no : (∅ : Set ℝ) ∈ F := by rw [e]; simp
    obtain ⟨T, ht, bt, h⟩ := no
    obtain ⟨W, hw, sub, big⟩ := near _ (meet S sc T ht) ⟨bs, bt⟩
    exact empty_notMem (U W : Filter ℝ)
      (h W hw (fun _ x => (sub x).1.1) (fun _ x => ⟨(sub x).1.2, (sub x).2⟩) big)
  obtain ⟨V, le⟩ := Ultrafilter.exists_le F
  refine ⟨V, le (show Iio b ∈ F from ⟨S, sc, bs, fun W _ ws sub big =>
    mem_of_superset (inside W ws big) fun _ x => (sub x).2⟩), ?_, ?_⟩
  · intro T ht bt
    exact le (show T ∈ F from ⟨T, ht, bt, fun W _ ws sub big =>
      mem_of_superset (inside W ws big) fun _ x => (sub x).1⟩)
  · intro X hx
    by_contra! fail
    have h : Xᶜ ∈ F :=
      ⟨S, sc, bs, fun W hw ws _ big => Ultrafilter.compl_mem_iff_notMem.mpr (fail W hw ws big)⟩
    exact Ultrafilter.compl_mem_iff_notMem.mp (le h) hx

/-- In every large subset, a blue k-set can be made compatible with any
finite list of later points outside E. -/
def Rich (r : Colour) (S : Set ℝ) (k : ℕ) (U : Ultrafilter ℝ) (E : Set ℝ) : Prop :=
  ∀ X ∈ U, ∀ Z : Finset ℝ,
    (∀ z ∈ Z, z ∈ S ∧ z ∉ E ∧ ∀ᶠ x in U, x < z) →
    ∃ A : Finset ℝ, ↑A ⊆ X ∧ A.card = k ∧ Blue r A ∧ ∀ z ∈ Z, Link r A z

lemma liftRich (sym : Sym r) (nr : ¬ Tail r m) (hb : ¬ HasBlue r (n+1) S)
    (ih : ∀ T ⊆ S, ¬ T.Countable → HasBlue r n T) (k : ℕ) :
    ∀ T ⊆ S, ¬ T.Countable →
      ∃ (U : Ultrafilter ℝ) (D E : Set ℝ), D.Countable ∧ E.Countable ∧
        D ∈ U ∧ T ∈ U ∧ Rich r S k U E := by
  classical
  induction k with
  | zero =>
    intro T _ ht
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr (show T ≠ ∅ from
      fun e => ht (e ▸ countable_empty))
    obtain ⟨U, le⟩ := Ultrafilter.exists_le (pure x : Filter ℝ)
    refine ⟨U, {x}, ∅, countable_singleton _, countable_empty,
      le (by simp), le (by simpa using hx), ?_⟩
    intro X _ Z _
    exact ⟨∅, by simp, rfl, by simp [Blue], by simp [Link]⟩
  | succ k prev =>
    intro T ts big
    have choices (W : Set ℝ) :
        ∃ (U : Ultrafilter ℝ) (D E : Set ℝ), D.Countable ∧ E.Countable ∧
          (W ⊆ T → ¬ W.Countable → D ∈ U ∧ W ∈ U ∧ Rich r S k U E) := by
      by_cases h : W ⊆ T ∧ ¬ W.Countable
      · obtain ⟨U, D, E, d, e, g⟩ := prev W (h.1.trans ts) h.2
        exact ⟨U, D, E, d, e, fun _ _ => g⟩
      · obtain ⟨U, D, E, d, e, _⟩ := prev T ts big
        exact ⟨U, D, E, d, e, fun a b => (h ⟨a, b⟩).elim⟩
    choose U D E dc ec old using choices
    obtain ⟨C, ct, tc, cuts, meet, tests⟩ := cells r T D dc
    let P := ⋃ W ∈ C, D W
    let Q := ⋃ W ∈ C, E W
    have pc : P.Countable := ct.biUnion fun W _ => dc W
    have qc : Q.Countable := ct.biUnion fun W _ => ec W
    obtain ⟨b, bt, bq, near⟩ := anchor ct cuts meet big Q qc
    obtain ⟨V, below, test, reflect⟩ := approach tc meet bt near U
      (fun W wt w => (old W wt w).2.1)
    have tv : T ∈ V := test T tc bt
    have pv : P ∈ V := by
      by_contra miss
      obtain ⟨W, hw, wt, w, hn⟩ := reflect Pᶜ (Ultrafilter.compl_mem_iff_notMem.mpr miss)
      apply Ultrafilter.compl_mem_iff_notMem.mp hn
      exact mem_of_superset (old W wt w).1 fun _ h => mem_biUnion hw h
    have gt (x : ℝ) (lt : x < b) : ∀ᶠ y in V, x < y := by
      obtain ⟨q, xq, qb⟩ := exists_rat_btwn lt
      exact (eventually_mem_set.mpr (test _ (cuts q).2 qb)).mono fun _ e => lt_trans xq e
    have inc : ∀ᶠ x in (V : Filter ℝ), ∀ᶠ y in (V : Filter ℝ), x < y :=
      (eventually_mem_set.mpr below).mono gt
    let bad := {z ∈ S | (∀ᶠ x in V, x < z) ∧ ∀ᶠ x in V, ∀ᶠ y in V, r x y z}
    have bc : bad.Countable := scarce sym nr hb ih V (mem_of_superset tv ts) inc
    refine ⟨V, P, Q ∪ bad, pc, qc.union bc, pv, tv, ?_⟩
    intro X hx Z hz
    have good : ∀ᶠ x in V, ∀ z ∈ Z, x < z ∧ ∀ᶠ y in V, ¬ r x y z := by
      refine Z.finite_toSet.eventually_all.mpr fun z zm => ?_
      obtain ⟨zs, zn, zl⟩ := hz z zm
      have h : ¬ ∀ᶠ x in V, ∀ᶠ y in V, r x y z := fun e => zn (Or.inr ⟨zs, zl, e⟩)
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
      have h := test _ (tests a (sub ha).2.1 c (sub hc).2.1 (r a c b)) Iff.rfl
      exact (eventually_mem_set.mpr h).mono fun _ hy ac e =>
        links b (Finset.mem_insert_self ..) a ha c hc ac (hy.mp e)
    have cross : ∀ᶠ y in V, ∀ a ∈ A, a < y ∧ ∀ z ∈ Z, ¬ r a y z :=
      A.finite_toSet.eventually_all.mpr fun a ha => (gt a (sub ha).2.2.1).and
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

/-- If there is no red copy of ω + m, every uncountable set contains
blue sets of every prescribed finite size. -/
lemma forceBlue (sym : Sym r) (nr : ¬ Tail r m) (n : ℕ) :
    ∀ S : Set ℝ, ¬ S.Countable → HasBlue r n S := by
  induction n with
  | zero =>
    intro S _
    exact ⟨∅, by simp, rfl, by simp [Blue]⟩
  | succ n prev =>
    intro S hS
    by_contra hb
    obtain ⟨U, D, E, _, _, _, hs, h⟩ :=
      liftRich sym nr hb (fun T _ hT => prev T hT) (n+1) S subset_rfl hS
    obtain ⟨A, sub, hc, bl, _⟩ := h S hs ∅ (by simp)
    exact hb ⟨A, sub, hc, bl⟩

lemma embed {β : Ordinal.{0}} (e : β = ω + (m : Ordinal.{0})) (red : Tail r m) :
    ∃ f : β.ToType ↪o ℝ, (range f).Triplewise r := by
  obtain ⟨f, A, hf, card, sep, tr⟩ := red
  let y := A.orderEmbOfFin card
  have hxy (i j) : f i < y j := sep i _ (A.orderEmbOfFin_mem card j)
  have ht : type (Sum.Lex (· < · : ℕ → ℕ → Prop) (· < · : Fin m → Fin m → Prop)) = β := by
    rw [type_sum_lex, type_nat_lt, type_fin, e]
  have hiso : Nonempty ((· < · : β.ToType → _ → Prop) ≃r
      (Sum.Lex (· < · : ℕ → ℕ → Prop) (· < · : Fin m → Fin m → Prop))) := by
    rw [← Ordinal.type_eq, type_toType, ht]
  obtain ⟨u⟩ := hiso
  let g : ℕ ⊕ Fin m → ℝ := Sum.elim f y
  have hg : ∀ a b, Sum.Lex (· < ·) (· < ·) a b → g a < g b := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · exact hf (Sum.lex_inl_inl.mp hab)
    · exact hxy a b
    · exact absurd hab Sum.lex_inr_inl
    · exact y.strictMono (Sum.lex_inr_inr.mp hab)
  have strict : StrictMono (fun i => g (u i)) := fun i j hij => hg _ _ (u.map_rel_iff.mpr hij)
  refine ⟨OrderEmbedding.ofStrictMono _ strict, tr.mono ?_⟩
  rintro _ ⟨i, rfl⟩
  change g (u i) ∈ range f ∪ (A : Set ℝ)
  rcases u i with a | a
  · exact Or.inl (mem_range_self a)
  · exact Or.inr (A.orderEmbOfFin_mem card a)

end OMA.E70Tail

open OMA.E70Tail in
theorem OMA.solution : OMA.R_Erdos70_erdos_70_R3.H1 := by
  intro β _hcount hlow hhigh n _hn r sym
  rw [Ordinal.mul_two] at hhigh
  have hd : β - ω < ω := by
    by_contra! h
    exact hhigh.not_ge ((add_le_add_right h ω).trans (Ordinal.add_sub_cancel_of_le hlow.le).le)
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hd
  have e : β = ω + (m : Ordinal.{0}) := by
    rw [← hm, Ordinal.add_sub_cancel_of_le hlow.le]
  by_cases h : Tail r m
  · exact Or.inl (embed e h)
  · obtain ⟨A, _, hc, bl⟩ := forceBlue sym h n univ Set.not_countable_univ
    refine Or.inr ⟨↑A, ?_, sorted (r := fun x y z => ¬ r x y z)
      (fun x y z a b c => ⟨not_congr (sym x y z a b c).1, not_congr (sym x y z a b c).2⟩) bl⟩
    rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset, hc]
