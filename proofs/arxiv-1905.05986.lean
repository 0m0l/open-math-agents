import OMAStatements.S_arxiv_1905_05986

-- Credit: @asieke

/-!
# Edge-disjoint caterpillar realizations

Conjecture 1 of István Miklós, Geneva Schlafly, Yuheng Wang and Zhangyang Wei,
“Edge Disjoint Caterpillar Realizations”, https://arxiv.org/abs/1905.05986.

The leaf-removal and subdivision ideas come from Lemmas 4.3 and 4.5
of that paper. We organize all removals in advance and build the
backbones first. The padding argument at the end follows the merged
reduction arxiv-1905.05986.R1, cited there. We use Walecki's path
decomposition. For the first insertion in the tiny cases we use
the rainbow diameters, as suggested in the earlier problem notes
(https://lefttosolve.com/p/arxiv-1905.05986, also
https://doi.org/10.1016/j.disc.2011.01.016).

Here is a guide to the proof.

* A new vertex either subdivides one edge of every path, or has an
  omitted row r and a prescribed parent. In the latter case we choose
  one edge from every other path, avoiding the parent. The chosen
  edges must be vertex-disjoint. The pendant edge in r is reserved.
* For the late stages we prove a rainbow matching theorem for linear
  forests with unequal lengths. In a maximal configuration with one
  missing color, some representatives can choose between two endpoints.
  Strict Hall inequalities on the options permit exchanges. Counting
  edges in the missing color gives the obstruction in `obstruction`.
  Applying it again after deletions gives `rainbow`. The proof uses
  the total number of omitted vertices across the rows.
* At the beginning we control which edges are used. Write p = k for
  odd k and p = k−1 for even k. In the p ordinary rows, the cross
  edges between the two sides of the Walecki array form p matchings.
  For even k two of them are used to build the extra row.
* We schedule the remaining cross matchings by grouping requests
  according to their preferred positions. If a position has already
  been used, an earlier subdivision usually supplies a substitute.
  Hall's theorem reduces the last possible conflict to a common
  forbidden position. Swapping representatives changes the conflicting
  row while keeping a second substitute position fixed.
* After these insertions there are 3p vertices, unless we can finish
  earlier. A few further matchings use edges within the two sides.
  Reversing the direction changes which row needs a substitute.
  These steps reach the late-stage theorem. The small cases use
  explicit finite path arrays, with a two-step certificate for k = 4.

The main assembly lemmas are `Course.pack`, `many_pack`, `Mini.pack`,
`plan_packed`, and `pack_matrix`.
-/

/-! ## 1. Representatives with a choice of endpoints -/

section

/-! A representative theorem for linear forests, via pairs of alternative endpoints. -/

open Finset
namespace CaterpillarPacking

variable {I V : Type} [DecidableEq I] [DecidableEq V]

/-- An indexed forest, described by its strict Hall inequalities. -/
def Thin (s : Finset I) (f : I → Finset V) : Prop :=
  ∀ a ⊆ s, a.Nonempty → a.card < (a.biUnion f).card

def Free (s : Finset I) (f : I → Finset V) (e : Finset V) : Prop :=
  ∀ a ⊆ s, a.card + 2 ≤ (a.biUnion f ∪ e).card

omit [DecidableEq I] in
lemma Thin.mono {s t : Finset I} {f : I → Finset V} (h : Thin s f) (ht : t ⊆ s) :
    Thin t f := fun a ha => h a (ha.trans ht)

omit [DecidableEq I] in
lemma Free.mono {s t : Finset I} {f : I → Finset V} {e : Finset V}
    (h : Free s f e) (ht : t ⊆ s) : Free t f e :=
  fun a ha => h a (ha.trans ht)

omit [DecidableEq I] in
lemma Thin.congr {s : Finset I} {f g : I → Finset V}
    (h : Thin s f) (he : ∀ i ∈ s, f i = g i) : Thin s g := by
  intro a ha hne
  rw [show a.biUnion g = a.biUnion f from biUnion_congr rfl (fun i hi => (he i (ha hi)).symm)]
  exact h a ha hne

lemma Thin.add {s : Finset I} {f : I → Finset V} {i : I}
    (h : Thin s f) (hf : Free s f (f i)) : Thin (insert i s) f := by
  intro a ha hne
  by_cases hia : i ∈ a
  · have hs : a.erase i ⊆ s := fun x hx =>
      (mem_insert.mp (ha (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    have hb := hf _ hs
    rw [union_comm, ← biUnion_insert, insert_erase hia] at hb
    have := card_erase_add_one hia
    omega
  · exact h a (fun x hx => (mem_insert.mp (ha hx)).resolve_left (by
      rintro rfl
      exact hia hx)) hne

lemma Thin.select {s : Finset I} {f : I → Finset V} {e : Finset V}
    (h : Free s f e) (he : e.card = 2) :
    ∃ g : I → V, Set.InjOn g s ∧ ∀ i ∈ s, g i ∈ f i ∧ g i ∉ e := by
  classical
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < e.card by omega)
  let t : (i : ↥s) → Finset V := fun i => f i \ e
  have ht : ∀ a : Finset ↥s, a.card ≤ (a.biUnion t).card := by
    intro a
    have hc := h (a.image Subtype.val) (by
      intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact j.property)
    rw [card_image_of_injective _ Subtype.val_injective] at hc
    apply Nat.le_of_add_le_add_right (b := 2)
    refine hc.trans ?_
    have hm : (a.image Subtype.val).biUnion f ∪ e ⊆ a.biUnion t ∪ e := by
      intro x hx
      by_cases hxe : x ∈ e
      · exact mem_union_right _ hxe
      obtain ⟨y, hy, hxy⟩ := mem_biUnion.mp ((mem_union.mp hx).resolve_right hxe)
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact mem_union_left _ (mem_biUnion.mpr ⟨z, hz, mem_sdiff.mpr ⟨hxy, hxe⟩⟩)
    simpa [he] using (card_le_card hm).trans (card_union_le _ _)
  obtain ⟨g, hg, hgt⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp ht
  refine ⟨fun i => if hi : i ∈ s then g ⟨i, hi⟩ else v, ?_, ?_⟩
  · intro i hi j hj hij
    change i ∈ s at hi
    change j ∈ s at hj
    simp only [dif_pos hi, dif_pos hj] at hij
    exact congrArg Subtype.val (hg hij)
  · intro i hi
    simp only [dif_pos hi]
    exact mem_sdiff.mp (hgt ⟨i, hi⟩)

omit [DecidableEq I] in
lemma Thin.block {s : Finset I} {f : I → Finset V} {e : Finset V}
    (h : Thin s f) (he : e.card = 2) (hb : ¬ Free s f e) :
    ∃ a ⊆ s, a.Nonempty ∧ (a.biUnion f).card = a.card + 1 ∧ e ⊆ a.biUnion f := by
  unfold Free at hb
  push Not at hb
  obtain ⟨a, ha, hc⟩ := hb
  have hn : a.Nonempty := by
    by_contra! h0
    simp [h0, he] at hc
  have hd := h a ha hn
  have hu := card_le_card (subset_union_left (s₁ := a.biUnion f) (s₂ := e))
  have hh : a.biUnion f = a.biUnion f ∪ e :=
    eq_of_subset_of_card_le subset_union_left (by omega)
  exact ⟨a, ha, hn, by omega, hh.symm ▸ subset_union_right⟩

lemma Thin.join {s a b : Finset I} {f : I → Finset V} (h : Thin s f)
    (ha : a ⊆ s) (hb : b ⊆ s) (hne : a.Nonempty)
    (hac : (a.biUnion f).card = a.card + 1) (hbc : (b.biUnion f).card = b.card + 1)
    (ht : (a.biUnion f ∩ b.biUnion f).Nonempty) :
    ((a ∪ b).biUnion f).card = (a ∪ b).card + 1 := by
  have hl := h (a ∪ b) (union_subset ha hb) (hne.mono subset_union_left)
  have hi : (a ∩ b).card < (a.biUnion f ∩ b.biUnion f).card := by
    by_cases hm : (a ∩ b).Nonempty
    · refine (h _ (inter_subset_left.trans ha) hm).trans_le (card_le_card (subset_inter ?_ ?_))
      · exact biUnion_subset_biUnion_of_subset_left _ inter_subset_left
      · exact biUnion_subset_biUnion_of_subset_left _ inter_subset_right
    · rw [not_nonempty_iff_eq_empty.mp hm, card_empty]
      exact card_pos.mpr ht
  rw [union_biUnion] at hl ⊢
  have := card_union_add_card_inter a b
  have := card_union_add_card_inter (a.biUnion f) (b.biUnion f)
  omega


/-- To bound a collection of blocked tests, it suffices to count them
on each tight subforest. Two intersecting tight blocks coalesce. -/
lemma Thin.count {J : Type} {s : Finset I} {f : I → Finset V} (h : Thin s f)
    (tests : Finset J) (p : J → Finset V)
    (blocked : ∀ j ∈ tests, (p j).card = 2 ∧ ¬ Free s f (p j))
    (localCount : ∀ u : Finset V, u.Nonempty →
      (tests.filter fun j => p j ⊆ u).card < u.card) : tests.card ≤ s.card := by
  classical
  induction s using Finset.strongInductionOn generalizing tests with
  | _ s ih =>
    by_cases he : tests.Nonempty
    · obtain ⟨j, hj⟩ := he
      let tight (a : Finset I) := a.Nonempty ∧ (a.biUnion f).card = a.card + 1
      let blocks := s.powerset.filter tight
      have hex : blocks.Nonempty := by
        obtain ⟨a, ha, hn, hc, _⟩ := h.block (blocked j hj).1 (blocked j hj).2
        exact ⟨a, mem_filter.mpr ⟨mem_powerset.mpr ha, hn, hc⟩⟩
      obtain ⟨a, ham, hmax⟩ := exists_max_image blocks Finset.card hex
      obtain ⟨hap, han, hac⟩ := mem_filter.mp ham
      have ha := mem_powerset.mp hap
      have hdiff : s \ a ⊂ s :=
        sdiff_ssubset ha han
      let rest := tests.filter fun k => ¬p k ⊆ a.biUnion f
      have hr : rest.card ≤ (s \ a).card := by
        refine ih _ hdiff (h.mono sdiff_subset) rest ?_ ?_
        · intro k hk
          obtain ⟨hk, hout⟩ := mem_filter.mp hk
          obtain ⟨hp, hq⟩ := blocked k hk
          obtain ⟨b, hb, hn, hc, hk'⟩ := h.block hp hq
          have hdis : Disjoint a b := by
            by_contra hdis
            obtain ⟨i, hi, hib⟩ := not_disjoint_iff.mp hdis
            have hn' : (f i).Nonempty := by
              have hw := h {i} (singleton_subset_iff.mpr (ha hi)) (singleton_nonempty _)
              simp only [card_singleton, singleton_biUnion] at hw
              exact card_pos.mp (by omega)
            obtain ⟨x, hx⟩ := hn'
            have hx' : (a.biUnion f ∩ b.biUnion f).Nonempty :=
              ⟨x, mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, hi, hx⟩, mem_biUnion.mpr ⟨i, hib, hx⟩⟩⟩
            have hm := hmax (a ∪ b) (mem_filter.mpr
              ⟨mem_powerset.mpr (union_subset ha hb), han.mono subset_union_left,
              h.join ha hb han hac hc hx'⟩)
            have hs : b ⊆ a := by
              have hw : a ∪ b = a := (eq_of_subset_of_card_le subset_union_left hm).symm
              exact union_eq_left.mp hw
            exact hout (hk'.trans (biUnion_subset_biUnion_of_subset_left _ hs))
          refine ⟨hp, fun hf => ?_⟩
          have hm := hf b (subset_sdiff.mpr ⟨hb, hdis.symm⟩)
          rw [union_eq_left.mpr hk'] at hm
          omega
        · intro u hu
          exact lt_of_le_of_lt (card_le_card (filter_subset_filter _ (filter_subset _ _)))
            (localCount u hu)
      have hn : (a.biUnion f).Nonempty := card_pos.mp (by omega)
      have hq := localCount _ hn
      have hcnt := card_filter_add_card_filter_not (s := tests) (fun k => p k ⊆ a.biUnion f)
      have hdel := card_sdiff_add_card_eq_card ha
      unfold rest at hr
      omega
    · simp [not_nonempty_iff_eq_empty.mp he]

end CaterpillarPacking

end

/-! ## 2. Linear forests and edge counts -/

section

open Finset
namespace CaterpillarPacking

variable {V : Type} [DecidableEq V]
abbrev Family (V : Type) := Finset (Finset V)

def inside (F : Family V) (s : Finset V) := F.filter (· ⊆ s)
def near (F : Family V) (x : V) (s : Finset V) := s.filter fun y => ({x,y} : Finset V) ∈ F
def mass (F : Family V) (s t : Finset V) := ∑ x ∈ s, (near F x t).card
def atV (F : Family V) (x : V) := F.filter (x ∈ ·)

structure LF (F : Family V) : Prop where
  edge : ∀ e ∈ F, e.card = 2
  degree : ∀ x, (atV F x).card ≤ 2
  sparse : ∀ s : Finset V, s.Nonempty → (inside F s).card < s.card

variable {F : Family V} {x y : V} {s t u : Finset V}

lemma LF.sub {G : Family V} (h : LF F) (hG : G ⊆ F) : LF G where
  edge e he := h.edge e (hG he)
  degree x := (card_le_card (filter_subset_filter _ hG)).trans (h.degree x)
  sparse s hs := lt_of_le_of_lt (card_le_card (filter_subset_filter _ hG)) (h.sparse s hs)

lemma LF.ne (h : LF F) (he : ({x,y} : Finset V) ∈ F) : x ≠ y := by
  rintro rfl
  simpa using h.edge _ he

lemma LF.other (h : LF F) {e : Finset V} (he : e ∈ F) (hx : x ∈ e) :
    ∃ y, y ≠ x ∧ {x,y} = e := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (h.edge _ he)
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b, hab.symm, rfl⟩
  · exact ⟨a, hab, pair_comm _ _⟩

lemma near_sub (F : Family V) (x : V) (s : Finset V) : near F x s ⊆ s := filter_subset _ _

lemma LF.near_count (h : LF F) (x : V) (s : Finset V) (hx : x ∈ s) :
    (near F x s).card = (atV (inside F s) x).card := by
  refine card_bij (fun y _ => {x,y}) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hy, hm⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm, insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩⟩, by simp⟩
  · intro y hy z _ he
    have hm : y ∈ ({x,z} : Finset V) := he ▸ (show y ∈ ({x,y} : Finset V) by simp)
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left (h.ne (mem_filter.mp hy).2).symm)
  · intro e he
    obtain ⟨he, hx⟩ := mem_filter.mp he
    obtain ⟨he, hs⟩ := mem_filter.mp he
    obtain ⟨y, _, hy⟩ := h.other he hx
    subst e
    exact ⟨y, mem_filter.mpr ⟨hs (by simp), he⟩, rfl⟩

lemma LF.deg (h : LF F) (x : V) (s : Finset V) : (near F x s).card ≤ 2 := by
  have hm : near F x s ⊆ near F x (insert x s) :=
    filter_subset_filter _ (subset_insert _ _)
  refine (card_le_card hm).trans ?_
  rw [h.near_count _ _ (mem_insert_self _ _)]
  exact (h.sub (filter_subset _ _)).degree _

lemma LF.mass_self (h : LF F) (s : Finset V) : mass F s s = 2 * (inside F s).card := by
  unfold mass
  calc
    _ = ∑ x ∈ s, (atV (inside F s) x).card :=
      sum_congr rfl (fun x hx => h.near_count x s hx)
    _ = ∑ x ∈ s, ∑ e ∈ inside F s, if x ∈ e then 1 else 0 := by
      simp only [atV, card_filter]
    _ = ∑ _e ∈ inside F s, 2 := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro e he
      obtain ⟨he, hs⟩ := mem_filter.mp he
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hs, h.edge e he]
      simp
    _ = _ := by simp [mul_comm]

lemma mass_symm (F : Family V) (s t : Finset V) : mass F s t = mass F t s := by
  simp only [mass, near, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [pair_comm]

lemma LF.mass_le (h : LF F) (s t : Finset V) : mass F s t ≤ 2 * s.card := by
  unfold mass
  simpa [mul_comm] using sum_le_sum (s := s) (fun x _ => h.deg x t)

lemma mass_left (F : Family V) {s t : Finset V} (h : Disjoint s t) (u : Finset V) :
    mass F (s ∪ t) u = mass F s u + mass F t u := sum_union h

lemma mass_right (F : Family V) {s t : Finset V} (h : Disjoint s t) (u : Finset V) :
    mass F u (s ∪ t) = mass F u s + mass F u t := by
  rw [mass_symm, mass_left F h, mass_symm F s, mass_symm F t]

lemma mass_mono (F : Family V) (hs : s ⊆ t) (u : Finset V) :
    mass F s u ≤ mass F t u := sum_le_sum_of_subset hs

lemma mass_twice (h : LF F) (s t : Finset V) :
    mass F s t ≤ s.card + (s.filter fun x => (near F x t).card = 2).card := by
  have hc : s.card = ∑ _i ∈ s, (1 : ℕ) := by simp
  rw [card_filter, hc, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have := h.deg i t
  split <;> omega

lemma LF.erase (h : LF F) (s : Finset V) (x : V) :
    (inside F s).card ≤ (inside F (s.erase x)).card + 2 := by
  have hm : inside F s ⊆ inside F (s.erase x) ∪ atV F x := by
    intro e he
    obtain ⟨he, hsub⟩ := mem_filter.mp he
    by_cases hx : x ∈ e
    · exact mem_union_right _ (mem_filter.mpr ⟨he, hx⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨he, subset_erase.mpr ⟨hsub, hx⟩⟩)
  exact (card_le_card hm).trans ((card_union_le _ _).trans (Nat.add_le_add_left (h.degree x) _))

lemma inside_full [Fintype V] (F : Family V) : inside F univ = F := by simp [inside]

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {V I : Type} [DecidableEq I] [DecidableEq V]
  {F : Family V} {U P W : Finset V}

lemma LF.blocks (h : LF F) {t : Finset I} {f : I → Finset V} (ht : Thin t f)
    (huw : Disjoint U W)
    (hin : ∀ e ∈ inside F U, ¬ Free t f e)
    (hout : ∀ x ∈ W, (near F x U).card = 2 → ¬ Free t f (near F x U)) :
    (inside F U).card + (W.filter fun x => (near F x U).card = 2).card ≤ t.card := by
  let D := W.filter fun x => (near F x U).card = 2
  let T := (inside F U).disjSum D
  let g : Finset V ⊕ V → Finset V := Sum.elim id (fun x => near F x U)
  change (inside F U).card + D.card ≤ _
  rw [← card_disjSum]
  refine ht.count T g ?_ ?_
  · intro j hj
    rcases mem_disjSum.mp hj with ⟨e, he, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨h.edge e (mem_filter.mp he).1, hin e he⟩
    · obtain ⟨hx, hm⟩ := mem_filter.mp hx
      exact ⟨hm, hout x hx hm⟩
  · intro u hu
    let d := D.filter fun x => near F x U ⊆ u
    let a := u ∩ U
    have hsub : T.filter (fun e => g e ⊆ u) ⊆ (inside F a).disjSum d := by
      intro j hj
      obtain ⟨hj, hm⟩ := mem_filter.mp hj
      rcases mem_disjSum.mp hj with ⟨e, he, rfl⟩ | ⟨x, hx, rfl⟩
      · obtain ⟨hf, hs⟩ := mem_filter.mp he
        exact mem_disjSum.mpr (.inl ⟨e, mem_filter.mpr ⟨hf, subset_inter hm hs⟩, rfl⟩)
      · exact mem_disjSum.mpr (.inr ⟨x, mem_filter.mpr ⟨hx, hm⟩, rfl⟩)
    refine lt_of_le_of_lt (card_le_card hsub) ?_
    rw [card_disjSum]
    have hd : Disjoint a d :=
      Disjoint.mono inter_subset_right ((filter_subset _ _).trans (filter_subset _ _)) huw
    have hdg : mass F d a = d.card * 2 := by
      apply sum_const_nat
      intro x hx
      obtain ⟨hx, hxu⟩ := mem_filter.mp hx
      have heq : near F x a = near F x U := by
        refine Subset.antisymm (filter_subset_filter _ inter_subset_right) ?_
        intro y hy
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxu hy, (mem_filter.mp hy).1⟩, (mem_filter.mp hy).2⟩
      rw [heq]
      exact (mem_filter.mp hx).2
    by_cases hn : (a ∪ d).Nonempty
    · have hm := h.mass_self (a ∪ d)
      rw [mass_left _ hd, mass_right _ hd, mass_right _ hd, h.mass_self a, mass_symm F a d, hdg] at hm
      have hl := h.sparse _ hn
      rw [card_union_of_disjoint hd] at hl
      have : a.card ≤ u.card := card_le_card inter_subset_left
      omega
    · rw [not_nonempty_iff_eq_empty] at hn
      have hs := union_eq_empty.mp hn
      have hm : inside F ∅ = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        obtain ⟨he, hs⟩ := mem_filter.mp he
        have := h.edge _ he
        have := card_le_card hs
        simp only [card_empty] at this
        omega
      rw [hs.1, hs.2, hm, card_empty, zero_add]
      exact card_pos.mpr hu

lemma mass_sdiff (F : Family V) (h : W ⊆ P) (U : Finset V) :
    mass F (P \ W) U + mass F W U = mass F P U := by
  unfold mass
  exact sum_sdiff h

/-- The degree bounds at a maximal collection of alternative endpoints. -/
lemma LF.terminal [Fintype V] (h : LF F) {t : Finset I} {f : I → Finset V}
    (ht : Thin t f) (htwo : ∀ i ∈ t, (f i).card = 2)
    {A H : Finset V} (hp : P ∪ U = univ) (hpu : Disjoint P U)
    (ha : A ⊆ P) (hh : H ⊆ P \ A)
    (ho : t.biUnion f ⊆ U)
    (hin : ∀ e ∈ inside F U, ¬ Free t f e)
    (hout : ∀ x ∈ P \ A, (near F x U).card = 2 → ¬ Free t f (near F x U))
    (hlock : ∀ x ∈ H, near F x U ⊆ t.biUnion f) :
    2 * F.card + t.card ≤ 3 * (P.card + t.card) + A.card ∧
    4 * F.card + H.card ≤ 6 * (P.card + t.card) + 2 * A.card := by
  let Z := t.biUnion f
  let D := (P \ A).filter fun x => (near F x U).card = 2
  have hb : (inside F U).card + D.card ≤ t.card :=
    h.blocks ht (hpu.symm.mono_right sdiff_subset) hin hout
  have hz : Z.card ≤ 2 * t.card := by
    unfold Z
    refine card_biUnion_le.trans ?_
    rw [sum_const_nat htwo, mul_comm]
  have hu : inside F Z = inside F U := by
    refine Subset.antisymm (fun e he => ?_) (fun e he => ?_)
    · obtain ⟨he, hs⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨he, hs.trans ho⟩
    · obtain ⟨a, ha, _, _, hes⟩ := ht.block (h.edge e (mem_filter.mp he).1) (hin e he)
      exact mem_filter.mpr ⟨(mem_filter.mp he).1, hes.trans
        (biUnion_subset_biUnion_of_subset_left _ ha)⟩
  have hl : mass F H U + 2 * (inside F U).card ≤ 2 * Z.card := by
    have hv : mass F H U = mass F H Z := by
      refine sum_congr rfl fun x hx => congrArg card ?_
      exact Subset.antisymm (fun y hy => mem_filter.mpr ⟨hlock x hx hy, (mem_filter.mp hy).2⟩)
        (filter_subset_filter _ ho)
    have hd : Disjoint H Z := Disjoint.mono (hh.trans sdiff_subset) ho hpu
    rw [hv, ← hu, ← h.mass_self, mass_symm F H Z, ← mass_right _ hd]
    exact h.mass_le _ _
  have he : 2 * F.card ≤ 2 * P.card + mass F P U + 2 * (inside F U).card := by
    have hw := h.mass_self (P ∪ U)
    rw [mass_left _ hpu, mass_right _ hpu U, h.mass_self, mass_symm F U P, hp, inside_full] at hw
    have := h.mass_le P univ
    omega
  have hm := h.mass_le A U
  have hc := card_sdiff_add_card_eq_card ha
  have hc' := card_sdiff_add_card_eq_card hh
  have hxa := mass_sdiff F ha U
  have hxh := mass_sdiff F hh U
  have hd : mass F (P \ A) U ≤ (P \ A).card + D.card := mass_twice h _ _
  have hd' : mass F ((P \ A) \ H) U ≤ ((P \ A) \ H).card + D.card :=
    (mass_twice h _ _).trans (Nat.add_le_add_left
      (card_le_card (filter_subset_filter _ sdiff_subset)) _)
  constructor <;> omega

end CaterpillarPacking

end

/-! ## 3. Maximal configurations and exchanges -/

section

open Finset
namespace CaterpillarPacking
variable {V I : Type} [DecidableEq I] [DecidableEq V]
  {S : Finset I} {F : I → Family V} {a b : I → Finset V} {z : I}

def Matches (S : Finset I) (F : I → Family V) :=
  ∃ a : I → Finset V, (∀ i ∈ S, a i ∈ F i) ∧ (S : Set I).PairwiseDisjoint a

def flex (S : Finset I) (a : I → Finset V) := S.filter fun i => (a i).card = 1

def Choice (F : Family V) (a b : Finset V) :=
  (a.card = 2 ∧ a ∈ F ∧ b = ∅) ∨
  (a.card = 1 ∧ b.card = 2 ∧ ∀ x ∈ b, insert x a ∈ F)

structure System (S : Finset I) (F : I → Family V) (a b : I → Finset V) : Prop where
  choices : ∀ i ∈ S, Choice (F i) (a i) (b i)
  apart : (S : Set I).PairwiseDisjoint a
  split : Disjoint (S.biUnion a) (S.biUnion b)
  alt : Thin (flex S a) b

omit [DecidableEq I] in
lemma System.fixed (m : Matches S F) (h : ∀ i ∈ S, LF (F i)) :
    ∃ a b, System S F a b := by
  obtain ⟨a, ha, hd⟩ := m
  have he : flex S a = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi, hem⟩ := mem_filter.mp hi
    have := (h i hi).edge _ (ha i hi)
    omega
  refine ⟨a, fun _ => ∅, fun i hi => .inl ⟨(h i hi).edge _ (ha i hi), ha i hi, rfl⟩,
    hd, by simp [disjoint_left, mem_biUnion], ?_⟩
  rw [he]
  intro s hs hn
  exact (hn.mono hs).ne_empty rfl |>.elim

omit [DecidableEq I] in
lemma System.sub (sys : System S F a b) {T : Finset I} (ht : T ⊆ S) : System T F a b :=
  ⟨fun i hi => sys.choices i (ht hi),
   fun _ hi _ hj => sys.apart (ht hi) (ht hj),
   Disjoint.mono (biUnion_subset_biUnion_of_subset_left _ ht)
     (biUnion_subset_biUnion_of_subset_left _ ht) sys.split,
   sys.alt.mono (filter_subset_filter _ ht)⟩

omit [DecidableEq I] in
lemma System.opt (sys : System S F a b) :
    S.biUnion b = (flex S a).biUnion b := by
  refine Subset.antisymm ?_ (biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _))
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
  rcases sys.choices i hi with ⟨_, _, he⟩ | ⟨he, _⟩
  · simp [he] at hxi
  · exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi, he⟩, hxi⟩

omit [DecidableEq I] in
lemma System.opt_size (sys : System S F a b) (i : I) (hi : i ∈ flex S a) :
    (b i).card = 2 := by
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  rcases sys.choices i hi with ⟨hh, _⟩ | ⟨_, hm, _⟩
  · omega
  · exact hm

omit [DecidableEq I] in
lemma System.weight (sys : System S F a b) :
    (S.biUnion a).card + (flex S a).card = 2 * S.card := by
  rw [card_biUnion sys.apart, flex, card_filter, ← sum_add_distrib, mul_comm]
  apply sum_const_nat
  intro i hi
  rcases sys.choices i hi with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]

lemma System.outside (sys : System S F a b) {i : I} (hi : i ∈ S) :
    Disjoint (a i) ((S.erase i).biUnion a) := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx'
  obtain ⟨hne, hj⟩ := mem_erase.mp hj
  exact disjoint_left.mp (sys.apart hi hj hne.symm) hx hxj

lemma System.augment (sys : System S F a b) (hz : z ∉ S) {e : Finset V} (he : e ∈ F z)
    (hec : e.card = 2) (hd : Disjoint e (S.biUnion a)) (hf : Free (flex S a) b e) :
    Matches (insert z S) F := by
  obtain ⟨g, hg, hmem⟩ := Thin.select hf hec
  let d : I → Finset V := fun i => if i ∈ flex S a then {g i} else ∅
  have hdg (i) (hi : i ∈ S) (x) (hx : x ∈ d i) :
      i ∈ flex S a ∧ x = g i ∧ x ∈ S.biUnion b ∧ x ∉ e := by
    by_cases h : i ∈ flex S a
    · have he : x = g i := by simpa [d, h] using hx
      subst x
      exact ⟨h, rfl, mem_biUnion.mpr ⟨i, hi, (hmem i h).1⟩, (hmem i h).2⟩
    · simp [d, h] at hx
  let w := fun i => a i ∪ d i
  refine ⟨Function.update w z e, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · simpa using he
    rw [Function.update_of_ne (show i ≠ z from ne_of_mem_of_not_mem hi hz)]
    rcases sys.choices i hi with ⟨hc, hm, _⟩ | ⟨hc, _, hm⟩
    · simpa [w, d, flex, hc] using hm
    · have h : i ∈ flex S a := mem_filter.mpr ⟨hi, hc⟩
      simpa [w, d, h, union_comm] using hm _ (hmem i h).1
  · rw [coe_insert, Set.pairwiseDisjoint_insert]
    constructor
    · intro i hi j hj hne
      change i ∈ S at hi
      change j ∈ S at hj
      unfold Function.onFun
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hz),
        Function.update_of_ne (ne_of_mem_of_not_mem hj hz), disjoint_left]
      intro x hxi hxj
      rcases mem_union.mp hxi with ha | ha <;> rcases mem_union.mp hxj with hb | hb
      · exact disjoint_left.mp (sys.apart hi hj hne) ha hb
      · exact disjoint_left.mp sys.split (mem_biUnion.mpr ⟨i, hi, ha⟩) (hdg _ hj x hb).2.2.1
      · exact disjoint_left.mp sys.split (mem_biUnion.mpr ⟨j, hj, hb⟩) (hdg _ hi x ha).2.2.1
      · obtain ⟨h1, h2, _⟩ := hdg _ hi x ha
        obtain ⟨h3, h4, _⟩ := hdg _ hj x hb
        exact hne (hg h1 h3 (h2.symm.trans h4))
    · intro i hi hne
      rw [Function.update_self, Function.update_of_ne hne.symm, disjoint_left]
      intro x hx hx'
      rcases mem_union.mp hx' with ha | hb
      · exact disjoint_left.mp hd hx (mem_biUnion.mpr ⟨i, hi, ha⟩)
      · exact (hdg _ hi _ hb).2.2.2 hx

lemma System.add (sys : System S F a b) (hz : z ∉ S) {x y : Finset V}
    (hc : Choice (F z) x y) (hx : Disjoint x (S.biUnion a))
    (hb : Disjoint x (S.biUnion b)) (hy : Disjoint y (S.biUnion a))
    (hxy : Disjoint x y) (hf : x.card = 1 → Free (flex S a) b y) :
    ∃ a' b', System (insert z S) F a' b' ∧
      (flex (insert z S) a').card = (flex S a).card + if x.card = 1 then 1 else 0 := by
  let a' := Function.update a z x
  let b' := Function.update b z y
  have ha (i) (hi : i ∈ S) : a' i = a i :=
    Function.update_of_ne (ne_of_mem_of_not_mem hi hz) _ _
  have hbb (i) (hi : i ∈ S) : b' i = b i :=
    Function.update_of_ne (ne_of_mem_of_not_mem hi hz) _ _
  have hza : a' z = x := Function.update_self ..
  have hzb : b' z = y := Function.update_self ..
  have hflex : flex (insert z S) a' =
      if x.card = 1 then insert z (flex S a) else flex S a := by
    rw [flex, filter_insert, hza]
    have he : S.filter (fun i => (a' i).card = 1) = flex S a :=
      filter_congr (fun i hi => by rw [ha i hi])
    rw [he]
  have hzf : z ∉ flex S a := fun h => hz (mem_filter.mp h).1
  refine ⟨a', b', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rwa [hza, hzb]
    rw [ha i hi, hbb i hi]
    exact sys.choices i hi
  · rw [coe_insert, Set.pairwiseDisjoint_insert]
    constructor
    · intro i hi j hj hne
      unfold Function.onFun
      rw [ha i hi, ha j hj]
      exact sys.apart hi hj hne
    · intro i hi _
      rw [hza, ha i hi]
      exact hx.mono_right (subset_biUnion_of_mem a hi)
  · rw [biUnion_insert, biUnion_insert, hza, hzb, biUnion_congr rfl ha, biUnion_congr rfl hbb]
    simp only [disjoint_union_left, disjoint_union_right]
    exact ⟨⟨hxy, hy.symm⟩, hb, sys.split⟩
  · rw [hflex]
    have hm : Thin (flex S a) b' := sys.alt.congr fun i hi => (hbb _ (mem_filter.mp hi).1).symm
    split
    · rename_i h1
      apply hm.add
      intro s hs
      rw [hzb, biUnion_congr rfl (fun i hi => hbb i (mem_filter.mp (hs hi)).1)]
      exact hf h1 s hs
    · exact hm
  · rw [hflex]
    split <;> simp [hzf]

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {V I : Type} [DecidableEq I] [DecidableEq V]
  {S T : Finset I} {F : I → Family V} {a b : I → Finset V} {z i : I}

def Attain (T : Finset I) (F : I → Family V) (m : ℕ) (z : I) :=
  z ∈ T ∧ ∃ a b, System (T.erase z) F a b ∧ (flex (T.erase z) a).card = m

lemma swap_index (hz : z ∉ S) (hi : i ∈ S) :
    (insert z S).erase i = insert z (S.erase i) := by
  have hn : i ≠ z := ne_of_mem_of_not_mem hi hz
  ext j
  simp only [mem_erase, mem_insert]
  grind

lemma System.promote (sys : System S F a b) (hz : z ∉ S) (hi : i ∈ S)
    {x : V} (hx : x ∈ a i) {y : Finset V}
    (hy : Disjoint y (S.biUnion a)) (hc : y.card = 2)
    (hn : ∀ v ∈ y, ({x,v} : Finset V) ∈ F z)
    (hf : Free (flex S a) b y) :
    ∃ n, Attain (insert z S) F n i ∧
      n = (flex S a).card + if i ∈ flex S a then 0 else 1 := by
  have hx' : x ∈ S.biUnion a := mem_biUnion.mpr ⟨i, hi, hx⟩
  have hx1 : ({x} : Finset V) ⊆ a i := singleton_subset_iff.mpr hx
  have hx2 : ({x} : Finset V) ⊆ S.biUnion a := singleton_subset_iff.mpr hx'
  have hs := sys.sub (erase_subset i S)
  obtain ⟨a', b', hsys, hn'⟩ := hs.add (z := z)
    (fun h => hz (mem_erase.mp h).2) (x := {x}) (y := y)
    (.inr ⟨card_singleton _, hc, fun v hv => by rw [pair_comm]; exact hn v hv⟩)
    ((sys.outside hi).mono_left hx1)
    (Disjoint.mono hx2 (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)) sys.split)
    (hy.mono_right (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)))
    (hy.symm.mono_left hx2) (fun _ => hf.mono (filter_subset_filter _ (erase_subset _ _)))
  rw [← swap_index hz hi] at hsys hn'
  refine ⟨_, ⟨mem_insert_of_mem hi, a', b', hsys, rfl⟩, ?_⟩
  have hem : flex (S.erase i) a = (flex S a).erase i := by simp [flex, filter_erase]
  rw [hn']
  simp only [hem, card_singleton, ↓reduceIte]
  split
  · rename_i hm
    simp [card_erase_add_one hm]
  · rename_i hm
    simp [hm]

lemma System.shift (sys : System S F a b) (hz : z ∉ S) (hi : i ∈ S)
    (hn : i ∉ flex S a) {x y : V} (hx : x ∈ a i)
    (hy : y ∉ S.biUnion a) (hfree : y ∉ S.biUnion b)
    (he : ({x,y} : Finset V) ∈ F z) (h : LF (F z)) :
    Attain (insert z S) F (flex S a).card i := by
  have hma : x ∈ S.biUnion a := mem_biUnion.mpr ⟨i, hi, hx⟩
  have hmb := disjoint_left.mp sys.split hma
  have hu : Disjoint ({x,y} : Finset V) ((S.erase i).biUnion a) := by
    rw [disjoint_insert_left, disjoint_singleton_left]
    exact ⟨disjoint_left.mp (sys.outside hi) hx, fun h' =>
      hy (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _) h')⟩
  have hv : Disjoint ({x,y} : Finset V) ((S.erase i).biUnion b) := by
    refine Disjoint.mono_right (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)) ?_
    rw [disjoint_insert_left, disjoint_singleton_left]
    exact ⟨hmb, hfree⟩
  obtain ⟨a', b', hsys, hs⟩ := (sys.sub (erase_subset i S)).add (z := z)
    (fun h => hz (mem_erase.mp h).2) (x := {x,y}) (y := ∅)
    (.inl ⟨h.edge _ he, he, rfl⟩) hu hv (by simp) (by simp)
    (fun ht => by have := h.edge _ he; omega)
  rw [← swap_index hz hi] at hsys hs
  refine ⟨mem_insert_of_mem hi, a', b', hsys, ?_⟩
  have hem : flex (S.erase i) a = (flex S a).erase i := by simp [flex, filter_erase]
  rw [hs, hem, erase_eq_of_notMem hn, h.edge _ he]
  simp

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {V I : Type} [DecidableEq I] [DecidableEq V] [Fintype V]
  {S Q : Finset I} {F : I → Family V} {a b : I → Finset V} {z i : I}

lemma System.ceiling (sys : System S F a b) (hz : z ∉ S)
    (hQ : Q ⊆ insert z S) (hzq : z ∈ Q)
    (highest : ∀ n i, Attain (insert z S) F n i → n ≤ (flex S a).card)
    (inQ : ∀ i, Attain (insert z S) F (flex S a).card i → i ∈ Q)
    (hno : ¬ Matches (insert z S) F) (h : LF (F z)) :
    (F z).card ≤ 3 * S.card ∧ 4 * (F z).card + S.card + 2 ≤ 12 * S.card + 2 * Q.card := by
  let P := S.biUnion a
  let U := Pᶜ
  let T := flex S a
  let A := (T ∩ Q).biUnion a
  let B := S \ (T ∪ Q)
  let H := B.biUnion a
  have hts : T ⊆ S := filter_subset _ _
  have hbs : B ⊆ S := sdiff_subset
  have has : T ∩ Q ⊆ S := inter_subset_left.trans hts
  have ha : A ⊆ P := biUnion_subset_biUnion_of_subset_left _ has
  have hpu : Disjoint P U := disjoint_compl_right
  have hh : H ⊆ P \ A := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i, hbs hi, hxi⟩, ?_⟩
    intro hx
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
    have hne : i ≠ j := by
      rintro rfl
      exact (mem_sdiff.mp hi).2 (mem_union_left _ (mem_inter.mp hj).1)
    exact disjoint_left.mp (sys.apart (hbs hi) (has hj) hne) hxi hxj
  have ho : T.biUnion b ⊆ U := by
    change (flex S a).biUnion b ⊆ _
    rw [← sys.opt]
    exact fun x hx => mem_compl.mpr (disjoint_right.mp sys.split hx)
  have hin : ∀ e ∈ inside (F z) U, ¬ Free T b e := by
    intro e he hf
    obtain ⟨he, hs⟩ := mem_filter.mp he
    exact hno (sys.augment hz he (h.edge _ he) (hpu.symm.mono_left hs) hf)
  have hout : ∀ x ∈ P \ A, (near (F z) x U).card = 2 → ¬ Free T b (near (F z) x U) := by
    intro x hx hc hf
    obtain ⟨hx, hxA⟩ := mem_sdiff.mp hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    obtain ⟨n, hn, he⟩ := sys.promote hz hi hxi (hpu.symm.mono_left (near_sub _ _ _))
      hc (fun v hv => (mem_filter.mp hv).2) hf
    by_cases ht : i ∈ flex S a
    · rw [if_pos ht, add_zero] at he
      subst n
      exact hxA (mem_biUnion.mpr ⟨i, mem_inter.mpr ⟨ht, inQ _ hn⟩, hxi⟩)
    · rw [if_neg ht] at he
      exact (Nat.not_succ_le_self _) (he ▸ highest _ _ hn)
  have hl : ∀ x ∈ H, near (F z) x U ⊆ T.biUnion b := by
    intro x hx y hy
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    have ht : i ∉ T := fun h => (mem_sdiff.mp hi).2 (mem_union_left _ h)
    by_contra hb
    have hnf : y ∉ S.biUnion b := by rwa [sys.opt]
    have hw := sys.shift hz (hbs hi) ht hxi (mem_compl.mp hy) hnf he h
    exact (mem_sdiff.mp hi).2 (mem_union_right _ (inQ _ hw))
  obtain ⟨h1, h2⟩ := h.terminal sys.alt sys.opt_size (union_compl P) hpu ha hh ho hin hout hl
  have hA : A.card = (T ∩ Q).card := by
    unfold A
    have hap : (↑(T ∩ Q) : Set I).PairwiseDisjoint a :=
      fun _ hi _ hj => sys.apart (has hi) (has hj)
    rw [card_biUnion hap, sum_const_nat (m := 1), mul_one]
    exact fun i hi => (mem_filter.mp (mem_inter.mp hi).1).2
  have hH : H.card = B.card * 2 := by
    have hbp : (B : Set I).PairwiseDisjoint a :=
      fun _ hi _ hj => sys.apart (hbs hi) (hbs hj)
    unfold H
    rw [card_biUnion hbp]
    apply sum_const_nat
    intro i hi
    rcases sys.choices i (hbs hi) with ⟨hc, _⟩ | ⟨hc, _⟩
    · exact hc
    · exact ((mem_sdiff.mp hi).2 (mem_union_left _ (mem_filter.mpr ⟨hbs hi, hc⟩))).elim
  have hsum : B.card + T.card + Q.card = S.card + 1 + (T ∩ Q).card := by
    have hsub : T ∪ Q ⊆ insert z S := union_subset (hts.trans (subset_insert _ _)) hQ
    have hw := card_sdiff_add_card_eq_card hsub
    have he : insert z S \ (T ∪ Q) = B := by
      ext x
      simp only [B, mem_sdiff, mem_insert, mem_union]
      grind
    rw [he, card_insert_of_notMem hz] at hw
    have := card_union_add_card_inter T Q
    omega
  have hwt : P.card + T.card = 2 * S.card := sys.weight
  have hqt : (T ∩ Q).card < Q.card := by
    apply card_lt_card
    exact ⟨inter_subset_right, fun h' => hz (hts (mem_inter.mp (h' hzq)).1)⟩
  have hta : (T ∩ Q).card ≤ T.card := card_le_card inter_subset_left
  change 2 * (F z).card + T.card ≤ 3 * (P.card + T.card) + A.card at h1
  change 4 * (F z).card + H.card ≤ 6 * (P.card + T.card) + 2 * A.card at h2
  constructor <;> omega

end CaterpillarPacking

end

/-! ## 4. The weighted rainbow matching theorem -/

section

open Finset
namespace CaterpillarPacking
variable {V I : Type} [DecidableEq I] [DecidableEq V] [Fintype V]
  {S : Finset I} {F : I → Family V}

lemma obstruction (h : ∀ i ∈ S, LF (F i)) (hno : ¬ Matches S F) :
    ∃ Q ⊆ S, Q.Nonempty ∧ ∀ i ∈ Q,
      (F i).card + 3 ≤ 3 * S.card ∧ 4 * (F i).card + 13 ≤ 11 * S.card + 2 * Q.card := by
  classical
  let bad := S.powerset.filter (fun t => ¬ Matches t F)
  have hb : bad.Nonempty := ⟨S, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hno⟩⟩
  obtain ⟨T, ht, hmin⟩ := exists_min_image bad Finset.card hb
  obtain ⟨ht, hn⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp ht
  have hT : T.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hn
    exact hn ⟨fun _ => ∅, by simp, by simp⟩
  obtain ⟨z, hz⟩ := hT
  have hm : Matches (T.erase z) F := by
    by_contra hw
    exact (not_le.mpr (card_erase_lt_of_mem hz))
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs), hw⟩))
  obtain ⟨a, b, sys⟩ := System.fixed hm (fun i hi => h i (hs (mem_erase.mp hi).2))
  let levels := (range (T.card+1)).filter fun n => ∃ i, Attain T F n i
  have mem (n i) (ha : Attain T F n i) : n ∈ levels := by
    obtain ⟨hi, a, b, hsys, rfl⟩ := ha
    refine mem_filter.mpr ⟨mem_range.mpr ?_, i, hi, a, b, hsys, rfl⟩
    exact Nat.lt_succ_of_le ((card_filter_le _ _).trans (card_le_card (erase_subset _ _)))
  have hl : levels.Nonempty := ⟨_, mem _ z ⟨hz, a, b, sys, rfl⟩⟩
  let m := levels.max' hl
  let Q := T.filter (Attain T F m)
  have hq : Q.Nonempty := by
    obtain ⟨i, hi⟩ := (mem_filter.mp (levels.max'_mem hl)).2
    exact ⟨i, mem_filter.mpr ⟨hi.1, hi⟩⟩
  have hqt : Q ⊆ T := filter_subset _ _
  have hqs := hqt.trans hs
  refine ⟨Q, hqs, hq, ?_⟩
  intro i hi
  obtain ⟨hiT, hadi⟩ := mem_filter.mp hi
  obtain ⟨_, c, d, hsys, hcd⟩ := hadi
  have hq' : Q ⊆ insert i (T.erase i) := by rwa [insert_erase hiT]
  have hno' : ¬ Matches (insert i (T.erase i)) F := by rwa [insert_erase hiT]
  have hh := hsys.ceiling (notMem_erase _ _) hq' hi (by
    rw [insert_erase hiT, hcd]
    exact fun n j ha => le_max' levels n (mem n j ha)) (by
    rw [insert_erase hiT, hcd]
    exact fun j ha => mem_filter.mpr ⟨ha.1, ha⟩) hno' (h i (hs hiT))
  have := card_erase_add_one hiT
  have := card_le_card hs
  omega

lemma Matches.cons {i : I} (hi : i ∈ S) {e : Finset V} (he : e ∈ F i)
    (h : Matches (S.erase i) (fun j => inside (F j) eᶜ)) : Matches S F := by
  obtain ⟨a, ha, hd⟩ := h
  refine ⟨Function.update a i e, ?_, ?_⟩
  · intro j hj
    by_cases hij : j = i
    · simpa [hij] using he
    rw [Function.update_of_ne hij]
    exact (mem_filter.mp (ha j (mem_erase.mpr ⟨hij, hj⟩))).1
  · have heq : (S : Set I) = insert i (↑(S.erase i) : Set I) := by
      rw [← coe_insert, insert_erase hi]
    rw [heq, Set.pairwiseDisjoint_insert]
    constructor
    · intro j hj k hk hne
      unfold Function.onFun
      rw [Function.update_of_ne (mem_erase.mp hj).1,
        Function.update_of_ne (mem_erase.mp hk).1]
      exact hd hj hk hne
    · intro j hj hne
      rw [Function.update_self, Function.update_of_ne hne.symm]
      exact disjoint_right.mpr (fun _ hx => mem_compl.mp ((mem_filter.mp (ha j hj)).2 hx))

omit [DecidableEq I] in
lemma LF.drop (h : LF (F i)) {e : Finset V} (he : e.card = 2) :
    (F i).card ≤ (inside (F i) eᶜ).card + 4 := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp he
  have hu := h.erase univ x
  rw [inside_full] at hu
  have hv := h.erase (univ.erase x) y
  rw [show ({x,y} : Finset V)ᶜ = (univ.erase x).erase y by
    ext z; simp; tauto]
  omega

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking

/-- Arithmetic of the three possible closing ranges. -/
def RangeOk (m s a : ℕ) :=
  a ≤ s ∧ (a = 3 ∨ a = 2 ∧ m ≤ 9 ∨ a = 1 ∧ m ≤ 4)

def Budget (m s a d z : ℕ) :=
  8*z + 8 + 2*d*(m+5+4*s) + 3*d ≤ 8*(m+s) + 4*d*a + 3*d*d

lemma budget_step {m s a d z w : ℕ}
    (h : Budget m s a d (z+w))
    (hw : m+5+4*s ≤ 4*w+3*d+2*a) : Budget m s a (d+1) z := by
  unfold Budget at *
  nlinarith only [h, hw]

lemma envelope {q k z m s d : ℕ} (hq : k ≤ q) (hs : k+d ≤ s+1)
    (h1 : q*(s+1) ≤ z+q*d)
    (h2 : q*(m+5+4*s) ≤ 4*z + q*(5*d+2*q)) :
    k*(m+5+4*s) ≤ 4*z + k*(5*d+2*k) := by
  by_cases h : d + 2*q ≤ m+1
  · nlinarith only [h2, Nat.mul_le_mul_left q h, Nat.mul_le_mul_left k h,
      show 0 ≤ ((q:ℤ)-k)*((m:ℤ)+1-d-2*q + 4*((s:ℤ)+1-d)-2*k) from
        mul_nonneg (by omega) (by omega)]
  · nlinarith only [h1, Nat.mul_le_mul_left k (le_of_not_ge h),
      show 0 ≤ ((q:ℤ)-k)*(4*((s:ℤ)+1-d)-2*k) from mul_nonneg (by omega) (by omega)]

lemma budget_bound {m s a d z q : ℕ} (ha : RangeOk m s a) (hd : d ≤ a)
    (hz : Budget m s a d z) (h1 : q*(s+1) ≤ z+q*d)
    (h2 : q*(m+5+4*s) ≤ 4*z + q*(5*d+2*q)) :
    q+d ≤ a := by
  by_contra! h
  let k := a+1-d
  have hw := envelope (k := k) (by unfold k; omega) (by unfold k; have := ha.1; omega) h1 h2
  unfold Budget at hz
  unfold k at hw
  rcases ha with ⟨hs, h | ⟨h, hm⟩ | ⟨h, hm⟩⟩ <;> subst a <;>
    interval_cases d <;> norm_num at hw hz <;> omega

lemma budget_pos {m s a d z v : ℕ} (ha : RangeOk m s a) (hd : d < a)
    (hz : Budget m s a d z) (hm : d < m) (hv : v ≤ z) :
    v + 2 + 4*d < 3*m + s := by
  unfold Budget at hz
  rcases ha with ⟨hs, h | ⟨h, hb⟩ | ⟨h, hb⟩⟩ <;> subst a <;>
    interval_cases d <;> norm_num at hz <;> omega

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {V I : Type} [DecidableEq I] [DecidableEq V] [Fintype V]
  {S Q : Finset I} {F : I → Family V} {o : I → ℕ}

omit [DecidableEq I] in
lemma sum_credits (o : I → ℕ) (hs : Q ⊆ S)
    {m s d : ℕ} (ht : ∀ i ∈ Q, s+1 ≤ o i + d ∧
      m+5+4*s ≤ 4*o i + 5*d + 2*Q.card) :
    Q.card*(s+1) ≤ (∑ i ∈ S, o i) + Q.card*d ∧
    Q.card*(m+5+4*s) ≤ 4*(∑ i ∈ S, o i) + Q.card*(5*d+2*Q.card) := by
  have ha := sum_le_sum (s := Q) (fun i hi => (ht i hi).1)
  have hb := sum_le_sum (s := Q) (fun i hi => (ht i hi).2)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at ha hb
  have hl := sum_le_sum_of_subset (f := o) hs
  constructor <;> nlinarith only [ha, hb, hl]

lemma rainbow_aux {m s a d : ℕ} (ha : RangeOk m s a) (hd : d ≤ a)
    (hm : S.card + d = m) (h : ∀ i ∈ S, LF (F i))
    (hz : Budget m s a d (∑ i ∈ S, o i))
    (hlen : ∀ i ∈ S, 3*m+s ≤ (F i).card + o i + 2 + 4*d) :
    Matches S F := by
  induction S using Finset.strongInductionOn generalizing F d with
  | _ S ih =>
    by_contra hn
    obtain ⟨Q, hq, hne, hw⟩ := obstruction h hn
    have hu : ∀ i ∈ Q, s+1 ≤ o i+d ∧ m+5+4*s ≤ 4*o i + 5*d + 2*Q.card := by
      intro i hi
      have := hlen i (hq hi)
      have := hw i hi
      omega
    obtain ⟨h1, h2⟩ := sum_credits o hq hu
    have hb := budget_bound ha hd hz h1 h2
    have hp := card_pos.mpr hne
    obtain ⟨i, hi⟩ := hne
    have his := hq hi
    have hlen' := hlen i his
    have hwi := (hu i hi).2
    have hsi : o i ≤ ∑ j ∈ S, o j := single_le_sum (fun _ _ => Nat.zero_le _) his
    have hs := card_pos.mpr (show S.Nonempty from ⟨i, his⟩)
    have hv := budget_pos ha (by omega) hz (by omega) hsi
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < (F i).card by omega)
    have hec := (h i his).edge e he
    have hm' := card_erase_add_one his
    apply hn
    refine Matches.cons his he (ih (S.erase i) (erase_ssubset his) (d := d+1)
      (by omega) (by omega) ?_ ?_ ?_)
    · exact fun j hj => (h j (mem_erase.mp hj).2).sub (filter_subset _ _)
    · rw [← sum_erase_add _ _ his] at hz
      exact budget_step hz (by omega)
    · intro j hj
      have := hlen j (mem_erase.mp hj).2
      have := (h j (mem_erase.mp hj).2).drop hec
      omega

theorem rainbow {s a : ℕ} (ha : RangeOk S.card s a) (h : ∀ i ∈ S, LF (F i))
    (hz : (∑ i ∈ S, o i) + 1 ≤ S.card + s)
    (hlen : ∀ i ∈ S, 3*S.card+s ≤ (F i).card + o i + 2) :
    Matches S F := by
  apply rainbow_aux ha (Nat.zero_le _) (Nat.add_zero _) h (o := o)
  · unfold Budget
    simp
    omega
  · simpa using hlen

end CaterpillarPacking

end

/-! ## 5. Paths and subdivision -/

section

open Finset
namespace CaterpillarPacking
variable {V : Type} [DecidableEq V] {B E D : Finset V} {F : Family V}

/-- The backbone includes the two designated end leaves. -/
structure Line (B E : Finset V) (F : Family V) : Prop where
  ends : E.card = 2
  sub : E ⊆ B
  pair : ∀ e ∈ F, e.card = 2
  supp : ∀ e ∈ F, e ⊆ B
  deg : ∀ x ∈ B, (atV F x).card + (if x ∈ E then 1 else 0) = 2
  conn : ∀ P : V → Prop, (∀ x y, ({x,y} : Finset V) ∈ F → P x → P y) →
    ∀ x ∈ B, P x → ∀ y ∈ B, P y

lemma inc_sum (H : ∀ e ∈ F, e.card = 2) (hs : ∀ e ∈ F, e ⊆ B) :
    ∑ x ∈ B, (atV F x).card = 2 * F.card := by
  simp only [atV, card_filter]
  rw [sum_comm, mul_comm, sum_const_nat]
  intro e he
  rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (hs _ he), H _ he]
  simp

lemma at_empty (hs : ∀ e ∈ F, e ⊆ B) {x : V} (hx : x ∉ B) :
    atV F x = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨he, hm⟩ := mem_filter.mp he
  exact hx (hs _ he hm)

lemma Line.deg_le (h : Line B E F) (x : V) : (atV F x).card ≤ 2 := by
  by_cases hx : x ∈ B
  · have := h.deg x hx
    omega
  · simp [at_empty h.supp hx]

lemma Line.size (h : Line B E F) : F.card + 1 = B.card := by
  have hw := sum_const_nat (s := B) (m := 2) (h.deg)
  rw [sum_add_distrib, inc_sum h.pair h.supp, sum_boole, filter_mem_eq_inter,
    inter_eq_right.mpr h.sub, h.ends] at hw
  simp only [Nat.cast_ofNat] at hw
  omega

lemma Line.forest (h : Line B E F) : LF F := by
  refine ⟨h.pair, h.deg_le, ?_⟩
  intro s hs
  by_contra! hh
  have hw := inc_sum (F := inside F s) (B := s) (fun e he => h.pair _ (mem_filter.mp he).1)
    (fun _ he => (mem_filter.mp he).2)
  have hle (x : V) : atV (inside F s) x ⊆ atV F x := filter_subset_filter _ (filter_subset _ _)
  have ha (x : V) (hx : x ∈ s) : (atV (inside F s) x).card = 2 := by
    by_contra hn
    have hx' := (card_le_card (hle x)).trans (h.deg_le x)
    have hb := sum_lt_sum (s := s) (f := fun y => (atV (inside F s) y).card)
      (g := fun _ => 2) (fun y _ => (card_le_card (hle y)).trans (h.deg_le y))
      ⟨x, hx, by omega⟩
    rw [hw, sum_const, smul_eq_mul] at hb
    omega
  have hf (x : V) (hx : x ∈ s) : atV (inside F s) x = atV F x :=
    eq_of_subset_of_card_le (hle x) (by rw [ha _ hx]; exact h.deg_le _)
  obtain ⟨x, hx⟩ := hs
  have hm : x ∈ B := by
    by_contra hn
    have hw' := ha x hx
    rw [hf x hx, at_empty h.supp hn] at hw'
    simp at hw'
  have hb : B ⊆ s := by
    refine h.conn (· ∈ s) ?_ x hm hx
    intro u v he hu
    have hq : ({u,v} : Finset V) ∈ atV F u := mem_filter.mpr ⟨he, by simp⟩
    rw [← hf _ hu] at hq
    exact (mem_filter.mp (mem_filter.mp hq).1).2 (by simp)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < E.card by rw [h.ends]; decide)
  have hv := h.deg y (h.sub hy)
  rw [if_pos hy, ← hf y (hb (h.sub hy)), ha y (hb (h.sub hy))] at hv
  omega

lemma Line.mem_ends (h : Line B E F) {x : V} (hx : x ∈ B) (hc : (atV F x).card = 1) :
    x ∈ E := by
  have hw := h.deg x hx
  by_contra hn
  rw [if_neg hn] at hw
  omega

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {V : Type} [DecidableEq V]
  {B E e : Finset V} {F : Family V} {x v : V}

def arms (v : V) (e : Finset V) : Family V := e.image (fun y => {v,y})

def cutIn (F : Family V) (e : Finset V) (v : V) : Family V := F.erase e ∪ arms v e

lemma arm {y : V} (hy : y ∈ e) : ({v,y} : Finset V) ∈ arms v e :=
  mem_image.mpr ⟨y,hy,rfl⟩

lemma arm_in (F : Family V) {y : V} (hy : y ∈ e) : ({v,y} : Finset V) ∈ cutIn F e v :=
  mem_union_right _ (arm hy)

lemma cut_old (v : V) {g : Finset V} (hg : g ∈ F) (hne : g ≠ e) :
    g ∈ cutIn F e v := mem_union_left _ (mem_erase.mpr ⟨hne,hg⟩)

lemma cut_mem {g : Finset V} (hg : g ∈ cutIn F e v) :
    (g ≠ e ∧ g ∈ F) ∨ ∃ x ∈ e, ({v,x} : Finset V) = g := by
  simpa only [cutIn, arms, mem_union, mem_erase, mem_image] using hg

lemma cut_supp (hs : ∀ g ∈ F, g ⊆ B) (he : e ⊆ B) (v : V) :
    ∀ g ∈ cutIn F e v, g ⊆ insert v B := by
  intro g hg
  rcases cut_mem hg with ⟨_, hg⟩ | ⟨x, hx, rfl⟩
  · exact (hs _ hg).trans (subset_insert _ _)
  · exact insert_subset_insert v (singleton_subset_iff.mpr (he hx))

lemma cut_pair (hp : ∀ g ∈ F, g.card = 2) (hv : v ∉ e) :
    ∀ g ∈ cutIn F e v, g.card = 2 := by
  intro g hg
  rcases cut_mem hg with ⟨_, hg⟩ | ⟨x, hx, rfl⟩
  · exact hp _ hg
  · exact card_pair (ne_of_mem_of_not_mem hx hv).symm

lemma cut_new (hs : ∀ g ∈ F, g ⊆ B) (e : Finset V) (hv : v ∉ B) :
    (atV (cutIn F e v) v).card = e.card := by
  have heq : atV (cutIn F e v) v = arms v e := by
    ext g
    constructor
    · intro hg
      obtain ⟨hg, hm⟩ := mem_filter.mp hg
      rcases mem_union.mp hg with ho | ho
      · exact (hv (hs _ (mem_erase.mp ho).2 hm)).elim
      · exact ho
    · intro hg
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
      exact mem_filter.mpr ⟨arm_in _ hx, by simp⟩
  rw [heq, arms, card_image_of_injective]
  intro x y he
  change ({v,x} : Finset V) = {v,y} at he
  have hx : x ∈ ({v,y} : Finset V) := he ▸ (show x ∈ ({v,x} : Finset V) by simp)
  have hy : y ∈ ({v,x} : Finset V) := he.symm ▸ (show y ∈ ({v,y} : Finset V) by simp)
  simp only [mem_insert, mem_singleton] at hx hy
  grind

lemma cut_degree (hs : ∀ g ∈ F, g ⊆ B) (hv : v ∉ B) (he : e ∈ F) (hx : x ≠ v) :
    (atV (cutIn F e v) x).card = (atV F x).card := by
  have ha : atV (arms v e) x = if x ∈ e then {{v,x}} else ∅ := by
    ext g
    constructor
    · intro hg
      obtain ⟨hm, hg⟩ := mem_filter.mp hg
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hm
      have hxy := mem_singleton.mp ((mem_insert.mp hg).resolve_left hx)
      subst y
      simp [hy]
    · split
      · rename_i hm
        intro hg
        rw [mem_singleton.mp hg]
        exact mem_filter.mpr ⟨arm hm, by simp⟩
      · simp
  have hd : Disjoint (atV (F.erase e) x) (atV (arms v e) x) := by
    rw [disjoint_left]
    intro g hg hg'
    obtain ⟨y, _, rfl⟩ := mem_image.mp (mem_filter.mp hg').1
    exact hv (hs _ (mem_erase.mp (mem_filter.mp hg).1).2 (by simp))
  have hw : atV (cutIn F e v) x = atV (F.erase e) x ∪ atV (arms v e) x := filter_union ..
  rw [hw, card_union_of_disjoint hd, ha, show atV (F.erase e) x =
    (atV F x).erase e by simp [atV,filter_erase]]
  split
  · rename_i h
    rw [card_singleton]
    exact card_erase_add_one (mem_filter.mpr ⟨he,h⟩)
  · rename_i h
    rw [erase_eq_of_notMem (show e ∉ atV F x from fun hg => h (mem_filter.mp hg).2)]
    simp

lemma Line.insert_vertex (h : Line B E F) (hv : v ∉ B) (he : e ∈ F) :
    Line (insert v B) E (cutIn F e v) := by
  have hve : v ∉ e := fun hh => hv (h.supp _ he hh)
  refine ⟨h.ends, h.sub.trans (subset_insert _ _), cut_pair h.pair hve,
    cut_supp h.supp (h.supp _ he) v, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · rw [cut_new h.supp _ hv, h.pair _ he, if_neg (fun h' => hv (h.sub h'))]
    · rw [cut_degree h.supp hv he (ne_of_mem_of_not_mem hx hv)]
      exact h.deg _ hx
  · intro P hp
    have hc : ∀ x y, ({x,y} : Finset V) ∈ F → P x → P y := by
      intro x y hm hx
      by_cases hh : ({x,y} : Finset V) = e
      · subst e
        exact hp v y (arm_in _ (by simp)) (hp x v (by rw [pair_comm x v]; exact arm_in _ (mem_insert_self _ _)) hx)
      exact hp x y (cut_old _ hm hh) hx
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < e.card by rw [h.pair _ he]; decide)
    have hab := h.supp _ he ha
    intro x hx hpx y hy
    have hpa : P a := by
      rcases mem_insert.mp hx with rfl | hx
      · exact hp _ _ (arm_in _ ha) hpx
      exact h.conn P hc _ hx hpx _ hab
    rcases mem_insert.mp hy with rfl | hy
    · exact hp _ _ (by rw [pair_comm]; exact arm_in _ ha) hpa
    exact h.conn P hc _ hab hpa _ hy

end CaterpillarPacking

end

/-! ## 6. Insertion and the reserved pendant edges -/

section

open Finset
namespace CaterpillarPacking
variable {V I : Type} [DecidableEq I] [DecidableEq V]

/-- Endpoints are the two distinguished leaves of each row. Other leaves
are indexed by their omitted row. A leaf attaches to its given parent. -/
structure Plan (I V : Type) [DecidableEq I] [DecidableEq V] where
  anchor : Finset V
  ends : I → Finset V
  omitRow : V → Option I
  parent : V → V
  endSize : ∀ i, (ends i).card = 2
  endSub : ∀ i, ends i ⊆ anchor
  endApart : (Set.univ : Set I).PairwiseDisjoint ends
  exactA : ∀ x ∈ anchor, ∃ i, x ∈ ends i
  anchorNone : ∀ x ∈ anchor, omitRow x = none
  notLeaf : ∀ x i, omitRow x = some i →
    parent x ∉ ends i ∧ omitRow (parent x) ≠ some i
  order : V → ℕ
  lt : ∀ x i, omitRow x = some i → parent x ∈ anchor ∨ order (parent x) < order x

variable (D : Plan I V) (S : Finset V)
def Plan.live (x : V) := D.omitRow x = none ∨ D.parent x ∈ S
def Plan.body (i : I) := S.filter fun x => D.omitRow x ≠ some i
def Plan.gone (i : I) := S.filter fun x => D.omitRow x = some i
def Plan.rows (x : V) [Fintype I] := univ.filter fun i => D.omitRow x ≠ some i
def Plan.safe (x : V) [Fintype V] := univ.filter fun y => D.omitRow x = none ∨ y ≠ D.parent x
def Plan.request (P : I → Family V) (x : V) [Fintype V] (i : I) :=
  inside (P i) (D.safe x)

structure Stage (D : Plan I V) (S : Finset V) (P : I → Family V) : Prop where
  base : D.anchor ⊆ S
  closed : ∀ x ∈ S, D.live S x
  path : ∀ i, Line (D.body S i) (D.ends i) (P i)
  apart : (Set.univ : Set I).PairwiseDisjoint P
  avoids : ∀ i x, D.omitRow x ≠ none → ({x,D.parent x} : Finset V) ∉ P i

variable {D S} {P : I → Family V} {i : I} {x : V}

lemma Stage.init (h : ∀ i, Line D.anchor (D.ends i) (P i))
    (hd : (Set.univ : Set I).PairwiseDisjoint P) :
    Stage D D.anchor P := by
  refine ⟨Subset.rfl, fun x hx => .inl (D.anchorNone x hx), ?_, hd, ?_⟩
  · intro i
    rw [show D.body D.anchor i = D.anchor from filter_true_of_mem (fun x hx => by simp [D.anchorNone x hx])]
    exact h i
  · intro i x hx he
    exact hx (D.anchorNone x ((h i).supp _ he (by simp)))

lemma Stage.supp (h : Stage D S P) (i : I) {e : Finset V} (he : e ∈ P i) : e ⊆ S :=
  ((h.path i).supp _ he).trans (filter_subset _ _)

lemma Stage.parent_ne (_h : Stage D S P) (_hx : x ∉ S) (hi : D.omitRow x = some i) :
    D.parent x ≠ x := by
  intro he
  exact (D.notLeaf x i hi).2 (by rwa [he])

lemma Stage.step_possible [Fintype V] (h : Stage D S P) (hs : S ≠ univ) :
    ∃ x, x ∉ S ∧ D.live S x := by
  classical
  have hn : (univ \ S).Nonempty := by
    by_contra he
    exact hs (Subset.antisymm (subset_univ _) (sdiff_eq_empty_iff_subset.mp
      (not_nonempty_iff_eq_empty.mp he)))
  obtain ⟨x, hx, hmin⟩ := exists_min_image (univ \ S) D.order hn
  refine ⟨x, (mem_sdiff.mp hx).2, ?_⟩
  cases hm : D.omitRow x with
  | none => exact .inl hm
  | some i =>
    right
    by_contra hp
    exact (not_le.mpr ((D.lt x i hm).resolve_left (fun ha => hp (h.base ha))))
      (hmin _ (mem_sdiff.mpr ⟨mem_univ _, hp⟩))

def advance (D : Plan I V) (P : I → Family V) (x : V) (M : I → Finset V) (i : I) :=
  if D.omitRow x = some i then P i else cutIn (P i) (M i) x

lemma advance_keep {M : I → Finset V} {e : Finset V}
    (he : e ∈ P i) (hm : D.omitRow x ≠ some i → e ≠ M i) :
    e ∈ advance D P x M i := by
  unfold advance
  split
  · exact he
  · exact cut_old _ he (hm ‹_›)

lemma advance_arm {M : I → Finset V} (hi : D.omitRow x ≠ some i) {y : V} (hy : y ∈ M i) :
    ({x,y} : Finset V) ∈ advance D P x M i := by
  rw [advance, if_neg hi]
  exact arm_in _ hy

lemma advance_mem {M : I → Finset V} {e : Finset V} (he : e ∈ advance D P x M i) :
    e ∈ P i ∨ (D.omitRow x ≠ some i ∧ ∃ y ∈ M i, ({x,y} : Finset V) = e) := by
  unfold advance at he
  split at he
  · exact .inl he
  rcases cut_mem he with ⟨_,he⟩ | h
  · exact .inl he
  · exact .inr ⟨‹_›, h⟩

structure Move (D : Plan I V) (P : I → Family V) (x : V) (M : I → Finset V) : Prop where
  good : ∀ i, D.omitRow x ≠ some i → M i ∈ P i
  spare : ∀ i, D.omitRow x ≠ some i → D.omitRow x ≠ none → D.parent x ∉ M i
  disj : ∀ i j, D.omitRow x ≠ some i → D.omitRow x ≠ some j → i ≠ j → Disjoint (M i) (M j)

lemma Stage.add (h : Stage D S P) (hx : x ∉ S) (hl : D.live S x)
    {M : I → Finset V} (hm : Move D P x M) :
    Stage D (insert x S) (advance D P x M) := by
  have hn (i : I) (hi : D.omitRow x ≠ some i) : M i ⊆ S := h.supp i (hm.good i hi)
  refine ⟨h.base.trans (subset_insert _ _), ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hw : D.live S y := (mem_insert.mp hy).elim (fun he => he.symm ▸ hl) (h.closed y)
    exact hw.imp_right (mem_insert_of_mem)
  · intro i
    have hxn : x ∉ D.body S i := fun hh => hx (mem_filter.mp hh).1
    by_cases hi : D.omitRow x = some i
    · simpa [Plan.body, advance, hi, filter_insert] using h.path i
    · simpa [Plan.body, advance, hi, filter_insert] using
        (h.path i).insert_vertex hxn (hm.good i hi)
  · intro i _ j _ hij
    change Disjoint _ _
    rw [disjoint_left]
    intro e hei hej
    rcases advance_mem hei with ho | ⟨hi,y,hy,rfl⟩
    · rcases advance_mem hej with ho' | ⟨_,y,_,rfl⟩
      · exact disjoint_left.mp (h.apart (Set.mem_univ i) (Set.mem_univ j) hij) ho ho'
      exact hx (h.supp i ho (by simp))
    rcases advance_mem hej with ho' | ⟨hj,z,hz,he⟩
    · exact hx (h.supp j ho' (by simp))
    have hyx := ne_of_mem_of_not_mem (hn i hi hy) hx
    have hzy : y ∈ ({x,z} : Finset V) := he.symm ▸ (show y ∈ ({x,y} : Finset V) by simp)
    have := mem_singleton.mp ((mem_insert.mp hzy).resolve_left hyx)
    exact disjoint_left.mp (hm.disj i j hi hj hij) hy (this.symm ▸ hz)
  · intro i z hz he
    rcases advance_mem he with ho | ⟨hi,y,hy,he⟩
    · exact h.avoids i z hz ho
    have hzx : z ∈ ({x,y} : Finset V) :=
      he.symm ▸ (show z ∈ ({z,D.parent z} : Finset V) by simp)
    have hpx : D.parent z ∈ ({x,y} : Finset V) :=
      he.symm ▸ (show D.parent z ∈ ({z,D.parent z} : Finset V) by simp)
    rcases mem_insert.mp hzx with hzx | hzy
    · subst z
      have hpx' := ne_of_mem_of_not_mem (hl.resolve_left hz) hx
      exact hm.spare i hi hz ((mem_singleton.mp ((mem_insert.mp hpx).resolve_left hpx')).symm ▸ hy)
    · have hs := (h.closed z ((mem_singleton.mp hzy).symm ▸ hn i hi hy)).resolve_left hz
      have hp := ne_of_mem_of_not_mem hs hx
      have hxx : x ∈ ({z,D.parent z} : Finset V) :=
        he ▸ (show x ∈ ({x,y} : Finset V) by simp)
      exact (mem_insert.mp hxx).elim
        (ne_of_mem_of_not_mem ((mem_singleton.mp hzy).symm ▸ hn i hi hy) hx).symm
        (fun heq => hp (mem_singleton.mp heq).symm)

end CaterpillarPacking

end

/-! ## 7. Transfer to simple graphs and trees -/

section

open Finset SimpleGraph
namespace CaterpillarPacking
variable {V : Type} [DecidableEq V] [Fintype V] {B E : Finset V} {F : Family V}

def graph (F : Family V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ({x,y} : Finset V) ∈ F
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] in
lemma Line.adj (h : Line B E F) {x y : V} (he : ({x,y} : Finset V) ∈ F) :
    (graph F).Adj x y := ⟨h.forest.ne he, he⟩

omit [Fintype V] in
lemma Line.reach (h : Line B E F) {G : SimpleGraph V} (hg : graph F ≤ G)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) : G.Reachable u v :=
  h.conn (G.Reachable u) (fun _ _ he hx => hx.trans (SimpleGraph.Adj.reachable (hg (h.adj he))))
    u hu Reachable.rfl v hv

lemma Line.spans (h : Line B E F) {G : SimpleGraph V} (hg : graph F ≤ G) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ x ∈ B, x ∈ p.support := by
  obtain ⟨u, v, huv, he⟩ := card_eq_two.mp h.ends
  have hu : u ∈ B := h.sub (by rw [he]; simp)
  have hv : v ∈ B := h.sub (by rw [he]; simp)
  obtain ⟨p, hp⟩ := (h.reach (le_refl _) hu hv).exists_isPath
  have hn : 0 < p.length := by
    by_contra! h0
    have hh := p.getVert_length
    rw [Nat.eq_zero_of_le_zero h0, p.getVert_zero] at hh
    exact huv hh
  have nh (i j : ℕ) (hij : i ≤ p.length) (hji : j ≤ p.length)
      (ne : i ≠ j) : p.getVert i ≠ p.getVert j :=
    fun eq => ne (hp.getVert_injOn hij hji eq)
  have closed : ∀ x y, ({x,y} : Finset V) ∈ F → x ∈ p.support → y ∈ p.support := by
    intro x y hxy hx
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    let w := p.getVert i
    let N := near F w univ
    have hy : y ∈ N := mem_filter.mpr ⟨mem_univ _, hxy⟩
    have hprev (hi0 : 0 < i) : p.getVert (i-1) ∈ N := by
      have ha := (p.adj_getVert_succ (show i-1 < p.length by omega)).symm
      rw [Nat.sub_add_cancel hi0] at ha
      exact mem_filter.mpr ⟨mem_univ _, ha.2⟩
    have hnext (hi1 : i < p.length) : p.getVert (i+1) ∈ N :=
      mem_filter.mpr ⟨mem_univ _, (p.adj_getVert_succ hi1).2⟩
    have hdeg : N.card = (atV F w).card := by
      unfold N
      rw [h.forest.near_count _ _ (mem_univ _), inside_full]
    by_contra hny
    have hdiff (j : ℕ) : p.getVert j ≠ y := fun h' => hny (h' ▸ p.getVert_mem_support j)
    have ht : i = 0 ∨ i = p.length → N.card = 1 := by
      intro hm
      have hw : w ∈ E := by
        rw [he]
        rcases hm with rfl | rfl <;> simp [w]
      have hh := h.deg _ (h.sub hw)
      rw [if_pos hw] at hh
      omega
    by_cases hi0 : i = 0
    · have hl := hnext (by omega)
      exact hdiff _ (card_le_one.mp (ht (.inl hi0)).le _ hl _ hy)
    by_cases hil : i = p.length
    · exact hdiff _ (card_le_one.mp (ht (.inr hil)).le _ (hprev (by omega)) _ hy)
    have hm : ({p.getVert (i-1),p.getVert (i+1),y} : Finset V) ⊆ N :=
      insert_subset_iff.mpr ⟨hprev (by omega), insert_subset_iff.mpr
        ⟨hnext (by omega), singleton_subset_iff.mpr hy⟩⟩
    have hb := (card_le_card hm).trans (h.forest.deg _ _)
    rw [card_insert_of_notMem (by
      simp [hdiff, nh (i-1) (i+1) (by omega) (by omega) (by omega)]),
      card_pair (hdiff _)] at hb
    omega
  have hall := h.conn (· ∈ p.support) closed u hu p.start_mem_support
  refine ⟨u, v, p.mapLe hg, hp.mapLe hg, ?_⟩
  intro x hx
  change x ∈ (Walk.map (Hom.ofLE hg) p).support
  rw [Walk.support_map]
  exact List.mem_map.mpr ⟨x, hall x hx, rfl⟩

end CaterpillarPacking

end

section

open Finset SimpleGraph
namespace CaterpillarPacking
variable {V I : Type} [DecidableEq I] [DecidableEq V] [Fintype V]

def Plan.load (D : Plan I V) (i : I) (x : V) :=
  (univ.filter fun y => D.omitRow y = some i ∧ D.parent y = x).card
def Plan.number (D : Plan I V) (i : I) (x : V) :=
  (if x ∈ D.ends i ∨ D.omitRow x = some i then 1 else 2) + D.load i x

def Plan.tree (D : Plan I V) (P : I → Family V) (i : I) : SimpleGraph V where
  Adj x y := (graph (P i)).Adj x y ∨ (D.omitRow x = some i ∧ D.parent x = y) ∨
    (D.omitRow y = some i ∧ D.parent y = x)
  symm := ⟨fun _ _ h => h.imp (fun h => h.symm) Or.symm⟩
  loopless := ⟨fun x h => by
    rcases h with h | ⟨hh, he⟩ | ⟨hh, he⟩
    · exact h.ne rfl
    · exact (D.notLeaf _ _ hh).2 (by rwa [he])
    · exact (D.notLeaf _ _ hh).2 (by rwa [he])⟩

variable {D : Plan I V} {P : I → Family V} {i : I} {x y : V}

omit [Fintype V] in
lemma Plan.core_le (D : Plan I V) (P : I → Family V) (i : I) :
    graph (P i) ≤ D.tree P i := fun _ _ h => Or.inl h

omit [Fintype V] in
lemma Plan.no_reverse (D : Plan I V) {j : I} (hx : D.omitRow x = some i)
    (hy : D.omitRow y = some j) (hxy : D.parent x = y) (hyx : D.parent y = x) : False := by
  have ha := D.lt _ _ hx
  have hb := D.lt _ _ hy
  rw [hxy] at ha
  rw [hyx] at hb
  rcases ha with ha|ha
  · simp [D.anchorNone y ha] at hy
  rcases hb with hb|hb
  · simp [D.anchorNone x hb] at hx
  omega

lemma Stage.connected (h : Stage D univ P) (i : I) : (D.tree P i).Connected := by
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (D.ends i).card by rw [D.endSize]; decide)
  have hq : ∀ v, (D.tree P i).Reachable u v := by
    intro v
    by_cases hv : D.omitRow v = some i
    · have hw : D.parent v ∈ D.body univ i :=
        mem_filter.mpr ⟨mem_univ _, (D.notLeaf _ _ hv).2⟩
      exact ((h.path i).reach (D.core_le P i) ((h.path i).sub hu) hw).trans
        (Adj.reachable (show (D.tree P i).Adj (D.parent v) v from Or.inr (Or.inr ⟨hv,rfl⟩)))
    exact (h.path i).reach (D.core_le P i) ((h.path i).sub hu)
      (mem_filter.mpr ⟨mem_univ _, hv⟩)
  let _ : Nonempty V := ⟨u⟩
  exact ⟨fun v w => (hq v).symm.trans (hq w)⟩

lemma Stage.exclusive (h : Stage D univ P) {j : I} (hne : i ≠ j) :
    Disjoint (D.tree P i).edgeSet (D.tree P j).edgeSet := by
  apply Set.disjoint_left.mpr
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet, mem_edgeSet]
    intro he hf
    have hn (r : I) (ha : D.omitRow x = some r) (hb : D.parent x = y) (l : I) :
        ¬ (graph (P l)).Adj x y := by
      rintro ⟨_, hh⟩
      subst y
      exact h.avoids l x (by simp [ha]) hh
    have hn' (r : I) (ha : D.omitRow y = some r) (hb : D.parent y = x) (l : I) :
        ¬ (graph (P l)).Adj x y := by
      rintro ⟨_, hh⟩
      subst x
      rw [pair_comm] at hh
      exact h.avoids l y (by simp [ha]) hh
    rcases he with he|⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases hf with hf|⟨hc,hd⟩|⟨hc,hd⟩
    · exact disjoint_left.mp (h.apart (Set.mem_univ i) (Set.mem_univ j) hne) he.2 hf.2
    · exact hn _ hc hd _ he
    · exact hn' _ hc hd _ he
    · exact hn _ ha hb _ hf
    · exact hne (Option.some.inj (ha.symm.trans hc))
    · exact D.no_reverse ha hc hb hd
    · exact hn' _ ha hb _ hf
    · exact D.no_reverse hc ha hd hb
    · exact hne (Option.some.inj (ha.symm.trans hc))

lemma Stage.count (h : Stage D univ P) (i : I) (x : V) :
    ((D.tree P i).neighborSet x).ncard = D.number i x := by
  classical
  let G := D.tree P i
  have he : G.neighborSet x = (↑(univ.filter (G.Adj x)) : Set V) := by ext; simp
  have hh : (univ.filter (G.Adj x)).card =
      (near (P i) x univ).card + (if D.omitRow x = some i then 1 else 0) + D.load i x := by
    have hb : (if D.omitRow x = some i then 1 else 0 : ℕ) =
        ∑ y : V, if D.omitRow x = some i ∧ D.parent x = y then 1 else 0 := by
      by_cases hx : D.omitRow x = some i <;> simp [hx]
    rw [hb, Plan.load, near, card_filter, card_filter, card_filter, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro y _
    have hn : G.Adj x y ↔ ({x,y} : Finset V) ∈ P i ∨
        (D.omitRow x = some i ∧ D.parent x = y) ∨
        (D.omitRow y = some i ∧ D.parent y = x) :=
      ⟨fun a => a.imp_left And.right, fun a => a.imp_left (h.path i).adj⟩
    have hw (ha : ({x,y} : Finset V) ∈ P i) :
        D.omitRow x ≠ some i ∧ D.omitRow y ≠ some i := by
      have hs := (h.path i).supp _ ha
      exact ⟨(mem_filter.mp (hs (by simp))).2, (mem_filter.mp (hs (by simp))).2⟩
    have hnr := D.no_reverse (i := i) (j := i) (x := x) (y := y)
    split_ifs <;> grind
  rw [he, Set.ncard_coe_finset, hh, Plan.number, (h.path i).forest.near_count _ _
    (mem_univ _), inside_full]
  by_cases hx : D.omitRow x = some i
  · have hxb : x ∉ D.body univ i := by simp [Plan.body, hx]
    simp [hx, at_empty (h.path i).supp hxb]
  have hd := (h.path i).deg x (mem_filter.mpr ⟨mem_univ _,hx⟩)
  by_cases hxe : x ∈ D.ends i <;> simp [hx, hxe] at hd ⊢ <;> omega

end CaterpillarPacking

end

section

open Finset SimpleGraph OMA.S_arxiv_1905_05986
namespace CaterpillarPacking
variable {k n : ℕ} {D : Plan (Fin k) (Fin n)} {P : Fin k → Family (Fin n)}

lemma Stage.trees (h : Stage D univ P) (A : Fin k → Fin n → ℕ)
    (hr : ∀ i, ∑ x, A i x + 2 = 2*n) (ha : ∀ i x, D.number i x = A i x) (i : Fin k) :
    IsCaterpillar (D.tree P i) := by
  classical
  have hn (x) : (D.tree P i).degree x = A i x := by
    rw [← ha i x, ← h.count i x, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  constructor
  · rw [isTree_iff_connected_and_card]
    refine ⟨h.connected i, ?_⟩
    have hd := sum_degrees_eq_twice_card_edges (D.tree P i)
    rw [sum_congr rfl (fun x _ => hn x)] at hd
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hw := hr i
    rw [hd] at hw
    omega
  · obtain ⟨u,v,p,hp,hall⟩ := (h.path i).spans (D.core_le P i)
    refine ⟨u,v,p,hp, fun x hx => hall x (mem_filter.mpr ⟨mem_univ _, ?_⟩)⟩
    intro he
    have hz : D.load i x = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨_, hyo, hyx⟩ := mem_filter.mp hy
      exact (D.notLeaf _ _ hyo).2 (by rwa [hyx])
    unfold OMA.S_arxiv_1905_05986.deg at hx
    rw [h.count, Plan.number, hz, if_pos (Or.inr he)] at hx
    omega

lemma realize {A : Fin k → Fin n → ℕ} (hr : ∀ i, ∑ x, A i x + 2 = 2*n)
    (ha : ∀ i x, D.number i x = A i x) (h : Stage D univ P) :
    ∃ T : Fin k → SimpleGraph (Fin n), (∀ i, IsCaterpillar (T i)) ∧
      (∀ i x, OMA.S_arxiv_1905_05986.deg (T i) x = A i x) ∧
      ∀ i j, i ≠ j → Disjoint (T i).edgeSet (T j).edgeSet :=
  ⟨D.tree P, h.trees A hr ha, fun i x => (h.count i x).trans (ha i x), fun _ _ => h.exclusive⟩

end CaterpillarPacking

end

/-! ## 8. From degree data to a plan -/

section

open Finset
namespace CaterpillarPacking
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype V] [Fintype I]

/-- Accounting for the excesses over degree two. -/
structure Counts (L : I → Finset V) (R : I → V → ℕ) : Prop where
  apart : (Set.univ : Set I).PairwiseDisjoint L
  sum : ∀ i, (L i).card = (∑ x, R i x) + 2
  zero : ∀ i x, x ∈ L i → R i x = 0

variable {L : I → Finset V} {R : I → V → ℕ}

omit [DecidableEq I] in
lemma Counts.free (h : Counts L R) (hn : 0 < ∑ i, ∑ x, R i x) :
    ∃ i v u, v ∈ L i ∧ (∀ j, R j v = 0) ∧ 0 < R i u := by
  let A := univ.filter fun i => 0 < ∑ x, R i x
  have ha : ∑ i ∈ A, ∑ x, R i x = ∑ i, ∑ x, R i x := by
    apply sum_subset (subset_univ _)
    exact fun i _ hi => Nat.eq_zero_of_not_pos fun hp => hi (mem_filter.mpr ⟨mem_univ _, hp⟩)
  have hs : (A.biUnion L).card = (∑ i, ∑ x, R i x) + A.card * 2 := by
    rw [card_biUnion (fun i _ j _ hij => h.apart (Set.mem_univ i) (Set.mem_univ j) hij)]
    simp only [h.sum, sum_add_distrib, ha, sum_const, smul_eq_mul]
  have hap : 0 < A.card := by
    by_contra! he
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero he), sum_empty] at ha
    omega
  by_contra! hf
  have hb : (A.biUnion L).card ≤ ∑ i, ∑ x, R i x := by
    rw [sum_comm, ← sum_const_nat (s := A.biUnion L) (m := 1) (f := fun _ => (1:ℕ))
      (by simp) |>.trans (Nat.mul_one _)]
    apply le_trans _ (sum_le_sum_of_subset (f := fun x => ∑ i, R i x) (subset_univ (A.biUnion L)))
    apply sum_le_sum
    intro v hv
    obtain ⟨i,hi,hl⟩ := mem_biUnion.mp hv
    by_contra! he
    have hz : ∀ j, R j v = 0 := fun j => Nat.eq_zero_of_le_zero
      (le_trans (single_le_sum (f := fun r => R r v) (by intros; omega) (mem_univ j))
        (Nat.le_of_lt_succ he))
    have hp := (mem_filter.mp hi).2
    have hu : ∑ x, R i x = 0 := sum_eq_zero (fun x _ => Nat.eq_zero_of_le_zero (hf i v x hl hz))
    omega
  omega

omit [Fintype I] in
lemma Plan.free_parent (D : Plan I V) {v : V} (hv : ∀ i, D.load i v = 0)
    {x : V} {i : I} (hx : D.omitRow x = some i) : D.parent x ≠ v := by
  intro he
  exact (ne_of_gt (card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx, he⟩⟩ :
    0 < D.load i v)) (hv i)

def Plan.attach (D : Plan I V) (i : I) (v u : V)
    (ha : v ∉ D.anchor) (hv : ∀ j, D.load j v = 0)
    (hu : u ∉ D.ends i ∧ D.omitRow u ≠ some i) (hne : u ≠ v) : Plan I V where
  anchor := D.anchor
  ends := D.ends
  omitRow x := if x = v then some i else D.omitRow x
  parent x := if x = v then u else D.parent x
  order x := if x = v then D.order u + 1 else D.order x
  endSize := D.endSize
  endSub := D.endSub
  endApart := D.endApart
  exactA := D.exactA
  anchorNone := fun x hx => by rw [if_neg (ne_of_mem_of_not_mem hx ha), D.anchorNone x hx]
  notLeaf := by
    intro x j hx
    by_cases he : x = v
    · simp only [if_pos he, Option.some.injEq] at hx
      subst j
      simp only [if_pos he, if_neg hne]
      exact hu
    · rw [if_neg he] at hx
      rw [if_neg he, if_neg (D.free_parent hv hx)]
      exact D.notLeaf x j hx
  lt := by
    intro x j hx
    by_cases he : x = v
    · right
      simp [he, hne]
    · rw [if_neg he] at hx
      rw [if_neg he, if_neg he, if_neg (D.free_parent hv hx)]
      exact D.lt x j hx

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype V] [Fintype I]

omit [Fintype I] in
lemma Plan.attach_load (D : Plan I V) (i : I) (v u : V)
    (ha : v ∉ D.anchor) (hn : D.omitRow v = none) (hv : ∀ j, D.load j v = 0)
    (hu : u ∉ D.ends i ∧ D.omitRow u ≠ some i) (hne : u ≠ v) (j : I) (x : V) :
    (D.attach i v u ha hv hu hne).load j x =
      D.load j x + (if j = i ∧ x = u then 1 else 0) := by
  have hw : (∑ y : V, if y = v then (if j = i ∧ x = u then 1 else 0) else 0) =
      (if j = i ∧ x = u then 1 else 0) := by simp
  unfold Plan.load
  rw [card_filter, card_filter, ← hw, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases he : y = v
  · subst y
    simp [Plan.attach, hn, eq_comm]
  · simp [Plan.attach, he]

/-- Peel a leaf with no children, then put it back after its parent. -/
lemma Counts.build (L : I → Finset V) (R : I → V → ℕ) (h : Counts L R) :
    ∃ D : Plan I V, (∀ i x, x ∈ L i ↔ x ∈ D.ends i ∨ D.omitRow x = some i) ∧
      ∀ i x, D.load i x = R i x := by
  by_cases ht : 0 < ∑ i, ∑ x, R i x
  · obtain ⟨i,v,u,hl,hv,hu⟩ := h.free ht
    have hnu : u ∉ L i := fun he => (h.zero i u he).not_gt hu
    have hne := ne_of_mem_of_not_mem hl hnu
    let K := fun j => (L j).erase v
    let Q := fun j x => R j x - (if j = i ∧ x = u then 1 else 0)
    have hq (j : I) (x : V) : Q j x + (if j = i ∧ x = u then 1 else 0) = R j x := by
      by_cases he : j = i ∧ x = u
      · obtain ⟨rfl,rfl⟩ := he
        simp only [Q, and_self, if_true]
        omega
      simp [Q, he]
    have hsum (j : I) : (∑ x, Q j x) + (if j = i then 1 else 0) = ∑ x, R j x := by
      have hw := sum_congr (s₁ := univ) rfl fun x _ => hq j x
      rw [sum_add_distrib] at hw
      by_cases hj : j = i <;> simpa [hj] using hw
    have hK : Counts K Q := by
      refine ⟨?_, ?_, fun j x hx => by simp [Q, h.zero _ _ (mem_erase.mp hx).2]⟩
      · intro j hj k hk hjk
        exact Disjoint.mono (erase_subset _ _) (erase_subset _ _) (h.apart hj hk hjk)
      intro j
      have hs := hsum j
      have hp := h.sum j
      unfold K
      by_cases hj : j = i
      · subst j
        rw [card_erase_of_mem hl]
        simp only [if_true] at hs
        omega
      · have hn : v ∉ L j := fun h' => disjoint_left.mp
          (h.apart (Set.mem_univ j) (Set.mem_univ i) hj) h' hl
        rw [erase_eq_of_notMem hn]
        rw [if_neg hj] at hs
        omega
    have hlt : ∑ j, ∑ x, Q j x < ∑ j, ∑ x, R j x := by
      have hs := sum_congr (s₁ := univ) rfl fun j _ => hsum j
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true] at hs
      omega
    obtain ⟨D,hd,hr⟩ := Counts.build K Q hK
    have hf (j) : ¬(v ∈ D.ends j ∨ D.omitRow v = some j) := by
      rw [← hd]
      simp [K]
    have ha : v ∉ D.anchor := by
      intro hea
      obtain ⟨j,hj⟩ := D.exactA v hea
      exact hf j (.inl hj)
    have hn : D.omitRow v = none := by
      cases he : D.omitRow v with
      | none => rfl
      | some j => exact (hf j (.inr he)).elim
    have hz (j) : D.load j v = 0 := by simp [hr,Q,hv]
    have hw : u ∉ D.ends i ∧ D.omitRow u ≠ some i := by
      rw [← not_or, ← hd]
      simp [K,hnu]
    refine ⟨D.attach i v u ha hz hw hne.symm, ?_, fun j x =>
      (D.attach_load i v u ha hn hz hw hne.symm j x).trans (by rw [hr, hq])⟩
    intro j x
    by_cases he : x = v
    · subst x
      have heq : v ∈ L j ↔ i = j := ⟨fun hj => by
        by_contra hij
        exact disjoint_left.mp (h.apart (Set.mem_univ i) (Set.mem_univ j) hij) hl hj,
        fun hij => hij ▸ hl⟩
      have hnv : v ∉ D.ends j := fun hv' => hf j (.inl hv')
      simp [Plan.attach, heq, hnv]
    simpa [Plan.attach, K, he] using hd j x
  · have hz (i : I) : (∑ x, R i x) = 0 := Nat.eq_zero_of_le_zero
      (le_trans (single_le_sum (f := fun j => ∑ x, R j x) (by intros; omega) (mem_univ i))
        (not_lt.mp ht))
    let D : Plan I V := {
      anchor := univ.biUnion L
      ends := L
      omitRow := fun _ => none
      parent := id
      order := fun _ => 0
      endSize := fun i => by rw [h.sum, hz]
      endSub := fun i => subset_biUnion_of_mem L (mem_univ i)
      endApart := h.apart
      exactA := fun _ hx => by simpa using mem_biUnion.mp hx
      anchorNone := fun _ _ => rfl
      notLeaf := by simp
      lt := by simp
    }
    refine ⟨D, fun i x => by simp [D], ?_⟩
    intro i x
    have he := single_le_sum (f := fun y => R i y) (by intros; omega) (mem_univ x)
    rw [hz] at he
    simp [D, Plan.load, Nat.eq_zero_of_le_zero he]
termination_by ∑ i, ∑ x, R i x

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype V] [Fintype I]

def Plan.trim (D : Plan I V) := ∀ x ∉ D.anchor, D.omitRow x = none →
    ∀ y ∉ D.anchor, D.omitRow y = none → x = y

lemma make_plan (A : I → V → ℕ) (hp : ∀ i x, 0 < A i x)
    (hr : ∀ i, ∑ x, A i x + 2 = 2 * Fintype.card V)
    (hu : ∀ x i j, A i x = 1 → A j x = 1 → i = j)
    (ht : (univ.filter (fun x => ∀ i, A i x ≠ 1)).card ≤ 1) :
    ∃ D : Plan I V, D.trim ∧ ∀ i x, D.number i x = A i x := by
  let L := fun i => univ.filter fun x => A i x = 1
  let R := fun i x => A i x - 2
  have h : Counts L R := by
    refine ⟨?_, ?_, fun i x hx => by simp [R, (mem_filter.mp hx).2]⟩
    · intro i _ j _ hij
      exact disjoint_left.mpr fun {x} hxi hxj =>
        hij (hu x i j (mem_filter.mp hxi).2 (mem_filter.mp hxj).2)
    intro i
    have ht' (x) : A i x + (if A i x = 1 then 1 else 0) = 2 + R i x := by
      have := hp i x
      unfold R
      split <;> omega
    have hw := sum_congr (s₁ := univ) rfl fun x _ => ht' x
    simp only [sum_add_distrib, sum_boole, sum_const, card_univ, smul_eq_mul, Nat.cast_id] at hw
    have := hr i
    unfold L
    omega
  obtain ⟨D,hd,he⟩ := h.build L R
  have hs (x : V) (hx : x ∉ D.anchor) (ho : D.omitRow x = none) :
      x ∈ univ.filter fun y => ∀ i, A i y ≠ 1 := by
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    have hw := (hd i x).mp (mem_filter.mpr ⟨mem_univ _,hi⟩)
    exact hx (D.endSub i (hw.resolve_right (by simp [ho])))
  refine ⟨D, fun x hx ho y hy ho' => card_le_one.mp ht x (hs x hx ho) y (hs y hy ho'), ?_⟩
  intro i x
  have := hp i x
  simp only [Plan.number, he, ← hd, L, R, mem_filter, mem_univ, true_and]
  split <;> omega

omit [Fintype V] in
lemma Plan.count (D : Plan I V) : D.anchor.card = 2 * Fintype.card I := by
  have he : D.anchor = univ.biUnion D.ends := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨D.exactA x, fun ⟨i,h⟩ => D.endSub i h⟩
  rw [he, card_biUnion (by simpa using D.endApart)]
  simp [D.endSize,mul_comm]

variable {D : Plan I V} {S : Finset V} {P : I → Family V}

omit [Fintype V] in
lemma Stage.cost (h : Stage D S P) (T : Finset I) :
    (∑ i ∈ T, (D.gone S i).card) + 2 * Fintype.card I ≤ S.card := by
  have hd : (T : Set I).PairwiseDisjoint (D.gone S) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun {_} hx hy => hij
      (Option.some.inj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  have hs : T.biUnion (D.gone S) ⊆ S \ D.anchor := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨hm,he⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hm, fun ha => by simp [D.anchorNone x ha] at he⟩
  have hw := card_le_card hs
  rw [card_biUnion hd] at hw
  rw [← D.count]
  exact (Nat.add_le_add_right hw _).trans (card_sdiff_add_card_eq_card h.base).le

omit [Fintype V] [Fintype I] in
lemma Stage.length (h : Stage D S P) (i : I) :
    (P i).card + 1 + (D.gone S i).card = S.card := by
  rw [(h.path i).size, add_comm]
  exact card_filter_add_card_filter_not (fun x => D.omitRow x = some i)

end CaterpillarPacking

end

/-! ## 9. Completion with sufficiently many vertices -/

section

open Finset
namespace CaterpillarPacking
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype V]
  {S : Finset I} {F : I → Family V}

lemma rainbow_plain (h : ∀ i ∈ S, LF (F i)) (he : ∀ i ∈ S, 3*S.card ≤ (F i).card + 2) :
    Matches S F := by
  by_contra hn
  obtain ⟨_,hq,⟨i,hi⟩,hw⟩ := obstruction h hn
  have := (hw i hi).1
  have := he i (hq hi)
  omega

/-- The first step with five remaining colors. An edge can be chosen in one
color at a vertex missing from another whenever the latter has two omissions. -/
lemma rainbow_five (o : I → ℕ) (hc : S.card = 5) (h : ∀ i ∈ S, LF (F i))
    (hz : ∑ i ∈ S, o i ≤ 5) (hl : ∀ i ∈ S, 14 ≤ (F i).card + o i)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 ≤ o j →
      ∃ e ∈ F i, (F j).card ≤ (inside (F j) eᶜ).card + 2) : Matches S F := by
  by_contra hn
  obtain ⟨Q, hq, ⟨i, hi⟩, hw⟩ := obstruction h hn
  have hb : Q.card * 2 ≤ 5 := by
    rw [← sum_const_nat (s := Q) (m := 2) (f := fun _ => 2) (by simp)]
    refine le_trans (sum_le_sum (g := o) ?_) ((sum_le_sum_of_subset hq).trans hz)
    intro j hj
    have := (hw j hj).1
    have := hl j (hq hj)
    omega
  have his := hq hi
  have hp : 3 ≤ o i := by
    have := (hw i hi).2
    have := hl i his
    omega
  have hi' := hl i his
  rw [← sum_erase_add _ _ his] at hz
  have hc' := card_erase_add_one his
  have ho : ∃ j ∈ S.erase i, 2 ≤ o j := by
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < (F i).card by omega)
    have hno : ¬Matches (S.erase i) (fun j => inside (F j) eᶜ) :=
      fun hx => hn (Matches.cons his he hx)
    obtain ⟨Q',ht,⟨j,hj⟩,hw'⟩ :=
      obstruction (F := fun a => inside (F a) eᶜ)
        (fun j hj => (h j (mem_erase.mp hj).2).sub (filter_subset _ _)) hno
    have hl' (a) (ha : a ∈ Q') : 10 ≤ (inside (F a) eᶜ).card + o a := by
      have hm := (mem_erase.mp (ht ha)).2
      have := hl a hm
      have := (h a hm).drop ((h i his).edge _ he)
      omega
    have hb' : Q'.card ≤ 2 := by
      have hu : Q'.card * 1 ≤ ∑ j ∈ S.erase i, o j := by
        rw [← sum_const_nat (s := Q') (m := 1) (f := fun _ => 1) (by simp)]
        refine le_trans (sum_le_sum (g := o) ?_) (sum_le_sum_of_subset ht)
        intro a ha
        have := (hw' a ha).1
        have := hl' a ha
        omega
      omega
    refine ⟨j,ht hj,?_⟩
    have := hl' j hj
    have := (hw' j hj).2
    omega
  obtain ⟨j,hj,ho⟩ := ho
  obtain ⟨e,he,hg⟩ := hs i his j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm ho
  apply hn
  refine Matches.cons his he (rainbow_plain (fun a ha =>
    (h a (mem_erase.mp ha).2).sub (filter_subset _ _)) ?_)
  intro a ha
  have hm := (mem_erase.mp ha).2
  have := hl a hm
  rw [← sum_erase_add _ _ hj] at hz
  by_cases haj : a = j
  · subst a
    omega
  have hua : o a ≤ ∑ b ∈ (S.erase i).erase j, o b :=
    single_le_sum (by intros; omega) (mem_erase.mpr ⟨haj,ha⟩)
  have := (h a hm).drop ((h i his).edge _ he)
  omega

omit [DecidableEq I] in
lemma LF.drop_one (h : LF (F i)) {u v : V} (hx : ∀ e ∈ F i, u ∉ e) :
    (F i).card ≤ (inside (F i) ({u,v} : Finset V)ᶜ).card + 2 := by
  have he : inside (F i) (univ.erase v) ⊆ inside (F i) ({u,v} : Finset V)ᶜ := by
    intro e he
    obtain ⟨he,hm⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨he, fun z hz => mem_compl.mpr ?_⟩
    have hzu := ne_of_mem_of_not_mem hz (hx e he)
    have hzv := (mem_erase.mp (hm hz)).1
    simp [hzu,hzv]
  have hw := h.erase univ v
  rw [inside_full] at hw
  exact hw.trans (Nat.add_le_add_right (card_le_card he) _)

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {V I : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
variable {D : Plan I V} {S : Finset V} {P : I → Family V} {x : V}

omit [Fintype I] in
lemma Stage.restrict (h : Stage D S P) (x : V) (i : I) : LF (D.request P x i) :=
  (h.path i).forest.sub (filter_subset _ _)

omit [Fintype I] in
lemma Stage.estimate (h : Stage D S P) (x : V) (i : I) :
    S.card ≤ (D.request P x i).card + (D.gone S i).card + 3 := by
  have hw := (h.path i).forest.erase univ (D.parent x)
  rw [inside_full] at hw
  have hn : univ.erase (D.parent x) ⊆ D.safe x :=
    fun y hy => mem_filter.mpr ⟨mem_univ y, Or.inr (mem_erase.mp hy).1⟩
  have hs : inside (P i) (univ.erase (D.parent x)) ⊆ D.request P x i :=
    fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.trans hn⟩
  have := card_le_card hs
  have := h.length i
  omega

lemma Plan.get_move (D : Plan I V)
    (hm : Matches (D.rows x) (D.request P x)) : ∃ M, Move D P x M := by
  obtain ⟨M,hf,hd⟩ := hm
  have hr (i) (hi : D.omitRow x ≠ some i) : i ∈ D.rows x :=
    mem_filter.mpr ⟨mem_univ _,hi⟩
  refine ⟨M, fun i hi => (mem_filter.mp (hf i (hr i hi))).1, ?_,
    fun i j hi hj => hd (hr i hi) (hr j hj)⟩
  intro i hi hn he
  have := (mem_filter.mp ((mem_filter.mp (hf i (hr i hi))).2 he)).2
  exact (this.resolve_left hn) rfl

omit [Fintype I] in
lemma Stage.save (h : Stage D S P) (x : V) (i j : I) (hij : i ≠ j)
    (ho : 2 ≤ (D.gone S j).card) :
    ∃ e ∈ D.request P x i, (D.request P x j).card ≤
        (inside (D.request P x j) eᶜ).card + 2 := by
  have pick : ∃ u ∈ D.gone S j, u ≠ D.parent x := by
    by_contra! hn
    have := (card_le_one (s := D.gone S j)).mpr
      (fun y hy z hz => (hn y hy).trans (hn z hz).symm)
    omega
  obtain ⟨u,hu,hpu⟩ := pick
  obtain ⟨hs,hj⟩ := mem_filter.mp hu
  have hi : u ∈ D.body S i :=
    mem_filter.mpr ⟨hs, by simpa [hj] using hij.symm⟩
  have he : u ∉ D.ends i := fun hh => by
    simp [D.anchorNone u (D.endSub i hh)] at hj
  have hc := (h.path i).deg u hi
  rw [if_neg he] at hc
  have hv : ∃ v ∈ near (P i) u univ, v ≠ D.parent x := by
    by_contra! hn
    have hw := (card_le_one (s := near (P i) u univ)).mpr
      (fun y hy z hz => (hn y hy).trans (hn z hz).symm)
    rw [(h.path i).forest.near_count _ _ (mem_univ _), inside_full] at hw
    omega
  obtain ⟨v,hv,hpv⟩ := hv
  refine ⟨{u,v}, mem_filter.mpr ⟨(mem_filter.mp hv).2, ?_⟩, (h.restrict x j).drop_one ?_⟩
  · simp [insert_subset_iff,Plan.safe,hpu,hpv]
  · intro e he hu
    exact (mem_filter.mp ((h.path j).supp e (mem_filter.mp he).1 hu)).2 hj

def threshold (k : ℕ) := if k ≤ 6 then 1 else if k ≤ 10 then 2 else 3

/-- The surplus unlocked by extra vertices can be measured in aggregate
or separately for each color. -/
def Plan.late (D : Plan I V) (S : Finset V) :=
  (∀ i, (D.gone S i).card + 3 * Fintype.card I ≤ S.card + 2) ∨
  3 * Fintype.card I + threshold (Fintype.card I) ≤ S.card + 2

def Plan.normal (D : Plan I V) (S : Finset V) := ∀ x ∉ S, D.omitRow x ≠ none

def Plan.packed (D : Plan I V) := ∃ P, Stage D univ P

omit [Fintype V] in
lemma Plan.late_more (hl : D.late S) (hx : x ∉ S) : D.late (insert x S) := by
  unfold Plan.late
  rw [card_insert_of_notMem hx]
  rcases hl with h|h
  · left
    intro i
    have := h i
    unfold Plan.gone at *
    rw [filter_insert]
    split
    · have := card_insert_le x (S.filter fun y => D.omitRow y = some i)
      omega
    · omega
  right
  omega

lemma Stage.late_move (h : Stage D S P) (hl : D.late S) (hn : D.omitRow x ≠ none) :
    ∃ M, Move D P x M := by
  let k := Fintype.card I
  let T := D.rows x
  let s := S.card + 2 - 3*k
  let F := D.request P x
  let o := fun i => (D.gone S i).card
  have hc : T.card + 1 = k := by
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists.mp hn
    rw [show T = univ.erase i by ext j; simp [T, Plan.rows,← hi, ne_comm]]
    simpa [k] using card_erase_add_one (mem_univ i)
  have he (i) : S.card ≤ (F i).card + o i + 3 := h.estimate x i
  have hf : ∀ i ∈ T, LF (F i) := fun i _ => h.restrict x i
  apply D.get_move
  change Matches T F
  rcases hl with hw|hw
  · apply rainbow_plain hf
    intro i _
    have h1 : o i + 3*k ≤ S.card + 2 := hw i
    have := he i
    omega
  change 3*k + threshold k ≤ S.card + 2 at hw
  have hz : (∑ i ∈ T, o i) + 2*k ≤ S.card := h.cost T
  have hh (i) : 3 * T.card + s ≤ (F i).card + o i + 2 := by
    have := he i
    unfold s
    omega
  by_cases h5 : k = 6 ∧ s = 1
  · apply rainbow_five o (by omega) hf (by unfold s at h5; omega)
    · intro i _
      have := hh i
      omega
    · exact fun i _ j _ hij => h.save x i j hij
  obtain ⟨a,hr⟩ : ∃ a, RangeOk T.card s a := by
    unfold threshold at hw
    unfold RangeOk
    by_cases h1 : k ≤ 5
    · exact ⟨1, by unfold s; split_ifs at hw <;> omega⟩
    by_cases h2 : k ≤ 10
    · exact ⟨2, by unfold s at *; split_ifs at hw <;> omega⟩
    exact ⟨3, by unfold s; split_ifs at hw <;> omega⟩
  exact rainbow hr hf (o := o) (by unfold s; omega) (fun i _ => hh i)

lemma Stage.finish {S : Finset V} {P : I → Family V} (h : Stage D S P) (hl : D.late S) (hn : D.normal S) : D.packed := by
  by_cases hu : S = univ
  · exact ⟨P, hu ▸ h⟩
  obtain ⟨x,hx,he⟩ := h.step_possible hu
  obtain ⟨M,hm⟩ := h.late_move hl (hn x hx)
  have hlt := card_insert_of_notMem hx
  exact (h.add hx he hm).finish (Plan.late_more hl hx)
    (fun y hy => hn y (fun h' => hy (mem_insert_of_mem h')))
termination_by Fintype.card V - S.card
decreasing_by
  have := card_le_univ (insert x S)
  omega

end CaterpillarPacking

end

/-! ## 10. Cyclic path coordinates -/

section

open Finset
namespace CaterpillarPacking
variable {V : Type} [DecidableEq V]

lemma pair_cases {x y a b : V} (h : ({x,y} : Finset V) = {a,b}) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hx : x ∈ ({a,b} : Finset V) := h ▸ (show x ∈ ({x,y} : Finset V) by simp)
  have hy : y ∈ ({a,b} : Finset V) := h ▸ (show y ∈ ({x,y} : Finset V) by simp)
  have ha : a ∈ ({x,y} : Finset V) := by rw [h]; simp
  have hb : b ∈ ({x,y} : Finset V) := by rw [h]; simp
  simp only [mem_insert,mem_singleton] at *
  grind

variable {p : ℕ} [NeZero p] [Fact (Odd p)]
omit [NeZero p] in
lemma unit_two : IsUnit (2 : ZMod p) := by
  simpa using (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr Fact.out)

omit [NeZero p] in
lemma twice (x y : ZMod p) (h : 2*x = 2*y) : x = y := unit_two.mul_left_cancel h

omit [NeZero p] in
lemma opposite {x : ZMod p} (hx : x ≠ 0) : x ≠ -x := by
  intro h
  apply hx
  apply twice
  linear_combination h

lemma around (P : ZMod p → Prop) (a : ZMod p) (ha : P a)
    (h : ∀ i, P i → P (i+2)) : ∀ t, P t := by
  have ht (n : ℕ) : P (a + 2*n) := by
    induction n with
    | zero => simpa using ha
    | succ n ih => simpa only [Nat.cast_succ, mul_add, mul_one, ← add_assoc] using h _ ih
  intro t
  have he : a + 2 * (((2 : ZMod p)⁻¹*(t-a)).val : ZMod p) = t := by
    rw [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit 2 unit_two]
    ring
  exact he ▸ ht _

structure Rails (p : ℕ) (V : Type) where
  v : Bool → ZMod p → V
  inj : ∀ {b c i j}, v b i = v c j → b = c ∧ i = j

def turn (b : Bool) (t : ZMod p) : ZMod p := if b then 1-t else t

omit [NeZero p] [Fact (Odd p)] in
@[simp] lemma turn_false (t : ZMod p) : turn false t = t := rfl
omit [NeZero p] [Fact (Odd p)] in
@[simp] lemma turn_true (t : ZMod p) : turn true t = 1-t := rfl
omit [NeZero p] [Fact (Odd p)] in
@[simp] lemma turn_turn (b : Bool) (t : ZMod p) : turn b (turn b t) = t := by
  cases b <;> simp

omit [NeZero p] [Fact (Odd p)] in
lemma turn_inj (b : Bool) : Function.Injective (turn (p := p) b) :=
  Function.LeftInverse.injective (turn_turn b)

omit [NeZero p] [Fact (Odd p)] in
lemma turn_not (b : Bool) (t : ZMod p) : turn (!b) t = 1 - turn b t := by
  cases b <;> simp

namespace Rails
variable (R : Rails p V) (j t : ZMod p) (b : Bool)

def deck := univ.biUnion fun c => univ.image (R.v c)
def cap := ({R.v false j,R.v true j} : Finset V)
def cross := ({R.v false (j+t),R.v true (j+turn true t)} : Finset V)
def side := ({R.v b (j+t),R.v b (j-t)} : Finset V)
def rail := (univ.image (R.cross j)) ∪
    univ.biUnion fun c => (univ.erase (0 : ZMod p)).image (fun d => R.side j d c)

omit [DecidableEq V] [NeZero p] [Fact (Odd p)] in
@[simp] lemma veq {b c : Bool} {x y : ZMod p} :
    R.v b x = R.v c y ↔ b = c ∧ x = y :=
  ⟨R.inj, fun ⟨h,e⟩ => by rw [h,e]⟩

omit [Fact (Odd p)] in
lemma in_deck : R.v b j ∈ R.deck :=
  mem_biUnion.mpr ⟨b,mem_univ _,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩

omit [Fact (Odd p)] in
lemma deck_mem {x : V} : x ∈ R.deck ↔ ∃ c i, R.v c i = x := by simp [deck, or_comm]

omit [NeZero p] [Fact (Odd p)] in
lemma cap_mem {x : V} : x ∈ R.cap j ↔ ∃ c, R.v c j = x := by simp [cap,eq_comm]

omit [NeZero p] [Fact (Odd p)] in
lemma cap_vertex (i) : R.v b i ∈ R.cap j ↔ i = j := by cases b <;> simp [cap, veq]

omit [NeZero p] [Fact (Odd p)] in
lemma cross_swap : R.cross j t =
    {R.v b (j+turn b t),R.v (!b) (j+turn (!b) t)} := by
  cases b
  · rfl
  · exact pair_comm _ _

omit [NeZero p] [Fact (Odd p)] in
lemma cross_mem (i) : R.v b i ∈ R.cross j t ↔ i = j+turn b t := by
  cases b <;> simp [cross, veq]

omit [Fact (Odd p)] in
lemma cross_in : R.cross j t ∈ R.rail j :=
  mem_union_left _ (mem_image.mpr ⟨t, mem_univ _, rfl⟩)

omit [Fact (Odd p)] in
lemma side_in (ht : t ≠ 0) : R.side j t b ∈ R.rail j :=
  mem_union_right _ (mem_biUnion.mpr ⟨b,mem_univ _,
    mem_image.mpr ⟨t,mem_erase.mpr ⟨ht,mem_univ _⟩,rfl⟩⟩)

omit [NeZero p] [Fact (Odd p)] in
lemma side_mem {c : Bool} {i} : R.v c i ∈ R.side j t b ↔
    c = b ∧ (i = j+t ∨ i = j-t) := by simp [side, veq,and_or_left]

omit [NeZero p] [Fact (Odd p)] in
lemma side_flip : R.side j (-t) b = R.side j t b := by
  rw [side, sub_neg_eq_add, ← sub_eq_add_neg, pair_comm, side]

omit [NeZero p] in
lemma cross_eq {j t k u : ZMod p} (h : R.cross j t = R.cross k u) :
    j = k ∧ t = u := by
  rcases pair_cases h with ⟨h1,h2⟩|⟨h1,_⟩
  · simp only [veq, turn_true, true_and] at h1 h2
    exact ⟨twice _ _ (by linear_combination h1 + h2),
      twice _ _ (by linear_combination h1 - h2)⟩
  · simp [veq] at h1

omit [NeZero p] [Fact (Odd p)] in
lemma cross_ne {j t k u : ZMod p} {b} : R.cross j t ≠ R.side k u b := by
  intro h
  have hw (c : Bool) : c = b := (R.side_mem k u b |>.mp (h ▸
    ((R.cross_mem j t c _).mpr rfl))).1
  exact Bool.false_ne_true ((hw false).trans (hw true).symm)

omit [NeZero p] in
lemma side_eq {j t k u : ZMod p} {b c} (h : R.side j t b = R.side k u c) :
    j = k ∧ b = c ∧ (t = u ∨ t = -u) := by
  rcases pair_cases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · obtain ⟨h3,h1⟩ := R.inj h1
    have h2 := (R.inj h2).2
    exact ⟨twice _ _ (by linear_combination h1 + h2), h3,
      .inl (twice _ _ (by linear_combination h1 - h2))⟩
  · obtain ⟨h3,h1⟩ := R.inj h1
    have h2 := (R.inj h2).2
    exact ⟨twice _ _ (by linear_combination h1 + h2), h3,
      .inr (twice _ _ (by linear_combination h1 - h2))⟩

omit [Fact (Odd p)] in
lemma rail_mem {e : Finset V} (he : e ∈ R.rail j) :
    (∃ t, R.cross j t = e) ∨ ∃ b t, t ≠ 0 ∧ R.side j t b = e := by
  simpa [rail, or_comm] using he

lemma rail_apart {j k : ZMod p} (hj : j ≠ k) : Disjoint (R.rail j) (R.rail k) := by
  rw [disjoint_left]
  intro e he hf
  rcases R.rail_mem _ he with ⟨t,rfl⟩|⟨b,t,_,rfl⟩ <;>
    rcases R.rail_mem _ hf with ⟨u,h⟩|⟨c,u,_,h⟩
  · exact hj (R.cross_eq h).1.symm
  · exact R.cross_ne h.symm
  · exact R.cross_ne h
  · exact hj (R.side_eq h).1.symm

end Rails
end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking.Rails
variable {V : Type} [DecidableEq V] {p : ℕ} [NeZero p] [Fact (Odd p)]
variable (R : Rails p V) (j : ZMod p)

omit [NeZero p] [Fact (Odd p)] in
lemma cap_size : (R.cap j).card = 2 := card_pair (by simp)
omit [Fact (Odd p)] in
lemma cap_sub : R.cap j ⊆ R.deck :=
  insert_subset_iff.mpr ⟨R.in_deck _ _,singleton_subset_iff.mpr (R.in_deck _ _)⟩

omit [Fact (Odd p)] in
lemma cross_sub (t) : R.cross j t ⊆ R.deck :=
  insert_subset_iff.mpr ⟨R.in_deck _ _,singleton_subset_iff.mpr (R.in_deck _ _)⟩

omit [Fact (Odd p)] in
lemma side_sub (t b) : R.side j t b ⊆ R.deck :=
  insert_subset_iff.mpr ⟨R.in_deck _ _,singleton_subset_iff.mpr (R.in_deck _ _)⟩

omit [Fact (Odd p)] in
lemma rail_at (b) (t) :
    atV (R.rail j) (R.v b (j+t)) =
      insert (R.cross j (turn b t)) (if t = 0 then ∅ else {R.side j t b}) := by
  ext e
  constructor
  · intro he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    rcases R.rail_mem _ he with ⟨u,rfl⟩|⟨c,u,hu,rfl⟩
    · have ht := add_left_cancel ((R.cross_mem _ _ _ _).mp hv)
      rw [ht,turn_turn]
      exact mem_insert_self _ _
    obtain ⟨rfl,h⟩ := (R.side_mem _ _ _).mp hv
    have he : t = u ∨ t = -u := h.imp add_left_cancel
      (fun h' => add_left_cancel (h'.trans (sub_eq_add_neg _ _)))
    apply mem_insert_of_mem
    rcases he with rfl|rfl
    · simp [hu]
    · simp [hu,side_flip]
  · intro he
    rcases mem_insert.mp he with rfl|he
    · exact mem_filter.mpr ⟨R.cross_in _ _, (R.cross_mem _ _ _ _).mpr (by rw [turn_turn])⟩
    by_cases ht : t = 0
    · simp [ht] at he
    rw [if_neg ht,mem_singleton] at he
    subst e
    exact mem_filter.mpr ⟨R.side_in _ _ _ ht,(R.side_mem _ _ _).mpr ⟨rfl,.inl rfl⟩⟩

omit [Fact (Odd p)] in
lemma rail_degree (x) (hx : x ∈ R.deck) :
    (atV (R.rail j) x).card + (if x ∈ R.cap j then 1 else 0) = 2 := by
  obtain ⟨b,i,rfl⟩ := R.deck_mem.mp hx
  obtain ⟨t,rfl⟩ : ∃ t, i = j+t := ⟨i-j, by abel⟩
  simp only [rail_at, cap_vertex]
  by_cases ht : t = 0
  · simp [ht]
  · rw [if_neg ht, card_pair R.cross_ne]
    simp [ht]

lemma rail_conn (Q : V → Prop)
    (h : ∀ x y, ({x,y} : Finset V) ∈ R.rail j → Q x → Q y) (x) (hx : x ∈ R.deck)
    (ha : Q x) (y) (hy : y ∈ R.deck) : Q y := by
  let f := fun b t => Q (R.v b (j+t))
  have flip (b) (t) (hf : f b t) : f b (-t) := by
    by_cases ht : t = 0
    · simpa [ht] using hf
    exact h _ _ (by rw [← sub_eq_add_neg]; exact R.side_in j t b ht) hf
  have other (b) (t) (hf : f b t) : f (!b) (1-t) := by
    apply h _ _ _ hf
    have hm := R.cross_in j (turn b t)
    rw [R.cross_swap _ _ b, turn_not, turn_turn] at hm
    exact hm
  obtain ⟨c,i,rfl⟩ := R.deck_mem.mp hx
  have hf : f c (i-j) := by simpa [f] using ha
  have hs : ∀ t, f c t := by
    apply around _ _ hf
    intro t ht
    have := other (!c) _ (flip (!c) _ (other c _ (flip c t ht)))
    rwa [Bool.not_not,show 1 - -(1 - -t) = t+2 by ring] at this
  obtain ⟨b,u,rfl⟩ := R.deck_mem.mp hy
  suffices ∀ t, f b t by simpa [f] using this (u-j)
  by_cases he : b = c
  · exact he ▸ hs
  rw [show b = !c by cases b <;> cases c <;> simp_all only [Bool.not_true,Bool.not_false,
    not_true_eq_false]]
  intro t
  simpa using other c _ (hs (1-t))

/-- Walecki paths in coordinates adapted to the two kinds of matchings. -/
lemma rail_line : Line R.deck (R.cap j) (R.rail j) := by
  refine ⟨R.cap_size _, R.cap_sub _, ?_, ?_, R.rail_degree j, R.rail_conn j⟩
  · intro e he
    rcases R.rail_mem j he with ⟨t,rfl⟩|⟨b,t,ht,rfl⟩
    · exact card_pair (by simp)
    · apply card_pair
      simp only [ne_eq, veq, true_and, sub_eq_add_neg, add_right_inj]
      exact opposite ht
  · intro e he
    rcases R.rail_mem j he with ⟨t,rfl⟩|⟨b,t,ht,rfl⟩
    · exact R.cross_sub _ _
    · exact R.side_sub _ _ _

end CaterpillarPacking.Rails

end

/-! ## 11. Building one more row for even k -/

section

open Finset
namespace CaterpillarPacking
variable {V : Type} [DecidableEq V]

lemma Line.extend {B E : Finset V} {F : Family V} (h : Line B E F)
    {v x y : V} (hv : v ∉ B) (he : E = {x,y}) :
    Line (insert v B) {v,y} (cutIn F {x} v) := by
  subst E
  have hx : x ∈ B := h.sub (by simp)
  have hy : y ∈ B := h.sub (by simp)
  have hyx : x ≠ y := by
    intro hh
    have := h.ends
    simp [hh] at this
  have hn : v ≠ x := (ne_of_mem_of_not_mem hx hv).symm
  have hm : v ≠ y := (ne_of_mem_of_not_mem hy hv).symm
  have ho : ({x} : Finset V) ∉ F := fun hh => by have := h.pair _ hh; simp at this
  have hg : ({v,x} : Finset V) ∉ F := fun hh => hv (h.supp _ hh (by simp))
  have he : cutIn F {x} v = insert {v,x} F := by simp [cutIn,arms,ho]
  refine ⟨card_pair hm, insert_subset_insert _ (singleton_subset_iff.mpr hy),
    cut_pair h.pair (by simp [hn]),cut_supp h.supp (singleton_subset_iff.mpr hx) _, ?_, ?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · rw [cut_new h.supp _ hv]
      simp
    have hzv := ne_of_mem_of_not_mem hz hv
    have hw := h.deg z hz
    have hi : ({v,x} : Finset V) ∉ atV F z := fun h' => hg (mem_filter.mp h').1
    rw [he,atV,filter_insert]
    by_cases hzx : z = x
    · subst z
      rw [if_pos (mem_insert_self _ _)] at hw
      rw [if_pos (show x ∈ ({v,x} : Finset V) by simp),
        card_insert_of_notMem (show ({v,x} : Finset V) ∉ F.filter (x ∈ ·) from hi),
        if_neg (show x ∉ ({v,y} : Finset V) by simp [hzv,hyx]), Nat.add_zero]
      exact hw
    simp [atV,hzx,hzv] at hw ⊢
    exact hw
  · rw [he]
    intro P hp a ha hpa b hb
    have hc := h.conn P (fun a b hab => hp a b (mem_insert_of_mem hab))
    have hpx : P x := by
      rcases mem_insert.mp ha with rfl|ha
      · exact hp _ x (mem_insert_self _ _) hpa
      exact hc _ ha hpa _ hx
    rcases mem_insert.mp hb with rfl|hb
    · exact hp _ _ (by rw [pair_comm]; exact mem_insert_self _ _) hpx
    exact hc _ hx hpx _ hb

lemma cut_apart {B : Finset V} {F G : Family V} {e f : Finset V} {v : V}
    (h : Disjoint F G) (hf : ∀ g ∈ F, g ⊆ B) (hg : ∀ g ∈ G, g ⊆ B)
    (he : Disjoint e f) (hv : v ∉ B) :
    Disjoint (cutIn F e v) (cutIn G f v) := by
  rw [disjoint_left]
  intro g ha hb
  rcases cut_mem ha with ⟨_,ha⟩|⟨x,hx,rfl⟩ <;>
    rcases cut_mem hb with ⟨_,hb⟩|⟨y,hy,hh⟩
  · exact disjoint_left.mp h ha hb
  · subst g
    exact hv (hf _ ha (by simp))
  · exact hv (hg _ hb (by simp))
  rcases pair_cases hh with ⟨_,rfl⟩|⟨rfl,rfl⟩ <;> exact disjoint_left.mp he hx hy

variable {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]

def key (p : ℕ) (b : Bool) : ZMod p := turn b 0

omit [NeZero p] [Fact (Odd p)] [Fact (1 < p)] in
@[simp] lemma key_false : key p false = 0 := rfl
omit [NeZero p] [Fact (Odd p)] [Fact (1 < p)] in
@[simp] lemma key_true : key p true = 1 := by simp [key]

omit [NeZero p] [Fact (Odd p)] in
lemma key_inj : Function.Injective (key p) := by
  intro b c he
  cases b <;> cases c <;> simp_all

namespace Rails
variable (R : Rails p V) (b : Bool) (j : ZMod p)

def hook := if j = 0 then {R.v b j} else R.cross j (key p b)

omit [Fact (1 < p)] [NeZero p] [Fact (Odd p)] in
lemma key_cross : R.cross j (key p b) = {R.v b j,R.v (!b) (j+1)} := by
  rw [R.cross_swap j _ b,turn_not]
  simp [key]

omit [NeZero p] [Fact (Odd p)] in
lemma hook_part : R.hook b j ⊆ R.cross j (key p b) := by
  unfold hook
  rw [key_cross]
  split
  · exact singleton_subset_iff.mpr (by simp)
  exact Subset.rfl

omit [Fact (Odd p)] in
lemma hook_sub : R.hook b j ⊆ R.deck := (R.hook_part b j).trans (R.cross_sub _ _)

omit [NeZero p] [Fact (Odd p)] in
lemma hook_mem : R.v b j ∈ R.hook b j := by
  rw [hook,key_cross]
  split <;> simp

omit [NeZero p] [Fact (Odd p)] in
lemma hook_extra (hj : j ≠ 0) : R.v (!b) (j+1) ∈ R.hook b j := by
  rw [hook, if_neg hj, key_cross]
  simp

omit [Fact (1 < p)] [Fact (Odd p)] in
lemma cross_apart (t : ZMod p) {i j : ZMod p} (hne : i ≠ j) :
    Disjoint (R.cross i t) (R.cross j t) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨c,q,rfl⟩ := R.deck_mem.mp (R.cross_sub _ _ hx)
  exact hne (add_right_cancel (((R.cross_mem _ _ c q).mp hx).symm.trans
    ((R.cross_mem _ _ c q).mp hy)))

omit [Fact (Odd p)] in
lemma hook_apart {i j : ZMod p} (hne : i ≠ j) :
    Disjoint (R.hook b i) (R.hook b j) :=
  Disjoint.mono (R.hook_part _ _) (R.hook_part _ _) (R.cross_apart _ hne)

omit [Fact (1 < p)] in
lemma hook_ne {t : ZMod p} (ht : t ≠ key p b) : R.cross j t ≠ R.hook b j := by
  unfold hook
  split
  · intro h
    have hm := (R.rail_line _).pair _ (R.cross_in j t)
    simp [h] at hm
  exact fun h => ht (R.cross_eq h).2

omit [Fact (1 < p)] in
lemma side_hook (t) (c) (ht : t ≠ 0) : R.side j t c ≠ R.hook b j := by
  unfold hook
  split
  · intro h
    have hm := (R.rail_line _).pair _ (R.side_in j t c ht)
    simp [h] at hm
  exact R.cross_ne.symm

end Rails
end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {V : Type} [DecidableEq V] {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]

/-- The parity adjustment. The two new endpoints take the place of the
endpoints of row zero. The freed edges supply one more row. -/
structure Bridge (p : ℕ) (V : Type) [DecidableEq V] [NeZero p] where
  R : Rails p V
  X : Bool → V
  inj : Function.Injective X
  fresh : ∀ b, X b ∉ R.deck

namespace Bridge
variable (B : Bridge p V) (j : ZMod p) (b : Bool)

def allV := insert (B.X true) (insert (B.X false) B.R.deck)
def pair := ({B.X false, B.X true} : Finset V)
def ends := if j = 0 then B.pair else B.R.cap j
def first := cutIn (B.R.rail j) (B.R.hook false j) (B.X false)
def both := cutIn (B.first j) (B.R.hook true j) (B.X true)
def leg := if j = 0 then B.X b else B.R.v b j
def plank := ({B.leg j b, B.R.v (!b) (j+1)} : Finset V)
def wall := insert B.pair (univ.biUnion fun c => univ.image fun j => B.plank j c)

omit [Fact (Odd p)] [Fact (1 < p)] in
@[simp] lemma xeq {b c} : B.X b = B.X c ↔ b = c := B.inj.eq_iff
omit [Fact (1 < p)] [Fact (Odd p)] in
@[simp] lemma xv {b c i} : B.X b ≠ B.R.v c i :=
  fun e => B.fresh b (e.symm ▸ B.R.in_deck i c)
omit [Fact (1 < p)] [Fact (Odd p)] in
@[simp] lemma vx {b c i} : B.R.v c i ≠ B.X b := B.xv.symm

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma deck_sub : B.R.deck ⊆ B.allV :=
  (subset_insert _ _).trans (subset_insert _ _)

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma x_in : B.X b ∈ B.allV := by cases b <;> simp [allV]
omit [Fact (Odd p)] [Fact (1 < p)] in
lemma v_in : B.R.v b j ∈ B.allV := B.deck_sub (B.R.in_deck _ _)

omit [Fact (1 < p)] [Fact (Odd p)] in
lemma all_mem {x} (h : x ∈ B.allV) :
    (∃ c, B.X c = x) ∨ ∃ c i, B.R.v c i = x := by
  rw [← B.R.deck_mem]
  simp [allV,eq_comm,or_comm,or_assoc] at *
  exact h

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma x_not : B.X true ∉ insert (B.X false) B.R.deck := by simp [B.fresh]

omit [Fact (1 < p)] in
lemma first_line : Line (insert (B.X false) B.R.deck)
    (if j = 0 then {B.X false,B.R.v true 0} else B.R.cap j) (B.first j) := by
  unfold first
  by_cases hj : j = 0
  · subst j
    rw [Rails.hook,if_pos rfl,if_pos rfl]
    exact (B.R.rail_line 0).extend (B.fresh false) rfl
  rw [Rails.hook,if_neg hj,if_neg hj]
  exact (B.R.rail_line j).insert_vertex (B.fresh false) (B.R.cross_in _ _)

lemma both_line : Line B.allV (B.ends j) (B.both j) := by
  have hf := B.first_line j
  unfold both ends
  by_cases hj : j = 0
  · subst j
    rw [if_pos rfl] at hf
    rw [Rails.hook, if_pos rfl,if_pos rfl,pair,pair_comm]
    exact hf.extend B.x_not (pair_comm _ _)
  rw [if_neg hj] at hf
  rw [if_neg hj,Rails.hook,if_neg hj]
  apply hf.insert_vertex B.x_not
  exact cut_old _ (B.R.cross_in _ _) (B.R.hook_ne _ _ (key_inj.ne (by decide)))

lemma both_apart {i j : ZMod p} (hij : i ≠ j) : Disjoint (B.both i) (B.both j) :=
  cut_apart (cut_apart (B.R.rail_apart hij) (B.R.rail_line i).supp (B.R.rail_line j).supp
    (B.R.hook_apart _ hij) (B.fresh false)) (B.first_line i).supp (B.first_line j).supp
    (B.R.hook_apart _ hij) B.x_not

omit [Fact (1 < p)] in
lemma both_cross {t : ZMod p} (h : ∀ c, t ≠ key p c) : B.R.cross j t ∈ B.both j :=
  cut_old _ (cut_old _ (B.R.cross_in _ _) (B.R.hook_ne _ _ (h _))) (B.R.hook_ne _ _ (h _))

omit [Fact (1 < p)] in
lemma both_side {t : ZMod p} (ht : t ≠ 0) : B.R.side j t b ∈ B.both j :=
  cut_old _ (cut_old _ (B.R.side_in _ _ _ ht) (B.R.side_hook _ _ _ _ ht))
    (B.R.side_hook _ _ _ _ ht)

omit [Fact (Odd p)] in
lemma both_arm {y} (hy : y ∈ B.R.hook b j) : ({B.X b,y} : Finset V) ∈ B.both j := by
  cases b
  · refine cut_old _ (arm_in _ hy) ?_
    intro he
    have hm : B.X false ∈ B.R.hook true j := he ▸
      (show B.X false ∈ ({B.X false,y} : Finset V) by simp)
    exact B.fresh _ (B.R.hook_sub _ _ hm)
  · exact arm_in _ hy

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma both_mem {e : Finset V} (h : e ∈ B.both j) :
    (e ∈ B.R.rail j ∧ ∀ c, e ≠ B.R.hook c j) ∨
      ∃ c y, y ∈ B.R.hook c j ∧ ({B.X c,y} : Finset V) = e := by
  rcases cut_mem h with ⟨h1,h⟩|⟨y,hy,h⟩
  · rcases cut_mem h with ⟨h2,h⟩|⟨y,hy,h⟩
    · exact .inl ⟨h,by intro c; cases c; exact h2; exact h1⟩
    · exact .inr ⟨false,y,hy,h⟩
  exact .inr ⟨true,y,hy,h⟩

end Bridge
end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking.Bridge
variable {V : Type} [DecidableEq V] {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]
variable (B : Bridge p V) (j : ZMod p) (b : Bool)

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma plank_in : B.plank j b ∈ B.wall := mem_insert_of_mem
  (mem_biUnion.mpr ⟨b,mem_univ _,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩)

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma bar_in : B.pair ∈ B.wall := mem_insert_self _ _

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma wall_mem {e} (he : e ∈ B.wall) : e = B.pair ∨ ∃ c i, B.plank i c = e := by
  simpa [wall,or_comm] using he

omit [Fact (1 < p)] [Fact (Odd p)] in
lemma plank_cross (hj : j ≠ 0) : B.plank j b = B.R.cross j (key p b) := by
  rw [plank,leg,if_neg hj,Rails.key_cross]

omit [Fact (1 < p)] [Fact (Odd p)] in
lemma plank_x (c) : B.X c ∈ B.plank j b ↔ c = b ∧ j = 0 := by
  unfold plank leg
  split <;> simp_all

omit [Fact (1 < p)] [Fact (Odd p)] in
lemma plank_v (c i) : B.R.v c i ∈ B.plank j b ↔
    (c = b ∧ i = j ∧ j ≠ 0) ∨ (c = !b ∧ i = j+1) := by
  unfold plank leg
  by_cases hj : j = 0 <;> simp [hj]

omit [Fact (1 < p)] [Fact (Odd p)] in
lemma bar_ne : B.pair ≠ B.plank j b := by
  intro he
  have hw : B.R.v (!b) (j+1) ∈ B.pair := by rw [he]; simp [plank]
  simp [pair] at hw

lemma plank_eq {i j : ZMod p} {b c : Bool} (he : B.plank i b = B.plank j c) :
    i = j ∧ b = c := by
  by_cases hi : i = 0
  · have h : B.X b ∈ B.plank j c := he ▸ ((B.plank_x i b b).mpr ⟨rfl,hi⟩)
    exact ⟨hi.trans ((B.plank_x _ _ _).mp h).2.symm, ((B.plank_x _ _ _).mp h).1⟩
  by_cases hj : j = 0
  · have h : B.X c ∈ B.plank i b := he.symm ▸ ((B.plank_x j c c).mpr ⟨rfl,hj⟩)
    exact (hi ((B.plank_x _ _ _).mp h).2).elim
  rw [B.plank_cross i b hi,B.plank_cross j c hj] at he
  exact ⟨(B.R.cross_eq he).1,key_inj (B.R.cross_eq he).2⟩

omit [Fact (1 < p)] [Fact (Odd p)] in
lemma wall_at_x : atV B.wall (B.X b) = {B.pair, B.plank 0 b} := by
  ext e
  constructor
  · intro he
    obtain ⟨he,hx⟩ := mem_filter.mp he
    rcases B.wall_mem he with rfl|⟨c,i,rfl⟩
    · exact mem_insert_self _ _
    obtain ⟨rfl,rfl⟩ := (B.plank_x _ _ _).mp hx
    simp
  · intro he
    rcases mem_insert.mp he with rfl|he
    · exact mem_filter.mpr ⟨B.bar_in,by cases b <;> simp [pair]⟩
    rw [mem_singleton] at he
    subst e
    exact mem_filter.mpr ⟨B.plank_in _ _,(B.plank_x _ _ _).mpr ⟨rfl,rfl⟩⟩

omit [Fact (1 < p)] [Fact (Odd p)] in
lemma wall_at_v : atV B.wall (B.R.v b j) =
    insert (B.plank (j-1) (!b)) (if j = 0 then ∅ else {B.plank j b}) := by
  ext e
  constructor
  · intro he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    rcases B.wall_mem he with rfl|⟨c,i,rfl⟩
    · simp [pair] at hv
    rcases (B.plank_v _ _ _ _).mp hv with ⟨rfl,rfl,h⟩|⟨rfl,rfl⟩
    · simp [h]
    simp
  · intro he
    rcases mem_insert.mp he with rfl|he
    · exact mem_filter.mpr ⟨B.plank_in _ _,(B.plank_v _ _ _ _).mpr (.inr (by simp))⟩
    by_cases hj : j = 0
    · simp [hj] at he
    rw [if_neg hj,mem_singleton] at he
    subst e
    exact mem_filter.mpr ⟨B.plank_in _ _,(B.plank_v _ _ _ _).mpr (.inl ⟨rfl,rfl,hj⟩)⟩

lemma wall_deg (x) (h : x ∈ B.allV) :
    (atV B.wall x).card + (if x ∈ B.R.cap 0 then 1 else 0) = 2 := by
  rcases B.all_mem h with ⟨b,rfl⟩|⟨b,j,rfl⟩
  · rw [wall_at_x,card_pair (B.bar_ne _ _)]
    simp [Rails.cap]
  · simp only [wall_at_v,Rails.cap_vertex]
    by_cases hj : j = 0
    · simp [hj]
    rw [if_neg hj,card_pair]
    · simp [hj]
    exact fun he => (show (!b) ≠ b by cases b <;> decide) (B.plank_eq he).2

lemma wall_apart : Disjoint (B.both j) B.wall := by
  rw [disjoint_left]
  intro e he hw
  rcases B.both_mem j he with ⟨hf,hn⟩|⟨c,y,hy,rfl⟩
  · rcases B.wall_mem hw with rfl|⟨b,i,rfl⟩
    · exact B.fresh false ((B.R.rail_line j).supp _ hf (mem_insert_self _ _))
    by_cases hi : i = 0
    · exact B.fresh b ((B.R.rail_line j).supp _ hf ((B.plank_x _ _ _).mpr ⟨rfl,hi⟩))
    rw [B.plank_cross _ _ hi] at hf hn
    by_cases hij : i = j
    · subst i
      exact hn b (by rw [Rails.hook, if_neg hi])
    exact disjoint_left.mp (B.R.rail_apart hij) (B.R.cross_in i _) hf
  have hv := B.R.hook_sub c j hy
  rcases B.wall_mem hw with hw|⟨b,i,hw⟩
  · rcases pair_cases hw with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact B.fresh _ hv
  have hx := (B.plank_x i b c).mp (hw.symm ▸
    (show B.X c ∈ ({B.X c,y} : Finset V) by simp))
  obtain ⟨rfl,rfl⟩ := hx
  simp [plank,leg] at hw
  rcases pair_cases hw with ⟨_,he⟩|⟨he,_⟩
  · subst y
    rw [Rails.hook,Rails.key_cross] at hy
    split at hy <;> simp_all
  · exact B.fresh _ (he.symm ▸ hv)

end CaterpillarPacking.Bridge

end

section

open Finset
namespace CaterpillarPacking.Bridge
variable {V : Type} [DecidableEq V] {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]
variable (B : Bridge p V)

omit [Fact (1 < p)] [Fact (Odd p)] in
lemma wall_reach (Q : V → Prop)
    (h : ∀ x y, ({x,y} : Finset V) ∈ B.wall → Q x → Q y)
    (ha : Q (B.X false)) (y : V) (hy : y ∈ B.allV) : Q y := by
  have hx (b) : Q (B.X b) := by
    cases b
    · exact ha
    · exact h _ _ B.bar_in ha
  have hv (m : ℕ) (hm : m < p) (b) : Q (B.R.v b ((m : ZMod p) + 1)) := by
    induction m generalizing b with
    | zero =>
      have hw := h _ _ (B.plank_in 0 (!b))
      simpa [leg] using hw (by simpa [leg] using hx (!b))
    | succ m ih =>
      have hn : (↑(m+1 : ℕ) : ZMod p) ≠ 0 :=
        fun he => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hm
          ((ZMod.natCast_eq_zero_iff _ _).mp he)
      have hw := h _ _ (B.plank_in (↑(m+1 : ℕ)) (!b))
      rw [Bool.not_not] at hw
      apply hw
      rw [leg, if_neg hn, Nat.cast_succ]
      exact ih (by omega) _
  rcases B.all_mem hy with ⟨b,rfl⟩|⟨b,j,rfl⟩
  · exact hx b
  simpa using hv (j-1).val (ZMod.val_lt _) b

lemma wall_line : Line B.allV (B.R.cap 0) B.wall := by
  refine ⟨B.R.cap_size _, (B.R.cap_sub _).trans B.deck_sub, ?_, ?_, B.wall_deg, ?_⟩
  · intro e he
    rcases B.wall_mem he with rfl|⟨b,i,rfl⟩
    · exact card_pair (by simp)
    · apply card_pair
      unfold leg
      split <;> simp
  · intro e he
    rcases B.wall_mem he with rfl|⟨b,i,rfl⟩
    · exact insert_subset_iff.mpr ⟨B.x_in _,singleton_subset_iff.mpr (B.x_in _)⟩
    refine insert_subset_iff.mpr ⟨?_,singleton_subset_iff.mpr (B.v_in _ _)⟩
    unfold leg
    split
    · exact B.x_in _
    · exact B.v_in _ _
  · intro Q h a ha hq
    apply B.wall_reach Q h
    by_contra hn
    apply B.wall_reach (fun z => ¬Q z) _ hn a ha hq
    exact fun x y he hx hy => hx (h y x (by rwa [pair_comm]) hy)

end CaterpillarPacking.Bridge

end

/-! ## 12. Preserving the supply of edges -/

section

open Finset
namespace CaterpillarPacking
variable {V I : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]
  {D : Plan I V}

def age (D : Plan I V) (S : Finset V) := S.card - D.anchor.card

/-- An odd cyclic system of ordinary rows and, optionally, one extra row. -/
structure Board (D : Plan I V) (p : ℕ) [NeZero p] where
  R : Rails p V
  row : ZMod p ↪ I
  X : Bool → V
  base : R.deck ⊆ D.anchor
  size : Fintype.card I = p ∨ Fintype.card I = p+1
  cap : ∀ j, Fintype.card I = p ∨ j ≠ 0 → D.ends (row j) = R.cap j
  extra : Fintype.card I ≠ p → ∀ b, X b ∈ D.anchor ∧ X b ∉ R.deck
  sep : Fintype.card I ≠ p → Function.Injective X
  outer : ∀ i, (∀ j, row j ≠ i) → Fintype.card I ≠ p
  uniq : ∀ i k, (∀ j, row j ≠ i) → (∀ j, row j ≠ k) → i = k

namespace Board
variable (B : Board D p) (P : I → Family V) (S : Finset V)
def outerRow (i : I) := ∀ j, B.row j ≠ i
def blank (_B : Board D p) : Finset (ZMod p) :=
  if Fintype.card I = p then univ else univ \ {0,1}
def pure (F : Family V) := inside F B.R.deckᶜ
def stock := ∀ i, B.outerRow i → age D S + 1 ≤ (B.pure (P i)).card
def spoke (j : ZMod p) (v : V) :=
  ∃ z ∉ B.R.deck, ({z,v} : Finset V) ∈ P (B.row j)
def room (j : ZMod p) (v : V) :=
  B.spoke P j v ∨ (B.pure (P (B.row j))).Nonempty
def active (t : ZMod p) (o : Option I) :=
  ∀ j, o ≠ some (B.row j) → ∀ b, B.room P j (B.R.v b (j+turn b t))
def free (t : ZMod p) := ∀ j, B.R.cross j t ∈ P (B.row j)
def lane (d : ZMod p) := ∀ j c, B.R.side j d c ∈ P (B.row j)
def bar := ({B.X false,B.X true} : Finset V)
def tip (b : Bool) := ({B.X b,B.R.v (!b) 1} : Finset V)
def wired := Fintype.card I ≠ p → ∀ b j v, v ∈ B.R.hook b j →
    ({B.X b,v} : Finset V) ∈ P (B.row j)

def young :=
  B.wired P ∧ ∀ i, B.outerRow i → (∀ b, B.tip b ∈ P i) ∧
    (age D S = 0 → B.bar ∈ P i) ∧
    (age D S = 1 → ∀ b, ∃ e ∈ B.pure (P i), B.X b ∉ e)

def keys := Fintype.card I ≠ p → ∀ b j v, v ∈ B.R.hook b j → B.spoke P j v

/-- The ordinary rows can change while the reserve on the extra row grows. -/
structure Ready (B : Board D p) (S : Finset V) (P : I → Family V) : Prop
    extends Stage D S P where
  reserve : B.stock P S
  arms : B.keys P
  first : age D S ≤ 1 → B.young P S

def supported (T : Finset (ZMod p)) (E : Finset (ZMod p)) :=
  (∀ t ∈ T, B.free P t) ∧
  (∀ t ∉ T, ∃ o, B.active P t o) ∧
  (∀ d ∈ E, B.lane P d)

omit [Fintype V] [Fact (Odd p)] [Fact (1 < p)] in
lemma blank_mem (t : ZMod p) : t ∈ B.blank ↔ Fintype.card I = p ∨ (∀ c, t ≠ key p c) := by
  unfold blank
  by_cases h : Fintype.card I = p <;> simp [h]

omit [Fintype V] [Fact (Odd p)] in
lemma blank_size : B.blank.card + 2 * Fintype.card I = 3*p := by
  unfold blank
  split
  · rw [card_univ,ZMod.card]; omega
  · have := B.size
    rw [card_sdiff_of_subset (subset_univ _),card_pair zero_ne_one,card_univ,ZMod.card]
    have : 1 < p := Fact.out
    omega

omit [Fintype V] [Fact (1 < p)] [Fact (Odd p)] in
lemma extra_ne (h : Fintype.card I ≠ p) (b c) (i) : B.X b ≠ B.R.v c i :=
  fun hh => (B.extra h b).2 (hh.symm ▸ B.R.in_deck _ _)

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma keys_active (h : B.keys P) (t : ZMod p) (ht : t ∉ B.blank) :
    B.active P t (some (B.row 0)) := by
  rw [B.blank_mem, not_or, not_forall] at ht
  obtain ⟨hk,b,hb⟩ := ht
  rw [not_not] at hb
  subst t
  intro j hj c
  have hn : j ≠ 0 := fun he => hj (by rw [he])
  refine .inl (h hk b j _ ?_)
  rw [Rails.hook,if_neg hn,Rails.cross_mem]

end Board

omit [Fintype I] [Fintype V] in
lemma age_add {S : Finset V} {x : V} (hs : D.anchor ⊆ S) (hx : x ∉ S) :
    age D (insert x S) = age D S + 1 := by
  have := card_le_card hs
  unfold age
  rw [card_insert_of_notMem hx]
  omega

omit [Fintype V] in
lemma cut_growth {F : Family V} {A S e : Finset V} {x : V}
    (h : LF F) (hs : ∀ g ∈ F, g ⊆ S) (he : e ∈ F) (hx : x ∉ S) (ha : x ∈ A)
    (hn : ∃ z ∈ e, z ∈ A) :
    (inside F A).card + 1 ≤ (inside (cutIn F e x) A).card := by
  let L := inside F A
  let U := (L.erase e) ∪ arms x (e ∩ A)
  have hu : U ⊆ inside (cutIn F e x) A := by
    intro g hg
    rcases mem_union.mp hg with hg|hg
    · obtain ⟨hg,hm⟩ := mem_erase.mp hg
      exact mem_filter.mpr ⟨cut_old x (mem_filter.mp hm).1 hg, (mem_filter.mp hm).2⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
    exact mem_filter.mpr ⟨arm_in _ (mem_inter.mp hy).1,
      insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr (mem_inter.mp hy).2⟩⟩
  have hd : Disjoint (L.erase e) (arms x (e ∩ A)) := by
    rw [disjoint_left]
    intro g h1 h2
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h2
    exact hx (hs _ (mem_filter.mp (mem_erase.mp h1).2).1 (by simp))
  have ha' : (arms x (e ∩ A)).card = (e ∩ A).card := by
    apply card_image_of_injective
    intro y z hyz
    rcases pair_cases hyz with h'|h'
    · exact h'.2
    · exact h'.2.trans h'.1
  apply le_trans _ (card_le_card hu)
  rw [show U = _ from rfl,card_union_of_disjoint hd,ha']
  by_cases hm : e ∈ L
  · rw [inter_eq_left.mpr (mem_filter.mp hm).2,h.edge _ he]
    have := card_erase_add_one hm
    change L.card + 1 ≤ _
    omega
  rw [erase_eq_of_notMem hm]
  obtain ⟨z,hz,hza⟩ := hn
  exact Nat.add_le_add_left (card_pos.mpr ⟨z,mem_inter.mpr ⟨hz,hza⟩⟩) _

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking.Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] {D : Plan I V} (B : Board D p) (P : I → Family V)
  (x : V) (M : ZMod p → Finset V)

def onRow (j : ZMod p) := D.omitRow x ≠ some (B.row j)
def regular := ∀ i, B.outerRow i → D.omitRow x ≠ some i

structure Draw : Prop where
  good : ∀ j, B.onRow x j → M j ∈ P (B.row j)
  spare : ∀ j, B.onRow x j → D.omitRow x ≠ none → D.parent x ∉ M j
  apart : ∀ j k, B.onRow x j → B.onRow x k → j ≠ k → Disjoint (M j) (M k)

def liftable (S : Finset V) := ∀ i, B.outerRow i → ∃ e ∈ P i,
    (∃ y ∈ e, y ∉ B.R.deck) ∧ (D.omitRow x ≠ none → D.parent x ∉ e) ∧
    (∀ j, B.onRow x j → Disjoint e (M j)) ∧
    (age D S = 0 → e = B.bar ∧ ∀ j, B.onRow x j → M j ⊆ B.R.deck)

def acts (Q : I → Family V) := ∀ j, Q (B.row j) =
  if D.omitRow x = some (B.row j) then P (B.row j) else cutIn (P (B.row j)) (M j) x

variable {B P x M} {Q : I → Family V} {S : Finset V}

omit [Fintype V] in
lemma cases_row (B : Board D p) (i : I) : (∃ j, B.row j = i) ∨ B.outerRow i := by
  by_cases h : ∃ j, B.row j = i
  · exact .inl h
  exact .inr fun j hj => h ⟨j,hj⟩

omit [Fintype V] in
lemma Draw.global (h : B.Draw P x M) (hl : B.liftable P x M S) :
    ∃ L : I → Finset V, Move D P x L ∧ (∀ j, L (B.row j) = M j) ∧
      ∀ i, B.outerRow i → (∃ y ∈ L i, y ∉ B.R.deck) ∧
        (age D S = 0 → L i = B.bar ∧ ∀ j, B.onRow x j → M j ⊆ B.R.deck) := by
  classical
  have hw (i) : ∃ e, (∀ j, B.row j = i → e = M j) ∧
      (B.outerRow i → e ∈ P i ∧ (∃ y ∈ e, y ∉ B.R.deck) ∧
      (D.omitRow x ≠ none → D.parent x ∉ e) ∧
      (∀ j, B.onRow x j → Disjoint e (M j)) ∧
      (age D S = 0 → e = B.bar ∧ ∀ j, B.onRow x j → M j ⊆ B.R.deck)) := by
    rcases B.cases_row i with ⟨j,rfl⟩|hi
    · exact ⟨M j,fun k hk => congrArg M (B.row.injective hk).symm, fun hh => (hh j rfl).elim⟩
    · obtain ⟨e,he,ha⟩ := hl i hi
      exact ⟨e,fun j hj => (hi j hj).elim,fun _ => ⟨he,ha⟩⟩
  choose L hL using hw
  have hm (j) := (hL _).1 j rfl
  refine ⟨L,⟨?_,?_,?_⟩,hm,fun i hi => ⟨((hL i).2 hi).2.1, ((hL i).2 hi).2.2.2.2⟩⟩
  · intro i hi
    rcases B.cases_row i with ⟨j,rfl⟩|ho
    · rw [hm]; exact h.good _ hi
    exact ((hL i).2 ho).1
  · intro i hi hp
    rcases B.cases_row i with ⟨j,rfl⟩|ho
    · rw [hm]; exact h.spare _ hi hp
    exact ((hL i).2 ho).2.2.1 hp
  · intro i k hi hk hik
    rcases B.cases_row i with ⟨j,rfl⟩|ho <;>
      rcases B.cases_row k with ⟨l,rfl⟩|ht
    · rw [hm,hm]
      exact h.apart _ _ hi hk (fun he => hik (congrArg _ he))
    · rw [hm]
      exact (((hL _).2 ht).2.2.2.1 _ hi).symm
    · rw [hm]
      exact ((hL _).2 ho).2.2.2.1 _ hk
    · exact (hik (B.uniq _ _ ho ht)).elim

omit [Fintype V] in
lemma acts.keep (a : B.acts P x M Q) {j} {e} (he : e ∈ P (B.row j))
    (hne : B.onRow x j → e ≠ M j) : e ∈ Q (B.row j) := by
  rw [a]
  split
  · exact he
  · exact cut_old x he (hne ‹_›)

omit [Fintype V] in
lemma acts.arm (a : B.acts P x M Q) {j} (hj : B.onRow x j) {y} (hy : y ∈ M j) :
    ({x,y} : Finset V) ∈ Q (B.row j) := by
  rw [a j,if_neg hj]
  exact arm_in _ hy

omit [Fintype V] in
lemma acts.spoke (a : B.acts P x M Q) (hx : x ∉ B.R.deck) {j v}
    (hs : B.spoke P j v) : B.spoke Q j v := by
  obtain ⟨y,hy,hm⟩ := hs
  by_cases he : B.onRow x j ∧ ({y,v} : Finset V) = M j
  · exact ⟨x,hx,a.arm he.1 (by rw [← he.2];simp)⟩
  exact ⟨y,hy,a.keep hm (fun h e => he ⟨h,e⟩)⟩

lemma acts.pure (a : B.acts P x M Q) (hx : x ∉ B.R.deck) {j}
    (hj : B.onRow x j) (hm : ∃ z ∈ M j, z ∉ B.R.deck) :
    (B.pure (Q (B.row j))).Nonempty := by
  obtain ⟨z,hz,hzn⟩ := hm
  exact ⟨{x,z},mem_filter.mpr ⟨a.arm hj hz,insert_subset_iff.mpr
    ⟨mem_compl.mpr hx,singleton_subset_iff.mpr (mem_compl.mpr hzn)⟩⟩⟩

lemma acts.room (a : B.acts P x M Q) (s : Stage D S P) (hx : x ∉ B.R.deck) {j v}
    (h : B.room P j v) : B.room Q j v := by
  rcases h with h|⟨e,he⟩
  · exact .inl (a.spoke hx h)
  right
  by_cases hm : B.onRow x j ∧ e = M j
  · have hee : e.Nonempty := card_pos.mp (by
      rw [(s.path _).pair e (mem_filter.mp he).1]; decide)
    obtain ⟨z,hz⟩ := hee
    exact a.pure hx hm.1 ⟨z,hm.2 ▸ hz,mem_compl.mp ((mem_filter.mp he).2 hz)⟩
  exact ⟨e,mem_filter.mpr ⟨a.keep (mem_filter.mp he).1 (fun h e => hm ⟨h,e⟩),
    (mem_filter.mp he).2⟩⟩

end CaterpillarPacking.Board

end

section

open Finset
namespace CaterpillarPacking.Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)] {D : Plan I V} {B : Board D p} {P Q : I → Family V}
  {x : V} {M : ZMod p → Finset V} {S : Finset V}

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Ready.fresh (h : B.Ready S P) (hx : x ∉ S) : x ∉ B.R.deck :=
  fun hh => hx (h.base (B.base hh))

omit [Fact (1 < p)] [Fact (Odd p)] in
lemma Ready.advance (h : B.Ready S P) (hx : x ∉ S) (hl : D.live S x) (hr : B.regular x)
    (hd : B.Draw P x M) (he : B.liftable P x M S) :
    ∃ Q, B.Ready (insert x S) Q ∧ B.acts P x M Q := by
  obtain ⟨L,hm,heq,ho⟩ := hd.global he
  let Q := CaterpillarPacking.advance D P x L
  have a : B.acts P x M Q := by intro j; simp [Q,CaterpillarPacking.advance,heq]
  have hf := h.fresh hx
  have hn := age_add h.base hx
  refine ⟨Q,⟨h.toStage.add hx hl hm, ?_, ?_, ?_⟩, a⟩
  · intro i hi
    have ht := hr _ hi
    obtain ⟨y,hy,hyn⟩ := (ho i hi).1
    rw [hn,show Q i = cutIn (P i) (L i) x by simp [Q,CaterpillarPacking.advance,ht]]
    exact (Nat.add_le_add_right (h.reserve i hi) _).trans
      (cut_growth (h.path i).forest (fun _ => h.supp i) (hm.good i ht) hx (mem_compl.mpr hf)
        ⟨y,hy,mem_compl.mpr hyn⟩)
  · exact fun hk b j v hv => a.spoke hf (h.arms hk b j v hv)
  · intro hw
    have hz : age D S = 0 := by omega
    obtain ⟨hwire,htip⟩ := h.first (by omega)
    constructor
    · intro hk b j v hv
      refine a.keep (hwire hk b j v hv) ?_
      intro hj he'
      have hi : ∃ i, B.outerRow i := by
        by_contra! hall
        have hs : Function.Surjective B.row := by
          intro i
          by_contra hm
          exact hall i (fun j e => hm ⟨j,e⟩)
        have he' := Fintype.card_congr (Equiv.ofBijective B.row ⟨B.row.injective,hs⟩)
        rw [ZMod.card] at he'
        exact hk he'.symm
      obtain ⟨i,hi⟩ := hi
      have hsub := ((ho i hi).2 hz).2 j hj
      rw [← he'] at hsub
      exact (B.extra hk b).2 (hsub (mem_insert_self _ _))
    intro i hi
    have hk := B.outer i hi
    have hb := ((ho i hi).2 hz).1
    refine ⟨?_,fun he' => by omega,?_⟩
    · intro b
      refine advance_keep ((htip i hi).1 b) ?_
      intro _ he'
      have hm : B.R.v (!b) 1 ∈ B.bar := by rw [← hb, ← he']; simp [tip]
      rcases mem_insert.mp hm with hh|hh
      · exact B.extra_ne hk _ _ _ hh.symm
      · exact B.extra_ne hk _ _ _ (mem_singleton.mp hh).symm
    intro _ b
    have hh : B.X (!b) ∈ L i := by rw [hb]; cases b <;> simp [bar]
    refine ⟨{x,B.X (!b)}, mem_filter.mpr ⟨advance_arm (hr i hi) hh, insert_subset_iff.mpr
      ⟨mem_compl.mpr hf,singleton_subset_iff.mpr (mem_compl.mpr (B.extra hk _).2)⟩⟩, ?_⟩
    have hn' := ne_of_mem_of_not_mem (h.base (B.extra hk b).1) hx
    have hn'' := B.sep hk |>.ne (show b ≠ !b by cases b <;> decide)
    simp [hn',hn'']

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma acts.active (a : B.acts P x M Q) (h : B.Ready S P) (hx : x ∉ S) {t o}
    (ht : B.active P t o) : B.active Q t o :=
  fun j hj b => a.room h.toStage (h.fresh hx) (ht j hj b)

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Ready.avoid (h : B.Ready S P) (i : I) (hi : B.outerRow i) (f : Finset V)
    (hc : f.card * 2 ≤ age D S) :
    ∃ e ∈ B.pure (P i), Disjoint e f := by
  have bound (t : Finset V) : (B.pure (P i)).card ≤
      (inside (B.pure (P i)) tᶜ).card + t.card * 2 := by
    induction t using Finset.induction_on with
    | empty => simp [inside_full]
    | @insert v t hv ih =>
      have hw := ((h.path i).forest.sub (show B.pure (P i) ⊆ P i from filter_subset _ _)).erase tᶜ v
      rw [card_insert_of_notMem hv, show (insert v t)ᶜ = tᶜ.erase v by ext z; simp]
      omega
  have hm := bound f
  have hw := h.reserve i hi
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (inside (B.pure (P i)) fᶜ).card by omega)
  obtain ⟨he,hs⟩ := mem_filter.mp he
  exact ⟨e,he,disjoint_left.mpr fun _ hy => mem_compl.mp (hs hy)⟩

end CaterpillarPacking.Board

end

section

open Finset
namespace CaterpillarPacking.Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)] {D : Plan I V}
  (B : Board D p) (P : I → Family V) (S : Finset V)

def cheap (f : Finset V) :=
  Fintype.card I = p ∨ 2*f.card ≤ age D S ∨ (1 ≤ age D S ∧ ∃ b, f = {B.X b})

def feasible (x : V) := D.omitRow x = none ∨ D.parent x ∈ B.R.deck ∨ B.cheap S {D.parent x}

def patch (j : ZMod p) (y : V) :=
  ∃ e ∈ P (B.row j), (∃ z ∈ e, z ∉ B.R.deck) ∧ ∃ f, B.cheap S f ∧
    Disjoint f B.R.deck ∧ e ⊆ insert y f

variable {B P S} {x : V} {M : ZMod p → Finset V} {j : ZMod p} {v : V}

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Ready.low (h : B.Ready S P) {f : Finset V} (hf : B.cheap S f)
    (hp : D.omitRow x ≠ none → D.parent x ∉ B.R.deck → D.parent x ∈ f)
    (hm : ∀ j, B.onRow x j → ∀ z ∈ M j, z ∉ B.R.deck → z ∈ f) :
    B.liftable P x M S := by
  intro i hi
  have hk := B.outer _ hi
  obtain ⟨e,he,hd,ha⟩ : ∃ e ∈ B.pure (P i), Disjoint e f ∧
      (age D S = 0 → e = B.bar ∧ f = ∅) := by
    by_cases h0 : age D S = 0
    · have hfc : f = ∅ := card_eq_zero.mp (by unfold cheap at hf; omega)
      have hb : B.bar ⊆ B.R.deckᶜ := insert_subset_iff.mpr ⟨mem_compl.mpr (B.extra hk _).2,
        singleton_subset_iff.mpr (mem_compl.mpr (B.extra hk _).2)⟩
      exact ⟨B.bar,mem_filter.mpr ⟨((h.first (by omega)).2 i hi).2.1 h0,hb⟩,
        by simp [hfc],fun _ => ⟨rfl,hfc⟩⟩
    by_cases h2 : 2*f.card ≤ age D S
    · obtain ⟨e,he,hd⟩ := h.avoid i hi f (by omega)
      exact ⟨e,he,hd,fun hw => (h0 hw).elim⟩
    obtain ⟨_,b,rfl⟩ := (hf.resolve_left hk).resolve_left h2
    rw [card_singleton] at h2
    obtain ⟨e,he,hb⟩ := ((h.first (by omega)).2 i hi).2.2 (by omega) b
    exact ⟨e,he,by simp [hb],fun hw => (h0 hw).elim⟩
  obtain ⟨he,hs⟩ := mem_filter.mp he
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < e.card by rw [(h.path i).pair _ he]; decide)
  refine ⟨e,he,⟨z,hz,mem_compl.mp (hs hz)⟩, ?_, ?_, ?_⟩
  · intro hn he'
    exact disjoint_left.mp hd he' (hp hn (mem_compl.mp (hs he')))
  · intro j hj
    exact disjoint_left.mpr fun y hy hy' =>
      disjoint_left.mp hd hy (hm j hj y hy' (mem_compl.mp (hs hy)))
  · intro h0
    refine ⟨(ha h0).1,fun j hj y hy => ?_⟩
    by_contra hn
    have := hm j hj y hy hn
    rw [(ha h0).2] at this
    exact notMem_empty _ this

omit [Fintype V] [Fact (Odd p)] [Fact (1 < p)] in
lemma cheap_one (B : Board D p) (S : Finset V) (h : Fintype.card I = p ∨ 2 ≤ age D S) (v : V) :
    B.cheap S {v} :=
  h.imp_right fun h' => .inl (by simpa using h')

omit [Fintype V] [Fact (Odd p)] [Fact (1 < p)] in
lemma patch_arm {u : V} (h : ({u,v} : Finset V) ∈ P (B.row j))
    (hu : u ∉ B.R.deck) (hc : B.cheap S {u}) : B.patch P S j v :=
  ⟨{u,v}, h, ⟨u,mem_insert_self _ _,hu⟩, {u}, hc, by simp [hu], by rw [pair_comm]⟩

omit [Fintype V] [Fact (Odd p)] [Fact (1 < p)] in
lemma patch_spoke (hs : B.spoke P j v) (ha : Fintype.card I = p ∨ 2 ≤ age D S) :
    B.patch P S j v := by
  obtain ⟨u,hu,h⟩ := hs
  exact patch_arm h hu (cheap_one _ _ ha _)

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Ready.patch_room (h : B.Ready S P) (hs : B.room P j v)
    (ha : Fintype.card I = p ∨ 4 ≤ age D S) : B.patch P S j v := by
  rcases hs with hs|⟨e,he⟩
  · exact patch_spoke hs (ha.imp_right (by omega))
  obtain ⟨he,hw⟩ := mem_filter.mp he
  have hc := (h.path _).pair _ he
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < e.card by omega)
  exact ⟨e, he, ⟨u,hu,mem_compl.mp (hw hu)⟩, e,
    ha.imp_right (fun _ => .inl (by omega)), disjoint_left.mpr fun _ h' => mem_compl.mp (hw h'),
    subset_insert _ _⟩

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Ready.patch_key (h : B.Ready S P) (hk : Fintype.card I ≠ p) (ha : 1 ≤ age D S)
    (b : Bool) (hv : v ∈ B.R.hook b j) : B.patch P S j v := by
  by_cases h2 : 2 ≤ age D S
  · exact patch_spoke (h.arms hk _ _ _ hv) (.inr h2)
  exact patch_arm ((h.first (by omega)).1 hk b _ _ hv) (B.extra hk b).2 (.inr (.inr ⟨ha,b,rfl⟩))

end CaterpillarPacking.Board

end

section

open Finset
namespace CaterpillarPacking.Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)] {D : Plan I V}
  (B : Board D p) (P : I → Family V) (S : Finset V) (x : V) (N : ZMod p → Finset V)

/-- A prescribed choice in each ordinary row, with only a possible parent conflict. -/
structure Pattern : Prop where
  good : ∀ j, B.onRow x j → N j ∈ P (B.row j)
  deck : ∀ j, B.onRow x j → N j ⊆ B.R.deck
  apart : ∀ j k, B.onRow x j → B.onRow x k → j ≠ k → Disjoint (N j) (N k)

def clear := ∀ j, B.onRow x j → D.omitRow x ≠ none → D.parent x ∉ N j

def usable := ∃ M, B.Draw P x M ∧ B.liftable P x M S ∧
  ∀ j, B.onRow x j → M j = N j ∨ (D.parent x ∈ N j ∧ ∃ z ∈ M j, z ∉ B.R.deck)

variable {B P S x N} {j : ZMod p} {v : V}

omit [Fintype V] [Fact (Odd p)] [Fact (1 < p)] in
lemma Pattern.clear_out (h : B.Pattern P x N)
    (hn : D.omitRow x = none ∨ D.parent x ∉ B.R.deck) : B.clear x N :=
  fun i hi ho he => hn.resolve_left ho (h.deck i hi he)

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Pattern.direct (h : B.Pattern P x N) (r : B.Ready S P)
    (hc : B.clear x N) (hf : B.feasible S x) : B.usable P S x N := by
  refine ⟨N,⟨h.good,hc,h.apart⟩,?_,fun _ _ => .inl rfl⟩
  rcases hf with hf|hf|hf
  · exact r.low (f := ∅) (.inr (.inl (by simp))) (fun he => (he hf).elim)
      (fun i hi _ hy hn => (hn (h.deck i hi hy)).elim)
  · exact r.low (f := ∅) (.inr (.inl (by simp))) (fun _ he => (he hf).elim)
      (fun i hi _ hy hn => (hn (h.deck i hi hy)).elim)
  exact r.low hf (fun _ _ => mem_singleton_self _) (fun i hi _ hy hn => (hn (h.deck i hi hy)).elim)

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Pattern.repair (h : B.Pattern P x N) (r : B.Ready S P) (hj : B.onRow x j)
    (hp : D.parent x ∈ N j)
    (hv : v ∈ B.R.deck) (hfree : ∀ k, B.onRow x k → v ∉ N k)
    (hw : B.patch P S j v) : B.usable P S x N := by
  obtain ⟨e,he,hn,f,hc,hd,hsub⟩ := hw
  let M := Function.update N j e
  have hm : M j = e := Function.update_self ..
  have ho (k) (hk : k ≠ j) : M k = N k := Function.update_of_ne hk ..
  have hd' (k) (hk : B.onRow x k) : Disjoint e (N k) := by
    rw [disjoint_left]
    intro z hz h'
    rcases mem_insert.mp (hsub hz) with rfl|hz
    · exact hfree k hk h'
    exact disjoint_left.mp hd hz (h.deck k hk h')
  refine ⟨M,⟨?_,?_,?_⟩,r.low hc ?_ ?_,?_⟩
  · intro k hk
    by_cases he' : k = j
    · subst k; rwa [hm]
    rw [ho _ he']
    exact h.good _ hk
  · intro k hk _ h'
    by_cases he' : k = j
    · subst k; rw [hm] at h'
      exact disjoint_left.mp (hd' _ hj) h' hp
    rw [ho _ he'] at h'
    exact disjoint_left.mp (h.apart _ _ hk hj he') h' hp
  · intro k l hk hl hkl
    by_cases hk' : k = j
    · subst k; rw [hm,ho _ hkl.symm]
      exact hd' _ hl
    by_cases hl' : l = j
    · subst l; rw [hm,ho _ hk']
      exact (hd' _ hk).symm
    rw [ho _ hk',ho _ hl']
    exact h.apart _ _ hk hl hkl
  · exact fun _ hz => (hz (h.deck _ hj hp)).elim
  · intro k hk z hz hm'
    by_cases hk' : k = j
    · subst k; rw [hm] at hz
      exact (mem_insert.mp (hsub hz)).resolve_left (ne_of_mem_of_not_mem hv hm').symm
    rw [ho _ hk'] at hz
    exact (hm' (h.deck _ hk hz)).elim
  intro k _
  by_cases hk' : k = j
  · subst k; rw [hm]; exact .inr ⟨hp,hn⟩
  exact .inl (ho _ hk')

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Pattern.tip (h : B.Pattern P x N) (r : B.Ready S P)
    (h1 : age D S = 1) (hc : B.clear x N)
    (b : Bool) (hp : D.parent x ∉ B.tip b)
    (hf : ∀ j, B.onRow x j → B.R.v (!b) 1 ∉ N j) : B.usable P S x N := by
  refine ⟨N,⟨h.good,hc,h.apart⟩,?_,fun _ _ => .inl rfl⟩
  intro i hi
  have hk := B.outer i hi
  have hx := (B.extra hk b).2
  refine ⟨B.tip b, ((r.first h1.le).2 i hi).1 b, ⟨B.X b,mem_insert_self _ _,hx⟩,
    fun _ => hp, ?_,fun h0 => by omega⟩
  intro j hj
  rw [Board.tip, disjoint_insert_left,disjoint_singleton_left]
  exact ⟨fun he => hx (h.deck _ hj he),hf _ hj⟩

end CaterpillarPacking.Board

end

section

open Finset
namespace CaterpillarPacking.Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)] {D : Plan I V}
  (B : Board D p) (P Q : I → Family V) (S : Finset V) (x : V) (t : ZMod p)
  (T E : Finset (ZMod p))

def strip := fun j => B.R.cross j t
def strong (o : Option I) :=
  ∀ j, o ≠ some (B.row j) → ∀ b, B.spoke P j (B.R.v b (j+turn b t))

structure Hand : Prop extends B.Ready S P where
  supply : B.supported P T E

/-- Earlier guarantees stay in force, even if their witnessing edges are split. -/
structure Improves : Prop where
  active : ∀ t o, B.active P t o → B.active Q t o
  strong : ∀ t o, B.strong P t o → B.strong Q t o

variable {B P Q S x t T E} {A : I → Family V}

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Improves.refl : B.Improves P P := ⟨fun _ _ h => h,fun _ _ h => h⟩

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Improves.trans (h : B.Improves P Q) (g : B.Improves Q A) : B.Improves P A :=
  ⟨fun t o ha => g.active t o (h.active t o ha), fun t o ha => g.strong t o (h.strong t o ha)⟩

omit [Fact (1 < p)] [Fact (Odd p)] in
lemma Hand.pattern (h : B.Hand P S T E) (x) (ht : t ∈ T) : B.Pattern P x (B.strip t) := by
  refine ⟨fun j _ => h.supply.1 t ht j, fun _ _ => B.R.cross_sub _ _, ?_⟩
  intro j k _ _ hj
  exact B.R.cross_apart _ hj

omit [Fact (1 < p)] in
lemma Hand.enter (h : B.Hand P S T E) (hx : x ∉ S) (hl : D.live S x) (hr : B.regular x)
    (hu : B.usable P S x (B.strip t)) :
    ∃ Q, B.Hand Q (insert x S) (T.erase t) E ∧ B.Improves P Q ∧
      B.active Q t (D.omitRow x) ∧
      ((∀ j, B.onRow x j → D.parent x ∉ B.strip t j) → B.strong Q t (D.omitRow x)) := by
  obtain ⟨M,hd,he,ho⟩ := hu
  obtain ⟨Q,r,a⟩ := h.toReady.advance hx hl hr hd he
  have hfx := h.toReady.fresh hx
  have imp : B.Improves P Q := ⟨fun _ _ => a.active h.toReady hx, fun _ _ hs j hj b =>
    a.spoke hfx (hs j hj b)⟩
  have hw (j) (hj : B.onRow x j) (hm : M j = B.strip t j) (b) :
      B.spoke Q j (B.R.v b (j+turn b t)) :=
    ⟨x,hfx,a.arm hj (by rw [hm,strip,Rails.cross_mem])⟩
  have ha : B.active Q t (D.omitRow x) := by
    intro j hj b
    rcases ho j hj with hm|⟨_,hm⟩
    · exact .inl (hw j hj hm b)
    exact .inr (a.pure hfx hj hm)
  have hk (j) (e) (hm : e ∈ P (B.row j)) (hb : e ⊆ B.R.deck)
      (hn : e ≠ B.strip t j) : e ∈ Q (B.row j) := by
    apply a.keep hm
    intro hj h'
    rcases ho j hj with hi|⟨_,z,hz,hzz⟩
    · exact hn (h'.trans hi)
    exact hzz (hb (h'.symm ▸ hz))
  refine ⟨Q,⟨r,?_,?_,?_⟩,imp,ha,?_⟩
  · intro s hs j
    obtain ⟨hn,hs⟩ := mem_erase.mp hs
    exact hk j _ (h.supply.1 _ hs _) (B.R.cross_sub _ _)
      (fun h' => hn (B.R.cross_eq h').2)
  · intro s hs
    by_cases hst : s = t
    · subst s; exact ⟨_,ha⟩
    obtain ⟨o,h'⟩ := h.supply.2.1 s (fun hw => hs (mem_erase.mpr ⟨hst,hw⟩))
    exact ⟨o,imp.active _ _ h'⟩
  · intro d hd j b
    exact hk j _ (h.supply.2.2 _ hd _ _) (B.R.side_sub _ _ _) B.R.cross_ne.symm
  intro hn j hj b
  exact hw j hj ((ho j hj).resolve_right fun h' => hn j hj h'.1) b

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Ready.none_strip (h : B.Ready S P) (x : V) (t : ZMod p)
    (hf : B.free P t) (hn : D.omitRow x = none) : B.usable P S x (B.strip t) := by
  have a : B.Pattern P x (B.strip t) :=
    ⟨fun j _ => hf j, fun _ _ => B.R.cross_sub _ _, fun _ _ _ _ => B.R.cross_apart _⟩
  exact a.direct h (a.clear_out (.inl hn)) (.inl hn)

end CaterpillarPacking.Board

end

/-! ## 13. Preferred positions and their substitutes -/

section

open Finset
namespace CaterpillarPacking
variable {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]

/-- For an anchor parent, q is the unique position that already leaves
the parent uncovered when the edge of the omitted row r is discarded. -/
structure Ticket (p : ℕ) where
  b : Bool
  r : ZMod p
  q : ZMod p

namespace Ticket
variable (a : Ticket p) (t : ZMod p)

def loc := a.r + turn a.b a.q
def clash := a.loc - turn a.b t

omit [NeZero p] [Fact (Odd p)] [Fact (1 < p)] in
@[simp] lemma own : a.clash a.q = a.r := by simp [clash,loc]
omit [Fact (1 < p)] [NeZero p] [Fact (Odd p)] in
lemma clash_inj : Function.Injective a.clash := by
  intro t u he
  apply turn_inj a.b
  unfold clash at he
  linear_combination -he

omit [Fact (1 < p)] [NeZero p] [Fact (Odd p)] in
lemma clash_eq : a.clash t = a.r ↔ t = a.q := by
  rw [← a.own, a.clash_inj.eq_iff]

omit [NeZero p] [Fact (Odd p)] [Fact (1 < p)] in
lemma at_clash : a.loc = a.clash t + turn a.b t := by simp [clash]

omit [Fact (1 < p)] [NeZero p] [Fact (Odd p)] in
lemma spare_opp :
    a.r + turn (!a.b) t = a.clash t + turn (!a.b) a.q := by
  rw [turn_not, turn_not, clash,loc]
  abel

omit [NeZero p] [Fact (Odd p)] [Fact (1 < p)] in
lemma spare_same :
    a.r + turn a.b t = a.clash t + turn a.b (2*t-a.q) := by
  rw [clash,loc]
  cases a.b <;> simp only [turn_false,turn_true] <;> ring

omit [Fact (1 < p)] [NeZero p] in
lemma swap {a d : Ticket p} {t : ZMod p} (hb : a.b = d.b) (hq : a.q = d.q)
    (h1 : a.clash t = d.r) (h2 : d.clash t = a.r) : t = a.q := by
  rw [clash,loc,hb,hq] at h1
  rw [clash,loc] at h2
  rw [hq]
  apply turn_inj d.b
  apply twice
  linear_combination -h1 - h2

omit [NeZero p] [Fact (Odd p)] [Fact (1 < p)] in
lemma distinct {a d : Ticket p} {t : ZMod p} (hb : a.b = d.b) (hq : a.q = d.q)
    (he : a.clash t = d.clash t) : a.r = d.r := by
  unfold clash loc at he
  rw [hb,hq] at he
  linear_combination he

end Ticket

namespace Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {D : Plan I V} (B : Board D p) (x : V) (a : Ticket p)

def named := D.omitRow x = some (B.row a.r) ∧ D.parent x = B.R.v a.b a.loc
def hard := ∃ a : Ticket p, B.named x a ∧ a.q ∈ B.blank

variable {B x a} {P : I → Family V} {S : Finset V} {t : ZMod p} {T E : Finset (ZMod p)}

omit [Fact (1 < p)] [Fintype V] [Fact (Odd p)] in
lemma ticket {b : Bool} {i r : ZMod p} (he : D.omitRow x = some (B.row r))
    (hp : D.parent x = B.R.v b i) :
    B.named x ⟨b,r,turn b (i-r)⟩ := by
  exact ⟨he,by simp [hp,Ticket.loc]⟩

omit [Fact (1 < p)] [Fintype V] [Fact (Odd p)] in
lemma named.unique {a d : Ticket p} (ha : B.named x a) (hd : B.named x d) : a = d := by
  obtain ⟨b,r,t⟩ := a
  obtain ⟨c,s,u⟩ := d
  obtain ⟨hb,hi⟩ := B.R.inj (ha.2.symm.trans hd.2)
  have hr := B.row.injective (Option.some.inj (ha.1.symm.trans hd.1))
  simp only [Ticket.loc] at hi
  change b = c at hb
  change r = s at hr
  subst c s
  have := turn_inj b (add_left_cancel hi)
  subst u
  rfl

omit [Fact (Odd p)] [Fact (1 < p)] [Fintype V] in
lemma named.on (ha : B.named x a) (j) : B.onRow x j ↔ j ≠ a.r := by
  simp [onRow,ha.1,ne_comm]

omit [Fact (1 < p)] [Fintype V] [Fact (Odd p)] in
lemma named.conflict (ha : B.named x a) (j t) :
    D.parent x ∈ B.strip t j ↔ j = a.clash t := by
  rw [ha.2,strip,Rails.cross_mem,Ticket.clash,eq_sub_iff_add_eq,eq_comm]

omit [Fact (1 < p)] [Fintype V] [Fact (Odd p)] in
lemma named.skip (ha : B.named x a) : ∀ j, B.onRow x j → D.parent x ∉ B.strip a.q j := by
  intro j hj
  rw [ha.conflict,a.own]
  exact (ha.on _).mp hj

omit [Fact (1 < p)] [Fact (Odd p)] in
lemma named.direct (ha : B.named x a) (h : B.Hand P S T E) (ht : a.q ∈ T) :
    B.usable P S x (B.strip a.q) :=
  (h.pattern x ht).direct h.toReady (fun j hj _ => ha.skip j hj)
    (.inr (.inl (ha.2.symm ▸ B.R.in_deck _ _)))

omit [Fact (1 < p)] [Fintype V] [Fact (Odd p)] in
lemma named.spare (ha : B.named x a) (t : ZMod p) (c : Bool) :
    ∀ k, B.onRow x k → B.R.v c (a.r + turn c t) ∉ B.strip t k := by
  intro k hk
  rw [strip,Rails.cross_mem]
  exact fun he => (ha.on k).mp hk (add_right_cancel he).symm

omit [Fact (1 < p)] [Fact (Odd p)] in
lemma named.patch (ha : B.named x a) (h : B.Hand P S T E) (ht : t ∈ T)
    (hq : t ≠ a.q) (c : Bool)
    (hp : B.patch P S (a.clash t) (B.R.v c (a.r + turn c t))) :
    B.usable P S x (B.strip t) :=
  (h.pattern x ht).repair h.toReady ((ha.on _).mpr (mt (a.clash_eq t).mp hq))
    ((ha.conflict _ _).mpr rfl) (B.R.in_deck _ _) (ha.spare _ _) hp

omit [Fact (1 < p)] [Fact (Odd p)] in
lemma named.reuse (ha : B.named x a) (h : B.Hand P S T E) (ht : t ∈ T)
    (hs : Fintype.card I = p ∨ 2 ≤ age D S)
    {o : Option I} (hrep : B.strong P a.q o) (hok : o ≠ some (B.row (a.clash t))) :
    B.usable P S x (B.strip t) := by
  by_cases ht' : t = a.q
  · subst t; exact ha.direct h ht
  apply ha.patch h ht ht' (!a.b)
  rw [a.spare_opp]
  exact patch_spoke (hrep _ hok _) hs

omit [Fact (Odd p)] in
lemma named.key_slot (ha : B.named x a) (h : B.Hand P S T E) (ht : t ∈ T)
    (hT : T ⊆ B.blank) (hs : 1 ≤ age D S) (hq : a.q ∉ B.blank) :
    B.usable P S x (B.strip t) := by
  have ht' := ne_of_mem_of_not_mem (hT ht) hq
  rw [B.blank_mem,not_or,not_forall] at hq
  obtain ⟨hk,c,hc⟩ := hq
  rw [not_not] at hc
  apply ha.patch h ht ht' (!a.b)
  rw [a.spare_opp,hc]
  apply h.toReady.patch_key hk hs c
  by_cases hj : a.clash t = 0
  · have hh : (!a.b) = c := by
      by_contra hn
      have hbc : a.b = c := (show ∀ d e : Bool, (!d) ≠ e → d = e by decide) a.b c hn
      have hcap : a.r ≠ 0 := fun hr => mt (a.clash_eq t).mp ht' (hj.trans hr.symm)
      apply (D.notLeaf x _ ha.1).1
      rw [B.cap a.r (.inr hcap),ha.2,Rails.cap_vertex,Ticket.loc,hc,← hbc]
      simp [CaterpillarPacking.key]
    rw [hh,CaterpillarPacking.key,turn_turn,add_zero]
    exact B.R.hook_mem _ _
  rw [Rails.hook,if_neg hj,Rails.cross_mem]

omit [Fact (Odd p)] in
lemma named.via_key (ha : B.named x a) (h : B.Hand P S T E) (ht : t ∈ T)
    (hk : Fintype.card I ≠ p) (hs : 1 ≤ age D S)
    (hi : 2*t - a.q = key p a.b) : B.usable P S x (B.strip t) := by
  by_cases ht' : t = a.q
  · subst t; exact ha.direct h ht
  apply ha.patch h ht ht' a.b
  rw [a.spare_same,hi,CaterpillarPacking.key,turn_turn,add_zero]
  exact h.toReady.patch_key hk hs _ (B.R.hook_mem _ _)

end Board
end CaterpillarPacking

end

/-! ## 14. Alternating sides and choosing the sign -/

section

open Finset
namespace CaterpillarPacking
variable {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]
  {d r i j : ZMod p}

/-- Arrange the rows after the omission in steps of 2d, alternating the sides. -/
def phase (r d j : ZMod p) := (j-r)*(2*d)⁻¹
def bank (r d j : ZMod p) := decide ((phase r d j).val % 2 = 1)
def offset (b : Bool) (d : ZMod p) : ZMod p := if b then -d else d

omit [Fact (1 < p)] [NeZero p] in
lemma phase_spec (hd : IsUnit d) (r j : ZMod p) :
    phase r d j * (2*d) = j-r := by
  rw [phase,mul_assoc,ZMod.inv_mul_of_unit _ (unit_two.mul hd),mul_one]

omit [Fact (1 < p)] [NeZero p] in
lemma phase_ne (hd : IsUnit d) (hj : j ≠ r) : phase r d j ≠ 0 := by
  intro h
  have := phase_spec hd r j
  rw [h,zero_mul] at this
  exact hj (sub_eq_zero.mp this.symm)

lemma parity_flip {a b : ℕ} (h : ¬(a % 2 = 1 ↔ b % 2 = 1)) :
    decide (a%2 = 1) ≠ decide (b%2 = 1) := by
  intro he
  apply h
  rw [← decide_eq_true_iff (p := a%2 = 1),he,decide_eq_true_iff]

omit [Fact (1 < p)] in
lemma bank_neg (hd : IsUnit d) (hj : j ≠ r) : bank r (-d) j ≠ bank r d j := by
  have h1 : phase r (-d) j = -phase r d j := by
    apply (unit_two.mul hd.neg).mul_right_cancel
    rw [phase_spec hd.neg,mul_neg,neg_mul,mul_neg,neg_neg,phase_spec hd]
  unfold bank
  rw [h1,ZMod.neg_val,if_neg (phase_ne hd hj)]
  have := (phase r d j).val_lt
  have : p % 2 = 1 := Nat.odd_iff.mp Fact.out
  apply parity_flip
  omega

lemma bank_shift (hd : IsUnit d) (hj : j ≠ r) (he : j = i+2*d) :
    bank r d i ≠ bank r d j := by
  have h1 : phase r d j = phase r d i + 1 := by
    apply (unit_two.mul hd).mul_right_cancel
    rw [phase_spec hd,add_mul,phase_spec hd,one_mul,he]
    abel
  have hi := (phase r d i).val_lt
  have h2 : (phase r d i).val + (1 : ZMod p).val < p := by
    rw [ZMod.val_one]
    by_contra! hg
    have h0 : phase r d j = 0 := by
      rw [h1, ← ZMod.natCast_zmod_val (phase r d i),← Nat.cast_succ,
        show (phase r d i).val.succ = p by omega]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    exact phase_ne hd hj h0
  unfold bank
  rw [h1,ZMod.val_add_of_lt h2,ZMod.val_one]
  apply parity_flip
  omega

omit [NeZero p] in
lemma bank_next (hd : IsUnit d) (r) : bank r d (r + 2*d) = true := by
  simp [bank,phase,ZMod.mul_inv_of_unit _ (unit_two.mul hd),ZMod.val_one]

lemma bank_prev (hd : IsUnit d) (r) : bank r d (r - 2*d) = false := by
  have hn : r + 2 * -d ≠ r := by
    simpa using (unit_two.mul hd.neg).ne_zero
  have := bank_neg hd hn
  rw [bank_next hd.neg, mul_neg, ← sub_eq_add_neg] at this
  exact Bool.eq_false_of_not_eq_true (Ne.symm this)

/-- Distinct active rows never use the same point on the same side. -/
lemma bank_apart (hd : IsUnit d) (hi : i ≠ r) (hj : j ≠ r) (hij : i ≠ j)
    (hb : bank r d i = bank r d j) (u : ZMod p) (hu : u = i+d ∨ u = i-d)
    (hv : u = j+d ∨ u = j-d) : False := by
  rcases hu with rfl|rfl <;> rcases hv with he|he
  · exact hij (add_right_cancel he)
  · exact bank_shift hd hj (by linear_combination -he) hb
  · exact bank_shift hd hi (by linear_combination he) hb.symm
  · exact hij (by linear_combination he)

lemma bank_hole (hd : IsUnit d) (hj : j ≠ r) (b : Bool) (hb : b = bank r d j) :
    ¬(r+offset b d = j+d ∨ r+offset b d = j-d) := by
  cases b
  · change ¬(r+d = j+d ∨ r+d = j-d)
    rintro (he|he)
    · exact hj (add_right_cancel he).symm
    · rw [show j = r+2*d by linear_combination -he, bank_next hd] at hb
      contradiction
  · change ¬(r + -d = j+d ∨ r + -d = j-d)
    rintro (he|he)
    · rw [show j = r-2*d by linear_combination -he, bank_prev hd] at hb
      contradiction
    · exact hj (by linear_combination -he)

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking.Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)] {D : Plan I V}
  (B : Board D p) (r d : ZMod p)

def band := fun j => B.R.side j d (bank r d j)
def hole (c : Bool) := B.R.v c (r+offset c d)
variable {B r d} {P : I → Family V} {S : Finset V} {x : V} {E : Finset (ZMod p)}

omit [Fintype V] [Fact (1 < p)] [Fact (Odd p)] in
lemma lane_neg (hd : B.lane P d) : B.lane P (-d) := fun j c => by
  rw [Rails.side_flip]
  exact hd _ _

omit [Fintype V] [Fact (Odd p)] [Fact (1 < p)] in
lemma active_row (ho : D.omitRow x = some (B.row r)) (j) : B.onRow x j ↔ j ≠ r := by
  simp [onRow,ho,ne_comm]

omit [Fintype V] in
lemma band_pattern (ho : D.omitRow x = some (B.row r)) (hd : IsUnit d) (hl : B.lane P d) :
    B.Pattern P x (B.band r d) := by
  refine ⟨fun j _ => hl j _, fun _ _ => B.R.side_sub _ _ _, ?_⟩
  intro j k hj hk hjk
  rw [disjoint_left]
  intro z hz hy
  obtain ⟨b,i,rfl⟩ := B.R.deck_mem.mp (B.R.side_sub _ _ _ hz)
  obtain ⟨hb,hi⟩ := (B.R.side_mem _ _ _).mp hz
  obtain ⟨hc,hi'⟩ := (B.R.side_mem _ _ _).mp hy
  exact bank_apart hd ((active_row ho j).mp hj) ((active_row ho k).mp hk)
    hjk (hb.symm.trans hc) i hi hi'

omit [Fintype V] in
lemma hole_free (B : Board D p) (r) (hd : IsUnit d) (b j) (hj : j ≠ r) :
    B.hole r d b ∉ B.band r d j := by
  rw [hole,band,Rails.side_mem]
  exact fun ⟨hb,hh⟩ => bank_hole hd hj _ hb hh

lemma band_hole (h : B.Ready S P) (ho : D.omitRow x = some (B.row r)) (hd : IsUnit d)
    (hl : B.lane P d) (b) (hp : D.parent x = B.hole r d b) : B.usable P S x (B.band r d) := by
  refine (band_pattern ho hd hl).direct h ?_ (.inr (.inl (hp.symm ▸ B.R.in_deck _ _)))
  intro j hj _
  rw [hp]
  exact B.hole_free _ hd b j ((active_row ho _).mp hj)

lemma band_patch (h : B.Ready S P) (ho : D.omitRow x = some (B.row r)) (hd : IsUnit d)
    (hl : B.lane P d) (j) (hj : B.onRow x j) (hp : D.parent x ∈ B.band r d j)
    (b) (hw : B.patch P S j (B.hole r d b)) : B.usable P S x (B.band r d) :=
  (band_pattern ho hd hl).repair h hj hp (B.R.in_deck _ _)
    (fun k hk => B.hole_free _ hd b k ((active_row ho _).mp hk)) hw

omit [Fintype V] [Fact (1 < p)] in
lemma both_hits (hd : IsUnit d) {b : Bool} {j k i : ZMod p} (r : ZMod p)
    (hj : j ≠ r) (hk : k ≠ r)
    (ha : B.R.v b i ∈ B.band r d j) (hb : B.R.v b i ∈ B.band r (-d) k) :
    j ≠ k ∧ ∃ c t, B.hole r d c = B.R.v c (j + turn c t) ∧
      B.hole r (-d) c = B.R.v c (k + turn c t) := by
  rw [band,Rails.side_mem] at ha hb
  have hne : j ≠ k := by
    intro h
    subst k
    exact bank_neg hd hj (hb.1.symm.trans ha.1)
  refine ⟨hne,?_⟩
  rcases ha.2 with h1|h1 <;> rcases hb.2 with h2|h2
  · refine ⟨true, 1 + i - r, ?_, ?_⟩ <;>
      simp only [hole,offset,turn_true,if_true,Rails.veq,true_and]
    · linear_combination h1
    · linear_combination h2
  · exact (hne (by linear_combination -h1 + h2)).elim
  · exact (hne (by linear_combination -h1 + h2)).elim
  · refine ⟨false, r-i, ?_, ?_⟩ <;>
      simp only [hole,offset,turn_false,Bool.false_eq_true,if_false,Rails.veq,true_and]
    · linear_combination h1
    · linear_combination h2

/-- A sign change keeps the repair position and exchanges the two
possible conflicting rows. No position is missing in both rows. -/
lemma band_use (h : B.Hand P S ∅ E) (ho : D.omitRow x = some (B.row r)) (hd : IsUnit d)
    (he : d ∈ E) (hs : Fintype.card I = p ∨ 4 ≤ age D S) :
    B.usable P S x (B.band r d) ∨ B.usable P S x (B.band r (-d)) := by
  have hl := h.supply.2.2 d he
  have hf : B.feasible S x :=
    .inr (.inr (cheap_one _ _ (hs.imp_right (by omega)) _))
  by_cases h1 : B.clear x (B.band r d)
  · exact .inl ((band_pattern ho hd hl).direct h.toReady h1 hf)
  by_cases h2 : B.clear x (B.band r (-d))
  · exact .inr ((band_pattern ho hd.neg (lane_neg hl)).direct h.toReady h2 hf)
  unfold clear at h1 h2
  push Not at h1 h2
  obtain ⟨j,hj,_,h1⟩ := h1
  obtain ⟨k,hk,_,h2⟩ := h2
  obtain ⟨b,i,hp⟩ := B.R.deck_mem.mp ((band_pattern ho hd hl).deck _ hj h1)
  obtain ⟨hne,c,t,ha,hb⟩ := both_hits (B := B) (b := b) (i := i) hd r
    ((active_row ho j).mp hj) ((active_row ho k).mp hk) (by rwa [hp]) (by rwa [hp])
  obtain ⟨o,hg⟩ := h.supply.2.1 t (notMem_empty _)
  by_cases h' : o = some (B.row j)
  · right
    apply band_patch h.toReady ho hd.neg (lane_neg hl) k hk h2 c
    rw [hb]
    exact h.toReady.patch_room (hg k (by simp [h',hne]) _) hs
  left
  apply band_patch h.toReady ho hd hl j hj h1 c
  rw [ha]
  exact h.toReady.patch_room (hg j h' _) hs

end CaterpillarPacking.Board

end

section

open Finset
namespace CaterpillarPacking
variable {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]

def distances (p : ℕ) : Finset ℕ :=
  if p < 5 then {1} else if p < 7 then {1,2} else if p < 11 then {1,2,4} else {1,2,4,8}

def directions (p : ℕ) : Finset (ZMod p) := (distances p).image (Nat.cast : ℕ → ZMod p)

omit [NeZero p] [Fact (Odd p)] in
lemma dist_bound {i : ℕ} (hi : i ∈ distances p) : i < p := by
  have ho : 1 < p := Fact.out
  unfold distances at hi
  split_ifs at hi <;> simp at hi <;> omega

omit [NeZero p] [Fact (1 < p)] in
lemma dist_pair {i j : ℕ} (hi : i ∈ distances p) (hj : j ∈ distances p) (hne : i ≠ j) :
    0 < i+j ∧ i+j < 2*p ∧ i+j ≠ p := by
  have hp : p%2 = 1 := Nat.odd_iff.mp Fact.out
  unfold distances at hi hj
  split_ifs at * <;> simp at hi hj <;> omega

omit [Fact (1 < p)] [NeZero p] in
lemma dir_unit (d : ZMod p) (hd : d ∈ directions p) : IsUnit d := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  have hu : i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 8 := by
    unfold distances at hi
    split_ifs at hi <;> simp at hi <;> omega
  rcases hu with rfl|rfl|rfl|rfl
  · exact_mod_cast (isUnit_one : IsUnit (1 : ZMod p))
  · simpa using (unit_two : IsUnit (2 : ZMod p))
  · norm_num
    convert (unit_two (p := p)).pow 2 using 1
    ring
  · norm_num
    convert (unit_two (p := p)).pow 3 using 1
    ring

omit [NeZero p] [Fact (1 < p)] in
lemma dir_apart {d e : ZMod p} (hd : d ∈ directions p) (he : e ∈ directions p)
    (hn : e ≠ d) : e ≠ -d := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  obtain ⟨hp,hl,hp'⟩ := dist_pair hi hj (fun h => hn (by rw [h]))
  intro h
  have he : (↑(i+j) : ZMod p) = 0 := by rw [Nat.cast_add,h,add_neg_cancel]
  obtain ⟨u,hu⟩ := (ZMod.natCast_eq_zero_iff _ _).mp he
  rcases u with _|_|u
  · simp at hu; omega
  · simp at hu; omega
  · have := Nat.mul_le_mul_left p (show 2 ≤ u+1+1 by omega)
    omega

omit [NeZero p] [Fact (Odd p)] in
lemma dir_size : (directions p).card = (distances p).card := by
  refine card_image_of_injOn ?_
  intro i hi j hj he
  have := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt (dist_bound hi), ZMod.val_natCast_of_lt (dist_bound hj)] at this

omit [NeZero p] in
lemma dir_enough {k : ℕ} (hn : k = p ∨ (k = p+1 ∧ 5 ≤ p)) :
    3*k + threshold k ≤ 3*p + (directions p).card + 2 := by
  rw [dir_size]
  have hp : p%2 = 1 := Nat.odd_iff.mp Fact.out
  have ht : ({1,2,4,8} : Finset ℕ).card = 4 := by decide
  have hu : ({1,2,4} : Finset ℕ).card = 3 := by decide
  have hv : ({1,2} : Finset ℕ).card = 2 := by decide
  unfold threshold distances
  split_ifs <;> simp only [ht,hu,hv,card_singleton] <;> omega

def Complete (E : Finset (ZMod p)) :=
  ∀ z : ZMod p, z ≠ 0 → ∃ d ∈ E, z = d ∨ z = -d

lemma dir_complete (hp : p = 5) : Complete (directions p) := by
  subst p
  unfold Complete directions distances
  decide

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking.Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)] {D : Plan I V}
  {B : Board D p} {x : V} {E : Finset (ZMod p)}
  {r d u : ZMod p} {P : I → Family V} {S : Finset V}

lemma band_same (h : B.Ready S P) (ho : D.omitRow x = some (B.row r)) (hd : IsUnit d)
    (hl : B.lane P d) (b) (hp : D.parent x = B.R.v b r)
    (hk : Fintype.card I ≠ p) (hs : 1 ≤ age D S) :
    B.usable P S x (B.band r d) := by
  by_cases hn : B.clear x (B.band r d)
  · exact (band_pattern ho hd hl).direct h hn (.inr (.inl (hp.symm ▸ B.R.in_deck _ _)))
  unfold clear at hn
  push Not at hn
  obtain ⟨j,hj,_,hv⟩ := hn
  have he := hv
  rw [hp,band,Rails.side_mem] at he
  rcases he.2 with he|he
  · apply band_patch h ho hd hl j hj hv true
    rw [hole, show r+offset true d = j by change r + -d = j; linear_combination he]
    exact h.patch_key hk hs _ (B.R.hook_mem _ _)
  · apply band_patch h ho hd hl j hj hv false
    rw [hole, show r+offset false d = j by change r + d = j; linear_combination he]
    exact h.patch_key hk hs _ (B.R.hook_mem _ _)

/-- For five ordinary rows the entire set of distances is available at
the first such step. Choose a distance leaving the parent in a hole. -/
lemma choose_band (h : B.Hand P S ∅ E) (ho : D.omitRow x = some (B.row r))
    (hs : E ⊆ directions p) (he : E.Nonempty)
    (hb : Fintype.card I = p ∨ 4 ≤ age D S ∨ (2 ≤ age D S ∧ Complete E)) :
    ∃ d ∈ E, ∃ u, (u = d ∨ u = -d) ∧ B.usable P S x (B.band r u) := by
  obtain ⟨d,hd⟩ := he
  have hu := dir_unit d (hs hd)
  have hl := h.supply.2.2 d hd
  by_cases hk : Fintype.card I = p ∨ 4 ≤ age D S
  · rcases band_use h ho hu hd hk with ha|ha
    · exact ⟨d,hd,d,.inl rfl,ha⟩
    · exact ⟨d,hd,-d,.inr rfl,ha⟩
  rw [not_or] at hk
  obtain ⟨ha,hc⟩ := (hb.resolve_left hk.1).resolve_left hk.2
  by_cases hp : D.parent x ∈ B.R.deck
  · obtain ⟨b,i,hi⟩ := B.R.deck_mem.mp hp
    by_cases hir : i = r
    · subst i
      exact ⟨d,hd,d,.inl rfl,band_same h.toReady ho hu hl b hi.symm hk.1 (by omega)⟩
    let u := offset b (i-r)
    have hn : u ≠ 0 := by cases b <;> simp [u,offset,sub_ne_zero.mpr hir,sub_ne_zero.mpr (Ne.symm hir)]
    obtain ⟨e,he,heu⟩ := hc u hn
    have hut : IsUnit u ∧ B.lane P u := by
      have ht := dir_unit e (hs he)
      have hf := h.supply.2.2 e he
      rcases heu with h'|h' <;> rw [h']
      · exact ⟨ht,hf⟩
      · exact ⟨ht.neg,lane_neg hf⟩
    refine ⟨e,he,u,heu,band_hole h.toReady ho hut.1 hut.2 b ?_⟩
    rw [← hi]
    cases b <;> simp [hole,u,offset]
  have ht := band_pattern ho hu hl
  exact ⟨d,hd,d,.inl rfl,ht.direct h.toReady (ht.clear_out (.inr hp))
    (.inr (.inr (cheap_one _ _ (.inr ha) _)))⟩

lemma Hand.secondary (h : B.Hand P S ∅ E) (hx : x ∉ S) (hl : D.live S x)
    (ho : D.omitRow x = some (B.row r)) (hs : E ⊆ directions p)
    (he : E.Nonempty)
    (hb : Fintype.card I = p ∨ 4 ≤ age D S ∨ (2 ≤ age D S ∧ Complete E)) :
    ∃ d ∈ E, ∃ Q, B.Hand Q (insert x S) ∅ (E.erase d) := by
  obtain ⟨d,hd,u,hu,hus⟩ := choose_band h ho hs he hb
  obtain ⟨M,hm,ha,hb'⟩ := hus
  have hr : B.regular x := fun i hi he' => hi r (Option.some.inj (ho.symm.trans he'))
  obtain ⟨Q,hq,a⟩ := h.toReady.advance hx hl hr hm ha
  refine ⟨d,hd,Q,hq,by simp,?_,?_⟩
  · intro t ht
    obtain ⟨o,hw⟩ := h.supply.2.1 _ ht
    exact ⟨o,a.active h.toReady hx hw⟩
  intro v hv j b
  obtain ⟨hne,hv⟩ := mem_erase.mp hv
  apply a.keep (h.supply.2.2 v hv j b)
  intro hj h'
  rcases hb' j hj with hm'|⟨_,z,hz,hz'⟩
  · have ht := (B.R.side_eq (b := b) (c := bank r u j) (t := v) (u := u) (j := j)
      (k := j) (h'.trans hm')).2.2
    have hneg := dir_apart (hs hd) (hs hv) hne
    rcases hu with rfl|rfl <;> simp [hne,hneg] at ht
  · exact hz' (B.R.side_sub _ _ _ (h'.symm ▸ hz))

end CaterpillarPacking.Board

end

/-! ## 15. Reserving the extra row -/

section

open Finset
namespace CaterpillarPacking
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {D : Plan I V} {W S : Finset V} {P : I → Family V}

structure Frame (D : Plan I V) (W : Finset V) : Prop where
  base : D.anchor ⊆ W
  closed : ∀ x ∈ W, D.live W x
  normal : D.normal W
  top : W = univ ∨ D.late W

lemma Frame.done (h : Frame D W) (hs : Stage D W P) : D.packed := by
  rcases h.top with he|hl
  · exact ⟨P,he ▸ hs⟩
  exact hs.finish hl h.normal

lemma Frame.step (h : Frame D W) (hb : D.anchor ⊆ S) (hsub : S ⊆ W) (hne : S ≠ W) :
    ∃ x ∈ W, x ∉ S ∧ D.live S x := by
  obtain ⟨y,hy,hy'⟩ := exists_of_ssubset (show S ⊂ W from
    ⟨hsub,fun hh => hne (Subset.antisymm hsub hh)⟩)
  obtain ⟨x,hx,hm⟩ := exists_min_image (W \ S) D.order ⟨y,mem_sdiff.mpr ⟨hy,hy'⟩⟩
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  refine ⟨x,hx,hn,?_⟩
  cases he : D.omitRow x with
  | none => exact .inl he
  | some i =>
    right
    by_contra h'
    have h1 := (h.closed x hx).resolve_left (by simp [he])
    have h2 := (D.lt x i he).resolve_left (fun h => h' (hb h))
    exact h2.not_ge (hm _ (mem_sdiff.mpr ⟨h1,h'⟩))

omit [Fintype V] in
lemma Plan.spread (hb : D.anchor ⊆ W) (hw : ∀ i, ∃ x ∈ W, D.omitRow x = some i)
    (i : I) : (D.gone W i).card + 3*Fintype.card I ≤ W.card + 1 := by
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint (D.gone W) := by
    intro a _ b _ hab
    exact disjoint_left.mpr fun {_} hx hy => hab
      (Option.some.inj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  have hs : univ.biUnion (D.gone W) ⊆ W \ D.anchor := by
    intro x hx
    obtain ⟨a,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨hm,he⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hm,fun ha => by simp [D.anchorNone x ha] at he⟩
  have h1 := card_le_card hs
  rw [card_biUnion hd, ← sum_erase_add _ _ (mem_univ i)] at h1
  have h2 : (univ.erase i).card * 1 ≤ ∑ j ∈ univ.erase i, (D.gone W j).card := by
    rw [← sum_const_nat (s := univ.erase i) (m := 1) (f := fun _ => 1) (by simp)]
    apply sum_le_sum
    intro j _
    obtain ⟨x,hx,hm⟩ := hw j
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hm⟩⟩
  have h3 := card_erase_add_one (mem_univ i)
  rw [card_univ] at h3
  have h4 := card_sdiff_add_card_eq_card hb
  rw [D.count] at h4
  omega

/-- Stop before the late matching lemma. Some row is never omitted in
the chosen initial segment, so it can be used for the parity adjustment. -/
lemma choose_frame (D : Plan I V) [Nonempty I] :
    ∃ W, Frame D W ∧ ∃ w, ∀ x ∈ W, D.omitRow x ≠ some w := by
  classical
  have hu : Frame D univ :=
    ⟨subset_univ _,fun _ _ => .inr (mem_univ _),fun _ h => (h (mem_univ _)).elim,.inl rfl⟩
  let F := univ.powerset.filter (Frame D)
  have hf (A : Finset V) : A ∈ F ↔ Frame D A := by simp [F]
  obtain ⟨W,hw,hmin⟩ := exists_min_image F Finset.card ⟨univ,(hf _).mpr hu⟩
  have h := (hf W).mp hw
  refine ⟨W,h,?_⟩
  by_contra! hall
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨y,hy,hi⟩ := hall i
  let A := W.filter fun x => D.omitRow x ≠ none
  obtain ⟨x,hx,hmax⟩ := exists_max_image A D.order ⟨y,mem_filter.mpr ⟨hy,by simp [hi]⟩⟩
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  have ha : x ∉ D.anchor := fun hh => hn (D.anchorNone x hh)
  apply (card_erase_lt_of_mem hx).not_ge
  apply hmin
  apply (hf _).mpr
  refine ⟨subset_erase.mpr ⟨h.base,ha⟩,?_,?_,.inr (.inl ?_)⟩
  · intro z hz
    have hz' := (mem_erase.mp hz).2
    by_cases ho : D.omitRow z = none
    · exact .inl ho
    right
    refine mem_erase.mpr ⟨?_, (h.closed z hz').resolve_left ho⟩
    intro he
    obtain ⟨j,hj⟩ := Option.ne_none_iff_exists.mp ho
    have hl := D.lt z j hj.symm
    rw [he] at hl
    exact (hl.resolve_left ha).not_ge (hmax _ (mem_filter.mpr ⟨hz',ho⟩))
  · intro z hz
    by_cases hzx : z = x
    · exact hzx.symm ▸ hn
    exact h.normal z (fun hh => hz (mem_erase.mpr ⟨hzx,hh⟩))
  intro j
  have h1 := Plan.spread h.base hall j
  have h2 := card_erase_add_one hx
  have h3 : (D.gone (W.erase x) j).card ≤ (D.gone W j).card :=
    card_le_card (filter_subset_filter _ (erase_subset _ _))
  omega

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking.Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)] {D : Plan I V}
  {B : Board D p} {x : V} {E : Finset (ZMod p)} {P : I → Family V} {S W : Finset V}

structure Scope (B : Board D p) (W : Finset V) : Prop where
  frame : Frame D W
  regular : ∀ x ∈ W, B.regular x
  large : Fintype.card I = p ∨ (Fintype.card I = p+1 ∧ 5 ≤ p)

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Scope.locate (c : B.Scope W) (hx : x ∈ W) (hn : D.omitRow x ≠ none) :
    ∃ r, D.omitRow x = some (B.row r) := by
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists.mp hn
  rcases B.cases_row i with ⟨r,rfl⟩|hi'
  · exact ⟨r,hi.symm⟩
  exact (c.regular x hx _ hi' hi.symm).elim

lemma Scope.after (c : B.Scope W) {S : Finset V} {P : I → Family V}
    {E : Finset (ZMod p)} (h : B.Hand P S ∅ E) (hs : S ⊆ W) (hn : D.normal S)
    (he : E ⊆ directions p) (hc : S.card + E.card = 3*p + (directions p).card) :
    D.packed := by
  by_cases hw : S = W
  · exact c.frame.done (hw ▸ h.toStage)
  by_cases h0 : E = ∅
  · apply h.toStage.finish _ hn
    right
    have := dir_enough c.large
    rw [h0,card_empty] at hc
    omega
  obtain ⟨x,hx,hx',hl⟩ := c.frame.step h.base hs hw
  obtain ⟨r,hr⟩ := c.locate hx (hn x hx')
  have hb : Fintype.card I = p ∨ 4 ≤ age D S ∨ (2 ≤ age D S ∧ Complete E) := by
    rcases c.large with hp|⟨hp,hp'⟩
    · exact .inl hp
    have he' := card_le_card he
    unfold age
    rw [D.count]
    by_cases h2 : 4 ≤ S.card - 2 * Fintype.card I
    · exact .inr (.inl h2)
    right; right
    have h5 : p = 5 := by omega
    rw [eq_of_subset_of_card_le he (by omega)]
    exact ⟨by omega,dir_complete h5⟩
  obtain ⟨d,hd,Q,hq⟩ := h.secondary hx' hl hr he (nonempty_iff_ne_empty.mpr h0) hb
  exact c.after hq (insert_subset_iff.mpr ⟨hx,hs⟩)
    (fun y hy => hn y (fun hy' => hy (mem_insert_of_mem hy')))
    ((erase_subset _ _).trans he)
    (by rw [card_insert_of_notMem hx']; have := card_erase_add_one hd; omega)
termination_by E.card
decreasing_by exact card_erase_lt_of_mem hd

lemma Scope.finish (c : B.Scope W) (h : B.Hand P S ∅ (directions p))
    (hs : S ⊆ W) (hn : D.normal S) (hc : S.card = 3*p) : D.packed :=
  c.after h hs hn Subset.rfl (by rw [hc])

end CaterpillarPacking.Board

end

/-! ## 16. Choosing an initial segment -/

section

open Finset
namespace CaterpillarPacking
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {D : Plan I V} {G A W : Finset V} {x : V}

omit [Fintype I] [Fintype V] in
lemma Plan.live_more {S T : Finset V} (hl : D.live S x) (hs : S ⊆ T) : D.live T x :=
  hl.imp_right fun hp => hs hp

omit [Fintype I] [Fintype V] in
lemma Plan.normal_more {S T : Finset V} (hn : D.normal S) (hs : S ⊆ T) : D.normal T :=
  fun x hx => hn x (fun h => hx (hs h))

/-- A closed initial set of requests, excluding the anchors themselves. -/
structure Cluster (D : Plan I V) (G : Finset V) : Prop where
  away : Disjoint D.anchor G
  closed : ∀ x ∈ G, D.live (D.anchor ∪ G) x

omit [Fintype I] [Fintype V] in
lemma Cluster.age_eq (h : Cluster D G) (ha : A ⊆ G) :
    age D (D.anchor ∪ A) = A.card := by
  rw [age,card_union_of_disjoint (h.away.mono_right ha)]
  omega

omit [Fintype I] [Fintype V] in
lemma Cluster.next (h : Cluster D G) (ha : A ⊆ G) (hn : A ≠ G) :
    ∃ x ∈ G, x ∉ A ∧ D.live (D.anchor ∪ A) x := by
  obtain ⟨y,hy,hy'⟩ := exists_of_ssubset (show A ⊂ G from
    ⟨ha,fun hh => hn (Subset.antisymm ha hh)⟩)
  obtain ⟨x,hx,hm⟩ := exists_min_image (G \ A) D.order ⟨y,mem_sdiff.mpr ⟨hy,hy'⟩⟩
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  refine ⟨x,hx,hx',?_⟩
  cases he : D.omitRow x with
  | none => exact .inl he
  | some i =>
    right
    by_contra hp
    rw [mem_union,not_or] at hp
    have hw := (mem_union.mp ((h.closed x hx).resolve_left (by simp [he]))).resolve_left hp.1
    exact ((D.lt x i he).resolve_left hp.1).not_ge (hm _ (mem_sdiff.mpr ⟨hw,hp.2⟩))

def Plan.seed (D : Plan I V) (G : Finset V) (x : V) := x ∈ G ∧ D.live D.anchor x

omit [Fintype I] [Fintype V] in
lemma Cluster.first (h : Cluster D G) (hn : G.Nonempty) : ∃ x, D.seed G x := by
  obtain ⟨x,hx,_,hl⟩ := h.next (empty_subset G) (ne_of_lt (empty_ssubset.mpr hn))
  exact ⟨x,hx,by simpa using hl⟩

omit [Fintype I] [Fintype V] in
lemma Cluster.second (h : Cluster D G) (hx : D.seed G x)
    (hu : ∀ z, D.seed G z → z = x) (hg : 2 ≤ G.card) :
    ∃ y ∈ G, y ≠ x ∧ D.parent y = x ∧ D.omitRow y ≠ none := by
  have hn : ({x} : Finset V) ≠ G := fun e => by rw [← e,card_singleton] at hg; omega
  obtain ⟨y,hy,hne,hl⟩ := h.next (singleton_subset_iff.mpr hx.1) hn
  simp only [mem_singleton] at hne
  have hw : ¬D.live D.anchor y := fun h' => hne (hu y ⟨hy,h'⟩)
  have ho : D.omitRow y ≠ none := fun he => hw (.inl he)
  exact ⟨y,hy,hne,mem_singleton.mp
    ((mem_union.mp (hl.resolve_left ho)).resolve_left (fun he => hw (.inr he))),ho⟩

structure Prefix (D : Plan I V) (W G : Finset V) (m : ℕ) : Prop extends Cluster D G where
  sub : D.anchor ∪ G ⊆ W
  normal : D.normal (D.anchor ∪ G)
  len : G.card ≤ m
  done : D.anchor ∪ G = W ∨ G.card = m

lemma Frame.grow (h : Frame D W) (m : ℕ) {G : Finset V} (hc : Cluster D G)
    (hs : D.anchor ∪ G ⊆ W) (hn : D.normal (D.anchor ∪ G)) (hl : G.card ≤ m) :
    ∃ F, Prefix D W F m := by
  by_cases he : D.anchor ∪ G = W ∨ G.card = m
  · exact ⟨G,hc,hs,hn,hl,he⟩
  obtain ⟨h1,h2⟩ := not_or.mp he
  obtain ⟨x,hx,hx',hw⟩ := h.step subset_union_left hs h1
  obtain ⟨ha,hg⟩ := not_or.mp (mt mem_union.mpr hx')
  have hsub : D.anchor ∪ G ⊆ D.anchor ∪ insert x G :=
    union_subset_union Subset.rfl (subset_insert _ _)
  refine h.grow m (G := insert x G) ⟨?_,?_⟩ ?_ (Plan.normal_more hn hsub) ?_
  · exact disjoint_insert_right.mpr ⟨ha,hc.away⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact Plan.live_more hw hsub
    exact Plan.live_more (hc.closed _ hz) hsub
  · rw [union_insert]
    exact insert_subset_iff.mpr ⟨hx,hs⟩
  · rw [card_insert_of_notMem hg]
    omega
termination_by m - G.card
decreasing_by rw [card_insert_of_notMem hg]; omega

lemma Frame.choose_initial (h : Frame D W) (ht : D.trim) (m : ℕ) (hm : 0 < m) :
    ∃ G, Prefix D W G m := by
  by_cases hn : D.normal D.anchor
  · exact h.grow m (G := ∅) ⟨by simp,by simp⟩ (by simpa using h.base)
      (by simpa using hn) (by simp)
  unfold Plan.normal at hn
  push Not at hn
  obtain ⟨x,hx,he⟩ := hn
  have hw : x ∈ W := by_contra fun h' => h.normal _ h' he
  refine h.grow m (G := {x}) ⟨by simp [hx],?_⟩ (union_subset h.base
    (singleton_subset_iff.mpr hw)) ?_ (by simpa)
  · intro y hy
    exact .inl ((mem_singleton.mp hy).symm ▸ he)
  · intro y hy ho
    have h' := not_or.mp (mt mem_union.mpr hy)
    exact h'.2 (mem_singleton.mpr (ht y h'.1 ho x hx he))

end CaterpillarPacking

end

/-! ## 17. The first two insertions -/

section

open Finset
namespace CaterpillarPacking.Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)] {D : Plan I V}
  (B : Board D p) (G A : Finset V) (T : Finset (ZMod p)) (P : I → Family V)

structure Course : Prop extends Cluster D G where
  regular : ∀ x ∈ G, B.regular x
  size : G.card ≤ B.blank.card
  finish : ∀ (Q : I → Family V) (L : Finset (ZMod p)),
    B.Hand Q (D.anchor ∪ G) L (directions p) → L.card + G.card = B.blank.card → D.packed
  large : Fintype.card I ≠ p → 5 ≤ p
  cover : ∀ z ∈ D.anchor, z ∉ B.R.deck → ∃ b, B.X b = z
  mark : Fintype.card I ≠ p → (∃ z, D.seed G z ∧ D.omitRow z ≠ none) →
    ∃ x ∈ G, ∃ a : Ticket p, B.named x a ∧ a.q = 3
  follow : Fintype.card I ≠ p → ∀ x, D.seed G x → (∀ z, D.seed G z → z = x) →
    2 ≤ G.card → ∃ y ∈ G, y ≠ x ∧ D.parent y = x ∧ D.omitRow y = some (B.row (-1))

structure Play : Prop extends B.Hand P (D.anchor ∪ A) T (directions p) where
  sub : A ⊆ G
  avail : T ⊆ B.blank
  balance : T.card + A.card = B.blank.card

variable {B G A T P} {x : V} {t : ZMod p}

lemma Scope.complete {W : Finset V} (c : B.Scope W) (g : Prefix D W G (3*p-2*Fintype.card I))
    (h : B.Hand P (D.anchor ∪ G) T (directions p)) (hb : T.card + G.card = B.blank.card) :
    D.packed := by
  rcases g.done with he|he
  · exact c.frame.done (he ▸ h.toStage)
  have := B.blank_size
  rw [show T = ∅ from card_eq_zero.mp (by omega)] at h
  exact c.finish h g.sub g.normal (by rw [card_union_of_disjoint g.away,D.count];omega)

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Course.locate (c : B.Course G) (hx : x ∈ G) (hn : D.omitRow x ≠ none) :
    ∃ r, D.omitRow x = some (B.row r) := by
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists.mp hn
  rcases B.cases_row i with ⟨r,rfl⟩|hi'
  · exact ⟨r,hi.symm⟩
  exact (c.regular x hx _ hi' hi.symm).elim

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Course.start (_c : B.Course G) (h : B.Hand P D.anchor B.blank (directions p)) :
    B.Play G ∅ B.blank P := by
  exact ⟨by simpa using h,empty_subset _,Subset.rfl,by simp⟩

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Play.age_eq (h : B.Play G A T P) (c : B.Course G) :
    age D (D.anchor ∪ A) = A.card := c.toCluster.age_eq h.sub

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Play.done (h : B.Play G A T P) (c : B.Course G) (he : A = G) : D.packed := by
  subst A
  exact c.finish P T h.toHand h.balance

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Play.card_le (h : B.Play G A T P) (c : B.Course G) :
    (G \ A).card ≤ T.card := by
  have := h.balance
  have := c.size
  have := card_sdiff_add_card_eq_card h.sub
  omega

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Play.more (h : B.Play G A T P) (c : B.Course G) (hne : A ≠ G) : T.Nonempty := by
  have := h.balance
  have := c.size
  have := card_lt_card (show A ⊂ G from ⟨h.sub, fun hg => hne (Subset.antisymm h.sub hg)⟩)
  exact card_pos.mp (by omega)

omit [Fact (1 < p)] in
lemma Play.step (h : B.Play G A T P) (c : B.Course G)
    (hg : x ∈ G) (hx : x ∉ A) (hl : D.live (D.anchor ∪ A) x)
    (ht : t ∈ T) (hu : B.usable P (D.anchor ∪ A) x (B.strip t)) :
    ∃ Q, B.Play G (insert x A) (T.erase t) Q ∧ B.Improves P Q ∧
      B.active Q t (D.omitRow x) ∧
      ((∀ j, B.onRow x j → D.parent x ∉ B.strip t j) → B.strong Q t (D.omitRow x)) := by
  have hn : x ∉ D.anchor ∪ A := fun h' => (mem_union.mp h').elim
    (fun h'' => disjoint_left.mp c.away h'' hg) hx
  obtain ⟨Q,hq,hi,ho⟩ := h.toHand.enter hn hl (c.regular _ hg) hu
  refine ⟨Q,⟨?_, insert_subset_iff.mpr ⟨hg,h.sub⟩, (erase_subset _ _).trans h.avail,
    ?_⟩,hi,ho⟩
  · rwa [union_insert]
  rw [card_insert_of_notMem hx]
  have := card_erase_add_one ht
  have := h.balance
  omega

end CaterpillarPacking.Board

end

section

open Finset
namespace CaterpillarPacking

variable {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]
omit [NeZero p] [Fact (Odd p)] [Fact (1 < p)] in
lemma small_ne (hp : 5 ≤ p) (i j : ℕ) (hi : i < 5) (hj : j < 5) (hne : i ≠ j) :
    (i : ZMod p) ≠ j := by
  intro he
  have := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (show i < p by omega),
    ZMod.val_natCast_of_lt (show j < p by omega)] at this
  exact hne this

omit [NeZero p] [Fact (Odd p)] in
lemma small_values (hp : 5 ≤ p) :
    (3 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 1 ∧ (-1 : ZMod p) ≠ 0 ∧
    (-1 : ZMod p) ≠ 1 ∧ (-1 : ZMod p) ≠ 3 ∧ (4 : ZMod p) ≠ 0 ∧
    (4 : ZMod p) ≠ 2 ∧ (3 : ZMod p) ≠ 2 ∧ (2 : ZMod p) ≠ 0 ∧ (2 : ZMod p) ≠ 1 := by
  have h (i j : ℕ) := small_ne hp i j
  have ha : (2 : ZMod p) ≠ 0 := by simpa using h 2 0 (by decide) (by decide) (by decide)
  have hb : (4 : ZMod p) ≠ 0 := by simpa using h 4 0 (by decide) (by decide) (by decide)
  refine ⟨?_,?_,by simp,?_,?_,hb,?_,?_,ha,?_⟩
  · simpa using h 3 0 (by decide) (by decide) (by decide)
  · simpa using h 3 1 (by decide) (by decide) (by decide)
  · intro he; exact ha (by linear_combination -he)
  · intro he; exact hb (by linear_combination -he)
  · simpa using h 4 2 (by decide) (by decide) (by decide)
  · simpa using h 3 2 (by decide) (by decide) (by decide)
  · simpa using h 2 1 (by decide) (by decide) (by decide)

namespace Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {D : Plan I V} {B : Board D p} {G A : Finset V} {T : Finset (ZMod p)}
  {P : I → Family V} {x : V} {t : ZMod p}

omit [Fact (Odd p)] in
lemma Course.three (c : B.Course G) : (3 : ZMod p) ∈ B.blank := by
  rw [blank_mem]
  by_cases hk : Fintype.card I = p
  · exact .inl hk
  obtain ⟨h1,h2,_⟩ := small_values (c.large hk)
  right
  intro b
  cases b <;> simp [h1,h2]

omit [Fact (Odd p)] in
lemma Course.minus (c : B.Course G) : (-1 : ZMod p) ∈ B.blank := by
  rw [blank_mem]
  by_cases hk : Fintype.card I = p
  · exact .inl hk
  obtain ⟨_,_,h1,h2,_⟩ := small_values (c.large hk)
  right
  intro b
  cases b
  · exact h1
  · rw [key_true]; exact h2

omit [Fact (1 < p)] [Fintype V] [Fact (Odd p)] in
lemma hard_seed (B : Board D p) (hx : B.hard x) : D.live D.anchor x := by
  obtain ⟨a,ha,_⟩ := hx
  exact .inr (B.base (ha.2.symm ▸ B.R.in_deck _ _))

omit [Fact (1 < p)] [Fintype V] [Fact (Odd p)] in
lemma named_live {a : Ticket p} (h : B.named x a) (A : Finset V) :
    D.live (D.anchor ∪ A) x :=
  .inr (mem_union_left _ (B.base (h.2.symm ▸ B.R.in_deck _ _)))

omit [Fact (Odd p)] in
lemma Play.soft (h : B.Play G A T P) (c : B.Course G) (ht : t ∈ T)
    (hg : x ∈ G) (hf : ¬B.hard x)
    (hs : Fintype.card I = p ∨ 2 ≤ A.card ∨ (1 ≤ A.card ∧ D.live D.anchor x)) :
    B.usable P (D.anchor ∪ A) x (B.strip t) := by
  by_cases hn : D.omitRow x = none
  · exact h.toReady.none_strip x t (h.supply.1 _ ht) hn
  by_cases hp : D.parent x ∈ B.R.deck
  · obtain ⟨r,hr⟩ := c.locate hg hn
    obtain ⟨b,i,hi⟩ := B.R.deck_mem.mp hp
    have ha := ticket hr hi.symm
    have hq : turn b (i-r) ∉ B.blank := fun he => hf ⟨_,ha,he⟩
    have hk : Fintype.card I ≠ p := fun hk => hq ((B.blank_mem _).mpr (.inl hk))
    exact ha.key_slot h.toHand ht h.avail
      (by rw [h.age_eq c]; rcases hs with h'|h'|h'; contradiction; omega; exact h'.1) hq
  have hh := h.toHand.pattern x ht
  refine hh.direct h.toReady (hh.clear_out (.inr hp)) (.inr (.inr ?_))
  unfold cheap
  rw [h.age_eq c]
  rcases hs with h'|h'|⟨h',hl⟩
  · exact .inl h'
  · exact .inr (.inl (by simpa using h'))
  obtain ⟨b,he⟩ := c.cover _ (hl.resolve_left hn) hp
  exact .inr (.inr ⟨h',b,by rw [he]⟩)

lemma Play.flush (c : B.Course G) {A : Finset V} {T : Finset (ZMod p)}
    {P : I → Family V} (h : B.Play G A T P)
    (hh : ∀ x ∈ G, B.hard x → x ∈ A) (hs : Fintype.card I = p ∨ 2 ≤ A.card) : D.packed := by
  by_cases he : A = G
  · exact h.done c he
  obtain ⟨x,hx,hn,hl⟩ := c.toCluster.next h.sub he
  obtain ⟨t,ht⟩ := h.more c he
  obtain ⟨Q,hq,_⟩ := h.step c hx hn hl ht
    (h.soft c ht hx (fun hh' => hn (hh x hx hh')) (hs.imp_right Or.inl))
  exact Play.flush c hq (fun y hy h' => mem_insert_of_mem (hh y hy h'))
    (hs.imp_right (fun hw => hw.trans (card_le_card (subset_insert _ _))))
termination_by T.card
decreasing_by exact card_erase_lt_of_mem ht

end Board
end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking.Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)] {D : Plan I V}
  {B : Board D p} {G A : Finset V} {T : Finset (ZMod p)}
  {P : I → Family V} {x : V}

/-- When the only next parent is the first added vertex, use the
retained outer edge at index one, leaving that index free in the strip. -/
lemma Play.only_seed (h : B.Play G {x} T P) (c : B.Course G) (hk : Fintype.card I ≠ p)
    (ht : (-1 : ZMod p) ∈ T) (hh : ∀ y ∈ G, B.hard y → y ∈ ({x} : Finset V))
    (hx : D.seed G x) (hu : ∀ z, D.seed G z → z = x) (hg : 2 ≤ G.card) :
    D.packed := by
  obtain ⟨y,hy,hne,hp,ho⟩ := c.follow hk x hx hu hg
  have hn := disjoint_right.mp c.away hx.1
  have hs : D.parent y ∉ B.R.deck := fun ha => hn (hp ▸ B.base ha)
  have hpat := h.toHand.pattern y ht
  have he : B.usable P (D.anchor ∪ {x}) y (B.strip (-1)) := by
    refine hpat.tip h.toReady (by rw [h.age_eq c,card_singleton]) (hpat.clear_out (.inr hs))
      false ?_ ?_
    · intro hw
      apply hn
      rw [hp] at hw
      rcases mem_insert.mp hw with hw|hw
      · exact hw.symm ▸ (B.extra hk false).1
      exact (mem_singleton.mp hw).symm ▸ B.base (B.R.in_deck _ _)
    · intro j hj hm
      have hnj := (active_row ho j).mp hj
      rw [strip,Rails.cross_mem,Bool.not_false,turn_true] at hm
      exact hnj (by linear_combination -hm)
  have hy' : y ∉ ({x} : Finset V) := by simpa using hne
  obtain ⟨Q,hq,_⟩ := h.step c hy hy' (.inr (by rw [hp];simp)) ht he
  exact hq.flush c (fun _ hz hf => mem_insert_of_mem (hh _ hz hf))
    (.inr (by rw [card_insert_of_notMem hy',card_singleton]))

lemma Play.flush_one (h : B.Play G A T P) (c : B.Course G)
    (hh : ∀ x ∈ G, B.hard x → x ∈ A) (ha : A.card = 1)
    (ht : Fintype.card I ≠ p → (-1 : ZMod p) ∈ T) : D.packed := by
  by_cases hk : Fintype.card I = p
  · exact h.flush c hh (.inl hk)
  by_cases he : A = G
  · exact h.done c he
  by_cases hn : ∃ y, D.seed G y ∧ y ∉ A
  · obtain ⟨y,⟨hy,hly⟩,hy'⟩ := hn
    have hu := h.soft c (ht hk) hy (fun h' => hy' (hh _ hy h')) (.inr (.inr ⟨ha.ge,hly⟩))
    obtain ⟨Q,hq,_⟩ := h.step c hy hy' (Plan.live_more hly subset_union_left) (ht hk) hu
    exact hq.flush c (fun _ hz hf => mem_insert_of_mem (hh _ hz hf))
      (.inr (by rw [card_insert_of_notMem hy',ha]))
  have hs := card_lt_card (show A ⊂ G from ⟨h.sub,fun h' => he (Subset.antisymm h.sub h')⟩)
  obtain ⟨x,rfl⟩ := card_eq_one.mp ha
  have hu (z) (hz : D.seed G z) : z = x :=
    mem_singleton.mp (by_contra (fun h' => hn ⟨z,hz,h'⟩))
  obtain ⟨z,hz⟩ := c.toCluster.first (card_pos.mp (by omega))
  exact h.only_seed c hk (ht hk) hh (hu _ hz ▸ hz) hu (by simp only [card_singleton] at hs;omega)

lemma Course.all_soft (c : B.Course G) (h : B.Hand P D.anchor B.blank (directions p))
    (hn : ∀ x ∈ G, ¬B.hard x) : D.packed := by
  have ha := c.start h
  by_cases hk : Fintype.card I = p
  · exact ha.flush c (fun x hx hf => (hn x hx hf).elim) (.inl hk)
  by_cases hg : G = ∅
  · exact ha.done c hg.symm
  obtain ⟨x,hx⟩ := c.toCluster.first (nonempty_iff_ne_empty.mpr hg)
  have ho : D.omitRow x = none := by
    by_contra he
    obtain ⟨y,hy,a,hy',hq⟩ := c.mark hk ⟨x,hx,he⟩
    exact hn _ hy ⟨a,hy',by rw [hq];exact c.three⟩
  obtain ⟨Q,hq,_⟩ := ha.step c hx.1 (notMem_empty _) (.inl ho) c.three
    (ha.toReady.none_strip _ _ (ha.supply.1 _ c.three) ho)
  obtain ⟨_,_,_,_,hne,_⟩ := small_values (c.large hk)
  exact hq.flush_one c (fun y hy hf => (hn y hy hf).elim) (by simp)
    (fun _ => mem_erase.mpr ⟨hne,c.minus⟩)

end CaterpillarPacking.Board

end

/-! ## 18. Scheduling the cross matchings -/

section

open Finset
namespace CaterpillarPacking
variable {V K : Type} [DecidableEq V] [DecidableEq K]

/-- If each request rules out at most one position, Hall can only fail
when every request rules out the same position and there is no slack. -/
lemma near_hall [Inhabited K] (C : Finset V) (T : Finset K) (bad : V → K → Prop)
    (hu : ∀ x ∈ C, ∀ t u, bad x t → bad x u → t = u) (hc : C.card ≤ T.card) :
    (∃ L : V → K, Set.InjOn L C ∧ ∀ x ∈ C, L x ∈ T ∧ ¬bad x (L x)) ∨
      (T.card = C.card ∧ ∃ t ∈ T, ∀ x ∈ C, bad x t) := by
  classical
  let N := fun x : C => T.filter (fun t => ¬bad x t)
  by_cases h : ∀ S : Finset C, S.card ≤ (S.biUnion N).card
  · obtain ⟨L,hl,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp h
    left
    refine ⟨fun x => if h : x ∈ C then L ⟨x,h⟩ else default,?_,?_⟩
    · intro x hx y hy hxy
      change x ∈ C at hx
      change y ∈ C at hy
      simp only [dif_pos hx,dif_pos hy] at hxy
      exact congrArg Subtype.val (hl hxy)
    intro x hx
    simp only [dif_pos hx]
    exact mem_filter.mp (hm ⟨x,hx⟩)
  right
  push Not at h
  obtain ⟨S,hs⟩ := h
  let U := S.biUnion N
  have h1 : S.card ≤ C.card := by simpa using card_le_univ S
  have h2 : U.card < T.card := hs.trans_le (h1.trans hc)
  obtain ⟨t,ht,hn⟩ := not_subset.mp (show ¬T ⊆ U from
    fun h' => h2.not_ge (card_le_card h'))
  have hall (x : C) (hx : x ∈ S) : bad x.val t := by
    by_contra hh
    exact hn (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨ht,hh⟩⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hs)
  have h3 : T.erase t ⊆ U := by
    intro u h'
    obtain ⟨hne,h'⟩ := mem_erase.mp h'
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨h',fun hh => hne
      (hu x x.property u t hh (hall x hx))⟩⟩
  have h4 := card_le_card h3
  have h5 := card_erase_add_one ht
  change U.card < S.card at hs
  have h6 : S = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ,Fintype.card_coe]; omega)
  exact ⟨by omega,t,ht,fun y hy => hall ⟨y,hy⟩ (by rw [h6];simp)⟩

lemma assign_free [Inhabited K] (C : Finset V) (T : Finset K) (hc : C.card ≤ T.card) :
    ∃ L : V → K, Set.InjOn L C ∧ ∀ x ∈ C, L x ∈ T := by
  rcases near_hall C T (fun _ _ => False) (by simp) hc with ⟨L,hL,hw⟩|⟨he,t,ht,h⟩
  · exact ⟨L,hL,fun _ hx => (hw _ hx).1⟩
  have hc := he ▸ card_pos.mpr (show T.Nonempty from ⟨t,ht⟩)
  obtain ⟨x,hx⟩ := card_pos.mp hc
  exact (h x hx).elim

lemma inj_insert {s : Finset V} {a : V} {f : V → K} (h : Set.InjOn f s)
    (ha : f a ∉ s.image f) : Set.InjOn f (insert a s : Finset V) := by
  intro x hx y hy he
  rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
  · rfl
  · exact (ha (mem_image.mpr ⟨y,hy',he.symm⟩)).elim
  · exact (ha (mem_image.mpr ⟨x,hx',he⟩)).elim
  exact h hx' hy' he

lemma representatives (q : V → K) (R : Finset V) (u : V) (hu : u ∈ R) :
    ∃ A ⊆ R, u ∈ A ∧ Set.InjOn q A ∧ R.image q = A.image q := by
  classical
  let F := R.powerset.filter fun A : Finset V => u ∈ A ∧ Set.InjOn q A
  have hi : Set.InjOn q ({u} : Finset V) := by simp
  have hn : F.Nonempty := ⟨{u}, mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr hu),mem_singleton_self _,hi⟩⟩
  obtain ⟨A,ha,hmax⟩ := exists_max_image F Finset.card hn
  obtain ⟨ha,hua,hq⟩ := mem_filter.mp ha
  have hs := mem_powerset.mp ha
  refine ⟨A,hs,hua,hq,Subset.antisymm ?_ (image_subset_image hs)⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  by_contra ht
  have hnx : x ∉ A := fun h' => ht (mem_image_of_mem _ h')
  apply (card_lt_card (show A ⊂ insert x A from
    ⟨subset_insert _ _,fun hh => hnx (hh (mem_insert_self _ _))⟩)).not_ge
  exact hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hx,hs⟩),
    mem_insert_of_mem hua,inj_insert hq ht⟩)

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]
  {V : Type} [DecidableEq V] (f : V → Ticket p) (R A : Finset V)

def pref (x : V) : ZMod p := (f x).q

structure Reps : Prop where
  sub : A ⊆ R
  inj : Set.InjOn (pref f) A
  cover : R.image (pref f) = A.image (pref f)

def blocked (x : V) (t : ZMod p) :=
  ∃ a ∈ A, pref f x = pref f a ∧ (f x).clash t = (f a).r

structure Jam (T : Finset (ZMod p)) : Prop where
  out : ∀ x ∈ R, pref f x ∉ T
  forced : ∀ A, Reps f R A → (R \ A).card = T.card ∧
    ∃ t ∈ T, ∀ x ∈ R \ A, blocked f A x t

variable {R A f} {x y z : V} {t u : ZMod p} {T : Finset (ZMod p)}

omit [NeZero p] [Fact (Odd p)] [Fact (1 < p)] in
lemma choose_rep (f : V → Ticket p) (hx : x ∈ R) : ∃ A, Reps f R A ∧ x ∈ A := by
  obtain ⟨A,hs,hx,hi,hc⟩ := representatives (pref f) R _ hx
  exact ⟨A,⟨hs,hi,hc⟩,hx⟩

omit [NeZero p] [Fact (Odd p)] [Fact (1 < p)] [DecidableEq V] in
lemma Reps.hit (h : Reps f R A) (hx : x ∈ R) : ∃ y ∈ A, pref f x = pref f y := by
  have hm := mem_image_of_mem (pref f) hx
  rw [h.cover] at hm
  obtain ⟨y,hy,he⟩ := mem_image.mp hm
  exact ⟨y,hy,he.symm⟩

omit [NeZero p] [Fact (Odd p)] [Fact (1 < p)] in
lemma Reps.other (h : Reps f R A) (hx : x ∈ A) (hy : y ∈ R) (hne : x ≠ y)
    (he : pref f x = pref f y) : y ∈ R \ A :=
  mem_sdiff.mpr ⟨hy,fun hy' => hne (h.inj hx hy' he)⟩

omit [NeZero p] [Fact (Odd p)] [Fact (1 < p)] [DecidableEq V] in
lemma Reps.must (h : Reps f R A) (ha : x ∈ A) (he : pref f x = pref f y)
    (hb : blocked f A y t) : (f y).clash t = (f x).r := by
  obtain ⟨z,hz,hq,hb⟩ := hb
  rw [h.inj ha hz (he.trans hq)]
  exact hb

omit [Fact (1 < p)] [DecidableEq V] [NeZero p] [Fact (Odd p)] in
lemma Reps.one (h : Reps f R A) (hb : blocked f A x t) (hc : blocked f A x u) :
    t = u := by
  obtain ⟨y,hy,he,hb⟩ := hb
  exact (f x).clash_inj (hb.trans (h.must hy he.symm hc).symm)

omit [Fact (1 < p)] [NeZero p] [Fact (Odd p)] in
lemma Jam.diff (h : Jam f R T) (hx : x ∈ R) (hy : y ∈ R)
    (hne : x ≠ y) (he : pref f x = pref f y) : (f x).r ≠ (f y).r := by
  obtain ⟨A,ha,hxa⟩ := choose_rep f hx
  obtain ⟨t,ht,hw⟩ := (h.forced A ha).2
  have hh := ha.must hxa he (hw y (ha.other hxa hy hne he))
  intro hr
  have hh' := ((f y).clash_eq t).mp (hh.trans hr)
  exact h.out y hy (by rw [pref,← hh'];exact ht)

omit [Fact (1 < p)] [NeZero p] [Fact (Odd p)] in
lemma Jam.sides (h : Jam f R T) (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (he : pref f x = pref f y) (he' : pref f x = pref f z) : (f y).b ≠ (f z).b := by
  obtain ⟨A,ha,hxa⟩ := choose_rep f hx
  obtain ⟨t,_,hw⟩ := (h.forced A ha).2
  have h1 := ha.must hxa he (hw y (ha.other hxa hy hxy he))
  have h2 := ha.must hxa he' (hw z (ha.other hxa hz hxz he'))
  intro hb
  have hu := he.symm.trans he'
  exact h.diff hy hz hyz hu (Ticket.distinct hb hu (h1.trans h2.symm))

omit [Fact (1 < p)] [NeZero p] [Fact (Odd p)] in
lemma Jam.only (h : Jam f R T) (hx : x ∈ R) (hy : y ∈ R)
    (hne : x ≠ y) (he : pref f x = pref f y)
    (hz : z ∈ R) (he' : pref f x = pref f z) : z = x ∨ z = y := by
  by_contra! hh
  have h1 := h.sides hx hy hz hne (Ne.symm hh.1) (Ne.symm hh.2) he he'
  have h2 := h.sides hy hx hz hne.symm (Ne.symm hh.2) (Ne.symm hh.1)
    he.symm (he.symm.trans he')
  have h3 := h.sides hz hx hy hh.1 hh.2 hne he'.symm (he'.symm.trans he)
  exact (show ∀ a b c : Bool, b ≠ c → a ≠ c → a ≠ b → False by decide)
    (f x).b (f y).b (f z).b h1 h2 h3

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]
  {V : Type} [DecidableEq V] {f : V → Ticket p} {R A : Finset V}
  {x y z : V} {t u : ZMod p} {T : Finset (ZMod p)}

omit [NeZero p] [Fact (Odd p)] [Fact (1 < p)] in
lemma Reps.switch (h : Reps f R (insert x A)) (hx : x ∉ A)
    (hy : y ∈ R) (he : pref f x = pref f y) : Reps f R (insert y A) := by
  have ha : A ⊆ insert x A := subset_insert _ _
  refine ⟨insert_subset_iff.mpr ⟨hy,ha.trans h.sub⟩,inj_insert
    (h.inj.mono (coe_subset.mpr ha)) ?_, ?_⟩
  · intro hh
    obtain ⟨z,hz,hq⟩ := mem_image.mp hh
    exact hx ((h.inj (mem_insert_self x A) (ha hz) (he.trans hq.symm)).symm ▸ hz)
  rw [h.cover,image_insert,image_insert,he]

omit [Fact (1 < p)] [NeZero p] [Fact (Odd p)] in
lemma Jam.exchange (h : Jam f R T) (hx : x ∈ R) (hy : y ∈ R)
    (hne : x ≠ y) (he : pref f x = pref f y) :
    ∃ A, x ∉ A ∧ y ∉ A ∧ Reps f R (insert x A) ∧ Reps f R (insert y A) ∧
      ∃ t ∈ T, (∀ z ∈ R \ insert x A, blocked f (insert x A) z t) ∧
        (∀ z ∈ R \ insert y A, blocked f (insert y A) z t) := by
  obtain ⟨U,hu,hx'⟩ := choose_rep f hx
  let A := U.erase x
  have ha : Reps f R (insert x A) := by rwa [show insert x A = U from insert_erase hx']
  have hn : x ∉ A := notMem_erase _ _
  have ho : y ∉ A := fun hy' => (mem_sdiff.mp (hu.other hx' hy hne he)).2 (mem_erase.mp hy').2
  have hb := ha.switch hn hy he
  obtain ⟨hl,t,ht,h1⟩ := h.forced _ ha
  obtain ⟨_,u,hu',h2⟩ := h.forced _ hb
  have htu : t = u := by
    by_cases hj : ∃ z ∈ R \ insert x A, z ≠ y
    · obtain ⟨z,hz,hzy⟩ := hj
      obtain ⟨hz',hzn⟩ := mem_sdiff.mp hz
      obtain ⟨hzx,hza⟩ := not_or.mp (mt mem_insert.mpr hzn)
      have hz'': z ∈ R \ insert y A :=
        mem_sdiff.mpr ⟨hz',fun hw => (mem_insert.mp hw).elim hzy hza⟩
      obtain ⟨w,hw,hw',hb'⟩ := h2 z hz''
      have hwA : w ∈ A := (mem_insert.mp hw).resolve_left fun hwy =>
        (h.only hx hy hne he hz' (he.trans (hw'.trans (congrArg _ hwy)).symm)).elim hzx hzy
      exact ha.one (h1 z hz) ⟨w,mem_insert_of_mem hwA,hw',hb'⟩
    push Not at hj
    have hs : R \ insert x A ⊆ {y} := fun z hz => mem_singleton.mpr (hj z hz)
    exact card_le_one.mp (by rw [← hl]; exact (card_le_card hs).trans (card_singleton _).le) t ht u hu'
  subst u
  exact ⟨A,hn,ho,ha,hb,t,ht,h1,h2⟩

omit [Fact (1 < p)] [NeZero p] in
lemma Jam.opposed (h : Jam f R T) (hx : x ∈ R) (hy : y ∈ R)
    (hne : x ≠ y) (he : pref f x = pref f y) : (f x).b ≠ (f y).b := by
  obtain ⟨A,_,_,ha,hb,t,ht,h1,h2⟩ := h.exchange hx hy hne he
  have ha' := mem_insert_self x A
  have hb' := mem_insert_self y A
  have hu := ha.must ha' he (h1 _ (ha.other ha' hy hne he))
  have hv := hb.must hb' he.symm (h2 _ (hb.other hb' hx hne.symm he.symm))
  intro hh
  have ht' := Ticket.swap hh he hv hu
  exact h.out _ hx (by rw [pref,← ht']; exact ht)

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking.Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)] {D : Plan I V}
  (B : Board D p) (G H : Finset V) (f : V → Ticket p)

/-- List just the requests whose parents have preferred positions in
the initial free set. They may be processed in any order. -/
structure Requests : Prop extends B.Course G where
  sub : H ⊆ G
  named : ∀ x ∈ H, B.named x (f x)
  free : ∀ x ∈ H, pref f x ∈ B.blank
  covers : ∀ x ∈ G, B.hard x → x ∈ H

def represents (A : Finset V) (P : I → Family V) :=
  ∀ x ∈ A, B.strong P (pref f x) (D.omitRow x)

variable {B G H f} {P Q : I → Family V} {A R K : Finset V} {T : Finset (ZMod p)}

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma Course.requests (c : B.Course G) : ∃ H f, B.Requests G H f := by
  classical
  let H := G.filter B.hard
  have hall (x) : ∃ a : Ticket p, x ∈ H → B.named x a ∧ a.q ∈ B.blank := by
    by_cases hx : x ∈ H
    · obtain ⟨a,h⟩ := (mem_filter.mp hx).2
      exact ⟨a, fun _ => h⟩
    exact ⟨⟨false,0,0⟩,fun hh => (hx hh).elim⟩
  choose f hf using hall
  exact ⟨H,f,c,filter_subset _ _,fun _ hx => (hf _ hx).1,fun _ hx => (hf _ hx).2,
    fun _ hx hh => mem_filter.mpr ⟨hx,hh⟩⟩

omit [Fact (Odd p)] in
lemma Requests.marked (c : B.Requests G H f) (hne : H.Nonempty) (hk : Fintype.card I ≠ p) :
    (3 : ZMod p) ∈ H.image (pref f) := by
  obtain ⟨x,hx⟩ := hne
  have ha := c.named _ hx
  have hl : D.live D.anchor x := .inr (B.base (ha.2.symm ▸ B.R.in_deck _ _))
  obtain ⟨y,hy,a,hn,hq⟩ := c.mark hk ⟨x,⟨c.sub hx,hl⟩,by simp [ha.1]⟩
  have hm := c.covers _ hy ⟨a,hn,by rw [hq];exact c.toCourse.three⟩
  exact mem_image.mpr ⟨y,hm,by rw [pref,(c.named _ hm).unique hn,hq]⟩

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma represents.more (h : B.represents f A P) (hi : B.Improves P Q) :
    B.represents f A Q := fun _ hx => hi.strong _ _ (h _ hx)

omit [Fact (1 < p)] in
lemma Requests.direct (c : B.Requests G H f)
    (h : B.Hand P D.anchor B.blank (directions p)) (hs : A ⊆ H)
    (hi : Set.InjOn (pref f) A) :
    ∃ Q, B.Play G A (B.blank \ A.image (pref f)) Q ∧ B.represents f A Q := by
  induction A using Finset.induction_on with
  | empty => exact ⟨P, by simpa using c.toCourse.start h, fun _ h' => (notMem_empty _ h').elim⟩
  | @insert x A hx ih =>
    obtain ⟨hx',hs⟩ := insert_subset_iff.mp hs
    obtain ⟨U,hu,hr⟩ := ih hs (hi.mono (coe_subset.mpr (subset_insert _ _)))
    have ht : pref f x ∈ B.blank \ A.image (pref f) := by
      refine mem_sdiff.mpr ⟨c.free x hx',?_⟩
      intro hh
      obtain ⟨y,hy,he⟩ := mem_image.mp hh
      exact hx (hi (mem_insert_of_mem hy) (mem_insert_self _ _) he ▸ hy)
    have ha := c.named x hx'
    obtain ⟨Q,hq,himp,_,hh⟩ := hu.step c.toCourse (c.sub hx') hx (named_live ha _) ht
      (ha.direct hu.toHand ht)
    rw [image_insert,sdiff_insert]
    refine ⟨Q,hq,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact hh ha.skip
    exact hr.more himp _ hy

lemma Requests.no_repeat (c : B.Requests G H f)
    (h : B.Hand P D.anchor B.blank (directions p)) (hi : Set.InjOn (pref f) H) :
    D.packed := by
  obtain ⟨Q,hq,_⟩ := c.direct h Subset.rfl hi
  by_cases h0 : H = ∅
  · exact c.toCourse.all_soft h (fun _ hx hh => by simpa [h0] using c.covers _ hx hh)
  by_cases h1 : H.card = 1
  · refine hq.flush_one c.toCourse c.covers h1 ?_
    intro hk
    have ht := c.marked (nonempty_iff_ne_empty.mpr h0) hk
    have hl : (H.image (pref f)).card ≤ 1 := card_image_le.trans h1.le
    obtain ⟨_,_,_,_,hne,_⟩ := small_values (c.large hk)
    exact mem_sdiff.mpr ⟨c.toCourse.minus,fun hh => hne (card_le_one.mp hl _ hh _ ht)⟩
  have hh := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
  exact hq.flush c.toCourse c.covers (.inr (by omega))

end CaterpillarPacking.Board

end

section

open Finset
namespace CaterpillarPacking.Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)] {D : Plan I V}
  {B : Board D p} {G H : Finset V} {f : V → Ticket p}
  {P : I → Family V} {A Z K : Finset V} {T : Finset (ZMod p)}

omit [Fact (1 < p)] in
lemma Requests.run (c : B.Requests G H f) (h : B.Play G K T P)
    (hs : Fintype.card I = p ∨ 2 ≤ K.card)
    (hr : Reps f H A) (ha : B.represents f A P)
    (hz : Z ⊆ H) (hd : Disjoint Z K) (L : V → ZMod p)
    (hi : Set.InjOn L Z) (ho : ∀ x ∈ Z, L x ∈ T ∧ ¬blocked f A x (L x)) :
    ∃ Q, B.Play G (K ∪ Z) (T \ Z.image L) Q ∧ B.Improves P Q ∧
      ∀ x ∈ Z, B.active Q (L x) (D.omitRow x) := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨P,by simpa using h,Improves.refl,by simp⟩
  | @insert x Z hx ih =>
    obtain ⟨hx',hz⟩ := insert_subset_iff.mp hz
    obtain ⟨hxk,hd⟩ := disjoint_insert_left.mp hd
    have hin : Z ⊆ insert x Z := subset_insert _ _
    obtain ⟨U,hu,hju,hau⟩ := ih hz hd (hi.mono (coe_subset.mpr hin))
      (fun y hy => ho y (hin hy))
    obtain ⟨hlt,hp⟩ := ho x (mem_insert_self _ _)
    have ht : L x ∈ T \ Z.image L := by
      refine mem_sdiff.mpr ⟨hlt,?_⟩
      intro he
      obtain ⟨y,hy,he⟩ := mem_image.mp he
      exact hx (hi (hin hy) (mem_insert_self _ _) he ▸ hy)
    have hn := c.named _ hx'
    obtain ⟨a,hxa,hq⟩ := hr.hit hx'
    have hs' : Fintype.card I = p ∨ 2 ≤ age D (D.anchor ∪ (K ∪ Z)) := by
      rw [hu.age_eq c.toCourse]
      exact hs.imp_right (fun hg => hg.trans (card_le_card subset_union_left))
    have hh : D.omitRow a ≠ some (B.row ((f x).clash (L x))) := by
      rw [(c.named a (hr.sub hxa)).1]
      exact fun he => hp ⟨a,hxa,hq,(B.row.injective (Option.some.inj he)).symm⟩
    have hn' : B.strong U (f x).q (D.omitRow a) := by
      change B.strong U (pref f x) _
      rw [hq]
      exact ha.more hju _ hxa
    obtain ⟨Q,hQ,himp,hact,_⟩ := hu.step c.toCourse (c.sub hx')
      (fun h' => (mem_union.mp h').elim hxk hx) (named_live hn _) ht
      (hn.reuse hu.toHand ht hs' hn' hh)
    rw [union_insert,image_insert,sdiff_insert]
    refine ⟨Q,hQ,hju.trans himp,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact hact
    exact himp.active _ _ (hau _ hy)

lemma Requests.block (c : B.Requests G H f) (hn : ¬D.packed)
    (h : B.Play G K T P) (hk : K ⊆ H) (hs : Fintype.card I = p ∨ 2 ≤ K.card)
    (hr : Reps f H A) (ha : B.represents f A P) :
    H = G ∧ G.card = B.blank.card ∧ (H \ K).card = T.card ∧
      ∃ t ∈ T, ∀ x ∈ H \ K, blocked f A x t := by
  have hl : H \ K ⊆ G \ K := sdiff_subset_sdiff c.sub Subset.rfl
  have hc := (card_le_card hl).trans (h.card_le c.toCourse)
  rcases near_hall _ _ (blocked f A) (fun _ _ _ _ => hr.one) hc with ⟨L,hi,ho⟩|⟨he,hb⟩
  · obtain ⟨Q,hq,_⟩ := c.run h hs hr ha sdiff_subset disjoint_sdiff_self_left L hi ho
    exfalso
    apply hn
    exact hq.flush c.toCourse (fun x hx hf => by
      by_cases hxk : x ∈ K
      · exact mem_union_left _ hxk
      exact mem_union_right _ (mem_sdiff.mpr ⟨c.covers x hx hf,hxk⟩))
      (hs.imp_right (fun hu => hu.trans (card_le_card subset_union_left)))
  have := h.balance
  have := c.size
  have := card_le_card c.sub
  have := card_sdiff_add_card_eq_card hk
  exact ⟨eq_of_subset_of_card_le c.sub (by omega),by omega,he.symm,hb⟩

end CaterpillarPacking.Board

end

/-! ## 19. Resolving the last obstruction -/

section

open Finset
namespace CaterpillarPacking
variable {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]

omit [NeZero p] in
lemma halve_key (hp : 5 ≤ p) (b : Bool) :
    ∃ t : ZMod p, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 3 ∧ 2*t-3 = key p b := by
  let t := (2:ZMod p)⁻¹ * (3+key p b)
  have he : 2*t = 3+key p b := by
    unfold t
    rw [← mul_assoc,ZMod.mul_inv_of_unit _ unit_two,one_mul]
  obtain ⟨h30,h31,_,_,_,h40,h42,h32,_⟩ := small_values hp
  refine ⟨t,?_,?_,?_,by rw [he]; ring⟩
  · intro h
    rw [h,mul_zero] at he
    cases b
    · exact h30 (by simpa using he.symm)
    · rw [key_true] at he
      exact h40 (by linear_combination -he)
  · intro h
    rw [h,mul_one] at he
    cases b
    · exact h32 (by simpa using he.symm)
    · rw [key_true] at he
      exact h42 (by linear_combination -he)
  · intro h
    rw [h] at he
    cases b
    · rw [key_false] at he
      exact h30 (by linear_combination he)
    · rw [key_true] at he
      exact h31 (by linear_combination he)

namespace Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {D : Plan I V} {B : Board D p} {G H : Finset V} {f : V → Ticket p}
  {P : I → Family V}

lemma Requests.one_jam (c : B.Requests G H f) (h : B.Hand P D.anchor B.blank (directions p))
    (hn : ¬D.packed) (hk : Fintype.card I ≠ p)
    (hg : 2 ≤ H.card) (hq : (H.image (pref f)).card = 1)
    (y : V) (hy : y ∈ H) :
    H.card = B.blank.card ∧ ∃ T, Jam f (H.erase y) T := by
  have h3 := c.marked ⟨y,hy⟩ hk
  have const (x) (hx : x ∈ H) : pref f x = 3 :=
    card_le_one.mp hq.le _ (mem_image_of_mem _ hx) _ h3
  obtain ⟨t,h0,h1,ht,he⟩ := halve_key (c.large hk) (f y).b
  let T := (B.blank \ H.image (pref f)).erase t
  have hu := card_erase_add_one hy
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (H.erase y).card by omega)
  have hs : (H.erase y).image (pref f) = H.image (pref f) := by
    refine Subset.antisymm (image_subset_image (erase_subset _ _)) ?_
    intro a ha
    have ha' := card_le_one.mp hq.le _ ha _ h3
    exact mem_image.mpr ⟨z,hz,(const z (mem_erase.mp hz).2).trans ha'.symm⟩
  have hall (A) (ha : Reps f (H.erase y) A) :
      H.card = B.blank.card ∧ ((H.erase y) \ A).card = T.card ∧
        ∃ u ∈ T, ∀ x ∈ H.erase y \ A, blocked f A x u := by
    have hA : Reps f H A :=
      ⟨ha.sub.trans (erase_subset _ _),ha.inj,hs.symm.trans ha.cover⟩
    obtain ⟨Q,hQ,hrep⟩ := c.direct h hA.sub ha.inj
    rw [← hA.cover] at hQ
    have hca : A.card = 1 := by rw [← card_image_iff.mpr ha.inj,← hA.cover,hq]
    have hya : y ∉ A := fun hy' => (notMem_erase y H) (ha.sub hy')
    have ht' : t ∈ B.blank \ H.image (pref f) :=
      mem_sdiff.mpr ⟨(B.blank_mem t).mpr (.inr (by intro b; cases b <;> simp [h0,h1])),
        fun hh => ht (card_le_one.mp hq.le _ hh _ h3)⟩
    have he' : 2*t-(f y).q = key p (f y).b := by
      have hh : (f y).q = 3 := const y hy
      rwa [hh]
    have hname := c.named y hy
    obtain ⟨U,hU,himp,_⟩ := hQ.step c.toCourse (c.sub hy) hya (named_live hname _) ht'
      (hname.via_key hQ.toHand ht' hk (by rw [hQ.age_eq c.toCourse,hca]) he')
    obtain ⟨hHG,hG,hcard,hw⟩ := c.block hn hU (insert_subset_iff.mpr ⟨hy,hA.sub⟩)
      (.inr (by rw [card_insert_of_notMem hya,hca])) hA (hrep.more himp)
    rw [show H \ insert y A = H.erase y \ A by ext; simp;tauto] at hcard hw
    exact ⟨by rw [hHG,hG],hcard,hw⟩
  obtain ⟨A,ha,_⟩ := choose_rep f hz
  refine ⟨(hall A ha).1,T,?_,fun U hU => (hall _ hU).2⟩
  intro x hx he'
  exact (mem_sdiff.mp (mem_erase.mp he').2).2 (mem_image_of_mem _ (mem_erase.mp hx).2)

lemma Requests.single (c : B.Requests G H f) (h : B.Hand P D.anchor B.blank (directions p))
    (hk : Fintype.card I ≠ p) (hg : 2 ≤ H.card) (hq : (H.image (pref f)).card = 1) :
    D.packed := by
  by_contra hn
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < H.card by omega)
  have he := (c.one_jam h hn hk hg hq a ha).1
  have hu := c.large hk
  have ht := B.size
  have hh := B.blank_size
  have hd : ¬Set.InjOn (fun x => (f x).b) H := by
    intro hi
    have hw := card_le_univ (H.image fun x => (f x).b)
    rw [card_image_iff.mpr hi,Fintype.card_bool] at hw
    omega
  unfold Set.InjOn at hd
  push Not at hd
  obtain ⟨x,hx,z,hz,hb,hxz⟩ := hd
  obtain ⟨y,hy,hyn⟩ := not_subset.mp (show ¬H ⊆ {x,z} from fun hs => by
    have := card_le_card hs
    rw [card_pair hxz] at this
    omega)
  obtain ⟨_,T,hj⟩ := c.one_jam h hn hk hg hq y hy
  have hqe := card_le_one.mp hq.le _ (mem_image_of_mem (pref f) (show x ∈ H from hx))
    _ (mem_image_of_mem (pref f) (show z ∈ H from hz))
  exact hj.opposed (mem_erase.mpr ⟨fun h => hyn (by rw [← h];simp),hx⟩)
    (mem_erase.mpr ⟨fun h => hyn (by rw [← h];simp),hz⟩) hxz hqe hb

end Board
end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking.Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)] {D : Plan I V}
  (B : Board D p) (f : V → Ticket p) (A Z : Finset V) (L : V → ZMod p)

/-- Who supplied a particular position, and which is its possible exception? -/
def supplied (u i : ZMod p) :=
  (u ∉ B.blank ∧ i = 0) ∨
  (∃ z ∈ A, pref f z = u ∧ (f z).r = i) ∨
  (∃ z ∈ Z, L z = u ∧ (f z).r = i)

variable {B f A Z L} {G H : Finset V} {P : I → Family V}
  {t u i j : ZMod p} {x : V}

omit [Fintype V] [Fact (Odd p)] [Fact (1 < p)] in
lemma supplied.more (h : B.supplied f A Z L u i) (x : V) :
    B.supplied f (insert x A) Z L u i := by
  rcases h with h|⟨z,hz,hh⟩|h
  · exact .inl h
  · exact .inr (.inl ⟨z,mem_insert_of_mem hz,hh⟩)
  · exact .inr (.inr h)

lemma supplied.patch (c : B.Requests G H f) (h : B.Play G (A ∪ Z) {t} P)
    (ha : A ⊆ H) (hz : Z ⊆ H) (hd : Disjoint Z A)
    (hs : Fintype.card I = p ∨ 2 ≤ A.card)
    (hr : B.represents f A P) (hw : ∀ z ∈ Z, B.active P (L z) (D.omitRow z))
    (hp : B.supplied f A Z L u i) (hne : j ≠ i) (b : Bool) :
    B.patch P (D.anchor ∪ (A ∪ Z)) j (B.R.v b (j + turn b u)) := by
  have hh := h.age_eq c.toCourse
  rw [card_union_of_disjoint hd.symm] at hh
  have hm (z) (hz : z ∈ H) (he : (f z).r = i) : D.omitRow z ≠ some (B.row j) := by
    rw [(c.named _ hz).1,he]
    exact fun h' => hne (B.row.injective (Option.some.inj h')).symm
  rcases hp with ⟨hp,rfl⟩|⟨z,hz,hu,he⟩|⟨z,hz',hu,he⟩
  · rw [B.blank_mem,not_or,not_forall] at hp
    obtain ⟨hk,a,hu⟩ := hp
    rw [not_not] at hu
    subst u
    apply h.toReady.patch_key hk (by omega) a
    rw [Rails.hook,if_neg hne,Rails.cross_mem]
  · subst u
    exact patch_spoke (hr z hz j (hm z (ha hz) he) b) (by omega)
  · subst u
    refine h.toReady.patch_room (hw z hz' j (hm z (hz hz') he) b) ?_
    by_cases hk : Fintype.card I = p
    · exact .inl hk
    right
    have h1 := card_pos.mpr (show Z.Nonempty from ⟨z,hz'⟩)
    have h2 := h.balance
    rw [card_singleton,card_union_of_disjoint hd.symm] at h2
    have h3 := B.blank_size
    have h4 := B.size
    have h5 : p%2 = 1 := Nat.odd_iff.mp Fact.out
    omega

lemma Requests.rescue (c : B.Requests G H f)
    (h : B.Hand P D.anchor B.blank (directions p))
    (ha : Reps f H A) (hs : Fintype.card I = p ∨ 2 ≤ A.card)
    (hx : x ∈ H \ A) (hz : Z = (H \ A).erase x)
    (ht : t ∈ B.blank \ H.image (pref f))
    (hb : ∀ z ∈ H \ A, blocked f A z t)
    (hi : Set.InjOn L Z) (hl : Z.image L = (B.blank \ H.image (pref f)).erase t)
    (hp : B.supplied f A Z L (2*t-pref f x) i)
    (hne : (f x).clash t ≠ i) : D.packed := by
  obtain ⟨Q,hQ,hr⟩ := c.direct h ha.sub ha.inj
  rw [← ha.cover] at hQ
  have hsub : Z ⊆ H \ A := hz ▸ erase_subset _ _
  have hd : Disjoint Z A := disjoint_sdiff_self_left.mono_left hsub
  have ho (z) (hzm : z ∈ Z) : L z ∈ B.blank \ H.image (pref f) ∧ ¬blocked f A z (L z) := by
    have hm := mem_image_of_mem L hzm
    rw [hl] at hm
    exact ⟨(mem_erase.mp hm).2,fun h' => (mem_erase.mp hm).1
      (ha.one h' (hb _ (hsub hzm)))⟩
  obtain ⟨U,hU,himp,hact⟩ := c.run hQ hs ha hr (hsub.trans sdiff_subset) hd L hi ho
  have he : ∀ J : Finset (ZMod p), t ∈ J → J \ J.erase t = {t} := by
    intro J hj
    ext y
    by_cases hy : y = t <;> simp [hy,hj]
  rw [hl,he _ ht] at hU
  obtain ⟨hx,hxa⟩ := mem_sdiff.mp hx
  have hn : t ≠ (f x).q := fun h' => (mem_sdiff.mp ht).2 (mem_image.mpr ⟨x,hx,h'.symm⟩)
  have hname := c.named x hx
  have hu : B.usable U (D.anchor ∪ (A ∪ Z)) x (B.strip t) := by
    apply hname.patch hU.toHand (mem_singleton_self _) hn (f x).b
    rw [Ticket.spare_same]
    exact supplied.patch c hU ha.sub (hsub.trans sdiff_subset) hd hs (hr.more himp)
      hact hp hne _
  have hnx : x ∉ A ∪ Z := by simp [hxa,hz]
  obtain ⟨F,hF,_⟩ := hU.step c.toCourse (c.sub hx) hnx (named_live hname _)
    (mem_singleton_self _) hu
  apply hF.flush c.toCourse
  · intro z hzg hh
    have hzh := c.covers _ hzg hh
    rw [hz]
    by_cases hzx : z = x
    · simp [hzx]
    by_cases hza : z ∈ A <;> simp [hza,hzh,hzx]
  exact hs.imp_right fun h' => h'.trans
    (card_le_card (subset_union_left.trans (subset_insert _ _)))

end CaterpillarPacking.Board

end

section

open Finset
namespace CaterpillarPacking.Board
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)] {D : Plan I V}
  {B : Board D p} {G H : Finset V} {f : V → Ticket p}
  {P : I → Family V} {A Z : Finset V} {L : V → ZMod p} {x y : V} {t : ZMod p}

omit [Fintype V] [Fact (1 < p)] in
lemma second_position (ha : Reps f H (insert x A))
    (ht : t ∈ B.blank \ H.image (pref f))
    (hl : Z.image L = (B.blank \ H.image (pref f)).erase t) :
    ∃ i, B.supplied f A Z L (2*t-pref f x) i := by
  let u := 2*t-pref f x
  have hn : t ≠ pref f x := fun h => (mem_sdiff.mp ht).2
    (mem_image.mpr ⟨x,ha.sub (mem_insert_self _ _),h.symm⟩)
  have ht' : u ≠ t := fun he => hn (by unfold u at he; linear_combination he)
  have hq : u ≠ pref f x := fun he => hn (twice _ _ (by unfold u at he;linear_combination he))
  by_cases hu : u ∉ B.blank
  · exact ⟨0,.inl ⟨hu,rfl⟩⟩
  rw [not_not] at hu
  by_cases hw : u ∈ H.image (pref f)
  · rw [ha.cover,image_insert] at hw
    obtain ⟨z,hz,h⟩ := mem_image.mp ((mem_insert.mp hw).resolve_left hq)
    exact ⟨(f z).r,.inr (.inl ⟨z,hz,h,rfl⟩)⟩
  have hs : u ∈ Z.image L := by rw [hl]; exact mem_erase.mpr ⟨ht',mem_sdiff.mpr ⟨hu,hw⟩⟩
  obtain ⟨z,hz,h⟩ := mem_image.mp hs
  exact ⟨(f z).r,.inr (.inr ⟨z,hz,h,rfl⟩)⟩

/-- Exchange the representative of a repeated position. All other
nonrepresentatives get identical positions in both schedules. The second
repair position is unchanged, but the conflicting row changes. -/
lemma Requests.multiple (c : B.Requests G H f)
    (h : B.Hand P D.anchor B.blank (directions p))
    (hs : Fintype.card I = p ∨ 2 ≤ (H.image (pref f)).card)
    (hx : x ∈ H) (hy : y ∈ H) (hne : x ≠ y) (he : pref f x = pref f y) : D.packed := by
  by_contra hn
  let T := B.blank \ H.image (pref f)
  have hsize (A) (ha : Reps f H A) : Fintype.card I = p ∨ 2 ≤ A.card := by
    rw [ha.cover,card_image_iff.mpr ha.inj] at hs
    exact hs
  have jam : Jam f H T := by
    refine ⟨fun _ hw ht => (mem_sdiff.mp ht).2 (mem_image_of_mem _ hw),?_⟩
    intro A ha
    obtain ⟨Q,hQ,hr⟩ := c.direct h ha.sub ha.inj
    rw [← ha.cover] at hQ
    exact (c.block hn hQ ha.sub (hsize A ha) ha hr).2.2
  obtain ⟨A,hx',hy',ha,hb,t,ht,h1,h2⟩ := jam.exchange hx hy hne he
  have hxA := mem_insert_self x A
  have hyA := mem_insert_self y A
  have hyB := ha.other hxA hy hne he
  have hxB := hb.other hyA hx hne.symm he.symm
  let Z := (H \ insert x A).erase y
  have hz : Z = (H \ insert y A).erase x := by ext; simp [Z];tauto
  have hc : Z.card = (T.erase t).card := by
    have := (jam.forced _ ha).1
    have := card_erase_add_one hyB
    have := card_erase_add_one ht
    unfold Z
    omega
  obtain ⟨L,hi,hl⟩ := assign_free Z (T.erase t) hc.le
  have hl' : Z.image L = T.erase t := eq_of_subset_of_card_le
    (image_subset_iff.mpr hl) (by rw [card_image_iff.mpr hi,hc])
  obtain ⟨i,hp⟩ := second_position (B := B) ha ht hl'
  have hne' : (f x).clash t ≠ (f y).clash t := by
    rw [hb.must hyA he.symm (h2 _ hxB),ha.must hxA he (h1 _ hyB)]
    exact (jam.diff hx hy hne he).symm
  apply hn
  by_cases hxi : (f x).clash t = i
  · have hp' := hp.more x
    rw [he] at hp'
    exact c.rescue h ha (hsize _ ha) hyB rfl ht h1 hi hl' hp'
      (fun he' => hne' (hxi.trans he'.symm))
  exact c.rescue h hb (hsize _ hb) hxB hz ht h2 hi hl' (hp.more y) hxi

lemma Course.pack (c : B.Course G) (h : B.Hand P D.anchor B.blank (directions p)) : D.packed := by
  obtain ⟨H,f,q⟩ := c.requests
  by_cases hi : Set.InjOn (pref f) H
  · exact q.no_repeat h hi
  unfold Set.InjOn at hi
  push Not at hi
  obtain ⟨x,hx,y,hy,he,hne⟩ := hi
  by_cases hs : Fintype.card I = p ∨ 2 ≤ (H.image (pref f)).card
  · exact q.multiple h hs hx hy hne he
  obtain ⟨hk,hs⟩ := not_or.mp hs
  have hh := card_pos.mpr (show (H.image (pref f)).Nonempty from ⟨_,mem_image_of_mem _ hx⟩)
  exact q.single h hk (one_lt_card_iff.mpr ⟨x,y,hx,hy,hne⟩) (by omega)

end CaterpillarPacking.Board

end

/-! ## 20. Labeling the cyclic construction -/

section

open Finset
namespace CaterpillarPacking
variable {V I : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]

/-- Orient the two chosen endpoints of each color. -/
structure Labels (D : Plan I V) where
  v : Bool → I → V
  ends : ∀ i, D.ends i = {v false i,v true i}

variable {D : Plan I V}
omit [Fintype I] [Fintype V] in
lemma Plan.labels (D : Plan I V) (z : Option V) :
    ∃ L : Labels D, ∀ i x, z = some x → x ∈ D.ends i → L.v false i = x := by
  have hall (i : I) : ∃ a b, D.ends i = {a,b} ∧
      ∀ x, z = some x → x ∈ D.ends i → a = x := by
    obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (D.endSize i)
    by_cases hb : z = some b
    · exact ⟨b,a,he.trans (pair_comm _ _),fun _ hx _ => Option.some.inj (hb.symm.trans hx)⟩
    refine ⟨a,b,he,?_⟩
    intro x hx hm
    rw [he,mem_insert,mem_singleton] at hm
    exact (hm.resolve_right (fun hh => hb (by rwa [hh] at hx))).symm
  choose a b h using hall
  exact ⟨⟨fun c => if c then b else a,fun i => (h i).1⟩, fun i => (h i).2⟩

namespace Labels
variable (L : Labels D)

omit [Fintype I] [Fintype V] in
lemma in_ends (b) (i) : L.v b i ∈ D.ends i := by
  cases b <;> simp [L.ends]

omit [Fintype I] [Fintype V] in
lemma in_anchor (b) (i) : L.v b i ∈ D.anchor :=
  D.endSub i (L.in_ends _ _)

omit [Fintype I] [Fintype V] in
lemma distinct (i) : L.v false i ≠ L.v true i := by
  intro he
  have := D.endSize i
  simp [L.ends,he] at this

omit [Fintype I] [Fintype V] in
lemma inj {b c : Bool} {i j} (he : L.v b i = L.v c j) : b = c ∧ i = j := by
  have hij : i = j := by
    by_contra hn
    exact disjoint_left.mp (D.endApart (Set.mem_univ _) (Set.mem_univ _) hn)
      (L.in_ends b i) (he.symm ▸ L.in_ends c j)
  subst j
  exact ⟨by cases b <;> cases c <;> simp_all [L.distinct,Ne.symm (L.distinct _)],rfl⟩

omit [Fintype I] [Fintype V] in
lemma exhaust {x} (hx : x ∈ D.anchor) : ∃ i b, L.v b i = x := by
  obtain ⟨i,hi⟩ := D.exactA x hx
  rw [L.ends,mem_insert,mem_singleton] at hi
  exact ⟨i,hi.elim (fun he => ⟨false,he.symm⟩) (fun he => ⟨true,he.symm⟩)⟩

variable {p : ℕ} [NeZero p] [Fact (Odd p)] (e : ZMod p ↪ I)
def rails : Rails p V where
  v b j := L.v b (e j)
  inj h := ⟨(L.inj h).1,e.injective (L.inj h).2⟩

omit [Fact (Odd p)] [Fintype I] [Fintype V] in
lemma sub : (L.rails e).deck ⊆ D.anchor := by
  intro x hx
  obtain ⟨b,j,rfl⟩ := (L.rails e).deck_mem.mp hx
  exact L.in_anchor b (e j)

omit [NeZero p] [Fact (Odd p)] [Fintype I] [Fintype V] in
lemma cap (j) : D.ends (e j) = (L.rails e).cap j := L.ends _

end Labels

omit [Fintype I] [Fintype V] in
lemma init_relabel {J : Type} (e : J ≃ I) (F : J → Family V)
    (hp : ∀ j, Line D.anchor (D.ends (e j)) (F j))
    (hd : ∀ i j, i ≠ j → Disjoint (F i) (F j)) : Stage D D.anchor (fun i => F (e.symm i)) :=
  Stage.init (fun i => by simpa using hp (e.symm i))
    (fun i _ j _ hij => hd _ _ (e.symm.injective.ne hij))

namespace Board
variable {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]
  {B : Board D p} {P : I → Family V}

lemma start_hand (h : Stage D D.anchor P) (hw : B.wired P)
    (ho : ∀ i, B.outerRow i → (∀ b, B.tip b ∈ P i) ∧ B.bar ∈ P i)
    (hf : ∀ t ∈ B.blank, B.free P t)
    (hs : ∀ d, d ≠ 0 → B.lane P d) :
    B.Hand P D.anchor B.blank (directions p) := by
  have hk : B.keys P := fun h' b j v hv => ⟨B.X b,(B.extra h' b).2,hw h' _ _ _ hv⟩
  have he : age D D.anchor = 0 := Nat.sub_self _
  refine ⟨⟨h,?_,hk,?_⟩,hf,fun t ht => ⟨_,B.keys_active P hk t ht⟩,
    fun d hd => hs d (dir_unit d hd).ne_zero⟩
  · intro i hi
    rw [he]
    have ht := B.outer i hi
    exact card_pos.mpr ⟨B.bar,mem_filter.mpr ⟨(ho i hi).2,insert_subset_iff.mpr
      ⟨mem_compl.mpr (B.extra ht _).2,singleton_subset_iff.mpr (mem_compl.mpr (B.extra ht _).2)⟩⟩⟩
  · exact fun _ => ⟨hw,fun i hi => ⟨(ho i hi).1,fun _ => (ho i hi).2,fun hh => by omega⟩⟩

end Board
end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {V I : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]
  {D : Plan I V}

lemma odd_pack (D : Plan I V) (hk : Fintype.card I = p) (ht : D.trim) : D.packed := by
  let e : ZMod p ≃ I := Fintype.equivOfCardEq (by rw [hk,ZMod.card])
  have : Nonempty I := ⟨e 0⟩
  obtain ⟨L,_⟩ := D.labels none
  let R := L.rails e.toEmbedding
  have he (j) : D.ends (e j) = R.cap j := L.cap e.toEmbedding j
  have hd : D.anchor = R.deck := by
    refine Subset.antisymm ?_ (L.sub _)
    intro x hx
    obtain ⟨i,b,rfl⟩ := L.exhaust hx
    obtain ⟨j,rfl⟩ := e.surjective i
    exact R.in_deck j b
  have no (i) (hi : ∀ j, e j ≠ i) : False :=
    (e.surjective i).elim fun j hj => hi j hj
  let B : Board D p := {
    R := R
    row := e.toEmbedding
    X := fun b => R.v b 0
    base := hd.ge
    size := .inl hk
    cap := fun j _ => he j
    extra := fun hh => (hh hk).elim
    sep := fun hh => (hh hk).elim
    outer := fun i hi => (no i hi).elim
    uniq := fun i _ hi _ => (no i hi).elim }
  let P := fun i => R.rail (e.symm i)
  have hp : Stage D D.anchor P :=
    init_relabel e R.rail (fun j => by rw [he,hd];exact R.rail_line _)
      (fun _ _ hn => R.rail_apart hn)
  have hor (i) (hi : B.outerRow i) : False := no i hi
  have hh : B.Hand P D.anchor B.blank (directions p) := by
    apply Board.start_hand hp (fun h' => (h' hk).elim) (fun i hi => (hor i hi).elim)
    · intro t _ j
      change R.cross j t ∈ R.rail (e.symm (e j))
      rw [e.symm_apply_apply]
      exact R.cross_in _ _
    · intro d hd j b
      change R.side j d b ∈ R.rail (e.symm (e j))
      rw [e.symm_apply_apply]
      exact R.side_in _ _ _ hd
  obtain ⟨W,hW,_⟩ := choose_frame D
  have sc : B.Scope W := ⟨hW,fun _ _ i hi => (hor i hi).elim,.inl hk⟩
  have hp : 1 < p := Fact.out
  obtain ⟨G,hG⟩ := hW.choose_initial ht (3*p - 2*Fintype.card I) (by omega)
  have hc : B.Course G := by
    refine ⟨hG.toCluster,fun _ hx => sc.regular _ (hG.sub (mem_union_right _ hx)),?_,
      fun _ _ => sc.complete hG,fun he => (he hk).elim,?_,
      fun he => (he hk).elim,fun he => (he hk).elim⟩
    · have := hG.len
      have := B.blank_size
      omega
    · exact fun x hx hn => (hn (hd.le hx)).elim
  exact hc.pack hh

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {V I : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]
  {D : Plan I V} (e : Option (ZMod p) ≃ I)

def switchZero (j : ZMod p) := if j = 0 then none else some j

def oldRows : ZMod p ↪ I where
  toFun j := e (switchZero j)
  inj' := by
    intro u v h
    have := e.injective h
    unfold switchZero at this
    split_ifs at this <;> simp_all

def regRows : ZMod p ↪ I where
  toFun j := e (some j)
  inj' _ _ h := Option.some.inj (e.injective h)

omit [DecidableEq I] [Fintype I] [NeZero p] [Fact (Odd p)] [Fact (1 < p)] in
lemma old_other (j) : oldRows e j ≠ e (some 0) := by
  change e (switchZero j) ≠ _
  apply e.injective.ne
  unfold switchZero
  split <;> simp_all

omit [DecidableEq I] [Fintype I] [NeZero p] [Fact (Odd p)] [Fact (1 < p)] in
lemma reg_other (i) (hs : ∀ j, regRows e j ≠ i) : i = e none := by
  obtain ⟨o,rfl⟩ := e.surjective i
  cases o with
  | none => rfl
  | some j => exact (hs j rfl).elim

omit [DecidableEq I] [Fintype I] [NeZero p] [Fact (Odd p)] [Fact (1 < p)] in
lemma old_zero : oldRows e 0 = e none := by simp [oldRows,switchZero]

omit [DecidableEq I] [Fact (Odd p)] [Fact (1 < p)] in
lemma even_size (e : Option (ZMod p) ≃ I) : Fintype.card I = p+1 := by
  rw [← Fintype.card_congr e,Fintype.card_option,ZMod.card]

namespace Labels
variable (L : Labels D)

def bridge : Bridge p V where
  R := L.rails (oldRows e)
  X b := L.v b (e (some 0))
  inj _ _ he := (L.inj he).1
  fresh := by
    intro b hh
    obtain ⟨c,i,hi⟩ := (L.rails (oldRows e)).deck_mem.mp hh
    exact old_other e i (L.inj hi).2

omit [Fact (Odd p)] [Fact (1 < p)] [Fintype I] [Fintype V] in
lemma bridge_cap (j) : D.ends (e (some j)) = (L.bridge e).ends j := by
  by_cases hj : j = 0
  · subst j
    rw [Bridge.ends,if_pos rfl]
    exact L.ends _
  rw [Bridge.ends,if_neg hj]
  have he : oldRows e j = e (some j) := by simp [oldRows,switchZero,hj]
  rw [← he]
  exact L.cap _ _

omit [Fact (Odd p)] [Fact (1 < p)] [Fintype I] [Fintype V] in
lemma wall_cap : D.ends (e none) = (L.bridge e).R.cap 0 := by
  rw [← old_zero e]
  exact L.cap (oldRows e) 0

omit [Fact (Odd p)] [Fact (1 < p)] [Fintype I] [Fintype V] in
lemma bridge_all : D.anchor = (L.bridge e).allV := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨i,b,rfl⟩ := L.exhaust hx
    obtain ⟨o,rfl⟩ := e.surjective i
    cases o with
    | none => rw [← old_zero e]; exact (L.bridge e).v_in 0 b
    | some j =>
      by_cases hj : j = 0
      · subst j
        exact (L.bridge e).x_in b
      rw [← show oldRows e j = e (some j) by simp [oldRows,switchZero,hj]]
      exact (L.bridge e).v_in j b
  · intro x hx
    rcases (L.bridge e).all_mem hx with ⟨b,rfl⟩|⟨b,j,rfl⟩
    · exact L.in_anchor _ _
    · exact L.in_anchor _ _

def board : Board D p where
  R := (L.bridge e).R
  row := regRows e
  X := (L.bridge e).X
  base := L.sub (oldRows e)
  size := .inr (even_size e)
  cap j hj := by
    have hk := even_size e
    have hn := hj.resolve_left (by omega)
    exact (L.bridge_cap e j).trans (if_neg hn)
  extra _ b := ⟨L.in_anchor b _, (L.bridge e).fresh b⟩
  sep _ := (L.bridge e).inj
  outer _ _ := by have := even_size e; omega
  uniq i j hi hj := (reg_other e i hi).trans (reg_other e j hj).symm

omit [Fact (Odd p)] [Fact (1 < p)] [Fintype V] in
lemma board_cover (x) (hx : x ∈ D.anchor) (hn : x ∉ (L.board e).R.deck) :
    ∃ b, (L.board e).X b = x := by
  rw [L.bridge_all e] at hx
  rcases (L.bridge e).all_mem hx with h|h
  · exact h
  exact (hn ((L.bridge e).R.deck_mem.mpr h)).elim

end Labels
end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {V I : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]
  {D : Plan I V} (e : Option (ZMod p) ≃ I) (L : Labels D)

lemma Labels.even_hand :
    ∃ P, (L.board e).Hand P D.anchor (L.board e).blank (directions p) := by
  let M := L.bridge e
  let F : Option (ZMod p) → Family V := fun j => j.elim M.wall M.both
  let P := fun i => F (e.symm i)
  have hp : Stage D D.anchor P := by
    apply init_relabel e F
    · intro j
      rw [L.bridge_all e]
      cases j with
      | none => rw [L.wall_cap e];exact M.wall_line
      | some k => rw [L.bridge_cap e k];exact M.both_line _
    intro i j hij
    cases i <;> cases j
    · contradiction
    · exact (M.wall_apart _).symm
    · exact M.wall_apart _
    exact M.both_apart (fun h => hij (congrArg some h))
  let B := L.board e
  have hk := even_size e
  have hr (j) : P (B.row j) = M.both j := by
    change F (e.symm (e (some j))) = _
    rw [e.symm_apply_apply];rfl
  refine ⟨P, Board.start_hand hp ?_ ?_ ?_ ?_⟩
  · intro _ b j v hv
    rw [hr]
    exact M.both_arm j b hv
  · intro i hi
    rw [reg_other e i hi, show P (e none) = M.wall by unfold P; rw [e.symm_apply_apply];rfl]
    refine ⟨?_,M.bar_in⟩
    intro b
    have hh := M.plank_in 0 b
    simp only [Bridge.plank,Bridge.leg,if_true,zero_add] at hh
    exact hh
  · intro t ht j
    rw [hr]
    exact M.both_cross j (((B.blank_mem _).mp ht).resolve_left (by omega))
  intro d hd j b
  rw [hr]
  exact M.both_side _ _ hd

omit [Fact (Odd p)] [Fact (1 < p)] [Fintype V] in
lemma Labels.even_loc (h : ZMod p) : (L.board e).R.v false h = L.v false (e (switchZero h)) :=
  rfl

def renameAt {J K : Type} [DecidableEq K] (g : J ≃ K) (x : J) (y : K) :=
  g.trans (Equiv.swap (g x) y)

lemma renamed {J K : Type} [DecidableEq K] (g : J ≃ K) (x : J) (y : K) :
    renameAt g x y x = y := by simp [renameAt]

lemma unaffected {J K : Type} [DecidableEq K] {g : J ≃ K} {x x' : J} {y y' : K}
    (hne : x' ≠ x) (hny : y' ≠ y) (h : g x' = y') :
    renameAt g x y x' = y' := by
  change Equiv.swap (g x) y (g x') = _
  exact (Equiv.swap_apply_of_ne_of_ne (g.injective.ne hne) (h.trans_ne hny)).trans h

omit [Fact (Odd p)] [Fact (1 < p)] in
lemma pin_rows (hk : Fintype.card I = p+1) (w n : I) (hn : n ≠ w) :
    ∃ g : Option (ZMod p) ≃ I, g none = w ∧ g (some (-1)) = n := by
  let g : Option (ZMod p) ≃ I :=
    Fintype.equivOfCardEq (by rw [Fintype.card_option,ZMod.card,hk])
  exact ⟨renameAt (renameAt g none w) (some (-1)) n,
    unaffected (by simp) hn.symm (renamed _ _ _),renamed _ _ _⟩

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {V I : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]
  {D : Plan I V} {G W : Finset V}

omit [Fact (Odd p)] in
/-- Put the chosen parent's label at h, its omitted row at h−3,
and a possible dependent request at −1. -/
lemma pin_three (hp : 5 ≤ p) (hk : Fintype.card I = p+1) {w n r l : I}
    (hn : n ≠ w) (hr : r ≠ w) (hrn : r ≠ n) (hrl : r ≠ l) :
    ∃ (e : Option (ZMod p) ≃ I) (h : ZMod p),
      e none = w ∧ e (some (-1)) = n ∧ e (some (h-3)) = r ∧ e (switchZero h) = l := by
  obtain ⟨g,hw,hg⟩ := pin_rows hk w n hn
  obtain ⟨h30,_,h10,h11,_,_,_,_,h20,h21⟩ := small_values hp
  obtain ⟨f,h,hfw,hfn,hfl,h2⟩ : ∃ (f : Option (ZMod p) ≃ I) (h : ZMod p),
      f none = w ∧ f (some (-1)) = n ∧ f (switchZero h) = l ∧ h ≠ 2 := by
    by_cases hl : l = w
    · exact ⟨g,0,hw,hg,by simp [switchZero,hl,hw],h20.symm⟩
    by_cases hl' : l = n
    · refine ⟨g,-1,hw,hg,by simp [switchZero,h10,hg,hl'],?_⟩
      intro he
      exact h30 (by linear_combination -he)
    refine ⟨renameAt g (some 1) l,1,unaffected (by simp) (Ne.symm hl) hw,
      unaffected (by simp [h11]) (Ne.symm hl') hg,?_,h21.symm⟩
    rw [switchZero,if_neg one_ne_zero,renamed]
  have hh : h-3 ≠ -1 := fun he => h2 (by linear_combination he)
  exact ⟨renameAt f (some (h-3)) r,h,unaffected (by simp) hr.symm hfw,
    unaffected (by simp [Ne.symm hh]) hrn.symm hfn,renamed _ _ _,
    unaffected (by
      unfold switchZero
      split
      · simp
      intro he
      have := Option.some.inj he
      exact h30 (by linear_combination this)) hrl.symm hfl⟩

def Plan.follower (D : Plan I V) (G : Finset V) (n : I) :=
  ∀ x, D.seed G x → (∀ z, D.seed G z → z = x) →
    2 ≤ G.card → ∃ y ∈ G, y ≠ x ∧ D.parent y = x ∧ D.omitRow y = some n

lemma Cluster.follower (h : Cluster D G) (hk : 3 ≤ Fintype.card I) {w r : I}
    (hw : ∀ x ∈ G, D.omitRow x ≠ some w)
    (hr : r = w ∨ ∃ x, D.seed G x ∧ D.omitRow x = some r) :
    ∃ n : I, n ≠ w ∧ r ≠ n ∧ D.follower G n := by
  by_cases ha : ∃ x, D.seed G x ∧ (∀ z, D.seed G z → z = x) ∧ 2 ≤ G.card
  · obtain ⟨x,hx,hu,hg⟩ := ha
    obtain ⟨y,hy,hne,hp,ho⟩ := h.second hx hu hg
    obtain ⟨n,hn⟩ := Option.ne_none_iff_exists.mp ho
    have hnw : n ≠ w := fun h' => hw y hy (by rw [← hn,h'])
    refine ⟨n,hnw,?_,?_⟩
    · rcases hr with rfl|⟨z,hz,hz'⟩
      · exact hnw.symm
      intro he
      exact (D.notLeaf y n hn.symm).2 (by rw [hp,← hu z hz,hz',he])
    · intro z hz _ _
      rw [hu z hz]
      exact ⟨y,hy,hne,hp,hn.symm⟩
  have hs : ¬(univ : Finset I) ⊆ {w,r} := by
    intro hu
    have hh := (card_le_card hu).trans (card_insert_le _ _)
    rw [card_univ,card_singleton] at hh
    omega
  obtain ⟨n,_,hn⟩ := not_subset.mp hs
  rw [mem_insert,mem_singleton,not_or] at hn
  exact ⟨n,hn.1,Ne.symm hn.2,fun x hx hu hg => (ha ⟨x,hx,hu,hg⟩).elim⟩

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {V I : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {p : ℕ} [NeZero p] [Fact (Odd p)] [Fact (1 < p)]
  {D : Plan I V} {G W : Finset V} {w : I}

omit [Fact (Odd p)] in
lemma Cluster.place (h : Cluster D G) (hp : 5 ≤ p) (hk : Fintype.card I = p+1)
    (hw : ∀ x ∈ G, D.omitRow x ≠ some w) :
    ∃ (e : Option (ZMod p) ≃ I) (L : Labels D), e none = w ∧ D.follower G (e (some (-1))) ∧
      ((∃ z, D.seed G z ∧ D.omitRow z ≠ none) →
        ∃ x ∈ G, ∃ a : Ticket p, (L.board e).named x a ∧ a.q = 3) := by
  by_cases hs : ∃ z, D.seed G z ∧ D.omitRow z ≠ none
  · obtain ⟨x,hx,hne⟩ := hs
    obtain ⟨r,hr⟩ := Option.ne_none_iff_exists.mp hne
    obtain ⟨l,hl⟩ := D.exactA _ (hx.2.resolve_left hne)
    have hrw : r ≠ w := fun he => hw _ hx.1 (by rw [← hr,he])
    have hrl : r ≠ l := fun he => (D.notLeaf x r hr.symm).1 (he.symm ▸ hl)
    obtain ⟨n,hn,hrn,hf⟩ := h.follower (by omega) hw (.inr ⟨x,hx,hr.symm⟩)
    obtain ⟨e,j,hew,hen,her,hel⟩ := pin_three hp hk hn hrw hrn hrl
    obtain ⟨L,hL⟩ := D.labels (some (D.parent x))
    refine ⟨e,L,hew,by rwa [hen],fun _ => ⟨x,hx.1,⟨false,j-3,3⟩,?_,rfl⟩⟩
    constructor
    · change D.omitRow x = some (e (some (j-3)))
      rw [her,hr]
    · change D.parent x = (L.board e).R.v false (j-3+3)
      rw [sub_add_cancel,Labels.even_loc,hel,hL l _ rfl hl]
  obtain ⟨n,hn,_,hf⟩ := h.follower (r := w) (by omega) hw (.inl rfl)
  obtain ⟨e,hew,hen⟩ := pin_rows hk w n hn
  obtain ⟨L,_⟩ := D.labels none
  exact ⟨e,L,hew,by rwa [hen],fun h' => (hs h').elim⟩

lemma even_pack (D : Plan I V) (hp : 5 ≤ p) (hk : Fintype.card I = p+1) (ht : D.trim) :
    D.packed := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨W,hW,w,hw⟩ := choose_frame D
  obtain ⟨G,hG⟩ := hW.choose_initial ht (3*p - 2*Fintype.card I) (by omega)
  obtain ⟨e,L,he,hn,hm⟩ := hG.toCluster.place hp hk
    (w := w) (fun _ hx => hw _ (hG.sub (mem_union_right _ hx)))
  let B := L.board e
  have sc : B.Scope W := by
    refine ⟨hW,?_,.inr ⟨hk,hp⟩⟩
    intro x hx i hi
    rw [reg_other e i hi,he]
    exact hw x hx
  have hc : B.Course G := by
    refine ⟨hG.toCluster,fun _ hx => sc.regular _ (hG.sub (mem_union_right _ hx)),?_,
      fun _ _ => sc.complete hG,fun _ => hp,L.board_cover e,fun _ => hm,fun _ => hn⟩
    have := hG.len
    have := B.blank_size
    omega
  obtain ⟨P,hP⟩ := L.even_hand e
  exact hc.pack hP

lemma many_pack (D : Plan I V) (hk : 3 ≤ Fintype.card I) (hn : Fintype.card I ≠ 4)
    (ht : D.trim) : D.packed := by
  let k := Fintype.card I
  by_cases h : k % 2 = 1
  · have : NeZero k := ⟨by unfold k;omega⟩
    have : Fact (1 < k) := ⟨by unfold k;omega⟩
    have : Fact (Odd k) := ⟨Nat.odd_iff.mpr h⟩
    exact odd_pack (p := k) D rfl ht
  have : NeZero (k-1) := ⟨by unfold k;omega⟩
  have : Fact (1 < k-1) := ⟨by unfold k;omega⟩
  have : Fact (Odd (k-1)) := ⟨Nat.odd_iff.mpr (by unfold k at *;omega)⟩
  exact even_pack (p := k-1) D (by unfold k at *;omega) (by unfold k;omega) ht

end CaterpillarPacking

end

/-! ## 21. The small path arrays -/

section

open Finset
namespace CaterpillarPacking
variable {V Y : Type} [DecidableEq V] [DecidableEq Y]
  {B E : Finset Y} {F : Family Y} (f : Y ↪ V)

def push (F : Family Y) := F.image fun e => e.image f

omit [DecidableEq Y] in
lemma push_mem {e} (he : e ∈ F) : e.image f ∈ push f F :=
  mem_image_of_mem _ he

omit [DecidableEq Y] in
lemma push_apart {G : Family Y} (h : Disjoint F G) : Disjoint (push f F) (push f G) := by
  rw [disjoint_left]
  intro e he hg
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨b,hb,hb'⟩ := mem_image.mp hg
  have hba : b = a := image_injective f.injective hb'
  exact disjoint_left.mp h ha (hba ▸ hb)

lemma Line.push (h : Line B E F) :
    Line (B.image f) (E.image f) (CaterpillarPacking.push f F) := by
  refine ⟨by rw [card_image_of_injective _ f.injective,h.ends],
    image_subset_image h.sub, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    rw [card_image_of_injective _ f.injective,h.pair _ ha]
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact image_subset_image (h.supp _ ha)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have he : atV (CaterpillarPacking.push f F) (f y) =
        (atV F y).image (fun e => e.image f) := by
      unfold atV CaterpillarPacking.push
      rw [filter_image]
      simp
    rw [he,card_image_of_injective _ (image_injective f.injective)]
    simpa using h.deg y hy
  · intro P hp x hx hpx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact h.conn (fun c => P (f c)) (fun c d h' => hp _ _ (by
      simpa using push_mem f h')) a ha hpx b hb

variable {m : ℕ}
def edgesOf (v : Fin (m+1) → Y) : Family Y :=
  univ.image fun i : Fin m => {v i.castSucc,v i.succ}

lemma line_by_order [Fintype Y] (v : Fin (m+1) → Y)
    (h : ∀ x, ∃ i, v i = x) (he : E.card = 2)
    (hp : ∀ e ∈ edgesOf v, e.card = 2)
    (hd : ∀ x, (atV (edgesOf v) x).card + (if x ∈ E then 1 else 0) = 2) :
    Line univ E (edgesOf v) := by
  refine ⟨he,subset_univ _,hp,fun _ _ => subset_univ _, fun x _ => hd x,?_⟩
  intro Q hQ a _ ha b _
  have adj (i : Fin m) : ({v i.castSucc,v i.succ} : Finset Y) ∈ edgesOf v :=
    mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have tr (i) : Q (v 0) ↔ Q (v i) := by
    induction i using Fin.induction with
    | zero => exact Iff.rfl
    | succ i ih => exact ih.trans ⟨hQ _ _ (adj i),hQ _ _ (by rw [pair_comm]; exact adj i)⟩
  obtain ⟨i,rfl⟩ := h a
  obtain ⟨j,rfl⟩ := h b
  exact (tr j).mp ((tr i).mpr ha)

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {D : Plan I V} {k : ℕ}

abbrev Point (k : ℕ) := Bool × Fin k

def endsAt (i : Fin k) := ({(false,i),(true,i)} : Finset (Point k))

lemma endsAt_mem {x : Point k} {i} : x ∈ endsAt i ↔ x.2 = i := by
  obtain ⟨b,j⟩ := x
  cases b <;> simp [endsAt]

structure Mini (k : ℕ) where
  F : Fin k → Family (Point k)
  opp : Fin k → Fin k
  lines : ∀ i, Line univ (endsAt i) (F i)
  disj : ∀ i j, i ≠ j → Disjoint (F i) (F j)
  dia : ∀ i, endsAt (opp i) ∈ F i
  inj : ∀ i j, opp i = opp j → i = j
  other : 1 < k → ∀ i, opp i ≠ i

def Mini.left (M : Mini k) (i : Fin k) := (M.F i).erase (endsAt (M.opp i))

variable (L : Labels D) (e : Fin k ≃ I)
def Labels.chart : Point k ↪ V where
  toFun x := L.v x.1 (e x.2)
  inj' _ _ h := Prod.ext (L.inj h).1 (e.injective (L.inj h).2)

omit [Fintype I] [Fintype V] in
lemma Labels.chart_all : univ.image (L.chart e) = D.anchor := by
  ext v
  constructor
  · intro hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact L.in_anchor _ _
  · intro hv
    obtain ⟨i,b,rfl⟩ := L.exhaust hv
    exact mem_image.mpr ⟨(b,e.symm i),mem_univ _,by change L.v b (e (e.symm i)) = _;rw [e.apply_symm_apply]⟩

omit [Fintype I] [Fintype V] in
lemma Labels.chart_cap (i : Fin k) : (endsAt i).image (L.chart e) = D.ends (e i) := by
  rw [endsAt,image_insert,image_singleton,L.ends];rfl

omit [Fintype I] [Fintype V] in
lemma Mini.start (M : Mini k) : Stage D D.anchor (fun i => push (L.chart e) (M.F (e.symm i))) := by
  apply init_relabel e (fun j => push (L.chart e) (M.F j))
  · intro j
    have := (M.lines j).push (L.chart e)
    rwa [L.chart_all e,L.chart_cap e] at this
  · exact fun _ _ hij => push_apart _ (M.disj _ _ hij)

def Listed (P : I → Family V) (F : Fin k → Family (Point k)) :=
  ∀ i, ∀ a ∈ F i, a.image (L.chart e) ∈ P (e i)

omit [Fintype V] in
lemma Mini.label (M : Mini k) (D : Plan I V) (hk : Fintype.card I = k)
    {x : V} (hl : D.live D.anchor x) :
    ∃ e : Fin k ≃ I, ∀ i : Fin k, D.omitRow x ≠ some (e i) → D.omitRow x ≠ none →
      D.parent x ∉ D.ends (e (M.opp i)) := by
  let g : Fin k ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hk])
  by_cases hn : D.omitRow x = none
  · exact ⟨g,fun _ _ h' => (h' hn).elim⟩
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists.mp hn
  obtain ⟨j,hj⟩ := D.exactA _ (hl.resolve_left hn)
  have hij : i ≠ j := fun hh => (D.notLeaf _ _ hi.symm).1 (hh.symm ▸ hj)
  have h2 : 1 < k := by
    rw [← hk, ← card_univ]
    exact one_lt_card_iff.mpr ⟨i,j,mem_univ _,mem_univ _,hij⟩
  let r := g.symm i
  let e := renameAt g (M.opp r) j
  have he : e r = i := unaffected (M.other h2 r).symm hij (g.apply_symm_apply i)
  have hf : e (M.opp r) = j := renamed _ _ _
  refine ⟨e,?_⟩
  intro s hs _ hm
  have hje : e (M.opp s) = j := by
    by_contra h'
    exact disjoint_left.mp (D.endApart (Set.mem_univ _) (Set.mem_univ _) h') hm hj
  have hsr := M.inj s r (e.injective (hje.trans hf.symm))
  exact hs (by rw [hsr,he,hi])

lemma Plan.beginning (D : Plan I V) (ht : D.trim) (hn : D.anchor ≠ univ) :
    ∃ x ∉ D.anchor, D.live D.anchor x ∧ D.normal (insert x D.anchor) := by
  by_cases ho : D.normal D.anchor
  · have he : Frame D univ := ⟨subset_univ _,fun _ _ => .inr (mem_univ _),
      Plan.normal_more ho (subset_univ _),.inl rfl⟩
    obtain ⟨x,_,hx,hl⟩ := he.step Subset.rfl (subset_univ _) hn
    exact ⟨x,hx,hl,Plan.normal_more ho (subset_insert _ _)⟩
  unfold Plan.normal at ho
  push Not at ho
  obtain ⟨x,hx,he⟩ := ho
  refine ⟨x,hx,.inl he,?_⟩
  intro y hy ho
  rw [mem_insert,not_or] at hy
  exact hy.1 (ht y hy.2 ho x hx he)

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {D : Plan I V} {k : ℕ} {L : Labels D} {e : Fin k ≃ I}
  {F : Fin k → Family (Point k)} {P : I → Family V} {S : Finset V}

def playAt (F : Fin k → Family (Point k)) (r : Fin k) (z : Point k)
    (M : Fin k → Finset (Point k)) : Prop :=
  ∀ i, i ≠ r → M i ∈ F i ∧ z ∉ M i ∧
    ∀ j, j ≠ r → i ≠ j → Disjoint (M i) (M j)

def deduct (F : Fin k → Family (Point k)) (r : Fin k) (M : Fin k → Finset (Point k))
    (i : Fin k) := if i = r then F i else (F i).erase (M i)

def Robust : ℕ → (Fin k → Family (Point k)) → Prop
  | 0, _ => True
  | n+1, F => ∀ (r : Fin k) (z : Point k), z.2 ≠ r →
      ∃ M, playAt F r z M ∧ Robust n (deduct F r M)

omit [Fintype I] [Fintype V] in
lemma chart_disj (L : Labels D) (e : Fin k ≃ I) {a b : Finset (Point k)}
    (hd : Disjoint a b) : Disjoint (a.image (L.chart e)) (b.image (L.chart e)) := by
  rw [disjoint_left]
  intro y ha hb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,he⟩ := mem_image.mp hb
  exact disjoint_left.mp hd hu ((L.chart e).injective he ▸ hv)

omit [Fintype I] [Fintype V] in
lemma Listed.next (hf : Listed L e P F) (h : Stage D S P) (M₀ : Mini k)
    (hk : 1 < k) {x : V} (hx : x ∉ S) (hl : D.live S x) (ho : D.omitRow x ≠ none)
    {n : ℕ} (hr : Robust (n+1) F) :
    ∃ Q G, Stage D (insert x S) Q ∧ Listed L e Q G ∧ Robust n G := by
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists.mp ho
  obtain ⟨r,rfl⟩ := e.surjective i
  have he (j : Fin k) : D.omitRow x ≠ some (e j) ↔ j ≠ r := by simp [← hi,ne_comm]
  obtain ⟨z,hz,hp⟩ : ∃ z : Point k, z.2 ≠ r ∧
      ∀ a : Finset (Point k), z ∉ a → D.parent x ∉ a.image (L.chart e) := by
    by_cases ha : D.parent x ∈ D.anchor
    · rw [← L.chart_all e] at ha
      obtain ⟨z,_,hz⟩ := mem_image.mp ha
      refine ⟨z,?_,fun a hn => by rw [← hz];simpa using hn⟩
      intro hz'
      apply (D.notLeaf x _ hi.symm).1
      rw [← L.chart_cap e,← hz]
      exact mem_image_of_mem _ (endsAt_mem.mpr hz')
    exact ⟨(false,M₀.opp r),M₀.other hk r,fun a _ hn =>
      ha (by rw [← L.chart_all e];exact image_subset_image (subset_univ a) hn)⟩
  obtain ⟨M,hm,hr'⟩ := hr r z hz
  let U := fun i => (M (e.symm i)).image (L.chart e)
  have hu (j) : U (e j) = (M j).image (L.chart e) := by simp [U]
  have hmove : Move D P x U := by
    constructor
    · intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [he,hu]
      exact fun hj => hf _ _ (hm j hj).1
    · intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [he,hu]
      exact fun hj _ => hp _ (hm j hj).2.1
    · intro i j
      obtain ⟨a,rfl⟩ := e.surjective i
      obtain ⟨b,rfl⟩ := e.surjective j
      rw [he,he,hu,hu]
      exact fun ha hb hn => chart_disj L e ((hm a ha).2.2 b hb (fun h' => hn (by rw [h'])))
  refine ⟨_,_,h.add hx hl hmove,?_,hr'⟩
  intro j a ha
  by_cases hj : j = r
  · rw [deduct,if_pos hj] at ha
    exact advance_keep (hf _ _ ha) (fun h' => ((he _).mp h' hj).elim)
  rw [deduct,if_neg hj] at ha
  obtain ⟨ha',ha⟩ := mem_erase.mp ha
  exact advance_keep (hf _ _ ha) (fun _ h' => ha'
    (image_injective (L.chart e).injective (h'.trans (hu _))))

lemma Listed.finish (M₀ : Mini k) {n : ℕ} (hk : 0 < n → 1 < k)
    (hf : Listed L e P F) (h : Stage D S P) (hn : D.normal S)
    (hr : Robust n F) (hc : 3 * Fintype.card I + threshold (Fintype.card I) ≤ S.card+n+2) :
    D.packed := by
  induction n generalizing F S P with
  | zero => exact h.finish (.inr (by simpa using hc)) hn
  | succ n ih =>
    by_cases hs : S = univ
    · exact ⟨P,hs ▸ h⟩
    obtain ⟨x,hx,hl⟩ := h.step_possible hs
    obtain ⟨Q,G,hq,hg,hg'⟩ := hf.next h M₀ (hk (by omega)) hx hl (hn _ hx) hr
    exact ih (fun _ => hk (by omega)) hg hq (Plan.normal_more hn (subset_insert _ _))
      hg' (by rw [card_insert_of_notMem hx];omega)

end CaterpillarPacking

end

section

open Finset
namespace CaterpillarPacking
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V] {k : ℕ}

lemma Mini.pack (M : Mini k) (D : Plan I V) (ht : D.trim) (hk : Fintype.card I = k)
    (n : ℕ) (hr : Robust n M.left) (hn : 0 < n → 1 < k)
    (hc : 3*k + threshold k ≤ 2*k+1+n+2) : D.packed := by
  obtain ⟨L,_⟩ := D.labels none
  by_cases he : D.anchor = univ
  · let e : Fin k ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hk])
    exact ⟨_,he ▸ M.start L e⟩
  obtain ⟨x,hx,hl,ho⟩ := D.beginning ht he
  obtain ⟨e,hp⟩ := M.label D hk hl
  let U := fun i => D.ends (e (M.opp (e.symm i)))
  have hu (j) : U (e j) = (endsAt (M.opp j)).image (L.chart e) := by simp [U,L.chart_cap]
  let P := fun i => push (L.chart e) (M.F (e.symm i))
  have hmove : Move D P x U := by
    constructor
    · intro i _
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [hu]
      simpa [P] using push_mem (L.chart e) (M.dia j)
    · intro i hi hn
      obtain ⟨j,rfl⟩ := e.surjective i
      simpa [U] using hp _ hi hn
    · intro i j _ _ hij
      apply D.endApart (Set.mem_univ _) (Set.mem_univ _)
      exact fun h => hij (e.symm.injective (M.inj _ _ (e.injective h)))
  have h := (M.start L e).add hx hl hmove
  have hf : Listed L e (advance D P x U) M.left := by
    intro i a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    refine advance_keep ?_ (fun _ h' => hne
      (image_injective (L.chart e).injective (h'.trans (hu _))))
    simpa [P] using push_mem (L.chart e) ha
  exact hf.finish M hn h ho hr (by rw [card_insert_of_notMem hx,D.count,hk];exact hc)

def paths1 (_i : Fin 1) : Fin 2 → Point 1 := ![(false,0),(true,0)]
def paths2 (i : Fin 2) : Fin 4 → Point 2 :=
  if i = 0 then ![(false,0),(false,1),(true,1),(true,0)]
  else ![(false,1),(true,0),(false,0),(true,1)]

def tiny1 : Mini 1 where
  F i := edgesOf (paths1 i)
  opp := id
  lines := by
    have hc : ∀ i, ∀ x, ∃ a, paths1 i a = x := by decide
    have hp : ∀ i, ∀ e ∈ edgesOf (paths1 i), e.card = 2 := by decide
    have hd : ∀ i x, (atV (edgesOf (paths1 i)) x).card +
        (if x ∈ endsAt i then 1 else 0) = 2 := by decide
    exact fun i => line_by_order _ (hc i) (card_pair (by simp)) (hp i) (hd i)
  disj := by decide
  dia := by decide
  inj := by decide
  other := by decide

def tiny2 : Mini 2 where
  F i := edgesOf (paths2 i)
  opp i := i+1
  lines := by
    have hc : ∀ i, ∀ x, ∃ a, paths2 i a = x := by decide
    have hp : ∀ i, ∀ e ∈ edgesOf (paths2 i), e.card = 2 := by decide
    have hd : ∀ i x, (atV (edgesOf (paths2 i)) x).card +
        (if x ∈ endsAt i then 1 else 0) = 2 := by decide
    exact fun i => line_by_order _ (hc i) (card_pair (by simp)) (hp i) (hd i)
  disj := by decide
  dia := by decide
  inj := by decide
  other := by decide

end CaterpillarPacking

end

/-! ## 22. A two-step certificate on eight anchors -/

section

open Finset
namespace CaterpillarPacking.Four

def point (i : Fin 8) : Point 4 := (decide (4 ≤ i.val),⟨i.val % 4,by omega⟩)
def order (i : Fin 4) (j : Fin 8) :=
  point ((⟨i.val,by omega⟩ : Fin 8) + (![0,1,7,2,6,3,5,4] : Fin 8 → Fin 8) j)

set_option maxHeartbeats 2000000 in
def seed : Mini 4 where
  F i := edgesOf (order i)
  opp i := i+2
  lines := by
    have hc : ∀ i, ∀ x, ∃ a, order i a = x := by decide +kernel
    have hp : ∀ i, ∀ e ∈ edgesOf (order i), e.card = 2 := by decide +kernel
    have hd : ∀ i x, (atV (edgesOf (order i)) x).card +
        (if x ∈ endsAt i then 1 else 0) = 2 := by decide +kernel
    exact fun i => line_by_order _ (hc i) (card_pair (by simp)) (hp i) (hd i)
  disj := by decide +kernel
  dia := by decide +kernel
  inj := by decide
  other := by decide

/-- Rows rotate with the omission. Relative to row zero, the three
classes of allowed parents are {1,5}, {2,3}, {6,7} in cyclic coordinates.
Each entry is the zero-based edge number within its path. The first
column (the omitted row) is ignored. -/
def bank4 : Fin 3 → Fin 3 → Fin 4 → Fin 7 :=
  ![![![0,2,6,1], ![0,4,4,4], ![0,2,2,2]],
    ![![0,2,6,1], ![0,4,4,4], ![0,0,4,0]],
    ![![0,4,0,5], ![0,6,2,6], ![0,2,2,2]]]

def groupOf (r : Fin 4) (z : Point 4) : Fin 3 :=
  if z.2 = r+1 then 0 else if z.1 = decide (z.2 < r) then 1 else 2

def idx (s : Fin 3) (r : Fin 4) (g : Fin 3) (i : Fin 4) :=
  let a := bank4 s g (i-r)
  if i < r then 6-a else a

def pick (s : Fin 3) (r : Fin 4) (g : Fin 3) (i : Fin 4) :=
  let a := idx s r g i
  ({order i a.castSucc,order i a.succ} : Finset (Point 4))

set_option maxHeartbeats 4000000 in
lemma works : ∀ s r z, z.2 ≠ r → playAt seed.left r z (pick s r (groupOf r z)) := by
  unfold playAt
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma next : ∀ (r : Fin 4) (g : Fin 3) (u : Fin 4) (a : Fin 3),
    ∃ s : Fin 3, s ≠ 0 ∧ ∀ i, i ≠ u → i ≠ r → pick s u a i ≠ pick 0 r g i := by
  decide +kernel

lemma two : Robust 2 seed.left := by
  intro r z hz
  refine ⟨_,works 0 r z hz,?_⟩
  intro u y hy
  obtain ⟨s,_,hs⟩ := next r (groupOf r z) u (groupOf u y)
  refine ⟨pick s u (groupOf u y),?_,trivial⟩
  intro i hi
  obtain ⟨hm,ha⟩ := works s u y hy i hi
  refine ⟨?_,ha⟩
  unfold deduct
  split
  · exact hm
  · exact mem_erase.mpr ⟨hs i hi ‹_›,hm⟩

end CaterpillarPacking.Four

end

/-! ## 23. Padding and conclusion -/

section

open Finset OMA.S_arxiv_1905_05986
namespace CaterpillarPacking

lemma plan_packed {n k : ℕ} (D : Plan (Fin k) (Fin n)) (hk : 0 < k) (ht : D.trim) :
    D.packed := by
  have hc := Fintype.card_fin k
  by_cases h1 : k = 1
  · exact tiny1.pack D ht (hc.trans h1) 0 trivial (by decide) (by decide)
  by_cases h2 : k = 2
  · exact tiny2.pack D ht (hc.trans h2) 0 trivial (by decide) (by decide)
  by_cases h4 : k = 4
  · exact Four.seed.pack D ht (hc.trans h4) 2 Four.two (by decide) (by decide)
  exact many_pack D (by omega) (by omega) ht

def never {n k : ℕ} (A : Fin k → Fin n → ℕ) :=
  univ.filter fun x => ∀ i, A i x ≠ 1

-- The padding argument is the reduction arxiv-1905.05986.R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-1905.05986.R1.lean
-- Here we implement it directly as recursion on the number of vertices
-- that are never leaves. The extra row prescribes a path.
lemma pack_matrix (n k : ℕ) (A : Fin k → Fin n → ℕ)
    (hp : ∀ i x, 0 < A i x) (hr : ∀ i, ∑ x, A i x + 2 = 2*n)
    (hd : ∀ x i j, A i x = 1 → A j x = 1 → i = j) :
    ∃ T : Fin k → SimpleGraph (Fin n), (∀ i, IsCaterpillar (T i)) ∧
      (∀ i x, deg (T i) x = A i x) ∧
      ∀ i j, i ≠ j → Disjoint (T i).edgeSet (T j).edgeSet := by
  by_cases hk : k = 0
  · subst k
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  by_cases ht : (never A).card ≤ 1
  · obtain ⟨D,ht',ha⟩ := make_plan A hp (by simpa using hr) hd (by
      convert ht using 1
      unfold never
      congr 2)
    obtain ⟨P,hP⟩ := plan_packed D (by omega) ht'
    exact realize hr ha hP
  obtain ⟨x,y,hx,hy,hne⟩ := one_lt_card_iff.mp (lt_of_not_ge ht)
  let E : Finset (Fin n) := {x,y}
  let b := fun z => if z ∈ E then 1 else 2
  have hb (z) : b z = 1 ↔ z ∈ E := by simp [b]
  have hw : ∑ z, b z + 2 = 2*n := by
    have hs (z) : b z + (if z ∈ E then 1 else 0) = 2 := by unfold b;split <;> decide
    have hm := sum_const_nat (s := univ) (m := 2) (fun z _ => hs z)
    rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,card_univ,
      Fintype.card_fin,show E.card = 2 from card_pair hne] at hm
    omega
  have hsep (z) (hz : b z = 1) (i) : A i z ≠ 1 := by
    have hz' := (hb z).mp hz
    rcases mem_insert.mp hz' with rfl|hz'
    · exact (mem_filter.mp hx).2 i
    rw [mem_singleton.mp hz']
    exact (mem_filter.mp hy).2 i
  let B := Fin.cons (α := fun _ => Fin n → ℕ) b A
  have hs (i : Fin k) : B i.succ = A i := Fin.cons_succ ..
  have h0 : B 0 = b := Fin.cons_zero ..
  have hp' : ∀ i z, 0 < B i z := by
    rw [Fin.forall_fin_succ]
    exact ⟨fun z => by rw [h0];unfold b;split <;> decide,fun i => by rw [hs];exact hp i⟩
  have hr' : ∀ i, ∑ z, B i z + 2 = 2*n := by
    rw [Fin.forall_fin_succ]
    exact ⟨by rwa [h0],fun i => by rw [hs];exact hr i⟩
  have hd' : ∀ z i j, B i z = 1 → B j z = 1 → i = j := by
    intro z
    simp only [Fin.forall_fin_succ,h0,hs]
    exact ⟨⟨fun _ _ => trivial,fun i h₁ h₂ => (hsep _ h₁ i h₂).elim⟩,
      fun i => ⟨fun h₁ h₂ => (hsep _ h₂ i h₁).elim,
        fun j h₁ h₂ => congrArg Fin.succ (hd z i j h₁ h₂)⟩⟩
  have hlt : (never B).card < (never A).card := by
    apply card_lt_card
    refine ⟨?_,fun h => (mem_filter.mp (h hx)).2 0 (by rw [h0,hb]; simp [E])⟩
    exact fun z hz => mem_filter.mpr ⟨mem_univ _,fun i => by
      rw [← hs i]; exact (mem_filter.mp hz).2 i.succ⟩
  obtain ⟨T,hT,hA,hD⟩ := pack_matrix n (k+1) B hp' hr' hd'
  exact ⟨fun i => T i.succ,fun i => hT i.succ, fun i z => by rw [hA,hs],
    fun i j hij => hD _ _ (Fin.succ_injective _ |>.ne hij)⟩
termination_by (never A).card
decreasing_by exact hlt

end CaterpillarPacking

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_05986.main :=
  CaterpillarPacking.pack_matrix

end
