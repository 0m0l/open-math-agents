import OMAStatements.S_mo_238718

/-!
# An additivity criterion for unbounded towers
Source: https://mathoverflow.net/questions/238718/unbounded-towers-and-combinatorial-cardinal-characteristics-of-the-continuum
Credit: @Cameron-Lyons

The cardinal characteristics here are the four standard
star-invariants of filters, with a quantified filter parameter.
The question is open-ended about which invariants to use.
The equivalences leave open whether the parameter can be
eliminated in favor of a fixed list such as Cichon's diagram.

For a free filter F and a finite-to-one q let qF consist of
sets whose inverse image is in F. We obtain the following.

1. BT holds if and only if there exists a nonmeager free F
   such that b ≤ add*(F).
2. BT holds if and only if some free F has, for every such q,
   add*(qF) = cov*(qF) = non*(qF) = cof*(qF) = b.
3. In particular d ≤ add*(F) for some nonmeager F suffices.
   This hypothesis can hold with t < b = d and need not hold
   even when t = b < d. Details on the models are below.

To spell out the filter conventions, add* asks for a family
without a pseudointersection IN the filter, and cov* excludes
any infinite pseudointersection at all. Non* and cof* measure
the minimum sizes of a refining family of infinite sets and a
refining family inside the filter, all modulo finite. Equivalently
these are the invariants of the dual ideal as in Brendle, Farkas
and Verner, https://arxiv.org/abs/1605.04735, Sections 2, 4, 5.

By the usual interval characterization a filter is meager if
there is a partition into finite successive blocks met eventually
by every member. One implication follows immediately by writing
the eventual hitting condition as a countable union of closed
nowhere dense sets. For the other, cover a meager filter by
increasing closed nowhere dense sets K_n. Choose successive
blocks with a bit pattern on block n that avoids K_n after every
possible earlier prefix. There are finitely many such prefixes,
so concatenate extensions killing them one at a time. A filter
member missing infinitely many blocks could be enlarged to match
the patterns on those blocks and so escape every K_n.

The interval test for nonmeagerness is equivalent to allTall.
A partition as above gives the block index map with only cofinite
sets in its image filter. Conversely, an infinite pseudointersection
of some qF gives a common eventual bound on the next point of
each filter member, by looking up fibers above q on an initial
segment. Iterating that bound produces the forbidden partition.
The finite-fiber and interval arguments are formalized below.

For the model comparison in (3), use Ashutosh's construction at
https://mathoverflow.net/questions/238500/ . Over MA with continuum
aleph-two, a dominating decreasing tower stays dominating after
adding aleph-one random reals, by the bounding property. The ccc
preserves the indexing cardinals, so b = d = aleph-two, whereas
t = aleph-one as in that answer. The generated filter witnesses
(3). In the other direction add lambda Cohen reals over GCH for
lambda singular of uncountable cofinality. There are lambda reals
in the extension by name counting. A fresh Cohen coordinate is
unbounded over any subextension omitting it. Countable supports
therefore give b = aleph-one = t and d = lambda. But the lemma
no_small_cover below precludes (3) for singular d, by splitting
a dominating family into cf(d) many families of size less than d.
Only these consistency comparisons and the translation to category
use results outside the combinatorial Lean proof.
-/

namespace OMA.S_mo_238718

open Set Function Cardinal
open scoped Classical Cardinal Ordinal

noncomputable section

/-! ## The two cardinal numbers and elementary bounds -/

section

variable {b d : Size} {f g h : SeqN} {X Y Z : Sub}

lemma minimumExists {A : Type} (p : Set A → Prop) (s : Set A) (hs : p s) :
    ∃ κ, minimumSize κ p := by
  let C : Set Size := {c | ∃ t : Set A, p t ∧ #t = c}
  have hc : C.Nonempty := ⟨#s, s, hs, rfl⟩
  obtain ⟨c, ⟨t, ht, he⟩, hmin⟩ := wellFounded_lt.has_min C hc
  exact ⟨c, ⟨t, he.le, ht⟩, fun u hu => le_of_not_gt (hmin #u ⟨u, hu, rfl⟩)⟩

lemma dom.trans (h₁ : dom f g) (h₂ : dom g h) : dom f h := by
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨max n m, fun i hi =>
    (hn i (le_of_max_le_left hi)).trans (hm i (le_of_max_le_right hi))⟩

lemma dominating_unbounded {A : Set SeqN} (ha : ∀ f, ∃ g ∈ A, dom f g) :
    ¬ ∃ h, ∀ g ∈ A, dom g h := by
  rintro ⟨h, hh⟩
  obtain ⟨g, hg, high⟩ := ha (fun n => h n + 1)
  obtain ⟨n, hn⟩ := high.trans (hh g hg)
  exact Nat.not_succ_le_self (h n) (hn n le_rfl)

lemma numbers : (∃ b, bounding b) ∧ (∃ d, dominating d) := by
  have h : ∀ f : SeqN, ∃ g ∈ (univ : Set SeqN), dom f g :=
    fun f => ⟨f, mem_univ _, 0, fun _ _ => le_rfl⟩
  exact ⟨minimumExists _ _ (dominating_unbounded h), minimumExists _ _ h⟩

lemma b_le_d (hb : bounding b) (hd : dominating d) : b ≤ d := by
  obtain ⟨s, hs, hu⟩ := hd.1
  exact (hb.2 s (dominating_unbounded hu)).trans hs

lemma smallIndex (i : Index b) : #(Iio i) < b := by
  have he : #(Index b) = b := mk_ord_toType b
  exact (mk_Iio_lt i (by rw [he, Ordinal.type_toType])).trans_eq he

lemma number_family {A : Type} {S : Set A} (hs : #S ≤ b) (hne : S.Nonempty) :
    ∃ a : Index b → A, ∀ x ∈ S, ∃ i, a i = x := by
  have hcard : #S ≤ #(Index b) := by rwa [show #(Index b) = b from mk_ord_toType b]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hcard
  have : Nonempty S := hne.to_subtype
  refine ⟨fun i => (invFun e i).val, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := invFun_surjective e.injective (⟨x, hx⟩ : S)
  exact ⟨i, congrArg Subtype.val hi⟩

lemma bounding.bound {A : Type} (hb : bounding b) (ha : #A < b) (a : A → SeqN) :
    ∃ g, ∀ i, dom (a i) g := by
  by_contra hn
  exact ((mk_range_le (f := a)).trans_lt ha).not_ge
    (hb.2 (range a) (fun ⟨g, hg⟩ => hn ⟨g, fun i => hg (a i) ⟨i, rfl⟩⟩))

lemma almost.refl (X : Sub) : almost X X := ⟨0, fun _ h _ => h⟩

lemma almost.trans (h₁ : almost X Y) (h₂ : almost Y Z) : almost X Z := by
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨max n m, fun i hi hbig =>
    hm i (hn i hi (le_of_max_le_left hbig)) (le_of_max_le_right hbig)⟩

lemma almost.infinite (h : almost X Y) (hx : X.Infinite) : Y.Infinite := by
  obtain ⟨n, hn⟩ := h
  rw [Set.infinite_iff_exists_gt]
  intro m
  obtain ⟨i, hi, hbig⟩ := hx.exists_gt (max n m)
  exact ⟨i, hn i hi (le_of_max_le_left hbig.le), (le_max_right _ _).trans_lt hbig⟩

end

/-! ## Meeting finite intervals -/

section

def hits (X : Sub) (h : SeqN) :=
  ∃ N, ∀ n ≥ N, ∃ m ∈ X, n ≤ m ∧ m ≤ h n

def cuts (h : SeqN) : SeqN := Nat.rec (motive := fun _ => ℕ) 0 (fun _ x => x + h x + 1)

lemma cuts_mono (h : SeqN) : StrictMono (cuts h) :=
  strictMono_nat_of_lt_succ fun n =>
    (Nat.le_add_right (cuts h n) (h (cuts h n))).trans_lt (Nat.lt_succ_self _)

def bin (h : SeqN) (m : ℕ) := Nat.find
  (show ∃ n, m < cuts h (n+1) from
    ⟨m, (cuts_mono h).id_le _⟩)

variable {X Y : Sub} {f h : SeqN}

lemma bin_lt (h : SeqN) (m : ℕ) : m < cuts h (bin h m + 1) :=
  Nat.find_spec (show ∃ n, m < cuts h (n+1) from ⟨m, (cuts_mono h).id_le _⟩)

lemma bin_eq {n m : ℕ} (hl : cuts h n ≤ m) (hr : m < cuts h (n+1)) : bin h m = n := by
  apply le_antisymm
  · exact Nat.find_min' _ hr
  · exact Nat.le_of_lt_succ ((cuts_mono h).lt_iff_lt.mp (hl.trans_lt (bin_lt h m)))

lemma bin_finite (h : SeqN) : finiteToOne (bin h) := by
  intro n
  apply (Set.finite_Iio (cuts h (n+1))).subset
  intro x hx
  change bin h x = n at hx
  simpa only [hx, Set.mem_Iio] using bin_lt h x

lemma hits.block (hx : hits X h) :
    ∃ N, ∀ n ≥ N, ∃ m ∈ X, cuts h n ≤ m ∧ m < cuts h (n+1) := by
  obtain ⟨N, hn⟩ := hx
  refine ⟨N, fun n hlarge => ?_⟩
  obtain ⟨m, hm, hcm, hmc⟩ := hn (cuts h n) (hlarge.trans ((cuts_mono h).id_le n))
  refine ⟨m, hm, hcm, ?_⟩
  exact (hmc.trans (Nat.le_add_left _ _)).trans_lt (Nat.lt_succ_self _)

lemma hits.cofinite (hx : hits X h) : almost univ (bin h '' X) := by
  obtain ⟨N, hn⟩ := hx.block
  refine ⟨N, fun n _ hn' => ?_⟩
  obtain ⟨m, hm, hl, hr⟩ := hn n hn'
  exact ⟨m, hm, bin_eq hl hr⟩

lemma hits.almost (hx : hits X h) (hxy : OMA.S_mo_238718.almost X Y) : hits Y h := by
  obtain ⟨N, hn⟩ := hx
  obtain ⟨K, hk⟩ := hxy
  refine ⟨max N K, fun n hbig => ?_⟩
  obtain ⟨m, hm, hnm, hmh⟩ := hn n (le_of_max_le_left hbig)
  exact ⟨m, hk m hm ((le_of_max_le_right hbig).trans hnm), hnm, hmh⟩

lemma hits.dom (hx : hits X f) (hdom : OMA.S_mo_238718.dom f h) : hits X h := by
  obtain ⟨N, hn⟩ := hx
  obtain ⟨K, hk⟩ := hdom
  refine ⟨max N K, fun n hbig => ?_⟩
  obtain ⟨m, hm, hnm, hmf⟩ := hn n (le_of_max_le_left hbig)
  exact ⟨m, hm, hnm, hmf.trans (hk n (le_of_max_le_right hbig))⟩

end

/-! ## Equivalence with boundedness of increasing enumerations -/

section

variable {X : Sub} {h : SeqN}

lemma enum_mem (hx : X.Infinite) (n : ℕ) : enumeration X n ∈ X :=
  Nat.nth_mem_of_infinite (p := fun i => i ∈ X) hx n

lemma enum_mono (hx : X.Infinite) : StrictMono (enumeration X) :=
  Nat.nth_strictMono (p := fun i => i ∈ X) hx

lemma hit_of_enum (hx : X.Infinite) (he : dom (enumeration X) h) : hits X h := by
  obtain ⟨N, hn⟩ := he
  exact ⟨N, fun n nh => ⟨_, enum_mem hx n, (enum_mono hx).id_le n, hn n nh⟩⟩

lemma hits.enum (hx : X.Infinite) (hh : hits X h) :
    OMA.S_mo_238718.dom (enumeration X) (fun n => cuts h (n+n+1)) := by
  obtain ⟨N, hn⟩ := hh.block
  choose a ha hlo hhi using fun i => hn (N+i) (Nat.le_add_right _ _)
  have hm : StrictMono a := strictMono_nat_of_lt_succ fun i => (hhi i).trans_le (hlo (i+1))
  have hidx (i : ℕ) : ∃ k, enumeration X k = a i :=
    Nat.subset_range_nth (p := fun x => x ∈ X) (ha i)
  choose k hk using hidx
  have hkm : StrictMono k := by
    intro i j h
    exact (enum_mono hx).lt_iff_lt.mp (by rw [hk, hk]; exact hm h)
  refine ⟨N, fun i hi => ?_⟩
  calc
    enumeration X i ≤ enumeration X (k i) := (enum_mono hx).monotone (hkm.id_le i)
    _ = a i := hk i
    _ ≤ cuts h (N+i+1) := (hhi i).le
    _ ≤ cuts h (i+i+1) := (cuts_mono h).monotone (by omega)

def largeFamily {I : Type} (T : I → Sub) := ¬ ∃ h, ∀ i, hits (T i) h

lemma unbounded_iff {I : Type} (T : I → Sub) (ht : ∀ i, (T i).Infinite) :
    (¬ ∃ g, ∀ i, dom (enumeration (T i)) g) ↔ largeFamily T := by
  apply not_congr
  constructor
  · rintro ⟨g, h⟩
    exact ⟨g, fun i => hit_of_enum (ht i) (h i)⟩
  · rintro ⟨g, h⟩
    exact ⟨_, fun i => hits.enum (ht i) (h i)⟩

end

/-! ## Finite-to-one images have no pseudointersection -/

def roof (q : SeqN) (n : ℕ) := max n ((Finset.range (n+1)).sup q)

lemma le_roof {i n : ℕ} (q : SeqN) (h : i ≤ n) : q i ≤ roof q n :=
  (Finset.le_sup (f := q) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).trans (le_max_right _ _)

lemma roof_mono (q : SeqN) : Monotone (roof q) := by
  intro i j h
  refine max_le (h.trans (le_max_left _ _)) (Finset.sup_le fun k hk => ?_)
  exact le_roof _ ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans h)

lemma finiteToOne.limit {q : SeqN} (hq : finiteToOne q) (k : ℕ) :
    ∃ l, ∀ n ≥ l, k ≤ q n := by
  have hf := (Set.finite_Iio k).biUnion fun i _ => hq i
  obtain ⟨N, hn⟩ := hf.bddAbove
  refine ⟨N+1, fun i hi => ?_⟩
  by_contra! h
  exact (show N < i from hi).not_ge (hn (mem_iUnion₂.mpr ⟨q i, h, rfl⟩))

lemma almost.image {X Y : Sub} (q : SeqN) (h : almost X Y) : almost (q '' X) (q '' Y) := by
  obtain ⟨N, hn⟩ := h
  refine ⟨roof q N + 1, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ hlarge
  have hge := lt_of_not_ge (fun hle => (show roof q N < q i from hlarge).not_ge (le_roof q hle))
  exact ⟨i, hn i hi hge.le, rfl⟩

lemma image_pre {X Y : Sub} {q : SeqN} (hq : finiteToOne q) :
    almost (q '' X) Y ↔ almost X (q ⁻¹' Y) := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨l, hl⟩ := hq.limit k
    exact ⟨l, fun n hn h => hk (q n) ⟨n, hn, rfl⟩ (hl n h)⟩
  · intro h
    exact (almost.image q h).trans ⟨0, fun _ ha _ => Set.image_preimage_subset q Y ha⟩

lemma image_inf {q : SeqN} (hq : finiteToOne q) {X : Sub} (hx : X.Infinite) :
    (q '' X).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro k
  obtain ⟨l, hl⟩ := hq.limit (k+1)
  obtain ⟨i, hi, hil⟩ := hx.exists_gt l
  exact ⟨_, ⟨i, hi, rfl⟩, hl i hil.le⟩

lemma no_common_image {I : Type} {T : I → Sub} (h : largeFamily T)
    {q : SeqN} (hq : finiteToOne q) (Z : Sub) (hz : Z.Infinite) :
    ∃ i, ¬ almost Z (q '' T i) := by
  by_contra! hall
  choose z hZ hgt using fun n => hz.exists_gt (roof q n)
  choose B hB using fun i => (hq i).bddAbove
  apply h
  refine ⟨fun n => B (z n), fun i => ?_⟩
  obtain ⟨k, hk⟩ := hall i
  refine ⟨k, fun n hkn => ?_⟩
  obtain ⟨a, ha, he⟩ := hk (z n) (hZ n) (hkn.trans ((le_max_left _ _).trans (hgt n).le))
  refine ⟨a, ha, ?_, hB (z n) he⟩
  by_contra! hlt
  exact (hgt n).not_ge (he ▸ le_roof q hlt.le)

lemma allTall.unbounded {F : Family} (h : allTall F) (f : SeqN) :
    ∃ X ∈ F, ¬ hits X f := by
  obtain ⟨Y, hy, hn⟩ := h (bin f) (bin_finite f) univ Set.infinite_univ
  exact ⟨_, hy, fun hc => hn (hc.cofinite.trans
    ⟨0, fun _ ha _ => Set.image_preimage_subset _ _ ha⟩)⟩

/-! ## The filter generated by a decreasing family -/

section

variable {b : Size} {T : Index b → Sub}

structure Decreasing (T : Index b → Sub) : Prop where
  inf : ∀ i, (T i).Infinite
  sub : ∀ i j, i ≤ j → almost (T j) (T i)

structure WeakTower (T : Index b → Sub) : Prop extends Decreasing T where
  large : largeFamily T

def generated {I : Type} (T : I → Sub) : Family := {Y | ∃ i, almost (T i) Y}

lemma basic_mem {I : Type} (U : I → Sub) (i : I) : U i ∈ generated U :=
  ⟨i, almost.refl _⟩

lemma Decreasing.free_gen (h : Decreasing T) (he : Nonempty (Index b)) :
    free (generated T) := by
  obtain ⟨a⟩ := he
  refine ⟨⟨T a, basic_mem _ a⟩, ?_, ?_, ?_⟩
  · rintro X ⟨i, hi⟩
    exact hi.infinite (h.inf i)
  · rintro X ⟨i, hi⟩ Y hxy
    exact ⟨i, hi.trans hxy⟩
  · rintro X ⟨i, hi⟩ Y ⟨j, hj⟩
    obtain ⟨n, hn⟩ := (h.sub i (max i j) (le_max_left _ _)).trans hi
    obtain ⟨m, hm⟩ := (h.sub j (max i j) (le_max_right _ _)).trans hj
    exact ⟨max i j, max n m, fun k hk hbig =>
      ⟨hn _ hk (le_of_max_le_left hbig), hm _ hk (le_of_max_le_right hbig)⟩⟩

lemma WeakTower.ne (h : WeakTower T) : Nonempty (Index b) := by
  by_contra he
  exact h.large ⟨id, fun i => False.elim (he ⟨i⟩)⟩

lemma WeakTower.bounded_indices (h : WeakTower T) (hb : bounding b) {A : Type}
    (a : A → Index b) (ha : #A < b) : ∃ j, ∀ x, a x < j := by
  obtain ⟨g, hg⟩ := hb.bound ha (fun x => enumeration (T (a x)))
  by_contra! bad
  apply h.large
  refine ⟨g, fun i => ?_⟩
  obtain ⟨x, hx⟩ := bad i
  exact (hit_of_enum (h.inf (a x)) (hg x)).almost (h.sub i (a x) hx)

lemma WeakTower.add_gen (h : WeakTower T) (hb : bounding b) {U : Index b → Sub}
    (hu : Decreasing U) : lowerAdd b (generated U) := by
  intro A hA hsmall
  choose a ha using fun x : A => (show ∃ i, almost (U i) x.val from hA x.property)
  obtain ⟨j, hj⟩ := h.bounded_indices hb a hsmall
  refine ⟨U j, basic_mem U j, fun x hx => ?_⟩
  exact (hu.sub _ j (hj ⟨x,hx⟩).le).trans (ha ⟨x,hx⟩)

lemma WeakTower.images (h : WeakTower T) {q : SeqN} (hq : finiteToOne q) :
    let U := fun i => q '' T i
    pushF q (generated T) = generated U ∧ Decreasing U ∧ tall (generated U) := by
  intro U
  refine ⟨?_, ⟨fun i => image_inf hq (h.inf i), fun i j hij =>
    almost.image q (h.sub i j hij)⟩, ?_⟩
  · ext Y
    exact exists_congr fun _ => (image_pre hq).symm
  · intro Z hz
    obtain ⟨i, hi⟩ := no_common_image h.large hq Z hz
    exact ⟨U i, basic_mem U i, hi⟩

lemma WeakTower.allTall_gen (h : WeakTower T) : allTall (generated T) := by
  intro q hq
  obtain ⟨he, _, ht⟩ := h.images hq
  rwa [he]

end

/-! ## A simultaneous calculation in every image -/

section

variable {b : Size} {F : Family}

lemma lowerAdd.lower_add (hl : lowerAdd b F) (A : Family) (ha : addTest F A) : b ≤ #A := by
  by_contra! hlt
  exact ha.2 (hl A ha.1 hlt)

lemma lowerAdd.lower_non (hl : lowerAdd b F) (ht : tall F)
    (A : Family) (ha : nonTest F A) : b ≤ #A := by
  by_contra! hlt
  choose f hf hmiss using fun a : A => ht a.val (ha.1 a.val a.property)
  have hsub : range f ⊆ F := by
    rintro _ ⟨a, rfl⟩
    exact hf a
  obtain ⟨X, hx, hp⟩ := hl _ hsub (mk_range_le.trans_lt hlt)
  obtain ⟨Y, hy, hyx⟩ := ha.2 X hx
  exact hmiss ⟨Y, hy⟩ (hyx.trans (hp _ ⟨⟨Y, hy⟩, rfl⟩))

lemma cov_add (h : free F) {A : Family} (ha : covTest F A) : addTest F A := by
  refine ⟨ha.1, ?_⟩
  rintro ⟨X, hx, hp⟩
  obtain ⟨Y, hy, hmiss⟩ := ha.2 X (h.2.1 X hx)
  exact hmiss (hp Y hy)

lemma cof_non (h : free F) {A : Family} (ha : cofTest F A) : nonTest F A :=
  ⟨fun X hx => h.2.1 X (ha.1 hx), ha.2⟩

lemma cof_cov (ht : tall F) {A : Family} (ha : cofTest F A) : covTest F A := by
  refine ⟨ha.1, fun Z hz => ?_⟩
  obtain ⟨X, hx, hmiss⟩ := ht Z hz
  obtain ⟨Y, hy, hyx⟩ := ha.2 X hx
  exact ⟨Y, hy, fun h => hmiss (h.trans hyx)⟩

lemma four_from_base (h : free F) (ht : tall F) (hl : lowerAdd b F)
    {A : Family} (hA : #A ≤ b) (ha : cofTest F A) : four b F := by
  have hc := cof_cov ht ha
  exact ⟨⟨⟨A, hA, cov_add h hc⟩, hl.lower_add⟩,
    ⟨⟨A, hA, hc⟩, fun s hs => hl.lower_add _ (cov_add h hs)⟩,
    ⟨⟨A, hA, cof_non h ha⟩, hl.lower_non ht⟩,
    ⟨⟨A, hA, ha⟩, fun s hs => hl.lower_non ht _ (cof_non h hs)⟩⟩

lemma four.tall_add (h : four b F) : tall F ∧ lowerAdd b F := by
  obtain ⟨A, _, ha, ht⟩ := h.2.1.1
  constructor
  · intro X hx
    obtain ⟨Y, hy, hn⟩ := ht X hx
    exact ⟨Y, ha hy, hn⟩
  · intro S hs hsmall
    by_contra hn
    exact hsmall.not_ge (h.1.2 S ⟨hs, hn⟩)

lemma WeakTower.four_images {T : Index b → Sub} (h : WeakTower T) (hb : bounding b)
    (q : SeqN) (hq : finiteToOne q) :
    free (pushF q (generated T)) ∧ four b (pushF q (generated T)) := by
  obtain ⟨he, hu, ht⟩ := h.images hq
  rw [he]
  have hf := hu.free_gen h.ne
  refine ⟨hf, four_from_base hf ht (h.add_gen hb hu)
    (A := range (fun i => q '' T i)) (mk_range_le.trans_eq (mk_ord_toType b)) ?_⟩
  constructor
  · rintro _ ⟨i, rfl⟩
    exact basic_mem _ i
  · rintro X ⟨i, hi⟩
    exact ⟨_, ⟨i, rfl⟩, hi⟩

end

/-! ## Making the chain strictly decreasing -/

section

variable {b : Size} {F : Family}

lemma build {A : Type} (R : ∀ i : Index b, (Iio i → A) → A → Prop)
    (step : ∀ i a, ∃ x, R i a x) :
    ∃ a : Index b → A, ∀ i, R i (fun j => a j.val) (a i) := by
  choose H hH using step
  let B (i : Index b) (u : ∀ j : Index b, j < i → A) := H i fun j => u j.val j.property
  let a := wellFounded_lt.fix (C := fun _ => A) B
  refine ⟨a, fun i => ?_⟩
  have ha : a i = H i (fun j => a j.val) := WellFounded.fix_eq _ B i
  rw [ha]
  exact hH i _

lemma finite_id : finiteToOne id := fun n => Set.finite_singleton n

lemma allTall.here (h : allTall F) : tall F := by
  have he : pushF id F = F := rfl
  exact he ▸ h id finite_id

lemma refine_large (hf : free F) (ht : tall F) (hl : lowerAdd b F)
    (A : Index b → Sub) (hA : ∀ i, A i ∈ F) (hu : largeFamily A) : BT b := by
  let R (i : Index b) (u : Iio i → F) (x : F) :=
    almost x.val (A i) ∧ ∀ j, almost x.val (u j).val ∧ ¬ almost (u j).val x.val
  have step : ∀ i u, ∃ x, R i u x := by
    intro i u
    have hsub : (range (fun j => (u j).val)) ⊆ F := by
      rintro X ⟨j, rfl⟩
      exact (u j).property
    obtain ⟨X, hx, hxlo⟩ := hl _ hsub (mk_range_le.trans_lt (smallIndex i))
    obtain ⟨Y, hy, hmiss⟩ := ht X (hf.2.1 X hx)
    have hz := hf.2.2.2 _ (hf.2.2.2 X hx Y hy) _ (hA i)
    refine ⟨⟨_, hz⟩, ⟨0, fun _ h _ => h.2⟩, fun j => ?_⟩
    have hprev := hxlo _ ⟨j, rfl⟩
    have hx' : almost ((X ∩ Y) ∩ A i) X := ⟨0, fun _ h _ => h.1.1⟩
    have hy' : almost ((X ∩ Y) ∩ A i) Y := ⟨0, fun _ h _ => h.1.2⟩
    exact ⟨hx'.trans hprev, fun h => hmiss ((hprev.trans h).trans hy')⟩
  obtain ⟨a, ha⟩ := build R step
  let T : Index b → Sub := fun i => (a i).val
  have hinf : ∀ i, (T i).Infinite := fun i => hf.2.1 _ (a i).property
  have hlarge : largeFamily T := by
    rintro ⟨h, hh⟩
    exact hu ⟨h, fun i => (hh i).almost (ha i).1⟩
  refine ⟨T, hinf, fun i j hij => (ha j).2 ⟨i, hij⟩, ?_,
    (unbounded_iff T hinf).mpr hlarge⟩
  rintro ⟨X, hx, hxt⟩
  obtain ⟨i, hmiss⟩ := no_common_image hlarge finite_id X hx
  exact hmiss (by simpa using hxt i)

lemma weak_of_BT (h : BT b) : ∃ T : Index b → Sub, WeakTower T := by
  obtain ⟨T, hi, hs, _, hu⟩ := h
  refine ⟨T, ⟨⟨hi, ?_⟩, (unbounded_iff T hi).mp hu⟩⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact almost.refl _
  · exact (hs i j hlt).1

lemma WeakTower.strict {T : Index b → Sub} (h : WeakTower T) (hb : bounding b) : BT b :=
  refine_large (h.free_gen h.ne) h.allTall_gen.here (h.add_gen hb h.toDecreasing)
    T (basic_mem T) h.large

end

/-! ## The unequal case via an increasing unbounded scale -/

section

variable {b d : Size}

lemma increasing_family (hb : bounding b) :
    ∃ f : Index b → SeqN, (∀ i, Monotone (f i)) ∧
      (∀ i j, i ≤ j → dom (f i) (f j)) ∧ ¬ ∃ g, ∀ i, dom (f i) g := by
  obtain ⟨U, hU, hu⟩ := hb.1
  have hne : U.Nonempty := by
    by_contra hn
    exact hu ⟨id, fun _ h => False.elim (hn ⟨_, h⟩)⟩
  obtain ⟨a, ha⟩ := number_family hU hne
  let R (i : Index b) (u : Iio i → SeqN) (f : SeqN) :=
    Monotone f ∧ dom (a i) f ∧ ∀ j, dom (u j) f
  have step : ∀ i u, ∃ f, R i u f := by
    intro i u
    obtain ⟨g, hg⟩ := hb.bound (smallIndex i) u
    let r := fun n => max (a i n) (g n)
    refine ⟨roof r, roof_mono _, ⟨0, fun n _ => (le_max_left _ _).trans (le_roof r le_rfl)⟩, ?_⟩
    exact fun j => (hg j).trans ⟨0, fun n _ => (le_max_right _ _).trans (le_roof r le_rfl)⟩
  obtain ⟨f, hf⟩ := build R step
  refine ⟨f, fun i => (hf i).1, ?_, ?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact ⟨0, fun _ _ => le_rfl⟩
    · exact (hf j).2.2 ⟨i,hlt⟩
  · rintro ⟨g, hg⟩
    apply hu
    refine ⟨g, fun x hx => ?_⟩
    obtain ⟨i, rfl⟩ := ha x hx
    exact (hf i).2.1.trans (hg i)

lemma unequal_case (hb : bounding b) (hd : dominating d) (hbd : b < d) : BT b := by
  obtain ⟨f, hm, hsub, hun⟩ := increasing_family hb
  have hsize : #(range f) < d := (mk_range_le.trans_eq (mk_ord_toType b)).trans_lt hbd
  have hnd : ¬ ∀ g, ∃ x ∈ range f, dom g x := fun h => hsize.not_ge (hd.2 _ h)
  push Not at hnd
  obtain ⟨g, hg⟩ := hnd
  let T : Index b → Sub := fun i => {n | f i n < g n}
  apply WeakTower.strict (T := T) _ hb
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    apply Set.infinite_iff_exists_gt.mpr
    intro k
    by_contra! hn
    exact hg (f i) ⟨i, rfl⟩ ⟨k+1, fun n h => le_of_not_gt fun he => (hn n he).not_gt h⟩
  · intro i j hij
    obtain ⟨N, hn⟩ := hsub i j hij
    exact ⟨N, fun n h hn' => (hn n hn').trans_lt h⟩
  · rintro ⟨h, hh⟩
    apply hun
    refine ⟨fun n => roof g (h n), fun i => ?_⟩
    obtain ⟨N, hn⟩ := hh i
    refine ⟨N, fun n hlarge => ?_⟩
    obtain ⟨m, hmT, hnm, hmh⟩ := hn n hlarge
    have hmg : f i m < g m := hmT
    exact ((hm i hnm).trans hmg.le).trans (le_roof g hmh)

end

/-! ## The equal case by diagonalizing in the filter -/

section

variable {b d : Size} {F : Family}

lemma equal_case (hd : dominating b) (hf : free F) (ht : allTall F)
    (hl : lowerAdd b F) : BT b := by
  obtain ⟨D, hD, hdom⟩ := hd.1
  obtain ⟨g, hg, _⟩ := hdom id
  obtain ⟨f, hcov⟩ := number_family hD ⟨g, hg⟩
  choose A ha hmiss using fun i => ht.unbounded (f i)
  apply refine_large hf ht.here hl A ha
  rintro ⟨h, hh⟩
  obtain ⟨x, hx, hdx⟩ := hdom h
  obtain ⟨i, rfl⟩ := hcov x hx
  exact hmiss i ((hh i).dom hdx)

lemma from_filter (hb : bounding b) (hd : dominating d)
    (hf : free F) (ht : allTall F) (hl : lowerAdd b F) : BT b := by
  rcases (b_le_d hb hd).eq_or_lt with rfl | hlt
  · exact equal_case hd hf ht hl
  · exact unequal_case hb hd hlt

lemma from_images (hb : bounding b) (hd : dominating d) (hf : free F)
    (h : ∀ q, finiteToOne q → free (pushF q F) ∧ four b (pushF q F)) : BT b := by
  apply from_filter hb hd hf
  · exact fun q hq => (h q hq).2.tall_add.1
  · exact (h id finite_id).2.tall_add.2

end

/-! ## Why the stronger sufficient inequality excludes singular d -/

section

variable {d : Size} {F : Family}

lemma avoid_small (ht : allTall F) (hl : lowerAdd d F) {D : Set SeqN} (hd : #D < d) :
    ∃ X ∈ F, ∀ g ∈ D, ¬ hits X g := by
  choose A ha hgap using fun g : D => ht.unbounded g.val
  have hsub : range A ⊆ F := by
    rintro _ ⟨g, rfl⟩
    exact ha g
  obtain ⟨X, hx, hX⟩ := hl _ hsub (mk_range_le.trans_lt hd)
  refine ⟨X, hx, fun g hg h => ?_⟩
  exact hgap ⟨g, hg⟩ (h.almost (hX _ ⟨⟨g,hg⟩,rfl⟩))

lemma no_small_cover (hf : free F) (ht : allTall F) (hl : lowerAdd d F)
    {I : Type} (hi : #I < d) (D : I → Set SeqN) (hd : ∀ i, #(D i) < d) :
    ¬ ∀ g, ∃ i, ∃ f ∈ D i, dom g f := by
  choose X hx hgap using fun i => avoid_small ht hl (hd i)
  have hsub : range X ⊆ F := by
    rintro _ ⟨i, rfl⟩
    exact hx i
  obtain ⟨Y, hy, hY⟩ := hl _ hsub (mk_range_le.trans_lt hi)
  intro h
  obtain ⟨i, f, hfi, hdom⟩ := h (enumeration Y)
  exact hgap i f hfi ((hit_of_enum (hf.2.1 _ hy) hdom).almost (hY _ ⟨i, rfl⟩))

end

end

end OMA.S_mo_238718

open OMA.S_mo_238718

theorem OMA.solution : type_of% @OMA.S_mo_238718.main := by
  refine ⟨numbers, ?_⟩
  intro b d hb hd
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h
    obtain ⟨T, ht⟩ := weak_of_BT h
    exact ⟨generated T, ht.free_gen ht.ne, ht.allTall_gen, ht.add_gen hb ht.toDecreasing⟩
  · rintro ⟨F, hf, ht, hl⟩
    exact from_filter hb hd hf ht hl
  · intro h
    obtain ⟨T, ht⟩ := weak_of_BT h
    exact ⟨generated T, ht.free_gen ht.ne, ht.four_images hb⟩
  · rintro ⟨F, hf, h⟩
    exact from_images hb hd hf h
  · rintro ⟨F, hf, ht, hl⟩
    exact from_filter hb hd hf ht fun A ha hsmall => hl A ha (hsmall.trans_le (b_le_d hb hd))
