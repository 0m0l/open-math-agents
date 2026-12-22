import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Logic.Equiv.Fintype

/-!
Among seven columns, the missing intersections form a star. Otherwise,
two disjoint nonintersecting pairs or three pairwise nonintersecting columns
allow a five-coloring. Relabel the six pairwise intersecting columns and
sort their sizes.

Each row meeting at least two of the six columns accounts for a clique
in their intersection graph. These cliques partition the fifteen edges.
The enumeration adds the singleton rows and then assigns the seventh column.
A Boolean checker verifies disjointness within each of the twelve color
classes. Equal-sized columns are permuted to reuse checked representatives.
Transport those colors back along the point relabeling.
-/

namespace E19MatrixSeven
open Finset
open scoped Classical

private def encode {n : Nat} (A : Finset (Fin n)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

private def decode {n : Nat} (mask : Nat) : Finset (Fin n) :=
  univ.filter (fun i => mask.testBit i.val)

private def pop (mask : Nat) : Nat := mask.bitIndices.length

private theorem testBit_encode_nat {n : Nat} (A : Finset (Fin n)) (j : Nat) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2 ^ a.val ||| encode A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

private theorem testBit_encode {n : Nat} (A : Finset (Fin n)) (i : Fin n) :
    (encode A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

private theorem decode_encode {n : Nat} (A : Finset (Fin n)) : decode (encode A) = A := by
  ext i; simp [decode, testBit_encode]

private theorem encode_injective {n : Nat} : Function.Injective (@encode n) := by
  intro A B eq; simpa only [decode_encode] using congrArg (@decode n) eq

private theorem encode_inter {n : Nat} (A B : Finset (Fin n)) : encode (A ∩ B) = encode A &&& encode B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode_nat, testBit_encode_nat, testBit_encode_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

private theorem pop_encode {n : Nat} (A : Finset (Fin n)) : pop (encode A) = A.card := by
  have eq : (encode A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [pop, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

private theorem encode_eq_zero {n : Nat} (A : Finset (Fin n)) : encode A = 0 ↔ A = ∅ := by
  have zero : encode (∅ : Finset (Fin n)) = 0 := rfl
  rw [← zero, encode_injective.eq_iff]

private theorem inter12_nonzero_iff {n : Nat} (A B : Finset (Fin n)) :
    (encode A &&& encode B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode_inter, ne_eq, encode_eq_zero, nonempty_iff_ne_empty]

private theorem encode_pair {n : Nat} (i j : Fin n) (hne : i ≠ j) : encode {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode, fold_insert, hne]

private theorem pair12_mask_iff {n : Nat} (A : Finset (Fin n)) :
    A.card = 2 ↔ ∃ i j : Fin n, i < j ∧ encode A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h; obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode_pair i j hn⟩
    · exact ⟨j, i, hi, (encode_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode_injective (e.trans (encode_pair i j (ne_of_lt lo)).symm)
    rw [eq, card_pair (ne_of_lt lo)]

private theorem encode_lt {n : Nat} (A : Finset (Fin n)) : encode A < 2 ^ n := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert x A hx ih =>
    rw [show encode (insert x A) = 2 ^ x.val ||| encode A from fold_insert hx]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) x.isLt) ih

private def pairwiseDisjoint : List Nat → Nat → Bool
  | [], _ => true
  | m :: ms, acc => (m &&& acc) == 0 && pairwiseDisjoint ms (m ||| acc)

private theorem disjoint_of_check (ms : List Nat) (acc : Nat)
    (h : pairwiseDisjoint ms acc = true) :
    (∀ m ∈ ms, m &&& acc = 0) ∧ ms.Pairwise (fun a b => a &&& b = 0) := by
  induction ms generalizing acc with
  | nil => simp
  | cons m ms ih =>
    simp only [pairwiseDisjoint, Bool.and_eq_true, beq_iff_eq] at h
    have hs := ih _ h.2
    have hsplit (n : Nat) (hn : n ∈ ms) : n &&& m = 0 ∧ n &&& acc = 0 := by
      have hh := hs.1 n hn
      rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at hh
      exact hh
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hs.2⟩⟩
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | hm
      · exact h.1
      · exact (hsplit n hm).2
    · intro n hn
      rw [Nat.and_comm]
      exact (hsplit n hn).1

private abbrev Point := Fin 12
private abbrev Col := Fin 7
private abbrev Rows := Point → Finset Col
private abbrev Blocks := Finset (Finset Point)

private def column (R : Rows) (i : Col) : Finset Point :=
  univ.filter fun v => i ∈ R v

private def complete (R : Rows) : Blocks :=
  (univ.image (column R)) ∪
    ((univ : Finset Point).powersetCard 2).filter fun p =>
      ∀ v ∈ p, ∀ w ∈ p, v ≠ w → Disjoint (R v) (R w)

private abbrev Colorable (L : Blocks) : Prop :=
  ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

private def meet (R : Rows) (i j : Col) : Prop := (column R i ∩ column R j).Nonempty

private theorem meet_symm (R : Rows) (a b : Col) : meet R a b ↔ meet R b a := by
  simp only [meet, inter_comm]

private theorem five_merge {R : Rows} {a b c d : Col}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (hac : ¬ meet R a c) (hbd : ¬ meet R b d) (hab' : c = d → ¬ meet R a b) :
    ∃ f : Col → Fin 5, ∀ i j, i ≠ j → meet R i j → f i ≠ f j := by
  let S := ((univ : Finset Col).erase a).erase b
  let e : S ≃ Fin 5 := Finset.equivFinOfCardEq (by simp [S, card_erase_of_mem, hab.symm])
  let rep (i : Col) := if i = a then c else if i = b then d else i
  have hr (i : Col) : rep i ∈ S := by
    simp only [S, mem_erase, mem_univ, and_true]
    unfold rep
    split_ifs <;> tauto
  refine ⟨fun i => e ⟨rep i, hr i⟩, ?_⟩
  intro i j hij hm he
  have eq : rep i = rep j := congrArg Subtype.val (e.injective he)
  have hca' := (meet_symm R a c).not.mp hac
  have hdb' := (meet_symm R b d).not.mp hbd
  have hba' (h : c = d) := (meet_symm R a b).not.mp (hab' h)
  simp only [rep] at eq
  split_ifs at eq <;> grind

private theorem six_clique {R : Rows}
    (hn : ¬ ∃ f : Col → Fin 5, ∀ i j, i ≠ j → meet R i j → f i ≠ f j) :
    ∃ x : Col, ∀ i j, i ≠ j → i ≠ x → j ≠ x → meet R i j := by
  classical
  have touch {a b c d : Col} (hab : a ≠ b) (hcd : c ≠ d)
      (ha : ¬ meet R a b) (hb : ¬ meet R c d) :
      c = a ∨ c = b ∨ d = a ∨ d = b := by
    by_contra! hh
    exact hn (five_merge (a := a) (b := c) (c := b) (d := d) (show a ≠ c by grind) hab.symm (show b ≠ c by grind)
      (show d ≠ a by grind) (show d ≠ c by grind) ha hb (fun h => by grind))
  have triangle {a b c : Col} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (h1 : ¬ meet R a b) (h2 : ¬ meet R a c) (h3 : ¬ meet R b c) : False :=
    hn (five_merge hab hac.symm hbc.symm hac.symm hbc.symm h2 h3 (fun _ => h1))
  by_cases h : ∀ i j, i ≠ j → meet R i j
  · exact ⟨0, fun i j hij _ _ => h i j hij⟩
  push Not at h
  obtain ⟨a, b, hab, hnab⟩ := h
  by_cases ha : ∀ i, i ≠ a → i ≠ b → meet R a i
  · refine ⟨b, fun i j hij hib hjb => ?_⟩
    by_contra hno
    rcases touch hab hij hnab hno with rfl | he | rfl | he
    · exact hno (ha j hij.symm hjb)
    · exact hib he
    · exact hno ((meet_symm R i j).mpr (ha i hij hib))
    · exact hjb he
  · push Not at ha
    obtain ⟨c, hca, hcb, hnac⟩ := ha
    have hbc : meet R b c := by
      by_contra hh
      exact triangle hab hca.symm hcb.symm hnab hnac hh
    refine ⟨a, fun i j hij hia hja => ?_⟩
    by_contra hno
    have hb := touch hab hij hnab hno
    have hc := touch hca.symm hij hnac hno
    have hcb' := (meet_symm R b c).mp hbc
    grind [meet_symm]

private theorem col_relabel (R : Rows) (e : Col ≃ Col) :
    complete (fun v => (R v).map e.toEmbedding) = complete R := by
  have h (i : Col) : column (fun v => (R v).map e.toEmbedding) i = column R (e.symm i) := by
    ext v
    simp [column]
  unfold complete
  congr 1
  · ext A
    simp only [mem_image, mem_univ, true_and, h]
    exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩, fun ⟨i, hi⟩ => ⟨e i, by simpa⟩⟩
  · ext A
    simp

private def projections (r : Nat) : Nat := r % 64
private def isMulti (r : Nat) : Bool := decide (2 ≤ pop r)

private def coreEdges : List Nat := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
private def includes (r e : Nat) : Bool := r &&& e == e

private structure Good (R : Rows) : Prop where
  covered : ∀ v, (R v).Nonempty
  size : ∀ i, 3 ≤ (column R i).card ∧ (column R i).card ≤ 5
  linear : ∀ v w, v ≠ w → (R v ∩ R w).card ≤ 1
  large : ∃ i, 4 ≤ (column R i).card
  pentads : (univ.filter fun i => (column R i).card = 5).card ≤ 2
  excess : (∑ i, ((column R i).card.choose 2 - 1)) ≤ 30
  clique : ∀ i j : Fin 6, i ≠ j → meet R i.castSucc j.castSucc

private theorem good_relabel_not_clique (R : Rows) (e : Col ≃ Col)
    (hcover : ∀ v, (R v).Nonempty)
    (hsize : ∀ i, 3 ≤ (column R i).card ∧ (column R i).card ≤ 5)
    (hlinear : ∀ v w, v ≠ w → (R v ∩ R w).card ≤ 1)
    (hlarge : ∃ i, 4 ≤ (column R i).card)
    (hpentads : (univ.filter fun i => (column R i).card = 5).card ≤ 2)
    (hexcess : (∑ i, ((column R i).card.choose 2 - 1)) ≤ 30)
    (hclique : ∀ i j : Fin 6, i ≠ j → meet R (e.symm i.castSucc) (e.symm j.castSucc)) :
    Good (fun v => (R v).map e.toEmbedding) := by
  have h (i : Col) : column (fun v => (R v).map e.toEmbedding) i = column R (e.symm i) := by
    ext v
    simp [column]
  refine ⟨fun v => (hcover v).map, fun i => h i ▸ hsize (e.symm i), ?_, ?_, ?_, ?_, ?_⟩
  · intro v w hne
    rw [← map_inter, card_map]
    exact hlinear v w hne
  · obtain ⟨i, hi⟩ := hlarge
    exact ⟨e i, by simpa only [h, Equiv.symm_apply_apply]⟩
  · have he : (univ.filter fun i => (column (fun v => (R v).map e.toEmbedding) i).card = 5) =
        (univ.filter fun i => (column R i).card = 5).map e.toEmbedding := by
      ext i
      simp [h]
    rwa [he, card_map]
  · simp only [h]
    exact (Equiv.sum_comp e.symm (fun i => (column R i).card.choose 2 - 1)).trans_le hexcess
  · simpa only [meet, h] using hclique

private theorem good_with_clique (R : Rows)
    (hcover : ∀ v, (R v).Nonempty)
    (hsize : ∀ i, 3 ≤ (column R i).card ∧ (column R i).card ≤ 5)
    (hlinear : ∀ v w, v ≠ w → (R v ∩ R w).card ≤ 1)
    (hlarge : ∃ i, 4 ≤ (column R i).card)
    (hpentads : (univ.filter fun i => (column R i).card = 5).card ≤ 2)
    (hexcess : (∑ i, ((column R i).card.choose 2 - 1)) ≤ 30)
    (hn : ¬ ∃ f : Col → Fin 5, ∀ i j, i ≠ j → meet R i j → f i ≠ f j) :
    ∃ e : Col ≃ Col, Good (fun v => (R v).map e.toEmbedding) := by
  obtain ⟨x, hx⟩ := six_clique hn
  let e := Equiv.swap x (6 : Col)
  refine ⟨e, good_relabel_not_clique R e hcover hsize hlinear hlarge hpentads hexcess ?_⟩
  intro i j hij
  have hlast : e x = 6 := Equiv.swap_apply_left _ _
  have h (k : Fin 6) : e.symm k.castSucc ≠ x := by
    intro he
    have hk := congrArg e he
    rw [Equiv.apply_symm_apply, hlast] at hk
    exact (by have := k.isLt; omega : k.val ≠ 6) (congrArg Fin.val hk)
  exact hx _ _ (e.symm.injective.ne (Fin.castSucc_injective _ |>.ne hij)) (h i) (h j)

private theorem sorted_core (R : Rows) (h : Good R) :
    ∃ e : Col ≃ Col, let S : Rows := fun v => (R v).map e.toEmbedding
      Good S ∧ Antitone (fun i : Fin 6 => (column S i.castSucc).card) := by
  let f : Fin 6 → ℕᵒᵈ := fun i => OrderDual.toDual (column R i.castSucc).card
  let t := Tuple.sort f
  let e : Col ≃ Col := Equiv.Perm.viaFintypeEmbedding t.symm ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  have he (i : Fin 6) : e.symm i.castSucc = (t i).castSucc := by
    have hm := Equiv.Perm.viaFintypeEmbedding_apply_image t.symm ⟨Fin.castSucc, Fin.castSucc_injective _⟩ (t i)
    apply e.injective
    simpa [e] using hm.symm
  refine ⟨e, good_relabel_not_clique R e h.covered h.size h.linear h.large h.pentads h.excess
    (fun i j hij => by rw [he, he]; exact h.clique _ _ (t.injective.ne hij)), ?_⟩
  intro i j hij
  have hc (k : Fin 6) : column (fun v => (R v).map e.toEmbedding) k.castSucc =
      column R (t k).castSucc := by
    ext v
    simp [column, ← he]
  simp only [hc]
  exact Tuple.monotone_sort f hij
/-- Enumerate partitions of the remaining clique edges by choosing the row containing the first edge. -/
private def pack : Nat → List Nat → List (List Nat)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, e :: es =>
    (((List.range 64).filter fun r => includes r e &&
      coreEdges.all (fun x => !includes r x || (e :: es).contains x))).flatMap fun r =>
        (pack fuel ((e :: es).filter fun x => !includes r x)).map (r :: ·)

private abbrev Apart (a b : Nat) : Prop :=
  ∀ e ∈ coreEdges, includes a e = true → includes b e = false

private theorem pack_complete (fuel : Nat) (es rs : List Nat)
    (hlen : es.length ≤ fuel)
    (hes : ∀ e ∈ es, e ∈ coreEdges)
    (hbound : ∀ r ∈ rs, r < 64)
    (hnonempty : ∀ r ∈ rs, ∃ e ∈ es, includes r e = true)
    (hused : ∀ r ∈ rs, ∀ e ∈ coreEdges, includes r e = true → e ∈ es)
    (hcov : ∀ e ∈ es, ∃ r ∈ rs, includes r e = true)
    (hlin : rs.Pairwise Apart) :
    ∃ ys ∈ pack fuel es, rs.Perm ys := by
  induction fuel generalizing es rs with
  | zero =>
    have he : es = [] := List.length_eq_zero_iff.mp (by omega)
    subst es
    have hr : rs = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro r hr
      obtain ⟨e, he, _⟩ := hnonempty r hr
      exact List.not_mem_nil he)
    subst rs
    exact ⟨[], by simp [pack], List.Perm.nil⟩
  | succ fuel ih =>
    cases es with
    | nil =>
      have hr : rs = [] := List.eq_nil_iff_forall_not_mem.mpr (by
        intro r hr
        obtain ⟨e, he, _⟩ := hnonempty r hr
        exact List.not_mem_nil he)
      subst rs
      exact ⟨[], by simp [pack], List.Perm.nil⟩
    | cons e es =>
      obtain ⟨r, hr, he⟩ := hcov e (by simp)
      let rs' := rs.erase r
      let es' := (e :: es).filter fun x => !includes r x
      have hp : rs.Perm (r :: rs') := List.perm_cons_erase hr
      have hi : (r :: rs').Pairwise Apart := by
        letI : Std.Symm Apart := ⟨fun a b hh x hx hb => by cases ha : includes a x with
          | false => rfl
          | true => rw [hh x hx ha] at hb; contradiction⟩
        exact (hp.pairwise_iff (fun h => symm h)).mp hlin
      have hi' := List.pairwise_cons.mp hi
      have hsub : ∀ v ∈ rs', v ∈ rs := fun v hv => hp.mem_iff.mpr (by simp [hv])
      have hes' (x : Nat) (hx : x ∈ es') : x ∈ e :: es := (List.mem_filter.mp hx).1
      have hn' (x : Nat) (hx : x ∈ rs') : ∃ z ∈ es', includes x z = true := by
        obtain ⟨z, hz, hzx⟩ := hnonempty x (hsub _ hx)
        have hrz : includes r z = false := by
          cases ht : includes r z with
          | false => rfl
          | true => rw [hi'.1 x hx z (hes z hz) ht] at hzx; contradiction
        exact ⟨z, List.mem_filter.mpr ⟨hz, by simp [hrz]⟩, hzx⟩
      have hu' (x : Nat) (hx : x ∈ rs') (z : Nat) (hz : z ∈ coreEdges)
          (hzx : includes x z = true) : z ∈ es' := by
        have hrz : includes r z = false := by
          cases ht : includes r z with
          | false => rfl
          | true => rw [hi'.1 x hx z hz ht] at hzx; contradiction
        exact List.mem_filter.mpr ⟨hused _ (hsub _ hx) _ hz hzx, by simp [hrz]⟩
      have hc' (x : Nat) (hx : x ∈ es') : ∃ v ∈ rs', includes v x = true := by
        obtain ⟨v, hv, hvx⟩ := hcov x (hes' x hx)
        have hh := List.mem_cons.mp (hp.mem_iff.mp hv)
        rcases hh with rfl | hv'
        · have hfalse := (List.mem_filter.mp hx).2
          simp [hvx] at hfalse
        · exact ⟨v, hv', hvx⟩
      have hlen' : es'.length ≤ fuel := by
        have hf := List.length_filter_le (p := fun x => !includes r x) es
        simp [es', he]
        simp at hlen
        omega
      obtain ⟨ys, hy, hpy⟩ := ih es' rs' hlen' (fun x hx => hes _ (hes' _ hx))
        (fun x hx => hbound _ (hsub _ hx)) hn' hu' hc' hi'.2
      refine ⟨r :: ys, ?_, hp.trans (hpy.cons _)⟩
      simp only [pack, List.mem_flatMap, List.mem_filter, List.mem_range, Bool.and_eq_true,
        List.all_eq_true, List.mem_map]
      refine ⟨r, ⟨hbound _ hr, he, ?_⟩, ys, hy, rfl⟩
      intro x hx
      cases ht : includes r x with
      | false => simp
      | true => simpa using hused _ hr _ hx ht

private def core (R : Rows) (v : Point) : Finset (Fin 6) :=
  univ.filter fun i => i.castSucc ∈ R v

private theorem project_encode (S : Finset Col) :
    projections (encode S) = encode (univ.filter fun i : Fin 6 => i.castSucc ∈ S) := by
  apply Nat.eq_of_testBit_eq
  intro j
  change (encode S % 2 ^ 6).testBit j = _
  rw [Nat.testBit_mod_two_pow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, testBit_encode_nat, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hj, i, hi, rfl⟩
    exact ⟨⟨i.val, hj⟩, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, i.castSucc, hi, rfl⟩

private theorem includes_pair (S : Finset (Fin 6)) (i j : Fin 6) (hij : i ≠ j) :
    includes (encode S) (encode {i, j}) = true ↔ i ∈ S ∧ j ∈ S := by
  simp [includes, ← encode_inter, encode_injective.eq_iff, inter_eq_right, insert_subset_iff]

private theorem mem_coreEdges (e : Nat) :
    e ∈ coreEdges ↔ ∃ i j : Fin 6, i < j ∧ e = encode {i, j} := by
  have hlt : ∀ x ∈ coreEdges, x < 64 := by decide
  have hh : ∀ e : Fin 64, e.val ∈ coreEdges ↔
      ∃ i j : Fin 6, i < j ∧ e.val = encode {i, j} := by decide
  constructor
  · intro h
    exact (hh ⟨e, hlt e h⟩).mp h
  · rintro ⟨i, j, hij, rfl⟩
    exact (hh ⟨encode ({i,j} : Finset (Fin 6)), encode_lt _⟩).mpr ⟨i,j,hij,rfl⟩

private def codes (R : Rows) : List Nat := List.ofFn fun v => encode (R v)
private def multiRows (xs : List Nat) : List Nat := (xs.map projections).filter isMulti

private theorem matrix_pack (R : Rows) (h : Good R) :
    ∃ ys ∈ pack 15 coreEdges, (multiRows (codes R)).Perm ys := by
  have hh : (codes R).map projections = List.ofFn (encode ∘ core R) := by
    simp only [codes, List.map_ofFn, Function.comp_def, project_encode, core]
  have hm (r : Nat) (hr : r ∈ multiRows (codes R)) :
      ∃ v : Point, r = encode (core R v) ∧ 2 ≤ (core R v).card := by
    rw [multiRows, hh, List.mem_filter, List.mem_ofFn] at hr
    obtain ⟨⟨v, rfl⟩, hv⟩ := hr
    exact ⟨v, rfl, by simpa [isMulti, pop_encode] using hv⟩
  apply pack_complete 15 coreEdges _ (by decide) (fun _ x => x)
  · intro r hr
    obtain ⟨v, rfl, _⟩ := hm r hr
    exact encode_lt _
  · intro r hr
    obtain ⟨v, rfl, hcard⟩ := hm r hr
    obtain ⟨i, j, hi, hj, hij⟩ := one_lt_card_iff.mp hcard
    rcases lt_or_gt_of_ne hij with hl | hg
    · exact ⟨_, (mem_coreEdges _).mpr ⟨i,j,hl,rfl⟩, (includes_pair _ _ _ hij).mpr ⟨hi,hj⟩⟩
    · exact ⟨_, (mem_coreEdges _).mpr ⟨j,i,hg,rfl⟩, (includes_pair _ _ _ hij.symm).mpr ⟨hj,hi⟩⟩
  · exact fun _ _ _ he _ => he
  · intro e he
    obtain ⟨i,j,hij,rfl⟩ := (mem_coreEdges _).mp he
    obtain ⟨v,hv⟩ := h.clique i j (ne_of_lt hij)
    have hi : i ∈ core R v := by simpa [core, column, mem_inter] using (mem_inter.mp hv).1
    have hj : j ∈ core R v := by simpa [core, column, mem_inter] using (mem_inter.mp hv).2
    have hcard : 2 ≤ (core R v).card := one_lt_card_iff.mpr ⟨i,j,hi,hj,ne_of_lt hij⟩
    refine ⟨encode (core R v), ?_, (includes_pair _ _ _ (ne_of_lt hij)).mpr ⟨hi,hj⟩⟩
    rw [multiRows, hh]
    exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨v,rfl⟩, by simp [isMulti,pop_encode,hcard]⟩
  · rw [multiRows, hh, List.ofFn_eq_map]
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    apply (List.nodup_finRange 12).imp
    intro v w hvw e he hev
    obtain ⟨i,j,hij,rfl⟩ := (mem_coreEdges _).mp he
    have h1 := (includes_pair _ _ _ (ne_of_lt hij)).mp hev
    by_contra hh'
    have h2 := (includes_pair _ _ _ (ne_of_lt hij)).mp (Bool.eq_true_of_not_eq_false hh')
    have hc : 1 < (R v ∩ R w).card := by
      apply one_lt_card_iff.mpr
      exact ⟨i.castSucc,j.castSucc,mem_inter.mpr ⟨(mem_filter.mp h1.1).2,(mem_filter.mp h2.1).2⟩,
        mem_inter.mpr ⟨(mem_filter.mp h1.2).2,(mem_filter.mp h2.2).2⟩,
        (Fin.castSucc_injective _).ne (ne_of_lt hij)⟩
    exact (not_lt_of_ge (h.linear v w hvw)) hc
private def columnMask (rows : List Nat) (i : Nat) : Nat :=
  ((List.range 12).filter fun j => rows[j]!.testBit i).foldr (fun j a => 2^j ||| a) 0

private def pairsFor : List Nat → List (Nat × Nat)
  | [] => []
  | i :: is => (is.map fun j => (i,j)) ++ pairsFor is

private def edgeMask (p : Nat × Nat) : Nat := 2 ^ p.1 ||| 2 ^ p.2

private def pairBlocks (rows : List Nat) (p : List Nat) : List (Nat × Nat) :=
  (pairsFor p).filter fun (i,j) => rows[i]! &&& rows[j]! == 0

private def fixedOrder : List Nat := List.range 12

private def required (rows : List Nat) : List Nat :=
  ((List.range 7).map (columnMask rows)) ++ ((pairBlocks rows fixedOrder).map edgeMask)


private def certificateColor (word k : Nat) : Nat := ((word >>> (4*k)) &&& 15) % 12

private def assignments (rows : List Nat) (word : Nat) : List (Nat × Nat) :=
  ((List.range 7).map fun i => (columnMask rows i, i)) ++
    ((pairBlocks rows fixedOrder).zipIdx.map fun (ij,k) => (edgeMask ij, certificateColor word k))

/-- Shift each block into the twelve-bit segment for its color. -/
private def assignmentWord (x : Nat × Nat) : Nat := x.1 <<< (12 * x.2)

private def verifyColor (assignments : List (Nat × Nat)) : Bool :=
  pairwiseDisjoint (assignments.map assignmentWord) 0


private def checkColor (rows : List Nat) (word : Nat) : Bool :=
  verifyColor (assignments rows word)

private theorem assignments_cover (rows : List Nat) (word : Nat) :
    ∀ m ∈ required rows, ∃ k, (m,k) ∈ assignments rows word := by
  intro m hm
  rcases List.mem_append.mp hm with ha | ha
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact ⟨i, List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩)⟩
  · obtain ⟨ij,hij,rfl⟩ := List.mem_map.mp ha
    obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hij
    have hj : (ij,k) ∈ (pairBlocks rows fixedOrder).zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hk, he])
    exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨(ij,k),hj,rfl⟩)⟩

private theorem assignments_bound (rows : List Nat) (word : Nat) :
    ∀ a ∈ assignments rows word, a.2 < 12 := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact (List.mem_range.mp hi).trans (by decide)
  · obtain ⟨⟨ij,k⟩,_,rfl⟩ := List.mem_map.mp ha
    exact Nat.mod_lt _ (by decide)

private theorem shift_disjoint {a b k : Nat} (h : (a <<< k) &&& (b <<< k) = 0) :
    a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hh := congrArg (fun n : Nat => n.testBit (i+k)) h
  have hs : k ≤ i+k := Nat.le_add_left _ _
  simpa [Nat.testBit_and, Nat.testBit_shiftLeft, hs] using hh


private theorem checkColor_sound {rows : List Nat} {word : Nat} (hc : checkColor rows word = true) :
    ∃ c : Finset Point → Fin 12, ∀ A B,
      encode A ∈ required rows → encode B ∈ required rows →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  let ans := assignments rows word
  have hh := assignments_cover rows word
  have hbnd := assignments_bound rows word
  have hpair := (disjoint_of_check _ _ hc).2
  rw [List.pairwise_map] at hpair
  letI : Std.Symm (fun a b => assignmentWord a &&& assignmentWord b = 0) :=
    ⟨fun a b he => by rwa [Nat.and_comm]⟩
  let c (A : Finset Point) : Fin 12 :=
    if ha : encode A ∈ required rows then
      ⟨(hh _ ha).choose, hbnd _ (hh _ ha).choose_spec⟩
    else 0
  refine ⟨c, ?_⟩
  intro A B ha hb hn hmeet he
  let k := (hh _ ha).choose
  have he' : k = (hh _ hb).choose := by
    exact congrArg Fin.val (by simpa only [c, dif_pos ha, dif_pos hb] using he)
  have h₁ : (encode A,k) ∈ ans := (hh _ ha).choose_spec
  have h₂ : (encode B,k) ∈ ans := he'.symm ▸ (hh _ hb).choose_spec
  have hne : (encode A,k) ≠ (encode B,k) :=
    fun eq => hn (encode_injective (congrArg Prod.fst eq))
  exact ((inter12_nonzero_iff A B).mpr hmeet) (shift_disjoint (hpair.forall h₁ h₂ hne))
private def colCount (xs : List Nat) (i : Nat) : Nat := xs.countP (·.testBit i)

private def sizesOf (R : Rows) : List Nat := List.ofFn fun i => (column R i).card

private theorem sizes_get (R : Rows) (i : Col) :
    (sizesOf R)[i.val]! = (column R i).card := by
  have hi : i.val < (sizesOf R).length := by simpa only [sizesOf, List.length_ofFn] using i.isLt
  exact (getElem!_pos (sizesOf R) i.val hi).trans (by simp only [sizesOf, List.getElem_ofFn])

private theorem card_filter_finRange {n : Nat} (p : Fin n → Bool) :
    ((univ : Finset (Fin n)).filter fun i => p i).card = (List.finRange n).countP p := by
  rw [List.countP_eq_length_filter]
  have h : ((List.finRange n).filter p).toFinset = univ.filter fun i => p i := by
    ext i
    simp
  rw [← h, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]

private theorem card_column (R : Rows) (i : Col) :
    colCount (codes R) i.val = (column R i).card := by
  rw [column, ← show (univ.filter fun v : Point => (encode (R v)).testBit i.val) =
      (univ.filter fun v : Point => i ∈ R v) by ext v; simp [testBit_encode],
    card_filter_finRange, colCount, codes, List.ofFn_eq_map, List.countP_map]
  rfl

private def buildBase (p ss : List Nat) : List Nat :=
  p ++ (List.range 6).flatMap (fun i => List.replicate (ss[i]! - colCount p i) (2 ^ i))

private def nonzeroCore (x : Nat) : Bool := projections x != 0
private def tagged (x : Nat) : Bool := x.testBit 6

private theorem count_cores (xs : List Nat) (i : Fin 6) :
    colCount (xs.map projections) i.val = colCount xs i.val := by
  rw [colCount, List.countP_map, colCount]
  congr 1
  funext x
  change (x % 2 ^ 6).testBit i.val = x.testBit i.val
  exact (Nat.testBit_mod_two_pow x 6 i.val).trans (by simp [i.isLt])

private theorem pop_zero (x : Nat) : pop x = 0 ↔ x = 0 := by
  simp only [pop, List.length_eq_zero_iff]
  constructor
  · intro h
    simpa [h] using (Nat.sum_map_two_pow_bitIndices x).symm
  · intro h
    simp [h]

private theorem single_pred (i : Fin 6) (x : Nat) :
    (x.testBit i.val && !isMulti x) = (x == 2 ^ i.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hbit, hp⟩
    have hp' : ¬ 2 ≤ pop x := by simpa [isMulti] using hp
    have hmem := Nat.mem_bitIndices.mpr hbit
    have hh : x.bitIndices.length = 1 := by
      have := List.length_pos_of_mem hmem
      unfold pop at hp'
      omega
    obtain ⟨a, he⟩ := List.length_eq_one_iff.mp hh
    have ha : a = i.val := by simpa [he, eq_comm] using hmem
    simpa [he, ha] using (Nat.sum_map_two_pow_bitIndices x).symm
  · rintro rfl
    simp [pop, isMulti, Nat.testBit_two_pow]

private theorem count_single {xs p : List Nat} (hp : (multiRows xs).Perm p) (i : Fin 6) :
    colCount xs i.val - colCount p i.val = (xs.map projections).count (2 ^ i.val) := by
  have h := List.countP_eq_countP_filter_add (xs.map projections)
    (fun x => x.testBit i.val) isMulti
  rw [← colCount, count_cores xs i, ← show colCount (multiRows xs) i.val =
      (List.filter isMulti (List.map projections xs)).countP (fun x => x.testBit i.val) from rfl,
    show colCount (multiRows xs) i.val = colCount p i.val from hp.countP_eq _] at h
  rw [List.countP_filter, show (fun x => x.testBit i.val && !isMulti x) =
      (fun x => x == 2 ^ i.val) from funext (single_pred i), ← List.count_eq_countP] at h
  omega

private theorem group_codes (ks xs : List Nat) (hn : ks.Nodup)
    (h : ∀ x ∈ xs, x ∈ ks) :
    xs.Perm (ks.flatMap fun k => List.replicate (xs.count k) k) := by
  induction ks generalizing xs with
  | nil =>
    obtain rfl : xs = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => List.not_mem_nil (h x hx))
    simp
  | cons k ks ih =>
    let ys := xs.filter (· != k)
    have hsplit := List.filter_append_perm (fun x => x == k) xs
    have hhead : xs.filter (· == k) = List.replicate (xs.count k) k := by
      rw [List.count_eq_countP, List.countP_eq_length_filter]
      exact List.eq_replicate_length.mpr (by simp +contextual)
    have hrest : ∀ x ∈ ys, x ∈ ks := by
      intro x hx
      have hm := List.mem_filter.mp hx
      have hne : x ≠ k := by simpa using hm.2
      exact (List.mem_cons.mp (h x hm.1)).resolve_left hne
    have hsame : (ks.flatMap fun j => List.replicate (ys.count j) j) =
        ks.flatMap fun j => List.replicate (xs.count j) j := by
      apply List.flatMap_congr
      intro j hj
      have hne := (List.nodup_cons.mp hn).1
      have hne' : j ≠ k := fun he => hne (he ▸ hj)
      simp [ys, List.count_filter, hne']
    rw [hhead] at hsplit
    simpa [hsame, ys] using hsplit.symm.trans ((ih ys (List.nodup_cons.mp hn).2 hrest).append_left _)

private theorem base_perm (R : Rows) {p : List Nat} (hp : (multiRows (codes R)).Perm p) :
    (((codes R).filter nonzeroCore).map projections).Perm (buildBase p (sizesOf R)) := by
  let ws := (codes R).map projections
  let ys := (ws.filter fun x => x != 0).filter fun x => !isMulti x
  have hfilters : (ws.filter fun x => x != 0).filter isMulti = multiRows (codes R) := by
    rw [List.filter_filter, multiRows]
    apply List.filter_congr
    intro x _
    by_cases hx : x = 0 <;> simp [hx, isMulti, pop]
  have hs : (((codes R).filter nonzeroCore).map projections) = ws.filter (· != 0) := by
    simp only [ws, List.filter_map]
    rfl
  rw [hs, buildBase]
  have hys (x : Nat) (hx : x ∈ ys) : x ∈ (List.range 6).map (fun i => 2^i) := by
    obtain ⟨hh, hn⟩ := List.mem_filter.mp hx
    obtain ⟨hm, hx0⟩ := List.mem_filter.mp hh
    rw [List.mem_map] at hm
    obtain ⟨y, _, rfl⟩ := hm
    have hlt : projections y < 64 := Nat.mod_lt _ (by decide)
    have hx0' : projections y ≠ 0 := by simpa using hx0
    have hs : pop (projections y) = 1 := by
      have hn' : pop (projections y) < 2 := by simpa [isMulti] using hn
      have hp0 := (pop_zero _).not.mpr hx0'
      omega
    obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp hs
    have hi' : projections y = 2^i := by
      simpa [hi] using (Nat.sum_map_two_pow_bitIndices (projections y)).symm
    rw [hi', show 64 = 2^6 by decide, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hlt
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hlt, hi'.symm⟩
  have hg := group_codes ((List.range 6).map (fun i => 2^i)) ys
    ((List.nodup_range).map (Nat.pow_right_injective (by decide : 1 < 2))) hys
  rw [List.flatMap_map] at hg
  have hcount (i : Nat) (hi : i ∈ List.range 6) :
      ys.count (2 ^ i) = (sizesOf R)[i]! - colCount p i := by
    have hi' := List.mem_range.mp hi
    let j : Fin 6 := ⟨i, hi'⟩
    have he : (sizesOf R)[i]! = (column R j.castSucc).card := sizes_get R j.castSucc
    have hs' := count_single hp j
    unfold ys
    have hm : (2 ^ i).testBit j.val = true := by simp [j]
    have hp' : (!isMulti (2 ^ i)) = true := by
      have h0 := single_pred j (2 ^ i)
      simp [j, Nat.testBit_two_pow] at h0
      simpa using h0
    rw [List.count_filter (p := fun x => !isMulti x) (a := 2^i) hp',
      List.count_filter (p := fun x => x != 0) (a := 2^i) (by simp)]
    rw [he, ← card_column R j.castSucc]
    exact hs'.symm
  have hcong : ((List.range 6).flatMap fun i => List.replicate (ys.count (2 ^ i)) (2 ^ i)) =
      (List.range 6).flatMap (fun i => List.replicate ((sizesOf R)[i]! - colCount p i) (2 ^ i)) := by
    apply List.flatMap_congr
    intro i hi
    rw [hcount i hi]
  rw [hcong] at hg
  have hsplit := List.filter_append_perm isMulti (ws.filter fun x => x != 0)
  rw [hfilters] at hsplit
  exact hsplit.symm.trans (hp.append hg)

/-- Choose the rows incident with column six. They cannot share a core column. -/
private def grow : List Nat → Nat → Nat → List (List Nat)
  | [], _, k => if k = 0 then [[]] else []
  | r :: rs, used, k =>
    if k > rs.length + 1 then []
    else (grow rs used k).map (r :: ·) ++
      if k > 0 && r &&& used == 0 then
        (grow rs (used ||| r) (k-1)).map ((r+64) :: ·) else []

private def TagApart (a b : Nat) : Prop :=
  tagged a = true → tagged b = true → projections a &&& projections b = 0

private theorem tagApart_symm {a b : Nat} (h : TagApart a b) : TagApart b a :=
  fun hb ha => (Nat.and_comm _ _).trans (h ha hb)

private theorem code_tag (a : Nat) (ha : a < 128) :
    a = if tagged a then projections a + 64 else projections a := by
  have h : ∀ x : Fin 128, x.val = if tagged x.val then projections x.val + 64 else projections x.val := by
    decide
  exact h ⟨a,ha⟩

private theorem grow_complete (bs as : List Nat) (used : Nat)
    (hperm : (as.map projections).Perm bs)
    (hbound : ∀ a ∈ as, a < 128)
    (hlin : as.Pairwise TagApart)
    (hused : ∀ a ∈ as, tagged a = true → projections a &&& used = 0) :
    ∃ ys ∈ grow bs used (as.countP tagged), as.Perm ys := by
  induction bs generalizing as used with
  | nil =>
    have h : as = [] := List.length_eq_zero_iff.mp (by simpa using hperm.length_eq)
    subst as
    exact ⟨[], by simp [grow], .nil⟩
  | cons b bs ih =>
    have hb : b ∈ as.map projections := hperm.mem_iff.mpr (by simp)
    obtain ⟨a, ha, hea⟩ := List.mem_map.mp hb
    let as' := as.erase a
    have hp : as.Perm (a :: as') := List.perm_cons_erase ha
    have hpa : (as'.map projections).Perm bs := by
      have hh := (hp.map projections).symm.trans hperm
      rw [List.map_cons, hea] at hh
      exact List.Perm.cons_inv hh
    have hpair := List.pairwise_cons.mp ((hp.pairwise_iff tagApart_symm).mp hlin)
    have hsub : ∀ x ∈ as', x ∈ as := fun x hx => hp.mem_iff.mpr (by simp [hx])
    have hcount : as.countP tagged = (a :: as').countP tagged := hp.countP_eq _
    have hle : ¬ as.countP tagged > bs.length + 1 := by
      have hh := hperm.length_eq
      have hh' : as.countP tagged ≤ as.length := List.countP_le_length
      simp only [List.length_map, List.length_cons] at hh
      omega
    have hae := code_tag a (hbound a ha)
    cases ht : tagged a with
    | false =>
      have heq : a = b := by simpa [ht, hea] using hae
      have hp' : as.countP tagged = as'.countP tagged := by simpa [ht] using hcount
      obtain ⟨ys, hy, hv⟩ := ih as' used hpa (fun x hx => hbound x (hsub x hx))
        hpair.2 (fun x hx => hused x (hsub x hx))
      refine ⟨b :: ys, ?_, hp.trans (heq ▸ hv.cons a)⟩
      rw [grow, if_neg hle, List.mem_append, hp']
      exact Or.inl (List.mem_map.mpr ⟨ys,hy,rfl⟩)
    | true =>
      have heq : a = b + 64 := by simpa [ht, hea] using hae
      have hb0 : b &&& used = 0 := hea ▸ hused _ ha ht
      have hp' : as.countP tagged = as'.countP tagged + 1 := by simpa [ht] using hcount
      have hnew (x : Nat) (hx : x ∈ as') (hxt : tagged x = true) :
          projections x &&& (used ||| b) = 0 := by
        have hh := hpair.1 x hx ht hxt
        rw [hea, Nat.and_comm] at hh
        rw [Nat.and_or_distrib_left, hh, hused _ (hsub _ hx) hxt]
        rfl
      obtain ⟨ys, hy, hv⟩ := ih as' (used ||| b) hpa (fun x hx => hbound x (hsub x hx))
        hpair.2 hnew
      refine ⟨(b+64) :: ys, ?_, hp.trans (heq ▸ hv.cons a)⟩
      rw [grow, if_neg hle, List.mem_append]
      right
      simp only [hp', hb0, Nat.add_pos_right, Nat.zero_lt_one, decide_true, beq_self_eq_true,
        Bool.and_self, if_true, Nat.add_sub_cancel, List.mem_map]
      exact ⟨ys,hy,rfl⟩

private def makeRows (ss p : List Nat) : List (List Nat) :=
  if (List.range 6).all (fun i => colCount p i ≤ ss[i]!) then
    let base := buildBase p ss
    let last := ss[6]!
    let k := base.length + last - 12
    if 12 ≤ base.length + last && k ≤ last then
      (grow base 0 k).map (fun rows => (rows ++ List.replicate (last-k) 64).insertionSort (· ≤ ·))
    else []
  else []

private theorem codes_mem (R : Rows) {a : Nat} (ha : a ∈ codes R) :
    ∃ v : Point, a = encode (R v) := by
  simpa only [codes, List.mem_ofFn, eq_comm] using ha

private theorem codes_bound (R : Rows) {a : Nat} (ha : a ∈ codes R) :
    a < 128 := by
  obtain ⟨v,rfl⟩ := codes_mem R ha
  exact encode_lt _

private theorem codes_tagApart (R : Rows) (h : Good R) :
    (codes R).Pairwise TagApart := by
  rw [codes, List.ofFn_eq_map, List.pairwise_map]
  apply (List.nodup_finRange _).imp
  intro v w hvw hv hw
  have hv' := (testBit_encode (R v) (6 : Col)).mp hv
  have hw' := (testBit_encode (R w) (6 : Col)).mp hw
  simp only [project_encode, ← encode_inter, encode_eq_zero]
  by_contra hn
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
  have hi' := mem_inter.mp hi
  have hc : 1 < (R v ∩ R w).card := by
    apply one_lt_card_iff.mpr
    refine ⟨i.castSucc, 6, mem_inter.mpr ⟨(mem_filter.mp hi'.1).2,(mem_filter.mp hi'.2).2⟩,
      mem_inter.mpr ⟨hv',hw'⟩, ?_⟩
    intro he
    have hval := congrArg Fin.val he
    have := i.isLt
    change i.val = 6 at hval
    omega
  exact (not_lt_of_ge (h.linear _ _ hvw)) hc

private theorem makeRows_complete (R : Rows) (h : Good R) {p : List Nat}
    (hp : (multiRows (codes R)).Perm p) :
    ∃ xs ∈ makeRows (sizesOf R) p, (codes R).Perm xs := by
  let as := (codes R).filter nonzeroCore
  let zs := (codes R).filter (fun a => !nonzeroCore a)
  let bs := buildBase p (sizesOf R)
  have hps : (codes R).Perm (as ++ zs) := (List.filter_append_perm _ _).symm
  have hp' := base_perm R hp
  have hlen' : as.length = bs.length := by simpa [as, bs] using hp'.length_eq
  have hlen : as.length + zs.length = 12 := by
    have hh := hps.length_eq
    simpa [codes] using hh.symm
  have hz (x : Nat) (hx : x ∈ zs) : x = 64 := by
    have hs := List.mem_filter.mp hx
    have hproj : projections x = 0 := by simpa [nonzeroCore] using hs.2
    obtain ⟨v, hv⟩ := codes_mem R hs.1
    have hn : x ≠ 0 := by
      rw [hv, ne_eq, encode_eq_zero]
      exact (nonempty_iff_ne_empty.mp (h.covered v))
    have hc := code_tag x (codes_bound R hs.1)
    cases ht : tagged x <;> simp [ht,hproj] at hc
    · contradiction
    · exact hc
  have hzs : zs = List.replicate zs.length 64 := List.eq_replicate_length.mpr hz
  have ht : tagged 64 = true := by decide
  have hzt : zs.countP tagged = zs.length := by
    conv_lhs => rw [hzs]
    simp [ht, List.countP_replicate]
  have hsz (i : Col) : (sizesOf R)[i.val]! = colCount (codes R) i.val :=
    (sizes_get R i).trans (card_column R i).symm
  have hs6 := hsz (6 : Col)
  change (sizesOf R)[6]! = (codes R).countP tagged at hs6
  rw [hps.countP_eq, List.countP_append, hzt] at hs6
  have hk : bs.length + (sizesOf R)[6]! - 12 = as.countP tagged := by omega
  have hzlen : (sizesOf R)[6]! - (bs.length + (sizesOf R)[6]! - 12) = zs.length := by omega
  have hfit : ((List.range 6).all fun i => colCount p i ≤ (sizesOf R)[i]!) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    let j : Fin 6 := ⟨i, List.mem_range.mp hi⟩
    have hh := List.countP_eq_countP_filter_add ((codes R).map projections)
      (fun x => x.testBit i) isMulti
    have hcount := count_cores (codes R) j
    change colCount ((codes R).map projections) i = colCount (codes R) i at hcount
    have hpc := hp.countP_eq (fun x => x.testBit i)
    change colCount (multiRows (codes R)) i = colCount p i at hpc
    change colCount ((codes R).map projections) i =
      colCount (multiRows (codes R)) i + _ at hh
    rw [hcount, hpc] at hh
    have hsi := hsz j.castSucc
    change (sizesOf R)[i]! = colCount (codes R) i at hsi
    exact decide_eq_true (by omega)
  obtain ⟨ys, hy, hys⟩ := grow_complete bs as 0 hp'
    (fun a ha => codes_bound R (List.mem_filter.mp ha).1)
    ((codes_tagApart R h).filter _) (fun a _ _ => Nat.and_zero _)
  refine ⟨(ys ++ List.replicate zs.length 64).insertionSort (· ≤ ·), ?_, ?_⟩
  · unfold makeRows
    rw [if_pos hfit]
    dsimp only
    change List.insertionSort (· ≤ ·) (ys ++ List.replicate zs.length 64) ∈
      if (12 ≤ bs.length + (sizesOf R)[6]! && bs.length + (sizesOf R)[6]! - 12 ≤ (sizesOf R)[6]!) then
        (grow bs 0 (bs.length + (sizesOf R)[6]! - 12)).map
          (fun rows => (rows ++ List.replicate ((sizesOf R)[6]! - (bs.length + (sizesOf R)[6]! - 12)) 64).insertionSort (· ≤ ·))
      else []
    have hfit' : (12 ≤ bs.length + (sizesOf R)[6]! &&
      bs.length + (sizesOf R)[6]! - 12 ≤ (sizesOf R)[6]!) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, by omega⟩
    rw [if_pos hfit', hzlen, hk]
    exact List.mem_map.mpr ⟨ys,hy,rfl⟩
  · exact hps.trans ((hys.append_right zs).trans (by
      rw [← hzs]
      exact List.perm_insertionSort (· ≤ ·) _ |>.symm))

private def allSizes : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [3,4,5].flatMap fun a => (allSizes n).map (a :: ·)

private def okSizes (ss : List Nat) : Bool :=
  ss.any (fun x => 4 ≤ x) &&
  (ss.count 5 ≤ 2) &&
  ((ss.map (fun x => x.choose 2 - 1)).sum ≤ 30) &&
  (List.range 5).all (fun i => ss[i+1]! ≤ ss[i]!)

private theorem allSizes_complete (ss : List Nat) (h : ∀ s ∈ ss, 3 ≤ s ∧ s ≤ 5) :
    ss ∈ allSizes ss.length := by
  induction ss with
  | nil => simp [allSizes]
  | cons a as ih =>
    have ha := h a (by simp)
    simp only [List.length_cons, allSizes, List.mem_flatMap, List.mem_map]
    refine ⟨a, ?_, as, ih (fun a ha => h a (by simp [ha])), rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

private theorem okSizes_matrix (R : Rows) (h : Good R)
    (horder : Antitone fun i : Fin 6 => (column R i.castSucc).card) :
    okSizes (sizesOf R) = true := by
  simp only [okSizes, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.all_eq_true, List.mem_range, sizesOf, List.mem_ofFn]
  have hcount : (sizesOf R).count 5 =
      (univ.filter fun i => (column R i).card = 5).card := by
    rw [List.count_eq_countP, sizesOf, List.ofFn_eq_map, List.countP_map]
    rw [show (univ.filter fun i => (column R i).card = 5) =
      (univ.filter fun i => ((column R i).card == 5) = true) by ext i; simp]
    rw [card_filter_finRange]
    rfl
  have hsum : ((sizesOf R).map (fun x => x.choose 2 - 1)).sum =
      ∑ i, ((column R i).card.choose 2 - 1) := by
    rw [sizesOf, List.map_ofFn]
    simp only [List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Function.comp_apply]
  obtain ⟨i,hi⟩ := h.large
  refine ⟨⟨⟨⟨_,⟨i,rfl⟩,hi⟩,decide_eq_true (hcount.trans_le h.pentads)⟩,
    decide_eq_true (hsum.trans_le h.excess)⟩,?_⟩
  intro i hi
  apply decide_eq_true
  let a : Fin 6 := ⟨i, by omega⟩
  let b : Fin 6 := ⟨i+1, by omega⟩
  exact (sizes_get R b.castSucc).trans_le ((horder (show a ≤ b from Nat.le_succ i)).trans
      (sizes_get R a.castSucc).ge)

private theorem sizesOf_mem (R : Rows) (h : Good R)
    (horder : Antitone fun i : Fin 6 => (column R i.castSucc).card) :
    sizesOf R ∈ (allSizes 7).filter okSizes := by
  refine List.mem_filter.mpr ⟨?_, okSizes_matrix R h horder⟩
  have hh := allSizes_complete (sizesOf R) (by
    intro s hs
    rw [sizesOf, List.mem_ofFn] at hs
    obtain ⟨i,rfl⟩ := hs
    exact h.size i)
  simpa [sizesOf] using hh
private def rowAt (xs : List Nat) (i : Point) : Nat := xs[i.val]!

private theorem ofFn_rowAt (xs : List Nat) (h : xs.length = 12) :
    List.ofFn (rowAt xs) = xs := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hi'
    simp only [List.getElem_ofFn, rowAt, getElem!_pos xs i hi']

private theorem card_fiber (f : Point → Nat) (x : Nat) :
    Fintype.card { i : Point // f i = x } = (List.ofFn f).count x := by
  let A := (univ : Finset Point).filter fun i => f i = x
  let e : { i : Point // f i = x } ≃ A :=
    Equiv.subtypeEquivRight (by intro i; simp [A])
  rw [Fintype.card_congr e, Fintype.card_coe, List.count_eq_countP, List.ofFn_eq_map, List.countP_map]
  change A.card = (List.finRange 12).countP (fun i => f i == x)
  rw [← card_filter_finRange]
  congr 1
  ext i
  simp [A]

private theorem row_relabel (R : Rows) {xs : List Nat} (hp : (codes R).Perm xs) :
    ∃ e : Point ≃ Point, ∀ v : Point, rowAt xs (e v) = encode (R v) := by
  have hx : xs.length = 12 := by simpa [codes] using hp.length_eq.symm
  have hf (x : Nat) : Fintype.card { v : Point // encode (R v) = x } =
      Fintype.card { v : Point // rowAt xs v = x } := by
    rw [card_fiber, card_fiber, ofFn_rowAt xs hx]
    exact hp.count_eq _
  let e (x : Nat) := Classical.choice (Fintype.card_eq.mp (hf x))
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private theorem trace_bits (xs : List Nat) (k : Nat) :
    (xs.foldr (fun j a => 2^j ||| a) 0).testBit k = true ↔ k ∈ xs := by
  induction xs with
  | nil => simp
  | cons j js ih =>
    rw [List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons] <;> tauto

private theorem array_column {R : Rows} {xs : List Nat} {e : Point ≃ Point}
    (h : ∀ v, rowAt xs (e v) = encode (R v)) (i : Col) :
    columnMask xs i.val = encode ((column R i).map e.toEmbedding) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [columnMask, trace_bits, List.mem_filter, List.mem_range, testBit_encode_nat]
  constructor
  · rintro ⟨hj,hb⟩
    let k : Point := ⟨j,hj⟩
    have hb' : (rowAt xs (e (e.symm k))).testBit i.val = true := by simpa [rowAt, k] using hb
    rw [h] at hb'
    have hi : i ∈ R (e.symm k) := (testBit_encode _ i).mp hb'
    exact ⟨k, mem_map.mpr ⟨e.symm k, by simp [column, hi], e.apply_symm_apply k⟩, rfl⟩
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨v,hv,he⟩ := mem_map.mp hk
    change e v = k at he
    subst k
    exact ⟨(e v).isLt, by
      change (rowAt xs (e v)).testBit i.val = true
      rw [h]
      exact (testBit_encode _ i).mpr (mem_filter.mp hv).2⟩

private theorem fixedOrder_complete :
    ∀ i j : Point, i < j → (i.val,j.val) ∈ pairsFor fixedOrder := by decide

private theorem required_complete {R : Rows} {xs : List Nat} {e : Point ≃ Point}
    (h : ∀ v, rowAt xs (e v) = encode (R v)) {A : Finset Point} (hA : A ∈ complete R) :
    encode (A.map e.toEmbedding) ∈ required xs := by
  rcases mem_union.mp hA with hA | hA
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, array_column h i⟩
  · obtain ⟨ha, hd⟩ := mem_filter.mp hA
    have hcard : (A.map e.toEmbedding).card = 2 := by simpa using (mem_powersetCard.mp ha).2
    obtain ⟨i,j,hl,he⟩ := (pair12_mask_iff _).mp hcard
    have he' : A.map e.toEmbedding = {i,j} := encode_injective (he.trans (encode_pair _ _ (ne_of_lt hl)).symm)
    have hm (k : Point) (hk : k ∈ ({i,j} : Finset Point)) : e.symm k ∈ A := by
      have hk' : k ∈ A.map e.toEmbedding := he'.symm ▸ hk
      obtain ⟨v,hv,hvk⟩ := mem_map.mp hk'
      exact (e.symm_apply_eq.mpr hvk.symm).symm ▸ hv
    have hd' := hd (e.symm i) (hm i (by simp)) (e.symm j) (hm j (by simp))
      (e.symm.injective.ne (ne_of_lt hl))
    have hh : rowAt xs i &&& rowAt xs j = 0 := by
      have hi := h (e.symm i)
      have hj := h (e.symm j)
      simp only [Equiv.apply_symm_apply] at hi hj
      rw [hi, hj, ← encode_inter, encode_eq_zero]
      exact disjoint_iff_inter_eq_empty.mp hd'
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨(i.val,j.val), List.mem_filter.mpr ⟨fixedOrder_complete i j hl, ?_⟩, he.symm⟩
    simpa [rowAt] using hh

private theorem paint {R : Rows} {xs : List Nat} {word : Nat} (hp : (codes R).Perm xs)
    (hc : checkColor xs word = true) : Colorable (complete R) := by
  obtain ⟨e,he⟩ := row_relabel R hp
  obtain ⟨c,hc⟩ := checkColor_sound hc
  refine ⟨fun A => c (A.val.map e.toEmbedding), ?_⟩
  intro A B hAB hm
  apply hc _ _ (required_complete he A.property) (required_complete he B.property)
  · exact fun he => hAB (Subtype.ext (Finset.map_injective _ he))
  · obtain ⟨v,hv⟩ := hm
    exact ⟨e v, mem_inter.mpr ⟨mem_map.mpr ⟨v,(mem_inter.mp hv).1,rfl⟩,
      mem_map.mpr ⟨v,(mem_inter.mp hv).2,rfl⟩⟩⟩
private def pos (w i : Nat) : Nat := (w >>> (3*i)) &&& 7

private def moveCore (w r : Nat) : Nat :=
  (((List.range 6).filter fun i => r.testBit i).map (pos w)).foldr
    (fun j a => 2^j ||| a) 0

private def checkMove (s : List Nat) (w : Nat) : Bool :=
  pos w 6 == 6 &&
  (List.range 6).all (fun i => pos w i < 6) &&
  (List.range 7).all (fun i => (List.range 7).all (fun j => pos w i != pos w j || i == j)) &&
  (List.range 7).all (fun i => s[pos w i]! == s[i]!)

private theorem checkMove_sound {R : Rows} {w : Nat} (hw : checkMove (sizesOf R) w = true) :
    ∃ e : Col ≃ Col, ∀ i : Col,
      (e i).val = pos w i.val ∧ (column R (e i)).card = (column R i).card := by
  simp only [checkMove, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hw
  have hl (i : Col) : pos w i.val < 7 := by
    by_cases h : i.val < 6
    · exact (of_decide_eq_true (hw.1.1.2 _ h) : pos w i.val < 6).trans (by decide)
    · have hi := i.isLt
      have hi' : i.val = 6 := by omega
      rw [hi', hw.1.1.1]
      decide
  let f (i : Col) : Col := ⟨pos w i.val, hl i⟩
  have hinj : Function.Injective f := by
    intro i j h
    have he := congrArg Fin.val h
    change pos w i.val = pos w j.val at he
    have hh := hw.1.2 _ i.isLt _ j.isLt
    rw [he] at hh
    exact Fin.ext (by simpa using hh)
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e, fun i => ⟨rfl, ?_⟩⟩
  have hvals := hw.2 _ i.isLt
  change (sizesOf R)[(e i).val]! = (sizesOf R)[i.val]! at hvals
  rwa [sizes_get, sizes_get] at hvals

private theorem moveCore_encode {w : Nat} {e : Col ≃ Col}
    (he : ∀ i : Col, (e i).val = pos w i.val) (h6 : e 6 = 6)
    (R : Rows) (v : Point) :
    moveCore w (encode (core R v)) =
      encode (core (fun v => (R v).map e.toEmbedding) v) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [moveCore, trace_bits, List.mem_map, testBit_encode_nat]
  constructor
  · rintro ⟨i, hi, hpos⟩
    obtain ⟨hil, hib⟩ := List.mem_filter.mp hi
    let k : Fin 6 := ⟨i, List.mem_range.mp hil⟩
    have hk : k ∈ core R v := (testBit_encode _ k).mp hib
    have heq : (e k.castSucc).val = j := (he k.castSucc).trans hpos
    have hn : e k.castSucc ≠ 6 := fun h => by
      have h' := congrArg Fin.val (e.injective (h.trans h6.symm))
      have := k.isLt
      change k.val = 6 at h'
      omega
    have hj : j < 6 := by
      have ht := (e k.castSucc).isLt
      have hne : (e k.castSucc).val ≠ 6 := fun eq => hn (Fin.ext eq)
      omega
    refine ⟨⟨j,hj⟩, ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, mem_map.mpr ⟨k.castSucc,
      (mem_filter.mp hk).2, Fin.ext heq⟩⟩
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨i,hi,hi'⟩ := mem_map.mp (mem_filter.mp hk).2
    change e i = k.castSucc at hi'
    have hw : i.val < 6 := by
      have ht := i.isLt
      have hn : i.val ≠ 6 := by
        intro he'
        have heq : i = 6 := Fin.ext he'
        rw [heq, h6] at hi'
        have hc := congrArg Fin.val hi'
        have := k.isLt
        change 6 = k.val at hc
        omega
      omega
    let a : Fin 6 := ⟨i.val,hw⟩
    exact ⟨i.val, List.mem_filter.mpr ⟨List.mem_range.mpr hw,
      (testBit_encode _ a).mpr (mem_filter.mpr ⟨mem_univ _, hi⟩)⟩,
      (he i).symm.trans (congrArg Fin.val hi')⟩

private theorem moveCore_pop {w : Nat} {e : Col ≃ Col}
    (he : ∀ i : Col, (e i).val = pos w i.val) (h6 : e 6 = 6)
    (R : Rows) (v : Point) :
    pop (moveCore w (encode (core R v))) = pop (encode (core R v)) := by
  rw [moveCore_encode he h6, pop_encode, pop_encode]
  have hm (S : Rows) :
      (core S v).map (⟨Fin.castSucc, Fin.castSucc_injective _⟩ : Fin 6 ↪ Col) =
        (S v).erase 6 := by
    ext i
    simp only [core, mem_map, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨j,hj,rfl⟩
      refine ⟨?_, hj⟩
      intro hh
      have hh' := congrArg Fin.val hh
      have := j.isLt
      change j.val = 6 at hh'
      omega
    · rintro ⟨hi,hm⟩
      have hl : i.val < 6 := by
        have hi' : i.val ≠ 6 := fun h => hi (Fin.ext h)
        have := i.isLt
        omega
      exact ⟨⟨i.val,hl⟩,hm,Fin.ext rfl⟩
  have hm' : ((R v).map e.toEmbedding).erase 6 = ((R v).erase 6).map e.toEmbedding := by
    ext i
    simp only [mem_erase, mem_map]
    constructor
    · rintro ⟨hi,a,ha,rfl⟩
      have hf : e.toEmbedding (6 : Col) = 6 := h6
      exact ⟨a, ⟨fun he : a = 6 => hi ((congrArg e.toEmbedding he).trans hf), ha⟩, rfl⟩
    · rintro ⟨a,⟨ha,hi⟩,rfl⟩
      exact ⟨fun h => ha (e.injective (h.trans h6.symm)),a,hi,rfl⟩
  have ha := congrArg Finset.card (hm (fun v => (R v).map e.toEmbedding))
  have hb := congrArg Finset.card (hm R)
  rw [hm', card_map, card_map] at ha
  rw [card_map] at hb
  exact ha.trans hb.symm

private theorem perm_move_multi {w : Nat} {e : Col ≃ Col}
    (he : ∀ i : Col, (e i).val = pos w i.val) (h6 : e 6 = 6)
    (R : Rows) :
    multiRows (codes (fun v => (R v).map e.toEmbedding)) =
      (multiRows (codes R)).map (moveCore w) := by
  have hm (S : Rows) :
      (codes S).map projections = List.ofFn (encode ∘ core S) := by
    simp only [codes, List.map_ofFn, Function.comp_def, project_encode, core]
  rw [multiRows, multiRows, hm, hm]
  have heq : List.ofFn (encode ∘ core (fun v => (R v).map e.toEmbedding)) =
      (List.ofFn (encode ∘ core R)).map (moveCore w) := by
    rw [List.map_ofFn]
    congr 1
    funext v
    exact (moveCore_encode he h6 R v).symm
  rw [heq, List.filter_map]
  congr 1
  apply List.filter_congr
  intro x hx
  obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hx
  simp only [Function.comp_def, isMulti, moveCore_pop he h6]

private theorem relabel_profile {R : Rows} {w : Nat} {p q : List Nat} (hR : Good R)
    (hw : checkMove (sizesOf R) w = true)
    (hp : (multiRows (codes R)).Perm p)
    (hq : ((p.map (moveCore w)).insertionSort (· ≤ ·)) = q.insertionSort (· ≤ ·)) :
    ∃ e : Col ≃ Col, let S : Rows := fun v => (R v).map e.toEmbedding
      Good S ∧ sizesOf S = sizesOf R ∧ (multiRows (codes S)).Perm q := by
  obtain ⟨e,he⟩ := checkMove_sound hw
  have h6 : e 6 = 6 := Fin.ext ((he 6).1.trans (by
    have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hw).1).1).1
    exact beq_iff_eq.mp h))
  let S : Rows := fun v => (R v).map e.toEmbedding
  have hk (i : Fin 6) : ∃ j : Fin 6, e.symm i.castSucc = j.castSucc := by
    have hi : e.symm i.castSucc ≠ 6 := by
      intro hh
      have ht := congrArg e hh
      rw [Equiv.apply_symm_apply, h6] at ht
      have hh' := congrArg Fin.val ht
      have := i.isLt
      change i.val = 6 at hh'
      omega
    have hlt : (e.symm i.castSucc).val < 6 := by
      have hn : (e.symm i.castSucc).val ≠ 6 := fun h => hi (Fin.ext h)
      have := (e.symm i.castSucc).isLt
      omega
    exact ⟨⟨_,hlt⟩,Fin.ext rfl⟩
  have hg : Good S := good_relabel_not_clique R e hR.covered hR.size hR.linear
    hR.large hR.pentads hR.excess (fun i j hij => by
      obtain ⟨a,ha⟩ := hk i
      obtain ⟨b,hb⟩ := hk j
      rw [ha,hb]
      exact hR.clique _ _ (fun he => hij ((Fin.castSucc_injective _)
        (e.symm.injective (ha.trans ((congrArg Fin.castSucc he).trans hb.symm))))))
  have hc (i : Col) : column S i = column R (e.symm i) := by
    ext v
    simp [S, column]
  refine ⟨e, hg, ?_, ?_⟩
  · apply congrArg List.ofFn
    funext i
    exact (congrArg Finset.card (hc i)).trans (by simpa using ((he (e.symm i)).2).symm)
  · rw [perm_move_multi (fun i => (he i).1) h6]
    refine (hp.map _).trans ((List.perm_insertionSort (· ≤ ·) (p.map (moveCore w))).symm.trans ?_)
    rw [hq]
    exact List.perm_insertionSort (· ≤ ·) q
private def checkStep (s : List Nat) (reps : List (List Nat)) (p : List Nat)
    (d : Nat × Nat) : Bool :=
  if d.2 == 0 then (makeRows s p).isEmpty else
    d.1 < reps.length && checkMove s d.2 &&
      ((p.map (moveCore d.2)).insertionSort (· ≤ ·) == (reps[d.1]!).insertionSort (· ≤ ·))

private def checkSteps (s : List Nat) (reps : List (List Nat)) :
    List (List Nat) → List (Nat × Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, d :: ds => checkStep s reps p d && checkSteps s reps ps ds

private theorem checkSteps_sound {s : List Nat} {reps ps : List (List Nat)} {ds : List (Nat × Nat)}
    (h : checkSteps s reps ps ds = true) {p xs : List Nat} (hp : p ∈ ps) (hx : xs ∈ makeRows s p) :
    ∃ q ∈ reps, ∃ w : Nat, checkMove s w = true ∧
      (p.map (moveCore w)).insertionSort (· ≤ ·) = q.insertionSort (· ≤ ·) := by
  induction ps generalizing ds with
  | nil => simp at hp
  | cons a as ih =>
    cases ds with
    | nil => simp [checkSteps] at h
    | cons d ds =>
      have hh := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hp with rfl | hp
      · have hd := hh.1
        change checkStep s reps p d = true at hd
        unfold checkStep at hd
        split at hd
        · have he := List.isEmpty_iff.mp hd
          rw [he] at hx
          simp at hx
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
          have hlt : d.1 < reps.length := hd.1.1
          exact ⟨reps[d.1]!, (getElem!_pos reps d.1 hlt).symm ▸ List.getElem_mem hlt,
            d.2, hd.1.2, hd.2⟩
      · exact ih hh.2 hp

private structure OrbitData where
  sizes : List Nat
  entries : List (List Nat × List Nat)
  steps : List (Nat × Nat)

private def OrbitData.reps (d : OrbitData) : List (List Nat) :=
  d.entries.map Prod.fst

private def checkRows : List (List Nat) → List Nat → Bool
  | [], [] => true
  | r :: rs, w :: ws => checkColor r w && checkRows rs ws
  | _, _ => false

private theorem checkRows_sound {rs : List (List Nat)} {ws : List Nat}
    (h : checkRows rs ws = true) {r : List Nat} (hr : r ∈ rs) :
    ∃ w : Nat, checkColor r w = true := by
  induction rs generalizing ws with
  | nil => simp at hr
  | cons s ss ih =>
    cases ws with
    | nil => simp [checkRows] at h
    | cons w ws =>
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hr with rfl | ht
      · exact ⟨w,ha⟩
      · exact ih hb ht

private def checkPacking (s : List Nat) (ps : List (List Nat × List Nat)) : Bool :=
  ps.all fun (p,ws) => checkRows (makeRows s p) ws

private theorem checkPacking_append {s : List Nat} {p q : List (List Nat × List Nat)}
    (h₁ : checkPacking s p = true) (h₂ : checkPacking s q = true) :
    checkPacking s (p ++ q) = true := by
  unfold checkPacking
  rw [List.all_append]
  change (checkPacking s p && checkPacking s q) = true
  rw [h₁, h₂] <;> rfl

private theorem checkPacking_sound {d : OrbitData} (h : checkPacking d.sizes d.entries = true)
    {p r : List Nat} (hp : p ∈ d.reps) (hr : r ∈ makeRows d.sizes p) :
    ∃ w : Nat, checkColor r w = true := by
  obtain ⟨⟨q,ws⟩,hm,he⟩ := List.mem_map.mp hp
  change q = p at he
  subst q
  exact checkRows_sound (List.all_eq_true.mp h _ hm) hr
private def packTable : List (List Nat) := [
  [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48],
  [3, 5, 6, 9, 10, 12, 17, 18, 20, 56, 33, 34, 36],
  [3, 5, 6, 9, 10, 12, 17, 18, 52, 24, 33, 34, 40],
  [3, 5, 6, 9, 10, 12, 17, 50, 20, 24, 33, 36, 40],
  [3, 5, 6, 9, 10, 12, 49, 18, 20, 24, 34, 36, 40],
  [3, 5, 6, 9, 10, 28, 17, 18, 33, 34, 36, 40, 48],
  [3, 5, 6, 9, 10, 28, 17, 50, 33, 36, 40],
  [3, 5, 6, 9, 10, 28, 49, 18, 34, 36, 40],
  [3, 5, 6, 9, 10, 44, 17, 18, 20, 24, 33, 34, 48],
  [3, 5, 6, 9, 10, 44, 17, 50, 20, 24, 33],
  [3, 5, 6, 9, 10, 44, 49, 18, 20, 24, 34],
  [3, 5, 6, 9, 10, 60, 17, 18, 33, 34],
  [3, 5, 6, 9, 26, 12, 17, 20, 33, 34, 36, 40, 48],
  [3, 5, 6, 9, 26, 12, 17, 52, 33, 34, 40],
  [3, 5, 6, 9, 26, 12, 49, 20, 34, 36, 40],
  [3, 5, 6, 9, 26, 44, 17, 20, 33, 34, 48],
  [3, 5, 6, 9, 26, 44, 49, 20, 34],
  [3, 5, 6, 9, 42, 12, 17, 18, 20, 24, 33, 36, 48],
  [3, 5, 6, 9, 42, 12, 17, 18, 52, 24, 33],
  [3, 5, 6, 9, 42, 12, 49, 18, 20, 24, 36],
  [3, 5, 6, 9, 42, 28, 17, 18, 33, 36, 48],
  [3, 5, 6, 9, 42, 28, 49, 18, 36],
  [3, 5, 6, 9, 58, 12, 17, 20, 33, 36],
  [3, 5, 6, 25, 10, 12, 18, 20, 33, 34, 36, 40, 48],
  [3, 5, 6, 25, 10, 12, 18, 52, 33, 34, 40],
  [3, 5, 6, 25, 10, 12, 50, 20, 33, 36, 40],
  [3, 5, 6, 25, 10, 44, 18, 20, 33, 34, 48],
  [3, 5, 6, 25, 10, 44, 50, 20, 33],
  [3, 5, 6, 25, 42, 12, 18, 20, 33, 36, 48],
  [3, 5, 6, 25, 42, 12, 18, 52, 33],
  [3, 5, 6, 41, 10, 12, 17, 18, 20, 24, 34, 36, 48],
  [3, 5, 6, 41, 10, 12, 17, 18, 52, 24, 34],
  [3, 5, 6, 41, 10, 12, 17, 50, 20, 24, 36],
  [3, 5, 6, 41, 10, 28, 17, 18, 34, 36, 48],
  [3, 5, 6, 41, 10, 28, 17, 50, 36],
  [3, 5, 6, 41, 26, 12, 17, 20, 34, 36, 48],
  [3, 5, 6, 41, 26, 12, 17, 52, 34],
  [3, 5, 6, 57, 10, 12, 18, 20, 34, 36],
  [3, 5, 14, 9, 17, 18, 20, 24, 33, 34, 36, 40, 48],
  [3, 5, 14, 9, 17, 18, 20, 56, 33, 34, 36],
  [3, 5, 14, 9, 17, 18, 52, 24, 33, 34, 40],
  [3, 5, 14, 9, 17, 50, 20, 24, 33, 36, 40],
  [3, 5, 14, 9, 49, 18, 20, 24, 34, 36, 40],
  [3, 5, 14, 25, 18, 20, 33, 34, 36, 40, 48],
  [3, 5, 14, 25, 18, 52, 33, 34, 40],
  [3, 5, 14, 25, 50, 20, 33, 36, 40],
  [3, 5, 14, 41, 17, 18, 20, 24, 34, 36, 48],
  [3, 5, 14, 41, 17, 18, 52, 24, 34],
  [3, 5, 14, 41, 17, 50, 20, 24, 36],
  [3, 5, 14, 57, 18, 20, 34, 36],
  [3, 5, 22, 9, 10, 12, 17, 24, 33, 34, 36, 40, 48],
  [3, 5, 22, 9, 10, 12, 17, 56, 33, 34, 36],
  [3, 5, 22, 9, 10, 12, 49, 24, 34, 36, 40],
  [3, 5, 22, 9, 10, 44, 17, 24, 33, 34, 48],
  [3, 5, 22, 9, 10, 44, 49, 24, 34],
  [3, 5, 22, 9, 42, 12, 17, 24, 33, 36, 48],
  [3, 5, 22, 9, 42, 12, 49, 24, 36],
  [3, 5, 22, 25, 10, 12, 33, 34, 36, 40, 48],
  [3, 5, 22, 25, 10, 44, 33, 34, 48],
  [3, 5, 22, 25, 42, 12, 33, 36, 48],
  [3, 5, 22, 41, 10, 12, 17, 24, 34, 36, 48],
  [3, 5, 22, 57, 10, 12, 34, 36],
  [3, 5, 30, 9, 17, 33, 34, 36, 40, 48],
  [3, 5, 30, 9, 49, 34, 36, 40],
  [3, 5, 30, 41, 17, 34, 36, 48],
  [3, 5, 38, 9, 10, 12, 17, 18, 20, 24, 33, 40, 48],
  [3, 5, 38, 9, 10, 12, 17, 18, 20, 56, 33],
  [3, 5, 38, 9, 10, 12, 49, 18, 20, 24, 40],
  [3, 5, 38, 9, 10, 28, 17, 18, 33, 40, 48],
  [3, 5, 38, 9, 10, 28, 49, 18, 40],
  [3, 5, 38, 9, 26, 12, 17, 20, 33, 40, 48],
  [3, 5, 38, 9, 26, 12, 49, 20, 40],
  [3, 5, 38, 25, 10, 12, 18, 20, 33, 40, 48],
  [3, 5, 38, 41, 10, 12, 17, 18, 20, 24, 48],
  [3, 5, 38, 41, 10, 28, 17, 18, 48],
  [3, 5, 38, 41, 26, 12, 17, 20, 48],
  [3, 5, 38, 57, 10, 12, 18, 20],
  [3, 5, 46, 9, 17, 18, 20, 24, 33, 48],
  [3, 5, 46, 9, 49, 18, 20, 24],
  [3, 5, 46, 25, 18, 20, 33, 48],
  [3, 5, 54, 9, 10, 12, 17, 24, 33, 40],
  [3, 5, 54, 25, 10, 12, 33, 40],
  [3, 5, 54, 41, 10, 12, 17, 24],
  [3, 5, 62, 9, 17, 33],
  [3, 13, 6, 10, 17, 18, 20, 24, 33, 34, 36, 40, 48],
  [3, 13, 6, 10, 17, 18, 20, 56, 33, 34, 36],
  [3, 13, 6, 10, 17, 18, 52, 24, 33, 34, 40],
  [3, 13, 6, 10, 17, 50, 20, 24, 33, 36, 40],
  [3, 13, 6, 10, 49, 18, 20, 24, 34, 36, 40],
  [3, 13, 6, 26, 17, 20, 33, 34, 36, 40, 48],
  [3, 13, 6, 26, 17, 52, 33, 34, 40],
  [3, 13, 6, 26, 49, 20, 34, 36, 40],
  [3, 13, 6, 42, 17, 18, 20, 24, 33, 36, 48],
  [3, 13, 6, 42, 17, 18, 52, 24, 33],
  [3, 13, 6, 42, 49, 18, 20, 24, 36],
  [3, 13, 6, 58, 17, 20, 33, 36],
  [3, 13, 22, 10, 17, 24, 33, 34, 36, 40, 48],
  [3, 13, 22, 10, 17, 56, 33, 34, 36],
  [3, 13, 22, 10, 49, 24, 34, 36, 40],
  [3, 13, 22, 42, 17, 24, 33, 36, 48],
  [3, 13, 22, 42, 49, 24, 36],
  [3, 13, 38, 10, 17, 18, 20, 24, 33, 40, 48],
  [3, 13, 38, 10, 17, 18, 20, 56, 33],
  [3, 13, 38, 10, 49, 18, 20, 24, 40],
  [3, 13, 38, 26, 17, 20, 33, 40, 48],
  [3, 13, 38, 26, 49, 20, 40],
  [3, 13, 54, 10, 17, 24, 33, 40],
  [3, 21, 6, 9, 10, 12, 18, 24, 33, 34, 36, 40, 48],
  [3, 21, 6, 9, 10, 12, 18, 56, 33, 34, 36],
  [3, 21, 6, 9, 10, 12, 50, 24, 33, 36, 40],
  [3, 21, 6, 9, 10, 44, 18, 24, 33, 34, 48],
  [3, 21, 6, 9, 10, 44, 50, 24, 33],
  [3, 21, 6, 9, 26, 12, 33, 34, 36, 40, 48],
  [3, 21, 6, 9, 26, 44, 33, 34, 48],
  [3, 21, 6, 9, 42, 12, 18, 24, 33, 36, 48],
  [3, 21, 6, 9, 58, 12, 33, 36],
  [3, 21, 6, 41, 10, 12, 18, 24, 34, 36, 48],
  [3, 21, 6, 41, 10, 12, 50, 24, 36],
  [3, 21, 6, 41, 26, 12, 34, 36, 48],
  [3, 21, 14, 9, 18, 24, 33, 34, 36, 40, 48],
  [3, 21, 14, 9, 18, 56, 33, 34, 36],
  [3, 21, 14, 9, 50, 24, 33, 36, 40],
  [3, 21, 14, 41, 18, 24, 34, 36, 48],
  [3, 21, 14, 41, 50, 24, 36],
  [3, 21, 38, 9, 10, 12, 18, 24, 33, 40, 48],
  [3, 21, 38, 9, 10, 12, 18, 56, 33],
  [3, 21, 38, 9, 26, 12, 33, 40, 48],
  [3, 21, 38, 41, 10, 12, 18, 24, 48],
  [3, 21, 38, 41, 26, 12, 48],
  [3, 21, 46, 9, 18, 24, 33, 48],
  [3, 29, 6, 10, 18, 33, 34, 36, 40, 48],
  [3, 29, 6, 10, 50, 33, 36, 40],
  [3, 29, 6, 42, 18, 33, 36, 48],
  [3, 29, 38, 10, 18, 33, 40, 48],
  [3, 37, 6, 9, 10, 12, 17, 18, 20, 24, 34, 40, 48],
  [3, 37, 6, 9, 10, 12, 17, 18, 20, 56, 34],
  [3, 37, 6, 9, 10, 12, 17, 50, 20, 24, 40],
  [3, 37, 6, 9, 10, 28, 17, 18, 34, 40, 48],
  [3, 37, 6, 9, 10, 28, 17, 50, 40],
  [3, 37, 6, 9, 26, 12, 17, 20, 34, 40, 48],
  [3, 37, 6, 9, 42, 12, 17, 18, 20, 24, 48],
  [3, 37, 6, 9, 42, 28, 17, 18, 48],
  [3, 37, 6, 9, 58, 12, 17, 20],
  [3, 37, 6, 25, 10, 12, 18, 20, 34, 40, 48],
  [3, 37, 6, 25, 10, 12, 50, 20, 40],
  [3, 37, 6, 25, 42, 12, 18, 20, 48],
  [3, 37, 14, 9, 17, 18, 20, 24, 34, 40, 48],
  [3, 37, 14, 9, 17, 18, 20, 56, 34],
  [3, 37, 14, 9, 17, 50, 20, 24, 40],
  [3, 37, 14, 25, 18, 20, 34, 40, 48],
  [3, 37, 14, 25, 50, 20, 40],
  [3, 37, 22, 9, 10, 12, 17, 24, 34, 40, 48],
  [3, 37, 22, 9, 10, 12, 17, 56, 34],
  [3, 37, 22, 9, 42, 12, 17, 24, 48],
  [3, 37, 22, 25, 10, 12, 34, 40, 48],
  [3, 37, 22, 25, 42, 12, 48],
  [3, 37, 30, 9, 17, 34, 40, 48],
  [3, 45, 6, 10, 17, 18, 20, 24, 34, 48],
  [3, 45, 6, 10, 17, 50, 20, 24],
  [3, 45, 6, 26, 17, 20, 34, 48],
  [3, 45, 22, 10, 17, 24, 34, 48],
  [3, 53, 6, 9, 10, 12, 18, 24, 34, 40],
  [3, 53, 6, 9, 26, 12, 34, 40],
  [3, 53, 6, 9, 42, 12, 18, 24],
  [3, 53, 14, 9, 18, 24, 34, 40],
  [3, 61, 6, 10, 18, 34],
  [7, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48],
  [7, 9, 10, 12, 17, 18, 20, 56, 33, 34, 36],
  [7, 9, 10, 12, 17, 18, 52, 24, 33, 34, 40],
  [7, 9, 10, 12, 17, 50, 20, 24, 33, 36, 40],
  [7, 9, 10, 12, 49, 18, 20, 24, 34, 36, 40],
  [7, 9, 10, 28, 17, 18, 33, 34, 36, 40, 48],
  [7, 9, 10, 28, 17, 50, 33, 36, 40],
  [7, 9, 10, 28, 49, 18, 34, 36, 40],
  [7, 9, 10, 44, 17, 18, 20, 24, 33, 34, 48],
  [7, 9, 10, 44, 17, 50, 20, 24, 33],
  [7, 9, 10, 44, 49, 18, 20, 24, 34],
  [7, 9, 10, 60, 17, 18, 33, 34],
  [7, 9, 26, 12, 17, 20, 33, 34, 36, 40, 48],
  [7, 9, 26, 12, 17, 52, 33, 34, 40],
  [7, 9, 26, 12, 49, 20, 34, 36, 40],
  [7, 9, 26, 44, 17, 20, 33, 34, 48],
  [7, 9, 26, 44, 49, 20, 34],
  [7, 9, 42, 12, 17, 18, 20, 24, 33, 36, 48],
  [7, 9, 42, 12, 17, 18, 52, 24, 33],
  [7, 9, 42, 12, 49, 18, 20, 24, 36],
  [7, 9, 42, 28, 17, 18, 33, 36, 48],
  [7, 9, 42, 28, 49, 18, 36],
  [7, 9, 58, 12, 17, 20, 33, 36],
  [7, 25, 10, 12, 18, 20, 33, 34, 36, 40, 48],
  [7, 25, 10, 12, 18, 52, 33, 34, 40],
  [7, 25, 10, 12, 50, 20, 33, 36, 40],
  [7, 25, 10, 44, 18, 20, 33, 34, 48],
  [7, 25, 10, 44, 50, 20, 33],
  [7, 25, 42, 12, 18, 20, 33, 36, 48],
  [7, 25, 42, 12, 18, 52, 33],
  [7, 41, 10, 12, 17, 18, 20, 24, 34, 36, 48],
  [7, 41, 10, 12, 17, 18, 52, 24, 34],
  [7, 41, 10, 12, 17, 50, 20, 24, 36],
  [7, 41, 10, 28, 17, 18, 34, 36, 48],
  [7, 41, 10, 28, 17, 50, 36],
  [7, 41, 26, 12, 17, 20, 34, 36, 48],
  [7, 41, 26, 12, 17, 52, 34],
  [7, 57, 10, 12, 18, 20, 34, 36],
  [11, 5, 6, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48],
  [11, 5, 6, 12, 17, 18, 20, 56, 33, 34, 36],
  [11, 5, 6, 12, 17, 18, 52, 24, 33, 34, 40],
  [11, 5, 6, 12, 17, 50, 20, 24, 33, 36, 40],
  [11, 5, 6, 12, 49, 18, 20, 24, 34, 36, 40],
  [11, 5, 6, 28, 17, 18, 33, 34, 36, 40, 48],
  [11, 5, 6, 28, 17, 50, 33, 36, 40],
  [11, 5, 6, 28, 49, 18, 34, 36, 40],
  [11, 5, 6, 44, 17, 18, 20, 24, 33, 34, 48],
  [11, 5, 6, 44, 17, 50, 20, 24, 33],
  [11, 5, 6, 44, 49, 18, 20, 24, 34],
  [11, 5, 6, 60, 17, 18, 33, 34],
  [11, 5, 22, 12, 17, 24, 33, 34, 36, 40, 48],
  [11, 5, 22, 12, 17, 56, 33, 34, 36],
  [11, 5, 22, 12, 49, 24, 34, 36, 40],
  [11, 5, 22, 44, 17, 24, 33, 34, 48],
  [11, 5, 22, 44, 49, 24, 34],
  [11, 5, 38, 12, 17, 18, 20, 24, 33, 40, 48],
  [11, 5, 38, 12, 17, 18, 20, 56, 33],
  [11, 5, 38, 12, 49, 18, 20, 24, 40],
  [11, 5, 38, 28, 17, 18, 33, 40, 48],
  [11, 5, 38, 28, 49, 18, 40],
  [11, 5, 54, 12, 17, 24, 33, 40],
  [11, 21, 6, 12, 18, 24, 33, 34, 36, 40, 48],
  [11, 21, 6, 12, 18, 56, 33, 34, 36],
  [11, 21, 6, 12, 50, 24, 33, 36, 40],
  [11, 21, 6, 44, 18, 24, 33, 34, 48],
  [11, 21, 6, 44, 50, 24, 33],
  [11, 21, 38, 12, 18, 24, 33, 40, 48],
  [11, 21, 38, 12, 18, 56, 33],
  [11, 37, 6, 12, 17, 18, 20, 24, 34, 40, 48],
  [11, 37, 6, 12, 17, 18, 20, 56, 34],
  [11, 37, 6, 12, 17, 50, 20, 24, 40],
  [11, 37, 6, 28, 17, 18, 34, 40, 48],
  [11, 37, 6, 28, 17, 50, 40],
  [11, 37, 22, 12, 17, 24, 34, 40, 48],
  [11, 37, 22, 12, 17, 56, 34],
  [11, 53, 6, 12, 18, 24, 34, 40],
  [15, 17, 18, 20, 24, 33, 34, 36, 40, 48],
  [15, 17, 18, 20, 56, 33, 34, 36],
  [15, 17, 18, 52, 24, 33, 34, 40],
  [15, 17, 50, 20, 24, 33, 36, 40],
  [15, 49, 18, 20, 24, 34, 36, 40],
  [19, 5, 6, 9, 10, 12, 20, 24, 33, 34, 36, 40, 48],
  [19, 5, 6, 9, 10, 12, 20, 56, 33, 34, 36],
  [19, 5, 6, 9, 10, 12, 52, 24, 33, 34, 40],
  [19, 5, 6, 9, 10, 28, 33, 34, 36, 40, 48],
  [19, 5, 6, 9, 10, 44, 20, 24, 33, 34, 48],
  [19, 5, 6, 9, 10, 60, 33, 34],
  [19, 5, 6, 9, 42, 12, 20, 24, 33, 36, 48],
  [19, 5, 6, 9, 42, 12, 52, 24, 33],
  [19, 5, 6, 9, 42, 28, 33, 36, 48],
  [19, 5, 6, 41, 10, 12, 20, 24, 34, 36, 48],
  [19, 5, 6, 41, 10, 12, 52, 24, 34],
  [19, 5, 6, 41, 10, 28, 34, 36, 48],
  [19, 5, 14, 9, 20, 24, 33, 34, 36, 40, 48],
  [19, 5, 14, 9, 20, 56, 33, 34, 36],
  [19, 5, 14, 9, 52, 24, 33, 34, 40],
  [19, 5, 14, 41, 20, 24, 34, 36, 48],
  [19, 5, 14, 41, 52, 24, 34],
  [19, 5, 38, 9, 10, 12, 20, 24, 33, 40, 48],
  [19, 5, 38, 9, 10, 12, 20, 56, 33],
  [19, 5, 38, 9, 10, 28, 33, 40, 48],
  [19, 5, 38, 41, 10, 12, 20, 24, 48],
  [19, 5, 38, 41, 10, 28, 48],
  [19, 5, 46, 9, 20, 24, 33, 48],
  [19, 13, 6, 10, 20, 24, 33, 34, 36, 40, 48],
  [19, 13, 6, 10, 20, 56, 33, 34, 36],
  [19, 13, 6, 10, 52, 24, 33, 34, 40],
  [19, 13, 6, 42, 20, 24, 33, 36, 48],
  [19, 13, 6, 42, 52, 24, 33],
  [19, 13, 38, 10, 20, 24, 33, 40, 48],
  [19, 13, 38, 10, 20, 56, 33],
  [19, 37, 6, 9, 10, 12, 20, 24, 34, 40, 48],
  [19, 37, 6, 9, 10, 12, 20, 56, 34],
  [19, 37, 6, 9, 10, 28, 34, 40, 48],
  [19, 37, 6, 9, 42, 12, 20, 24, 48],
  [19, 37, 6, 9, 42, 28, 48],
  [19, 37, 14, 9, 20, 24, 34, 40, 48],
  [19, 37, 14, 9, 20, 56, 34],
  [19, 45, 6, 10, 20, 24, 34, 48],
  [23, 9, 10, 12, 24, 33, 34, 36, 40, 48],
  [23, 9, 10, 12, 56, 33, 34, 36],
  [23, 9, 10, 44, 24, 33, 34, 48],
  [23, 9, 42, 12, 24, 33, 36, 48],
  [23, 41, 10, 12, 24, 34, 36, 48],
  [27, 5, 6, 12, 20, 33, 34, 36, 40, 48],
  [27, 5, 6, 12, 52, 33, 34, 40],
  [27, 5, 6, 44, 20, 33, 34, 48],
  [27, 5, 38, 12, 20, 33, 40, 48],
  [27, 37, 6, 12, 20, 34, 40, 48],
  [31, 33, 34, 36, 40, 48],
  [35, 5, 6, 9, 10, 12, 17, 18, 20, 24, 36, 40, 48],
  [35, 5, 6, 9, 10, 12, 17, 18, 20, 56, 36],
  [35, 5, 6, 9, 10, 12, 17, 18, 52, 24, 40],
  [35, 5, 6, 9, 10, 28, 17, 18, 36, 40, 48],
  [35, 5, 6, 9, 10, 44, 17, 18, 20, 24, 48],
  [35, 5, 6, 9, 10, 60, 17, 18],
  [35, 5, 6, 9, 26, 12, 17, 20, 36, 40, 48],
  [35, 5, 6, 9, 26, 12, 17, 52, 40],
  [35, 5, 6, 9, 26, 44, 17, 20, 48],
  [35, 5, 6, 25, 10, 12, 18, 20, 36, 40, 48],
  [35, 5, 6, 25, 10, 12, 18, 52, 40],
  [35, 5, 6, 25, 10, 44, 18, 20, 48],
  [35, 5, 14, 9, 17, 18, 20, 24, 36, 40, 48],
  [35, 5, 14, 9, 17, 18, 20, 56, 36],
  [35, 5, 14, 9, 17, 18, 52, 24, 40],
  [35, 5, 14, 25, 18, 20, 36, 40, 48],
  [35, 5, 14, 25, 18, 52, 40],
  [35, 5, 22, 9, 10, 12, 17, 24, 36, 40, 48],
  [35, 5, 22, 9, 10, 12, 17, 56, 36],
  [35, 5, 22, 9, 10, 44, 17, 24, 48],
  [35, 5, 22, 25, 10, 12, 36, 40, 48],
  [35, 5, 22, 25, 10, 44, 48],
  [35, 5, 30, 9, 17, 36, 40, 48],
  [35, 13, 6, 10, 17, 18, 20, 24, 36, 40, 48],
  [35, 13, 6, 10, 17, 18, 20, 56, 36],
  [35, 13, 6, 10, 17, 18, 52, 24, 40],
  [35, 13, 6, 26, 17, 20, 36, 40, 48],
  [35, 13, 6, 26, 17, 52, 40],
  [35, 13, 22, 10, 17, 24, 36, 40, 48],
  [35, 13, 22, 10, 17, 56, 36],
  [35, 21, 6, 9, 10, 12, 18, 24, 36, 40, 48],
  [35, 21, 6, 9, 10, 12, 18, 56, 36],
  [35, 21, 6, 9, 10, 44, 18, 24, 48],
  [35, 21, 6, 9, 26, 12, 36, 40, 48],
  [35, 21, 6, 9, 26, 44, 48],
  [35, 21, 14, 9, 18, 24, 36, 40, 48],
  [35, 21, 14, 9, 18, 56, 36],
  [35, 29, 6, 10, 18, 36, 40, 48],
  [39, 9, 10, 12, 17, 18, 20, 24, 40, 48],
  [39, 9, 10, 12, 17, 18, 20, 56],
  [39, 9, 10, 28, 17, 18, 40, 48],
  [39, 9, 26, 12, 17, 20, 40, 48],
  [39, 25, 10, 12, 18, 20, 40, 48],
  [43, 5, 6, 12, 17, 18, 20, 24, 36, 48],
  [43, 5, 6, 12, 17, 18, 52, 24],
  [43, 5, 6, 28, 17, 18, 36, 48],
  [43, 5, 22, 12, 17, 24, 36, 48],
  [43, 21, 6, 12, 18, 24, 36, 48],
  [47, 17, 18, 20, 24, 48],
  [51, 5, 6, 9, 10, 12, 20, 24, 36, 40],
  [51, 5, 6, 9, 10, 28, 36, 40],
  [51, 5, 6, 9, 10, 44, 20, 24],
  [51, 5, 14, 9, 20, 24, 36, 40],
  [51, 13, 6, 10, 20, 24, 36, 40],
  [55, 9, 10, 12, 24, 40],
  [59, 5, 6, 12, 20, 36],
  [63]
]

private def sizeTable : List (List Nat) := [
  [3, 3, 3, 3, 3, 3, 4],
  [3, 3, 3, 3, 3, 3, 5],
  [4, 3, 3, 3, 3, 3, 3],
  [4, 3, 3, 3, 3, 3, 4],
  [4, 3, 3, 3, 3, 3, 5],
  [4, 4, 3, 3, 3, 3, 3],
  [4, 4, 3, 3, 3, 3, 4],
  [4, 4, 3, 3, 3, 3, 5],
  [4, 4, 4, 3, 3, 3, 3],
  [4, 4, 4, 3, 3, 3, 4],
  [4, 4, 4, 3, 3, 3, 5],
  [4, 4, 4, 4, 3, 3, 3],
  [4, 4, 4, 4, 3, 3, 4],
  [4, 4, 4, 4, 4, 3, 3],
  [5, 3, 3, 3, 3, 3, 3],
  [5, 3, 3, 3, 3, 3, 4],
  [5, 3, 3, 3, 3, 3, 5],
  [5, 4, 3, 3, 3, 3, 3],
  [5, 4, 3, 3, 3, 3, 4],
  [5, 4, 4, 3, 3, 3, 3],
  [5, 4, 4, 3, 3, 3, 4],
  [5, 4, 4, 4, 3, 3, 3],
  [5, 5, 3, 3, 3, 3, 3]
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pack_eq : pack 15 coreEdges = packTable := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem sizes_eq : (allSizes 7).filter okSizes = sizeTable := by decide +kernel

private def reps0_0 : List (List Nat × List Nat) := [
  
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored0_0 : checkPacking [3, 3, 3, 3, 3, 3, 4] reps0_0 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile0 : OrbitData :=
  ⟨[3, 3, 3, 3, 3, 3, 4], reps0_0, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves0 : checkSteps profile0.sizes profile0.reps packTable profile0.steps = true :=
  by decide +kernel


private theorem colored0 : checkPacking profile0.sizes profile0.entries = true :=
  colored0_0

private def reps1_0 : List (List Nat × List Nat) := [
  ([3, 21, 38, 41, 26, 12, 48], [0x73102217483408a025798531b10457647a2398])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored1_0 : checkPacking [3, 3, 3, 3, 3, 3, 5] reps1_0 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile1 : OrbitData :=
  ⟨[3, 3, 3, 3, 3, 3, 5], reps1_0, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 1692432), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1749776), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 1627920), (0, 0), (0, 1620752), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1742608), (0, 0), (0, 1678096), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1693776), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1751120), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1628368), (0, 0), (0, 1620304), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1743056), (0, 0),
    (0, 1677648), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1690192),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1624784), (0, 0),
    (0, 1623888), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1753808), (0, 0), (0, 1688400), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 1718864), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1710800),
    (0, 0), (0, 1709904), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1725136), (0, 0), (0, 1717072), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves1 : checkSteps profile1.sizes profile1.reps packTable profile1.steps = true :=
  by decide +kernel


private theorem colored1 : checkPacking profile1.sizes profile1.entries = true :=
  colored1_0

private def reps2_0 : List (List Nat × List Nat) := [
  
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored2_0 : checkPacking [4, 3, 3, 3, 3, 3, 3] reps2_0 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile2 : OrbitData :=
  ⟨[4, 3, 3, 3, 3, 3, 3], reps2_0, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves2 : checkSteps profile2.sizes profile2.reps packTable profile2.steps = true :=
  by decide +kernel


private theorem colored2 : checkPacking profile2.sizes profile2.entries = true :=
  colored2_0

private def reps3_0 : List (List Nat × List Nat) := [
  ([3, 21, 38, 41, 26, 12, 48], [0x31a84b12a407ba9058317985095732487546321])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored3_0 : checkPacking [4, 3, 3, 3, 3, 3, 4] reps3_0 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile3 : OrbitData :=
  ⟨[4, 3, 3, 3, 3, 3, 4], reps3_0, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 1692432), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1749776), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 1627920), (0, 0), (0, 1620752), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1742608), (0, 0), (0, 1678096), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1693776), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1751120), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1628368), (0, 0), (0, 1620304), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1743056), (0, 0),
    (0, 1677648), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1690192),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1624784), (0, 0),
    (0, 1623888), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1753808), (0, 0), (0, 1688400), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 1718864), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1710800),
    (0, 0), (0, 1709904), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1725136), (0, 0), (0, 1717072), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves3 : checkSteps profile3.sizes profile3.reps packTable profile3.steps = true :=
  by decide +kernel


private theorem colored3 : checkPacking profile3.sizes profile3.entries = true :=
  colored3_0

private def reps4_0 : List (List Nat × List Nat) := [
  ([3, 21, 38, 41, 26, 12, 48], [0x91a37a142a3904758207315895710875324, 0x4218b047a9059381a587087532498754321, 0x730984a129407a970583187543298754132, 0xa1984217ba4058317985095723498754231, 0x32090437502a1753487012348657512869a, 0x27a142758023519408b12748353715469a, 0xb3184a21a40758907985095732487546321, 0x7b1234a12a4075970953197845087546321])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored4_0 : checkPacking [4, 3, 3, 3, 3, 3, 5] reps4_0 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile4 : OrbitData :=
  ⟨[4, 3, 3, 3, 3, 3, 5], reps4_0, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 1692432), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1749776), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 1627920), (0, 0), (0, 1620752), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1742608), (0, 0), (0, 1678096), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1693776), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1751120), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1628368), (0, 0), (0, 1620304), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1743056), (0, 0),
    (0, 1677648), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1690192),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1624784), (0, 0),
    (0, 1623888), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1753808), (0, 0), (0, 1688400), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 1718864), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1710800),
    (0, 0), (0, 1709904), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1725136), (0, 0), (0, 1717072), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves4 : checkSteps profile4.sizes profile4.reps packTable profile4.steps = true :=
  by decide +kernel


private theorem colored4 : checkPacking profile4.sizes profile4.entries = true :=
  colored4_0

private def reps5_0 : List (List Nat × List Nat) := [
  ([3, 21, 38, 41, 26, 12, 48], [0x8a314279007553191a035824204768b48713259]),
  ([19, 5, 38, 41, 10, 28, 48], [0x8a314279007523992a035814504b68748723159]),
  ([35, 5, 6, 9, 10, 60, 17, 18], [0x17098371920733512428078426503546759486a])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored5_0 : checkPacking [4, 4, 3, 3, 3, 3, 3] reps5_0 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile5 : OrbitData :=
  ⟨[4, 4, 3, 3, 3, 3, 3], reps5_0, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1717576), (0, 0), (0, 0),
    (0, 0), (0, 0), (1, 1692936), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1750280), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1660680), (0, 0), (1, 1653512), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1746696), (0, 0), (1, 1682184), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1718920),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (1, 1661128), (0, 0), (1, 1653064), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1747144), (0, 0),
    (1, 1681736), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (2, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1690248),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1657544), (0, 0),
    (1, 1656648), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754312), (0, 0), (1, 1688904), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (2, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (1, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1714888),
    (0, 0), (1, 1713992), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1725640), (0, 0), (1, 1717576), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves5 : checkSteps profile5.sizes profile5.reps packTable profile5.steps = true :=
  by decide +kernel


private theorem colored5 : checkPacking profile5.sizes profile5.entries = true :=
  colored5_0

private def reps6_0 : List (List Nat × List Nat) := [
  ([3, 21, 38, 41, 26, 12, 48], [0x31a84b12407a905831798505732487546321, 0xa03941843075a20891798515732487546230, 0x219408b20a91895775324a78543098743512, 0x1709421043580175439260254863581a3627, 0x7904210433171756582342348650285a1697, 0x19408b20a81597875324894573087463512, 0x7a0421052317174953826243865038b91657, 0x192a1407a20598795324978534087463512, 0x2093b12408a2075195478985743087463512]),
  ([19, 5, 38, 41, 10, 28, 48], [0x32a84b214075a90832985095731487546312, 0x32a8b1794305a91923758208751487546203, 0x718304071532249031a750283654182596a7, 0x7091820433574208591a6027564318342659, 0xa203b21490a7883295471985740387546312, 0x2394a0b985237820a4715895470387563142, 0x7a3127071395402851496280645338491657, 0x1739127043501372549803250846814a6927, 0x870217704098ba92a413552364a898213547]),
  ([35, 5, 6, 9, 10, 60, 17, 18], [0x701432205331274270615486038457981a75, 0x1073429b349187a906275812875034875314, 0x173429b3490875a90258162875304875134, 0x738197073252132804741265354067849a65, 0x1084329b43a9075917258162875034875413, 0x184329b4359072a91758062875403875134, 0x1094237ba2a9065918358702875142875134, 0x194238ba25a083791675804295712875034, 0xba432b0897198a907258162957034875134])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored6_0 : checkPacking [4, 4, 3, 3, 3, 3, 4] reps6_0 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile6 : OrbitData :=
  ⟨[4, 4, 3, 3, 3, 3, 4], reps6_0, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1717576), (0, 0), (0, 0),
    (0, 0), (0, 0), (1, 1692936), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1750280), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1660680), (0, 0), (1, 1653512), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1746696), (0, 0), (1, 1682184), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1718920),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (1, 1661128), (0, 0), (1, 1653064), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1747144), (0, 0),
    (1, 1681736), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (2, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1690248),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1657544), (0, 0),
    (1, 1656648), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754312), (0, 0), (1, 1688904), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (2, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (1, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1714888),
    (0, 0), (1, 1713992), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1725640), (0, 0), (1, 1717576), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves6 : checkSteps profile6.sizes profile6.reps packTable profile6.steps = true :=
  by decide +kernel


private theorem colored6 : checkPacking profile6.sizes profile6.entries = true :=
  colored6_0

private def reps7_0 : List (List Nat × List Nat) := [
  ([3, 21, 38, 41, 26, 12, 48], [0xb1a37814239045820731598571075324, 0x42180479057381a58707532498754321, 0x14794037a20915a58717532498754230, 0xa30984a1240797058317543298754132, 0x87139418430759208717543298754023, 0x12807420791575432a78504398741352, 0xa308a179430891798515732487546230, 0x9318407a905831798505732487546321, 0x93084175a20891798515732487546230, 0x93184a21407890798505732487546321, 0xb12408a20951b8547a78543098743512, 0x87293b12407a20951a78504398741352]),
  ([19, 5, 38, 41, 10, 28, 48], [0xb2a37924139047581032585720875314, 0x4218047a905382a87087531498754312, 0x14794037a15932758208571498754203, 0x7b284217a40832985095713498754132, 0xa397a419403932758028751498754023, 0x87203417438059715327845187546203, 0x218490a8793287541a87540398754312, 0x73284075a90832985095731487546312, 0x92384175a91923758208751487546203, 0x872134a2140759705327845087546312, 0x291b04a8793287520a87534098753142, 0x27108b21a40987532987534087546312]),
  ([35, 5, 6, 9, 10, 60, 17, 18], [0x78423b187a905275812975034875314, 0x178423b087a590278152975304875134, 0x98423b907a517278152975034875413, 0x108327a9432890798162857304875413, 0x198423b5072a91778052975403875134, 0x108327a9432891798062857403875314, 0x97432b90575183a8702975142875134, 0x10723487923a90675820875142875134, 0x10843278ba4579027581395702875134, 0x197432b7083a91575804295712875034, 0x10723478923a91675804287521875034, 0x10843287ba4579037581295712875034])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored7_0 : checkPacking [4, 4, 3, 3, 3, 3, 5] reps7_0 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile7 : OrbitData :=
  ⟨[4, 4, 3, 3, 3, 3, 5], reps7_0, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1717576), (0, 0), (0, 0),
    (0, 0), (0, 0), (1, 1692936), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1750280), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1660680), (0, 0), (1, 1653512), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1746696), (0, 0), (1, 1682184), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1718920),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (1, 1661128), (0, 0), (1, 1653064), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1747144), (0, 0),
    (1, 1681736), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (2, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1690248),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1657544), (0, 0),
    (1, 1656648), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754312), (0, 0), (1, 1688904), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (2, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (1, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1714888),
    (0, 0), (1, 1713992), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1725640), (0, 0), (1, 1717576), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves7 : checkSteps profile7.sizes profile7.reps packTable profile7.steps = true :=
  by decide +kernel


private theorem colored7 : checkPacking profile7.sizes profile7.entries = true :=
  colored7_0

private def reps8_0 : List (List Nat × List Nat) := [
  ([3, 5, 6, 9, 42, 28, 49, 18, 36], [0x21a029ba4108a97098512570348514374235]),
  ([3, 5, 38, 57, 10, 12, 18, 20], [0x718471020315860426439573275489b637a5, 0xba903430a189729889170582605713475234, 0x21403baa2789605980371547532487564312, 0x12403ba9177a905860537148325487564312, 0x2140a39b879a209760831547542387564132, 0x1240a399b10a879760754138325487564321, 0x30831890275106472074135256349a4b7586, 0x718a18702350164720349562563439b46785, 0x2103930b915a289870754607523487645312, 0x72834293051307541065a861735494a6728b]),
  ([3, 21, 38, 41, 26, 12, 48], [0x39b1208a20a197875324985743087463512, 0xb39ab240a751379109587408425387563241, 0x13aa9403a201779109487158425387562340, 0x2bba0991b108547674263a78435098735412, 0xa3120820915987654723985743087463512, 0x288440155100371679345026937429a73685, 0xa30a20187104598645263894735087635412, 0xbaa220199104587654263786435098735412, 0xba1209209104587654263978345087635412, 0x2baa20920159710854376987435087635412]),
  ([7, 9, 10, 60, 17, 18, 33, 34], [0xb9308a129a03591775462875424387645301, 0xb9308a129a03591775462875424387645301, 0x10213a7859a462795243a783015498745301, 0x12083a5977a42956243a783015498745301, 0x103aa21a9794627582439870315487564301, 0x1a203aa9679425872439873105487564301, 0xb0213975a9a4627582439873015487645301, 0x1034a21ba758929872439570631487564031, 0x14203b59a2a988762439587103487564310, 0x93021b375a9a46275829873015487645301])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored8_0 : checkPacking [4, 4, 4, 3, 3, 3, 3] reps8_0 = true := by decide +kernel

private def reps8_1 : List (List Nat × List Nat) := [
  ([7, 9, 42, 28, 49, 18, 36], [0xa31420abba78905981243957630487564132, 0x2a129b04a103867921543875360498743521, 0x71782430105253728164931769045942a678, 0x19a208a50791234438765875364098745312, 0xa129b0810a72134843765953764098743512, 0x2ba10590a81234793465875364087645312, 0x728710053416234531068028345719a28746, 0x21ba10590a81243874365957364098745312, 0x2a09ba110792043978345854736087645312, 0x728034015371862491705273054695216a38]),
  ([35, 21, 14, 9, 18, 56, 36], [0x2a4343217a0979058162958703487561342, 0x1940724531a369078215958730487563241, 0x10931723a179205408465958743187564320, 0x2a4219a07a07812948365958734087563412, 0x4082310735415721794560286543293168a7, 0x1aa0927b1a09821794835587634087563412, 0x9a1328b17a2090974835857643085763412, 0x718332155092876490631072634549a61278, 0x7981320564018a25a1437327094693247685, 0x234b1a90709712743865586734085763412])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored8_1 : checkPacking [4, 4, 4, 3, 3, 3, 3] reps8_1 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile8 : OrbitData :=
  ⟨[4, 4, 4, 3, 3, 3, 3], reps8_0 ++ reps8_1, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1693832), (0, 0), (0, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1751176), (0, 0),
    (0, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1718913),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1726081), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (2, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754753), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1754760), (0, 0), (0, 0),
    (0, 0), (0, 0), (4, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (4, 1754760), (3, 1754704), (0, 0), (0, 0), (0, 0),
    (0, 0), (4, 1693832), (0, 0), (4, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (4, 1751176), (0, 0), (4, 1718920), (3, 1754690),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1718801),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1693776), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1751120), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (2, 1693762), (0, 0), (5, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1751106), (0, 0),
    (5, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (1, 1725969), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1690192),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1690178), (0, 0),
    (5, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754690), (0, 0), (5, 1726088), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1754641), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (2, 1718864), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1718850),
    (0, 0), (5, 1751176), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726018), (0, 0), (5, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves8 : checkSteps profile8.sizes profile8.reps packTable profile8.steps = true :=
  by decide +kernel


private theorem colored8 : checkPacking profile8.sizes profile8.entries = true :=
  checkPacking_append (colored8_0) colored8_1

private def reps9_0 : List (List Nat × List Nat) := [
  ([3, 5, 6, 9, 42, 28, 49, 18, 36], [0x18aa29098890798152570347514374325, 0xa19298907410789251850347531474235, 0x29b94108a87097512753048514374235, 0x7a1420043302628517597341346558b97, 0x219ba4108897098512570347451374235, 0x2890988a1410779250547038514374235, 0x7123208497a1098508574128514374235, 0x2184027b94a0175830975128503474235, 0x2190a27a4351088970985125703475143]),
  ([3, 5, 38, 57, 10, 12, 18, 20], [0x213070153327874106254961345748275, 0x1903b28a9708750381547532498754312, 0x17340a834928779160958207513475324, 0x920307110474205731562843532584697, 0x273409834918757910582607531475234, 0x1703071309242051345624853715946a8, 0x184308943a91758270582607513475423, 0x21098940a879760583147542398754312, 0x283010753020815741362573442b986a7, 0x284308a43591708927581607541375234, 0x21098940a879760584137532498754321, 0xba430a189729889170582605713475234, 0x180307173a2190584275285343594687a, 0x21407839a815970754608325487564312, 0xb230a7197a10598357608325487564321, 0x28040371237741064825143563b97685a, 0x2140a739a825946095708315487564312, 0xb130a7295a83792057608315487564132])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored9_0 : checkPacking [4, 4, 4, 3, 3, 3, 4] reps9_0 = true := by decide +kernel

private def reps9_1 : List (List Nat × List Nat) := [
  ([3, 21, 38, 41, 26, 12, 48], [0x13a894120779053198505732487546321, 0x83941830775209198515732487546230, 0x31a842743089251375810875461075243, 0xa19089209185775324a78543098743512, 0xa290498531a7108957407425398753241, 0xa8493207518910a784157425398752340, 0x1a0391270878315987407452387546321, 0x31987903820714987157452387546230, 0x19072091b587675423a78543098743512, 0x10981240a197857324985743087546312, 0x1b3a94301779109548718425387562340, 0x1908a208197875324894573087463512, 0xa39a05791379109548708425387563241, 0x1b3a9a201779109487158425387562340, 0x70828430250516347910723454132687a, 0x293a1208720515478985743087463512, 0x29940251b710854376a78435098735412, 0x2a912072051548376985743087463512]),
  ([7, 9, 10, 60, 17, 18, 33, 34], [0x89128a03759147562875424398745301, 0x89128a03759147562875424398745301, 0x183027830591784752754624398745301, 0x183027830591784752754624398745301, 0x88307312591748762975424387564301, 0x88307312591748762975424387564301, 0x109aa967482957234a783015498754301, 0x189302931790675842857424387564301, 0x189302931790675842857424387564301, 0x109aa969482857234a783105498754301, 0x9a30a912798375812857424387564031, 0x9a30a912798375812857424387564031, 0x103b7ba58929862438957031498754031, 0x1032a4a28969862438957013498754301, 0x187402931589025873754624387564310, 0x187402931589025873754624387564310, 0x103b5ba27899862438957103498754310, 0x1072a7a28969862438957013498754310])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored9_1 : checkPacking [4, 4, 4, 3, 3, 3, 4] reps9_1 = true := by decide +kernel

private def reps9_2 : List (List Nat × List Nat) := [
  ([7, 9, 42, 28, 49, 18, 36], [0xb321a08a9475083707482154398754312, 0x319a92049857178320487154387546302, 0xa29a82790157105983857424398753401, 0x2a802a103977921534785360498734521, 0x18ba2a017920497543785643198743520, 0xa217098a0987582143957360498754312, 0x28b927a01910857443978534187463520, 0x980210872147934765785364098734512, 0x420abba78905981243895730487564132, 0x2a409a109868721534875360498743521, 0xa21094903867821543957360498754321, 0x18a20ba18720974543985743187546320, 0x321abba78905981243957630498754132, 0x28ba1a107920874553894573187463520, 0x3184209a1977582043875463087564132, 0xa28729401810735643875436098743521, 0x187201792035843765875436098745312, 0x2892a7011034854376875346098743512]),
  ([35, 21, 14, 9, 18, 56, 36], [0x1209a9834231593707078214587536124, 0x219a9842381780234709471587546032, 0x21971089253198735409754287546301, 0x209423189377078215985730487536241, 0x218239178024709475985743187546320, 0x4343219a0879058162895703498751342, 0x40824531a369078215895730498753241, 0x31823a179205408465895743198754320, 0x108394432177075216985703487536142, 0x2187103a2914805476895473187564320, 0x94217907821974835985734087536412, 0x18437423917502680895470387561342, 0x18140742531593680895473087563241, 0x192891a70280947835985473087563412, 0x19910742a180759483958743087563412, 0x1b031723a179208465958743187564320, 0xb140724a369078215958730487563241, 0xa24317a0979058162958703487561342])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored9_2 : checkPacking [4, 4, 4, 3, 3, 3, 4] reps9_2 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile9 : OrbitData :=
  ⟨[4, 4, 4, 3, 3, 3, 4], reps9_0 ++ reps9_1 ++ reps9_2, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1693832), (0, 0), (0, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1751176), (0, 0),
    (0, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1718913),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1726081), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (2, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754753), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1754760), (0, 0), (0, 0),
    (0, 0), (0, 0), (4, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (4, 1754760), (3, 1754704), (0, 0), (0, 0), (0, 0),
    (0, 0), (4, 1693832), (0, 0), (4, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (4, 1751176), (0, 0), (4, 1718920), (3, 1754690),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1718801),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1693776), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1751120), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (2, 1693762), (0, 0), (5, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1751106), (0, 0),
    (5, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (1, 1725969), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1690192),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1690178), (0, 0),
    (5, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754690), (0, 0), (5, 1726088), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1754641), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (2, 1718864), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1718850),
    (0, 0), (5, 1751176), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726018), (0, 0), (5, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves9 : checkSteps profile9.sizes profile9.reps packTable profile9.steps = true :=
  by decide +kernel


private theorem colored9 : checkPacking profile9.sizes profile9.entries = true :=
  checkPacking_append (checkPacking_append (colored9_0) colored9_1) colored9_2

private def reps10_0 : List (List Nat × List Nat) := [
  ([3, 5, 6, 9, 42, 28, 49, 18, 36], [0x78902810798215570347351474325, 0x17992801798205754037514374325, 0x27992898014107745037531474235, 0x208497a1098508574128514374235, 0x7b832078174a10792508514374235, 0xb1842878074a01792518503474235, 0x217b94a0175830975128503474235, 0x129a8250988907781525703475143, 0x218b027a438970985125703475143]),
  ([3, 5, 38, 57, 10, 12, 18, 20], [0x78403b287a7150975208513475324, 0x78403b187a7510972508531475234, 0x98403b517a8270972508513475423, 0x1890b87a750853147542398754312, 0x18307984308917582605731475423, 0x98403b8170a527971508541375234, 0x1890b87a750854137532498754321, 0x18307984308927581605741375324, 0x1703b91a580875407325498754312, 0x2108b710a58385707325498754321, 0x1703b92a584087507315498754312, 0x1208b583a72085707315498754132]),
  ([3, 21, 38, 41, 26, 12, 48], [0x89137174230457203158571075324, 0x42184770538185707532498754321, 0x14740378201585717532498754230, 0x24740382573185710985741075243, 0x87103427380572531874561075423, 0x2189087531a875407542398754321, 0x9890382071a487157542398754230, 0x73084174309198515732487546230, 0x93180779053198505732487546321, 0xa1208920518547a78543098743512, 0x12072051854376a78543098743512])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored10_0 : checkPacking [4, 4, 4, 3, 3, 3, 5] reps10_0 = true := by decide +kernel

private def reps10_1 : List (List Nat × List Nat) := [
  ([7, 9, 10, 60, 17, 18, 33, 34], [0x88305916a4872975424398754301, 0x88305916a4872975424398754301, 0x8831590654872875424398754301, 0x8831590654872875424398754301, 0x8390a83775812754624398754031, 0x8390a83775812754624398754031, 0x8238074215376754624398754301, 0x8238074215376754624398754301, 0x8391598028537754624398754310, 0x8391598028537754624398754310, 0x9298087215983857424398754310, 0x9298087215983857424398754310]),
  ([7, 9, 42, 28, 49, 18, 36], [0xa3217402438785109735087541243, 0x82190257109537875424398753401, 0x31778027490581847514387546302, 0x21a02910854735875364198743520, 0xa08a9475083707482154398754312, 0x721902a7105983857424398753401, 0x31949857178320487154387546302, 0x32187027481750853704398754312, 0xa2102910358735875436098734521, 0xa2170287109843895734098754312, 0x21021047943576875436098734512]),
  ([35, 21, 14, 9, 18, 56, 36], [0x72108439738253158730540875412, 0x21079253175834708745287546301, 0xa9834231593707078214598753124, 0xa9842381780234709471598754032, 0x71089253198735409754298754301, 0x91077893432814708745187546032, 0x108a2914704587984573187546320, 0x12077894342381873507087536124, 0x20842391973570958473087536241, 0x10838474329170958470387536142, 0x9a29170974583958473087536412])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored10_1 : checkPacking [4, 4, 4, 3, 3, 3, 5] reps10_1 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile10 : OrbitData :=
  ⟨[4, 4, 4, 3, 3, 3, 5], reps10_0 ++ reps10_1, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1693832), (0, 0), (0, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1751176), (0, 0),
    (0, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1718913),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1726081), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (2, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754753), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1754760), (0, 0), (0, 0),
    (0, 0), (0, 0), (4, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (4, 1754760), (3, 1754704), (0, 0), (0, 0), (0, 0),
    (0, 0), (4, 1693832), (0, 0), (4, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (4, 1751176), (0, 0), (4, 1718920), (3, 1754690),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1718801),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1693776), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1751120), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (2, 1693762), (0, 0), (5, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1751106), (0, 0),
    (5, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (1, 1725969), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1690192),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1690178), (0, 0),
    (5, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754690), (0, 0), (5, 1726088), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1754641), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (2, 1718864), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1718850),
    (0, 0), (5, 1751176), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726018), (0, 0), (5, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves10 : checkSteps profile10.sizes profile10.reps packTable profile10.steps = true :=
  by decide +kernel


private theorem colored10 : checkPacking profile10.sizes profile10.entries = true :=
  checkPacking_append (colored10_0) colored10_1

private def reps11_0 : List (List Nat × List Nat) := [
  ([3, 5, 6, 9, 42, 28, 49, 18, 36], [0x21a299a408a9708512570348514374235, 0x19b208ba0891298465573407543174352, 0xb129908108a2159764853407534174352, 0x428350076719212875739401563494a76, 0x728a34076491228105503761563459387, 0x21ab10ba0891298645573407453174352, 0x2a098b1107a2098645547308543174352, 0x321920a10a96548128576408543174352, 0x29402a810793051628476158534074352, 0x210a8b3710a9082155986425734075431]),
  ([3, 5, 14, 57, 18, 20, 34, 36], [0x9018a2397108526408476505743175432, 0x9018a2397108526408476505743175432, 0xaa2190a98097860517347435287563241, 0xaa2190a98097860517347435287563241, 0xa32198a58409817028746507435175342, 0x21aa09978098760751348435287563241, 0x21aa09978098760751348435287563241, 0x2a389159740a781029874507435156342, 0x71a902987059870816347543287563241, 0x71a902987059870816347543287563241, 0x19ba328a6408791029584607435175342, 0xa1280b8906a9870735145734287563421, 0x204b0a197058760751348435287562341, 0x204b0a197058760751348435287562341, 0xa0312987640a728019587407435156342, 0xa2180b8906a9870573147354287563421, 0x2a3209185a78917027846507435156342, 0x809a32910573605784607435285763241, 0x809a32910573605784607435285763241, 0xa3919280a791057584605734287653421, 0xb0132a705798017586407354285763421, 0x203443178079808762505173485763241, 0x203443178079808762505173485763241, 0xba317a207594069752608351487653421, 0xa31942805794067586207351485763421])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored11_0 : checkPacking [4, 4, 4, 4, 3, 3, 3] reps11_0 = true := by decide +kernel

private def reps11_1 : List (List Nat × List Nat) := [
  ([3, 5, 54, 41, 10, 12, 17, 24], [0x41058213146702535144372597b2680a, 0x37425012774160258396440581363a857, 0xa142421b089a398807157025361475324, 0x74a309720679159587144825387562430, 0x41b9aa93861820557147532487564203, 0x42b9aa93810586257314857641075243, 0x34b9017720a1759587144265387562430, 0xa41a39907581752076148325487564203, 0xa42a39907781058273154857641056243, 0xa109a7320648158576147542398745230, 0xa29219a0573897258314874651075423, 0x91a930772071655876148425387564230, 0xa109b53106a4819754617425387652430, 0x12291a90753887154617532487645203, 0x92a830771048159576414265385762430, 0x8425091361050782931435724274a6895, 0xab2a09938710597258314987451056243, 0x92a183701628059576147425387365240, 0x3298b27a0198371055472876451056243, 0x71a493701682055876147425387563240, 0xa9a927015381068547618425387635240, 0xa9a823807152067415953761487652430, 0x319b81a70298354717205561487645203, 0x81a293880752067415957631485762430, 0x98a917025372064615857361487645230])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored11_1 : checkPacking [4, 4, 4, 4, 3, 3, 3] reps11_1 = true := by decide +kernel

private def reps11_2 : List (List Nat × List Nat) := [
  ([3, 13, 38, 26, 49, 20, 40], [0xa120a0990587175423875360498743512, 0xb328aa091980419576407425387564231, 0x129a02850871419547607345287564231, 0x199804320a17019847157245387562340, 0x12b1a3952087019587417345287562340, 0x29ba23820793041985741874615074523, 0x1a9021015486774362a78354098745312, 0x2938a9041758618547607254398745321, 0x94320a181578609847517254387563420, 0x120a08014987675423875364098743512, 0x3210a9041578165487607524398743521, 0x201a43201a59709864515724387536420, 0x2a01a9104587675423a78345098735412, 0xa09018019754654263893754087645312, 0x129708019546735462893754087645312, 0xab309a041759618754608254387645321, 0xb7120901a486753462983754087564312, 0x2ab309a11798607586417254385763420, 0x92a019014587654263783654098745312, 0x2ab209a11759807864517254385763420, 0x32a1307a0598619574608254387645321, 0x2b820a017901a53746983754087645312, 0xba1423707901a54276983754087645312, 0x940175182170943876783645087653412, 0xa029401a7210538476983745087635412])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored11_2 : checkPacking [4, 4, 4, 4, 3, 3, 3] reps11_2 = true := by decide +kernel

private def reps11_3 : List (List Nat × List Nat) := [
  ([3, 21, 38, 41, 26, 12, 48], [0x109120890517875324985743087463512, 0xa39a24071938109587407425387563241, 0xa291a2750938109487057435287563241, 0xb1a909320178109487157425387562340, 0xa12199352078109587417435287562340, 0x219423820735710a57841984715056423, 0xb0a991108547674263a78435098735412, 0x1ba021108a94574362a78435098735412, 0x2149a3190a58618754607254398735421, 0xa43291b10a98059874517254387563420, 0x10a219083978615874607524387463521, 0x1a243201a98058476515724387564320, 0x1b0a8901b587675423a78435098735412, 0xba120910a784554362987435087563412, 0x1b243a910798057586417254385763420, 0x12aa08107984545362894735087635412, 0x3a90a3910758618547608254387635421, 0x9a2019104587654263786435098735412, 0x32a25147001875591604465237082396a, 0x1a2090104587654263978345087635412, 0xb3a240710759169574608254387635421, 0xb2a209015710a54376987435087635412, 0xb9312b70a810a79245987435087635412, 0x1495190a8201973456786345087365412, 0x8b1a0579201543876987435087635412])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored11_3 : checkPacking [4, 4, 4, 4, 3, 3, 3] reps11_3 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile11 : OrbitData :=
  ⟨[4, 4, 4, 4, 3, 3, 3], reps11_0 ++ reps11_1 ++ reps11_2 ++ reps11_3, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1726081), (0, 0), (0, 1725969), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754753), (0, 0),
    (0, 1754641), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1725640), (0, 0), (0, 1725528), (0, 0), (0, 0), (0, 0),
    (0, 0), (2, 1725633), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754312), (0, 0), (0, 1754200),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754305), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726088), (2, 1754760), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754753),
    (0, 0), (0, 0), (0, 0), (0, 0), (3, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1754760), (1, 1754305), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1725633), (0, 0), (0, 0), (0, 0), (2, 1725640), (0, 0), (0, 1725507), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (3, 1726081), (0, 0), (0, 1724625), (0, 0), (0, 0), (4, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754305), (0, 0), (0, 0), (0, 0), (2, 1754312), (0, 0),
    (0, 1754179), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1754753), (0, 0), (0, 1753297), (0, 0), (0, 0), (4, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726081), (2, 1754753), (1, 1754312), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1753297), (0, 0), (0, 0),
    (0, 0), (0, 0), (3, 1725136), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1753808), (1, 1753241), (0, 0), (0, 0), (0, 0),
    (0, 0), (3, 1725122), (0, 0), (3, 1724954), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1753794), (0, 0), (3, 1753626), (1, 1753227),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754641),
    (0, 0), (0, 0), (0, 0), (0, 0), (3, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1754704), (1, 1754137), (0, 0),
    (0, 0), (0, 0), (0, 0), (3, 1726018), (0, 0), (3, 1724506), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1754690), (0, 0),
    (3, 1753178), (1, 1754123), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (2, 1725528), (0, 0), (0, 1725465), (0, 0), (0, 0), (0, 1725451), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1725969),
    (0, 0), (0, 1724569), (0, 0), (0, 0), (4, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1725962), (0, 0),
    (3, 1724618), (0, 0), (0, 1724555), (0, 0), (0, 0), (4, 1753808), (0, 0), (3, 1724625), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (2, 1754200), (0, 0), (0, 1754137), (0, 0), (0, 0), (0, 1754123), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (3, 1754641), (0, 0), (0, 1753241), (0, 0), (0, 0), (4, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1754634),
    (0, 0), (3, 1753290), (0, 0), (0, 1753227), (0, 0), (0, 0), (4, 1725136), (0, 0), (3, 1753297), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1725969), (2, 1754641),
    (1, 1754200), (1, 1754179), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves11 : checkSteps profile11.sizes profile11.reps packTable profile11.steps = true :=
  by decide +kernel


private theorem colored11 : checkPacking profile11.sizes profile11.entries = true :=
  checkPacking_append (checkPacking_append (checkPacking_append (colored11_0) colored11_1) colored11_2) colored11_3

private def reps12_0 : List (List Nat × List Nat) := [
  ([3, 5, 6, 9, 42, 28, 49, 18, 36], [0x18a299898078152570347514374325, 0x219989074078251850347531474235, 0x980210982185746573407354174352, 0x29a940898707512753048514374235, 0x189201982048765754307543174352, 0x289298011058764745307534174352, 0x172308497109850574128514374235, 0x920a10a96548129857408543174352, 0x7a3287011059268576408543174352, 0x218427a94019583075128503474235, 0xa94927081052168547618534074352, 0xb2a810793051628476158534074352, 0x219a29743508897085125703475143, 0x19a2708a9082157584625734075431, 0x18043702768215291748536404563a]),
  ([3, 5, 14, 57, 18, 20, 34, 36], [0x8a2398109872508476507543175432, 0x8a2398109872508476507543175432, 0x881390719827508476507543175432, 0x881390719827508476507543175432, 0x898190238726408574607543175432, 0x898190238726408574607543175432, 0x209987085760781347534298753241, 0x209987085760781347534298753241, 0x219986408971029857407435175342, 0x809130828716408576407543175432, 0x809130828716408576407543175432, 0x204187085760751347435298752341, 0x204187085760751347435298752341, 0x129986408972019857407435175342, 0x218701583709574608435287563241, 0x218701583709574608435287563241, 0x201907391609587408435287562341, 0x201907391609587408435287562341, 0x243179079809872505173487563241, 0x243179079809872505173487563241, 0x214370497809587205163487563241, 0x214370497809587205163487563241])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored12_0 : checkPacking [4, 4, 4, 4, 3, 3, 4] reps12_0 = true := by decide +kernel

private def reps12_1 : List (List Nat × List Nat) := [
  ([3, 5, 54, 41, 10, 12, 17, 24], [0x312710722395054174083415645867, 0x918b93a71280587147532498754203, 0x928b931805a7287314987541075243, 0x942197849783506187028351475324, 0x712071718425013563842523954607, 0x872021154042575368318745024786, 0x7a4198249087570175205361475324, 0x21072719324513756385416084967, 0x3908a2041658576147425398754230, 0x21783a89058273154857461075423, 0x812071729310584753852420946873, 0x3908a1074159857414265387562430, 0x41a73998057154618325487564203, 0xa421b089a398807157025361475324, 0x8a2b701a9317058542987451075243, 0x84370162705a957144825387536240, 0x42a18998371055462857641075243, 0x820813571069754617425387365240, 0x8a1b072a9385412705751498745203, 0x923808752064915985371487562430, 0x417a2998354618205571487564203, 0x810723752067415853761498745230])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored12_1 : checkPacking [4, 4, 4, 4, 3, 3, 4] reps12_1 = true := by decide +kernel

private def reps12_2 : List (List Nat × List Nat) := [
  ([3, 13, 38, 26, 49, 20, 40], [0x193218908708570417542398754321, 0x219098043720857117524398753204, 0x128987430529813041874561074253, 0x329809283520578141985714075432, 0x132850187419547607435298754231, 0x1938092a8019576417435298752340, 0x289382873041975641984715074523, 0x132109407519487607542398754321, 0x180970432017846157524398753240, 0x28a092832041895714874615075423, 0x238081957168457607524398743521, 0x94320195870a846517524398753420, 0x90890857157423875360498743512, 0x8aa091980418957407425387564231, 0xa02850871417954607345287564231, 0x12a193087019587417345287562340, 0x139820a17019847157245387562340, 0x2180820490a5371875360498743512, 0x193021701954276a78354098745312, 0x190820401543876875364098743512, 0x940197210b43876a78345098735412])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored12_2 : checkPacking [4, 4, 4, 4, 3, 3, 4] reps12_2 = true := by decide +kernel

private def reps12_3 : List (List Nat × List Nat) := [
  ([3, 21, 38, 41, 26, 12, 48], [0x139814207805317507532487546321, 0xa08918037820517517532487546230, 0x931827430821835710875461075243, 0x921814237520835710875460175342, 0x190890918775324a78543098743512, 0x290485311808957407425398753241, 0x14280731190a784057435298753241, 0x80432751810a784157425398752340, 0x71390828a108957417435298752340, 0x29388273a510895741987415075423, 0xa09142372053a75841948715054623, 0x21809385761a854607524398743521, 0x84320189705a846517524398754320, 0xa12193078109587417435287562340, 0x1a2750938109487057435287563241, 0xa13920178109487157425387562340, 0x1a3924078109587407425387563241, 0x102312089051478985743087463512, 0x904291170854376a78435098735412, 0x1ba091180897245a78435098735412, 0x140587201b43876a78435098735412])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored12_3 : checkPacking [4, 4, 4, 4, 3, 3, 4] reps12_3 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile12 : OrbitData :=
  ⟨[4, 4, 4, 4, 3, 3, 4], reps12_0 ++ reps12_1 ++ reps12_2 ++ reps12_3, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1726081), (0, 0), (0, 1725969), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754753), (0, 0),
    (0, 1754641), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1725640), (0, 0), (0, 1725528), (0, 0), (0, 0), (0, 0),
    (0, 0), (2, 1725633), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754312), (0, 0), (0, 1754200),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754305), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726088), (2, 1754760), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754753),
    (0, 0), (0, 0), (0, 0), (0, 0), (3, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1754760), (1, 1754305), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1725633), (0, 0), (0, 0), (0, 0), (2, 1725640), (0, 0), (0, 1725507), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (3, 1726081), (0, 0), (0, 1724625), (0, 0), (0, 0), (4, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754305), (0, 0), (0, 0), (0, 0), (2, 1754312), (0, 0),
    (0, 1754179), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1754753), (0, 0), (0, 1753297), (0, 0), (0, 0), (4, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726081), (2, 1754753), (1, 1754312), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1753297), (0, 0), (0, 0),
    (0, 0), (0, 0), (3, 1725136), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1753808), (1, 1753241), (0, 0), (0, 0), (0, 0),
    (0, 0), (3, 1725122), (0, 0), (3, 1724954), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1753794), (0, 0), (3, 1753626), (1, 1753227),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754641),
    (0, 0), (0, 0), (0, 0), (0, 0), (3, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1754704), (1, 1754137), (0, 0),
    (0, 0), (0, 0), (0, 0), (3, 1726018), (0, 0), (3, 1724506), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1754690), (0, 0),
    (3, 1753178), (1, 1754123), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (2, 1725528), (0, 0), (0, 1725465), (0, 0), (0, 0), (0, 1725451), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1725969),
    (0, 0), (0, 1724569), (0, 0), (0, 0), (4, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1725962), (0, 0),
    (3, 1724618), (0, 0), (0, 1724555), (0, 0), (0, 0), (4, 1753808), (0, 0), (3, 1724625), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (2, 1754200), (0, 0), (0, 1754137), (0, 0), (0, 0), (0, 1754123), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (3, 1754641), (0, 0), (0, 1753241), (0, 0), (0, 0), (4, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1754634),
    (0, 0), (3, 1753290), (0, 0), (0, 1753227), (0, 0), (0, 0), (4, 1725136), (0, 0), (3, 1753297), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1725969), (2, 1754641),
    (1, 1754200), (1, 1754179), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves12 : checkSteps profile12.sizes profile12.reps packTable profile12.steps = true :=
  by decide +kernel


private theorem colored12 : checkPacking profile12.sizes profile12.entries = true :=
  checkPacking_append (checkPacking_append (checkPacking_append (colored12_0) colored12_1) colored12_2) colored12_3

private def reps13_0 : List (List Nat × List Nat) := [
  ([3, 5, 6, 9, 42, 28, 49, 18, 36], [0x1a09a9488709512570348514374235, 0x9028908a1279465573408543147352, 0x1a2998039868125573047543174352, 0x219907098768215853047534174352, 0x170890982145867536407345174532, 0x24a0a9098767125753048543174352, 0x273106241508192356744173559476, 0xa09a81072098645547308543174352, 0xa29970821048657453607435174532, 0x293180812095867543607345174532, 0x31a20a096548129576408543174352, 0x139248150697360471258543174352, 0xb10a0a928457218746508435174532, 0x31a930720879218476508435174532, 0x9082a8073051629476158534074352, 0x194241053809536776218530474352, 0x142930796075128547618354074532, 0x2a1903879051628476518354074532, 0x10aa83709082159586425734075431, 0x21aa84709208596381525730475431, 0xa28130a79075218547628354074531, 0xb291037a6096218574628354074531])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored13_0 : checkPacking [4, 4, 4, 4, 4, 3, 3] reps13_0 = true := by decide +kernel

private def reps13_1 : List (List Nat × List Nat) := [
  ([3, 5, 22, 57, 10, 12, 34, 36], [0x18a24058376910582605731475324, 0x18a24058376910582605731475324, 0xa20a96905870583147352498745312, 0xa20a96905870583147352498745312, 0xa23a96980180529874507354175342, 0xa23a96980180529874507354175342, 0x4208a1789837160585207351475324, 0x910a97805560738147532498745312, 0x910a97805560738147532498745312, 0x913897a08175029874507354156342, 0x913897a08175029874507354156342, 0xa403a9819873710557203751456324, 0x39b0237816a5029764508354175432, 0x39b0237816a5029764508354175432, 0x129890685760731547435298745321, 0x129890685760731547435298745321, 0x932918987156028475607354174532, 0x301a93978285019874507435156342, 0x301a93978285019874507435156342, 0x2798106a9750573144835287563241, 0x2798106a9750573144835287563241, 0x93a218987256018475607435175342, 0x8402a7189837160557207351456324, 0x9b2308716a0595407532487645312, 0x9b2308716a0595407532487645312, 0x1287901a4057954608365287653421, 0x1287901a4057954608365287653421, 0x90a218987170547605632487465312, 0x10239587a019764507435285763241, 0x10239587a019764507435285763241, 0x13a80978294055707531487645312, 0x13a80978294055707531487645312, 0xa92717054067952608315487653421, 0xa92717054067952608315487653421, 0x90a128987247057605631487465312, 0x13b05287a069572607315487645321, 0x13b05287a069572607315487645321])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored13_1 : checkPacking [4, 4, 4, 4, 4, 3, 3] reps13_1 = true := by decide +kernel

private def reps13_2 : List (List Nat × List Nat) := [
  ([3, 5, 46, 9, 49, 18, 20, 24], [0x9108a5320971648157452387465023, 0x9208310a5976248513874650174253, 0x13102b0a5975124876508463174532, 0x183a12079908870457125461375423, 0x10209817a987679514853287465203, 0x21009762a987689531784651047523, 0x93a127089758124867505463175432, 0x1020b57a7169876514852387465230, 0x21007982a578695731847651047523, 0x233128079578245713847650175423, 0x1010a9775819876514526384765230, 0x11007981a758695714753284765203, 0x133218079758154715462387645023, 0xb10a79230581647155462398745023, 0xb20a13059786245713784650174253, 0x328018059958128476504763174532, 0x3a1013209587676514753287462503, 0x37231002a587697531874615046523, 0x128938011707524876504763174532, 0x32a98091654876517524387465230, 0x291302205798657631847615074523, 0x31a98097154876517264384765230, 0x1a2301109578657614653287642503, 0x2a1012039764876517425387465320, 0x3b123003a762945716846751046523, 0x28a827011309535762847650174253, 0xb3a12978604876517254387563420, 0x391203307862458716847651074523, 0x1ba21975804876517254387653420, 0x7a2381105869587614625387645320, 0x27201320a764815974653184765230, 0x3a1203309716754862475184765203, 0x189180727532304716461587645023, 0x35021549102716810763458237a649, 0x991273304816548762765187645203, 0x25071540812316717603458327a649, 0x991372205864615548763187645230])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored13_2 : checkPacking [4, 4, 4, 4, 4, 3, 3] reps13_2 = true := by decide +kernel

private def reps13_3 : List (List Nat × List Nat) := [
  ([3, 21, 38, 41, 26, 12, 48], [0xa921a0015875324985743087463512, 0x89b2a0131709587407425387563241, 0x98b12a031709847057435287563241, 0x910420013587165707523487463521, 0x182703250171473603264557409368, 0x89b10302a109587417435287562340, 0x31143021587608717523487564320, 0xa98203237510a75841984715056423, 0x291208213857637501984715056243, 0x321143023a78265701985741056342, 0xa901a9108675324a78435098745312, 0x20185387a018754607265398735241, 0x12039576801a784507435298735241, 0x4215873a109874517265387563240, 0x13025876a109874517435287563240, 0xa9239823a510875416987451075423, 0x101203578619574607524387463521, 0x11b32a78059476517524387564320, 0x901a72378320758416987451046523, 0x237a6089651a846507524398745321, 0x327816a57608476517524398745320, 0x21359768109784514635285763240, 0x10010a984575362894735087635412, 0x903180958618547607254387635421, 0x120379568017984504735287635241, 0x921109587654263786435098735412, 0x3120917a8059764517254385763420, 0x92185378109764514265385763240, 0x192053878019574604265387635241, 0x922701170a54376987435087635412, 0xa32100180a97245987435087635412, 0x13aa0179210486987435087645312, 0x19217170943765784365087653412, 0xb0a517180a97452784365087653412, 0x817a7201543876987435087635412, 0x9718a2710938756784365087653412])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored13_3 : checkPacking [4, 4, 4, 4, 4, 3, 3] reps13_3 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile13 : OrbitData :=
  ⟨[4, 4, 4, 4, 4, 3, 3], reps13_0 ++ reps13_1 ++ reps13_2 ++ reps13_3, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1754690), (0, 0), (0, 1751106), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1751176), (0, 0),
    (0, 1751120), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1743056),
    (0, 1743000), (1, 1751176), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1753808), (0, 0), (0, 1753752), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754312), (0, 0), (0, 1754200),
    (0, 0), (0, 0), (0, 1747144), (0, 1747032), (2, 1750273), (0, 0), (2, 1754760), (1, 1747137), (0, 0), (1, 1754305), (2, 1751176), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1743042), (0, 1742979), (1, 1751169),
    (0, 0), (0, 0), (0, 0), (0, 0), (3, 1750280), (0, 0), (0, 1742594), (0, 1742083), (0, 0), (3, 1751176), (1, 1750273), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1753794), (0, 0), (0, 0), (0, 0), (1, 1754753), (0, 0), (0, 1753731), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (3, 1746696), (0, 0), (0, 1749762), (0, 0), (0, 1745667), (3, 1754760), (1, 1746689), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1750280), (0, 0), (0, 0), (0, 1746696), (2, 1750280), (0, 0),
    (0, 1754179), (0, 1747011), (0, 0), (0, 1742608), (0, 1742104), (0, 0), (3, 1747144), (0, 0), (0, 1749776), (0, 1745688), (0, 0), (3, 1754312),
    (0, 0), (0, 0), (2, 1754753), (1, 1747144), (1, 1746696), (0, 0), (1, 1754312), (2, 1751169), (1, 1750280), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1741082), (0, 1741075), (1, 1749265), (0, 0), (0, 0),
    (0, 0), (0, 0), (3, 1749664), (0, 0), (0, 1737498), (0, 1740963), (0, 0), (3, 1749776), (1, 1749153), (0, 0), (0, 0), (0, 0),
    (0, 0), (3, 1749636), (0, 0), (3, 1742468), (0, 0), (0, 1737491), (0, 1737379), (0, 0), (3, 1742608), (0, 0), (3, 1742496), (1, 1749132),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1742874), (0, 1742867), (1, 1751057),
    (0, 0), (0, 0), (0, 0), (0, 0), (3, 1750112), (0, 0), (0, 1738842), (0, 1741859), (0, 0), (3, 1751120), (1, 1750049), (0, 0),
    (0, 0), (0, 0), (0, 0), (3, 1750084), (0, 0), (3, 1742020), (0, 0), (0, 1738835), (0, 1737827), (0, 0), (3, 1743056), (0, 0),
    (3, 1742048), (1, 1750028), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (1, 1754641), (0, 0), (0, 1753626), (0, 0), (0, 0), (0, 1753619), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1746528),
    (0, 0), (0, 1753178), (0, 0), (0, 1745443), (3, 1754704), (1, 1746465), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1746500), (0, 0),
    (3, 1745604), (0, 0), (0, 1753171), (0, 0), (0, 1744995), (3, 1753808), (0, 0), (3, 1745632), (1, 1746444), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (2, 1750112), (0, 0), (0, 1750112), (0, 1746528), (0, 0), (0, 1754123), (0, 1746955), (0, 0), (0, 1742496), (0, 1742048), (0, 0),
    (3, 1747032), (0, 0), (0, 1749664), (0, 1745632), (0, 0), (3, 1754200), (0, 0), (0, 0), (0, 1738891), (0, 1737995), (0, 0), (3, 1743000),
    (0, 0), (3, 1742104), (0, 0), (0, 1753227), (0, 1745163), (0, 0), (3, 1753752), (0, 0), (3, 1745688), (0, 0), (0, 0), (2, 1753297),
    (1, 1745688), (1, 1745632), (1, 1745604), (0, 0), (2, 1754641), (1, 1747032), (1, 1746528), (1, 1746500), (0, 0), (0, 0), (1, 1754200), (2, 1751057),
    (1, 1750112), (1, 1750084), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves13 : checkSteps profile13.sizes profile13.reps packTable profile13.steps = true :=
  by decide +kernel


private theorem colored13 : checkPacking profile13.sizes profile13.entries = true :=
  checkPacking_append (checkPacking_append (checkPacking_append (colored13_0) colored13_1) colored13_2) colored13_3

private def reps14_0 : List (List Nat × List Nat) := [
  ([3, 5, 62, 9, 17, 33], [0xb2a13219ba0874915a78465175243987654230, 0xa12321b9038974751a48756175423987465230, 0xa312ba0213a965481895476175423987645230, 0xa13231b9028791a48657456175432987465203, 0xa312ba0312a491598476856175432987645203, 0x4738a9285103a125147173654268798203564, 0xa32321b901a782459867845319874561074523, 0xa321b90321a782549876854319874651075423, 0x12403925715083271468937a74a6831942675, 0xa3b1b90a3218a9275482198746507435175432, 0x87a27511b24531687a9314023976498032675, 0x2ba218930a977581a48756154623987465230, 0x3aa3189207891a49857576154632987465203, 0x2332189107892459867456319847561074523, 0x772328112a4091854931657a49b8389254670, 0x12321ba308974981895476154623987645230, 0x132319a2048915a9487576154632987645203, 0x323219a107892549687546319854761074523, 0x221b7a3a96704815894756175243987465230, 0x3729a811b40251788741356a2679789243560, 0xba2a332187910954876875154632987645203, 0xa1a2332178920459876547319784651074523, 0x72b37811429b14560a31567439287a9230584, 0x14b9317821a78605798465157243985763420, 0xba29372187910586a84765154623987645320, 0x81a2332187930456295478619847561074523, 0x838239012174ba672146573941850072954836, 0x7234932241128905517603786154854a6b739, 0x1402823153926147859a74b638154a3750269, 0x4737a58119230912885416273b69792435608]),
  ([3, 21, 38, 41, 26, 12, 48], [0x8a314279007553191a0358242b974684871325])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored14_0 : checkPacking [5, 3, 3, 3, 3, 3, 3] reps14_0 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile14 : OrbitData :=
  ⟨[5, 3, 3, 3, 3, 3, 3], reps14_0, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (1, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (1, 1692432), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1749776), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1627920), (0, 0), (1, 1620752), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1742608), (0, 0), (1, 1678096), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1693776), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1751120), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (1, 1628368), (0, 0), (1, 1620304), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1743056), (0, 0),
    (1, 1677648), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1690192),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1624784), (0, 0),
    (1, 1623888), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1753808), (0, 0), (1, 1688400), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (1, 1718864), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1710800),
    (0, 0), (1, 1709904), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1725136), (0, 0), (1, 1717072), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves14 : checkSteps profile14.sizes profile14.reps packTable profile14.steps = true :=
  by decide +kernel


private theorem colored14 : checkPacking profile14.sizes profile14.entries = true :=
  colored14_0

private def reps15_0 : List (List Nat × List Nat) := [
  ([3, 5, 62, 9, 17, 33], [0x1282138754a71985476175423a98745230, 0x1383129a51489576874175432a98745203, 0x1a93812ba9834715874175432a98745023, 0x21399a7881238514574175432a98740523, 0x1383219a5248957687431a987451075423, 0x1a93821ba983472587431a987450175423, 0x21399a788213852457431a987405175423, 0x372215330a71748120528469134574756a, 0x31299a78831257421a9874058534175432, 0x41299a7858312a98730742158534175432, 0xab90213a965781984576175423a98745230, 0xab90312a791954876856175432a98745203, 0x9ba0a312b89374815456175432a98745023, 0xab90321a892495876547319874651075423, 0x9ba0a321a98379825547319874650175423, 0x9b90a231a98274582198476507435175432, 0xa21b9038974781984576175423a98745230, 0xa31b9028791954867456175432a98745203, 0xa9a18290a89374815476175432987564023, 0xa32b901a892495867847319875461074523, 0xa9218190a89374825574319857460175423, 0xa9318190a89275482198574607435175432, 0x918138a0674715985476175243a98745230, 0x992231b8701945876485175432a98745203, 0x923182a0831a98475576175432987564203, 0x8933219870245987684531a987451074523, 0x93218190832a48675574319857461075423, 0x91b38ba083127a982198746507435175432, 0x91318a21ba8075897465175243987563420, 0x9a2321b8701456948765175423a98745320, 0x9321ba30721587897465175423987564320, 0x992321897034582a8457619874561074523, 0x932181907235482a8546719874651075423, 0x91b2b8a08213a7983174259874650175423, 0xa2319b128a50767514a9784351987654230, 0x913321a7802486745189746531987465230, 0x9312ba30712587754189754631987645230, 0x912231b97038451a7486527461987465203, 0x93128a207137481a9854725461987645203, 0xa412798027138a793248155461987645023])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored15_0 : checkPacking [5, 3, 3, 3, 3, 3, 4] reps15_0 = true := by decide +kernel

private def reps15_1 : List (List Nat × List Nat) := [
  ([3, 21, 38, 41, 26, 12, 48], [0x31a8b1284075a9083179850573247546321, 0x31a8b1284075a9083179850573247546321, 0x189048907513a8709432573216548754321, 0xa089128b07a709139542378312458754132, 0xb9a21984038197804273575321648754231, 0x792307075531410825436183642582a1967, 0x70324107535741085329631846254829167, 0x7b32810745074109325a614283658391627, 0x7b23218407a903818975083216547546321])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored15_1 : checkPacking [5, 3, 3, 3, 3, 3, 4] reps15_1 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile15 : OrbitData :=
  ⟨[5, 3, 3, 3, 3, 3, 4], reps15_0 ++ reps15_1, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (1, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (1, 1692432), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1749776), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1627920), (0, 0), (1, 1620752), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1742608), (0, 0), (1, 1678096), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1693776), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1751120), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (1, 1628368), (0, 0), (1, 1620304), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1743056), (0, 0),
    (1, 1677648), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1690192),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1624784), (0, 0),
    (1, 1623888), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1753808), (0, 0), (1, 1688400), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (1, 1718864), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1710800),
    (0, 0), (1, 1709904), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1725136), (0, 0), (1, 1717072), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves15 : checkSteps profile15.sizes profile15.reps packTable profile15.steps = true :=
  by decide +kernel


private theorem colored15 : checkPacking profile15.sizes profile15.entries = true :=
  checkPacking_append (colored15_0) colored15_1

private def reps16_0 : List (List Nat × List Nat) := [
  ([3, 5, 62, 9, 17, 33], [0x8129721839814475175432a98704523, 0x812972183982447531a987045175423, 0x81397318248521a9870458734175432, 0x8194738152a98703472158734175432, 0x821347a987081523852145734175432, 0xb9877123a514845175432a98740523, 0xba987213572484531a984705175423, 0xba98731254721a9847058534175432, 0xba9853712a98370742158534175432, 0x912ba9734815874175432a98754023, 0x921ba973482587431a987540175423, 0x731b987294521a9875408435175432, 0x247179a28a98730742158534175432, 0x3129314a8765874175432a98754203, 0x3219324a876587431a987541075423, 0x7389321b98721a9874508435175432, 0x237197a287321a9874058534175432, 0x2138214a7987465175423a98754320, 0x23182347529874561a987451075423, 0x23837219a87318425a987450175423, 0x32719a73872318524a987405175423, 0x123812475754198754631a98745230, 0x132b13874198745627541a98745203, 0x1383712b8973284157541a98745023, 0xb1329a738713285147541a98740523]),
  ([3, 21, 38, 41, 26, 12, 48], [0x2188047790538195870753248754321, 0x2188047790538195870753248754321, 0xa3098a1284075970831754328754132, 0xa3098a1284075970831754328754132, 0x2849078701359542378312458754132, 0xa1982178a4083179850572348754231, 0xa1982178a4083179850572348754231, 0x81a74125a9083179850573248754321, 0x81a74125a9083179850573248754321, 0x1820489078139857073216548754321, 0xa3098142a0797051378312458754132])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored16_0 : checkPacking [5, 3, 3, 3, 3, 3, 5] reps16_0 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile16 : OrbitData :=
  ⟨[5, 3, 3, 3, 3, 3, 5], reps16_0, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (1, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (1, 1692432), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1749776), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1627920), (0, 0), (1, 1620752), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1742608), (0, 0), (1, 1678096), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1693776), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1751120), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (1, 1628368), (0, 0), (1, 1620304), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1743056), (0, 0),
    (1, 1677648), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1690192),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1624784), (0, 0),
    (1, 1623888), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1753808), (0, 0), (1, 1688400), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (1, 1718864), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1710800),
    (0, 0), (1, 1709904), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1725136), (0, 0), (1, 1717072), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves16 : checkSteps profile16.sizes profile16.reps packTable profile16.steps = true :=
  by decide +kernel


private theorem colored16 : checkPacking profile16.sizes profile16.entries = true :=
  colored16_0

private def reps17_0 : List (List Nat × List Nat) := [
  ([3, 5, 62, 9, 17, 33], [0x19184ab51a9576173248706254398745230, 0x19184a1b9576a5172348706352498745203, 0xa3218b957416a5172438706325498745023, 0x12aba9186a1475154328706325498740523, 0x39231a2b9087a1459874651724387654230, 0x29312ba03a8749519847561742387465230, 0x123b90123a7675419854761542387645230, 0xb3312ba02a8514986579461743287465203, 0x132b90132a5719854767461543287645203, 0x1b2ba09132a983787157461543287645023, 0x39231a2b9087a1459874651724387654230, 0x29312ba03a8749519847561742387465230, 0x123b90123a7675419854761542387645230, 0xb3312ba02a8514986579461743287465203, 0x132b90132a5719854767461543287645203, 0x1b2ba09132a983787157461543287645023, 0x7a12165811309742436307862452890356a, 0x3918b418a5769615324a780352498745203, 0xb32188a579169615423a780325498745023, 0xba93127ba80794159874651524387654230, 0x2ab21ba3089795819847561462387465230, 0x3ab31a92085914a98574761463287465203, 0xba93127ba80794159874651524387654230, 0x2ab21ba3089795819847561462387465230, 0x3ab31a92085914a98574761463287465203, 0x1796124a13187052b54027834568302a679, 0x1786152219a031443570278346583029657, 0x21ab3a98781696154239873025487564023, 0x30861524128734167391540235682496a5b, 0x27312a93089754819854761462387645230, 0x83312a8205791a954874761463287645203, 0x30861524128734167391540235682496a5b, 0x27312a93089754819854761462387645230, 0x83312a8205791a954874761463287645203, 0x314987716a5876132548756204398745230, 0x123017879612154346542875306840269a3, 0x2138a71a987576153249587032487564203, 0xa12ba93a867047159847561724387465230, 0x13b9823a980774159854761524387645230, 0xb82a3321987109548764751463287645203, 0xa12ba93a867047159847561724387465230, 0x13b9823a980774159854761524387645230, 0xb82a3321987109548764751463287645203, 0x3171ba487a9765132549874520387563420, 0x72510784231a756746802896354a8423970, 0x21ab3a15779865138249587024387564320, 0x423017848614297579613503264837592ab, 0x14b8397721a786059784651524385763420, 0xb9293721a87104869847651462387645320, 0x423017848614297579613503264837592ab, 0x14b8397721a786059784651524385763420, 0xb9293721a87104869847651462387645320, 0x2218ba498715a9847519576204387654230, 0xb31ba3247951a9475617862054387465230, 0x870271321146753196430942658982a5730, 0x7351078746218a7543603962547a8329b05, 0x13ba312741a954765619870352487645203, 0x13ba7a12795834165619870325487645023])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored17_0 : checkPacking [5, 4, 3, 3, 3, 3, 3] reps17_0 = true := by decide +kernel

private def reps17_1 : List (List Nat × List Nat) := [
  ([3, 21, 38, 41, 26, 12, 48], [0x7292843005851048172363176425493a867, 0x13912408720a15978532498574307463512, 0x13912408720a15978532498574307463512, 0x2a09a013b98a32598745075162438743512, 0xb3aa2099018543298704575164238741352, 0xa198031a78432598745057216437546312, 0x7889021541034252506372317564973468a, 0x912b031a87432597645078512438743512, 0x3a2109a0978432595874085162437463512, 0xa231209a031957898745085162437463512]),
  ([19, 5, 38, 41, 10, 28, 48], [0xb9a21908a70238709413583216547546312, 0x239b18405a7237920841595874037563142, 0x239b18405a7237920841595874037563142, 0x2409a832b90a13595760478145238753142, 0xba240932907183558706475164238751342, 0x20918b0a723591385760487214537546312, 0x798a012342037152508641427563953478a, 0x2b1ab9a2970316558760478415238753142, 0x17984300152425034a82613245679b36785, 0x298440015a03814723965176352493867ba]),
  ([35, 5, 6, 9, 10, 60, 17, 18], [0xa923098132b076a15298054751348741523, 0x1ba23432708919859072816285703475134, 0x823a493289076815287054571347546123, 0xa923a320795908187278504516347461523, 0x423a089a329086157287054516348741523, 0xa23ab9a068923182587054571437546123, 0x9a284397028132807684705516347461523, 0x9329b8a06a932870581542713547546132, 0xba328a97083132590465162870547461523, 0xb93a089a329086157287054516347461523])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored17_1 : checkPacking [5, 4, 3, 3, 3, 3, 3] reps17_1 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile17 : OrbitData :=
  ⟨[5, 4, 3, 3, 3, 3, 3], reps17_0 ++ reps17_1, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (1, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1717576), (0, 0), (0, 0),
    (0, 0), (0, 0), (2, 1692936), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1750280), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (2, 1660680), (0, 0), (2, 1653512), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1746696), (0, 0), (2, 1682184), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1718920),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (2, 1661128), (0, 0), (2, 1653064), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1747144), (0, 0),
    (2, 1681736), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (3, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1690248),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1657544), (0, 0),
    (2, 1656648), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754312), (0, 0), (2, 1688904), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (3, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (2, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1714888),
    (0, 0), (2, 1713992), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1725640), (0, 0), (2, 1717576), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves17 : checkSteps profile17.sizes profile17.reps packTable profile17.steps = true :=
  by decide +kernel


private theorem colored17 : checkPacking profile17.sizes profile17.entries = true :=
  checkPacking_append (colored17_0) colored17_1

private def reps18_0 : List (List Nat × List Nat) := [
  ([3, 5, 62, 9, 17, 33], [0x1891987a1a7145238907325498704523, 0x193182ba7a7158954761452398745230, 0x193182ba17a945768741453298745203, 0x2a93182a798341758541743298745023, 0x12a3ba97182381547541543298740523, 0x193182ba7a7158954761452398745230, 0x193182ba17a945768741453298745203, 0x2a93182a798341758541743298745023, 0x12a3ba97182381547541543298740523, 0xb98176a149515432a780325498740523, 0xb90123a7678518954761542398745230, 0xb90132a5714985767461543298745203, 0xba091828a93787157461543298745023, 0xb90123a7678518954761542398745230, 0xb90132a5714985767461543298745203, 0xba091828a93787157461543298745023, 0x19b9874168517243a780325498754023, 0x12b903a8748518954761742398745230, 0x13b902a5714985678461743298745203, 0x41292a0a983787158461543287564023, 0x12b903a8748518954761742398745230, 0x13b902a5714985678461743298745203, 0x41292a0a983787158461543287564023, 0x211305496417235a3097428587406523, 0xb312ba06741758954761724398745230, 0xa3312a78014958768451743298745203, 0x3129280731a984757461543287564203, 0xb312ba06741758954761724398745230, 0xa3312a78014958768451743298745203, 0x3129280731a984757461543287564203, 0x2115250197364325308562748704369a, 0xa318b12a980759874651724387563420, 0x23312a78014568947651742398745320, 0x213ba30921a479874651542387564320, 0xa318b12a980759874651724387563420, 0x23312a78014568947651742398745320, 0x213ba30921a479874651542387564320, 0x12184a751a9547618706254398745230, 0x13184a1a954767518706352498745203, 0x2a219a98534167518706325498745023, 0x129b982136a147518706325498740523])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored18_0 : checkPacking [5, 4, 3, 3, 3, 3, 4] reps18_0 = true := by decide +kernel

private def reps18_1 : List (List Nat × List Nat) := [
  ([3, 21, 38, 41, 26, 12, 48], [0x31a84124075905319785073247546321, 0x31a84124075905319785073247546321, 0x2894807513a870932573216548754321, 0x1940892091a857732497854308743512, 0x1940892091a857732497854308743512, 0xa0894280770513542378312458754132, 0x79381240782051543297850438741352, 0x79381240782051543297850438741352, 0x299807839432a9704578154238741352, 0x10912740a15978732498574307546312, 0x10912740a15978732498574307546312, 0xba908903719870432583216547546321, 0x10912820a15987532478564308743512, 0x10912820a15987532478564308743512, 0x3a942108709870432583216547546321, 0xb208a013a79598745075162438743512, 0xa329a208901398704575164238741352]),
  ([19, 5, 38, 41, 10, 28, 48], [0x32a84214078590327850573147546312, 0x32a84214078590327850573147546312, 0x2894880732a709413573216548754312, 0x1990459832a720741598574038753142, 0x1990459832a720741598574038753142, 0xb9a82940827804173575312648754132, 0xa9318904327802416598570438751342, 0xa9318904327802416598570438751342, 0x82032149057832547198574037546312, 0x82032149057832547198574037546312, 0x48908732a51397560478214538754312, 0x2a908a70238709413583216547546312, 0x30891175324207149628364053491657, 0x30891175324207149628364053491657, 0x73982410798023875083216547546312, 0x1a09a832a59098574078145238753142, 0x2308b1a0972398574087214537546312])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored18_1 : checkPacking [5, 4, 3, 3, 3, 3, 4] reps18_1 = true := by decide +kernel

private def reps18_2 : List (List Nat × List Nat) := [
  ([35, 5, 6, 9, 10, 60, 17, 18], [0x1ba320789198a8072915285703475134, 0x9847123b056a81297054753148754123, 0x10742893418759062581287503475314, 0xa932098b807a15295804751348741523, 0x23432708919859072816285703475134, 0x8938b071823a12597054754138754123, 0x10832894359075172816287503475413, 0x83298a3906172578504571437546123, 0x98830827312a05697405751348741523, 0x932a498132807684705571347546123, 0x9823b071382a70594152731548754132, 0x1092398a279065183587027514275134, 0x82379a2906587081542713547546132, 0x932a948720681328705713547546132, 0xa8270793312a40569512780548741523, 0x92397a8123590465712870547546123, 0x923a948730681237125870547546123])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored18_2 : checkPacking [5, 4, 3, 3, 3, 3, 4] reps18_2 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile18 : OrbitData :=
  ⟨[5, 4, 3, 3, 3, 3, 4], reps18_0 ++ reps18_1 ++ reps18_2, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (1, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1717576), (0, 0), (0, 0),
    (0, 0), (0, 0), (2, 1692936), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1750280), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (2, 1660680), (0, 0), (2, 1653512), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1746696), (0, 0), (2, 1682184), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1718920),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (2, 1661128), (0, 0), (2, 1653064), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1747144), (0, 0),
    (2, 1681736), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (3, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1690248),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1657544), (0, 0),
    (2, 1656648), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754312), (0, 0), (2, 1688904), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (3, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (2, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1714888),
    (0, 0), (2, 1713992), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1725640), (0, 0), (2, 1717576), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves18 : checkSteps profile18.sizes profile18.reps packTable profile18.steps = true :=
  by decide +kernel


private theorem colored18 : checkPacking profile18.sizes profile18.entries = true :=
  checkPacking_append (checkPacking_append (colored18_0) colored18_1) colored18_2

private def reps19_0 : List (List Nat × List Nat) := [
  ([3, 5, 6, 9, 42, 28, 49, 18, 36], [0x1aa297a4108897085125703451434235, 0x932a8970891755064416343258754123, 0x139a0890892715064531442358752413, 0xabba0998027157804514342357564123, 0x2309a498017658064516354238754123, 0x13ba0998027158064451342358754123, 0xa32a7190859704806514342357564123, 0x91309a89087072415416332458754312, 0x31894a90878302715506442357564123, 0x1a297b3508a709215806451437564123]),
  ([3, 5, 38, 57, 10, 12, 18, 20], [0x14005378591a02796183432758731245, 0x14005378591a02796183432758731245, 0x283001540714767356213764585a3279, 0x14083a82779609580715453247564312, 0x14083a82779609580715453247564312, 0xa9b8a909704315235478231548754312, 0x24083a81757905860371432547564312, 0x24083a81757905860371432547564312, 0xa9b8a809701365342575163248754132, 0x140a3998787205760315454237564132, 0x140a3998787205760315454237564132, 0xa9980877603145432575261348754312, 0xa9b80a89703415236575261348754321, 0x240a3987109875760541332547564321, 0x240a3987109875760541332547564321, 0xa9a90877608145932575261348754321, 0xa30a1972889705860315452348745312, 0xa30a1972889705860315452348745312, 0x29310374052480745613462758539617, 0xb0981a7a905860235487321547564312, 0xb09818a0597760236558721347564321, 0x24731078405280493513752643598617, 0xa0a82977460980136587312547564312, 0xb09825a7890760136558713247564132])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored19_0 : checkPacking [5, 4, 4, 3, 3, 3, 3] reps19_0 = true := by decide +kernel

private def reps19_1 : List (List Nat × List Nat) := [
  ([3, 21, 38, 41, 26, 12, 48], [0x39a12989071870432583216547546321, 0x1912488201578532498574307463512, 0x319a2408753871095874042537563241, 0x1912488201578532498574307463512, 0x319a2408753871095874042537563241, 0x1a9903b8a32598745075162438743512, 0x249831a9095760235478245138753241, 0xb4a291b10a5476726397843508735412, 0xb4a291b10a5476726397843508735412, 0xa0928073185760532487214537546321, 0x1327820149876472398574307463512, 0x1327820149876472398574307463512, 0x9803b576a42398745075162438743512, 0xa190178432598745057216437546312, 0x13280971054786426398743507563412, 0x13280971054786426398743507563412, 0xa9a0178932594875085162437463512, 0x9b0a31a9095870235487245137563241, 0x1a220981045876426378643508735412, 0x1a220981045876426378643508735412, 0x9b210aa9058760235487245137563241, 0x23129a0157898745085162437463512, 0x2491b70a537698465075621438735412, 0x2a27015937698745085162437463512])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored19_1 : checkPacking [5, 4, 4, 3, 3, 3, 3] reps19_1 = true := by decide +kernel

private def reps19_2 : List (List Nat × List Nat) := [
  ([3, 37, 6, 9, 58, 12, 17, 20], [0x943098231b076a251905472348742513, 0x2b107a29b581a5183054723498745302, 0x2a734310789298980715261570345234, 0x9318a752814065932487563047546132, 0x873a4931880768251705452347546213, 0x20138a27596178137054532487564302, 0xa1099582714805326487563047465132, 0x943a3107995082871750426347462513, 0x93b8a172164065942387560347546132, 0xa43ba980687132815705452437546213, 0x201a3958772176183054542387564032, 0x1b9a972167805842385763047564132, 0x431a0928597186173054523487645302, 0x9301821b76a405923487546307465132, 0xa48a3970182315076470526347462513, 0x1389218767405532485746307564132, 0x93b0a819852751326487653047546312, 0x20393179072858715461523487645302, 0x4981905875261326487635047564312, 0xaa39710821875326487465307564312, 0x93a08983150862571705426347462513, 0x9807321a475921406585763047465132, 0xa983124975821406558763047564132, 0x3a79573812216406558760347564132])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored19_2 : checkPacking [5, 4, 4, 3, 3, 3, 3] reps19_2 = true := by decide +kernel

private def reps19_3 : List (List Nat × List Nat) := [
  ([7, 9, 10, 60, 17, 18, 33, 34], [0x19028129703517854627542387645301, 0x19028129703517854627542387645301, 0xa39807a1298459712387653047546321, 0xa39807a1298459712387653047546321, 0x1013a78994627523a783015498745301, 0xa09a9018278455172387653047564321, 0xa09a9018278455172387653047564321, 0x94023812687455712385763047546321, 0x94023812687455712385763047546321, 0x103a2197946258239870315487564301, 0xb179a68923798054185763047564231, 0xa2091280659845172387635047564321, 0xa2091280659845172387635047564321, 0x1a9a98a723958704187563047465231, 0x201397a9746258239873015487645301, 0x99024887351267125385760347546321, 0x99024887351267125385760347546321, 0x1034218a759287239570631487564031, 0xa392178253784065185760347564231, 0x3b21a79263798045185763047564231, 0xaa09187a029128465387645307564321, 0xaa09187a029128465387645307564321, 0x1892a28753957601487546307465231, 0x8b21a29753578061485764307564231])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored19_3 : checkPacking [5, 4, 4, 3, 3, 3, 3] reps19_3 = true := by decide +kernel

private def reps19_4 : List (List Nat × List Nat) := [
  ([7, 9, 42, 28, 49, 18, 36], [0x13209a890a7092145378421538754312, 0x314209b8aa7905812385763047564132, 0x2129084a103867215397536048743521, 0x314209b8aa7905812385763047564132, 0x2129084a103867215397536048743521, 0x329a0389216795760478421538734521, 0x98218a50712443876597536408745312, 0x98218a50712443876597536408745312, 0x12099072917358760478421538754312, 0x12909810721494376585376408743512, 0x12909810721494376585376408743512, 0x290a2149736598764078521438734512, 0xb0baa909175375860487415237564132, 0xb0aa0975216379560478241538743521, 0x32940782176358760478421538754321, 0x1209b8a0912378346585763407564312, 0x1209b8a0912378346585763407564312, 0x12a9a709175358760478415238754132, 0x19a10590812397436585736408745312, 0x19a10590812397436585736408745312, 0x31a07a95980385476087415237564132, 0x32a90190796385476078241538743521, 0x129a7039837595476075612438745312, 0x2a081035793658746075261438743512])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored19_4 : checkPacking [5, 4, 4, 3, 3, 3, 3] reps19_4 = true := by decide +kernel

private def reps19_5 : List (List Nat × List Nat) := [
  ([7, 57, 10, 12, 18, 20, 34, 36], [0x1203a7a5984609750378312548745312, 0x1203a7a5984609750378312548745312, 0x1203a7a5984609750378312548745312, 0x110b3a59798407560378312548745312, 0x110b3a59798407560378312548745312, 0x110b3a59798407560378312548745312, 0x13aa2089774609580387132547564312, 0x13aa2089774609580387132547564312, 0x13aa2089774609580387132547564312, 0x2a97980a704291364578312548754312, 0x1a103a89697405870387321547564312, 0x1a103a89697405870387321547564312, 0x1a103a89697405870387321547564312, 0x2a97980a704921364578321548754312, 0x1349208a787905870357163247564132, 0x1349208a787905870357163247564132, 0x1349208a787905870357163247564132, 0x2bba8908603241376595713248754132, 0x20a90978603281346595712348754312, 0x14103b98a07985760358721347564321, 0x14103b98a07985760358721347564321, 0x14103b98a07985760358721347564321, 0x2b8a0798603421376595721348754321, 0x20aa0978603721346595712348754321])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored19_5 : checkPacking [5, 4, 4, 3, 3, 3, 3] reps19_5 = true := by decide +kernel

private def reps19_6 : List (List Nat × List Nat) := [
  ([19, 37, 6, 9, 42, 28, 48], [0x38a09987053941270583216547546213, 0xb39a2018753821740595873047564132, 0xb237931a108821470598570347462531, 0xb39a2018753821740595873047564132, 0xb237931a108821470598570347462531, 0x94893b12a0595760478125438754132, 0xa39083b21a0598705475261438742531, 0x2a918221a40678463597536408745312, 0x2a918221a40678463597536408745312, 0xaba39381270598705457216437546231, 0x93201921470674863595873407564312, 0x93201921470674863595873407564312, 0x3a98a391270585760487215437546132, 0x23110921580694783585736407465312, 0x23110921580694783585736407465312, 0x2a3901a3259095874087125437564132, 0x1a393190257094870585261437462531, 0xb1a2b40a596397546078215438745312, 0x9a29110872174863585736408734512, 0x9a29110872174863585736408734512, 0x9402291a763598764078521438734512, 0x10ba1027986358746075621438734512, 0x3a9b03a2170598705485261437462531, 0x3ba03a91290558760487125437564132])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored19_6 : checkPacking [5, 4, 4, 3, 3, 3, 3] reps19_6 = true := by decide +kernel

private def reps19_7 : List (List Nat × List Nat) := [
  ([35, 21, 14, 9, 18, 56, 36], [0xa0998343597004216587214357536124, 0x81a43327089770516295870347561342, 0x21904743183670821595873047563241, 0x81a43327089770516295870347561342, 0x21904743183670821595873047563241, 0x9438370921585760484216537536241, 0x1a290978081274836595873407563412, 0x1a290978081274836595873407563412, 0x934308701265a9705478142538751342, 0x9438370216595760474216538753241, 0x4321a908071287436595873407563412, 0x4321a908071287436595873407563412, 0xa393470281698705487214537536142, 0x1a049718082197483558763407563412, 0x1a049718082197483558763407563412, 0xa490a219783598754087215437536412, 0xa9733215086089470587142537561342, 0x9a409231537095874084216537563241, 0xa2109807983598475087125437563412, 0xb07a210a598398745087215437563412, 0x10932189071274836558763407564312, 0x10932189071274836558763407564312, 0x9a092370216558760484216537563241, 0xb2a30970a16598705487142537561342])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored19_7 : checkPacking [5, 4, 4, 3, 3, 3, 3] reps19_7 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile19 : OrbitData :=
  ⟨[5, 4, 4, 3, 3, 3, 3], reps19_0 ++ reps19_1 ++ reps19_2 ++ reps19_3 ++ reps19_4 ++ reps19_5 ++ reps19_6 ++ reps19_7, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1693832), (0, 0), (0, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1751176), (0, 0),
    (0, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1718920),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1726088), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (2, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1754760), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 1754760), (0, 0), (0, 0),
    (0, 0), (0, 0), (5, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (5, 1754760), (4, 1754704), (0, 0), (0, 0), (0, 0),
    (0, 0), (5, 1693832), (0, 0), (5, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (5, 1751176), (0, 0), (5, 1718920), (6, 1754760),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1718864),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1693776), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1751120), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (7, 1693832), (0, 0), (8, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (7, 1751176), (0, 0),
    (8, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (3, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1690192),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7, 1690248), (0, 0),
    (8, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (7, 1754760), (0, 0), (8, 1726088), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (3, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (2, 1718864), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7, 1718920),
    (0, 0), (8, 1751176), (0, 0), (0, 0), (0, 0), (0, 0), (7, 1726088), (0, 0), (8, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves19 : checkSteps profile19.sizes profile19.reps packTable profile19.steps = true :=
  by decide +kernel


private theorem colored19 : checkPacking profile19.sizes profile19.entries = true :=
  checkPacking_append (checkPacking_append (checkPacking_append (checkPacking_append (checkPacking_append (checkPacking_append (checkPacking_append (colored19_0) colored19_1) colored19_2) colored19_3) colored19_4) colored19_5) colored19_6) colored19_7

private def reps20_0 : List (List Nat × List Nat) := [
  ([3, 5, 6, 9, 42, 28, 49, 18, 36], [0x8a729198980771525703451434325, 0x19298087410772517503453144235, 0x23980772158064371443258754213, 0x192087a4897085125703451435423, 0x197a4108897085125703445134235, 0x13299895074506416343258754123, 0x23890718074506531442358752413, 0x72320849781078505741251434235, 0x9a89087072415416332458754312, 0x72309718808570416332458754312, 0x31794089085271506442358752413, 0x31a90878302715506442358754123, 0x83295989077125506441638754123, 0x29084938701265506441638754123]),
  ([3, 5, 38, 57, 10, 12, 18, 20], [0x973b28a8709850315473248754312, 0x973b28a8709850315473248754312, 0x983b18a5709570731432548754312, 0x983b18a5709570731432548754312, 0x983b78a8209570315474238754132, 0x983b78a8209570315474238754132, 0x9078a701835342592716348754312, 0x13998409875760531454238754312, 0x13998409875760531454238754312, 0x983b810a789570741332548754321, 0x983b810a789570741332548754321, 0x90a89701435432575216348754321, 0x13998409875760541353248754321, 0x13998409875760541353248754321, 0x19b8a909570235478231548754312, 0x19b80a58970236575261348754321, 0x28b79740a90136578132548754312, 0x29b58a80970136575163248754132])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored20_0 : checkPacking [5, 4, 4, 3, 3, 3, 4] reps20_0 = true := by decide +kernel

private def reps20_1 : List (List Nat × List Nat) := [
  ([3, 21, 38, 41, 26, 12, 48], [0x37181424785031875053247546321, 0x37181424785031875053247546321, 0x14980783970342573216548754321, 0x19489201a57732498754308743512, 0x29847831a91098574072538753241, 0x19489201a57732498754308743512, 0x29847831a91098574072538753241, 0x80137240873195874045237546321, 0x80137240873195874045237546321, 0x48078397560352478214538754321, 0x987201a4876742398754308743512, 0x987201a4876742398754308743512, 0x1912401578732498574307546312, 0x1912401578732498574307546312, 0x3a989071870432583216547546321, 0x128903a7598745075162438743512, 0x2908a537698745075162438743512]),
  ([3, 37, 6, 9, 58, 12, 17, 20], [0x2a310879258a08719251850347234, 0x837173b056a521905473248754213, 0x29328b571a5183054732498754302, 0x27319834287750617521750345324, 0x931098b807a251950472348742513, 0x938b072173a215905474238754213, 0x293b58271a7183054742398754032, 0x2831a943850782715261750345423, 0x98a72164705842398753047546132, 0x831a9837062715750452437546213, 0x8430187321a056940572348742513, 0x8321b76a405832498754307546132, 0x931a9482318076470552347546213, 0x291b90278a7518541723498745302, 0x9180a582751326498735047546312, 0x93810271a85326498745307546312, 0x83129475281406587563047546132, 0x87a53912216406587560347546132])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored20_1 : checkPacking [5, 4, 4, 3, 3, 3, 4] reps20_1 = true := by decide +kernel

private def reps20_2 : List (List Nat × List Nat) := [
  ([7, 9, 10, 60, 17, 18, 33, 34], [0x18129703a81745627542398745301, 0x18129703a81745627542398745301, 0x18430312917847627542387564301, 0x18430312917847627542387564301, 0x88012784755712378563047546321, 0x88012784755712378563047546321, 0x81290678548712398735047546321, 0x81290678548712398735047546321, 0x19830712958357125742387564031, 0x19830712958357125742387564031, 0x84083751277125378560347546321, 0x84083751277125378560347546321, 0x88404123767125378563047546321, 0x88404123767125378563047546321, 0xa1978022714865398745307546321, 0xa1978022714865398745307546321, 0x84803127124765387564307546321, 0x84803127124765387564307546321]),
  ([7, 9, 42, 28, 49, 18, 36], [0x32102897485093707421538754312, 0x32102897485093707421538754312, 0xa8829109377215487536048734521, 0xa8829109377215487536048734521, 0x91029940787521385736048754312, 0x91029940787521385736048754312, 0x88210721783476597536408734512, 0x88210721783476597536408734512, 0x9a890a7092145378421538754312, 0x2129a403869215385736048754321, 0x2129a403869215385736048754321, 0x319b8aa7905812385763048754132, 0x319b8aa7905812385763048754132, 0x32109748908570378421538754312, 0x21990378784576078421538734521, 0x31099708385764078421538754312, 0x19085873695476078521438734512])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored20_2 : checkPacking [5, 4, 4, 3, 3, 3, 4] reps20_2 = true := by decide +kernel

private def reps20_3 : List (List Nat × List Nat) := [
  ([7, 57, 10, 12, 18, 20, 34, 36], [0x13a79694809570478312548754312, 0x13a79694809570478312548754312, 0x13a79694809570478312548754312, 0x13a79694809570478321548754312, 0x13a79694809570478321548754312, 0x13a79694809570478321548754312, 0x13b78a87905860395713248754132, 0x13b78a87905860395713248754132, 0x13b78a87905860395713248754132, 0x103a8407965860395712348754312, 0x103a8407965860395712348754312, 0x103a8407965860395712348754312, 0x13b98a0a795860395721348754321, 0x13b98a0a795860395721348754321, 0x13b98a0a795860395721348754321, 0x103a7407965860395712348754321, 0x103a7407965860395712348754321, 0x103a7407965860395712348754321]),
  ([19, 37, 6, 9, 42, 28, 48], [0x39280473185083572175047546213, 0x39280473185083572175047546213, 0x9380753a14290573216548754213, 0x2947832291740598573048754132, 0x98430172a21740598750348742531, 0x2947832291740598573048754132, 0x98430172a21740598750348742531, 0x82379318721470598570347546231, 0x82379318721470598570347546231, 0x32915883721470598573047546132, 0x32915883721470598573047546132, 0x93280741705375083216547546213, 0x93832a5098574078125438754132, 0x931083a5098470575261438742531, 0x28710228178463597536408734512, 0x28710228178463597536408734512, 0x9102a786395746078521438734512])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored20_3 : checkPacking [5, 4, 4, 3, 3, 3, 4] reps20_3 = true := by decide +kernel

private def reps20_4 : List (List Nat × List Nat) := [
  ([35, 21, 14, 9, 18, 56, 36], [0xa0199783235937050821457536124, 0xa0199783235937050821457536124, 0x1923893750821598573047536241, 0x1923893750821598573047536241, 0x78343597001426578214358753124, 0x43329098770516298570348751342, 0x4843183670921598573048753241, 0x43329098770516298570348751342, 0x4843183670921598573048753241, 0x1883432750271698570347536142, 0x1883432750271698570347536142, 0x19275082197483598573407536412, 0x19275082197483598573407536412, 0xa0898734317950087214357536124, 0x9831357098574084216537536241, 0x9378371098470587214537536142, 0x97109758398475087215437536412])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored20_4 : checkPacking [5, 4, 4, 3, 3, 3, 4] reps20_4 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile20 : OrbitData :=
  ⟨[5, 4, 4, 3, 3, 3, 4], reps20_0 ++ reps20_1 ++ reps20_2 ++ reps20_3 ++ reps20_4, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 1693832), (0, 0), (0, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1751176), (0, 0),
    (0, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1718920),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1726088), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (2, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1754760), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 1754760), (0, 0), (0, 0),
    (0, 0), (0, 0), (5, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (5, 1754760), (4, 1754704), (0, 0), (0, 0), (0, 0),
    (0, 0), (5, 1693832), (0, 0), (5, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (5, 1751176), (0, 0), (5, 1718920), (6, 1754760),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1718864),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1693776), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1751120), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (7, 1693832), (0, 0), (8, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (7, 1751176), (0, 0),
    (8, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (3, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1690192),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7, 1690248), (0, 0),
    (8, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (7, 1754760), (0, 0), (8, 1726088), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (3, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (2, 1718864), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7, 1718920),
    (0, 0), (8, 1751176), (0, 0), (0, 0), (0, 0), (0, 0), (7, 1726088), (0, 0), (8, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves20 : checkSteps profile20.sizes profile20.reps packTable profile20.steps = true :=
  by decide +kernel


private theorem colored20 : checkPacking profile20.sizes profile20.entries = true :=
  checkPacking_append (checkPacking_append (checkPacking_append (checkPacking_append (colored20_0) colored20_1) colored20_2) colored20_3) colored20_4

private def reps21_0 : List (List Nat × List Nat) := [
  ([3, 5, 6, 9, 42, 28, 49, 18, 36], [0x1a298741898705127503451434235, 0x13a97081758064516334258754123, 0x99218980712874655734054314352, 0x13a70982718064351442358752413, 0x12909810721857647534053414352, 0x97018295875640316443628742513, 0xbba99807157804514342357564123, 0x1209b8a0912786455734054315432, 0x19b108a0912786455734045314352, 0xa29a7098755460163443628745213, 0x2a019058764560316443628724513, 0x1939a809708415416372458754312, 0x31928a10796481285764054314352, 0xa9087421587560163434628743521, 0x3a219058795760163434628743521, 0x2184a988730715506442357564123, 0x17a09072154876564043628724513, 0x19073021648765564043628745213, 0x1a9a7358970215806451437564123, 0x3a897012697825564016348745213, 0xa0839021678265764017347564213])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored21_0 : checkPacking [5, 4, 4, 4, 3, 3, 3] reps21_0 = true := by decide +kernel

private def reps21_1 : List (List Nat × List Nat) := [
  ([3, 5, 6, 41, 10, 28, 17, 50, 36], [0x2a99841887175027504351344235, 0x9878130568045713434257546123, 0x29218917802874655743053414352, 0xaa982317068045351442358754123, 0x19a10915802987457543073414352, 0xba71988705804513442357564123, 0x927a8095877540135443627465213, 0x2019ba18902786455743053415432, 0x2a108910721786455743045314352, 0x98018295767450513443628742513, 0xa2109058767540513443628724513, 0xa499802731705513482457546312, 0x29429871731506284760553414352, 0x94218770698570135434627463521, 0xa9732107698705135434627463521, 0x3919872315406804542357564123, 0x1a021590794576845043628745213, 0x73109072145876845043628724513, 0xa9a7358921706804551347564123, 0x92781340698572745013547465213, 0x2393140658762745013547564213])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored21_1 : checkPacking [5, 4, 4, 4, 3, 3, 3] reps21_1 = true := by decide +kernel

private def reps21_2 : List (List Nat × List Nat) := [
  ([3, 5, 14, 57, 18, 20, 34, 36], [0x92810a78795860173434527563241, 0x92810a78795860173434527563241, 0x92810a78795860173434527563241, 0x92810a78795860173434527563241, 0x94a01798795760813443527563241, 0x94a01798795760813443527563241, 0x94a01798795760813443527563241, 0x94a01798795760813443527563241, 0xa1802987795870163454327563241, 0xa1802987795870163454327563241, 0xa1802987795870163454327563241, 0xa1802987795870163454327563241, 0x78a9703165326478413528753241, 0x78a9703165326478413528753241, 0x12888970698570351473427563421, 0x12888970698570351473427563421, 0x9804817785760513443527562341, 0x9804817785760513443527562341, 0x9804817785760513443527562341, 0x9804817785760513443527562341, 0x87a9603145325478431528752341, 0x87a9603145325478431528752341, 0x21888970698570731435427563421, 0x21888970698570731435427563421, 0x1a097895760235487413527563241, 0x1a097895760235487413527563241, 0x1048795760235487431527562341, 0x1048795760235487431527562341, 0x2970a898750135487413527563241, 0x2970a898750135487413527563241, 0x43a08795870165487143527563241, 0x43a08795870165487143527563241])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored21_2 : checkPacking [5, 4, 4, 4, 3, 3, 3] reps21_2 = true := by decide +kernel

private def reps21_3 : List (List Nat × List Nat) := [
  ([3, 5, 38, 57, 10, 12, 18, 20], [0x74713207185026843532544538697, 0x74713207185026843532544538697, 0x83005401476732621736458594217, 0x3a201780498570165443527563421, 0x49a3927760850815437247564312, 0x3a201780498570165443527563421, 0x49a3927760850815437247564312, 0xb8a0904315275478231548754312, 0x3a880104798570135436527563421, 0x48a3917570560381472547564312, 0x3a880104798570135436527563421, 0x48a3917570560381472547564312, 0x813207420047657351345281376a9, 0x813207420047657351345281376a9, 0xa0778601365285495731428754321, 0x39821740685760315443527564321, 0x39821740685760315443527564321, 0x3a078501698750173436527563241, 0x3a078501698750173436527563241, 0xa0778601465235495743128753241, 0x39828710685760713434527563241, 0x39828710685760713434527563241, 0x3a19928870560815452348745312, 0x3a19928870560815452348745312, 0x41520775047328441763828793615, 0x1a008798570265487351427563421, 0xa918790560235487321547564312, 0x10a70695870265487453127563241, 0x71532074507346541963828239714, 0x2087a098570165487351427563421, 0xa928746090136587312547564312, 0xb329a095760165478315428745321])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored21_3 : checkPacking [5, 4, 4, 4, 3, 3, 3] reps21_3 = true := by decide +kernel

private def reps21_4 : List (List Nat × List Nat) := [
  ([3, 5, 54, 41, 10, 12, 17, 24], [0x48087312b06a05931473248743512, 0x3109837b51a025814732498745203, 0x3209837b015a52831498745107243, 0x31442108793580871750236145324, 0x831b6a02415723498745038753142, 0x832b01a6713498745042538753421, 0x87a49128076705831453247546312, 0x33a17026715958714425387562430, 0x319a8937618205714532487564203, 0x329a8938105762731487564105243, 0x108b5a20415732497546038735142, 0x208b10a5731497546042538735421, 0x48a12079508750371436247463512, 0x208217451356746130342585a3629, 0x3a835026415857614742398745230, 0x39921780738572531487465105423, 0xb02a1648675742397546308735412, 0x89127058361485476054237463521, 0x120127453417356042637585a3719, 0x3a835016741975461425387652430, 0x31291780538571461532487645203, 0xb01751a5467426397465308735412, 0x89217058471362485746037463512, 0x4a079921086805371436247463512, 0xa01932a0194678465042538735421, 0xb91072a9465426378563408735412, 0x4a192880147697645082537563421, 0xb17201a4675426397463508735412, 0xa09231a4690241578465038735142, 0xb98102416a9743578654308735412, 0x4a921847680291587645037563142, 0xb2a10241694673578465308735412])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored21_4 : checkPacking [5, 4, 4, 4, 3, 3, 3] reps21_4 = true := by decide +kernel

private def reps21_5 : List (List Nat × List Nat) := [
  ([3, 13, 6, 58, 17, 20, 33, 36], [0x20912390718264847651754305432, 0x20912390718264847651754305432, 0x23901312745876845074328742513, 0x23901312745876845074328742513, 0x22891759786108734345287563240, 0x22891759786108734345287563240, 0x22817954a98102874651743507342, 0x3810921594876475046328724513, 0x3810921594876475046328724513, 0xa0a13921794876845054328752413, 0xa0a13921794876845054328752413, 0x2919157a987107634543287563240, 0x2919157a987107634543287563240, 0x28132564798012875461743505342, 0x821a9767054843285763407564132, 0x821a9767054843285763407564132, 0x92788970178465465053427564213, 0x10392701554876754046328724513, 0x10392701554876754046328724513, 0x281a9875074376287563407465132, 0x281a9875074376287563407465132, 0x2988a971048576745083427465213, 0x29127081536578461435285763240, 0x29127081536578461435285763240, 0x91027194875436278653407564312, 0x91027194875436278653407564312, 0x91270159847436278635407564312, 0x91270159847436278635407564312, 0x2831a195872065485763407465132, 0x2831a195872065485763407465132, 0x93317195682075458763407564132, 0x93317195682075458763407564132])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored21_5 : checkPacking [5, 4, 4, 4, 3, 3, 3] reps21_5 = true := by decide +kernel

private def reps21_6 : List (List Nat × List Nat) := [
  ([3, 13, 38, 26, 49, 20, 40], [0x21398009704432578214538754321, 0x21910402987542378536048743512, 0x12980379810487564042537564231, 0x12802305971458476034527564231, 0x21910402987542378536048743512, 0x12980379810487564042537564231, 0x12802305971458476034527564231, 0x120a9758760235478435128754231, 0x13020154867436298735408745312, 0x232a0749586195476025438745321, 0x13020154867436298735408745312, 0x232a0749586195476025438745321, 0x13900498760352478214538754321, 0x10107254876542378536408743512, 0x29017247851654876052438743521, 0x10107254876542378536408743512, 0x29017247851654876052438743521, 0x29978698760235478542138743521, 0x929810a4876452398734508735412, 0x929810a4876452398734508735412, 0x900a7542379560478142538743512, 0xa0a90895780275484265137564231, 0x10097475860325487435127564231, 0x712310a4867346298375407564312, 0x712310a4867346298375407564312, 0x18291054876426387365408745312, 0x18291054876426387365408745312, 0x219200a3795760478142538743512, 0x10075478678654094761238745312, 0x10209537658764075162438743512, 0x9720a537698645075621438735412])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored21_6 : checkPacking [5, 4, 4, 4, 3, 3, 3] reps21_6 = true := by decide +kernel

private def reps21_7 : List (List Nat × List Nat) := [
  ([3, 21, 38, 41, 26, 12, 48], [0xa7918001370942583216547546321, 0xa9110402178532498574307463512, 0x89320471371098574042537563241, 0x89212705371098470543527563241, 0xa9110402178532498574307463512, 0x89320471371098574042537563241, 0x89212705371098470543527563241, 0x8001ba23598745075162438743512, 0x4013a095760325478245138753241, 0x120890a9705235478345128753241, 0x82101a5476726398743508735412, 0x190201a9845736298743508735412, 0x2423a019576178546025438735421, 0x82101a5476726398743508735412, 0x190201a9845736298743508735412, 0x2423a019576178546025438735421, 0x90124235786185746052437463521, 0x90124235786185746052437463521, 0x23a97698760295478542138743521, 0x92b801a4876742398743508735412, 0x92b801a4876742398743508735412, 0xb21910a7845436298743507563412, 0xb21910a7845436298743507563412, 0x1a039098705325487345127563241, 0xa9211054876426387643508735412, 0xa9211054876426387643508735412, 0x1a209058760235487245137563241, 0xa3210015898745085162437463512, 0x107a937698465075621438735412, 0x1007a946598465075461238735412, 0xb207a387698465075621438735412])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored21_7 : checkPacking [5, 4, 4, 4, 3, 3, 3] reps21_7 = true := by decide +kernel

private def reps21_8 : List (List Nat × List Nat) := [
  ([3, 37, 6, 25, 10, 12, 50, 20, 40], [0x2938a815707540940582347465123, 0x2938a815707540940582347465123, 0x32a19818708504740553247564123, 0x32a19818708504740553247564123, 0x93850074a05972483126547546123, 0x9a31a917805840740552348745123, 0x9a31a917805840740552348745123, 0x8201a317965840470554237564123, 0x8201a317965840470554237564123, 0xba196840705432578213548754123, 0x29984319801750470526347462513, 0x29984319801750470526347462513, 0xb9a49180705326487321547546213, 0x32890a51891780574032547564312, 0x32890a51891780574032547564312, 0xa981a870560925487321547546312, 0xb901a790860265487321547564312, 0xa9190880705273483261547462513, 0xa91a3845074090583216547465123, 0x9a728154090470583216547564123, 0x9072315a694080587213547564123])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored21_8 : checkPacking [5, 4, 4, 4, 3, 3, 3] reps21_8 = true := by decide +kernel

private def reps21_9 : List (List Nat × List Nat) := [
  ([3, 37, 14, 25, 50, 20, 40], [0xa0981312970234578421358753214, 0x720111a875542398743507536142, 0x2781328071598470524537562341, 0x2809312781798574034527562341, 0x720111a875542398743507536142, 0x2781328071598470524537562341, 0x2809312781798574034527562341, 0x3129758760235478431528752341, 0x2101795847436287436507563412, 0x232a0877586198475025437563421, 0x2101795847436287436507563412, 0x232a0877586198475025437563421, 0x9813297605326478421538753241, 0x2011594876542398743507536412, 0x29013288957187645052437536421, 0x2011594876542398743507536412, 0x29013288957187645052437536421, 0x32987497650235478425138753421, 0x29970198756452378436508735412, 0x29970198756452378436508735412, 0x1178452398745082416537536142, 0x81710589475426387436507563412, 0xa2110889547376287436507563412, 0x81710589475426387436507563412, 0xa2110889547376287436507563412, 0x1039758760365487341527562341, 0x92a0798705265487241537562341, 0x7021153898745084216537536142, 0x1079487697465084715237563412, 0x219378698745087215437536412, 0x9207a375698465075261438735412])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored21_9 : checkPacking [5, 4, 4, 4, 3, 3, 3] reps21_9 = true := by decide +kernel

private def reps21_10 : List (List Nat × List Nat) := [
  ([11, 37, 6, 28, 17, 50, 40], [0xb098170a126490587321547546213, 0xa0392172814940587564037564132, 0xa2781301821074598570347462531, 0x32098701831498574274507462513, 0xa0392172814940587564037564132, 0xa2781301821074598570347462531, 0x32098701831498574274507462513, 0x30a1245874695078531248742513, 0x2191858762075487546307465132, 0x23018259861075498573407465231, 0x2191858762075487546307465132, 0x23018259861075498573407465231, 0x91812450698640592715438754132, 0x21121540679365485746308745312, 0xa2191475862705485746308745132, 0x21121540679365485746308745312, 0xa2191475862705485746308745132, 0xa0291459075864087215437564132, 0x91913050795870485261437462531, 0x91093049587457085361247462513, 0x8a98607595746085712437465132, 0x30978407595874085261437465231, 0x2a139279861705485763407564231, 0x2a139279861705485763407564231, 0x80211281a3765495746308734512, 0x80211281a3765495746308734512, 0x812982071a3754697463508735412, 0x812982071a3754697463508735412, 0x1013976585746075621438734512, 0x2807a375698475075261438735412, 0xb90a2107698705485261437462531])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored21_10 : checkPacking [5, 4, 4, 4, 3, 3, 3] reps21_10 = true := by decide +kernel

private def reps21_11 : List (List Nat × List Nat) := [
  ([51, 13, 6, 10, 20, 24, 36, 40], [0x1928a57447095072613548745123, 0x1928a57447095072613548745123, 0x1928a57447095072613548745123, 0x1a92587494056078213548745123, 0x1a92587494056078213548745123, 0x1a92587494056078213548745123, 0x81a03987446095087213547564123, 0x81a03987446095087213547564123, 0x81a03987446095087213547564123, 0x9874a090913264578213548754123, 0x23808697098570487152437561432, 0x23808697098570487152437561432, 0x23808697098570487152437561432, 0xa0173876494058083712547564123, 0xa0173876494058083712547564123, 0xa0173876494058083712547564123, 0x987490a0912364578312548754123, 0x32898007698570487152437561432, 0x32898007698570487152437561432, 0x32898007698570487152437561432, 0x1a293876095760478215438745132, 0x1a293876095760478215438745132, 0x1a293876095760478215438745132, 0xa1038770595860458712437564132, 0xa1038770595860458712437564132, 0xa1038770595860458712437564132, 0x1028a370695760478415238735142, 0x1028a370695760478415238735142, 0x1028a370695760478415238735142, 0x1a43870695760487415237563142, 0x1a43870695760487415237563142, 0x1a43870695760487415237563142])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored21_11 : checkPacking [5, 4, 4, 4, 3, 3, 3] reps21_11 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile21 : OrbitData :=
  ⟨[5, 4, 4, 4, 3, 3, 3], reps21_0 ++ reps21_1 ++ reps21_2 ++ reps21_3 ++ reps21_4 ++ reps21_5 ++ reps21_6 ++ reps21_7 ++ reps21_8 ++ reps21_9 ++ reps21_10 ++ reps21_11, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (1, 1726088), (0, 0), (1, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754760), (0, 0),
    (1, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (2, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1725640), (0, 0), (0, 1725528), (0, 0), (0, 0), (0, 0),
    (0, 0), (3, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754312), (0, 0), (0, 1754200),
    (0, 0), (0, 0), (0, 0), (0, 0), (3, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (4, 1726088), (4, 1754760), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 1754760),
    (0, 0), (0, 0), (0, 0), (0, 0), (6, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (6, 1754760), (5, 1754312), (0, 0),
    (0, 0), (0, 0), (0, 0), (1, 1725640), (0, 0), (0, 0), (0, 0), (4, 1725640), (0, 0), (8, 1726088), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (9, 1726088), (0, 0), (1, 1725136), (0, 0), (0, 0), (7, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754312), (0, 0), (0, 0), (0, 0), (4, 1754312), (0, 0),
    (8, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (9, 1754760), (0, 0), (1, 1753808), (0, 0), (0, 0), (7, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1725640), (3, 1754312), (2, 1754312), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 1753808), (0, 0), (0, 0),
    (0, 0), (0, 0), (6, 1725136), (0, 0), (0, 0), (0, 0), (0, 0), (6, 1753808), (5, 1753752), (0, 0), (0, 0), (0, 0),
    (0, 0), (10, 1725640), (0, 0), (10, 1725528), (0, 0), (0, 0), (0, 0), (0, 0), (10, 1754312), (0, 0), (10, 1754200), (11, 1753808),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 1754704),
    (0, 0), (0, 0), (0, 0), (0, 0), (6, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (6, 1754704), (5, 1754200), (0, 0),
    (0, 0), (0, 0), (0, 0), (10, 1726088), (0, 0), (10, 1725080), (0, 0), (0, 0), (0, 0), (0, 0), (10, 1754760), (0, 0),
    (10, 1753752), (11, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (4, 1725528), (0, 0), (1, 1725528), (0, 0), (0, 0), (8, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (9, 1726032),
    (0, 0), (1, 1725080), (0, 0), (0, 0), (7, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 1726032), (0, 0),
    (10, 1725136), (0, 0), (8, 1725136), (0, 0), (0, 0), (7, 1753808), (0, 0), (9, 1725136), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (4, 1754200), (0, 0), (1, 1754200), (0, 0), (0, 0), (8, 1754704), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (9, 1754704), (0, 0), (1, 1753752), (0, 0), (0, 0), (7, 1726032), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 1754704),
    (0, 0), (10, 1753808), (0, 0), (8, 1753808), (0, 0), (0, 0), (7, 1725136), (0, 0), (9, 1753808), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1725528), (3, 1754200),
    (2, 1754200), (11, 1754760), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves21 : checkSteps profile21.sizes profile21.reps packTable profile21.steps = true :=
  by decide +kernel


private theorem colored21 : checkPacking profile21.sizes profile21.entries = true :=
  checkPacking_append (checkPacking_append (checkPacking_append (checkPacking_append (checkPacking_append (checkPacking_append (checkPacking_append (checkPacking_append (checkPacking_append (checkPacking_append (checkPacking_append (colored21_0) colored21_1) colored21_2) colored21_3) colored21_4) colored21_5) colored21_6) colored21_7) colored21_8) colored21_9) colored21_10) colored21_11

private def reps22_0 : List (List Nat × List Nat) := [
  ([3, 5, 6, 9, 10, 60, 17, 18, 33, 34], [0x9a23a98987087281527063475134326, 0x8a23798a98907215728703451634326, 0xa994923876087281527063475134326, 0xa992384986807215725703451634326, 0xb423a98978087215727063451634732, 0x9aa9423087587215627063475143326, 0xa982493987218705625704351634326, 0x9aa9423087587370627154251634326, 0x9a84329587318770542716250634326, 0x78a2332a98978087215727063451634]),
  ([3, 21, 38, 41, 26, 12, 48], [0x198248205195783248574307463512, 0x198248205195783248574307463512, 0x198248205195783248574307463512, 0x198248205195783248574307463512, 0x2a9083a983259745075162438743512, 0x2a9083a983259745075162438743512, 0xaa3291a983257802549754308745132, 0xaa3291a983257802549754308745132, 0xb9a8290384329704575164238741352, 0xb9a8290384329704575164238741352, 0xb9a9388214327406259750438714532, 0xb9a9388214327406259750438714532, 0x9873342a05767804591476238714532, 0x1ba3017983258702545874307564132, 0x1ba3017983258702545874307564132, 0xa90319783254875085162437463512, 0xa90319783254875085162437463512, 0x1a82017983259702548574307465132, 0x1a82017983259702548574307465132, 0xa21909783255874085162437463512, 0xa21909783255874085162437463512, 0xba23b79a07657845091764238745132, 0xa2ba923509767804541876238714532])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored22_0 : checkPacking [5, 5, 3, 3, 3, 3, 3] reps22_0 = true := by decide +kernel

private def reps22_1 : List (List Nat × List Nat) := [
  ([19, 5, 38, 41, 10, 28, 48], [0x3292140587372084155874037563142, 0x3292140587372084155874037563142, 0x3292140587372084155874037563142, 0x3292140587372084155874037563142, 0x249a82a019359760478145238753142, 0x249a82a019359760478145238753142, 0x934983082a159702548574037561432, 0x934983082a159702548574037561432, 0x8a24920798355706475164238751342, 0x8a24920798355706475164238751342, 0x3a94329821755706248570437516432, 0x3a94329821755706248570437516432, 0x8231307a25918702545874037564132, 0x8231307a25918702545874037564132, 0xa982183a04659760474165238754132, 0x2b0ba29091359870487145237563142, 0x2b0ba29091359870487145237563142, 0xa319a27029158702545874037561432, 0xa319a27029158702545874037561432, 0x8a32109a27905874087145237563142, 0x8a32109a27905874087145237563142, 0xa983072a40659574081465237561432, 0x2831072490765874084165237564132])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored22_1 : checkPacking [5, 5, 3, 3, 3, 3, 3] reps22_1 = true := by decide +kernel

private def reps22_2 : List (List Nat × List Nat) := [
  ([35, 5, 6, 9, 10, 60, 17, 18], [0x93b8a3207618529054751348741523, 0x193b32a808721569503471548740523, 0x1a3432789a98807251625703475134, 0x94a3082192706548159705438751432, 0x193a328997825175063475147460523, 0x94a3092182780541659750438715432, 0x93a327950898727504516347461523, 0x23a8993208685727054516348741523, 0x23a8328995821765063471548740523, 0xa903382182406574169705438741532, 0x1a38498237821765063447157460523, 0x9398273872706551468570437461532, 0xa938213082740641659740538715432, 0xa8a397288320764705516347461523, 0x93a9283762407681458470537561432, 0xa209a83702158241659705438751342, 0x1a28a98327835062514671547460523, 0xa298397702576214655870437561342, 0xa27a958287306214658470537561342, 0xa2a8319058271240659750348715432, 0xa28a97838325046516270547461523, 0xa2a9397876281204655870347561432, 0xa28a978357216204658570347461532])
]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem colored22_2 : checkPacking [5, 5, 3, 3, 3, 3, 3] reps22_2 = true := by decide +kernel


set_option maxRecDepth 8192 in
private def profile22 : OrbitData :=
  ⟨[5, 5, 3, 3, 3, 3, 3], reps22_0 ++ reps22_1 ++ reps22_2, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1754760),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (1, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (1, 1690248), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1754760), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1726088),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1717576), (0, 0), (0, 0),
    (0, 0), (0, 0), (2, 1692936), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1750280), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (2, 1660680), (0, 0), (2, 1653512), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1746696), (0, 0), (2, 1682184), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1718920),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1693832), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1751176), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (2, 1661128), (0, 0), (2, 1653064), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1747144), (0, 0),
    (2, 1681736), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (3, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1690248),
    (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1657544), (0, 0),
    (2, 1656648), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1754312), (0, 0), (2, 1688904), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (3, 1754760), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (2, 1718920), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1726088), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1714888),
    (0, 0), (2, 1713992), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1725640), (0, 0), (2, 1717576), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem moves22 : checkSteps profile22.sizes profile22.reps packTable profile22.steps = true :=
  by decide +kernel


private theorem colored22 : checkPacking profile22.sizes profile22.entries = true :=
  checkPacking_append (checkPacking_append (colored22_0) colored22_1) colored22_2


private def profiles : List OrbitData :=
  [profile0, profile1, profile2, profile3, profile4, profile5, profile6, profile7, profile8, profile9, profile10, profile11, profile12, profile13, profile14, profile15, profile16, profile17, profile18, profile19, profile20, profile21, profile22]

private theorem profiles_sizes : profiles.map OrbitData.sizes = sizeTable := by rfl

private theorem profiles_checked :
    profiles.all (fun d => checkSteps d.sizes d.reps packTable d.steps) = true := by
  change (checkSteps profile0.sizes profile0.reps packTable profile0.steps &&
    (checkSteps profile1.sizes profile1.reps packTable profile1.steps &&
    (checkSteps profile2.sizes profile2.reps packTable profile2.steps &&
    (checkSteps profile3.sizes profile3.reps packTable profile3.steps &&
    (checkSteps profile4.sizes profile4.reps packTable profile4.steps &&
    (checkSteps profile5.sizes profile5.reps packTable profile5.steps &&
    (checkSteps profile6.sizes profile6.reps packTable profile6.steps &&
    (checkSteps profile7.sizes profile7.reps packTable profile7.steps &&
    (checkSteps profile8.sizes profile8.reps packTable profile8.steps &&
    (checkSteps profile9.sizes profile9.reps packTable profile9.steps &&
    (checkSteps profile10.sizes profile10.reps packTable profile10.steps &&
    (checkSteps profile11.sizes profile11.reps packTable profile11.steps &&
    (checkSteps profile12.sizes profile12.reps packTable profile12.steps &&
    (checkSteps profile13.sizes profile13.reps packTable profile13.steps &&
    (checkSteps profile14.sizes profile14.reps packTable profile14.steps &&
    (checkSteps profile15.sizes profile15.reps packTable profile15.steps &&
    (checkSteps profile16.sizes profile16.reps packTable profile16.steps &&
    (checkSteps profile17.sizes profile17.reps packTable profile17.steps &&
    (checkSteps profile18.sizes profile18.reps packTable profile18.steps &&
    (checkSteps profile19.sizes profile19.reps packTable profile19.steps &&
    (checkSteps profile20.sizes profile20.reps packTable profile20.steps &&
    (checkSteps profile21.sizes profile21.reps packTable profile21.steps &&
    (checkSteps profile22.sizes profile22.reps packTable profile22.steps &&
    (true)))))))))))))))))))))))) = true
  rw [moves0, moves1, moves2, moves3, moves4, moves5, moves6, moves7, moves8, moves9, moves10, moves11, moves12, moves13, moves14, moves15, moves16, moves17, moves18, moves19, moves20, moves21, moves22] <;> rfl

private theorem profiles_colored : profiles.all (fun d => checkPacking d.sizes d.entries) = true := by
  change (checkPacking profile0.sizes profile0.entries &&
    (checkPacking profile1.sizes profile1.entries &&
    (checkPacking profile2.sizes profile2.entries &&
    (checkPacking profile3.sizes profile3.entries &&
    (checkPacking profile4.sizes profile4.entries &&
    (checkPacking profile5.sizes profile5.entries &&
    (checkPacking profile6.sizes profile6.entries &&
    (checkPacking profile7.sizes profile7.entries &&
    (checkPacking profile8.sizes profile8.entries &&
    (checkPacking profile9.sizes profile9.entries &&
    (checkPacking profile10.sizes profile10.entries &&
    (checkPacking profile11.sizes profile11.entries &&
    (checkPacking profile12.sizes profile12.entries &&
    (checkPacking profile13.sizes profile13.entries &&
    (checkPacking profile14.sizes profile14.entries &&
    (checkPacking profile15.sizes profile15.entries &&
    (checkPacking profile16.sizes profile16.entries &&
    (checkPacking profile17.sizes profile17.entries &&
    (checkPacking profile18.sizes profile18.entries &&
    (checkPacking profile19.sizes profile19.entries &&
    (checkPacking profile20.sizes profile20.entries &&
    (checkPacking profile21.sizes profile21.entries &&
    (checkPacking profile22.sizes profile22.entries &&
    (true)))))))))))))))))))))))) = true
  rw [colored0, colored1, colored2, colored3, colored4, colored5, colored6, colored7, colored8, colored9, colored10, colored11, colored12, colored13, colored14, colored15, colored16, colored17, colored18, colored19, colored20, colored21, colored22] <;> rfl

private theorem checked_profile {s : List Nat} (hs : s ∈ (allSizes 7).filter okSizes) :
    ∃ d : OrbitData, d.sizes = s ∧ checkSteps d.sizes d.reps packTable d.steps = true ∧
      checkPacking d.sizes d.entries = true := by
  rw [sizes_eq, ← profiles_sizes, List.mem_map] at hs
  obtain ⟨d,hd,rfl⟩ := hs
  exact ⟨d,rfl,List.all_eq_true.mp profiles_checked d hd,List.all_eq_true.mp profiles_colored d hd⟩

private theorem solve (R : Rows)
    (hcover : ∀ v, (R v).Nonempty)
    (hsize : ∀ i, 3 ≤ (column R i).card ∧ (column R i).card ≤ 5)
    (hlinear : ∀ v w, v ≠ w → (R v ∩ R w).card ≤ 1)
    (hlarge : ∃ i, 4 ≤ (column R i).card)
    (hpentads : (univ.filter fun i => (column R i).card = 5).card ≤ 2)
    (hexcess : (∑ i, ((column R i).card.choose 2 - 1)) ≤ 30)
    (hn : ¬ ∃ f : Col → Fin 5, ∀ i j, i ≠ j → meet R i j → f i ≠ f j) :
    Colorable (complete R) := by
  obtain ⟨e,he⟩ := good_with_clique R hcover hsize hlinear hlarge hpentads hexcess hn
  let S : Rows := fun v => (R v).map e.toEmbedding
  obtain ⟨f,hf,hs⟩ := sorted_core S he
  let T : Rows := fun v => (S v).map f.toEmbedding
  have ht : Good T := hf
  obtain ⟨p,hp,hpp⟩ := matrix_pack T ht
  obtain ⟨xs,hx,hxp⟩ := makeRows_complete T ht hpp
  have hs' := sizesOf_mem T ht hs
  obtain ⟨d,hd,hm,hc⟩ := checked_profile hs'
  rw [pack_eq] at hp
  obtain ⟨q,hq,w,hw,hmoved⟩ := checkSteps_sound hm hp (hd.symm ▸ hx)
  rw [hd] at hw
  obtain ⟨g,hg,hsizes,hnew⟩ := relabel_profile ht hw hpp hmoved
  let U : Rows := fun v => (T v).map g.toEmbedding
  obtain ⟨ys,hy,hyp⟩ := makeRows_complete U hg hnew
  obtain ⟨word,hcolor⟩ := checkPacking_sound hc hq (by rwa [hd, ← hsizes])
  have ht' := paint hyp hcolor
  rwa [show complete U = complete T from col_relabel T g,
    show complete T = complete S from col_relabel S f,
    show complete S = complete R from col_relabel R e] at ht'

end E19MatrixSeven

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro R h
  obtain ⟨hcover, hsize, _, _, hlin, hlarge, hpent, hex, hn⟩ := h
  exact E19MatrixSeven.solve R hcover hsize hlin hlarge hpent hex hn
