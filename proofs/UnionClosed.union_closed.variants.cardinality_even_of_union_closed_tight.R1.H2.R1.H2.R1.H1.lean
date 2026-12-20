import OMAReductions.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @para1lel
/-! Pair-row deletion, external fibers, and incomparable extensions in reduced tight families. -/

namespace UnionAtom
open Finset

/-- A nonempty row whose elements always occur together creates a tight column
with a least containing row. -/
theorem crossing (A : Finset (Finset ℕ))
    (hu : ∀ X∈A, ∀ Y∈A, X∪Y∈A)
    (hcap : ∀ j : ℕ, 2*(A.filter (fun X => j∈X)).card ≤ A.card)
    (hnoleast : ∀ j : ℕ, 2*(A.filter (fun X => j∈X)).card = A.card →
      ∀ S∈A, j∈S → ∃ T∈A, j∈T ∧ ¬S⊆T)
    {S : Finset ℕ} (hS : S∈A) (hne : S.Nonempty) :
    ∃ T∈A, (S∩T).Nonempty ∧ ¬ S⊆T := by
  classical
  by_contra! hbad
  obtain ⟨j,hj⟩ := hne
  have hall (X : Finset ℕ) (hX : X∈A) (hi : j∈X) : S⊆X :=
    hbad X hX ⟨j,mem_inter.mpr ⟨hj,hi⟩⟩
  have hdis (X : Finset ℕ) (hX : X∈A) (hi : j∉X) : Disjoint X S := by
    apply disjoint_left.mpr
    intro k hk hks
    exact hi (hbad X hX ⟨k,mem_inter.mpr ⟨hks,hk⟩⟩ hj)
  have cnt : (A.filter (fun X => j∉X)).card ≤ (A.filter (fun X => j∈X)).card := by
    apply card_le_card_of_injOn (fun X => X∪S)
    · intro X hX
      exact mem_filter.mpr ⟨hu X (mem_filter.mp hX).1 S hS,mem_union_right _ hj⟩
    · intro X hX Y hY he
      have h1 := hdis X (mem_filter.mp hX).1 (mem_filter.mp hX).2
      have h2 := hdis Y (mem_filter.mp hY).1 (mem_filter.mp hY).2
      ext k
      by_cases hk : k∈S
      · exact iff_of_false (fun h => disjoint_left.mp h1 h hk) (fun h => disjoint_left.mp h2 h hk)
      · have h := congrArg (fun U : Finset ℕ => k∈U) he
        simpa [hk] using Iff.of_eq h
  have ht : 2*(A.filter (fun X => j∈X)).card=A.card := by
    have h := card_filter_add_card_filter_not (s:=A) (fun X => j∈X)
    have := hcap j
    omega
  obtain ⟨T,hT,hjT,hST⟩ := hnoleast j ht S hS hj
  exact hST (hall T hT hjT)

/-- Every minimal nonempty row in such a family witnesses failure of intersection closure. -/
theorem minimal_not_inter {A : Finset (Finset ℕ)}
    (hu : ∀ X∈A, ∀ Y∈A, X∪Y∈A)
    (hc : ∀ j : ℕ, 2*(A.filter (fun X => j∈X)).card ≤ A.card)
    (hl : ∀ j : ℕ, 2*(A.filter (fun X => j∈X)).card = A.card →
      ∀ S∈A, j∈S → ∃ T∈A, j∈T ∧ ¬S⊆T)
    {S : Finset ℕ} (hS : S∈A) (h0 : S.Nonempty)
    (hmin : ∀ T∈A, T.Nonempty → ¬T ⊂ S) :
    ∃ T∈A, (S∩T).Nonempty ∧ S∩T∉A := by
  obtain ⟨T,hT,hn,hs⟩ := crossing A hu hc hl hS h0
  refine ⟨T,hT,hn,fun hi => hmin _ hi hn ?_⟩
  exact Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,fun he => hs (he ▸ inter_subset_right)⟩
end UnionAtom


namespace UnionPairTrace

private def trace (i k : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s \ {i, k}

private def slice (A : Finset (Finset ℕ)) (i k : ℕ) (a b : Bool) : Finset (Finset ℕ) :=
  (A.filter (fun s => decide (i ∈ s) = a)).filter (fun s => decide (k ∈ s) = b)

private def layer (A : Finset (Finset ℕ)) (i k : ℕ) (a b : Bool) : Finset (Finset ℕ) :=
  (slice A i k a b).image (trace i k)

/-- External traces of sets containing neither `i` nor `k`. -/
def D (A : Finset (Finset ℕ)) (i k : ℕ) : Finset (Finset ℕ) :=
  layer A i k false false

/-- External traces of sets containing `i` and omitting `k`. -/
def U (A : Finset (Finset ℕ)) (i k : ℕ) : Finset (Finset ℕ) :=
  layer A i k true false

/-- External traces of sets omitting `i` and containing `k`. -/
def V (A : Finset (Finset ℕ)) (i k : ℕ) : Finset (Finset ℕ) :=
  layer A i k false true

/-- External traces of sets containing both `i` and `k`. -/
def W (A : Finset (Finset ℕ)) (i k : ℕ) : Finset (Finset ℕ) :=
  layer A i k true true

/-- The number of members of `A` containing `j`. -/
def freq (A : Finset (Finset ℕ)) (j : ℕ) : ℕ :=
  (A.filter (fun s => j ∈ s)).card

variable {A : Finset (Finset ℕ)} {i k j : ℕ} {s t : Finset ℕ}

private def restore (i k : ℕ) (a b : Bool) (s : Finset ℕ) : Finset ℕ :=
  (if a then insert i else id) ((if b then insert k else id) s)

private theorem restore_trace {a b : Bool} (hik : i ≠ k)
    (hi : decide (i ∈ s) = a) (hk : decide (k ∈ s) = b) :
    restore i k a b (trace i k s) = s := by
  ext x
  by_cases hxi : x = i
  · subst x
    cases a <;> cases b <;> simp_all [restore, trace]
  by_cases hxk : x = k
  · subst x
    cases a <;> cases b <;> simp_all [restore, trace]
  cases a <;> cases b <;> simp [restore, trace, hxi, hxk]

private theorem mem_layer {a b : Bool} (hik : i ≠ k) :
    s ∈ layer A i k a b ↔ i ∉ s ∧ k ∉ s ∧ restore i k a b s ∈ A := by
  change s ∈ (slice A i k a b).image (trace i k) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨⟨htA, hi⟩, hk⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1,
      (Finset.mem_filter.mp ht).2
    exact ⟨by simp [trace], by simp [trace], (restore_trace hik hi hk).symm ▸ htA⟩
  · rintro ⟨hi, hk, hs⟩
    refine ⟨restore i k a b s, ?_, ?_⟩
    · cases a <;> cases b <;> simp [slice, restore, hi, hk, hik, Ne.symm hik] at hs ⊢ <;>
        exact hs
    · ext x
      by_cases hxi : x = i
      · subst x
        simp [trace, hi]
      by_cases hxk : x = k
      · subst x
        simp [trace, hk]
      cases a <;> cases b <;> simp [trace, restore, hxi, hxk]

private theorem trace_eq_self (hi : i ∉ s) (hk : k ∉ s) : trace i k s = s := by
  ext x
  simp only [trace, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨And.left, fun hx => ⟨hx, fun h => hi (h ▸ hx), fun h => hk (h ▸ hx)⟩⟩

@[simp] theorem mem_D : s ∈ D A i k ↔ i ∉ s ∧ k ∉ s ∧ s ∈ A := by
  change s ∈ (slice A i k false false).image (trace i k) ↔ _
  simp only [Finset.mem_image, slice, Finset.mem_filter, decide_eq_false_iff_not]
  constructor
  · rintro ⟨t, ⟨⟨ht, hi⟩, hk⟩, rfl⟩
    rw [trace_eq_self hi hk]
    exact ⟨hi, hk, ht⟩
  · rintro ⟨hi, hk, hs⟩
    exact ⟨s, ⟨⟨hs, hi⟩, hk⟩, trace_eq_self hi hk⟩

theorem mem_U (hik : i ≠ k) : s ∈ U A i k ↔ i ∉ s ∧ k ∉ s ∧ insert i s ∈ A := by
  simpa [U, restore] using (mem_layer (A := A) (s := s) (a := true) (b := false) hik)

theorem mem_V (hik : i ≠ k) : s ∈ V A i k ↔ i ∉ s ∧ k ∉ s ∧ insert k s ∈ A := by
  simpa [V, restore] using (mem_layer (A := A) (s := s) (a := false) (b := true) hik)

theorem mem_W (hik : i ≠ k) :
    s ∈ W A i k ↔ i ∉ s ∧ k ∉ s ∧ insert i (insert k s) ∈ A := by
  simpa [W, restore] using (mem_layer (A := A) (s := s) (a := true) (b := true) hik)

private theorem card_layer {a b : Bool} (hik : i ≠ k) :
    (layer A i k a b).card = (slice A i k a b).card := by
  apply Finset.card_image_of_injOn
  intro s hs t ht h
  obtain ⟨hs, hsk⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
  obtain ⟨ht, htk⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
  calc
    s = restore i k a b (trace i k s) :=
      (restore_trace hik (Finset.mem_filter.mp hs).2 hsk).symm
    _ = restore i k a b (trace i k t) := congrArg _ h
    _ = t := restore_trace hik (Finset.mem_filter.mp ht).2 htk

private theorem split_right (A : Finset (Finset ℕ)) {a : Bool} (hik : i ≠ k) :
    (layer A i k a false).card + (layer A i k a true).card =
      (A.filter (fun s => decide (i ∈ s) = a)).card := by
  rw [card_layer hik, card_layer hik]
  simpa [slice, Nat.add_comm] using
    (Finset.card_filter_add_card_filter_not
      (s := A.filter (fun s => decide (i ∈ s) = a)) (fun s => k ∈ s))

theorem card_without_left (hik : i ≠ k) :
    (A.filter (fun s => i ∉ s)).card = (D A i k).card + (V A i k).card := by
  simpa [D, V] using (split_right A (a := false) hik).symm

theorem freq_left (hik : i ≠ k) : freq A i = (U A i k).card + (W A i k).card := by
  simpa [freq, U, W] using (split_right A (a := true) hik).symm

private theorem layer_swap (A : Finset (Finset ℕ)) (i k : ℕ) (a b : Bool) :
    layer A i k a b = layer A k i b a := by
  have htrace : trace i k = trace k i := by
    funext s
    simp only [trace, Finset.pair_comm i k]
  simp only [layer, slice, htrace, Finset.filter_comm (fun s : Finset ℕ => decide (i ∈ s) = a)
    (fun s : Finset ℕ => decide (k ∈ s) = b)]

theorem freq_right (hik : i ≠ k) : freq A k = (V A i k).card + (W A i k).card := by
  simpa only [U, V, W, layer_swap A k i] using (freq_left (A := A) hik.symm)

theorem card_eq (hik : i ≠ k) :
    A.card = (D A i k).card + (U A i k).card + (V A i k).card + (W A i k).card := by
  have h := Finset.card_filter_add_card_filter_not (s := A) (fun s => i ∈ s)
  change freq A i + (A.filter (fun s => i ∉ s)).card = A.card at h
  rw [freq_left hik, card_without_left hik] at h
  omega

private theorem layer_filter_of_ne (hji : j ≠ i) (hjk : j ≠ k) (a b : Bool) :
    layer (A.filter (fun s => j ∈ s)) i k a b =
      (layer A i k a b).filter (fun s => j ∈ s) := by
  ext x
  simp only [layer, slice, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨y, ⟨⟨⟨hyA, hyj⟩, hyi⟩, hyk⟩, rfl⟩
    exact ⟨⟨y, ⟨⟨hyA, hyi⟩, hyk⟩, rfl⟩, by simpa [trace, hji, hjk] using hyj⟩
  · rintro ⟨⟨y, ⟨⟨hyA, hyi⟩, hyk⟩, rfl⟩, hyj⟩
    exact ⟨y, ⟨⟨⟨hyA, by simpa [trace, hji, hjk] using hyj⟩, hyi⟩, hyk⟩, rfl⟩

theorem freq_of_ne (hik : i ≠ k) (hji : j ≠ i) (hjk : j ≠ k) :
    freq A j = freq (D A i k) j + freq (U A i k) j + freq (V A i k) j + freq (W A i k) j := by
  simpa only [D, U, V, W, freq, layer_filter_of_ne hji hjk] using
    (card_eq (A := A.filter (fun s => j ∈ s)) hik)

theorem freq_without_left (hik : i ≠ k) (hji : j ≠ i) (hjk : j ≠ k) :
    freq (A.filter (fun s => i ∉ s)) j = freq (D A i k) j + freq (V A i k) j := by
  unfold freq
  rw [Finset.filter_comm (fun s : Finset ℕ => i ∉ s) (fun s => j ∈ s)]
  simpa only [D, V, layer_filter_of_ne hji hjk] using
    (card_without_left (A := A.filter (fun s => j ∈ s)) hik)

@[simp] theorem freq_without_left_self : freq (A.filter (fun s => i ∉ s)) i = 0 := by
  simp [freq, Finset.filter_filter]

theorem freq_without_left_right (hik : i ≠ k) :
    freq (A.filter (fun s => i ∉ s)) k = (V A i k).card := by
  simpa [freq, slice, V] using (card_layer (A := A) (a := false) (b := true) hik).symm

variable (hunion : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
include hunion

private theorem layer_subset_W (hik : i ≠ k) (hpair : ({i, k} : Finset ℕ) ∈ A) (a b : Bool) :
    layer A i k a b ⊆ W A i k := by
  intro s hs
  obtain ⟨hi, hk, hsA⟩ := (mem_layer hik).mp hs
  refine (mem_W hik).mpr ⟨hi, hk, ?_⟩
  have heq : restore i k a b s ∪ {i, k} = insert i (insert k s) := by
    ext x
    cases a <;> cases b <;> simp [restore]
  rw [← heq]
  exact hunion _ hsA _ hpair

variable (hik : i ≠ k) (hpair : ({i, k} : Finset ℕ) ∈ A)
variable (hfreq : ∀ j : ℕ, 2 * freq A j ≤ A.card)
include hik

section
include hpair hfreq

/-- The two opposite layers coincide when neither element of the pair exceeds half frequency. -/
theorem D_eq_W : D A i k = W A i k := by
  have hsubset : D A i k ⊆ W A i k := layer_subset_W hunion hik hpair false false
  apply Finset.eq_of_subset_of_card_le hsubset
  have hi := hfreq i
  have hk := hfreq k
  rw [freq_left hik] at hi
  rw [freq_right hik] at hk
  have hcard := card_eq (A := A) hik
  omega

theorem card_U_eq_card_V : (U A i k).card = (V A i k).card := by
  have hi := hfreq i
  have hk := hfreq k
  rw [freq_left hik] at hi
  rw [freq_right hik] at hk
  have hcard := card_eq (A := A) hik
  rw [D_eq_W hunion hik hpair hfreq] at hcard
  omega

theorem U_subset_D : U A i k ⊆ D A i k := by
  rw [D_eq_W hunion hik hpair hfreq]
  exact layer_subset_W hunion hik hpair true false

theorem V_subset_D : V A i k ⊆ D A i k := by
  rw [D_eq_W hunion hik hpair hfreq]
  exact layer_subset_W hunion hik hpair false true

end

/-- Within `D`, a superset of a member of `U` belongs to `U`. -/
theorem U_upper (hs : s ∈ U A i k) (ht : t ∈ D A i k) (hst : s ⊆ t) : t ∈ U A i k := by
  obtain ⟨_, _, hsA⟩ := (mem_U hik).mp hs
  obtain ⟨hti, htk, htA⟩ := mem_D.mp ht
  refine (mem_U hik).mpr ⟨hti, htk, ?_⟩
  simpa only [Finset.insert_union, Finset.union_eq_right.mpr hst] using hunion _ hsA _ htA

/-- Within `D`, a superset of a member of `V` belongs to `V`. -/
theorem V_upper (hs : s ∈ V A i k) (ht : t ∈ D A i k) (hst : s ⊆ t) : t ∈ V A i k := by
  obtain ⟨_, _, hsA⟩ := (mem_V hik).mp hs
  obtain ⟨hti, htk, htA⟩ := mem_D.mp ht
  refine (mem_V hik).mpr ⟨hti, htk, ?_⟩
  simpa only [Finset.insert_union, Finset.union_eq_right.mpr hst] using hunion _ hsA _ htA

end UnionPairTrace


namespace UnionPairObstruction

open scoped symmDiff

variable {α : Type*} [DecidableEq α]
variable {D U V : Finset (Finset α)} {j : α}

/-- The number of members of a family that contain `j`. -/
def freq (U : Finset (Finset α)) (j : α) : ℕ :=
  (U.filter (fun x ↦ j ∈ x)).card

/-- Upward closure relative to the ambient family `D`. -/
def IsUpper (D U : Finset (Finset α)) : Prop :=
  ∀ ⦃x y⦄, x ∈ U → y ∈ D → x ⊆ y → y ∈ U

/-- Opposite exclusive members of upper ideals are incomparable. -/
theorem incomparable_of_mem_sdiff (hUD : U ⊆ D) (hVD : V ⊆ D)
    (hU : IsUpper D U) (hV : IsUpper D V) {u v : Finset α}
    (hu : u ∈ U \ V) (hv : v ∈ V \ U) : ¬ u ⊆ v ∧ ¬ v ⊆ u := by
  obtain ⟨huU, huV⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hvV, hvU⟩ := Finset.mem_sdiff.mp hv
  exact ⟨fun huv ↦ hvU (hU huU (hVD hvV) huv), fun hvu ↦ huV (hV hvV (hUD huU) hvu)⟩

private theorem filter_card_sub_le_card_filter_sdiff {β : Type*} [DecidableEq β]
    (S T : Finset β) (p : β → Prop) [DecidablePred p] :
    (T.filter p).card - (S.filter p).card ≤ ((T \ S).filter p).card := by
  have h : T.filter p \ S.filter p = (T \ S).filter p := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  rw [← h]
  exact Finset.le_card_sdiff _ _

/-- A frequency excess in `V` accounts for at least that many members on each exclusive side,
with `j` absent on the `U` side and present on the `V` side. -/
theorem freq_sub_le_card_exclusive_filters (hcard : U.card = V.card) :
    freq V j - freq U j ≤ ((U \ V).filter (fun u ↦ j ∉ u)).card ∧
    freq V j - freq U j ≤ ((V \ U).filter (fun v ↦ j ∈ v)).card := by
  refine ⟨?_, filter_card_sub_le_card_filter_sdiff U V (fun v ↦ j ∈ v)⟩
  have hU := Finset.card_filter_add_card_filter_not (s := U) (fun u ↦ j ∈ u)
  have hV := Finset.card_filter_add_card_filter_not (s := V) (fun v ↦ j ∈ v)
  have hdiff : freq V j - freq U j =
      (U.filter (fun u ↦ j ∉ u)).card - (V.filter (fun v ↦ j ∉ v)).card := by
    unfold freq
    omega
  rw [hdiff]
  exact filter_card_sub_le_card_filter_sdiff V U (fun u ↦ j ∉ u)

/-- Match the frequency excess in `V` to pairwise disjoint opposite-exclusive pairs.
Every set on the `U` side is incomparable with every set on the `V` side. -/
theorem exists_disjoint_pairs_of_freq_sub (hcard : U.card = V.card)
    (hUD : U ⊆ D) (hVD : V ⊆ D) (hU : IsUpper D U) (hV : IsUpper D V) :
    ∃ u v : Fin (freq V j - freq U j) ↪ Finset α,
      (∀ a, u a ∈ U \ V ∧ j ∉ u a) ∧ (∀ b, v b ∈ V \ U ∧ j ∈ v b) ∧
      ∀ a b, ¬ u a ⊆ v b ∧ ¬ v b ⊆ u a := by
  let L := (U \ V).filter (fun u ↦ j ∉ u)
  let R := (V \ U).filter (fun v ↦ j ∈ v)
  obtain ⟨hL, hR⟩ := freq_sub_le_card_exclusive_filters (j := j) hcard
  let u := (Fin.castLEEmb hL).trans L.equivFin.symm.toEmbedding
  let v := (Fin.castLEEmb hR).trans R.equivFin.symm.toEmbedding
  refine ⟨u.trans (Function.Embedding.subtype _), v.trans (Function.Embedding.subtype _),
    fun a ↦ Finset.mem_filter.mp (u a).property, fun b ↦ Finset.mem_filter.mp (v b).property, ?_⟩
  intro a b
  exact incomparable_of_mem_sdiff hUD hVD hU hV
    (Finset.mem_filter.mp (u a).property).1 (Finset.mem_filter.mp (v b).property).1

/-- Index disjoint pairs by the absolute frequency discrepancy. Each pair has exactly one
member containing `j`, and members from opposite sides are incomparable. -/
theorem exists_disjoint_pairs_of_freq_dist (hcard : U.card = V.card)
    (hUD : U ⊆ D) (hVD : V ⊆ D) (hU : IsUpper D U) (hV : IsUpper D V) :
    ∃ u v : Fin (Nat.dist (freq U j) (freq V j)) ↪ Finset α,
      (∀ a, u a ∈ U \ V ∧ v a ∈ V \ U ∧ (j ∈ u a ↔ j ∉ v a)) ∧
      ∀ a b, ¬ u a ⊆ v b ∧ ¬ v b ⊆ u a := by
  rcases le_total (freq U j) (freq V j) with hj | hj
  · rw [Nat.dist_eq_sub_of_le hj]
    obtain ⟨u, v, hu, hv, huv⟩ := exists_disjoint_pairs_of_freq_sub (j := j) hcard hUD hVD hU hV
    exact ⟨u, v, fun a ↦ ⟨(hu a).1, (hv a).1,
      ⟨fun hx ↦ ((hu a).2 hx).elim, fun hx ↦ (hx (hv a).2).elim⟩⟩, huv⟩
  · rw [Nat.dist_eq_sub_of_le_right hj]
    obtain ⟨v, u, hv, hu, hvu⟩ :=
      exists_disjoint_pairs_of_freq_sub (j := j) hcard.symm hVD hUD hV hU
    exact ⟨u, v, fun a ↦ ⟨(hu a).1, (hv a).1, ⟨fun _ ↦ (hv a).2, fun _ ↦ (hu a).2⟩⟩,
      fun a b ↦ ⟨(hvu b a).2, (hvu b a).1⟩⟩

/-- A strict frequency excess gives an incomparable pair with `j` on the higher-frequency side. -/
theorem exists_opposite_witnesses_of_freq_lt (hcard : U.card = V.card)
    (hUD : U ⊆ D) (hVD : V ⊆ D) (hU : IsUpper D U) (hV : IsUpper D V)
    (hj : freq U j < freq V j) :
    ∃ u ∈ U \ V, ∃ v ∈ V \ U, j ∉ u ∧ j ∈ v ∧ ¬ u ⊆ v ∧ ¬ v ⊆ u := by
  obtain ⟨u, v, hu, hv, huv⟩ := exists_disjoint_pairs_of_freq_sub (j := j) hcard hUD hVD hU hV
  let a : Fin (freq V j - freq U j) := ⟨0, Nat.sub_pos_of_lt hj⟩
  exact ⟨u a, (hu a).1, v a, (hv a).1, (hu a).2, (hv a).2, huv a a⟩

/-- Different frequencies give incomparable opposite-exclusive witnesses with opposite
membership of `j`. -/
theorem exists_opposite_witnesses_of_freq_ne (hcard : U.card = V.card)
    (hUD : U ⊆ D) (hVD : V ⊆ D) (hU : IsUpper D U) (hV : IsUpper D V)
    (hj : freq U j ≠ freq V j) :
    ∃ u ∈ U \ V, ∃ v ∈ V \ U, (j ∈ u ↔ j ∉ v) ∧ ¬ u ⊆ v ∧ ¬ v ⊆ u := by
  obtain ⟨u, v, hm, huv⟩ := exists_disjoint_pairs_of_freq_dist (j := j) hcard hUD hVD hU hV
  let a : Fin (Nat.dist (freq U j) (freq V j)) := ⟨0, Nat.dist_pos_of_ne hj⟩
  exact ⟨u a, (hm a).1, v a, (hm a).2.1, (hm a).2.2, huv a a⟩

/-- Equal cardinalities force the symmetric difference to contain at least twice the
absolute frequency discrepancy, for each `j`. -/
theorem twice_freq_dist_le_card_symmDiff (hcard : U.card = V.card) :
    2 * Nat.dist (freq U j) (freq V j) ≤ (U ∆ V).card := by
  have hdisj : Disjoint (U \ V) (V \ U) :=
    Finset.sdiff_disjoint.mono_right Finset.sdiff_subset
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj,
    ← Finset.card_sdiff_comm hcard]
  have h₁ := (freq_sub_le_card_exclusive_filters (j := j) hcard).1.trans
    (Finset.card_le_card (Finset.filter_subset _ _))
  have h₂ := (freq_sub_le_card_exclusive_filters (j := j) hcard.symm).2.trans
    (Finset.card_le_card (Finset.filter_subset _ _))
  unfold Nat.dist
  omega

end UnionPairObstruction


namespace UnionPairBudget

/-- The deficit in the other half must offset both copies of the excess in the
conditioned half and any slack in the global frequency cap. -/
theorem imbalance {d u dj uj vj : ℕ}
    (cap : 2*(2*dj+uj+vj) ≤ 2*(d+u)) (majority : d+u ≤ 2*(dj+vj)) :
    (2*(dj+vj) - (d+u)) + (d+u - (2*dj+uj+vj)) ≤ vj-uj := by omega

/-- Under the cap, equal or reversed conditional counts suffice. -/
theorem conditioned {d u dj uj vj : ℕ}
    (cap : 2*(2*dj+uj+vj) ≤ 2*(d+u)) (h : vj≤uj) :
    2*(dj+vj) ≤ d+u := by omega
end UnionPairBudget


namespace UnionPairResult
open UnionPairTrace
variable {A : Finset (Finset ℕ)} {i k j : ℕ}
variable (hu : ∀ X∈A, ∀ Y∈A, X∪Y∈A) (hik : i≠k) (hp : ({i,k} : Finset ℕ)∈A)
variable (hc : ∀ j, 2*freq A j ≤ A.card)
include hu hik hp hc

/-- A strict conditioned majority yields a matching of opposite, incomparable
traces. The matching also pays for any slack in the global frequency cap. -/
theorem surplus_matching (hji : j≠i) (hjk : j≠k) :
    let B := A.filter (fun s => i∉s)
    let excess := 2*freq B j - B.card
    let slack := B.card - freq A j
    B.card ≤ 2*freq B j →
    ∃ u v : Fin (excess+slack) ↪ Finset ℕ,
      (∀ a, u a ∈ U A i k \ V A i k ∧ j ∉ u a) ∧
      (∀ a, v a ∈ V A i k \ U A i k ∧ j ∈ v a) ∧
      ∀ a b, ¬ u a ⊆ v b ∧ ¬ v b ⊆ u a := by
  dsimp only
  intro hmaj
  have he := D_eq_W hu hik hp hc
  have huv := card_U_eq_card_V hu hik hp hc
  have htotal := card_eq (A:=A) hik
  have hfj := freq_of_ne (A:=A) hik hji hjk
  have hbj := freq_without_left (A:=A) hik hji hjk
  have hb := card_without_left (A:=A) hik
  rw [←he] at htotal hfj
  have hcap := hc j
  obtain ⟨u,v,hu',hv',hcross⟩ := UnionPairObstruction.exists_disjoint_pairs_of_freq_sub (j:=j) huv
    (U_subset_D hu hik hp hc) (V_subset_D hu hik hp hc)
    (fun _ _ => U_upper hu hik) (fun _ _ => V_upper hu hik)
  have hle : 2*freq (A.filter (fun s => i∉s)) j - (A.filter (fun s => i∉s)).card +
      ((A.filter (fun s => i∉s)).card - freq A j) ≤
      UnionPairObstruction.freq (V A i k) j - UnionPairObstruction.freq (U A i k) j := by
    change _ ≤ freq (V A i k) j - freq (U A i k) j
    omega
  let e := Fin.castLEEmb hle
  exact ⟨e.trans u,e.trans v,fun a => hu' (e a),fun a => hv' (e a),fun a b => hcross (e a) (e b)⟩

/-- Comparable middle layers imply the desired bound for every coordinate. -/
theorem conditioned_of_comparable (h : U A i k ⊆ V A i k ∨ V A i k ⊆ U A i k) (j : ℕ) :
    2*freq (A.filter (fun s => i∉s)) j ≤ (A.filter (fun s => i∉s)).card := by
  have hcuv := card_U_eq_card_V hu hik hp hc
  have huv : U A i k = V A i k := h.elim (fun h => Finset.eq_of_subset_of_card_le h hcuv.ge)
    (fun h => (Finset.eq_of_subset_of_card_le h hcuv.le).symm)
  by_cases hj : j=i
  · subst j
    simp [freq,Finset.filter_filter]
  by_cases hk : j=k
  · subst j
    rw [freq_without_left_right hik,card_without_left hik]
    have := Finset.card_le_card (V_subset_D hu hik hp hc)
    omega
  have htot := card_eq (A:=A) hik
  have hf := freq_of_ne (A:=A) hik hj hk
  have he := D_eq_W hu hik hp hc
  rw [←he,huv] at htot hf
  rw [freq_without_left hik hj hk,card_without_left hik]
  have := hc j
  omega
end UnionPairResult

namespace UnionPairResult
open UnionPairTrace Finset

theorem witness {A : Finset (Finset ℕ)} {i k j : ℕ}
    (hu : ∀ X∈A, ∀ Y∈A, X∪Y∈A) (hc : ∀ j, 2*freq A j ≤ A.card)
    (hik : i≠k) (hp : ({i,k} : Finset ℕ)∈A)
    (hb : (A.filter (fun S => i∉S)).card < 2*freq (A.filter (fun S => i∉S)) j) :
    j≠i ∧ j≠k ∧ ∃ X∈A, ∃ Y∈A, i∉X ∧ k∉X ∧ i∉Y ∧ k∉Y ∧ j∉X ∧ j∈Y ∧
      insert i X ∈ A ∧ insert k X ∉ A ∧ insert k Y ∈ A ∧ insert i Y ∉ A ∧ ¬X⊆Y ∧ ¬Y⊆X := by
  have hji : j≠i := by rintro rfl; simp [freq,filter_filter] at hb
  have hjk : j≠k := by
    rintro rfl
    rw [freq_without_left_right hik,card_without_left hik] at hb
    have := card_le_card (V_subset_D hu hik hp hc)
    omega
  refine ⟨hji,hjk,?_⟩
  obtain ⟨u,v,hU,hV,hcross⟩ := surplus_matching hu hik hp hc hji hjk hb.le
  let a : Fin _ := ⟨0,show 0 < 2*freq (A.filter (fun S => i∉S)) j - (A.filter (fun S => i∉S)).card + ((A.filter (fun S => i∉S)).card - freq A j) by omega⟩
  obtain ⟨hu',hjX⟩ := hU a
  obtain ⟨hv',hjY⟩ := hV a
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hu'
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hv'
  obtain ⟨hxi,hxk,hxA⟩ := (mem_U hik).mp hx
  obtain ⟨hyi,hyk,hyA⟩ := (mem_V hik).mp hy
  exact ⟨u a,(mem_D.mp (U_subset_D hu hik hp hc hx)).2.2,v a,(mem_D.mp (V_subset_D hu hik hp hc hy)).2.2,
    hxi,hxk,hyi,hyk,hjX,hjY,hxA,fun h => hx' ((mem_V hik).mpr ⟨hxi,hxk,h⟩),hyA,
    fun h => hy' ((mem_U hik).mpr ⟨hyi,hyk,h⟩),hcross a a⟩
end UnionPairResult


namespace UnionPairDelete

open UnionPairTrace

variable {A : Finset (Finset ℕ)}
variable (hunion : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
variable (hcap : ∀ j : ℕ, 2 * freq A j ≤ A.card)
include hunion hcap

/-- Deleting a two-element member from any member preserves membership in `A`. -/
theorem delete_pair {P X : Finset ℕ} (hP : P ∈ A) (hPcard : P.card = 2) (hX : X ∈ A) :
    X \ P ∈ A := by
  obtain ⟨i, k, hik, rfl⟩ := Finset.card_eq_two.mp hPcard
  have hw : X \ {i, k} ∈ W A i k := by
    refine (mem_W hik).mpr ⟨by simp, by simp, ?_⟩
    convert hunion X hX {i, k} hP using 1
    ext x
    by_cases hxi : x = i
    · simp [hxi]
    by_cases hxk : x = k
    · simp [hxk]
    simp [hxi, hxk]
  rw [← D_eq_W hunion hik hP hcap] at hw
  exact (mem_D.mp hw).2.2

/-- The union of any finite family of two-element members can be deleted from a member. -/
theorem delete_pair_union {B : Finset (Finset ℕ)} (hB : ∀ P ∈ B, P ∈ A ∧ P.card = 2)
    {X : Finset ℕ} (hX : X ∈ A) : X \ B.biUnion id ∈ A := by
  induction B using Finset.induction_on generalizing X with
  | empty => simpa using hX
  | insert P B _ ih =>
    obtain ⟨hP, hPcard⟩ := hB P (Finset.mem_insert_self P B)
    have hB' : ∀ Q ∈ B, Q ∈ A ∧ Q.card = 2 :=
      fun Q hQ => hB Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.biUnion_insert, id_eq]
    have hdiff : X \ (P ∪ B.biUnion id) = (X \ P) \ B.biUnion id := by
      ext j
      simp [and_assoc]
    rw [hdiff]
    exact ih hB' (delete_pair hunion hcap hP hPcard hX)

/-- Projecting outside a union of two-element members gives the subfamily disjoint from that union. -/
theorem project_pair_union_eq_filter {B : Finset (Finset ℕ)}
    (hB : ∀ P ∈ B, P ∈ A ∧ P.card = 2) :
    A.image (fun X => X \ B.biUnion id) = A.filter (fun X => Disjoint X (B.biUnion id)) := by
  ext X
  constructor
  · intro hX
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
    exact Finset.mem_filter.mpr
      ⟨delete_pair_union hunion hcap hB hY, Finset.disjoint_sdiff.symm⟩
  · intro hX
    obtain ⟨hXA, hd⟩ := Finset.mem_filter.mp hX
    exact Finset.mem_image.mpr ⟨X, hXA, Finset.sdiff_eq_self_iff_disjoint.mpr hd⟩

omit hunion hcap in
/-- Deleting a region disjoint from `S` preserves its intersection with any row. -/
theorem inter_delete_eq {S T P : Finset ℕ} (hSP : Disjoint S P) : S ∩ (T \ P) = S ∩ T := by
  ext j
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Finset.disjoint_left.mp hSP h.1⟩⟩

/-- A row crossing a nonempty external member can itself be projected to the exterior. -/
theorem projected_crosses {B : Finset (Finset ℕ)} (hB : ∀ P ∈ B, P ∈ A ∧ P.card = 2)
    (hcross : ∀ S ∈ A, S.Nonempty → ∃ T ∈ A, (S ∩ T).Nonempty ∧ ¬ S ⊆ T)
    {S : Finset ℕ} (hS : S ∈ A.image (fun X => X \ B.biUnion id)) (hne : S.Nonempty) :
    ∃ T ∈ A.image (fun X => X \ B.biUnion id), (S ∩ T).Nonempty ∧ ¬ S ⊆ T := by
  rw [project_pair_union_eq_filter hunion hcap hB] at hS
  obtain ⟨hSA, hdisj⟩ := Finset.mem_filter.mp hS
  obtain ⟨T, hTA, hint, hns⟩ := hcross S hSA hne
  refine ⟨T \ B.biUnion id, Finset.mem_image.mpr ⟨T, hTA, rfl⟩, ?_, ?_⟩
  · rwa [inter_delete_eq hdisj]
  · exact fun h => hns (h.trans Finset.sdiff_subset)

/-- In the exterior family every nonempty member has a nonempty proper intersection. -/
theorem projected_no_stable_intersection {B : Finset (Finset ℕ)}
    (hB : ∀ P ∈ B, P ∈ A ∧ P.card = 2)
    (hcross : ∀ S ∈ A, S.Nonempty → ∃ T ∈ A, (S ∩ T).Nonempty ∧ ¬ S ⊆ T)
    {S : Finset ℕ} (hS : S ∈ A.image (fun X => X \ B.biUnion id)) (hne : S.Nonempty) :
    ∃ T ∈ A.image (fun X => X \ B.biUnion id), S ∩ T ≠ ∅ ∧ S ∩ T ≠ S := by
  obtain ⟨T, hT, hn, hp⟩ := projected_crosses hunion hcap hB hcross hS hne
  exact ⟨T, hT, hn.ne_empty, fun h => hp (Finset.inter_eq_left.mp h)⟩

end UnionPairDelete


namespace UnionPairMatching

variable {α : Type*}
variable {A : Finset (Finset α)} {P Q S : Finset α}

/-- The two-element members of the family. -/
def pairRows (A : Finset (Finset α)) : Finset (Finset α) :=
  A.filter (fun P ↦ P.card = 2)

@[simp] theorem mem_pairRows : P ∈ pairRows A ↔ P ∈ A ∧ P.card = 2 :=
  Finset.mem_filter

variable [DecidableEq α]

/-- The elements covered by two-element members of the family. -/
def pairSupport (A : Finset (Finset α)) : Finset α :=
  (pairRows A).biUnion id

/-- Deleting any two-element member from any member leaves a member. -/
def PairDeletionClosed (A : Finset (Finset α)) : Prop :=
  ∀ P ∈ A, P.card = 2 → ∀ S ∈ A, S \ P ∈ A

/-- Distinct two-element members are disjoint when deletion is allowed and singletons are absent. -/
theorem disjoint_of_mem_pairRows (hdel : PairDeletionClosed A)
    (hno : ∀ S ∈ A, S.card ≠ 1) (hP : P ∈ pairRows A) (hQ : Q ∈ pairRows A)
    (hne : P ≠ Q) : Disjoint P Q := by
  obtain ⟨hPA, hPc⟩ := mem_pairRows.mp hP
  obtain ⟨hQA, hQc⟩ := mem_pairRows.mp hQ
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hInter
  have hpos : 0 < (P ∩ Q).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hInter)
  have hlt : (P ∩ Q).card < P.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩)
    intro heq
    exact hne (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.mp heq) (hQc.trans hPc.symm).le)
  have hpartition := Finset.card_sdiff_add_card_inter P Q
  exact hno _ (hdel Q hQA hQc P hPA) (by omega)

/-- Any subfamily of the two-element members can be deleted from a member. -/
theorem sdiff_biUnion_mem (hdel : PairDeletionClosed A) (hS : S ∈ A)
    {B : Finset (Finset α)} (hB : B ⊆ pairRows A) : S \ B.biUnion id ∈ A := by
  induction B using Finset.induction_on with
  | empty => simpa using hS
  | insert P B _ ih =>
    have hP := mem_pairRows.mp (hB (Finset.mem_insert_self P B))
    have hRest : S \ B.biUnion id ∈ A := ih (fun Q hQ ↦ hB (Finset.mem_insert_of_mem hQ))
    have hStep := hdel P hP.1 hP.2 _ hRest
    simpa only [Finset.biUnion_insert, id_eq, sdiff_sdiff_left, Finset.sup_eq_union,
      Finset.union_comm (B.biUnion id) P] using hStep

/-- Deleting all elements in two-element members leaves a member. -/
theorem sdiff_pairSupport_mem (hdel : PairDeletionClosed A) (hS : S ∈ A) :
    S \ pairSupport A ∈ A :=
  sdiff_biUnion_mem hdel hS (fun _ h ↦ h)

/-- Any nonempty member outside the pair support has at least three elements. -/
theorem three_le_card_of_disjoint_pairSupport (hno : ∀ S ∈ A, S.card ≠ 1)
    (hS : S ∈ A) (hne : S.Nonempty) (houtside : Disjoint S (pairSupport A)) :
    3 ≤ S.card := by
  have hpos := Finset.card_pos.mpr hne
  have hnotOne := hno S hS
  have hnotTwo : S.card ≠ 2 := by
    intro hc
    have hsubset : S ⊆ pairSupport A :=
      Finset.subset_biUnion_of_mem id (mem_pairRows.mpr ⟨hS, hc⟩)
    obtain ⟨x, hx⟩ := hne
    exact Finset.disjoint_left.mp houtside hx (hsubset hx)
  omega

/-- If `S` meets a two-element member in exactly one element, deleting the entire pair support
leaves a member of size at least three. -/
theorem three_le_card_sdiff_pairSupport_of_split (hdel : PairDeletionClosed A)
    (hno : ∀ S ∈ A, S.card ≠ 1) (hP : P ∈ pairRows A) (hS : S ∈ A)
    (hsplit : (S ∩ P).card = 1) : 3 ≤ (S \ pairSupport A).card := by
  let otherSupport := ((pairRows A).erase P).biUnion id
  have hT : S \ otherSupport ∈ A := sdiff_biUnion_mem hdel hS (Finset.erase_subset _ _)
  have hDisjoint : Disjoint P otherSupport := by
    rw [Finset.disjoint_left]
    intro x hx hcover
    obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.mp hcover
    obtain ⟨hne, hQ⟩ := Finset.mem_erase.mp hQ
    exact Finset.disjoint_left.mp (disjoint_of_mem_pairRows hdel hno hP hQ hne.symm) hx hxQ
  have hInter : (S \ otherSupport) ∩ P = S ∩ P := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
      fun h ↦ ⟨⟨h.1, Finset.disjoint_left.mp hDisjoint h.2⟩, h.2⟩⟩
  have hCover : pairSupport A = P ∪ otherSupport := by
    calc
      pairSupport A = (insert P ((pairRows A).erase P)).biUnion id := by
        rw [Finset.insert_erase hP]
        rfl
      _ = P ∪ otherSupport := Finset.biUnion_insert
  have hRest : (S \ pairSupport A).Nonempty := by
    by_contra hEmpty
    have hEq := Finset.not_nonempty_iff_eq_empty.mp hEmpty
    rw [hCover, Finset.union_comm, ← Finset.sup_eq_union, ← sdiff_sdiff_left,
      Finset.sdiff_eq_empty_iff_subset] at hEq
    rw [Finset.inter_eq_left.mpr hEq] at hInter
    exact hno _ hT ((congrArg Finset.card hInter).trans hsplit)
  exact three_le_card_of_disjoint_pairSupport hno (sdiff_pairSupport_mem hdel hS) hRest
    Finset.sdiff_disjoint

/-- A split two-element member forces a member of size at least three outside the pair support. -/
theorem exists_external_of_split (hdel : PairDeletionClosed A) (hno : ∀ S ∈ A, S.card ≠ 1)
    (hP : P ∈ pairRows A) (hS : S ∈ A) (hsplit : (S ∩ P).card = 1) :
    ∃ R ∈ A, Disjoint R (pairSupport A) ∧ 3 ≤ R.card :=
  ⟨S \ pairSupport A, sdiff_pairSupport_mem hdel hS, Finset.sdiff_disjoint,
    three_le_card_sdiff_pairSupport_of_split hdel hno hP hS hsplit⟩

/-- Either there is a member of size at least three outside the pair support, or every member
is the union of the two-element members it contains. -/
theorem exists_external_or_all_rows_unions (hdel : PairDeletionClosed A)
    (hno : ∀ S ∈ A, S.card ≠ 1) :
    (∃ R ∈ A, Disjoint R (pairSupport A) ∧ 3 ≤ R.card) ∨
    ∀ S ∈ A, S = ((pairRows A).filter (fun P ↦ P ⊆ S)).biUnion id := by
  by_cases hexternal : ∃ R ∈ A, Disjoint R (pairSupport A) ∧ 3 ≤ R.card
  · exact Or.inl hexternal
  · refine Or.inr (fun S hS ↦ Finset.Subset.antisymm ?_ ?_)
    · have hSS : S ⊆ pairSupport A := by
        by_contra h
        have hRest : (S \ pairSupport A).Nonempty := Finset.sdiff_nonempty.mpr h
        have hmem := sdiff_pairSupport_mem hdel hS
        exact hexternal ⟨_, hmem, Finset.sdiff_disjoint,
          three_le_card_of_disjoint_pairSupport hno hmem hRest Finset.sdiff_disjoint⟩
      intro x hx
      obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp (hSS hx)
      have hPS : P ⊆ S := by
        by_contra h
        have hpos : 0 < (S ∩ P).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxP⟩⟩
        have hlt : (S ∩ P).card < P.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,
            fun heq ↦ h (Finset.inter_eq_left.mp (by rw [Finset.inter_comm, heq]))⟩)
        have hPc := (mem_pairRows.mp hP).2
        exact hexternal (exists_external_of_split hdel hno hP hS (by omega))
      exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨hP, hPS⟩, hxP⟩
    · exact Finset.biUnion_subset.mpr (fun P hP ↦ (Finset.mem_filter.mp hP).2)

end UnionPairMatching


namespace UnionPairFiber

variable {α : Type*} [DecidableEq α]
variable {A : Finset (Finset α)} {K S T X : Finset α}

/-- The members whose trace outside `K` is `S`. -/
def fiber (A : Finset (Finset α)) (K S : Finset α) : Finset (Finset α) :=
  A.filter (fun X ↦ X \ K = S)

/-- The members contained entirely outside `K`. -/
def externalRows (A : Finset (Finset α)) (K : Finset α) : Finset (Finset α) :=
  A.filter (fun T ↦ T \ K = T)

@[simp] theorem mem_fiber : X ∈ fiber A K S ↔ X ∈ A ∧ X \ K = S :=
  Finset.mem_filter

@[simp] theorem mem_externalRows : T ∈ externalRows A K ↔ T ∈ A ∧ Disjoint T K := by
  rw [externalRows, Finset.mem_filter, Finset.sdiff_eq_self_iff_disjoint]

@[simp] theorem empty_mem_externalRows : ∅ ∈ externalRows A K ↔ ∅ ∈ A := by
  simp

/-- Under deletion closure, the external rows are precisely the possible external traces. -/
theorem image_sdiff_eq_externalRows (hdel : ∀ X ∈ A, X \ K ∈ A) :
    A.image (fun X ↦ X \ K) = externalRows A K := by
  ext T
  constructor
  · intro hT
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hT
    exact mem_externalRows.mpr ⟨hdel X hX, Finset.sdiff_disjoint⟩
  · intro hT
    obtain ⟨hTA, hTK⟩ := mem_externalRows.mp hT
    exact Finset.mem_image.mpr ⟨T, hTA, Finset.sdiff_eq_self_iff_disjoint.mpr hTK⟩

/-- A member of a fiber is recovered from its intersection with `K` and its trace. -/
theorem recover_of_mem_fiber (hX : X ∈ fiber A K S) : X = (X ∩ K) ∪ S := by
  rw [← (mem_fiber.mp hX).2, Finset.union_comm, Finset.sdiff_union_inter]

/-- Union with an external row containing `S` maps the fiber at `S` to the fiber at `T`. -/
theorem union_mem_fiber (hU : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) (hST : S ⊆ T)
    (hT : T ∈ externalRows A K) (hX : X ∈ fiber A K S) : X ∪ T ∈ fiber A K T := by
  obtain ⟨hXA, hXS⟩ := mem_fiber.mp hX
  obtain ⟨hTA, hTK⟩ := mem_externalRows.mp hT
  refine mem_fiber.mpr ⟨hU X hXA T hTA, ?_⟩
  rw [Finset.union_sdiff_distrib, hXS, Finset.sdiff_eq_self_iff_disjoint.mpr hTK,
    Finset.union_eq_right.mpr hST]

/-- Union with a set outside `K` is injective on any fiber. -/
theorem injOn_union_fiber (hT : Disjoint T K) :
    Set.InjOn (fun X ↦ X ∪ T) (↑(fiber A K S) : Set (Finset α)) := by
  intro X hX Y hY hXY
  have hInter := congrArg (fun Z : Finset α ↦ Z ∩ K) hXY
  simp only [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hT,
    Finset.union_empty] at hInter
  calc
    X = (X ∩ K) ∪ S := recover_of_mem_fiber (Finset.mem_coe.mp hX)
    _ = (Y ∩ K) ∪ S := by rw [hInter]
    _ = Y := (recover_of_mem_fiber (Finset.mem_coe.mp hY)).symm

/-- Fiber cardinality is monotone under inclusion into an external row. -/
theorem card_fiber_le (hU : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) (hST : S ⊆ T)
    (hT : T ∈ externalRows A K) : (fiber A K S).card ≤ (fiber A K T).card :=
  Finset.card_le_card_of_injOn (fun X ↦ X ∪ T)
    (fun _ hX ↦ Finset.mem_coe.mpr (union_mem_fiber hU hST hT (Finset.mem_coe.mp hX)))
    (injOn_union_fiber (mem_externalRows.mp hT).2)

/-- Every external row contributes at least the cardinality of the empty fiber to `A`. -/
theorem card_externalRows_mul_card_emptyFiber_le (hU : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) :
    (externalRows A K).card * (fiber A K ∅).card ≤ A.card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p : Finset α × Finset α ↦ p.2 ∪ p.1) ?_ ?_
  · intro p hp
    obtain ⟨hpT, hpX⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    exact Finset.mem_coe.mpr ((mem_fiber.mp (union_mem_fiber hU (Finset.empty_subset _) hpT hpX)).1)
  · intro p hp q hq hpq
    change p.2 ∪ p.1 = q.2 ∪ q.1 at hpq
    obtain ⟨hpT, hpX⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    obtain ⟨hqT, hqX⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hq)
    have hpTrace := (mem_fiber.mp (union_mem_fiber hU (Finset.empty_subset _) hpT hpX)).2
    have hqTrace := (mem_fiber.mp (union_mem_fiber hU (Finset.empty_subset _) hqT hqX)).2
    have hTrace : p.1 = q.1 := by
      rw [← hpTrace, ← hqTrace, hpq]
    refine Prod.ext hTrace (injOn_union_fiber (mem_externalRows.mp hqT).2
      (Finset.mem_coe.mpr hpX) (Finset.mem_coe.mpr hqX) ?_)
    simpa only [hTrace] using hpq

/-- Four external rows force four times the size of the empty fiber to fit in `A`. -/
theorem four_mul_card_emptyFiber_le (hU : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (hfour : 4 ≤ (externalRows A K).card) : 4 * (fiber A K ∅).card ≤ A.card :=
  (Nat.mul_le_mul_right _ hfour).trans (card_externalRows_mul_card_emptyFiber_le hU)

end UnionPairFiber


namespace UnionExterior
open Finset

theorem four_rows {D : Finset (Finset ℕ)} (h0 : ∅∈D) (hn : ∃ S∈D, S.Nonempty)
    (hu : ∀ X∈D, ∀ Y∈D, X∪Y∈D)
    (hc : ∀ S∈D, S.Nonempty → ∃ T∈D, (S∩T).Nonempty ∧ ¬ S⊆T) : 4≤D.card := by
  classical
  obtain ⟨S,hS,hm⟩ := (D.erase ∅).exists_min_image Finset.card (by
    obtain ⟨X,hX,hne⟩ := hn
    exact ⟨X,mem_erase.mpr ⟨hne.ne_empty,hX⟩⟩)
  obtain ⟨hne,hSD⟩ := mem_erase.mp hS
  obtain ⟨T,hTD,⟨z,hz⟩,hst⟩ := hc S hSD (nonempty_iff_ne_empty.mpr hne)
  have ht : T.Nonempty := ⟨z,(mem_inter.mp hz).2⟩
  have hts : ¬T⊆S := by
    intro h
    have := hm T (mem_erase.mpr ⟨ht.ne_empty,hTD⟩)
    exact hst ((eq_of_subset_of_card_le h this).ge)
  have hST : S≠T := fun he => hst he.le
  have hSU : S≠S∪T := fun he => hts (he ▸ subset_union_right)
  have hTU : T≠S∪T := fun he => hst (he ▸ subset_union_left)
  have hUn : (S∪T).Nonempty := ⟨z,mem_union_left _ (mem_inter.mp hz).1⟩
  have sub : ({∅, S, T, S∪T} : Finset (Finset ℕ)) ⊆ D := by
    intro X h; simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    exacts [h0,hSD,hTD,hu _ hSD _ hTD]
  have := card_le_card sub
  simpa [hST,hSU,hTU,Ne.symm hne,Ne.symm ht.ne_empty,Ne.symm hUn.ne_empty] using this

/-- Double-counting incidences outside the two-element rows. -/
theorem five_coordinates {A : Finset (Finset ℕ)} {K : Finset ℕ} (hpos : 0<A.card)
    (hc : ∀ j, 2*(A.filter (fun S => j∈S)).card ≤ A.card)
    (hthree : ∀ S∈A, S\K ≠ ∅ → 3≤(S\K).card)
    (hzero : 4*(A.filter (fun S => S\K=∅)).card ≤ A.card) :
    5 ≤ (A.biUnion id \ K).card := by
  classical
  let E := A.biUnion id \ K
  have row (S : Finset ℕ) (hS : S∈A) : E.filter (fun j => j∈S) = S\K := by
    ext j
    simp only [E,mem_filter,mem_sdiff,mem_biUnion,id_eq]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨⟨S,hS,h.1⟩,h.2⟩,h.1⟩⟩
  have hsum : ∑ S∈A, (S\K).card = ∑ j∈E, (A.filter (fun S => j∈S)).card := by
    calc
      _ = ∑ S∈A, (E.filter (fun j => j∈S)).card := sum_congr rfl fun S hS => congrArg card (row S hS).symm
      _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (S : Finset ℕ) (j : ℕ) => j∈S)
  have low : 3*(A.filter (fun S => S\K≠∅)).card ≤ ∑ S∈A, (S\K).card := by
    calc
      _ = ∑ S∈A, (if S\K≠∅ then 3 else 0) := by simp [sum_ite, mul_comm]
      _ ≤ _ := sum_le_sum fun S hS => by split_ifs with h; exact hthree S hS h; omega
  have high : 2*(∑ j∈E, (A.filter (fun S => j∈S)).card) ≤ E.card*A.card := by
    rw [mul_sum]
    simpa using (sum_le_sum (s:=E) fun j _ => hc j)
  have split := card_filter_add_card_filter_not (s:=A) (fun S => S\K=∅)
  have hn : (A.filter (fun S => ¬ S\K=∅)).card = (A.filter (fun S => S\K≠∅)).card := by congr 1
  rw [hn] at split
  change 5≤E.card
  by_contra! h
  have := Nat.mul_le_mul_right A.card (show E.card≤4 by omega)
  omega
end UnionExterior


namespace UnionExterior
open Finset UnionPairFiber

theorem top_mem {A : Finset (Finset ℕ)} (h0 : ∅∈A)
    (hu : ∀ X∈A, ∀ Y∈A, X∪Y∈A) : A.biUnion id ∈ A := by
  have go (B : Finset (Finset ℕ)) (h : B⊆A) : B.biUnion id ∈ A := by
    induction B using Finset.induction_on with
    | empty => simpa using h0
    | insert b B hb ih =>
      rw [biUnion_insert]
      exact hu b (h (mem_insert_self _ _)) _ (ih (fun _ hm => h (mem_insert_of_mem hm)))
  exact go A Subset.rfl

theorem external_top {A : Finset (Finset ℕ)} {K : Finset ℕ}
    (h0 : ∅∈A) (hu : ∀ X∈A, ∀ Y∈A, X∪Y∈A)
    (hd : ∀ X∈A, X\K∈A) : A.biUnion id \ K ∈ externalRows A K :=
  mem_externalRows.mpr ⟨hd _ (top_mem h0 hu),Finset.sdiff_disjoint⟩

theorem external_le_top {A : Finset (Finset ℕ)} {K S : Finset ℕ}
    (h : S ∈ externalRows A K) : S ⊆ A.biUnion id \ K := by
  obtain ⟨ha,hd⟩ := mem_externalRows.mp h
  intro j hj
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨S,ha,hj⟩,disjoint_left.mp hd hj⟩
end UnionExterior


namespace UnionExteriorSix

open Finset UnionPairFiber

variable {α : Type*} [DecidableEq α]
variable {A : Finset (Finset α)} {K E S : Finset α}

private theorem incidence_cap (hc : ∀ j, 2 * (A.filter (fun X => j ∈ X)).card ≤ A.card) :
    2 * (∑ X ∈ A, (X \ K).card) ≤ (A.biUnion id \ K).card * A.card := by
  let E := A.biUnion id \ K
  have row (X : Finset α) (hX : X ∈ A) : E.filter (fun j => j ∈ X) = X \ K := by
    ext j
    simp only [E, mem_filter, mem_sdiff, mem_biUnion, id_eq]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨X, hX, h.1⟩, h.2⟩, h.1⟩⟩
  have hsum : ∑ X ∈ A, (X \ K).card = ∑ j ∈ E, (A.filter (fun X => j ∈ X)).card := by
    calc
      _ = ∑ X ∈ A, (E.filter (fun j => j ∈ X)).card :=
        sum_congr rfl fun X hX => congrArg card (row X hX).symm
      _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun X j => j ∈ X)
  rw [hsum, mul_sum]
  simpa using (sum_le_sum (s := E) fun j _ => hc j)

/-- Give every nonempty trace weight three, plus its excess if it is the top trace. -/
private def rowWeight (K E X : Finset α) : ℕ :=
  (if X \ K ≠ ∅ then 3 else 0) + (if X \ K = E then E.card - 3 else 0)

private theorem rowWeight_le (hdel : ∀ X ∈ A, X \ K ∈ A)
    (hthree : ∀ S ∈ externalRows A K, S.Nonempty → 3 ≤ S.card)
    {X : Finset α} (hX : X ∈ A) : rowWeight K E X ≤ (X \ K).card := by
  have hmin (hne : X \ K ≠ ∅) : 3 ≤ (X \ K).card :=
    hthree _ (mem_externalRows.mpr ⟨hdel X hX, sdiff_disjoint⟩) (nonempty_iff_ne_empty.mpr hne)
  unfold rowWeight
  by_cases heq : X \ K = E
  · rw [if_pos heq]
    by_cases hne : X \ K ≠ ∅
    · rw [if_pos hne, ← heq]
      have := hmin hne
      omega
    · have hempty : X \ K = ∅ := not_ne_iff.mp hne
      simp [hempty, ← heq]
  · rw [if_neg heq, Nat.add_zero]
    split_ifs with hne
    · exact hmin hne
    · exact Nat.zero_le _

private theorem sum_rowWeight : ∑ X ∈ A, rowWeight K E X =
    3 * (A.filter (fun X => X \ K ≠ ∅)).card + (E.card - 3) * (fiber A K E).card := by
  simp [rowWeight, sum_add_distrib, sum_ite, fiber, mul_comm]

private theorem card_empty_add_card_nonempty :
    (fiber A K ∅).card + (A.filter (fun X => X \ K ≠ ∅)).card = A.card :=
  card_filter_add_card_filter_not (fun X => X \ K = ∅)

/-- The exterior needs at least six coordinates when every nonempty trace has size at least three. -/
theorem six_coordinates (hpos : 0 < A.card)
    (hc : ∀ j, 2 * (A.filter (fun X => j ∈ X)).card ≤ A.card)
    (hu : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) (hdel : ∀ X ∈ A, X \ K ∈ A)
    (hthree : ∀ S ∈ externalRows A K, S.Nonempty → 3 ≤ S.card)
    (hzero : 4 * (fiber A K ∅).card ≤ A.card)
    (htop : A.biUnion id \ K ∈ externalRows A K) : 6 ≤ (A.biUnion id \ K).card := by
  let E := A.biUnion id \ K
  change 6 ≤ E.card
  have hupper : 2 * (∑ X ∈ A, (X \ K).card) ≤ E.card * A.card := incidence_cap hc
  have hlower := sum_le_sum (s := A) (fun _ hX => rowWeight_le (E := E) hdel hthree hX)
  rw [sum_rowWeight] at hlower
  have hsplit := card_empty_add_card_nonempty (A := A) (K := K)
  have hfiber : (fiber A K ∅).card ≤ (fiber A K E).card := card_fiber_le hu (empty_subset E) htop
  by_contra! h
  rcases (show E.card ≤ 4 ∨ E.card = 5 by omega) with hsmall | hfive
  · have hmul := Nat.mul_le_mul_right A.card hsmall
    omega
  · rw [hfive] at hupper hlower
    omega

/-- In dimension six, each nonempty external row other than the top has size three. -/
theorem card_eq_three_of_proper (hc : ∀ j, 2 * (A.filter (fun X => j ∈ X)).card ≤ A.card)
    (hu : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) (hdel : ∀ X ∈ A, X \ K ∈ A)
    (hthree : ∀ S ∈ externalRows A K, S.Nonempty → 3 ≤ S.card)
    (htop : A.biUnion id \ K ∈ externalRows A K) (hE : (A.biUnion id \ K).card = 6)
    (hS : S ∈ externalRows A K) (hne : S.Nonempty) (hproper : S ≠ A.biUnion id \ K) :
    S.card = 3 := by
  let E := A.biUnion id \ K
  change E.card = 6 at hE
  have hupper : 2 * (∑ X ∈ A, (X \ K).card) ≤ E.card * A.card := incidence_cap hc
  have hle : ∀ X ∈ A, rowWeight K E X ≤ (X \ K).card := fun _ => rowWeight_le hdel hthree
  have hlower := sum_le_sum hle
  have hweighted : (∑ X ∈ A, rowWeight K E X) = ∑ X ∈ A, (X \ K).card := by
    have hsplit := card_empty_add_card_nonempty (A := A) (K := K)
    have hfiber : (fiber A K ∅).card ≤ (fiber A K E).card := card_fiber_le hu (empty_subset E) htop
    rw [sum_rowWeight, hE] at hlower ⊢
    rw [hE] at hupper
    omega
  obtain ⟨hSA, hSK⟩ := mem_externalRows.mp hS
  have hpoint := (sum_eq_sum_iff_of_le hle).mp hweighted S hSA
  have htrace := Finset.sdiff_eq_self_iff_disjoint.mpr hSK
  change S ≠ E at hproper
  simpa [rowWeight, htrace, hne.ne_empty, hproper] using hpoint.symm

/-- Two disjoint triples and their union attain the bound when `K` is empty. -/
theorem six_coordinates_sharp : ∃ A : Finset (Finset ℕ), 0 < A.card ∧
    (∀ j : ℕ, 2 * (A.filter (fun X => j ∈ X)).card ≤ A.card) ∧
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) ∧
    (∀ X ∈ A, X \ ∅ ∈ A) ∧
    (∀ S ∈ externalRows A ∅, S.Nonempty → 3 ≤ S.card) ∧
    4 * (fiber A ∅ ∅).card ≤ A.card ∧ A.biUnion id \ ∅ ∈ externalRows A ∅ ∧
    (A.biUnion id \ ∅).card = 6 := by
  let A : Finset (Finset ℕ) := {∅, {0, 1, 2}, {3, 4, 5}, {0, 1, 2, 3, 4, 5}}
  refine ⟨A, by decide, ?_, by decide, by simp, by decide, by decide, by decide, by decide⟩
  intro j
  by_cases hj : j < 6
  · interval_cases j <;> decide
  · have hnot (k : ℕ) (hk : k < 6) : j ≠ k := by omega
    simp [A, filter_insert, filter_singleton, hnot 0 (by decide), hnot 1 (by decide),
      hnot 2 (by decide), hnot 3 (by decide), hnot 4 (by decide), hnot 5 (by decide)]

end UnionExteriorSix


namespace UnionExteriorSeven

variable {α : Type*} [DecidableEq α]

/-- A union-closed family on a six-element set with a nonempty row and a crossing for every
nonempty row must have a nonempty proper row whose cardinality differs from three. -/
theorem false_of_all_nonempty_proper_card_three {D : Finset (Finset α)} {E : Finset α}
    (hcardE : E.card = 6) (hsubset : ∀ S ∈ D, S ⊆ E)
    (hunion : ∀ S ∈ D, ∀ T ∈ D, S ∪ T ∈ D)
    (hnonempty : ∃ S ∈ D, S.Nonempty)
    (hcross : ∀ S ∈ D, S.Nonempty → ∃ T ∈ D, (S ∩ T).Nonempty ∧ ¬ S ⊆ T)
    (hthree : ∀ S ∈ D, S.Nonempty → S ≠ E → S.card = 3) : False := by
  have hproper : ∃ S ∈ D, S.Nonempty ∧ S ≠ E := by
    obtain ⟨S, hSD, hS⟩ := hnonempty
    by_cases hSE : S = E
    · obtain ⟨T, hTD, hInter, hST⟩ := hcross S hSD hS
      refine ⟨T, hTD, hInter.mono Finset.inter_subset_right, ?_⟩
      intro hTE
      exact hST (hSE.trans hTE.symm).subset
    · exact ⟨S, hSD, hS, hSE⟩
  obtain ⟨S, hSD, hS, hSE⟩ := hproper
  obtain ⟨T, hTD, hInter, hST⟩ := hcross S hSD hS
  have hTE : T ≠ E := by
    intro h
    exact hST (h ▸ hsubset S hSD)
  have hSCard := hthree S hSD hS hSE
  have hTCard := hthree T hTD (hInter.mono Finset.inter_subset_right) hTE
  have hInterPos : 0 < (S ∩ T).card := Finset.card_pos.mpr hInter
  have hInterLt : (S ∩ T).card < S.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left, fun h ↦ hST (Finset.inter_eq_left.mp h)⟩)
  have hUnionCard := Finset.card_union_add_card_inter S T
  have hUnionSize : (S ∪ T).card = 4 ∨ (S ∪ T).card = 5 := by omega
  have hUnionProper : S ∪ T ≠ E := by
    intro h
    rw [h, hcardE] at hUnionSize
    omega
  have hUnionThree := hthree (S ∪ T) (hunion S hSD T hTD)
    (hS.mono Finset.subset_union_left) hUnionProper
  omega

end UnionExteriorSeven



namespace UnionStructure
open Finset UnionPairMatching UnionPairFiber

theorem structure_bound {A : Finset (Finset ℕ)} (h0 : ∅∈A) (hn : ∃ S∈A, S.Nonempty)
    (hu : ∀ X∈A, ∀ Y∈A, X∪Y∈A)
    (hc : ∀ j : ℕ, 2*(A.filter (fun X => j∈X)).card ≤ A.card)
    (hl : ∀ j : ℕ, 2*(A.filter (fun X => j∈X)).card = A.card →
      ∀ S∈A, j∈S → ∃ T∈A, j∈T ∧ ¬S⊆T) :
    7 ≤ (A.biUnion id \ pairSupport A).card ∧
    (∀ P∈pairRows A, ∀ Q∈pairRows A, P ≠ Q → Disjoint P Q) ∧ PairDeletionClosed A := by
  classical
  have cr {S : Finset ℕ} (hS : S∈A) (hne : S.Nonempty) := UnionAtom.crossing A hu hc hl hS hne
  have hd : PairDeletionClosed A := fun _ hP h2 _ hX => UnionPairDelete.delete_pair hu hc hP h2 hX
  have hno (S : Finset ℕ) (hS : S∈A) : S.card≠1 := by
    intro hs
    obtain ⟨x,rfl⟩ := card_eq_one.mp hs
    obtain ⟨T,_,⟨z,hz⟩,hn⟩ := cr hS (singleton_nonempty x)
    simp only [mem_inter,mem_singleton] at hz
    exact hn (singleton_subset_iff.mpr (hz.1 ▸ hz.2))
  refine ⟨?_,fun _ hP _ hQ hne => disjoint_of_mem_pairRows hd hno hP hQ hne,hd⟩
  let K := pairSupport A
  let E := externalRows A K
  have he : ∃ X∈E, X.Nonempty := by
    by_cases h : (pairRows A).Nonempty
    · obtain ⟨P,hP⟩ := h
      have hp := mem_pairRows.mp hP
      obtain ⟨S,hS,hn,hns⟩ := cr hp.1 (card_pos.mp (by omega : 0<P.card))
      have hlt : (P∩S).card < P.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,fun eq => hns (eq ▸ inter_subset_right)⟩)
      have hpos := card_pos.mpr hn
      obtain ⟨X,hX,hK,hsize⟩ := exists_external_of_split hd hno hP hS (by rw [inter_comm]; omega)
      exact ⟨X,mem_externalRows.mpr ⟨hX,hK⟩,card_pos.mp (by omega)⟩
    · obtain ⟨X,hX,hne⟩ := hn
      have hK : K=∅ := by simp [K,pairSupport,not_nonempty_iff_eq_empty.mp h]
      exact ⟨X,mem_externalRows.mpr ⟨hX,by simp [hK]⟩,hne⟩
  have hproj : A.image (fun X => X \ K) = E := image_sdiff_eq_externalRows (fun _ hX => sdiff_pairSupport_mem hd hX)
  have eunion : ∀ X∈E, ∀ Y∈E, X∪Y∈E := fun _ hX _ hY =>
    mem_externalRows.mpr ⟨hu _ (mem_externalRows.mp hX).1 _ (mem_externalRows.mp hY).1,
      Finset.disjoint_union_left.mpr ⟨(mem_externalRows.mp hX).2,(mem_externalRows.mp hY).2⟩⟩
  have ecross : ∀ S∈E, S.Nonempty → ∃ T∈E, (S∩T).Nonempty ∧ ¬S⊆T := by
    intro S hS hne
    rw [←hproj] at hS ⊢
    exact UnionPairDelete.projected_crosses hu hc (fun _ hP => mem_pairRows.mp hP)
      (fun _ => cr) hS hne
  have he4 := UnionExterior.four_rows (empty_mem_externalRows.mpr h0) he eunion ecross
  have edel : ∀ X∈A, X\K∈A := fun _ hX => sdiff_pairSupport_mem hd hX
  have emin : ∀ S∈E, S.Nonempty → 3≤S.card := fun _ hS hne =>
    three_le_card_of_disjoint_pairSupport hno (mem_externalRows.mp hS).1 hne (mem_externalRows.mp hS).2
  have e0 := four_mul_card_emptyFiber_le hu he4
  have top := UnionExterior.external_top h0 hu edel
  have pos := card_pos.mpr (show A.Nonempty from ⟨∅,h0⟩)
  have h6 := UnionExteriorSix.six_coordinates pos hc hu edel emin e0 top
  by_contra! h7
  have heq : (A.biUnion id \ K).card = 6 := by change (A.biUnion id \ K).card < 7 at h7; omega
  apply UnionExteriorSeven.false_of_all_nonempty_proper_card_three heq
    (fun _ hS => UnionExterior.external_le_top hS) eunion he ecross
  exact fun _ hS hne hproper => UnionExteriorSix.card_eq_three_of_proper hc hu edel emin top heq hS hne hproper
end UnionStructure

theorem OMA.solution : OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R1_H2_R1_H2_R1.H1 := by
  intro A i j h0 hu hc _ hl
  dsimp only
  intro hb
  have hn : ∃ S ∈ A, S.Nonempty := by
    have hpos : 0 < (((A.filter (fun X => i ∉ X)).filter (fun X => j ∈ X)).card) := by omega
    obtain ⟨S,hS⟩ := Finset.card_pos.mp hpos
    obtain ⟨hSB,hj⟩ := Finset.mem_filter.mp hS
    exact ⟨S,(Finset.mem_filter.mp hSB).1,j,hj⟩
  obtain ⟨h5,hmatch,hdel⟩ := UnionStructure.structure_bound h0 hn hu hc hl
  refine ⟨⟨h5,hmatch,fun P hP X hX => hdel P (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hP).2 X hX⟩,?_⟩
  intro k hik hp
  exact UnionPairResult.witness hu hc hik hp hb
