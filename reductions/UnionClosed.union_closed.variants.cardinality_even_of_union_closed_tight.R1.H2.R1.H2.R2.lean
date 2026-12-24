import OMAReductions.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R1_H2_R1
import Mathlib

-- Reduction UnionClosed.union_closed.variants.cardinality_even_of_union_closed_tight.R1.H2.R1.H2.R2 of step UnionClosed.union_closed.variants.cardinality_even_of_union_closed_tight.R1.H2.R1.H2
-- Credit: @ksepehr

/-!
# Crossing layers at a half-frequency column

For a failure let X, Y, Z be the rows carrying just j, just i, or both.
Write b,c,d for their sizes, respectively. Then d < b ≤ c and the entire
family has size 2(c+d). The cross-unions land in Z. The Daykin inequality
therefore gives at least bc/d distinct cross-intersections. At most c+d-b
are present, leaving at least (c+d)(b-d)/d holes, strictly more than twice
the imbalance b-d. All of those intersections are supported on the shared
ground set K of X and Y, so c < 2^|K|. No bound on the ambient ground set
is needed. The case d = 1 is excluded by a column count.

We ask for a removable row only in the presence of this obstruction.
Deleting a minimal i-row that hits every half-frequency column leaves an
odd family with a column at the floor of half and a majority in its
complement. The other input is Frankl's bound in that specific odd case.
-/

namespace OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R1_H2_R1_H2_R2

open Finset SetFamily
open scoped FinsetFamily

/-- An odd family, with a column just short of half and a strict majority
on the rows outside that column, has an abundant element. -/
def H1 : Prop := ∀ (B : Finset (Finset ℕ)) (i j : ℕ), ∅ ∈ B →
    (∀ S ∈ B, ∀ T ∈ B, S ∪ T ∈ B) →
    2 * (B.filter (fun S => i ∈ S)).card + 1 = B.card →
    let L := B.filter (fun S => i ∉ S)
    L.card < 2 * (L.filter (fun S => j ∈ S)).card →
    ∃ k : ℕ, B.card ≤ 2 * (B.filter (fun S => k ∈ S)).card

/-- Find a minimal i-row meeting every tight column in the presence of
many missing cross-intersections. The support bound is in terms of
coordinates that occur on both sides of the crossing. -/
def H2 : Prop := ∀ (A : Finset (Finset ℕ)) (i j : ℕ), ∅ ∈ A →
    (∀ S ∈ A, ∀ T ∈ A, S ∪ T ∈ A) →
    (∀ k : ℕ, 2 * (A.filter (fun S => k ∈ S)).card ≤ A.card) →
    2 * (A.filter (fun S => i ∈ S)).card = A.card →
    (∀ k : ℕ, 2 * (A.filter (fun S => k ∈ S)).card = A.card →
      ∀ S ∈ A, k ∈ S → ∃ T ∈ A, k ∈ T ∧ ¬ S ⊆ T) →
    let X := (A.filter (fun S => i ∉ S)).filter (fun S => j ∈ S)
    let Y := (A.filter (fun S => i ∈ S)).filter (fun S => j ∉ S)
    let Z := (A.filter (fun S => i ∈ S)).filter (fun S => j ∈ S)
    let K := (X.biUnion id) ∩ (Y.biUnion id)
    let W := (X ⊼ Y) \ A
    2 ≤ Z.card → Z.card < X.card → X.card ≤ Y.card →
    (∀ x ∈ X, (x ∩ Y.biUnion id).Nonempty) →
    (∀ y ∈ Y, (y ∩ X.biUnion id).Nonempty) →
    (X.filter (fun x => ∃ y ∈ Y, y ∩ X.biUnion id ⊆ x)).card ≤ Z.card →
    (Y.filter (fun y => ∃ x ∈ X, x ∩ Y.biUnion id ⊆ y)).card ≤ Z.card →
    3 ≤ K.card → Y.card < 2 ^ K.card →
    2 * (X.card - Z.card) < W.card →
    A.card * (X.card - Z.card) ≤ 2 * W.card * Z.card →
    ∃ S ∈ A, i ∈ S ∧ (∀ T ∈ A, i ∈ T → T ⊆ S → T = S) ∧
      ∀ k : ℕ, 2 * (A.filter (fun T => k ∈ T)).card = A.card → k ∈ S

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/UnionClosed.union_closed.variants.family_card.R1.lean#L113-L129 (via LTS Wiki)
-- Adapted from minimalErase by minimizing among rows through i only.
lemma erase_row (A : Finset (Finset ℕ)) (i : ℕ) (S : Finset ℕ)
    (hu : ∀ P ∈ A, ∀ Q ∈ A, P ∪ Q ∈ A) (hi : i ∈ S)
    (hm : ∀ T ∈ A, i ∈ T → T ⊆ S → T = S) :
    ∀ P ∈ A.erase S, ∀ Q ∈ A.erase S, P ∪ Q ∈ A.erase S := by
  intro P hP Q hQ
  obtain ⟨hp,hpa⟩ := mem_erase.mp hP
  obtain ⟨hq,hqa⟩ := mem_erase.mp hQ
  refine mem_erase.mpr ⟨?_, hu P hpa Q hqa⟩
  intro eq
  rw [← eq] at hi
  rcases mem_union.mp hi with h | h
  · exact hp (hm P hpa h (eq ▸ subset_union_left))
  · exact hq (hm Q hqa h (eq ▸ subset_union_right))

lemma delete_tight (h : H1) (A : Finset (Finset ℕ)) (i j : ℕ)
    (h0 : ∅ ∈ A) (hu : ∀ P ∈ A, ∀ Q ∈ A, P ∪ Q ∈ A)
    (hle : ∀ k : ℕ, 2 * (A.filter (fun T => k ∈ T)).card ≤ A.card)
    (hi : 2 * (A.filter (fun T => i ∈ T)).card = A.card)
    (hbad : (A.filter (fun T => i ∉ T)).card <
      2 * ((A.filter (fun T => i ∉ T)).filter (fun T => j ∈ T)).card)
    (S : Finset ℕ) (hs : S ∈ A) (his : i ∈ S)
    (hm : ∀ T ∈ A, i ∈ T → T ⊆ S → T = S)
    (hall : ∀ k : ℕ, 2 * (A.filter (fun T => k ∈ T)).card = A.card → k ∈ S) : False := by
  have hs0 : ∅ ≠ S := fun e => notMem_empty i (e.symm ▸ his)
  have hsI : S ∈ A.filter (fun T => i ∈ T) := mem_filter.mpr ⟨hs,his⟩
  have hp := card_pos.mpr ⟨S, hsI⟩
  have hsz := card_erase_of_mem hs
  have hodd : 2 * ((A.erase S).filter (fun T => i ∈ T)).card + 1 = (A.erase S).card := by
    rw [filter_erase, card_erase_of_mem hsI]
    omega
  have hkeep : (A.erase S).filter (fun T => i ∉ T) = A.filter (fun T => i ∉ T) := by
    rw [filter_erase, erase_eq_of_notMem]
    exact fun ht => (mem_filter.mp ht).2 his
  obtain ⟨k,hk⟩ := h (A.erase S) i j (mem_erase.mpr ⟨hs0,h0⟩)
    (erase_row A i S hu his hm) hodd (by rw [hkeep]; exact hbad)
  have ht := hle k
  rw [filter_erase] at hk
  by_cases he : 2 * (A.filter (fun T => k ∈ T)).card = A.card
  · rw [card_erase_of_mem (mem_filter.mpr ⟨hs, hall k he⟩)] at hk
    omega
  · have := card_le_card (erase_subset S (A.filter (fun T => k ∈ T)))
    omega

/-- An element of X whose trace contains a Y-trace is determined by
some cross-union, by restricting that union to the support of X. -/
lemma trace_capacity (X Y Z : Finset (Finset ℕ))
    (h : ∀ x ∈ X, ∀ y ∈ Y, x ∪ y ∈ Z) :
    (X.filter (fun x => ∃ y ∈ Y, y ∩ X.biUnion id ⊆ x)).card ≤ Z.card := by
  let U := X.biUnion id
  apply le_trans _ (card_image_le (s := Z) (f := fun z => z ∩ U))
  apply card_le_card
  intro x hx
  obtain ⟨hX, y, hY, hsub⟩ := mem_filter.mp hx
  refine mem_image.mpr ⟨x ∪ y, h x hX y hY, ?_⟩
  ext k
  constructor
  · intro h'
    obtain ⟨hu,hk⟩ := mem_inter.mp h'
    exact (mem_union.mp hu).elim id (fun hy => hsub (mem_inter.mpr ⟨hy,hk⟩))
  · exact fun hk => mem_inter.mpr ⟨mem_union_left _ hk, mem_biUnion.mpr ⟨x,hX,hk⟩⟩

lemma small_image (X Y Z : Finset (Finset ℕ))
    (h : ∀ x ∈ X, ∀ y ∈ Y, x ∪ y ∈ Z) (hs : Y.card > Z.card) :
    ∀ x ∈ X, ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ x ∪ a = x ∪ b := by
  intro x hx
  exact exists_ne_map_eq_of_card_lt_of_maps_to hs (f := fun y => x ∪ y) (h x hx)

lemma overlap (X Y Z : Finset (Finset ℕ))
    (h : ∀ x ∈ X, ∀ y ∈ Y, x ∪ y ∈ Z) (hs : Y.card > Z.card) :
    ∀ x ∈ X, (x ∩ Y.biUnion id).Nonempty := by
  intro x hx
  obtain ⟨a,ha,b,hb,hab,e⟩ := small_image X Y Z h hs x hx
  by_contra he
  apply hab
  ext k
  by_cases hk : k ∈ x
  · have hk' (t : Finset ℕ) (ht : t ∈ Y) : k ∉ t := by
      intro hkt
      exact he ⟨k, mem_inter.mpr ⟨hk, mem_biUnion.mpr ⟨t,ht,hkt⟩⟩⟩
    simp [hk' a ha, hk' b hb]
  · simpa only [mem_union, hk, false_or] using (show k ∈ x ∪ a ↔ k ∈ x ∪ b by rw [e])

/-- With only one double row, a coordinate distinguishing two one-sided
rows occurs throughout the opposite side and the double row. -/
lemma at_least_two (X Y Z : Finset (Finset ℕ))
    (h : ∀ x ∈ X, ∀ y ∈ Y, x ∪ y ∈ Z)
    (hs : Z.card < X.card) (hc : X.card ≤ Y.card)
    (hlim : ∀ x ∈ X, ∀ k ∈ x, (∀ y ∈ Y, k ∈ y) → (∀ z ∈ Z, k ∈ z) → False) :
    2 ≤ Z.card := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < Y.card by omega)
  have hp := card_pos.mpr ⟨a ∪ b,h a ha b hb⟩
  by_contra! ht
  have hz := card_le_one.mp (show Z.card ≤ 1 by omega)
  obtain ⟨x,hx,v,hv,hne⟩ := one_lt_card.mp (show 1 < X.card by omega)
  have incl (p : Finset ℕ) (hp : p ∈ X) (q : Finset ℕ) (hq : q ∈ X) : p ⊆ q := by
    intro k hk
    by_contra hn
    have memz (z) (hZ : z ∈ Z) : k ∈ z := by
      rw [hz z hZ (p ∪ b) (h p hp b hb)]
      exact mem_union_left _ hk
    apply hlim p hp k hk _ memz
    exact fun y hy => (mem_union.mp (memz _ (h q hq y hy))).resolve_left hn
  exact hne (Subset.antisymm (incl x hx v hv) (incl v hv x hx))

/-- The numerical consequence of the four functions inequality. Here m
is half the size of the family, r the shared ground set size, t the
number of intersections, and w the number of missing ones. -/
lemma imbalance (b c d m r t w : ℕ)
    (hd : 2 ≤ d) (hb : d < b) (hc : b ≤ c) (hm : m = c + d)
    (hprod : b * c ≤ t * d) (hpow : t ≤ 2 ^ r) (hmiss : t + b ≤ w + m) :
    3 ≤ r ∧ c < 2 ^ r ∧ 2 * (b - d) < w ∧ (2*m) * (b - d) ≤ 2*w*d := by
  have db := Nat.mul_le_mul (show d + 1 ≤ b by omega) (show d + 1 ≤ c by omega)
  have h4 : 4 * d < t * d := by
    nlinarith [Nat.mul_le_mul_left d hd]
  have ht : 4 < t := by
    by_contra! hle
    exact (not_lt_of_ge (Nat.mul_le_mul_right d hle)) h4
  have hr : 3 ≤ r := by
    by_contra! hk
    interval_cases r <;> norm_num at hpow <;> omega
  have ct : c < t := by
    by_contra! hle
    have := Nat.mul_lt_mul_of_pos_right hb (show 0 < c by omega)
    nlinarith [Nat.mul_le_mul_right d hle]
  have hgap := Nat.sub_add_cancel (le_of_lt hb)
  have hw : m * (b-d) ≤ w * d := by
    rw [hm]
    nlinarith [Nat.mul_le_mul_right d hmiss, congrArg (fun u => (c+d) * u) hgap]
  have hw' : 2 * (b-d) < w := by
    by_contra! hn
    have hlt := Nat.mul_lt_mul_of_pos_right (show 2*d < m by omega) (show 0 < b-d by omega)
    nlinarith [Nat.mul_le_mul_right d hn]
  exact ⟨hr, lt_of_lt_of_le ct hpow, hw', by nlinarith⟩

lemma defect (X Y Z A : Finset (Finset ℕ)) (m : ℕ)
    (h : ∀ x ∈ X, ∀ y ∈ Y, x ∪ y ∈ Z)
    (hd : 2 ≤ Z.card) (hb : Z.card < X.card) (hc : X.card ≤ Y.card)
    (hm : m = Y.card + Z.card)
    (hmiss : ((X ⊼ Y) ∩ A).card + X.card ≤ m) :
    let K := (X.biUnion id) ∩ (Y.biUnion id)
    let W := (X ⊼ Y) \ A
    3 ≤ K.card ∧ Y.card < 2 ^ K.card ∧ 2 * (X.card - Z.card) < W.card ∧
    (2 * m) * (X.card - Z.card) ≤ 2 * W.card * Z.card := by
  let K := (X.biUnion id) ∩ (Y.biUnion id)
  have hs : X ⊻ Y ⊆ Z := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sups.mp hz
    exact h x hx y hy
  have hdK : X ⊼ Y ⊆ K.powerset := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_infs.mp hz
    apply mem_powerset.mpr
    intro k hk
    obtain ⟨hkx,hky⟩ := mem_inter.mp hk
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,hx,hkx⟩,mem_biUnion.mpr ⟨y,hy,hky⟩⟩
  refine imbalance _ _ _ _ _ (X ⊼ Y).card _ hd hb hc hm ?_ ?_ ?_
  · exact le_trans (le_card_infs_mul_card_sups X Y) (Nat.mul_le_mul_left _ (card_le_card hs))
  · simpa only [card_powerset] using card_le_card hdK
  · have := card_sdiff_add_card_inter (X ⊼ Y) A
    omega

theorem main : H1 → H2 →
    OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R1_H2_R1.H2 := by
  intro hodd hrow A i h0 hu hle hi hn j
  by_contra! hbad
  let U := A.filter (fun S => i ∈ S)
  let L := A.filter (fun S => i ∉ S)
  let X := L.filter (fun S => j ∈ S)
  let Y := U.filter (fun S => j ∉ S)
  let Z := U.filter (fun S => j ∈ S)
  let D := L.filter (fun S => j ∉ S)
  change L.card < 2 * X.card at hbad
  change 2 * U.card = A.card at hi
  have hsize : U.card + L.card = A.card := card_filter_add_card_filter_not (s := A) (i ∈ ·)
  have hlow : X.card + D.card = L.card := card_filter_add_card_filter_not (s := L) (j ∈ ·)
  have hup : Z.card + Y.card = U.card := card_filter_add_card_filter_not (s := U) (j ∈ ·)
  have hj : Z.card + X.card = (A.filter (fun S => j ∈ S)).card := by
    have h := card_filter_add_card_filter_not (s := A.filter (fun S => j ∈ S)) (i ∈ ·)
    simpa only [X, Z, U, L, filter_filter, and_comm] using h
  have hj' := hle j
  have hb : Z.card < X.card := by omega
  have hc : X.card ≤ Y.card := by omega
  have hcross : ∀ x ∈ X, ∀ y ∈ Y, x ∪ y ∈ Z := by
    intro x hx y hy
    obtain ⟨hl,hjx⟩ := mem_filter.mp hx
    obtain ⟨ht,_⟩ := mem_filter.mp hy
    obtain ⟨hya,hiy⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu x (mem_filter.mp hl).1 y hya,
      mem_union_right _ hiy⟩,mem_union_left _ hjx⟩
  have hcross' : ∀ y ∈ Y, ∀ x ∈ X, y ∪ x ∈ Z := by
    intro y hy x hx
    rw [union_comm]
    exact hcross x hx y hy
  have hd : 2 ≤ Z.card := by
    apply at_least_two X Y Z hcross hb hc
    intro x hx k hk hy hz
    obtain ⟨hxa,hxi⟩ := mem_filter.mp (mem_filter.mp hx).1
    have hstrict : U ⊂ A.filter (fun T => k ∈ T) := by
      refine (ssubset_iff_of_subset ?_).mpr ⟨x,mem_filter.mpr ⟨hxa,hk⟩,fun h => hxi (mem_filter.mp h).2⟩
      intro t ht
      refine mem_filter.mpr ⟨(mem_filter.mp ht).1, ?_⟩
      by_cases h : j ∈ t
      · exact hz t (mem_filter.mpr ⟨ht,h⟩)
      · exact hy t (mem_filter.mpr ⟨ht,h⟩)
    have := card_lt_card hstrict
    have := hle k
    omega
  have hd0 : (X ⊼ Y) ∩ A ⊆ D := by
    intro t ht
    obtain ⟨ht',ha⟩ := mem_inter.mp ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_infs.mp ht'
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨ha,?_⟩,?_⟩
    · exact fun h => (mem_filter.mp (mem_filter.mp hx).1).2 (mem_inter.mp h).1
    · exact fun h => (mem_filter.mp hy).2 (mem_inter.mp h).2
  have hm : ((X ⊼ Y) ∩ A).card + X.card ≤ U.card := by
    have := card_le_card hd0
    omega
  obtain ⟨hr, hcap, hw, hw'⟩ := defect X Y Z A U.card hcross hd hb hc (by omega) hm
  rw [hi] at hw'
  obtain ⟨S,hs,his,hmin,htight⟩ := hrow A i j h0 hu hle hi hn hd hb hc
    (overlap X Y Z hcross (lt_of_lt_of_le hb hc)) (overlap Y X Z hcross' hb)
    (trace_capacity X Y Z hcross) (trace_capacity Y X Z hcross') hr hcap hw hw'
  exact delete_tight hodd A i j h0 hu hle hi hbad S hs his hmin htight

end OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R1_H2_R1_H2_R2
