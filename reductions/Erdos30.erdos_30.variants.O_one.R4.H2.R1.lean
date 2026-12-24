import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R4

/-!
# Folding the positive differences of a Sidon set

Write N = t² = 2L and let D be the set of positive differences.
The ordinary sliding-window estimate forces all but at most 5t of the
integers up to t⌊√t⌋ to belong to D when there are at least t marks.

The remaining question compares the first moment of differences above L
about L with the first moment of holes below L about L. A long difference
d would be harmless if 2L-d were a hole, since their weights agree.
Only a bound on the aggregate imbalance is needed.

For the reverse inequality, move a cut of length L around the circle.
A pair at distance d is on the same side of exactly |L-d| of the L cuts.
Counting pairs on each side separately gives the required quadratic bound.
-/

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R4_H2_R1

open Finset

/-- Linearized second moment for ordinary windows of width w. Sum
(count - k)² ≥ 0 over the N+w possible right endpoints. Each off-diagonal
pair contributes twice its overlap length, with no repeated positive gap. -/
def H1 : Prop :=
  ∀ (N w k : ℕ) (A : Finset ℕ), A ⊆ Icc 1 N → IsSidon (A : Set ℕ) →
    let D := ((A ×ˢ A).filter (fun p ↦ p.2 < p.1)).image (fun p ↦ p.1 - p.2)
    2 * k * w * A.card ≤ (N + w) * k ^ 2 + w * A.card + 2 * ∑ d ∈ D, (w - d)

/-- Folded moment estimate on sets with few missing short differences.
The error budget is linear in t after division by the half-length. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (s : ℕ) (A : Finset ℕ), 150 ≤ s →
    let t := 6 * s
    let L := 18 * s ^ 2
    let D := ((A ×ˢ A).filter (fun p ↦ p.2 < p.1)).image (fun p ↦ p.1 - p.2)
    A ⊆ Icc 1 (t ^ 2) → IsSidon (A : Set ℕ) →
    2 * (A.filter (· ≤ L)).card < 9 * s →
    2 * (A.filter (L < ·)).card < 9 * s →
    (Icc 1 (t * Nat.sqrt t) \ D).card ≤ 5 * t →
    ∑ d ∈ D, (d - L) ≤ (∑ d ∈ Icc 1 L \ D, (L - d)) + C * t * L

section Proof

private lemma triangle (w : ℕ) (D : Finset ℕ) (hp : ∀ d ∈ D, 0 < d) :
    2 * (∑ d ∈ D, (w - d)) + 2 * (∑ d ∈ Icc 1 w \ D, (w - d)) ≤ w ^ 2 := by
  have he : ∑ d ∈ D ∩ Icc 1 w, (w - d) = ∑ d ∈ D, (w - d) := by
    apply sum_subset inter_subset_left
    intro d hd hn
    have := hp d hd
    apply Nat.sub_eq_zero_of_le
    by_contra h
    exact hn (mem_inter.mpr ⟨hd, mem_Icc.mpr ⟨this, by omega⟩⟩)
  have hdiff : Icc 1 w \ (D ∩ Icc 1 w) = Icc 1 w \ D := by
    ext d
    simp only [mem_sdiff, mem_inter]
    tauto
  have h := sum_sdiff (f := fun d : ℕ ↦ w - d)
    (show D ∩ Icc 1 w ⊆ Icc 1 w from inter_subset_right)
  rw [hdiff, he] at h
  have hi : Icc 1 w = Ico 1 (w + 1) := by ext d; simp
  rw [hi, sum_Ico_eq_sum_range, Nat.add_sub_cancel] at h
  have hr : ∑ i ∈ range w, (w - (1 + i)) = ∑ i ∈ range w, i := by
    simpa only [Nat.sub_sub] using sum_range_reflect (fun i ↦ i) w
  rw [hr] at h
  have hle := Nat.mul_le_mul_left w (Nat.sub_le w 1)
  rw [← sum_range_id_mul_two] at hle
  rw [sq, hi]
  omega

private lemma short_holes (hwin : H1) (t : ℕ) (ht : 1 ≤ t) (A : Finset ℕ)
    (ha : A ⊆ Icc 1 (t ^ 2)) (hsid : IsSidon (A : Set ℕ)) (hm : t ≤ A.card) :
    let D := ((A ×ˢ A).filter (fun p ↦ p.2 < p.1)).image (fun p ↦ p.1 - p.2)
    (Icc 1 (t * Nat.sqrt t) \ D).card ≤ 5 * t := by
  intro D
  let u := t * Nat.sqrt t
  let k := 2 * Nat.sqrt t
  let w := 2 * u
  have hr : 1 ≤ Nat.sqrt t := Nat.le_sqrt.mpr (by simpa)
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hw : 0 < w := by unfold w u; positivity
  have hwt : w = t * k := by unfold w u k; ring
  have hsq : k ^ 2 ≤ 4 * t := by
    unfold k
    nlinarith [Nat.sqrt_le' t]
  have hp : ∀ d ∈ D, 0 < d := by
    intro d hd
    obtain ⟨p, h, rfl⟩ := mem_image.mp hd
    exact Nat.sub_pos_of_lt (mem_filter.mp h).2
  have htri := triangle w D hp
  have hh : w * (Icc 1 u \ D).card ≤ 2 * ∑ d ∈ Icc 1 w \ D, (w - d) := by
    have hsub : Icc 1 u \ D ⊆ Icc 1 w \ D := by
      intro d hd
      obtain ⟨hi, hn⟩ := mem_sdiff.mp hd
      exact mem_sdiff.mpr ⟨Icc_subset_Icc_right (show u ≤ w by unfold w; omega) hi, hn⟩
    calc
      _ = ∑ _d ∈ Icc 1 u \ D, w := by simp [mul_comm]
      _ ≤ ∑ d ∈ Icc 1 u \ D, 2 * (w - d) := by
        refine sum_le_sum fun d hd ↦ ?_
        have := (mem_Icc.mp (mem_sdiff.mp hd).1).2
        unfold w
        omega
      _ ≤ ∑ d ∈ Icc 1 w \ D, 2 * (w - d) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
      _ = _ := (Finset.mul_sum ..).symm
  have he : 2 * k * w * A.card ≤
      (t ^ 2 + w) * k ^ 2 + w * A.card + 2 * ∑ d ∈ D, (w - d) :=
    hwin _ _ _ _ ha hsid
  have hmono : 2 * k * w * t + w * A.card ≤ 2 * k * w * A.card + w * t := by
    have hkw : w ≤ 2 * k * w := by nlinarith
    nlinarith [Nat.mul_le_mul hkw hm]
  have hid : (t ^ 2 + w) * k ^ 2 + w ^ 2 = 2 * k * w * t + w * k ^ 2 := by
    rw [hwt]
    ring
  apply (Nat.mul_le_mul_left_iff hw).mp
  change w * (Icc 1 u \ D).card ≤ w * (5 * t)
  linarith only [he, hmono, hid, htri, hh, Nat.mul_le_mul_left w hsq]

/-- Count the positions where the two marks are both inside or both outside. -/
private lemma same_side (L a b : ℕ) (hab : b < a) (ha : a ≤ 2 * L) :
    ((range L).filter fun j ↦ (j < a ∧ a ≤ j + L) ↔ (j < b ∧ b ≤ j + L)).card =
      (L - (a - b)) + (a - b - L) := by
  by_cases h : a ≤ L
  · have he : (range L).filter (fun j ↦ (j < a ∧ a ≤ j + L) ↔ (j < b ∧ b ≤ j + L)) =
        range b ∪ Ico a L := by
      ext j
      simp only [mem_filter, mem_range, mem_union, mem_Ico]
      omega
    have hd : Disjoint (range b) (Ico a L) := by
      simp only [disjoint_left, mem_range, mem_Ico]
      omega
    rw [he, card_union_of_disjoint hd, card_range, Nat.card_Ico]
    omega
  by_cases hb : L ≤ b
  · have he : (range L).filter (fun j ↦ (j < a ∧ a ≤ j + L) ↔ (j < b ∧ b ≤ j + L)) =
        range (b - L) ∪ Ico (a - L) L := by
      ext j
      simp only [mem_filter, mem_range, mem_union, mem_Ico]
      omega
    have hd : Disjoint (range (b - L)) (Ico (a - L) L) := by
      simp only [disjoint_left, mem_range, mem_Ico]
      omega
    rw [he, card_union_of_disjoint hd, card_range, Nat.card_Ico]
    omega
  have he : (range L).filter (fun j ↦ (j < a ∧ a ≤ j + L) ↔ (j < b ∧ b ≤ j + L)) =
      Ico (a - L) b ∪ Ico b (a - L) := by
    ext j
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    omega
  have hd : Disjoint (Ico (a - L) b) (Ico b (a - L)) := by
    simp only [disjoint_left, mem_Ico]
    omega
  rw [he, card_union_of_disjoint hd, Nat.card_Ico, Nat.card_Ico]
  omega

/-- Any bipartition leaves at least m(m-2)/4 unordered pairs unseparated. -/
private lemma monochromatic (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    A.card ^ 2 ≤ 2 * A.card + 4 *
      (((A ×ˢ A).filter (fun p ↦ p.2 < p.1)).filter (fun p ↦ P p.1 ↔ P p.2)).card := by
  let B := A.filter P
  let C := A.filter (fun a ↦ ¬ P a)
  have hsum : B.card + C.card = A.card := card_filter_add_card_filter_not P
  have he : ((A ×ˢ A).filter (fun p ↦ p.2 < p.1)).filter (fun p ↦ P p.1 ↔ P p.2) =
      ((B ×ˢ B).filter (fun p ↦ p.2 < p.1)) ∪ ((C ×ˢ C).filter (fun p ↦ p.2 < p.1)) := by
    ext p
    simp only [B, C, mem_filter, mem_union, mem_product]
    tauto
  have hd : Disjoint ((B ×ˢ B).filter (fun p ↦ p.2 < p.1))
      ((C ×ˢ C).filter (fun p ↦ p.2 < p.1)) := by
    simp only [B, C, disjoint_left, mem_filter, mem_product]
    exact fun _ h h' ↦ h'.1.1.2 h.1.1.2
  have hB := two_mul_card_product_filter_gt B
  have hC := two_mul_card_product_filter_gt C
  rw [Nat.mul_sub_one] at hB hC
  have hB' := Nat.sub_add_cancel (Nat.le_mul_self B.card)
  have hC' := Nat.sub_add_cancel (Nat.le_mul_self C.card)
  rw [he, card_union_of_disjoint hd, ← hsum]
  nlinarith [sq_nonneg ((B.card : ℤ) - C.card)]

/-- Double count pairs on the same side, then use Sidon injectivity to
replace the sum over pairs by a sum over differences. -/
private lemma folded_lower (L : ℕ) (A : Finset ℕ) (ha : A ⊆ Icc 1 (2 * L))
    (hsid : IsSidon (A : Set ℕ)) :
    let D := ((A ×ˢ A).filter (fun p ↦ p.2 < p.1)).image (fun p ↦ p.1 - p.2)
    L * A.card ^ 2 ≤ L * (2 * A.card) +
      4 * ((∑ d ∈ D, (L - d)) + ∑ d ∈ D, (d - L)) := by
  intro D
  let P := (A ×ˢ A).filter (fun p ↦ p.2 < p.1)
  let g : ℕ × ℕ → ℕ := fun p ↦ p.1 - p.2
  let inside (j a : ℕ) := j < a ∧ a ≤ j + L
  let together (j : ℕ) (p : ℕ × ℕ) := inside j p.1 ↔ inside j p.2
  have hinj : Set.InjOn g (P : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    simp only [P, mem_coe, mem_filter, mem_product] at hp hq
    have h := Finset.IsSidon.eq_of_tsub hsid hp.1.1 hp.1.2 hq.1.1 hq.1.2 hp.2 hq.2 he
    exact Prod.ext h.1 h.2
  have hcount : ∑ j ∈ range L, (P.filter (together j)).card =
      (∑ d ∈ D, (L - d)) + ∑ d ∈ D, (d - L) := by
    calc
      _ = ∑ j ∈ range L, ∑ p ∈ P, if together j p then 1 else 0 := by
        simp only [card_filter]
      _ = ∑ p ∈ P, ∑ j ∈ range L, if together j p then 1 else 0 := sum_comm
      _ = ∑ p ∈ P, ((L - g p) + (g p - L)) := by
        refine sum_congr rfl fun p hp ↦ ?_
        obtain ⟨hpA, hlt⟩ := mem_filter.mp hp
        rw [← card_filter]
        exact same_side L p.1 p.2 hlt (mem_Icc.mp (ha (mem_product.mp hpA).1)).2
      _ = ∑ d ∈ D, ((L - d) + (d - L)) :=
        (sum_image (f := fun d ↦ (L - d) + (d - L)) hinj).symm
      _ = _ := sum_add_distrib
  have h := sum_le_sum (s := range L)
    (fun j _ ↦ monochromatic A (inside j))
  change (∑ _j ∈ range L, A.card ^ 2) ≤
    ∑ j ∈ range L, (2 * A.card + 4 * (P.filter (together j)).card) at h
  rw [sum_add_distrib, sum_const, sum_const, ← Finset.mul_sum, hcount, card_range] at h
  simpa only [smul_eq_mul] using h

private lemma finish_bound (t m C : ℕ) (ht : 0 < t) (hm : t < m)
    (h : m ^ 2 ≤ 2 * m + t ^ 2 + 4 * C * t) :
    m ≤ t + (2 * C + 2) := by
  by_contra! hbad
  have h1 : (t + (2 * C + 2) + 1) * m ≤ m * m :=
    Nat.mul_le_mul_right m hbad
  have h2 := Nat.mul_le_mul_left (t + (2 * C + 1)) hbad
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R4.H2 := by
  rintro hwin ⟨C, hfold⟩
  refine ⟨2 * C + 2, ?_⟩
  rintro s m hs hm ⟨A, ha, hsid, rfl, hleft, hright⟩
  let t := 6 * s
  let L := 18 * s ^ 2
  let D := ((A ×ˢ A).filter (fun p ↦ p.2 < p.1)).image (fun p ↦ p.1 - p.2)
  have ht : 0 < t := by unfold t; omega
  have hL : 0 < L := by unfold L; positivity
  have hN : t ^ 2 = 2 * L := by unfold t L; ring
  have hhalf : (6 * s) ^ 2 / 2 = L := by change t ^ 2 / 2 = L; omega
  rw [hhalf] at hleft hright
  have hsmall := short_holes hwin t ht A ha hsid hm.le
  have hupper : ∑ d ∈ D, (d - L) ≤ (∑ d ∈ Icc 1 L \ D, (L - d)) + C * t * L :=
    hfold s A hs ha hsid hleft hright hsmall
  have hp : ∀ d ∈ D, 0 < d := by
    intro d hd
    obtain ⟨p, h, rfl⟩ := mem_image.mp hd
    exact Nat.sub_pos_of_lt (mem_filter.mp h).2
  have htri := triangle L D hp
  have hsub : A ⊆ Icc 1 (2 * L) := by rw [← hN]; exact ha
  have hlower : L * A.card ^ 2 ≤ L * (2 * A.card) +
      4 * ((∑ d ∈ D, (L - d)) + ∑ d ∈ D, (d - L)) :=
    folded_lower L A hsub hsid
  apply finish_bound t A.card C ht hm
  apply (Nat.mul_le_mul_left_iff hL).mp
  rw [hN]
  linarith only [hlower, hupper, htri]

end Proof

end OMA.R_Erdos30_erdos_30_variants_O_one_R4_H2_R1
