import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R2_H2_R1

open Finset EuclideanGeometry
open scoped Classical

namespace OrderedRectangles

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R1.H2.R3.lean#L67-L88 (via LTS Wiki)
theorem sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexpand :
      ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have hsub : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := by
        intro j _; ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [h2]
    ring
  linarith

private theorem countPairs {α β : Type} (A : Finset α) (D : Finset β)
    (r : α → β → Prop) [∀ x, DecidablePred (r x)] :
    (∑ x ∈ A, (D.filter (r x)).card ^ 2) =
      ∑ y ∈ D ×ˢ D, (A.filter fun x => r x y.1 ∧ r x y.2).card := by
  have h (x : α) : (D.filter (r x)).card ^ 2 =
      ((D ×ˢ D).filter fun y => r x y.1 ∧ r x y.2).card := by
    rw [sq, ← card_product]
    congr 1
    ext
    simp [and_assoc, and_left_comm, and_comm]
  simp_rw [h, card_filter]
  exact sum_comm

private theorem count {α : Type} (A D : Finset α) (r : α → α → Prop) [DecidableRel r]
    (n b : ℕ) (hn : 0 < n) (ha : n < b * A.card) (hd : D.card ≤ n)
    (deg : ∀ x ∈ A, n < b * (D.filter (r x)).card) :
    n ^ 4 < b ^ 6 * (((A ×ˢ A) ×ˢ (D ×ˢ D)).filter (fun z =>
      r z.1.1 z.2.1 ∧ r z.1.1 z.2.2 ∧ r z.1.2 z.2.1 ∧ r z.1.2 z.2.2)).card := by
  let c (y : α × α) := (A.filter fun x => r x y.1 ∧ r x y.2).card
  have h : n ^ 3 < b ^ 3 * ∑ y ∈ D ×ˢ D, c y := by
    calc
      n ^ 3 = n * n ^ 2 := by ring
      _ < b * A.card * n ^ 2 := Nat.mul_lt_mul_of_pos_right ha (by positivity)
      _ = b * ∑ _x ∈ A, n ^ 2 := by simp [mul_assoc]
      _ ≤ b * ∑ x ∈ A, (b * (D.filter (r x)).card) ^ 2 :=
        Nat.mul_le_mul_left _ (sum_le_sum fun x hx => Nat.pow_le_pow_left (deg x hx).le _)
      _ = _ := by
        simp_rw [mul_pow, ← mul_sum, countPairs A D r]
        unfold c
        ring
  have cs : (∑ y ∈ D ×ˢ D, c y) ^ 2 ≤ (D ×ˢ D).card * ∑ y ∈ D ×ˢ D, c y ^ 2 := by
    exact_mod_cast sq_sum_le_card_mul_sum_sq_real (D ×ˢ D) (fun y => (c y : ℝ))
  have hr : (∑ y ∈ D ×ˢ D, c y ^ 2) =
      (((A ×ˢ A) ×ˢ (D ×ˢ D)).filter (fun z =>
        r z.1.1 z.2.1 ∧ r z.1.1 z.2.2 ∧ r z.1.2 z.2.1 ∧ r z.1.2 z.2.2)).card := by
    have eq := countPairs (D ×ˢ D) A (fun y x => r x y.1 ∧ r x y.2)
    rw [card_filter, sum_product (A ×ˢ A) (D ×ˢ D)]
    simpa only [c, card_filter, and_assoc] using eq
  apply Nat.lt_of_mul_lt_mul_left (a := n ^ 2)
  calc
    n ^ 2 * n ^ 4 = (n ^ 3) ^ 2 := by ring
    _ < (b ^ 3 * ∑ y ∈ D ×ˢ D, c y) ^ 2 := Nat.pow_lt_pow_left h (by decide)
    _ ≤ (b ^ 3) ^ 2 * (n ^ 2 * ∑ y ∈ D ×ˢ D, c y ^ 2) := by
      rw [mul_pow]
      apply Nat.mul_le_mul_left
      exact cs.trans (Nat.mul_le_mul_right _ (by rw [card_product, sq]; exact Nat.mul_le_mul hd hd))
    _ = _ := by rw [hr]; ring

private theorem uniqueLine {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (ne : p ≠ q) : line[ℝ,p,q] = L := by
  have hc : Collinear ℝ (L : Set ℝ²) := by
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := h
    rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
    exact collinear_pair ℝ a b
  rw [hc.affineSpan_eq_of_ne hp hq ne, AffineSubspace.affineSpan_coe]

end OrderedRectangles

open OrderedRectangles
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R2_H2_R1.H1 := by
  classical
  intro s _
  refine ⟨(8 * s) ^ 6, ?_⟩
  intro T V sub F hf color hc ne high
  let C (i : Fin 4) := V.filter (fun p => color p = i)
  let r (p q : ℝ²) := ∃ L ∈ F, p ∈ L ∧ q ∈ L
  have pick (L) (hl : L ∈ F) (i : Fin 4) : ∃ q ∈ C i, q ∈ L := by
    obtain ⟨q, hq⟩ := card_pos.mp (Nat.zero_lt_one.trans_le (hc L hl i).ge)
    obtain ⟨hv, hq, hi⟩ := mem_filter.mp hq
    exact ⟨q, mem_filter.mpr ⟨hv, hi⟩, hq⟩
  have deg (p) (hp : p ∈ V) (i : Fin 4) (hi : color p ≠ i) :
      T.card < 8 * s * ((C i).filter (r p)).card := by
    apply (high p hp).trans_le
    apply Nat.mul_le_mul_left
    apply card_le_card_of_surjOn (fun q => line[ℝ,p,q])
    intro L hl
    obtain ⟨hL, hpL⟩ := mem_filter.mp hl
    obtain ⟨q, hq, hqL⟩ := pick L hL i
    have hpq : p ≠ q := fun e => hi (e ▸ (mem_filter.mp hq).2)
    exact ⟨q, mem_filter.mpr ⟨hq, L, hL, hpL, hqL⟩,
      uniqueLine (hf L hL).1 hpL hqL hpq⟩
  obtain ⟨p, hp⟩ := ne
  obtain ⟨L, hl⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt (high p hp)))
  obtain ⟨q, hq, _⟩ := pick L (mem_filter.mp hl).1 1
  have hq' := mem_filter.mp hq
  have ha := deg q hq'.1 0 (by rw [hq'.2]; decide)
  have hd : ∀ x ∈ C 0, T.card < 8 * s * ((C 1).filter (r x)).card := by
    intro x hx
    obtain ⟨hv, he⟩ := mem_filter.mp hx
    exact deg x hv 1 (by rw [he]; decide)
  have result := OrderedRectangles.count (C 0) (C 1) r T.card (8 * s)
    (card_pos.mpr ⟨p, sub hp⟩)
    (ha.trans_le (Nat.mul_le_mul_left _ (card_filter_le _ _)))
    ((card_filter_le _ _).trans (card_le_card sub)) hd
  exact result
