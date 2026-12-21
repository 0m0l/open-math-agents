import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H1_R1

/-!
Proof of `erdos-132.R1.H1.R2.H3.R1.H1.R1.H2`:
For a 7-point planar set `A` with 3 distinct distances where the two distances other than the
maximum distance `c` each have pair multiplicity at least 8, there exists a 4-point subset `Q ⊆ A`
with no pair at distance `c`.

Proof structure:
1. Edge count: `A.offDiag` has 42 ordered pairs; the two non-maximal distances each take at least
   16 ordered pairs, leaving at most 10 ordered pairs (5 undirected edges) at distance `c`.
2. Planar geometry: Two disjoint diametral segments in `ℝ²` must strictly cross (proved in
   normalized coordinates of one segment). Hence no equilateral triangle of side `c` can coexist
   with a vertex-disjoint diametral edge of length `c`.
3. Graph theory: Any 7-vertex graph with degree sum at most 10 and no triangle plus vertex-disjoint
   edge has an independent set of size 4. If a triangle exists, its 4-vertex complement is
   independent; otherwise, two greedy steps removing a vertex of degree at most 1 and its
   neighbor leave at least 3 vertices, which being triangle-free contain a non-adjacent pair.
-/

namespace OMA.Proof_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2

open Finset
open OMA.S_erdos_132 (pairMultiplicity)

private abbrev Pt := EuclideanSpace ℝ (Fin 2)

private lemma dist_sq_eq_coords (a b : Pt) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma lens_upper_contradiction {x₁ x₂ y₁ y₂ : ℝ}
    (hx0 : x₁ ^ 2 + x₂ ^ 2 ≤ 1)
    (hx1 : (x₁ - 1) ^ 2 + x₂ ^ 2 ≤ 1)
    (hy0 : y₁ ^ 2 + y₂ ^ 2 ≤ 1)
    (hy1 : (y₁ - 1) ^ 2 + y₂ ^ 2 ≤ 1)
    (hd : (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 = 1)
    (hxa : ¬ (x₁ = 0 ∧ x₂ = 0))
    (hyb : ¬ (y₁ = 1 ∧ y₂ = 0))
    (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂) (hxy₁ : x₁ ≤ y₁) : False := by
  have hx₁_ge : 0 ≤ x₁ := by
    have : (x₁ - 1) ^ 2 = x₁ ^ 2 - 2 * x₁ + 1 := by ring
    linarith [sq_nonneg x₁, sq_nonneg x₂]
  have hx₁_le : x₁ ≤ 1 := by
    have : (x₁ - 1) ^ 2 = x₁ ^ 2 - 2 * x₁ + 1 := by ring
    linarith [sq_nonneg (x₁ - 1), sq_nonneg x₂]
  have hy₁_ge : 0 ≤ y₁ := by
    have : (y₁ - 1) ^ 2 = y₁ ^ 2 - 2 * y₁ + 1 := by ring
    linarith [sq_nonneg y₁, sq_nonneg y₂]
  have hy₁_le : y₁ ≤ 1 := by
    have : (y₁ - 1) ^ 2 = y₁ ^ 2 - 2 * y₁ + 1 := by ring
    linarith [sq_nonneg (y₁ - 1), sq_nonneg y₂]
  rcases le_total x₂ y₂ with hxy₂ | hyx₂
  · have h1 : 0 ≤ x₁ * (2 * y₁ - x₁) := mul_nonneg hx₁_ge (by linarith)
    have h2 : 0 ≤ x₂ * (2 * y₂ - x₂) := mul_nonneg hx₂ (by linarith)
    have hsum : (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 + x₁ * (2 * y₁ - x₁) + x₂ * (2 * y₂ - x₂) =
        y₁ ^ 2 + y₂ ^ 2 := by ring
    have hz1 : x₁ * (2 * y₁ - x₁) = 0 := by linarith
    have hz2 : x₂ * (2 * y₂ - x₂) = 0 := by linarith
    have hx₁0 : x₁ = 0 := by
      rcases mul_eq_zero.mp hz1 with h | h
      · exact h
      · linarith
    have hx₂0 : x₂ = 0 := by
      rcases mul_eq_zero.mp hz2 with h | h
      · exact h
      · linarith
    exact hxa ⟨hx₁0, hx₂0⟩
  · have h1 : 0 ≤ (1 - y₁) * (1 + y₁ - 2 * x₁) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ y₂ * (2 * x₂ - y₂) := mul_nonneg hy₂ (by linarith)
    have hsum : (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 +
        (1 - y₁) * (1 + y₁ - 2 * x₁) + y₂ * (2 * x₂ - y₂) =
        (x₁ - 1) ^ 2 + x₂ ^ 2 := by ring
    have hz1 : (1 - y₁) * (1 + y₁ - 2 * x₁) = 0 := by linarith
    have hz2 : y₂ * (2 * x₂ - y₂) = 0 := by linarith
    have hy₁1 : y₁ = 1 := by
      rcases mul_eq_zero.mp hz1 with h | h
      · linarith
      · linarith
    have hy₂0 : y₂ = 0 := by
      rcases mul_eq_zero.mp hz2 with h | h
      · exact h
      · linarith
    exact hyb ⟨hy₁1, hy₂0⟩

private lemma lens_opposite_sides {x₁ x₂ y₁ y₂ : ℝ}
    (hx0 : x₁ ^ 2 + x₂ ^ 2 ≤ 1)
    (hx1 : (x₁ - 1) ^ 2 + x₂ ^ 2 ≤ 1)
    (hy0 : y₁ ^ 2 + y₂ ^ 2 ≤ 1)
    (hy1 : (y₁ - 1) ^ 2 + y₂ ^ 2 ≤ 1)
    (hd : (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 = 1)
    (hxa : ¬ (x₁ = 0 ∧ x₂ = 0))
    (hxb : ¬ (x₁ = 1 ∧ x₂ = 0))
    (hya : ¬ (y₁ = 0 ∧ y₂ = 0))
    (hyb : ¬ (y₁ = 1 ∧ y₂ = 0)) : x₂ * y₂ < 0 := by
  by_contra h
  push Not at h
  have hsign : (0 ≤ x₂ ∧ 0 ≤ y₂) ∨ (x₂ ≤ 0 ∧ y₂ ≤ 0) := by
    rcases le_total 0 x₂ with hx | hx
    · rcases le_total 0 y₂ with hy | hy
      · exact Or.inl ⟨hx, hy⟩
      · have : x₂ * y₂ = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hx hy) h
        rcases mul_eq_zero.mp this with hx0' | hy0'
        · exact Or.inr ⟨le_of_eq hx0', hy⟩
        · exact Or.inl ⟨hx, le_of_eq hy0'.symm⟩
    · rcases le_total 0 y₂ with hy | hy
      · have : x₂ * y₂ = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg hx hy) h
        rcases mul_eq_zero.mp this with hx0' | hy0'
        · exact Or.inl ⟨le_of_eq hx0'.symm, hy⟩
        · exact Or.inr ⟨hx, le_of_eq hy0'⟩
      · exact Or.inr ⟨hx, hy⟩
  rcases hsign with ⟨hx₂, hy₂⟩ | ⟨hx₂, hy₂⟩
  · rcases le_total x₁ y₁ with hxy₁ | hyx₁
    · exact lens_upper_contradiction hx0 hx1 hy0 hy1 hd hxa hyb hx₂ hy₂ hxy₁
    · exact lens_upper_contradiction hy0 hy1 hx0 hx1
        (by have : (y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 = (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 := by ring
            linarith) hya hxb hy₂ hx₂ hyx₁
  · rcases le_total x₁ y₁ with hxy₁ | hyx₁
    · exact @lens_upper_contradiction x₁ (-x₂) y₁ (-y₂)
        (by simpa only [neg_sq] using hx0) (by simpa only [neg_sq] using hx1)
        (by simpa only [neg_sq] using hy0) (by simpa only [neg_sq] using hy1)
        (by have : (x₁ - y₁) ^ 2 + (-x₂ - -y₂) ^ 2 = (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 := by ring
            linarith)
        (fun ⟨h1, h2⟩ => hxa ⟨h1, by linarith⟩)
        (fun ⟨h1, h2⟩ => hyb ⟨h1, by linarith⟩)
        (by linarith) (by linarith) hxy₁
    · exact @lens_upper_contradiction y₁ (-y₂) x₁ (-x₂)
        (by simpa only [neg_sq] using hy0) (by simpa only [neg_sq] using hy1)
        (by simpa only [neg_sq] using hx0) (by simpa only [neg_sq] using hx1)
        (by have : (y₁ - x₁) ^ 2 + (-y₂ - -x₂) ^ 2 = (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 := by ring
            linarith)
        (fun ⟨h1, h2⟩ => hya ⟨h1, by linarith⟩)
        (fun ⟨h1, h2⟩ => hxb ⟨h1, by linarith⟩)
        (by linarith) (by linarith) hyx₁

private def cross2 (a b z : Pt) : ℝ :=
  (b 0 - a 0) * (z 1 - a 1) - (b 1 - a 1) * (z 0 - a 0)

private lemma diam_cross_neg {c : ℝ} (hc : 0 < c) {a b x y : Pt}
    (hab : dist a b = c) (hxy : dist x y = c)
    (hax : dist a x ≤ c) (hbx : dist b x ≤ c)
    (hay : dist a y ≤ c) (hby : dist b y ≤ c)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) :
    cross2 a b x * cross2 a b y < 0 := by
  have hc2 : 0 < c ^ 2 := by positivity
  set dx := b 0 - a 0
  set dy := b 1 - a 1
  have hdxdy : dx ^ 2 + dy ^ 2 = c ^ 2 := by
    have h := dist_sq_eq_coords a b
    rw [hab] at h
    nlinarith
  set x₁ := ((x 0 - a 0) * dx + (x 1 - a 1) * dy) / c ^ 2
  set x₂ := cross2 a b x / c ^ 2
  set y₁ := ((y 0 - a 0) * dx + (y 1 - a 1) * dy) / c ^ 2
  set y₂ := cross2 a b y / c ^ 2
  have hnorm_a : ∀ z : Pt,
      (((z 0 - a 0) * dx + (z 1 - a 1) * dy) / c ^ 2) ^ 2 + (cross2 a b z / c ^ 2) ^ 2 =
      dist a z ^ 2 / c ^ 2 := by
    intro z
    rw [dist_sq_eq_coords]
    have hid : ((z 0 - a 0) * dx + (z 1 - a 1) * dy) ^ 2 + (cross2 a b z) ^ 2 =
        ((a 0 - z 0) ^ 2 + (a 1 - z 1) ^ 2) * (dx ^ 2 + dy ^ 2) := by
      simp only [cross2, dx, dy]
      ring
    field_simp
    rw [hid, hdxdy]
    ring
  have hnorm_b : ∀ z : Pt,
      (((z 0 - a 0) * dx + (z 1 - a 1) * dy) / c ^ 2 - 1) ^ 2 + (cross2 a b z / c ^ 2) ^ 2 =
      dist b z ^ 2 / c ^ 2 := by
    intro z
    rw [dist_sq_eq_coords]
    have hid : ((z 0 - a 0) * dx + (z 1 - a 1) * dy - (dx ^ 2 + dy ^ 2)) ^ 2 +
        (cross2 a b z) ^ 2 =
        ((b 0 - z 0) ^ 2 + (b 1 - z 1) ^ 2) * (dx ^ 2 + dy ^ 2) := by
      simp only [cross2, dx, dy]
      ring
    field_simp
    rw [← hdxdy, hid]
    ring
  have hnorm_diff : (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 = dist x y ^ 2 / c ^ 2 := by
    rw [dist_sq_eq_coords]
    simp only [x₁, x₂, y₁, y₂]
    field_simp
    rw [← hdxdy]
    simp only [cross2, dx, dy]
    ring
  have hx0 : x₁ ^ 2 + x₂ ^ 2 ≤ 1 := by
    rw [hnorm_a x, div_le_one hc2]
    nlinarith [dist_nonneg (x := a) (y := x)]
  have hx1 : (x₁ - 1) ^ 2 + x₂ ^ 2 ≤ 1 := by
    rw [hnorm_b x, div_le_one hc2]
    nlinarith [dist_nonneg (x := b) (y := x)]
  have hy0 : y₁ ^ 2 + y₂ ^ 2 ≤ 1 := by
    rw [hnorm_a y, div_le_one hc2]
    nlinarith [dist_nonneg (x := a) (y := y)]
  have hy1 : (y₁ - 1) ^ 2 + y₂ ^ 2 ≤ 1 := by
    rw [hnorm_b y, div_le_one hc2]
    nlinarith [dist_nonneg (x := b) (y := y)]
  have hd : (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 = 1 := by
    rw [hnorm_diff, hxy, div_self (ne_of_gt hc2)]
  have hneq_a : ∀ z : Pt, z ≠ a →
      ¬ ((((z 0 - a 0) * dx + (z 1 - a 1) * dy) / c ^ 2) = 0 ∧ cross2 a b z / c ^ 2 = 0) := by
    intro z hza ⟨h1, h2⟩
    have h0 := hnorm_a z
    rw [h1, h2] at h0
    have hdz : dist a z = 0 := by
      have hsq : dist a z ^ 2 = 0 := by
        have : dist a z ^ 2 / c ^ 2 = 0 := by linarith
        exact (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hc2)
      exact sq_eq_zero_iff.mp hsq
    exact hza (dist_eq_zero.mp hdz).symm
  have hneq_b : ∀ z : Pt, z ≠ b →
      ¬ ((((z 0 - a 0) * dx + (z 1 - a 1) * dy) / c ^ 2) = 1 ∧ cross2 a b z / c ^ 2 = 0) := by
    intro z hzb ⟨h1, h2⟩
    have h0 := hnorm_b z
    rw [h1, h2] at h0
    have hdz : dist b z = 0 := by
      have hsq : dist b z ^ 2 = 0 := by
        have : dist b z ^ 2 / c ^ 2 = 0 := by linarith
        exact (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hc2)
      exact sq_eq_zero_iff.mp hsq
    exact hzb (dist_eq_zero.mp hdz).symm
  have hneg : x₂ * y₂ < 0 :=
    lens_opposite_sides hx0 hx1 hy0 hy1 hd
      (hneq_a x hxa) (hneq_b x hxb) (hneq_a y hya) (hneq_b y hyb)
  have hmul : x₂ * y₂ = (cross2 a b x * cross2 a b y) / (c ^ 2) ^ 2 := by
    simp only [x₂, y₂]
    ring
  rw [hmul] at hneg
  have hc4 : 0 < (c ^ 2) ^ 2 := by positivity
  have hmul2 : (cross2 a b x * cross2 a b y) / (c ^ 2) ^ 2 * (c ^ 2) ^ 2 =
      cross2 a b x * cross2 a b y := div_mul_cancel₀ _ (ne_of_gt hc4)
  nlinarith

private lemma no_triangle_and_disjoint_edge {c : ℝ} (hc : 0 < c) {A : Finset Pt}
    (hle : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ c)
    {u v w p q : Pt}
    (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (hp : p ∈ A) (hq : q ∈ A)
    (huv : dist u v = c) (hvw : dist v w = c) (hwu : dist w u = c)
    (hpq : dist p q = c)
    (hpu : p ≠ u) (hpv : p ≠ v) (hpw : p ≠ w)
    (hqu : q ≠ u) (hqv : q ≠ v) (hqw : q ≠ w) : False := by
  have h1 : cross2 p q u * cross2 p q v < 0 :=
    diam_cross_neg hc hpq huv (hle p hp u hu) (hle q hq u hu)
      (hle p hp v hv) (hle q hq v hv) hpu.symm hqu.symm hpv.symm hqv.symm
  have h2 : cross2 p q v * cross2 p q w < 0 :=
    diam_cross_neg hc hpq hvw (hle p hp v hv) (hle q hq v hv)
      (hle p hp w hw) (hle q hq w hw) hpv.symm hqv.symm hpw.symm hqw.symm
  have h3 : cross2 p q w * cross2 p q u < 0 :=
    diam_cross_neg hc hpq hwu (hle p hp w hw) (hle q hq w hw)
      (hle p hp u hu) (hle q hq u hu) hpw.symm hqw.symm hpu.symm hqu.symm
  have hprod_neg :
      (cross2 p q u * cross2 p q v) *
      (cross2 p q v * cross2 p q w) *
      (cross2 p q w * cross2 p q u) < 0 := by
    have h12 : 0 < (cross2 p q u * cross2 p q v) * (cross2 p q v * cross2 p q w) :=
      mul_pos_of_neg_of_neg h1 h2
    exact mul_neg_of_pos_of_neg h12 h3
  have hprod_sq :
      (cross2 p q u * cross2 p q v) *
      (cross2 p q v * cross2 p q w) *
      (cross2 p q w * cross2 p q u) =
      (cross2 p q u * cross2 p q v * cross2 p q w) ^ 2 := by ring
  rw [hprod_sq] at hprod_neg
  exact not_lt.mpr (sq_nonneg _) hprod_neg

private lemma deg_sum_eq_offDiag {α : Type*} [DecidableEq α]
    (V : Finset α) (E : α → α → Prop) [DecidableRel E]
    (hirr : ∀ x, ¬ E x x) :
    ∑ v ∈ V, (V.filter (fun u => E v u)).card =
      (V.offDiag.filter (fun p => E p.1 p.2)).card := by
  have hcard :
      ∑ v ∈ V, (V.filter (fun u => E v u)).card =
      (V.sigma (fun v => V.filter (fun u => E v u))).card := by
    rw [Finset.card_sigma]
  rw [hcard]
  refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter] at hp
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨⟨hp.1, hp.2.1, ?_⟩, hp.2.2⟩
    intro heq
    rw [heq] at hp
    exact hirr p.2 hp.2.2
  · intro p₁ _ p₂ _ h
    cases p₁
    cases p₂
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_offDiag] at hq
    refine ⟨⟨q.1, q.2⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_filter]
    exact ⟨hq.1.1, hq.1.2.1, hq.2⟩

private lemma exists_deg_le_one {α : Type*} [DecidableEq α]
    (V : Finset α) (E : α → α → Prop) [DecidableRel E]
    (hsum : ∑ v ∈ V, (V.filter (fun u => E v u)).card < 2 * V.card) :
    ∃ x ∈ V, (V.filter (fun u => E x u)).card ≤ 1 := by
  by_contra h
  push Not at h
  have hge : 2 * V.card ≤ ∑ v ∈ V, (V.filter (fun u => E v u)).card := by
    calc 2 * V.card = ∑ _v ∈ V, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ V, (V.filter (fun u => E v u)).card :=
        Finset.sum_le_sum (fun v hv => h v hv)
  omega

private lemma indep_four_of_graph {α : Type*} [DecidableEq α]
    (V : Finset α) (E : α → α → Prop) [DecidableRel E]
    (hV : V.card = 7)
    (hsym : ∀ x y, E x y → E y x)
    (hirr : ∀ x, ¬ E x x)
    (hdeg : ∑ v ∈ V, (V.filter (fun u => E v u)).card ≤ 10)
    (hno_tri_edge : ∀ u ∈ V, ∀ v ∈ V, ∀ w ∈ V, ∀ p ∈ V, ∀ q ∈ V,
      E u v → E v w → E w u → E p q →
      p ≠ u → p ≠ v → p ≠ w → q ≠ u → q ≠ v → q ≠ w → False) :
    ∃ Q ⊆ V, Q.card = 4 ∧ ∀ p ∈ Q, ∀ q ∈ Q, ¬ E p q := by
  by_cases htri : ∃ u ∈ V, ∃ v ∈ V, ∃ w ∈ V, E u v ∧ E v w ∧ E w u
  · rcases htri with ⟨u, hu, v, hv, w, hw, huv, hvw, hwu⟩
    have huv_ne : u ≠ v := fun h => hirr u (h ▸ huv)
    have hvw_ne : v ≠ w := fun h => hirr v (h ▸ hvw)
    have hwu_ne : w ≠ u := fun h => hirr w (h ▸ hwu)
    set T : Finset α := {u, v, w}
    have hTsub : T ⊆ V := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hTcard : T.card = 3 := by
      simp [T, huv_ne, hvw_ne, hwu_ne.symm]
    refine ⟨V \ T, Finset.sdiff_subset, ?_, ?_⟩
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, hV, hTcard]
    · intro p hp q hq hpq
      simp only [Finset.mem_sdiff, T, Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq
      exact hno_tri_edge u hu v hv w hw p hp.1 q hq.1 huv hvw hwu hpq
        hp.2.1 hp.2.2.1 hp.2.2.2 hq.2.1 hq.2.2.1 hq.2.2.2
  · push Not at htri
    obtain ⟨x₁, hx₁V, hdeg1⟩ := exists_deg_le_one V E (by omega)
    set N₁ := V.filter (fun u => E x₁ u)
    set S₁ := insert x₁ N₁
    set V₁ := V \ S₁
    have hx₁_not_N₁ : x₁ ∉ N₁ := by
      simp only [N₁, Finset.mem_filter]
      exact fun h => hirr x₁ h.2
    have hS₁_sub : S₁ ⊆ V := by
      intro z hz
      simp only [S₁, N₁, Finset.mem_insert, Finset.mem_filter] at hz
      rcases hz with rfl | h
      · exact hx₁V
      · exact h.1
    have hS₁_card : S₁.card = N₁.card + 1 := Finset.card_insert_of_notMem hx₁_not_N₁
    have hV₁_card : V₁.card = 7 - S₁.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS₁_sub, hV]
    have hV₁_ge5 : 5 ≤ V₁.card := by omega
    have hsum1 : ∑ v ∈ V₁, (V₁.filter (fun u => E v u)).card < 2 * V₁.card := by
      have hle_orig :
          ∑ v ∈ V₁, (V₁.filter (fun u => E v u)).card ≤
          ∑ v ∈ V₁, (V.filter (fun u => E v u)).card := by
        refine Finset.sum_le_sum (fun v _ => Finset.card_le_card ?_)
        intro u hu
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨Finset.sdiff_subset hu.1, hu.2⟩
      have hsplit :
          ∑ v ∈ V₁, (V.filter (fun u => E v u)).card +
          ∑ v ∈ S₁, (V.filter (fun u => E v u)).card =
          ∑ v ∈ V, (V.filter (fun u => E v u)).card := by
        rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hS₁_sub]
      by_cases h0 : N₁.card = 0
      · have hV₁6 : V₁.card = 6 := by omega
        omega
      · have hN₁1 : N₁.card = 1 := by omega
        obtain ⟨y₁, hy₁eq⟩ := Finset.card_eq_one.mp hN₁1
        have hy₁N : y₁ ∈ N₁ := by rw [hy₁eq]; exact Finset.mem_singleton_self y₁
        have hy₁V : y₁ ∈ V := (Finset.mem_filter.mp hy₁N).1
        have hx₁y₁ : E x₁ y₁ := (Finset.mem_filter.mp hy₁N).2
        have hne1 : x₁ ≠ y₁ := fun h => hirr x₁ (h ▸ hx₁y₁)
        have hdeg_y₁ : 1 ≤ (V.filter (fun u => E y₁ u)).card := by
          refine Finset.card_pos.mpr ⟨x₁, Finset.mem_filter.mpr ⟨hx₁V, hsym x₁ y₁ hx₁y₁⟩⟩
        have hS₁eq : S₁ = {x₁, y₁} := by
          simp only [S₁, hy₁eq]
        have hS₁_sum : 2 ≤ ∑ v ∈ S₁, (V.filter (fun u => E v u)).card := by
          rw [hS₁eq, Finset.sum_pair hne1]
          have hdeg_x₁ : (V.filter (fun u => E x₁ u)).card = 1 := hN₁1
          omega
        have hV₁5 : V₁.card = 5 := by omega
        omega
    obtain ⟨x₂, hx₂V₁, hdeg2⟩ := exists_deg_le_one V₁ E hsum1
    set N₂ := V₁.filter (fun u => E x₂ u)
    set S₂ := insert x₂ N₂
    set V₂ := V₁ \ S₂
    have hx₂_not_N₂ : x₂ ∉ N₂ := by
      simp only [N₂, Finset.mem_filter]
      exact fun h => hirr x₂ h.2
    have hS₂_sub : S₂ ⊆ V₁ := by
      intro z hz
      simp only [S₂, N₂, Finset.mem_insert, Finset.mem_filter] at hz
      rcases hz with rfl | h
      · exact hx₂V₁
      · exact h.1
    have hS₂_card : S₂.card = N₂.card + 1 := Finset.card_insert_of_notMem hx₂_not_N₂
    have hV₂_ge3 : 3 ≤ V₂.card := by
      have : V₂.card = V₁.card - S₂.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS₂_sub]
      omega
    obtain ⟨T₃, hT₃sub, hT₃card⟩ := Finset.exists_subset_card_eq hV₂_ge3
    obtain ⟨a, b, c, hab, hac, hbc, hT₃eq⟩ := Finset.card_eq_three.mp hT₃card
    have haV₂ : a ∈ V₂ := hT₃sub (by rw [hT₃eq]; simp)
    have hbV₂ : b ∈ V₂ := hT₃sub (by rw [hT₃eq]; simp)
    have hcV₂ : c ∈ V₂ := hT₃sub (by rw [hT₃eq]; simp)
    have hpair : ∃ x₃ ∈ V₂, ∃ x₄ ∈ V₂, x₃ ≠ x₄ ∧ ¬ E x₃ x₄ := by
      by_cases h1 : E a b
      · by_cases h2 : E b c
        · by_cases h3 : E c a
          · exfalso
            exact htri a (Finset.sdiff_subset (Finset.sdiff_subset haV₂))
              b (Finset.sdiff_subset (Finset.sdiff_subset hbV₂))
              c (Finset.sdiff_subset (Finset.sdiff_subset hcV₂)) h1 h2 h3
          · exact ⟨c, hcV₂, a, haV₂, hac.symm, h3⟩
        · exact ⟨b, hbV₂, c, hcV₂, hbc, h2⟩
      · exact ⟨a, haV₂, b, hbV₂, hab, h1⟩
    obtain ⟨x₃, hx₃V₂, x₄, hx₄V₂, hx₃₄, hnot34⟩ := hpair
    have hx₃V₁ : x₃ ∈ V₁ := Finset.sdiff_subset hx₃V₂
    have hx₄V₁ : x₄ ∈ V₁ := Finset.sdiff_subset hx₄V₂
    have hx₂V : x₂ ∈ V := Finset.sdiff_subset hx₂V₁
    have hx₃V : x₃ ∈ V := Finset.sdiff_subset hx₃V₁
    have hx₄V : x₄ ∈ V := Finset.sdiff_subset hx₄V₁
    have hno1 : ∀ z ∈ V₁, ¬ E x₁ z := by
      intro z hz hxz
      have hzS₁ : z ∈ S₁ := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hz, hxz⟩)
      exact (Finset.mem_sdiff.mp hz).2 hzS₁
    have hno2 : ∀ z ∈ V₂, ¬ E x₂ z := by
      intro z hz hxz
      have hzS₂ : z ∈ S₂ := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hz, hxz⟩)
      exact (Finset.mem_sdiff.mp hz).2 hzS₂
    have hx₁_not_V₁ : x₁ ∉ V₁ := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self x₁ N₁)
    have hx₂_not_V₂ : x₂ ∉ V₂ := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self x₂ N₂)
    have h12 : x₁ ≠ x₂ := fun h => hx₁_not_V₁ (h ▸ hx₂V₁)
    have h13 : x₁ ≠ x₃ := fun h => hx₁_not_V₁ (h ▸ hx₃V₁)
    have h14 : x₁ ≠ x₄ := fun h => hx₁_not_V₁ (h ▸ hx₄V₁)
    have h23 : x₂ ≠ x₃ := fun h => hx₂_not_V₂ (h ▸ hx₃V₂)
    have h24 : x₂ ≠ x₄ := fun h => hx₂_not_V₂ (h ▸ hx₄V₂)
    refine ⟨{x₁, x₂, x₃, x₄}, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    · simp [h12, h13, h14, h23, h24, hx₃₄]
    · intro p hp q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq]
      · exact hirr x₁
      · exact hno1 x₂ hx₂V₁
      · exact hno1 x₃ hx₃V₁
      · exact hno1 x₄ hx₄V₁
      · exact fun h => hno1 x₂ hx₂V₁ (hsym _ _ h)
      · exact hirr x₂
      · exact hno2 x₃ hx₃V₂
      · exact hno2 x₄ hx₄V₂
      · exact fun h => hno1 x₃ hx₃V₁ (hsym _ _ h)
      · exact fun h => hno2 x₃ hx₃V₂ (hsym _ _ h)
      · exact hirr x₃
      · exact hnot34
      · exact fun h => hno1 x₄ hx₄V₁ (hsym _ _ h)
      · exact fun h => hno2 x₄ hx₄V₂ (hsym _ _ h)
      · exact fun h => hnot34 (hsym _ _ h)
      · exact hirr x₄

end OMA.Proof_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1.H2 := by
  classical
  intro A hA7 hD3 c hcD hmax hfreq
  set D := A.offDiag.image (fun p => dist p.1 p.2)
  have hc_pos : 0 < c := by
    obtain ⟨p, hp, hpc⟩ := Finset.mem_image.mp hcD
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    rw [← hpc]
    exact dist_pos.mpr hpne
  have hle : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ c := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      simpa using le_of_lt hc_pos
    · exact hmax (dist x y) (Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩)
  have hEc_card : (A.offDiag.filter (fun p => dist p.1 p.2 = c)).card ≤ 10 := by
    have hE2 : (D.erase c).card = 2 := by
      rw [Finset.card_erase_of_mem hcD, hD3]
    obtain ⟨d₁, d₂, hd₁₂, hDeq⟩ := Finset.card_eq_two.mp hE2
    have hd₁_mem : d₁ ∈ D.erase c := by rw [hDeq]; simp
    have hd₂_mem : d₂ ∈ D.erase c := by rw [hDeq]; simp
    have hd₁_ne : d₁ ≠ c := (Finset.mem_erase.mp hd₁_mem).1
    have hd₂_ne : d₂ ≠ c := (Finset.mem_erase.mp hd₂_mem).1
    have hd₁_D : d₁ ∈ D := (Finset.mem_erase.mp hd₁_mem).2
    have hd₂_D : d₂ ∈ D := (Finset.mem_erase.mp hd₂_mem).2
    have hf1 : 8 ≤ OMA.S_erdos_132.pairMultiplicity A d₁ := hfreq d₁ hd₁_D hd₁_ne
    have hf2 : 8 ≤ OMA.S_erdos_132.pairMultiplicity A d₂ := hfreq d₂ hd₂_D hd₂_ne
    unfold OMA.S_erdos_132.pairMultiplicity at hf1 hf2
    set Fc := A.offDiag.filter (fun p => dist p.1 p.2 = c)
    set F1 := A.offDiag.filter (fun p => dist p.1 p.2 = d₁)
    set F2 := A.offDiag.filter (fun p => dist p.1 p.2 = d₂)
    have hd_c1 : Disjoint Fc F1 := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact hd₁_ne (h2.symm.trans h1)
    have hd_c2 : Disjoint Fc F2 := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact hd₂_ne (h2.symm.trans h1)
    have hd_12 : Disjoint F1 F2 := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact hd₁₂ (h1.symm.trans h2)
    have hsub : (Fc ∪ F1) ∪ F2 ⊆ A.offDiag :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)
    have hcard_union : ((Fc ∪ F1) ∪ F2).card = Fc.card + F1.card + F2.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_c2, hd_12⟩),
          Finset.card_union_of_disjoint hd_c1]
    have hoff : A.offDiag.card = 42 := by
      rw [Finset.offDiag_card, hA7]
    have hle42 : Fc.card + F1.card + F2.card ≤ 42 := by
      rw [← hcard_union, ← hoff]
      exact Finset.card_le_card hsub
    omega
  have hdeg : ∑ v ∈ A, (A.filter (fun u => dist v u = c)).card ≤ 10 := by
    rw [OMA.Proof_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2.deg_sum_eq_offDiag A
        (fun x y => dist x y = c) (fun x h => by rw [dist_self] at h; linarith)]
    exact hEc_card
  exact OMA.Proof_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2.indep_four_of_graph A
    (fun x y => dist x y = c) hA7
    (fun x y h => by rwa [dist_comm])
    (fun x h => by rw [dist_self] at h; linarith)
    hdeg
    (fun u hu v hv w hw p hp q hq huv hvw hwu hpq hpu hpv hpw hqu hqv hqw =>
      OMA.Proof_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2.no_triangle_and_disjoint_edge
        hc_pos hle hu hv hw hp hq huv hvw hwu hpq hpu hpv hpw hqu hqv hqw)
