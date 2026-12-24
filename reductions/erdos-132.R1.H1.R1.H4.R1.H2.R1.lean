import OMAReductions.R_erdos_132_R1_H1_R1_H4_R1

-- Reduction erdos-132.R1.H1.R1.H4.R1.H2.R1 of step erdos-132.R1.H1.R1.H4.R1.H2
-- Source: Jiacheng Shi, Rare Distances in Finite Planar Point Sets and Erdos Problem 132,
--   13 December 2026, https://www.alphaxiv.org/abs/2612.rare-distances-erdos-problem-132
--   (CC BY 4.0), Sections 2-9. The Lean text below is new.
-- Credit: @qadmium

/-! # Frequent distances below the diameter

Suppose that a planar set A with at least five points has at most one rare distance. The
diameter D is rare (Hopf and Pannwitz), so every realised distance below D occurs more than
|A| times. Write s and t for the second and the third largest distance. The four steps follow
Shi's proof that no such set exists.

* H1 (Proposition 3.1 of the paper) finds two diameters whose endpoints are pairwise closer
  than D, and the first inequalities between D, s, t and the least distance.
* H2 (Proposition 4.1) shows that the graph of the diameters has no cycles.
* H3 (Proposition 6.1) excludes 2 * s <= D + t.
* H4 (Proposition 8.1) treats D + t < 2 * s and leaves one figure: a hexagon with three
  diameters and all short diagonals equal to s, and a point z with exactly one endpoint of each
  diameter at distance t.

The proof of main excludes that figure (Lemma 9.1): the two triangles of short diagonals are
concentric, so the squared distances from z to their vertices have the same first two power
sums, which contradicts the position of z. -/

namespace OMA.R_erdos_132_R1_H1_R1_H4_R1_H2_R1

open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- Two separated diameters and the top of the distance spectrum. -/
def H1 : Prop :=
  ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (D : ℝ), 5 ≤ A.card →
    (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D) → (∃ a ∈ A, ∃ b ∈ A, dist a b = D) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → dist a b < D → A.card < pairMultiplicity A (dist a b)) →
    ∃ s t : ℝ, 0 < t ∧ t < s ∧ s < D ∧ D ^ 2 < 2 * s ^ 2 ∧
      A.card < pairMultiplicity A s ∧ A.card < pairMultiplicity A t ∧
      (∀ a ∈ A, ∀ b ∈ A, dist a b = D ∨ dist a b = s ∨ dist a b ≤ t) ∧
      (∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ dist a b < t ∧ s ^ 2 + 2 * dist a b ^ 2 ≤ D ^ 2) ∧
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, dist a b = D ∧ dist c d = D ∧
        dist a c < D ∧ dist a d < D ∧ dist b c < D ∧ dist b d < D

/-- The graph of the diameters is a forest: every nonempty subset has a point with at most one
partner at distance D in it. -/
def H2 : Prop :=
  ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (D s t : ℝ), 5 ≤ A.card →
    (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D) → (∃ a ∈ A, ∃ b ∈ A, dist a b = D) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → dist a b < D → A.card < pairMultiplicity A (dist a b)) →
    0 < t → t < s → s < D → D ^ 2 < 2 * s ^ 2 →
    A.card < pairMultiplicity A s → A.card < pairMultiplicity A t →
    (∀ a ∈ A, ∀ b ∈ A, dist a b = D ∨ dist a b = s ∨ dist a b ≤ t) →
    (∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ dist a b < t ∧ s ^ 2 + 2 * dist a b ^ 2 ≤ D ^ 2) →
    (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, dist a b = D ∧ dist c d = D ∧
      dist a c < D ∧ dist a d < D ∧ dist b c < D ∧ dist b d < D) →
    ∀ S ⊆ A, S.Nonempty → ∃ a ∈ S, (S.filter (fun b => dist a b = D)).card ≤ 1

/-- The case of the larger third distance. -/
def H3 : Prop :=
  ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (D s t : ℝ), 5 ≤ A.card →
    (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D) → (∃ a ∈ A, ∃ b ∈ A, dist a b = D) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → dist a b < D → A.card < pairMultiplicity A (dist a b)) →
    0 < t → t < s → s < D → D ^ 2 < 2 * s ^ 2 →
    A.card < pairMultiplicity A s → A.card < pairMultiplicity A t →
    (∀ a ∈ A, ∀ b ∈ A, dist a b = D ∨ dist a b = s ∨ dist a b ≤ t) →
    (∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ dist a b < t ∧ s ^ 2 + 2 * dist a b ^ 2 ≤ D ^ 2) →
    (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, dist a b = D ∧ dist c d = D ∧
      dist a c < D ∧ dist a d < D ∧ dist b c < D ∧ dist b d < D) →
    (∀ S ⊆ A, S.Nonempty → ∃ a ∈ S, (S.filter (fun b => dist a b = D)).card ≤ 1) →
    D + t < 2 * s

/-- The case of the smaller third distance: only one figure is left. Indices are modulo 6. -/
def H4 : Prop :=
  ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (D s t : ℝ), 5 ≤ A.card →
    (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D) → (∃ a ∈ A, ∃ b ∈ A, dist a b = D) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → dist a b < D → A.card < pairMultiplicity A (dist a b)) →
    0 < t → t < s → s < D → D ^ 2 < 2 * s ^ 2 →
    A.card < pairMultiplicity A s → A.card < pairMultiplicity A t →
    (∀ a ∈ A, ∀ b ∈ A, dist a b = D ∨ dist a b = s ∨ dist a b ≤ t) →
    (∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ dist a b < t ∧ s ^ 2 + 2 * dist a b ^ 2 ≤ D ^ 2) →
    (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, dist a b = D ∧ dist c d = D ∧
      dist a c < D ∧ dist a d < D ∧ dist b c < D ∧ dist b d < D) →
    (∀ S ⊆ A, S.Nonempty → ∃ a ∈ S, (S.filter (fun b => dist a b = D)).card ≤ 1) →
    D + t < 2 * s →
    ∃ p : Fin 6 → EuclideanSpace ℝ (Fin 2), (∀ i, p i ∈ A) ∧
      (∀ i, dist (p i) (p (i + 3)) = D) ∧ (∀ i, dist (p i) (p (i + 2)) = s) ∧
      ∃ z ∈ A, ∀ i, (dist z (p i) = t ∧ dist z (p (i + 3)) < t) ∨
        (dist z (p (i + 3)) = t ∧ dist z (p i) < t)

/-! ## The diameter is rare -/

lemma dsq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma eq_of_sq {x y : EuclideanSpace ℝ (Fin 2)}
    (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 0) : x = y := by
  apply dist_eq_zero.mp
  have h2 := dsq x y
  rw [h] at h2
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h2

lemma dot_lt {x0 x1 y0 y1 L : ℝ} (hx : x0 ^ 2 + x1 ^ 2 = L) (hy : y0 ^ 2 + y1 ^ 2 = L)
    (h : x0 * y1 - x1 * y0 ≠ 0) : x0 * y0 + x1 * y1 < L := by
  have e : (x0 * y0 + x1 * y1) ^ 2 + (x0 * y1 - x1 * y0) ^ 2 = L * L := by
    nth_rewrite 1 [← hx]
    rw [← hy]
    ring
  have h1 : 0 < (x0 * y1 - x1 * y0) ^ 2 := by positivity
  have hL : 0 ≤ L := by rw [← hx]; positivity
  by_contra hn
  have h2 : L ≤ x0 * y0 + x1 * y1 := not_lt.mp hn
  have h3 := mul_le_mul h2 h2 hL (hL.trans h2)
  linarith

/-- The middle one of three neighbours of the origin supports no second disk. -/
lemma mid_core {x0 x1 y0 y1 z0 z1 w0 w1 L : ℝ}
    (hx : x0 ^ 2 + x1 ^ 2 = L) (hy : y0 ^ 2 + y1 ^ 2 = L) (hz : z0 ^ 2 + z1 ^ 2 = L)
    (hwx : (w0 - x0) ^ 2 + (w1 - x1) ^ 2 ≤ L) (hwz : (w0 - z0) ^ 2 + (w1 - z1) ^ 2 ≤ L)
    (hwy : (w0 - y0) ^ 2 + (w1 - y1) ^ 2 = L)
    (h1 : 0 < x0 * y1 - x1 * y0) (h2 : 0 < y0 * z1 - y1 * z0) :
    w0 ^ 2 + w1 ^ 2 = 0 := by
  by_contra hne
  have hW : 0 < w0 ^ 2 + w1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
  have k1 : w0 ^ 2 + w1 ^ 2 ≤ 2 * (w0 * x0 + w1 * x1) := by linarith
  have k2 : w0 ^ 2 + w1 ^ 2 ≤ 2 * (w0 * z0 + w1 * z1) := by linarith
  have k3 : w0 ^ 2 + w1 ^ 2 = 2 * (w0 * y0 + w1 * y1) := by linarith
  have e1 : (x0 * z1 - x1 * z0) * (2 * (w0 * y0 + w1 * y1)) =
      (y0 * z1 - y1 * z0) * (2 * (w0 * x0 + w1 * x1)) +
      (x0 * y1 - x1 * y0) * (2 * (w0 * z0 + w1 * z1)) := by ring
  rw [← k3] at e1
  have g1 := mul_le_mul_of_nonneg_left k1 h2.le
  have g2 := mul_le_mul_of_nonneg_left k2 h1.le
  have g3 : ((y0 * z1 - y1 * z0) + (x0 * y1 - x1 * y0)) * (w0 ^ 2 + w1 ^ 2) ≤
      (x0 * z1 - x1 * z0) * (w0 ^ 2 + w1 ^ 2) := by linarith
  have g4 := le_of_mul_le_mul_right g3 hW
  have e2 : (x0 * z1 - x1 * z0) * (y0 ^ 2 + y1 ^ 2) =
      (y0 * z1 - y1 * z0) * (x0 * y0 + x1 * y1) +
      (x0 * y1 - x1 * y0) * (y0 * z0 + y1 * z1) := by ring
  rw [hy] at e2
  have q1 := dot_lt hx hy h1.ne'
  have q2 := dot_lt hy hz h2.ne'
  have hL : 0 ≤ L := by rw [← hy]; positivity
  have r1 := mul_lt_mul_of_pos_left q1 h2
  have r2 := mul_lt_mul_of_pos_left q2 h1
  have r3 := mul_le_mul_of_nonneg_right g4 hL
  linarith

lemma mid_point {p x y z w : EuclideanSpace ℝ (Fin 2)} {D : ℝ}
    (hx : dist p x = D) (hy : dist p y = D) (hz : dist p z = D)
    (hwx : dist w x ≤ D) (hwz : dist w z ≤ D) (hwy : dist w y = D)
    (h1 : 0 < (x 0 - p 0) * (y 1 - p 1) - (x 1 - p 1) * (y 0 - p 0))
    (h2 : 0 < (y 0 - p 0) * (z 1 - p 1) - (y 1 - p 1) * (z 0 - p 0)) : w = p := by
  have e1 := dsq p x
  have e2 := dsq p y
  have e3 := dsq p z
  have e4 := dsq w x
  have e5 := dsq w z
  have e6 := dsq w y
  have e7 : dist w x ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg hwx 2
  have e8 : dist w z ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg hwz 2
  rw [hx] at e1
  rw [hy] at e2
  rw [hz] at e3
  rw [hwy] at e6
  refine eq_of_sq (mid_core (L := D ^ 2) (x0 := x 0 - p 0) (x1 := x 1 - p 1)
    (y0 := y 0 - p 0) (y1 := y 1 - p 1) (z0 := z 0 - p 0) (z1 := z 1 - p 1)
    ?_ ?_ ?_ ?_ ?_ ?_ h1 h2)
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

lemma det_ne {p x y : EuclideanSpace ℝ (Fin 2)} {D : ℝ} (hD : 0 < D)
    (hx : dist p x = D) (hy : dist p y = D) (hxy : dist x y ≤ D) (hne : x ≠ y) :
    (x 0 - p 0) * (y 1 - p 1) - (x 1 - p 1) * (y 0 - p 0) ≠ 0 := by
  intro h0
  have e1 := dsq p x
  have e2 := dsq p y
  have e3 := dsq x y
  rw [hx] at e1
  rw [hy] at e2
  have h4 : dist x y ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg hxy 2
  have h5 : 0 < dist x y := dist_pos.mpr hne
  have h6 : 0 < dist x y ^ 2 := by positivity
  have hD2 : 0 < D ^ 2 := by positivity
  set k := (x 0 - p 0) * (y 0 - p 0) + (x 1 - p 1) * (y 1 - p 1) with hk
  have e4 : dist x y ^ 2 = 2 * D ^ 2 - 2 * k := by rw [hk]; linarith
  have e5 : k ^ 2 = (D ^ 2) ^ 2 := by
    have : k ^ 2 + ((x 0 - p 0) * (y 1 - p 1) - (x 1 - p 1) * (y 0 - p 0)) ^ 2 =
        ((p 0 - x 0) ^ 2 + (p 1 - x 1) ^ 2) * ((p 0 - y 0) ^ 2 + (p 1 - y 1) ^ 2) := by
      rw [hk]; ring
    rw [h0, ← e1, ← e2] at this
    linarith
  nlinarith

/-- Among three neighbours at distance D one has no other neighbour. -/
lemma exists_mid {p x y z : EuclideanSpace ℝ (Fin 2)} {D : ℝ} (hD : 0 < D)
    (hx : dist p x = D) (hy : dist p y = D) (hz : dist p z = D)
    (hxy : dist x y ≤ D) (hyz : dist y z ≤ D) (hzx : dist z x ≤ D)
    (nxy : x ≠ y) (nyz : y ≠ z) (nzx : z ≠ x) :
    ∃ m, (m = x ∨ m = y ∨ m = z) ∧ ∀ w, dist w x ≤ D → dist w y ≤ D → dist w z ≤ D →
      dist w m = D → w = p := by
  have dA := det_ne hD hx hy hxy nxy
  have dB := det_ne hD hy hz hyz nyz
  have dC := det_ne hD hz hx hzx nzx
  rcases lt_or_gt_of_ne dA with a | a <;> rcases lt_or_gt_of_ne dB with b | b <;>
    rcases lt_or_gt_of_ne dC with c | c
  · exact ⟨y, by simp, fun w h1 h2 h3 h4 =>
      mid_point hz hy hx h3 h1 h4 (by linarith) (by linarith)⟩
  · exact ⟨y, by simp, fun w h1 h2 h3 h4 =>
      mid_point hz hy hx h3 h1 h4 (by linarith) (by linarith)⟩
  · exact ⟨x, by simp, fun w h1 h2 h3 h4 =>
      mid_point hy hx hz h2 h3 h4 (by linarith) (by linarith)⟩
  · exact ⟨z, by simp, fun w h1 h2 h3 h4 =>
      mid_point hy hz hx h2 h1 h4 (by linarith) (by linarith)⟩
  · exact ⟨z, by simp, fun w h1 h2 h3 h4 =>
      mid_point hx hz hy h1 h2 h4 (by linarith) (by linarith)⟩
  · exact ⟨x, by simp, fun w h1 h2 h3 h4 =>
      mid_point hz hx hy h3 h2 h4 (by linarith) (by linarith)⟩
  · exact ⟨y, by simp, fun w h1 h2 h3 h4 =>
      mid_point hx hy hz h1 h3 h4 (by linarith) (by linarith)⟩
  · exact ⟨y, by simp, fun w h1 h2 h3 h4 =>
      mid_point hx hy hz h1 h3 h4 (by linarith) (by linarith)⟩

lemma pair_sum (A : Finset (EuclideanSpace ℝ (Fin 2))) {D : ℝ} (hD : 0 < D) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = D)).card =
      ∑ x ∈ A, (A.filter (fun y => dist x y = D)).card := by
  have h : A.offDiag.filter (fun p => dist p.1 p.2 = D) =
      (A ×ˢ A).filter (fun p => dist p.1 p.2 = D) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2, dist_pos.mp (h3 ▸ hD)⟩, h3⟩
  rw [h, Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]

/-- Hopf and Pannwitz: the diameter occurs at most |A| times. -/
lemma hopf {D : ℝ} (hD : 0 < D) (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hA : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = D)).card ≤ 2 * A.card := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hlow : ∃ m ∈ A, (A.filter (fun y => dist m y = D)).card ≤ 1
    · obtain ⟨m, hm, hdeg⟩ := hlow
      have hi := ih (A.erase m) (Finset.erase_ssubset hm)
        (fun a ha b hb => hA a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      have hsub : A.offDiag.filter (fun p => dist p.1 p.2 = D) ⊆
          ((A.erase m).offDiag.filter (fun p => dist p.1 p.2 = D)) ∪
          (((A.filter (fun y => dist m y = D)).image (fun y => (m, y))) ∪
          ((A.filter (fun y => dist m y = D)).image (fun y => (y, m)))) := by
        rintro ⟨x, y⟩ hxy
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hxy
        obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp h1
        simp only at h2 hx hy hne
        by_cases hxm : x = m
        · subst hxm
          refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, h2⟩, rfl⟩
        · by_cases hym : y = m
          · subst hym
            refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
            exact Finset.mem_image.mpr
              ⟨x, Finset.mem_filter.mpr ⟨hx, (dist_comm _ _).trans h2⟩, rfl⟩
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, h2⟩)
            exact Finset.mem_offDiag.mpr
              ⟨Finset.mem_erase.mpr ⟨hxm, hx⟩, Finset.mem_erase.mpr ⟨hym, hy⟩, hne⟩
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcard2 := Finset.card_union_le
        ((A.filter (fun y => dist m y = D)).image (fun y => (m, y)))
        ((A.filter (fun y => dist m y = D)).image (fun y => (y, m)))
      have i1 := Finset.card_image_le (s := A.filter (fun y => dist m y = D))
        (f := fun y => (m, y))
      have i2 := Finset.card_image_le (s := A.filter (fun y => dist m y = D))
        (f := fun y => (y, m))
      have he := Finset.card_erase_add_one hm
      omega
    · push Not at hlow
      rw [pair_sum A hD]
      have hle : ∀ p ∈ A, (A.filter (fun y => dist p y = D)).card ≤ 2 := by
        intro p hp
        by_contra hgt
        push Not at hgt
        obtain ⟨x, hx, y, hy, z, hz, nxy, nxz, nyz⟩ := Finset.two_lt_card.mp hgt
        obtain ⟨hxA, hx⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyA, hy⟩ := Finset.mem_filter.mp hy
        obtain ⟨hzA, hz⟩ := Finset.mem_filter.mp hz
        obtain ⟨m, hm, hw⟩ := exists_mid hD hx hy hz (hA x hxA y hyA) (hA y hyA z hzA)
          (hA z hzA x hxA) nxy nyz (Ne.symm nxz)
        have hmA : m ∈ A := by
          rcases hm with rfl | rfl | rfl <;> assumption
        have hsub : A.filter (fun y => dist m y = D) ⊆ {p} := by
          intro w hwm
          obtain ⟨hwA, hwm⟩ := Finset.mem_filter.mp hwm
          exact Finset.mem_singleton.mpr (hw w (hA w hwA x hxA) (hA w hwA y hyA)
            (hA w hwA z hzA) ((dist_comm _ _).trans hwm))
        have := Finset.card_le_card hsub
        have h3 := hlow m hmA
        simp only [Finset.card_singleton] at this
        omega
      calc ∑ x ∈ A, (A.filter (fun y => dist x y = D)).card ≤ ∑ _x ∈ A, 2 :=
            Finset.sum_le_sum hle
        _ = 2 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
/-! ## The last figure -/

lemma third {S u0 u1 v0 v1 : ℝ} (hS : 0 < S) (hu : u0 ^ 2 + u1 ^ 2 = S)
    (hv : v0 ^ 2 + v1 ^ 2 = 3 * S) (hd : u0 * v0 + u1 * v1 = 0) :
    ∃ e : ℝ, e ^ 2 = 3 ∧ v0 = -(e * u1) ∧ v1 = e * u0 := by
  have hS' := hS.ne'
  refine ⟨(u0 * v1 - u1 * v0) / S, ?_, ?_, ?_⟩
  · have h : (u0 * v1 - u1 * v0) ^ 2 = 3 * S ^ 2 := by
      have h2 : (u0 * v0 + u1 * v1) ^ 2 + (u0 * v1 - u1 * v0) ^ 2 =
          (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) := by ring
      rw [hd, hu, hv] at h2
      linarith
    rw [div_pow, h]
    field_simp
  · field_simp
    linear_combination (-v0) * hu + u0 * hd
  · field_simp
    linear_combination (-v1) * hu + u1 * hd

/-- Two triangles with the same orientation: a translation or a common centroid. -/
lemma same_orient {p0 p1 q0 q1 r0 r1 e L : ℝ} (he : e ^ 2 = 3)
    (hP : p0 ^ 2 + p1 ^ 2 = L) (hQ : q0 ^ 2 + q1 ^ 2 = L) (hR : r0 ^ 2 + r1 ^ 2 = L)
    (h0 : 2 * r0 = p0 + q0 - e * (q1 - p1)) (h1 : 2 * r1 = p1 + q1 + e * (q0 - p0)) :
    (p0 = q0 ∧ p1 = q1) ∨ (p0 + q0 + r0 = 0 ∧ p1 + q1 + r1 = 0) := by
  have h4 : (2 * r0) ^ 2 + (2 * r1) ^ 2 = 4 * L := by linear_combination 4 * hR
  rw [h0, h1] at h4
  have k1 : e * (p0 * q1 - p1 * q0) = L - (p0 * q0 + p1 * q1) := by
    linear_combination (-1 / 4) * h4 + (1 / 4) * ((q0 - p0) ^ 2 + (q1 - p1) ^ 2) * he + hP + hQ
  have k2 : (p0 * q0 + p1 * q1) ^ 2 + (p0 * q1 - p1 * q0) ^ 2 = L * L := by
    nth_rewrite 1 [← hP]
    rw [← hQ]
    ring
  have k3 : (L - (p0 * q0 + p1 * q1)) * (L + 2 * (p0 * q0 + p1 * q1)) = 0 := by
    have k4 : (L - (p0 * q0 + p1 * q1)) ^ 2 = 3 * (p0 * q1 - p1 * q0) ^ 2 := by
      rw [← k1, mul_pow, he]
    linear_combination (-1 / 2) * k4 + (3 / 2) * (-1 : ℝ) * k2
  rcases mul_eq_zero.mp k3 with h | h
  · left
    have h5 : (p0 - q0) ^ 2 + (p1 - q1) ^ 2 = 0 := by linear_combination hP + hQ + 2 * h
    constructor <;> nlinarith [sq_nonneg (p0 - q0), sq_nonneg (p1 - q1)]
  · right
    have h5 : (3 * (p0 + q0) - e * (q1 - p1)) ^ 2 + (3 * (p1 + q1) + e * (q0 - p0)) ^ 2 = 0 := by
      have h6 : (3 * (p0 + q0) - e * (q1 - p1)) ^ 2 + (3 * (p1 + q1) + e * (q0 - p0)) ^ 2 =
          9 * ((p0 ^ 2 + p1 ^ 2) + (q0 ^ 2 + q1 ^ 2) + 2 * (p0 * q0 + p1 * q1)) +
          e ^ 2 * ((p0 ^ 2 + p1 ^ 2) + (q0 ^ 2 + q1 ^ 2) - 2 * (p0 * q0 + p1 * q1)) -
          12 * (e * (p0 * q1 - p1 * q0)) := by ring
      rw [h6, hP, hQ, he, k1]
      linear_combination 12 * h
    have h7 : 3 * (p0 + q0) - e * (q1 - p1) = 0 := by
      have := sq_nonneg (3 * (p1 + q1) + e * (q0 - p0))
      have h8 : (3 * (p0 + q0) - e * (q1 - p1)) ^ 2 = 0 :=
        le_antisymm (by linarith) (sq_nonneg _)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h8
    have h9 : 3 * (p1 + q1) + e * (q0 - p0) = 0 := by
      have := sq_nonneg (3 * (p0 + q0) - e * (q1 - p1))
      have h8 : (3 * (p1 + q1) + e * (q0 - p0)) ^ 2 = 0 :=
        le_antisymm (by linarith) (sq_nonneg _)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h8
    constructor <;> linarith

lemma sum_sq_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  constructor
  · have h8 : a ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg b]) (sq_nonneg _)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h8
  · have h8 : b ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg a]) (sq_nonneg _)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h8

/-- Two triangles with opposite orientations: two of the three joining vectors agree. Here n and
m are the difference and the sum of two corresponding sides. -/
lemma opp_orient {p0 p1 n0 n1 m0 m1 e : ℝ} (he : e ^ 2 = 3)
    (hmn : m0 * n0 + m1 * n1 = 0)
    (hQ : (p0 + n0) ^ 2 + (p1 + n1) ^ 2 = p0 ^ 2 + p1 ^ 2)
    (hR : (p0 + n0 / 2 - e / 2 * m1) ^ 2 + (p1 + n1 / 2 + e / 2 * m0) ^ 2 = p0 ^ 2 + p1 ^ 2) :
    (n0 = 0 ∧ n1 = 0) ∨ (n0 / 2 - e / 2 * m1 = 0 ∧ n1 / 2 + e / 2 * m0 = 0) ∨
      (-n0 / 2 - e / 2 * m1 = 0 ∧ -n1 / 2 + e / 2 * m0 = 0) := by
  have g1 : (p0 + n0 / 2) * n0 + (p1 + n1 / 2) * n1 = 0 := by linear_combination hQ / 2
  have g2 : e * ((p1 + n1 / 2) * m0 - (p0 + n0 / 2) * m1) =
      ((n0 ^ 2 + n1 ^ 2) - 3 * (m0 ^ 2 + m1 ^ 2)) / 4 := by
    linear_combination hR - hQ / 2 - (m0 ^ 2 + m1 ^ 2) / 4 * he
  have g3 : (n0 ^ 2 + n1 ^ 2) * ((p1 + n1 / 2) * m0 - (p0 + n0 / 2) * m1) = 0 := by
    linear_combination (n1 * m0 - n0 * m1) * g1 +
      (-(p0 + n0 / 2) * n1 + (p1 + n1 / 2) * n0) * hmn
  have g4 : (n0 ^ 2 + n1 ^ 2) * ((n0 ^ 2 + n1 ^ 2) - 3 * (m0 ^ 2 + m1 ^ 2)) = 0 := by
    linear_combination 4 * e * g3 - 4 * (n0 ^ 2 + n1 ^ 2) * g2
  rcases mul_eq_zero.mp g4 with h | h
  · exact Or.inl (sum_sq_zero h)
  · right
    have h5 : ((n0 / 2 - e / 2 * m1) ^ 2 + (n1 / 2 + e / 2 * m0) ^ 2) *
        ((-n0 / 2 - e / 2 * m1) ^ 2 + (-n1 / 2 + e / 2 * m0) ^ 2) = 0 := by
      calc ((n0 / 2 - e / 2 * m1) ^ 2 + (n1 / 2 + e / 2 * m0) ^ 2) *
            ((-n0 / 2 - e / 2 * m1) ^ 2 + (-n1 / 2 + e / 2 * m0) ^ 2)
          = (((n0 ^ 2 + n1 ^ 2) + e ^ 2 * (m0 ^ 2 + m1 ^ 2)) / 4) ^ 2 -
            e ^ 2 * (n1 * m0 - n0 * m1) ^ 2 / 4 := by ring
        _ = (((n0 ^ 2 + n1 ^ 2) + 3 * (m0 ^ 2 + m1 ^ 2)) / 4) ^ 2 -
            3 * (n1 * m0 - n0 * m1) ^ 2 / 4 := by rw [he]
        _ = 0 := by
          linear_combination ((n0 ^ 2 + n1 ^ 2) - 3 * (m0 ^ 2 + m1 ^ 2)) / 16 * h +
            (3 / 4) * (m0 * n0 + m1 * n1) * hmn
    rcases mul_eq_zero.mp h5 with h | h
    · exact Or.inl (sum_sq_zero h)
    · exact Or.inr (sum_sq_zero h)
/-- Three pairs of numbers with equal sums and equal sums of squares: it is impossible that
exactly one member of each pair equals an upper bound T. -/
lemma fin_alg {T X Y C A B W : ℝ} (h1 : X + Y + C = A + B + W)
    (h2 : X ^ 2 + Y ^ 2 + C ^ 2 = A ^ 2 + B ^ 2 + W ^ 2)
    (hx : (X = T ∧ A < T) ∨ (A = T ∧ X < T)) (hy : (Y = T ∧ B < T) ∨ (B = T ∧ Y < T))
    (hc : (C = T ∧ W < T) ∨ (W = T ∧ C < T)) : False := by
  have key : ∀ a b c : ℝ, a < T → b < T → a + b = T + c → a ^ 2 + b ^ 2 = T ^ 2 + c ^ 2 →
      False := by
    intro a b c ha hb hs hq
    have h3 : (T - a) * (T - b) = 0 := by
      have h4 : a * b = T * c := by
        have h5 : (a + b) ^ 2 = (T + c) ^ 2 := by rw [hs]
        linear_combination (1 / 2) * h5 - (1 / 2) * hq
      linear_combination h4 - T * hs
    have h6 := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
    linarith
  rcases hx with ⟨rfl, a⟩ | ⟨rfl, a⟩ <;> rcases hy with ⟨rfl, b⟩ | ⟨rfl, b⟩ <;>
    rcases hc with ⟨rfl, c⟩ | ⟨rfl, c⟩
  · linarith
  · exact key A B C a b (by linarith) (by linarith)
  · exact key A W Y a c (by linarith) (by linarith)
  · exact key Y C A b c (by linarith) (by linarith)
  · exact key B W X b c (by linarith) (by linarith)
  · exact key X C B a c (by linarith) (by linarith)
  · exact key X Y W a b (by linarith) (by linarith)
  · linarith

/-- Two vectors joining corresponding vertices of the triangles cannot agree. -/
lemma no_translate {x y a b : EuclideanSpace ℝ (Fin 2)} {D s : ℝ} (hs : 0 < s)
    (hxy : dist x y = s) (hxa : dist x a = D)
    (hxb : dist x b ≤ D) (hya : dist y a ≤ D)
    (h0 : x 0 - a 0 = y 0 - b 0) (h1 : x 1 - a 1 = y 1 - b 1) : False := by
  have e1 := dsq x y
  have e2 := dsq x a
  have e3 := dsq x b
  have e4 := dsq y a
  rw [hxy] at e1
  rw [hxa] at e2
  have e5 : dist x b ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg hxb 2
  have e6 : dist y a ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg hya 2
  have e7 : dist x b ^ 2 + dist y a ^ 2 = 2 * D ^ 2 + 2 * s ^ 2 := by
    have hb0 : b 0 = y 0 - x 0 + a 0 := by linarith
    have hb1 : b 1 = y 1 - x 1 + a 1 := by linarith
    rw [e3, e4, e1, e2, hb0, hb1]
    ring
  have : 0 < s ^ 2 := by positivity
  linarith

/-- An equilateral triangle is given by one side and an orientation. -/
lemma equilateral {x y c : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs : 0 < s)
    (hxy : dist x y = s) (hyc : dist y c = s) (hcx : dist c x = s) :
    ∃ e : ℝ, e ^ 2 = 3 ∧ 2 * c 0 = x 0 + y 0 - e * (y 1 - x 1) ∧
      2 * c 1 = x 1 + y 1 + e * (y 0 - x 0) := by
  have e1 := dsq x y
  have e2 := dsq y c
  have e3 := dsq c x
  rw [hxy] at e1
  rw [hyc] at e2
  rw [hcx] at e3
  obtain ⟨e, he, h0, h1⟩ := third (S := s ^ 2) (u0 := y 0 - x 0) (u1 := y 1 - x 1)
    (v0 := 2 * c 0 - x 0 - y 0) (v1 := 2 * c 1 - x 1 - y 1) (by positivity)
    (by linarith) (by linarith) (by linarith)
  exact ⟨e, he, by linarith, by linarith⟩

/-- The first two power sums of the squared distances to the vertices of an equilateral
triangle depend only on the side and on the distance to the centroid. -/
lemma power_sums {x y c : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs : 0 < s)
    (hxy : dist x y = s) (hyc : dist y c = s) (hcx : dist c x = s)
    (z : EuclideanSpace ℝ (Fin 2)) {G : ℝ}
    (hG : G = (z 0 - (x 0 + y 0 + c 0) / 3) ^ 2 + (z 1 - (x 1 + y 1 + c 1) / 3) ^ 2) :
    dist z x ^ 2 + dist z y ^ 2 + dist z c ^ 2 = 3 * G + s ^ 2 ∧
      (dist z x ^ 2) ^ 2 + (dist z y ^ 2) ^ 2 + (dist z c ^ 2) ^ 2 =
        3 * G ^ 2 + 4 * G * s ^ 2 + s ^ 4 / 3 := by
  obtain ⟨e, he, hc0, hc1⟩ := equilateral hs hxy hyc hcx
  have hS := dsq y x
  rw [dist_comm, hxy] at hS
  have hc0' : c 0 = (x 0 + y 0 - e * (y 1 - x 1)) / 2 := by linarith
  have hc1' : c 1 = (x 1 + y 1 + e * (y 0 - x 0)) / 2 := by linarith
  set h0 := (x 0 + y 0 + c 0) / 3 - z 0 with hh0
  set h1 := (x 1 + y 1 + c 1) / 3 - z 1 with hh1
  have hG' : G = h0 ^ 2 + h1 ^ 2 := by rw [hG, hh0, hh1]; ring
  have dx : dist z x ^ 2 = G + s ^ 2 / 3 - (h0 * (y 0 - x 0) + h1 * (y 1 - x 1)) +
      e * (h0 * (y 1 - x 1) - h1 * (y 0 - x 0)) / 3 := by
    rw [dsq, hG', hh0, hh1, hc0', hc1']
    linear_combination ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) / 36 * he - (1 / 3) * hS
  have dy : dist z y ^ 2 = G + s ^ 2 / 3 + (h0 * (y 0 - x 0) + h1 * (y 1 - x 1)) +
      e * (h0 * (y 1 - x 1) - h1 * (y 0 - x 0)) / 3 := by
    rw [dsq, hG', hh0, hh1, hc0', hc1']
    linear_combination ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) / 36 * he - (1 / 3) * hS
  have dc : dist z c ^ 2 = G + s ^ 2 / 3 -
      2 * (e * (h0 * (y 1 - x 1) - h1 * (y 0 - x 0))) / 3 := by
    rw [dsq, hG', hh0, hh1, hc0', hc1']
    linear_combination ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) / 9 * he - (1 / 3) * hS
  have hprod : (h0 * (y 0 - x 0) + h1 * (y 1 - x 1)) ^ 2 +
      (h0 * (y 1 - x 1) - h1 * (y 0 - x 0)) ^ 2 = G * s ^ 2 := by
    rw [hG', hS]; ring
  have hesq : (e * (h0 * (y 1 - x 1) - h1 * (y 0 - x 0))) ^ 2 =
      3 * (h0 * (y 1 - x 1) - h1 * (y 0 - x 0)) ^ 2 := by rw [mul_pow, he]
  constructor
  · rw [dx, dy, dc]; ring
  · rw [dx, dy, dc]
    linear_combination 2 * hprod + (2 / 3) * hesq

/-- The figure left by the last step does not exist. -/
lemma no_hexagon {x y c a b w z : EuclideanSpace ℝ (Fin 2)} {D s t : ℝ} (hs : 0 < s)
    (hxy : dist x y = s) (hyc : dist y c = s) (hcx : dist c x = s)
    (hab : dist a b = s) (hbw : dist b w = s) (hwa : dist w a = s)
    (hxa : dist x a = D) (hyb : dist y b = D) (hcw : dist c w = D)
    (hxb : dist x b ≤ D) (hxw : dist x w ≤ D) (hya : dist y a ≤ D)
    (hyw : dist y w ≤ D) (hca : dist c a ≤ D) (hcb : dist c b ≤ D)
    (hzx : (dist z x = t ∧ dist z a < t) ∨ (dist z a = t ∧ dist z x < t))
    (hzy : (dist z y = t ∧ dist z b < t) ∨ (dist z b = t ∧ dist z y < t))
    (hzc : (dist z c = t ∧ dist z w < t) ∨ (dist z w = t ∧ dist z c < t)) : False := by
  obtain ⟨e, he, hc0, hc1⟩ := equilateral hs hxy hyc hcx
  obtain ⟨e', he', hw0, hw1⟩ := equilateral hs hab hbw hwa
  have t1 : ∀ h0 : x 0 - a 0 = y 0 - b 0, x 1 - a 1 = y 1 - b 1 → False := fun h0 h1 =>
    no_translate hs hxy hxa hxb hya h0 h1
  have t2 : ∀ h0 : y 0 - b 0 = c 0 - w 0, y 1 - b 1 = c 1 - w 1 → False := fun h0 h1 =>
    no_translate hs hyc hyb hyw hcb h0 h1
  have t3 : ∀ h0 : c 0 - w 0 = x 0 - a 0, c 1 - w 1 = x 1 - a 1 → False := fun h0 h1 =>
    no_translate hs hcx hcw hca hxw h0 h1
  have e1 := dsq x a
  have e2 := dsq y b
  have e3 := dsq c w
  rw [hxa] at e1
  rw [hyb] at e2
  rw [hcw] at e3
  have hee : e' = e ∨ e' = -e := by
    have : (e' - e) * (e' + e) = 0 := by linear_combination he' - he
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hee with h | h
  · subst h
    have hor := same_orient (e := e') (L := D ^ 2) (p0 := x 0 - a 0) (p1 := x 1 - a 1)
      (q0 := y 0 - b 0) (q1 := y 1 - b 1) (r0 := c 0 - w 0) (r1 := c 1 - w 1) he
      e1.symm e2.symm e3.symm (by linarith) (by linarith)
    rcases hor with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact t1 h0 h1
    · have p1 := power_sums hs hxy hyc hcx z (G := (z 0 - (x 0 + y 0 + c 0) / 3) ^ 2 +
        (z 1 - (x 1 + y 1 + c 1) / 3) ^ 2) rfl
      have p2 := power_sums hs hab hbw hwa z (G := (z 0 - (x 0 + y 0 + c 0) / 3) ^ 2 +
        (z 1 - (x 1 + y 1 + c 1) / 3) ^ 2) (by
          have g0 : x 0 + y 0 + c 0 = a 0 + b 0 + w 0 := by linarith
          have g1 : x 1 + y 1 + c 1 = a 1 + b 1 + w 1 := by linarith
          rw [g0, g1])
      have conv : ∀ u v : EuclideanSpace ℝ (Fin 2),
          (dist z u = t ∧ dist z v < t) ∨ (dist z v = t ∧ dist z u < t) →
          (dist z u ^ 2 = t ^ 2 ∧ dist z v ^ 2 < t ^ 2) ∨
          (dist z v ^ 2 = t ^ 2 ∧ dist z u ^ 2 < t ^ 2) := by
        intro u v huv
        rcases huv with ⟨h, h'⟩ | ⟨h, h'⟩
        · exact Or.inl ⟨by rw [h], pow_lt_pow_left₀ h' dist_nonneg two_ne_zero⟩
        · exact Or.inr ⟨by rw [h], pow_lt_pow_left₀ h' dist_nonneg two_ne_zero⟩
      exact fin_alg (p1.1.trans p2.1.symm) (p1.2.trans p2.2.symm) (conv x a hzx) (conv y b hzy)
        (conv c w hzc)
  · subst h
    have f1 := dsq x y
    have f2 := dsq a b
    rw [hxy] at f1
    rw [hab] at f2
    have hor := opp_orient (e := e) (p0 := x 0 - a 0) (p1 := x 1 - a 1)
      (n0 := (y 0 - x 0) - (b 0 - a 0)) (n1 := (y 1 - x 1) - (b 1 - a 1))
      (m0 := (y 0 - x 0) + (b 0 - a 0)) (m1 := (y 1 - x 1) + (b 1 - a 1)) he
      (by linarith) (by linarith) (by
        have r0 : x 0 - a 0 + (y 0 - x 0 - (b 0 - a 0)) / 2 -
            e / 2 * (y 1 - x 1 + (b 1 - a 1)) = c 0 - w 0 := by linarith
        have r1 : x 1 - a 1 + (y 1 - x 1 - (b 1 - a 1)) / 2 +
            e / 2 * (y 0 - x 0 + (b 0 - a 0)) = c 1 - w 1 := by linarith
        rw [r0, r1]
        linarith)
    rcases hor with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact t1 (by linarith) (by linarith)
    · exact t3 (by linarith) (by linarith)
    · exact t2 (by linarith) (by linarith)

/-! ## The reduction -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_erdos_132_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 A hA _ _
  by_contra hlt
  have hlt : (rareDistances A).card < 2 := not_le.mp hlt
  have hne : A.offDiag.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  obtain ⟨⟨a0, b0⟩, hm, hmax⟩ := A.offDiag.exists_max_image (fun p => dist p.1 p.2) hne
  obtain ⟨ha0, hb0, hab0⟩ := Finset.mem_offDiag.mp hm
  simp only at ha0 hb0 hab0 hmax
  obtain ⟨D, hDdef⟩ : ∃ D, D = dist a0 b0 := ⟨_, rfl⟩
  have hD : 0 < D := by rw [hDdef]; exact dist_pos.mpr hab0
  have hle : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D := by
    intro a ha b hb
    by_cases hab : a = b
    · rw [hab, dist_self]; exact hD.le
    · rw [hDdef]; exact hmax (a, b) (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)
  have hpos : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 ≤ pairMultiplicity A (dist a b) := by
    intro a ha b hb hab
    have hsub : ({(a, b), (b, a)} : Finset _) ⊆
        A.offDiag.filter (fun p => dist p.1 p.2 = dist a b) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
      · rw [Finset.mem_singleton.mp hp]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨hb, ha, hab.symm⟩, dist_comm b a⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h => hab (congrArg Prod.fst h))] at h2
    unfold pairMultiplicity
    omega
  have hreal : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → pairMultiplicity A (dist a b) ≤ A.card →
      dist a b ∈ rareDistances A := by
    intro a ha b hb hab hcard
    unfold rareDistances
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩, hpos a ha b hb hab, hcard⟩
  have hDrare : D ∈ rareDistances A := by
    rw [hDdef]
    refine hreal a0 ha0 b0 hb0 hab0 ?_
    rw [← hDdef]
    have := hopf hD A hle
    unfold pairMultiplicity
    omega
  have hfreq : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → dist a b < D →
      A.card < pairMultiplicity A (dist a b) := by
    intro a ha b hb hab hd
    by_contra hn
    have hr := hreal a ha b hb hab (not_lt.mp hn)
    have : 1 < (rareDistances A).card :=
      Finset.one_lt_card.mpr ⟨_, hr, _, hDrare, hd.ne⟩
    omega
  have hatt : ∃ a ∈ A, ∃ b ∈ A, dist a b = D := ⟨a0, ha0, b0, hb0, hDdef.symm⟩
  obtain ⟨s, t, ht, hts, hsD, hDs, hMs, hMt, hspec, hdelta, hsep⟩ := h1 A D hA hle hatt hfreq
  have hforest := h2 A D s t hA hle hatt hfreq ht hts hsD hDs hMs hMt hspec hdelta hsep
  have hsmall := h3 A D s t hA hle hatt hfreq ht hts hsD hDs hMs hMt hspec hdelta hsep hforest
  obtain ⟨p, hpA, hp3, hp2, z, hzA, hz⟩ := h4 A D s t hA hle hatt hfreq ht hts hsD hDs hMs hMt
    hspec hdelta hsep hforest hsmall
  exact no_hexagon (x := p 0) (y := p 2) (c := p 4) (a := p 3) (b := p 5) (w := p 1) (z := z)
    (D := D) (s := s) (t := t) (ht.trans hts) (hp2 0) (hp2 2) (hp2 4) (hp2 3) (hp2 5) (hp2 1)
    (hp3 0) (hp3 2) (hp3 4) (hle _ (hpA _) _ (hpA _)) (hle _ (hpA _) _ (hpA _))
    (hle _ (hpA _) _ (hpA _)) (hle _ (hpA _) _ (hpA _)) (hle _ (hpA _) _ (hpA _))
    (hle _ (hpA _) _ (hpA _)) (hz 0) (hz 2) (hz 4)
end OMA.R_erdos_132_R1_H1_R1_H4_R1_H2_R1
