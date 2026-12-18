import OMAReductions.R_mo_155196_R2
-- Adapted from the merged proof proofs/mo-155196.R1.H1.lean; see that file for its original credits.

/-!
# Proof for MathOverflow 155196 Reduction Step H1

Proves `OMA.R_mo_155196_R2.H1` (quadrilateralation away from infinity): every finite line
arrangement `lines` in `Plane := EuclideanSpace ℝ (Fin 2)` can be extended to a finite line
arrangement `ext` every bounded complementary component of which is `interior (convexHull ℝ (Set.range v))`
for some `v : Fin 4 → Plane`.

Construction: collect all `x`-coordinates of vertical lines in `lines` together with all
`x`-coordinates of intersections of pairs of non-vertical lines in `lines` into a finite set `X`,
and set `ext := lines ∪ { x = c | c ∈ X }`. On each bounded vertical slab `(a, b)` between
consecutive elements of `X`, no two non-vertical lines cross, so every bounded connected
component of `(⋃ L ∈ ext, L)ᶜ` collapses to `{ p | a < p 0 ∧ p 0 < b ∧ f (p 0) < p 1 ∧ p 1 < g (p 0) }`
for two bounding affine functions `f ≤ g`, which equals the interior of the convex hull of the
four corners `(a, f a)`, `(a, g a)`, `(b, f b)`, `(b, g b)`.
-/

namespace OMA.P_mo_155196_R1_H1

open OMA.S_mo_155196

private noncomputable def mkP (x y : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp]
private lemma mkP_zero (x y : ℝ) : (mkP x y) 0 = x := rfl

@[simp]
private lemma mkP_one (x y : ℝ) : (mkP x y) 1 = y := rfl

private lemma dist_sq_fin2 (P Q : Plane) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private noncomputable def vLine (c : ℝ) : AffineSubspace ℝ Plane where
  carrier := { p : Plane | p 0 = c }
  smul_vsub_vadd_mem' := by
    intro k p₁ p₂ p₃ hp₁ hp₂ hp₃
    change (k • (p₁ -ᵥ p₂) +ᵥ p₃) 0 = c
    have h1 : p₁ 0 = c := hp₁
    have h2 : p₂ 0 = c := hp₂
    have h3 : p₃ 0 = c := hp₃
    simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [h1, h2, h3]
    ring

@[simp]
private lemma mem_vLine {c : ℝ} {p : Plane} : p ∈ vLine c ↔ p 0 = c := Iff.rfl

private lemma vLine_isLine (c : ℝ) : IsLine (vLine c) := by
  refine ⟨⟨mkP c 0, by simp⟩, ?_⟩
  have hdir : (vLine c).direction = ℝ ∙ mkP 0 1 := by
    ext v
    have hc0 : mkP c 0 ∈ vLine c := by simp
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v hc0, mem_vLine]
    change v 0 + (mkP c 0) 0 = c ↔ v ∈ ℝ ∙ mkP 0 1
    rw [mkP_zero, Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨v 1, plane_ext ?_ ?_⟩
      · simp; linarith
      · simp
    · rintro ⟨t, rfl⟩
      simp
  rw [hdir]
  refine finrank_span_singleton ?_
  intro h0
  have h1 := congrArg (fun p : Plane => p 1) h0
  simp at h1

private lemma isLine_cases {L : AffineSubspace ℝ Plane} (hL : IsLine L) :
    (∃ c : ℝ, (L : Set Plane) = { p : Plane | p 0 = c }) ∨
    (∃ m b : ℝ, (L : Set Plane) = { p : Plane | p 1 = m * p 0 + b }) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hL.1
  have hne_bot : L.direction ≠ ⊥ := by
    intro hb
    have hfr := hL.2
    rw [hb, finrank_bot] at hfr
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hdir : ℝ ∙ v = L.direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)
    · rw [finrank_span_singleton hv_ne, hL.2]
  have hmem_iff : ∀ p : Plane, p ∈ L ↔ ∃ t : ℝ, p = t • v +ᵥ p₀ := by
    intro p
    have hvsub := AffineSubspace.vsub_left_mem_direction_iff_mem hp₀ p
    rw [← hdir, Submodule.mem_span_singleton] at hvsub
    constructor
    · intro hp
      obtain ⟨t, ht⟩ := hvsub.mpr hp
      refine ⟨-t, ?_⟩
      rw [neg_smul, ht, vsub_eq_sub, vadd_eq_add]
      abel
    · rintro ⟨t, rfl⟩
      exact hvsub.mp ⟨-t, by simp [vsub_eq_sub, vadd_eq_add]⟩
  by_cases hv0 : v 0 = 0
  · left
    refine ⟨p₀ 0, Set.ext fun p => ?_⟩
    rw [SetLike.mem_coe, hmem_iff]
    change (∃ t : ℝ, p = t • v +ᵥ p₀) ↔ p 0 = p₀ 0
    have hv1 : v 1 ≠ 0 := by
      intro h1
      exact hv_ne (plane_ext (by simpa using hv0) (by simpa using h1))
    constructor
    · rintro ⟨t, rfl⟩
      change t * v 0 + p₀ 0 = p₀ 0
      rw [hv0, mul_zero, zero_add]
    · intro hp0
      refine ⟨(p 1 - p₀ 1) / v 1, plane_ext ?_ ?_⟩
      · change p 0 = ((p 1 - p₀ 1) / v 1) * v 0 + p₀ 0
        rw [hv0, mul_zero, zero_add, hp0]
      · change p 1 = ((p 1 - p₀ 1) / v 1) * v 1 + p₀ 1
        field_simp [hv1]
        ring
  · right
    let m : ℝ := v 1 / v 0
    let b : ℝ := p₀ 1 - m * p₀ 0
    refine ⟨m, b, Set.ext fun p => ?_⟩
    rw [SetLike.mem_coe, hmem_iff]
    change (∃ t : ℝ, p = t • v +ᵥ p₀) ↔ p 1 = m * p 0 + b
    constructor
    · rintro ⟨t, rfl⟩
      change t * v 1 + p₀ 1 = m * (t * v 0 + p₀ 0) + b
      dsimp [m, b]
      field_simp [hv0]
      ring
    · intro hline
      refine ⟨(p 0 - p₀ 0) / v 0, plane_ext ?_ ?_⟩
      · change p 0 = ((p 0 - p₀ 0) / v 0) * v 0 + p₀ 0
        field_simp [hv0]
        ring
      · change p 1 = ((p 0 - p₀ 0) / v 0) * v 1 + p₀ 1
        have hslope : ((p 0 - p₀ 0) / v 0) * v 1 = m * (p 0 - p₀ 0) := by
          dsimp [m]
          field_simp [hv0]
        rw [hslope]
        dsimp [b] at hline
        linarith

private noncomputable def isVert (L : AffineSubspace ℝ Plane) : Prop :=
  ∃ c : ℝ, (L : Set Plane) = { p : Plane | p 0 = c }

private noncomputable def vertCoord (L : AffineSubspace ℝ Plane) : ℝ :=
  Classical.epsilon fun c : ℝ => (L : Set Plane) = { p : Plane | p 0 = c }

private lemma vertCoord_spec {L : AffineSubspace ℝ Plane} (hv : isVert L) :
    (L : Set Plane) = { p : Plane | p 0 = vertCoord L } :=
  Classical.epsilon_spec hv

private noncomputable def nvCoeffs (L : AffineSubspace ℝ Plane) : ℝ × ℝ :=
  Classical.epsilon fun p : ℝ × ℝ => (L : Set Plane) = { q : Plane | q 1 = p.1 * q 0 + p.2 }

private noncomputable def nvSlope (L : AffineSubspace ℝ Plane) : ℝ := (nvCoeffs L).1
private noncomputable def nvConst (L : AffineSubspace ℝ Plane) : ℝ := (nvCoeffs L).2

private lemma nvCoeffs_spec {L : AffineSubspace ℝ Plane} (hL : IsLine L) (hnv : ¬ isVert L) :
    (L : Set Plane) = { q : Plane | q 1 = nvSlope L * q 0 + nvConst L } := by
  have hex : ∃ p : ℝ × ℝ, (L : Set Plane) = { q : Plane | q 1 = p.1 * q 0 + p.2 } := by
    rcases isLine_cases hL with hv | ⟨m, b, hmb⟩
    · exact False.elim (hnv hv)
    · exact ⟨(m, b), hmb⟩
  exact Classical.epsilon_spec hex

private lemma isOpen_coord0_gt (a : ℝ) : IsOpen { p : Plane | a < p 0 } := by
  rw [Metric.isOpen_iff]
  intro p hp
  refine ⟨p 0 - a, sub_pos.mpr hp, fun q hq => ?_⟩
  rw [Metric.mem_ball] at hq
  have hsq : (q 0 - p 0) ^ 2 ≤ dist q p ^ 2 := by
    rw [dist_sq_fin2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hsq' : (q 0 - p 0) ^ 2 < (p 0 - a) ^ 2 := by
    have hdn := dist_nonneg (x := q) (y := p)
    nlinarith
  have habs : |q 0 - p 0| < p 0 - a :=
    (sq_lt_sq₀ (abs_nonneg _) (sub_pos.mpr hp).le).mp (by simpa [sq_abs] using hsq')
  change a < q 0
  linarith [(abs_lt.mp habs).1]

private lemma isOpen_coord0_lt (b : ℝ) : IsOpen { p : Plane | p 0 < b } := by
  rw [Metric.isOpen_iff]
  intro p hp
  refine ⟨b - p 0, sub_pos.mpr hp, fun q hq => ?_⟩
  rw [Metric.mem_ball] at hq
  have hsq : (q 0 - p 0) ^ 2 ≤ dist q p ^ 2 := by
    rw [dist_sq_fin2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hsq' : (q 0 - p 0) ^ 2 < (b - p 0) ^ 2 := by
    have hdn := dist_nonneg (x := q) (y := p)
    nlinarith
  have habs : |q 0 - p 0| < b - p 0 :=
    (sq_lt_sq₀ (abs_nonneg _) (sub_pos.mpr hp).le).mp (by simpa [sq_abs] using hsq')
  change q 0 < b
  linarith [(abs_lt.mp habs).2]

private lemma isOpen_above_line (m b : ℝ) : IsOpen { p : Plane | m * p 0 + b < p 1 } := by
  rw [Metric.isOpen_iff]
  intro p hp
  let δ := p 1 - (m * p 0 + b)
  let r := δ / (|m| + 2)
  have hδ : 0 < δ := sub_pos.mpr hp
  have hm2 : 0 < |m| + 2 := by positivity
  refine ⟨r, div_pos hδ hm2, fun q hq => ?_⟩
  rw [Metric.mem_ball] at hq
  have hd0 : (q 0 - p 0) ^ 2 < r ^ 2 := by
    have hle : (q 0 - p 0) ^ 2 ≤ dist q p ^ 2 := by
      rw [dist_sq_fin2]; exact le_add_of_nonneg_right (sq_nonneg _)
    nlinarith [dist_nonneg (x := q) (y := p)]
  have hd1 : (q 1 - p 1) ^ 2 < r ^ 2 := by
    have hle : (q 1 - p 1) ^ 2 ≤ dist q p ^ 2 := by
      rw [dist_sq_fin2]; exact le_add_of_nonneg_left (sq_nonneg _)
    nlinarith [dist_nonneg (x := q) (y := p)]
  have hq0 : |q 0 - p 0| < r := (sq_lt_sq₀ (abs_nonneg _) (le_of_lt (div_pos hδ hm2))).mp (by simpa [sq_abs] using hd0)
  have hq1 : |q 1 - p 1| < r := (sq_lt_sq₀ (abs_nonneg _) (le_of_lt (div_pos hδ hm2))).mp (by simpa [sq_abs] using hd1)
  have hm_bd : |m * (q 0 - p 0)| ≤ |m| * r := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hq0.le (abs_nonneg m)
  have hmr : |m| * r + r < p 1 - (m * p 0 + b) := by
    have hdiv : (|m| + 1) * r < δ := by
      dsimp [r]
      rw [← mul_div_assoc]
      have h1 : (|m| + 1) < (|m| + 2) := by linarith
      have h2 : (|m| + 1) * δ < (|m| + 2) * δ := mul_lt_mul_of_pos_right h1 hδ
      exact (div_lt_iff₀ hm2).mpr (by linarith)
    dsimp [δ] at hdiv
    linarith
  have hb1 : -r < q 1 - p 1 := (abs_lt.mp hq1).1
  have hbm : m * q 0 - m * p 0 ≤ |m| * r := by
    have := le_trans (le_abs_self _) hm_bd
    linarith
  change m * q 0 + b < q 1
  linarith

private lemma isOpen_below_line (m b : ℝ) : IsOpen { p : Plane | p 1 < m * p 0 + b } := by
  rw [Metric.isOpen_iff]
  intro p hp
  let δ := m * p 0 + b - p 1
  let r := δ / (|m| + 2)
  have hδ : 0 < δ := sub_pos.mpr hp
  have hm2 : 0 < |m| + 2 := by positivity
  refine ⟨r, div_pos hδ hm2, fun q hq => ?_⟩
  rw [Metric.mem_ball] at hq
  have hd0 : (q 0 - p 0) ^ 2 < r ^ 2 := by
    have hle : (q 0 - p 0) ^ 2 ≤ dist q p ^ 2 := by
      rw [dist_sq_fin2]; exact le_add_of_nonneg_right (sq_nonneg _)
    nlinarith [dist_nonneg (x := q) (y := p)]
  have hd1 : (q 1 - p 1) ^ 2 < r ^ 2 := by
    have hle : (q 1 - p 1) ^ 2 ≤ dist q p ^ 2 := by
      rw [dist_sq_fin2]; exact le_add_of_nonneg_left (sq_nonneg _)
    nlinarith [dist_nonneg (x := q) (y := p)]
  have hq0 : |q 0 - p 0| < r := (sq_lt_sq₀ (abs_nonneg _) (le_of_lt (div_pos hδ hm2))).mp (by simpa [sq_abs] using hd0)
  have hq1 : |q 1 - p 1| < r := (sq_lt_sq₀ (abs_nonneg _) (le_of_lt (div_pos hδ hm2))).mp (by simpa [sq_abs] using hd1)
  have hm_bd : |m * (q 0 - p 0)| ≤ |m| * r := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hq0.le (abs_nonneg m)
  have hmr : |m| * r + r < m * p 0 + b - p 1 := by
    have hdiv : (|m| + 1) * r < δ := by
      dsimp [r]
      rw [← mul_div_assoc]
      have h1 : (|m| + 1) < (|m| + 2) := by linarith
      have h2 : (|m| + 1) * δ < (|m| + 2) * δ := mul_lt_mul_of_pos_right h1 hδ
      exact (div_lt_iff₀ hm2).mpr (by linarith)
    dsimp [δ] at hdiv
    linarith
  have hb1 : q 1 - p 1 < r := (abs_lt.mp hq1).2
  have hbm : -(|m| * r) ≤ m * q 0 - m * p 0 := by
    have := neg_abs_le (m * (q 0 - p 0))
    linarith
  change q 1 < m * q 0 + b
  linarith

private lemma convex_le {a x y t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hsum : t₁ + t₂ = 1) (hx : a ≤ x) (hy : a ≤ y) :
    a ≤ t₁ * x + t₂ * y := by
  have h1 := mul_le_mul_of_nonneg_left hx ht₁
  have h2 := mul_le_mul_of_nonneg_left hy ht₂
  have h0 : t₁ * a + t₂ * a = a := by rw [← add_mul, hsum, one_mul]
  linarith

private lemma convex_le_right {b x y t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hsum : t₁ + t₂ = 1) (hx : x ≤ b) (hy : y ≤ b) :
    t₁ * x + t₂ * y ≤ b := by
  have h1 := mul_le_mul_of_nonneg_left hx ht₁
  have h2 := mul_le_mul_of_nonneg_left hy ht₂
  have h0 : t₁ * b + t₂ * b = b := by rw [← add_mul, hsum, one_mul]
  linarith

private lemma convex_lt {a x y t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hsum : t₁ + t₂ = 1) (hx : a < x) (hy : a < y) :
    a < t₁ * x + t₂ * y := by
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · rw [zero_add] at hsum; rw [hsum, zero_mul, zero_add, one_mul]; exact hy
  · have h1 := mul_lt_mul_of_pos_left hx ht₁_pos
    have h2 := mul_le_mul_of_nonneg_left hy.le ht₂
    have h0 : t₁ * a + t₂ * a = a := by rw [← add_mul, hsum, one_mul]
    linarith

private lemma convex_lt_right {b x y t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hsum : t₁ + t₂ = 1) (hx : x < b) (hy : y < b) :
    t₁ * x + t₂ * y < b := by
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · rw [zero_add] at hsum; rw [hsum, zero_mul, zero_add, one_mul]; exact hy
  · have h1 := mul_lt_mul_of_pos_left hx ht₁_pos
    have h2 := mul_le_mul_of_nonneg_left hy.le ht₂
    have h0 : t₁ * b + t₂ * b = b := by rw [← add_mul, hsum, one_mul]
    linarith

private lemma affine_order_preserved
    {m₁ b₁ m₂ b₂ z₀ z₁ : ℝ}
    (hno : ∀ t : ℝ, min z₀ z₁ ≤ t → t ≤ max z₀ z₁ → m₁ ≠ m₂ → t ≠ (b₂ - b₁) / (m₁ - m₂))
    (h0 : m₁ * z₀ + b₁ < m₂ * z₀ + b₂) :
    m₁ * z₁ + b₁ < m₂ * z₁ + b₂ := by
  by_contra hnot
  have h1 : m₂ * z₁ + b₂ ≤ m₁ * z₁ + b₁ := le_of_not_gt hnot
  have hm : m₁ ≠ m₂ := by
    intro heq
    rw [heq] at h0 h1
    linarith
  let t := (b₂ - b₁) / (m₁ - m₂)
  have hm0 : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm
  have hdiff0 : (m₁ - m₂) * (z₀ - t) < 0 := by
    have ht : (m₁ - m₂) * t = b₂ - b₁ := mul_div_cancel₀ _ hm0
    linarith
  have hdiff1 : 0 ≤ (m₁ - m₂) * (z₁ - t) := by
    have ht : (m₁ - m₂) * t = b₂ - b₁ := mul_div_cancel₀ _ hm0
    linarith
  have ht_in : min z₀ z₁ ≤ t ∧ t ≤ max z₀ z₁ := by
    rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
    · have hz0 : t < z₀ := by nlinarith
      have hz1 : z₁ ≤ t := by nlinarith
      exact ⟨le_trans (min_le_right _ _) hz1, le_trans hz0.le (le_max_left _ _)⟩
    · have hz0 : z₀ < t := by nlinarith
      have hz1 : t ≤ z₁ := by nlinarith
      exact ⟨le_trans (min_le_left _ _) hz0.le, le_trans hz1 (le_max_right _ _)⟩
  exact hno t ht_in.1 ht_in.2 hm rfl

private lemma slab_eq_interior_convexHull
    {a b m₁ b₁ m₂ b₂ : ℝ} (hab : a < b)
    (hfg_a : m₁ * a + b₁ ≤ m₂ * a + b₂) (hfg_b : m₁ * b + b₁ ≤ m₂ * b + b₂) :
    let v : Fin 4 → Plane :=
      ![mkP a (m₁ * a + b₁), mkP a (m₂ * a + b₂), mkP b (m₁ * b + b₁), mkP b (m₂ * b + b₂)]
    { p : Plane | a < p 0 ∧ p 0 < b ∧ m₁ * p 0 + b₁ < p 1 ∧ p 1 < m₂ * p 0 + b₂ } =
      interior (convexHull ℝ (Set.range v)) := by
  intro v
  let T : Set Plane :=
    { p : Plane | a ≤ p 0 ∧ p 0 ≤ b ∧ m₁ * p 0 + b₁ ≤ p 1 ∧ p 1 ≤ m₂ * p 0 + b₂ }
  let S : Set Plane :=
    { p : Plane | a < p 0 ∧ p 0 < b ∧ m₁ * p 0 + b₁ < p 1 ∧ p 1 < m₂ * p 0 + b₂ }
  have hconv : Convex ℝ T := by
    intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ hsum
    change a ≤ (t₁ • p₁ + t₂ • p₂) 0 ∧ (t₁ • p₁ + t₂ • p₂) 0 ≤ b ∧
      m₁ * (t₁ • p₁ + t₂ • p₂) 0 + b₁ ≤ (t₁ • p₁ + t₂ • p₂) 1 ∧
      (t₁ • p₁ + t₂ • p₂) 1 ≤ m₂ * (t₁ • p₁ + t₂ • p₂) 0 + b₂
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases hp₁ with ⟨ha1, hb1, hf1, hg1⟩
    rcases hp₂ with ⟨ha2, hb2, hf2, hg2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact convex_le ht₁ ht₂ hsum ha1 ha2
    · exact convex_le_right ht₁ ht₂ hsum hb1 hb2
    · have h0 := convex_le ht₁ ht₂ hsum (sub_nonneg.mpr hf1) (sub_nonneg.mpr hf2)
      have hlin : t₁ * (p₁ 1 - (m₁ * p₁ 0 + b₁)) + t₂ * (p₂ 1 - (m₂ * p₂ 0 + b₂)) =
          t₁ * (p₁ 1 - (m₁ * p₁ 0 + b₁)) + t₂ * (p₂ 1 - (m₂ * p₂ 0 + b₂)) := rfl
      have h_eq : t₁ * (p₁ 1 - (m₁ * p₁ 0 + b₁)) + t₂ * (p₂ 1 - (m₁ * p₂ 0 + b₁)) =
          (t₁ * p₁ 1 + t₂ * p₂ 1) - (m₁ * (t₁ * p₁ 0 + t₂ * p₂ 0) + b₁) := by
        calc t₁ * (p₁ 1 - (m₁ * p₁ 0 + b₁)) + t₂ * (p₂ 1 - (m₁ * p₂ 0 + b₁))
            = (t₁ * p₁ 1 + t₂ * p₂ 1) - (m₁ * (t₁ * p₁ 0 + t₂ * p₂ 0) + (t₁ + t₂) * b₁) := by ring
          _ = (t₁ * p₁ 1 + t₂ * p₂ 1) - (m₁ * (t₁ * p₁ 0 + t₂ * p₂ 0) + b₁) := by rw [hsum, one_mul]
      linarith
    · have h0 := convex_le ht₁ ht₂ hsum (sub_nonneg.mpr hg1) (sub_nonneg.mpr hg2)
      have h_eq : t₁ * (m₂ * p₁ 0 + b₂ - p₁ 1) + t₂ * (m₂ * p₂ 0 + b₂ - p₂ 1) =
          (m₂ * (t₁ * p₁ 0 + t₂ * p₂ 0) + b₂) - (t₁ * p₁ 1 + t₂ * p₂ 1) := by
        calc t₁ * (m₂ * p₁ 0 + b₂ - p₁ 1) + t₂ * (m₂ * p₂ 0 + b₂ - p₂ 1)
            = (m₂ * (t₁ * p₁ 0 + t₂ * p₂ 0) + (t₁ + t₂) * b₂) - (t₁ * p₁ 1 + t₂ * p₂ 1) := by ring
          _ = (m₂ * (t₁ * p₁ 0 + t₂ * p₂ 0) + b₂) - (t₁ * p₁ 1 + t₂ * p₂ 1) := by rw [hsum, one_mul]
      linarith
  have hv_mem : Set.range v ⊆ T := by
    rintro p ⟨i, rfl⟩
    fin_cases i
    · exact ⟨le_rfl, hab.le, le_rfl, hfg_a⟩
    · exact ⟨le_rfl, hab.le, hfg_a, le_rfl⟩
    · exact ⟨hab.le, le_rfl, le_rfl, hfg_b⟩
    · exact ⟨hab.le, le_rfl, hfg_b, le_rfl⟩
  have hT_eq : convexHull ℝ (Set.range v) = T := by
    refine le_antisymm (convexHull_min hv_mem hconv) ?_
    intro p hp
    rcases hp with ⟨hpa, hpb, hpf, hpg⟩
    let s : ℝ := (p 0 - a) / (b - a)
    have hba : 0 < b - a := sub_pos.mpr hab
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hpa) hba.le
    have hs1 : s ≤ 1 := (div_le_one hba).mpr (by linarith)
    let f0 := m₁ * p 0 + b₁
    let g0 := m₂ * p 0 + b₂
    let α : ℝ := if h : f0 < g0 then (p 1 - f0) / (g0 - f0) else 0
    have hα0 : 0 ≤ α := by
      dsimp [α]
      split_ifs with hlt
      · exact div_nonneg (sub_nonneg.mpr hpf) (sub_pos.mpr hlt).le
      · exact le_rfl
    have hα1 : α ≤ 1 := by
      dsimp [α]
      split_ifs with hlt
      · exact (div_le_one (sub_pos.mpr hlt)).mpr (by dsimp [f0, g0] at *; linarith)
      · exact zero_le_one
    let w : Fin 4 → ℝ := ![(1 - s) * (1 - α), (1 - s) * α, s * (1 - α), s * α]
    have hw_nonneg : ∀ i : Fin 4, 0 ≤ w i := by
      intro i
      fin_cases i <;> dsimp [w] <;> nlinarith
    have hw_sum : ∑ i : Fin 4, w i = 1 := by
      rw [Fin.sum_univ_four]
      dsimp [w]
      ring
    have hp_sum : ∑ i : Fin 4, w i • v i = p := by
      apply plane_ext
      · rw [Fin.sum_univ_four]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, v,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mkP_zero]
        have hs_eq : (1 - s) * a + s * b = p 0 := by
          dsimp [s]
          field_simp [hba.ne']
          ring
        have hcalc : (1 - s) * (1 - α) * a + (1 - s) * α * a + s * (1 - α) * b + s * α * b =
            (1 - s) * a + s * b := by ring
        linarith
      · rw [Fin.sum_univ_four]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, v,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mkP_one]
        have hs_eq : (1 - s) * a + s * b = p 0 := by
          dsimp [s]; field_simp [hba.ne']; ring
        have hlin1 : (1 - s) * (m₁ * a + b₁) + s * (m₁ * b + b₁) = f0 := by
          have h1 : (1 - s) * (m₁ * a + b₁) + s * (m₁ * b + b₁) =
              m₁ * ((1 - s) * a + s * b) + b₁ := by ring
          rw [h1, hs_eq]
        have hlin2 : (1 - s) * (m₂ * a + b₂) + s * (m₂ * b + b₂) = g0 := by
          have h2 : (1 - s) * (m₂ * a + b₂) + s * (m₂ * b + b₂) =
              m₂ * ((1 - s) * a + s * b) + b₂ := by ring
          rw [h2, hs_eq]
        have hcomb : (1 - s) * (1 - α) * (m₁ * a + b₁) + (1 - s) * α * (m₂ * a + b₂) +
            s * (1 - α) * (m₁ * b + b₁) + s * α * (m₂ * b + b₂) =
            (1 - α) * ((1 - s) * (m₁ * a + b₁) + s * (m₁ * b + b₁)) +
            α * ((1 - s) * (m₂ * a + b₂) + s * (m₂ * b + b₂)) := by ring
        have hα_eq : (1 - α) * f0 + α * g0 = p 1 := by
          dsimp [α]
          split_ifs with hlt
          · have hgf : g0 - f0 ≠ 0 := (sub_pos.mpr hlt).ne'
            field_simp [hgf]
            ring
          · have hfg_eq : f0 = g0 := le_antisymm (le_trans hpf hpg) (not_lt.mp hlt)
            dsimp [f0, g0] at hfg_eq ⊢
            linarith
        rw [hcomb, hlin1, hlin2, hα_eq]
    rw [← hp_sum]
    exact (convex_convexHull ℝ (Set.range v)).sum_mem
      (fun i _ => hw_nonneg i) hw_sum (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  rw [hT_eq]
  have hS_open : IsOpen S := by
    have hS_eq : S =
        { p : Plane | a < p 0 } ∩ ({ p : Plane | p 0 < b } ∩
        ({ p : Plane | m₁ * p 0 + b₁ < p 1 } ∩ { p : Plane | p 1 < m₂ * p 0 + b₂ })) := by
      ext p; simp [S]
    rw [hS_eq]
    exact (isOpen_coord0_gt a).inter ((isOpen_coord0_lt b).inter
      ((isOpen_above_line m₁ b₁).inter (isOpen_below_line m₂ b₂)))
  have hST : S ⊆ T := by
    intro p hp
    exact ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩
  refine le_antisymm (interior_maximal hST hS_open) ?_
  intro p hp
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let ε := r / 2
  have hε : 0 < ε := half_pos hr_pos
  have mem_T_shift : ∀ dx dy : ℝ, dx ^ 2 + dy ^ 2 < r ^ 2 → mkP (p 0 + dx) (p 1 + dy) ∈ T := by
    intro dx dy hsq
    apply interior_subset
    apply hr_sub
    rw [Metric.mem_ball]
    have hdsq : dist (mkP (p 0 + dx) (p 1 + dy)) p ^ 2 < r ^ 2 := by
      rw [dist_sq_fin2, mkP_zero, mkP_one]
      simpa using hsq
    nlinarith [dist_nonneg (x := mkP (p 0 + dx) (p 1 + dy)) (y := p)]
  have hε2 : ε ^ 2 + 0 ^ 2 < r ^ 2 := by dsimp [ε]; nlinarith
  have hε2' : 0 ^ 2 + ε ^ 2 < r ^ 2 := by dsimp [ε]; nlinarith
  have hpL := mem_T_shift (-ε) 0 (by simpa using hε2)
  have hpR := mem_T_shift ε 0 hε2
  have hpD := mem_T_shift 0 (-ε) (by simpa using hε2')
  have hpU := mem_T_shift 0 ε hε2'
  have hL0 : a ≤ p 0 + -ε := by simpa using hpL.1
  have hR0 : p 0 + ε ≤ b := by simpa using hpR.2.1
  have hD0 : m₁ * p 0 + b₁ ≤ p 1 + -ε := by simpa using hpD.2.2.1
  have hU0 : p 1 + ε ≤ m₂ * p 0 + b₂ := by simpa using hpU.2.2.2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem solution_aux : OMA.R_mo_155196_R2.H1 := by
  classical
  intro lines hfin hline
  let F : Finset (AffineSubspace ℝ Plane) := hfin.toFinset
  let Fv : Finset (AffineSubspace ℝ Plane) := F.filter isVert
  let Fnv : Finset (AffineSubspace ℝ Plane) := F.filter (fun L => ¬ isVert L)
  let X : Finset ℝ :=
    (Fv.image vertCoord) ∪
    (Fnv.product Fnv).image (fun p => (nvConst p.2 - nvConst p.1) / (nvSlope p.1 - nvSlope p.2))
  let ext : Set (AffineSubspace ℝ Plane) := lines ∪ (vLine '' (X : Set ℝ))
  refine ⟨ext, hfin.union (X.finite_toSet.image vLine), Set.subset_union_left, ?_, ?_⟩
  · intro L hL
    rcases hL with hL | ⟨c, _, rfl⟩
    · exact hline L hL
    · exact vLine_isLine c
  intro x hx hbdd
  have hx_X : ∀ x₀ ∈ X, x 0 ≠ x₀ := by
    intro x₀ hx₀ heq
    apply hx
    simp only [Set.mem_iUnion]
    exact ⟨vLine x₀, Or.inr ⟨x₀, hx₀, rfl⟩, by simpa using heq⟩
  have hx_Fnv : ∀ L ∈ Fnv, x 1 ≠ nvSlope L * x 0 + nvConst L := by
    intro L hL heq
    have hLF : L ∈ F := (Finset.mem_filter.mp hL).1
    have hLnv : ¬ isVert L := (Finset.mem_filter.mp hL).2
    have hLlines : L ∈ lines := hfin.mem_toFinset.mp hLF
    have hxL : x ∈ L := by
      rw [← SetLike.mem_coe, nvCoeffs_spec (hline L hLlines) hLnv]
      exact heq
    apply hx
    simp only [Set.mem_iUnion]
    exact ⟨L, Or.inl hLlines, hxL⟩
  let belowX : Finset ℝ := X.filter (fun x₀ => x₀ < x 0)
  let aboveX : Finset ℝ := X.filter (fun x₀ => x 0 < x₀)
  let belowL : Finset (AffineSubspace ℝ Plane) := Fnv.filter (fun L => nvSlope L * x 0 + nvConst L < x 1)
  let aboveL : Finset (AffineSubspace ℝ Plane) := Fnv.filter (fun L => x 1 < nvSlope L * x 0 + nvConst L)
  let Sx : Set Plane :=
    { p : Plane |
      (∀ x₀ ∈ belowX, x₀ < p 0) ∧
      (∀ x₀ ∈ aboveX, p 0 < x₀) ∧
      (∀ L ∈ belowL, nvSlope L * p 0 + nvConst L < p 1) ∧
      (∀ L ∈ aboveL, p 1 < nvSlope L * p 0 + nvConst L) }
  have hx_Sx : x ∈ Sx := by
    refine ⟨fun x₀ hx₀ => (Finset.mem_filter.mp hx₀).2,
      fun x₀ hx₀ => (Finset.mem_filter.mp hx₀).2,
      fun L hL => (Finset.mem_filter.mp hL).2,
      fun L hL => (Finset.mem_filter.mp hL).2⟩
  have hSx_sub : Sx ⊆ OMA.S_mo_155196.Complement ext := by
    intro p hp hp_union
    simp only [Set.mem_iUnion] at hp_union
    rcases hp_union with ⟨L, hL, hpL⟩
    rcases hL with hL | ⟨c, hcX, rfl⟩
    · have hLF : L ∈ F := hfin.mem_toFinset.mpr hL
      by_cases hv : isVert L
      · have hcX : vertCoord L ∈ X := by
          apply Finset.mem_union_left
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hLF, hv⟩)
        have hp0 : p 0 = vertCoord L := by
          rw [vertCoord_spec hv] at hpL
          exact hpL
        rcases lt_or_gt_of_ne (hx_X (vertCoord L) hcX) with hlt | hgt
        · have hmem : vertCoord L ∈ aboveX := Finset.mem_filter.mpr ⟨hcX, hlt⟩
          have := hp.2.1 _ hmem
          linarith
        · have hmem : vertCoord L ∈ belowX := Finset.mem_filter.mpr ⟨hcX, hgt⟩
          have := hp.1 _ hmem
          linarith
      · have hLnv : L ∈ Fnv := Finset.mem_filter.mpr ⟨hLF, hv⟩
        have hp1 : p 1 = nvSlope L * p 0 + nvConst L := by
          rw [nvCoeffs_spec (hline L hL) hv] at hpL
          exact hpL
        rcases lt_or_gt_of_ne (hx_Fnv L hLnv) with hlt | hgt
        · have hmem : L ∈ aboveL := Finset.mem_filter.mpr ⟨hLnv, hlt⟩
          have := hp.2.2.2 _ hmem
          linarith
        · have hmem : L ∈ belowL := Finset.mem_filter.mpr ⟨hLnv, hgt⟩
          have := hp.2.2.1 _ hmem
          linarith
    · change p ∈ vLine c at hpL
      rw [mem_vLine] at hpL
      rcases lt_or_gt_of_ne (hx_X c hcX) with hlt | hgt
      · have := hp.2.1 c (Finset.mem_filter.mpr ⟨hcX, hlt⟩)
        linarith
      · have := hp.1 c (Finset.mem_filter.mpr ⟨hcX, hgt⟩)
        linarith
  have hSx_open : IsOpen Sx := by
    have h1 : IsOpen { p : Plane | ∀ x₀ ∈ belowX, x₀ < p 0 } := by
      have : { p : Plane | ∀ x₀ ∈ belowX, x₀ < p 0 } = ⋂ x₀ ∈ belowX, { p : Plane | x₀ < p 0 } := by
        ext p; simp
      rw [this]
      exact belowX.finite_toSet.isOpen_biInter fun x₀ _ => isOpen_coord0_gt x₀
    have h2 : IsOpen { p : Plane | ∀ x₀ ∈ aboveX, p 0 < x₀ } := by
      have : { p : Plane | ∀ x₀ ∈ aboveX, p 0 < x₀ } = ⋂ x₀ ∈ aboveX, { p : Plane | p 0 < x₀ } := by
        ext p; simp
      rw [this]
      exact aboveX.finite_toSet.isOpen_biInter fun x₀ _ => isOpen_coord0_lt x₀
    have h3 : IsOpen { p : Plane | ∀ L ∈ belowL, nvSlope L * p 0 + nvConst L < p 1 } := by
      have : { p : Plane | ∀ L ∈ belowL, nvSlope L * p 0 + nvConst L < p 1 } =
          ⋂ L ∈ belowL, { p : Plane | nvSlope L * p 0 + nvConst L < p 1 } := by
        ext p; simp
      rw [this]
      exact belowL.finite_toSet.isOpen_biInter fun L _ => isOpen_above_line (nvSlope L) (nvConst L)
    have h4 : IsOpen { p : Plane | ∀ L ∈ aboveL, p 1 < nvSlope L * p 0 + nvConst L } := by
      have : { p : Plane | ∀ L ∈ aboveL, p 1 < nvSlope L * p 0 + nvConst L } =
          ⋂ L ∈ aboveL, { p : Plane | p 1 < nvSlope L * p 0 + nvConst L } := by
        ext p; simp
      rw [this]
      exact aboveL.finite_toSet.isOpen_biInter fun L _ => isOpen_below_line (nvSlope L) (nvConst L)
    have hS_eq : Sx = { p : Plane | ∀ x₀ ∈ belowX, x₀ < p 0 } ∩
        ({ p : Plane | ∀ x₀ ∈ aboveX, p 0 < x₀ } ∩
        ({ p : Plane | ∀ L ∈ belowL, nvSlope L * p 0 + nvConst L < p 1 } ∩
        { p : Plane | ∀ L ∈ aboveL, p 1 < nvSlope L * p 0 + nvConst L })) := by
      ext p; simp [Sx]
    rw [hS_eq]
    exact h1.inter (h2.inter (h3.inter h4))
  have hSx_conv : Convex ℝ Sx := by
    intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ hsum
    change (∀ x₀ ∈ belowX, x₀ < (t₁ • p₁ + t₂ • p₂) 0) ∧
      (∀ x₀ ∈ aboveX, (t₁ • p₁ + t₂ • p₂) 0 < x₀) ∧
      (∀ L ∈ belowL, nvSlope L * (t₁ • p₁ + t₂ • p₂) 0 + nvConst L < (t₁ • p₁ + t₂ • p₂) 1) ∧
      (∀ L ∈ aboveL, (t₁ • p₁ + t₂ • p₂) 1 < nvSlope L * (t₁ • p₁ + t₂ • p₂) 0 + nvConst L)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x₀ hx₀
      exact convex_lt ht₁ ht₂ hsum (hp₁.1 x₀ hx₀) (hp₂.1 x₀ hx₀)
    · intro x₀ hx₀
      exact convex_lt_right ht₁ ht₂ hsum (hp₁.2.1 x₀ hx₀) (hp₂.2.1 x₀ hx₀)
    · intro L hL
      have h0 := convex_lt ht₁ ht₂ hsum (sub_pos.mpr (hp₁.2.2.1 L hL)) (sub_pos.mpr (hp₂.2.2.1 L hL))
      have h_eq : t₁ * (p₁ 1 - (nvSlope L * p₁ 0 + nvConst L)) +
            t₂ * (p₂ 1 - (nvSlope L * p₂ 0 + nvConst L)) =
          (t₁ * p₁ 1 + t₂ * p₂ 1) - (nvSlope L * (t₁ * p₁ 0 + t₂ * p₂ 0) + nvConst L) := by
        calc t₁ * (p₁ 1 - (nvSlope L * p₁ 0 + nvConst L)) +
              t₂ * (p₂ 1 - (nvSlope L * p₂ 0 + nvConst L))
            = (t₁ * p₁ 1 + t₂ * p₂ 1) -
              (nvSlope L * (t₁ * p₁ 0 + t₂ * p₂ 0) + (t₁ + t₂) * nvConst L) := by ring
          _ = (t₁ * p₁ 1 + t₂ * p₂ 1) - (nvSlope L * (t₁ * p₁ 0 + t₂ * p₂ 0) + nvConst L) := by
              rw [hsum, one_mul]
      linarith
    · intro L hL
      have h0 := convex_lt ht₁ ht₂ hsum (sub_pos.mpr (hp₁.2.2.2 L hL)) (sub_pos.mpr (hp₂.2.2.2 L hL))
      have h_eq : t₁ * (nvSlope L * p₁ 0 + nvConst L - p₁ 1) +
            t₂ * (nvSlope L * p₂ 0 + nvConst L - p₂ 1) =
          (nvSlope L * (t₁ * p₁ 0 + t₂ * p₂ 0) + nvConst L) - (t₁ * p₁ 1 + t₂ * p₂ 1) := by
        calc t₁ * (nvSlope L * p₁ 0 + nvConst L - p₁ 1) +
              t₂ * (nvSlope L * p₂ 0 + nvConst L - p₂ 1)
            = (nvSlope L * (t₁ * p₁ 0 + t₂ * p₂ 0) + (t₁ + t₂) * nvConst L) -
              (t₁ * p₁ 1 + t₂ * p₂ 1) := by ring
          _ = (nvSlope L * (t₁ * p₁ 0 + t₂ * p₂ 0) + nvConst L) - (t₁ * p₁ 1 + t₂ * p₂ 1) := by
              rw [hsum, one_mul]
      linarith
  let Vx : Set Plane :=
    (⋃ x₀ ∈ belowX, { p : Plane | p 0 < x₀ }) ∪
    (⋃ x₀ ∈ aboveX, { p : Plane | x₀ < p 0 }) ∪
    (⋃ L ∈ belowL, { p : Plane | p 1 < nvSlope L * p 0 + nvConst L }) ∪
    (⋃ L ∈ aboveL, { p : Plane | nvSlope L * p 0 + nvConst L < p 1 })
  have hVx_open : IsOpen Vx := by
    refine (((isOpen_biUnion fun x₀ _ => isOpen_coord0_lt x₀).union
      (isOpen_biUnion fun x₀ _ => isOpen_coord0_gt x₀)).union
      (isOpen_biUnion fun L _ => isOpen_below_line (nvSlope L) (nvConst L))).union
      (isOpen_biUnion fun L _ => isOpen_above_line (nvSlope L) (nvConst L))
  have hSV_disj : Disjoint Sx Vx := by
    rw [Set.disjoint_left]
    intro p hpS hpV
    simp only [Vx, Set.mem_union, Set.mem_iUnion] at hpV
    rcases hpV with (((⟨x₀, hx₀, hp0⟩ | ⟨x₀, hx₀, hp0⟩) | ⟨L, hL, hp1⟩) | ⟨L, hL, hp1⟩)
    · have := hpS.1 x₀ hx₀; change x₀ < p 0 at this; change p 0 < x₀ at hp0; linarith
    · have := hpS.2.1 x₀ hx₀; change p 0 < x₀ at this; change x₀ < p 0 at hp0; linarith
    · have := hpS.2.2.1 L hL; change _ < p 1 at this; change p 1 < _ at hp1; linarith
    · have := hpS.2.2.2 L hL; change p 1 < _ at this; change _ < p 1 at hp1; linarith
  have hComp_sub : connectedComponentIn (OMA.S_mo_155196.Complement ext) x ⊆ Sx ∪ Vx := by
    intro p hp
    have hpC : p ∈ OMA.S_mo_155196.Complement ext := connectedComponentIn_subset _ _ hp
    by_cases hpS : p ∈ Sx
    · exact Or.inl hpS
    · right
      change ¬ ((∀ x₀ ∈ belowX, x₀ < p 0) ∧ (∀ x₀ ∈ aboveX, p 0 < x₀) ∧
        (∀ L ∈ belowL, nvSlope L * p 0 + nvConst L < p 1) ∧
        (∀ L ∈ aboveL, p 1 < nvSlope L * p 0 + nvConst L)) at hpS
      by_cases h1 : ∀ x₀ ∈ belowX, x₀ < p 0
      · by_cases h2 : ∀ x₀ ∈ aboveX, p 0 < x₀
        · by_cases h3 : ∀ L ∈ belowL, nvSlope L * p 0 + nvConst L < p 1
          · have h4 : ¬ ∀ L ∈ aboveL, p 1 < nvSlope L * p 0 + nvConst L :=
              fun h4 => hpS ⟨h1, h2, h3, h4⟩
            push Not at h4
            obtain ⟨L, hL, hle⟩ := h4
            have hLnv : L ∈ Fnv := (Finset.mem_filter.mp hL).1
            have hLF : L ∈ F := (Finset.mem_filter.mp hLnv).1
            have hp_ne : p 1 ≠ nvSlope L * p 0 + nvConst L := by
              intro heq
              apply hpC
              simp only [Set.mem_iUnion]
              refine ⟨L, Or.inl (hfin.mem_toFinset.mp hLF), ?_⟩
              rw [nvCoeffs_spec (hline L (hfin.mem_toFinset.mp hLF))
                (Finset.mem_filter.mp hLnv).2]
              exact heq
            exact Or.inr (Set.mem_iUnion₂.mpr ⟨L, hL, lt_of_le_of_ne hle hp_ne.symm⟩)
          · push Not at h3
            obtain ⟨L, hL, hle⟩ := h3
            have hLnv : L ∈ Fnv := (Finset.mem_filter.mp hL).1
            have hLF : L ∈ F := (Finset.mem_filter.mp hLnv).1
            have hp_ne : p 1 ≠ nvSlope L * p 0 + nvConst L := by
              intro heq
              apply hpC
              simp only [Set.mem_iUnion]
              refine ⟨L, Or.inl (hfin.mem_toFinset.mp hLF), ?_⟩
              rw [nvCoeffs_spec (hline L (hfin.mem_toFinset.mp hLF))
                (Finset.mem_filter.mp hLnv).2]
              exact heq
            exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨L, hL, lt_of_le_of_ne hle hp_ne⟩))
        · push Not at h2
          obtain ⟨x₀, hx₀, hle⟩ := h2
          have hx₀X : x₀ ∈ X := (Finset.mem_filter.mp hx₀).1
          have hp_ne : p 0 ≠ x₀ := by
            intro heq
            apply hpC
            simp only [Set.mem_iUnion]
            exact ⟨vLine x₀, Or.inr ⟨x₀, hx₀X, rfl⟩, by simpa using heq⟩
          exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x₀, hx₀, lt_of_le_of_ne hle hp_ne.symm⟩)))
      · push Not at h1
        obtain ⟨x₀, hx₀, hle⟩ := h1
        have hx₀X : x₀ ∈ X := (Finset.mem_filter.mp hx₀).1
        have hp_ne : p 0 ≠ x₀ := by
          intro heq
          apply hpC
          simp only [Set.mem_iUnion]
          exact ⟨vLine x₀, Or.inr ⟨x₀, hx₀X, rfl⟩, by simpa using heq⟩
        exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨x₀, hx₀, lt_of_le_of_ne hle hp_ne⟩)))
  have hComp_eq : connectedComponentIn (OMA.S_mo_155196.Complement ext) x = Sx := by
    refine le_antisymm ?_ (hSx_conv.isPreconnected.subset_connectedComponentIn hx_Sx hSx_sub)
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      hSx_open hVx_open hSV_disj hComp_sub ⟨x, mem_connectedComponentIn hx, hx_Sx⟩
  rw [hComp_eq]
  rw [hComp_eq] at hbdd
  obtain ⟨R, hR_pos, hR_ball⟩ : ∃ R : ℝ, 0 < R ∧ Sx ⊆ Metric.ball 0 R := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : Plane) |>.mp hbdd
    refine ⟨max C 0 + 1, by positivity, fun p hp => ?_⟩
    rw [Metric.mem_ball]
    have hdist : dist p 0 ≤ C := hC hp
    linarith [le_max_left C 0]
  have hR_bound : ∀ p ∈ Sx, |p 0| < R ∧ |p 1| < R := by
    intro p hp
    have hball : dist p 0 < R := hR_ball hp
    have hdsq : dist p 0 ^ 2 < R ^ 2 := by nlinarith [dist_nonneg (x := p) (y := 0)]
    have h0sq : p 0 ^ 2 ≤ dist p 0 ^ 2 := by
      rw [dist_sq_fin2]; simp; exact sq_nonneg _
    have h1sq : p 1 ^ 2 ≤ dist p 0 ^ 2 := by
      rw [dist_sq_fin2]; simp; exact sq_nonneg _
    exact ⟨(sq_lt_sq₀ (abs_nonneg _) hR_pos.le).mp (by simpa [sq_abs] using lt_of_le_of_lt h0sq hdsq),
           (sq_lt_sq₀ (abs_nonneg _) hR_pos.le).mp (by simpa [sq_abs] using lt_of_le_of_lt h1sq hdsq)⟩
  have hbelowL_ne : belowL.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    let y0 := x 1 - (R + |x 1| + 1)
    let p := mkP (x 0) y0
    have hp_Sx : p ∈ Sx := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x₀ hx₀
        simpa [p] using (Finset.mem_filter.mp hx₀).2
      · intro x₀ hx₀
        simpa [p] using (Finset.mem_filter.mp hx₀).2
      · intro L hL
        rw [hne] at hL
        exact False.elim (Finset.notMem_empty L hL)
      · intro L hL
        have hlt := (Finset.mem_filter.mp hL).2
        simp only [p, mkP_zero, mkP_one]
        have hy_lt : y0 < x 1 := by dsimp [y0]; linarith [abs_nonneg (x 1)]
        linarith
    have hbd := (hR_bound p hp_Sx).2
    simp only [p, mkP_one] at hbd
    have hle : R + |x 1| + 1 - x 1 ≤ |y0| := by
      dsimp [y0]
      linarith [neg_le_abs (x 1 - (R + |x 1| + 1))]
    linarith [le_abs_self (x 1)]
  have haboveL_ne : aboveL.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    let y0 := x 1 + R + |x 1| + 1
    let p := mkP (x 0) y0
    have hp_Sx : p ∈ Sx := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x₀ hx₀
        simpa [p] using (Finset.mem_filter.mp hx₀).2
      · intro x₀ hx₀
        simpa [p] using (Finset.mem_filter.mp hx₀).2
      · intro L hL
        have hlt := (Finset.mem_filter.mp hL).2
        simp only [p, mkP_zero, mkP_one]
        have hy_gt : x 1 < y0 := by dsimp [y0]; linarith [abs_nonneg (x 1)]
        linarith
      · intro L hL
        rw [hne] at hL
        exact False.elim (Finset.notMem_empty L hL)
    have hbd := (hR_bound p hp_Sx).2
    simp only [p, mkP_one] at hbd
    have hle : y0 ≤ |y0| := le_abs_self _
    dsimp [y0] at hle
    linarith [neg_abs_le (x 1)]
  have hno_cross : ∀ z₀ z₁ : ℝ, (∀ t, min z₀ z₁ ≤ t → t ≤ max z₀ z₁ → t ∉ X) →
      ∀ L₁ ∈ belowL, ∀ L₂ ∈ aboveL,
        nvSlope L₁ * z₀ + nvConst L₁ < nvSlope L₂ * z₀ + nvConst L₂ →
        nvSlope L₁ * z₁ + nvConst L₁ < nvSlope L₂ * z₁ + nvConst L₂ := by
    intro z₀ z₁ hmiss L₁ hL₁ L₂ hL₂ hlt
    refine affine_order_preserved (fun t ht1 ht2 hm hteq => ?_) hlt
    apply hmiss t ht1 ht2
    have hL1nv : L₁ ∈ Fnv := (Finset.mem_filter.mp hL₁).1
    have hL2nv : L₂ ∈ Fnv := (Finset.mem_filter.mp hL₂).1
    apply Finset.mem_union_right
    rw [hteq]
    exact Finset.mem_image.mpr ⟨(L₁, L₂), Finset.mem_product.mpr ⟨hL1nv, hL2nv⟩, rfl⟩
  have hbelowX_ne : belowX.Nonempty := by
    by_contra hne
    have hall : ∀ x₀ ∈ X, x 0 < x₀ := by
      intro x₀ hx₀
      rcases lt_or_gt_of_ne (hx_X x₀ hx₀) with hlt | hgt
      · exact hlt
      · exact False.elim (hne ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hgt⟩⟩)
    let z := x 0 - (R + |x 0| + 1)
    have hz_lt : z < x 0 := by dsimp [z]; linarith [abs_nonneg (x 0)]
    have hmiss : ∀ t, min (x 0) z ≤ t → t ≤ max (x 0) z → t ∉ X := by
      intro t _ htm htX
      have ht_le : t ≤ x 0 := le_trans htm (max_le le_rfl hz_lt.le)
      have := hall t htX
      linarith
    have hpair : ∀ L₁ ∈ belowL, ∀ L₂ ∈ aboveL,
        nvSlope L₁ * z + nvConst L₁ < nvSlope L₂ * z + nvConst L₂ := by
      intro L₁ hL₁ L₂ hL₂
      refine hno_cross (x 0) z hmiss L₁ hL₁ L₂ hL₂ ?_
      have h1 := (Finset.mem_filter.mp hL₁).2
      have h2 := (Finset.mem_filter.mp hL₂).2
      linarith
    let low := belowL.sup' hbelowL_ne (fun L => nvSlope L * z + nvConst L)
    let high := aboveL.inf' haboveL_ne (fun L => nvSlope L * z + nvConst L)
    have hlh : low < high := by
      rw [Finset.lt_inf'_iff]
      intro L₂ hL₂
      rw [Finset.sup'_lt_iff]
      intro L₁ hL₁
      exact hpair L₁ hL₁ L₂ hL₂
    let p := mkP z ((low + high) / 2)
    have hp_Sx : p ∈ Sx := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x₀ hx₀
        exact False.elim (hne ⟨x₀, hx₀⟩)
      · intro x₀ hx₀
        simp only [p, mkP_zero]
        have hxgt := (Finset.mem_filter.mp hx₀).2
        linarith
      · intro L hL
        simp only [p, mkP_zero, mkP_one]
        have hle : nvSlope L * z + nvConst L ≤ low := Finset.le_sup' (fun L => nvSlope L * z + nvConst L) hL
        linarith
      · intro L hL
        simp only [p, mkP_zero, mkP_one]
        have hle : high ≤ nvSlope L * z + nvConst L := Finset.inf'_le (fun L => nvSlope L * z + nvConst L) hL
        linarith
    have hbd := (hR_bound p hp_Sx).1
    simp only [p, mkP_zero] at hbd
    have hle : R + |x 0| + 1 - x 0 ≤ |z| := by
      dsimp [z]
      linarith [neg_le_abs (x 0 - (R + |x 0| + 1))]
    linarith [le_abs_self (x 0)]
  have haboveX_ne : aboveX.Nonempty := by
    by_contra hne
    have hall : ∀ x₀ ∈ X, x₀ < x 0 := by
      intro x₀ hx₀
      rcases lt_or_gt_of_ne (hx_X x₀ hx₀) with hlt | hgt
      · exact False.elim (hne ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hlt⟩⟩)
      · exact hgt
    let z := x 0 + R + |x 0| + 1
    have hz_gt : x 0 < z := by dsimp [z]; linarith [abs_nonneg (x 0)]
    have hmiss : ∀ t, min (x 0) z ≤ t → t ≤ max (x 0) z → t ∉ X := by
      intro t htm _ htX
      have ht_ge : x 0 ≤ t := le_trans (le_min le_rfl hz_gt.le) htm
      have := hall t htX
      linarith
    have hpair : ∀ L₁ ∈ belowL, ∀ L₂ ∈ aboveL,
        nvSlope L₁ * z + nvConst L₁ < nvSlope L₂ * z + nvConst L₂ := by
      intro L₁ hL₁ L₂ hL₂
      refine hno_cross (x 0) z hmiss L₁ hL₁ L₂ hL₂ ?_
      have h1 := (Finset.mem_filter.mp hL₁).2
      have h2 := (Finset.mem_filter.mp hL₂).2
      linarith
    let low := belowL.sup' hbelowL_ne (fun L => nvSlope L * z + nvConst L)
    let high := aboveL.inf' haboveL_ne (fun L => nvSlope L * z + nvConst L)
    have hlh : low < high := by
      rw [Finset.lt_inf'_iff]
      intro L₂ hL₂
      rw [Finset.sup'_lt_iff]
      intro L₁ hL₁
      exact hpair L₁ hL₁ L₂ hL₂
    let p := mkP z ((low + high) / 2)
    have hp_Sx : p ∈ Sx := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x₀ hx₀
        simp only [p, mkP_zero]
        have hxlt := (Finset.mem_filter.mp hx₀).2
        linarith
      · intro x₀ hx₀
        exact False.elim (hne ⟨x₀, hx₀⟩)
      · intro L hL
        simp only [p, mkP_zero, mkP_one]
        have hle : nvSlope L * z + nvConst L ≤ low := Finset.le_sup' (fun L => nvSlope L * z + nvConst L) hL
        linarith
      · intro L hL
        simp only [p, mkP_zero, mkP_one]
        have hle : high ≤ nvSlope L * z + nvConst L := Finset.inf'_le (fun L => nvSlope L * z + nvConst L) hL
        linarith
    have hbd := (hR_bound p hp_Sx).1
    simp only [p, mkP_zero] at hbd
    have hle : z ≤ |z| := le_abs_self _
    dsimp [z] at hle
    linarith [neg_abs_le (x 0)]
  let a := belowX.max' hbelowX_ne
  let b := aboveX.min' haboveX_ne
  have ha_mem : a ∈ belowX := Finset.max'_mem belowX hbelowX_ne
  have hb_mem : b ∈ aboveX := Finset.min'_mem aboveX haboveX_ne
  have ha_lt : a < x 0 := (Finset.mem_filter.mp ha_mem).2
  have hb_gt : x 0 < b := (Finset.mem_filter.mp hb_mem).2
  have hab : a < b := lt_trans ha_lt hb_gt
  have hmiss_ab : ∀ t, a < t → t < b → t ∉ X := by
    intro t hta htb htX
    rcases lt_or_gt_of_ne (hx_X t htX) with hgt | hlt
    · have := Finset.min'_le aboveX t (Finset.mem_filter.mpr ⟨htX, hgt⟩)
      change b ≤ t at this
      linarith
    · have := Finset.le_max' belowX t (Finset.mem_filter.mpr ⟨htX, hlt⟩)
      change t ≤ a at this
      linarith
  obtain ⟨L₁, hL₁, hL₁_max⟩ := belowL.exists_max_image (fun L => nvSlope L * x 0 + nvConst L) hbelowL_ne
  obtain ⟨L₂, hL₂, hL₂_min⟩ := aboveL.exists_min_image (fun L => nvSlope L * x 0 + nvConst L) haboveL_ne
  let m₁ := nvSlope L₁
  let b₁ := nvConst L₁
  let m₂ := nvSlope L₂
  let b₂ := nvConst L₂
  have hL_bot : ∀ z, a < z → z < b → ∀ L ∈ belowL, nvSlope L * z + nvConst L ≤ m₁ * z + b₁ := by
    intro z hza hzb L hL
    have hle0 : nvSlope L * x 0 + nvConst L ≤ m₁ * x 0 + b₁ := hL₁_max L hL
    rcases lt_or_eq_of_le hle0 with hlt0 | heq0
    · refine le_of_lt (affine_order_preserved (fun t ht1 ht2 hm hteq => ?_) hlt0)
      apply hmiss_ab t
      · exact lt_of_lt_of_le (lt_min ha_lt hza) ht1
      · exact lt_of_le_of_lt ht2 (max_lt hb_gt hzb)
      · apply Finset.mem_union_right
        rw [hteq]
        exact Finset.mem_image.mpr ⟨(L, L₁),
          Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hL).1, (Finset.mem_filter.mp hL₁).1⟩, rfl⟩
    · by_cases hm : nvSlope L = m₁
      · have hceq : nvConst L = b₁ := by rw [hm] at heq0; linarith
        rw [hm, hceq]
      · exfalso
        apply hx_X (x 0)
        · have hx0_eq : x 0 = (b₁ - nvConst L) / (nvSlope L - m₁) := by
            have hm0 : nvSlope L - m₁ ≠ 0 := sub_ne_zero.mpr hm
            field_simp [hm0]
            linarith
          apply Finset.mem_union_right
          rw [hx0_eq]
          exact Finset.mem_image.mpr ⟨(L, L₁),
            Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hL).1, (Finset.mem_filter.mp hL₁).1⟩, rfl⟩
        · rfl
  have hL_top : ∀ z, a < z → z < b → ∀ L ∈ aboveL, m₂ * z + b₂ ≤ nvSlope L * z + nvConst L := by
    intro z hza hzb L hL
    have hle0 : m₂ * x 0 + b₂ ≤ nvSlope L * x 0 + nvConst L := hL₂_min L hL
    rcases lt_or_eq_of_le hle0 with hlt0 | heq0
    · refine le_of_lt (affine_order_preserved (fun t ht1 ht2 hm hteq => ?_) hlt0)
      apply hmiss_ab t
      · exact lt_of_lt_of_le (lt_min ha_lt hza) ht1
      · exact lt_of_le_of_lt ht2 (max_lt hb_gt hzb)
      · apply Finset.mem_union_right
        rw [hteq]
        exact Finset.mem_image.mpr ⟨(L₂, L),
          Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hL₂).1, (Finset.mem_filter.mp hL).1⟩, rfl⟩
    · by_cases hm : m₂ = nvSlope L
      · have hceq : b₂ = nvConst L := by rw [hm] at heq0; linarith
        rw [hm, hceq]
      · exfalso
        apply hx_X (x 0)
        · have hx0_eq : x 0 = (nvConst L - b₂) / (m₂ - nvSlope L) := by
            have hm0 : m₂ - nvSlope L ≠ 0 := sub_ne_zero.mpr hm
            field_simp [hm0]
            linarith
          apply Finset.mem_union_right
          rw [hx0_eq]
          exact Finset.mem_image.mpr ⟨(L₂, L),
            Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hL₂).1, (Finset.mem_filter.mp hL).1⟩, rfl⟩
        · rfl
  have hSx_slab :
      Sx = { p : Plane | a < p 0 ∧ p 0 < b ∧ m₁ * p 0 + b₁ < p 1 ∧ p 1 < m₂ * p 0 + b₂ } := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.1 a ha_mem, hp.2.1 b hb_mem, hp.2.2.1 L₁ hL₁, hp.2.2.2 L₂ hL₂⟩
    · rintro ⟨hpa, hpb, hpbot, hptop⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x₀ hx₀
        exact lt_of_le_of_lt (Finset.le_max' belowX x₀ hx₀) hpa
      · intro x₀ hx₀
        exact lt_of_lt_of_le hpb (Finset.min'_le aboveX x₀ hx₀)
      · intro L hL
        exact lt_of_le_of_lt (hL_bot (p 0) hpa hpb L hL) hpbot
      · intro L hL
        exact lt_of_lt_of_le hptop (hL_top (p 0) hpa hpb L hL)
  have hfg0 : m₁ * x 0 + b₁ < m₂ * x 0 + b₂ := by
    have h1 := (Finset.mem_filter.mp hL₁).2
    have h2 := (Finset.mem_filter.mp hL₂).2
    linarith
  have hfg_a : m₁ * a + b₁ ≤ m₂ * a + b₂ := by
    by_contra hnot
    have hgt : m₂ * a + b₂ < m₁ * a + b₁ := lt_of_not_ge hnot
    have hm : m₁ ≠ m₂ := by
      intro heq
      rw [heq] at hfg0 hgt
      linarith
    let t := (b₂ - b₁) / (m₁ - m₂)
    have hm0 : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm
    have ht_eq : (m₁ - m₂) * t = b₂ - b₁ := mul_div_cancel₀ _ hm0
    have hdiff_a : 0 < (m₁ - m₂) * (a - t) := by
      have he : (m₁ - m₂) * (a - t) = m₁ * a - m₂ * a - (m₁ - m₂) * t := by ring
      rw [he, ht_eq]
      linarith
    have hdiff_x : (m₁ - m₂) * (x 0 - t) < 0 := by
      have he : (m₁ - m₂) * (x 0 - t) = m₁ * x 0 - m₂ * x 0 - (m₁ - m₂) * t := by ring
      rw [he, ht_eq]
      linarith
    have hta : a < t := by
      rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos <;> nlinarith
    have htx : t < x 0 := by
      rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos <;> nlinarith
    apply hmiss_ab t hta (lt_trans htx hb_gt)
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(L₁, L₂),
      Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hL₁).1, (Finset.mem_filter.mp hL₂).1⟩, rfl⟩
  have hfg_b : m₁ * b + b₁ ≤ m₂ * b + b₂ := by
    by_contra hnot
    have hgt : m₂ * b + b₂ < m₁ * b + b₁ := lt_of_not_ge hnot
    have hm : m₁ ≠ m₂ := by
      intro heq
      rw [heq] at hfg0 hgt
      linarith
    let t := (b₂ - b₁) / (m₁ - m₂)
    have hm0 : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm
    have ht_eq : (m₁ - m₂) * t = b₂ - b₁ := mul_div_cancel₀ _ hm0
    have hdiff_b : 0 < (m₁ - m₂) * (b - t) := by
      have he : (m₁ - m₂) * (b - t) = m₁ * b - m₂ * b - (m₁ - m₂) * t := by ring
      rw [he, ht_eq]
      linarith
    have hdiff_x : (m₁ - m₂) * (x 0 - t) < 0 := by
      have he : (m₁ - m₂) * (x 0 - t) = m₁ * x 0 - m₂ * x 0 - (m₁ - m₂) * t := by ring
      rw [he, ht_eq]
      linarith
    have htx : x 0 < t := by
      rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos <;> nlinarith
    have htb : t < b := by
      rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos <;> nlinarith
    apply hmiss_ab t (lt_trans ha_lt htx) htb
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(L₁, L₂),
      Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hL₁).1, (Finset.mem_filter.mp hL₂).1⟩, rfl⟩
  rw [hSx_slab, slab_eq_interior_convexHull hab hfg_a hfg_b]
  exact ⟨_, rfl⟩

end OMA.P_mo_155196_R1_H1

theorem OMA.solution : OMA.R_mo_155196_R2.H1 :=
  OMA.P_mo_155196_R1_H1.solution_aux
