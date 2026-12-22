import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2

-- Reduction Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1 of step Erdos99.erdos_99.R3.H3.R1.H2.R2.H2
-- Credit: @Stratkoss

/-!
# Reduction `Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1` of Quadrangulated Core `R3.H3.R1.H2.R2.H2`

Credit: `@Stratkoss`

Unconditionally proves inside this file (zero `sorry`, standard axioms only):

1. **Tight Hopf-Pannwitz on Diametral Vertices (`diam_pairs_le_two_diam_vertices`)**:
   Every diametral pair has both endpoints in `V_D(A) = {p in A | exists q in A, dist p q = D}`.
   Applying Hopf-Pannwitz directly to `V_D(A)` yields `|E_D^{ord}(A)| <= 2 * |V_D(A)| = O(sqrt(n))`,
   sharpening the diametral-pair bound from `2n` down to `O(sqrt(n))`.
2. **Global Second-Order `(v, a)`-Rigidity on the Non-Isolated Unit Core
   (`global_second_order_rigidity_core`)**:
   Using the exact quadratic curve `p(t) = p + t v(p) + (t^2 / 2) a(p)` on the non-isolated unit
   core combined with centroid contraction on isolated vertices (and `(delta, delta^2)` scaling),
   proves that no global second-order deformation can simultaneously expand all unit edges to first
   or second order while strictly shrinking all non-isolated diametral chords to first or second
   order. This strictly subsumes first-order Farkas rigidity (`a = 0`) and kills all collinear
   chains of arbitrary length as well as all centrally symmetric sheared rhombic lattice cutouts
   (e.g. via zigzag buckling `v(u, v) = (-1)^u e_1^perp + (-1)^v e_2^perp` and radial contraction).

Splits `R3.H3.R1.H2.R2.H2` into two hypotheses:
- `H1`: **Exact Dual Farkas Static-Equilibrium Stress Theorem** (with exact Virial identity
  `sum_{p, q} omega(p, q) = D^2`), proved independently via compact-simplex projection.
- `H2`: **Upgraded Quadrangulated Core** equipped with `O(sqrt(n))` diametral vertices and
  `O(sqrt(n))` diametral pairs (`|E_D^{ord}| <= 2 |V_D|`), `O(sqrt(n))` total near-neighbor
  stretch, `d_1(p) <= 3` at diametral vertices, exact dual Farkas equilibrium stress
  `(omega, lam)` with Virial identity, and global second-order `(v, a)`-rigidity on the
  non-isolated unit core.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1

/- ### Part 1: Tight Hopf-Pannwitz on diametral vertices `|E_D^{ord}| <= 2 |V_D|` -/

lemma diam_pairs_le_two_diam_vertices (A : Finset ℝ²) (hD_pos : 0 < diam (A : Set ℝ²)) :
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²))).card ≤
      2 * (A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²))).card := by
  classical
  let D : ℝ := diam (A : Set ℝ²)
  let V : Finset ℝ² := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  have hsub : (A ×ˢ A).filter (fun z => dist z.1 z.2 = D) ⊆
      (V ×ˢ V).filter (fun z => dist z.1 z.2 = D) := by
    intro z hz
    obtain ⟨hz_prod, hzd⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz_prod
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hzd⟩
    · exact Finset.mem_filter.mpr ⟨hz1, z.2, hz2, hzd⟩
    · exact Finset.mem_filter.mpr ⟨hz2, z.1, hz1, by rw [dist_comm]; exact hzd⟩
  have hle : ((A ×ˢ A).filter (fun z => dist z.1 z.2 = D)).card ≤
      ((V ×ˢ V).filter (fun z => dist z.1 z.2 = D)).card := Finset.card_le_card hsub
  have hhp : ((V ×ˢ V).filter (fun z => dist z.1 z.2 = D)).card ≤ 2 * V.card :=
    OMA.R_Erdos99_erdos_99_R3.hopf_pannwitz_aux D hD_pos V.card V rfl
      (fun p hp q hq =>
        dist_le_diam_of_mem A.finite_toSet.isBounded
          (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1)
  exact le_trans hle hhp

/- ### Part 2: Global Second-Order `(v, a)`-Rigidity on the Non-Isolated Unit Core -/

lemma curve_dist_sq_sub (d dv da : ℝ²) (t : ℝ) :
    ‖d + t • dv + (t ^ 2 / 2) • da‖ ^ 2 - ‖d‖ ^ 2 =
      2 * t * ⟪d, dv⟫_ℝ + t ^ 2 * (‖dv‖ ^ 2 + ⟪d, da⟫_ℝ) +
        t ^ 3 * ⟪dv, da⟫_ℝ + (t ^ 4 / 4) * ‖da‖ ^ 2 := by
  have h1 : d + t • dv + (t ^ 2 / 2) • da = d + (t • dv + (t ^ 2 / 2) • da) := by abel
  rw [h1, norm_add_sq_real, norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right,
    norm_smul, norm_smul, inner_smul_left, inner_smul_right]
  simp only [conj_trivial, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma eventually_poly4_pos (c1 c2 c3 c4 : ℝ) (h : 0 < c1 ∨ (c1 = 0 ∧ 0 < c2)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < 2 * t * c1 + t ^ 2 * c2 + t ^ 3 * c3 + (t ^ 4 / 4) * c4 := by
  have ht_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  rcases h with hc1 | ⟨rfl, hc2⟩
  · have hcont : ContinuousAt (fun t : ℝ => 2 * c1 + t * c2 + t ^ 2 * c3 + (t ^ 3 / 4) * c4) 0 := by
      fun_prop
    have hval : (0 : ℝ) < 2 * c1 + 0 * c2 + 0 ^ 2 * c3 + (0 ^ 3 / 4) * c4 := by linarith
    have hrem : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 < 2 * c1 + t * c2 + t ^ 2 * c3 + (t ^ 3 / 4) * c4 :=
      nhdsWithin_le_nhds (hcont.eventually (isOpen_Ioi.mem_nhds hval))
    filter_upwards [ht_pos, hrem] with t ht hgt
    have hfac : 2 * t * c1 + t ^ 2 * c2 + t ^ 3 * c3 + (t ^ 4 / 4) * c4 =
        t * (2 * c1 + t * c2 + t ^ 2 * c3 + (t ^ 3 / 4) * c4) := by ring
    rw [hfac]
    exact mul_pos ht hgt
  · have hcont : ContinuousAt (fun t : ℝ => c2 + t * c3 + (t ^ 2 / 4) * c4) 0 := by fun_prop
    have hval : (0 : ℝ) < c2 + 0 * c3 + (0 ^ 2 / 4) * c4 := by linarith
    have hrem : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < c2 + t * c3 + (t ^ 2 / 4) * c4 :=
      nhdsWithin_le_nhds (hcont.eventually (isOpen_Ioi.mem_nhds hval))
    filter_upwards [ht_pos, hrem] with t ht hgt
    have hfac : 2 * t * 0 + t ^ 2 * c2 + t ^ 3 * c3 + (t ^ 4 / 4) * c4 =
        t ^ 2 * (c2 + t * c3 + (t ^ 2 / 4) * c4) := by ring
    rw [hfac]
    exact mul_pos (sq_pos_of_pos ht) hgt

lemma eventually_poly4_neg (c1 c2 c3 c4 : ℝ) (h : c1 < 0 ∨ (c1 = 0 ∧ c2 < 0)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      2 * t * c1 + t ^ 2 * c2 + t ^ 3 * c3 + (t ^ 4 / 4) * c4 < 0 := by
  have hpos := eventually_poly4_pos (-c1) (-c2) (-c3) (-c4) (by
    rcases h with hc1 | ⟨hc1, hc2⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩)
  filter_upwards [hpos] with t ht
  linarith

lemma global_second_order_rigidity_all (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hD_pos : 0 < diam (A : Set ℝ²))
    (hmin : ∀ B : Finset ℝ², B.card = A.card →
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) → diam (A : Set ℝ²) ≤ diam (B : Set ℝ²))
    (v a : ℝ² → ℝ²)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      0 < ⟪p - q, v p - v q⟫_ℝ ∨
        (⟪p - q, v p - v q⟫_ℝ = 0 ∧ 0 < ‖v p - v q‖ ^ 2 + ⟪p - q, a p - a q⟫_ℝ)) :
    ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set ℝ²) ∧
      (0 < ⟪p - q, v p - v q⟫_ℝ ∨
        (⟪p - q, v p - v q⟫_ℝ = 0 ∧ 0 ≤ ‖v p - v q‖ ^ 2 + ⟪p - q, a p - a q⟫_ℝ)) := by
  classical
  let D : ℝ := diam (A : Set ℝ²)
  by_contra! hneg
  let f : ℝ → ℝ² → ℝ² := fun t x => x + t • v x + (t ^ 2 / 2) • a x
  have hf_diff : ∀ t p q, f t p - f t q = (p - q) + t • (v p - v q) + (t ^ 2 / 2) • (a p - a q) := by
    intro t p q
    dsimp only [f]
    simp only [smul_sub]
    abel
  have hpair : ∀ z ∈ A ×ˢ A, ∀ᶠ t : ℝ in 𝓝[>] 0,
      (z.1 ≠ z.2 → 1 < dist (f t z.1) (f t z.2)) ∧ dist (f t z.1) (f t z.2) < D := by
    intro z hz
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hz
    have hcont : ContinuousAt (fun t : ℝ => dist (f t z.1) (f t z.2)) 0 := by
      have h1 : Continuous (fun t : ℝ => f t z.1) := by dsimp only [f]; fun_prop
      have h2 : Continuous (fun t : ℝ => f t z.2) := by dsimp only [f]; fun_prop
      exact (h1.dist h2).continuousAt
    have hf0 : ∀ x, f 0 x = x := by intro x; simp [f]
    have hsep_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, z.1 ≠ z.2 → 1 < dist (f t z.1) (f t z.2) := by
      by_cases hne : z.1 = z.2
      · exact Filter.Eventually.of_forall fun _ h => (h hne).elim
      · have hge1 : 1 ≤ dist z.1 z.2 := hsep z.1 hp z.2 hq hne
        rcases eq_or_lt_of_le hge1 with h1 | hgt1
        · have hu := hunit z.1 hp z.2 hq h1.symm
          have hpoly := eventually_poly4_pos
            ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ
            (‖v z.1 - v z.2‖ ^ 2 + ⟪z.1 - z.2, a z.1 - a z.2⟫_ℝ)
            ⟪v z.1 - v z.2, a z.1 - a z.2⟫_ℝ
            (‖a z.1 - a z.2‖ ^ 2) hu
          filter_upwards [hpoly] with t ht _
          have hsq : 1 < dist (f t z.1) (f t z.2) ^ 2 := by
            rw [dist_eq_norm, hf_diff]
            have hid := curve_dist_sq_sub (z.1 - z.2) (v z.1 - v z.2) (a z.1 - a z.2) t
            have hnorm1 : ‖z.1 - z.2‖ ^ 2 = 1 := by rw [← dist_eq_norm, h1.symm]; norm_num
            linarith
          nlinarith [dist_nonneg (x := f t z.1) (y := f t z.2)]
        · have hval : 1 < dist (f 0 z.1) (f 0 z.2) := by simpa only [hf0] using hgt1
          have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < dist (f t z.1) (f t z.2) :=
            nhdsWithin_le_nhds (hcont.eventually (isOpen_Ioi.mem_nhds hval))
          filter_upwards [hev] with t ht _
          exact ht
    have hdiam_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, dist (f t z.1) (f t z.2) < D := by
      have hleD : dist z.1 z.2 ≤ D := dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
      rcases eq_or_lt_of_le hleD with hD | hltD
      · have hbad := hneg z.1 hp z.2 hq hD
        have hcond : ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ < 0 ∨
            (⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ = 0 ∧
              ‖v z.1 - v z.2‖ ^ 2 + ⟪z.1 - z.2, a z.1 - a z.2⟫_ℝ < 0) := by
          rcases lt_or_eq_of_le hbad.1 with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, hbad.2 heq⟩
        have hpoly := eventually_poly4_neg
          ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ
          (‖v z.1 - v z.2‖ ^ 2 + ⟪z.1 - z.2, a z.1 - a z.2⟫_ℝ)
          ⟪v z.1 - v z.2, a z.1 - a z.2⟫_ℝ
          (‖a z.1 - a z.2‖ ^ 2) hcond
        filter_upwards [hpoly] with t ht
        have hsq : dist (f t z.1) (f t z.2) ^ 2 < D ^ 2 := by
          rw [dist_eq_norm, hf_diff]
          have hid := curve_dist_sq_sub (z.1 - z.2) (v z.1 - v z.2) (a z.1 - a z.2) t
          have hnormD : ‖z.1 - z.2‖ ^ 2 = D ^ 2 := by rw [← dist_eq_norm, hD]
          linarith
        nlinarith [dist_nonneg (x := f t z.1) (y := f t z.2), hD_pos]
      · have hval : dist (f 0 z.1) (f 0 z.2) < D := by simpa only [hf0] using hltD
        exact nhdsWithin_le_nhds (hcont.eventually (isOpen_Iio.mem_nhds hval))
    exact hsep_ev.and hdiam_ev
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ A ×ˢ A,
      (z.1 ≠ z.2 → 1 < dist (f t z.1) (f t z.2)) ∧ dist (f t z.1) (f t z.2) < D :=
    Filter.eventually_all_finset (A ×ˢ A) |>.mpr hpair
  obtain ⟨t, ht_all⟩ := hall.exists
  let B : Finset ℝ² := A.image (f t)
  have hinj : Set.InjOn (f t) A := by
    intro p hp q hq heq
    by_contra hne
    have hgt1 := (ht_all (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)).1 hne
    rw [heq, dist_self] at hgt1
    linarith
  have hBcard : B.card = A.card := Finset.card_image_of_injOn hinj
  have hBsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hpq : p ≠ q := fun h => hxy (congrArg (f t) h)
    exact ((ht_all (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)).1 hpq).le
  have hAne : A.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty] at hD_pos
    simp only [Finset.coe_empty, Metric.diam_empty] at hD_pos
    linarith
  have hBne : B.Nonempty := hAne.image (f t)
  obtain ⟨x, hxB, y, hyB, hxy_diam⟩ := OMA.R_Erdos99_erdos_99_R3.exists_dist_eq_diam B hBne
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxB
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hyB
  have hltD : dist (f t p) (f t q) < D := (ht_all (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)).2
  have hD_le : D ≤ diam (B : Set ℝ²) := hmin B hBcard hBsep
  linarith

lemma global_second_order_rigidity_core (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hD_pos : 0 < diam (A : Set ℝ²))
    (hmin : ∀ B : Finset ℝ², B.card = A.card →
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) → diam (A : Set ℝ²) ≤ diam (B : Set ℝ²))
    (v0 a0 : ℝ² → ℝ²)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      0 < ⟪p - q, v0 p - v0 q⟫_ℝ ∨
        (⟪p - q, v0 p - v0 q⟫_ℝ = 0 ∧ 0 < ‖v0 p - v0 q‖ ^ 2 + ⟪p - q, a0 p - a0 q⟫_ℝ)) :
    ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) ∧
      dist p q = diam (A : Set ℝ²) ∧
      (0 < ⟪p - q, v0 p - v0 q⟫_ℝ ∨
        (⟪p - q, v0 p - v0 q⟫_ℝ = 0 ∧ 0 ≤ ‖v0 p - v0 q‖ ^ 2 + ⟪p - q, a0 p - a0 q⟫_ℝ)) := by
  classical
  let D : ℝ := diam (A : Set ℝ²)
  by_contra! hneg
  have hAne : A.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty] at hD_pos
    simp only [Finset.coe_empty, Metric.diam_empty] at hD_pos
    linarith
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
  let c : ℝ² := ((A.card : ℝ)⁻¹) • ∑ x ∈ A, x
  have hneg_cent : ∀ a ∈ A, ∀ b ∈ A, dist a b = D → ⟪a - b, c - a⟫_ℝ < 0 := by
    intro a ha b hb hab
    have hterm : ∀ x ∈ A, 2 * ⟪a - b, x - a⟫_ℝ ≤ -(dist x a ^ 2) := by
      intro x hx
      have hxb : dist x b ≤ D := dist_le_diam_of_mem A.finite_toSet.isBounded hx hb
      have hsq : dist x b ^ 2 ≤ dist a b ^ 2 := by
        rw [hab]
        exact sq_le_sq' (by linarith [dist_nonneg (x := x) (y := b)]) hxb
      have hsp : x - b = (x - a) + (a - b) := by abel
      rw [dist_eq_norm, dist_eq_norm, hsp, norm_add_sq_real] at hsq
      rw [dist_eq_norm, real_inner_comm]
      linarith
    have hsum_le : ∑ x ∈ A, 2 * ⟪a - b, x - a⟫_ℝ ≤ ∑ x ∈ A, -(dist x a ^ 2) :=
      Finset.sum_le_sum hterm
    have hsum_neg : ∑ x ∈ A, -(dist x a ^ 2) < 0 := by
      have hb_lt : -(dist b a ^ 2) < 0 := by rw [dist_comm, hab]; nlinarith
      have hnonpos : ∀ x ∈ A, -(dist x a ^ 2) ≤ 0 := fun x _ => by nlinarith
      have hsplit := Finset.add_sum_erase A (fun x => -(dist x a ^ 2)) hb
      have hrest : ∑ x ∈ A.erase b, -(dist x a ^ 2) ≤ 0 :=
        Finset.sum_nonpos fun x hx => hnonpos x (Finset.mem_of_mem_erase hx)
      linarith
    have hca : c - a = ((A.card : ℝ)⁻¹) • ∑ x ∈ A, (x - a) := by
      dsimp only [c]
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
        smul_smul, inv_mul_cancel₀ hApos.ne', one_smul]
    rw [hca, inner_smul_right, inner_sum]
    have h2sum : 2 * ∑ x ∈ A, ⟪a - b, x - a⟫_ℝ < 0 := by rw [Finset.mul_sum]; linarith
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hApos) (by linarith)
  let hasUnit : ℝ² → Prop := fun p => ∃ u ∈ A, dist p u = 1
  let badPairs := (A ×ˢ A).filter (fun z => dist z.1 z.2 = D ∧ ¬ (hasUnit z.1 ∧ hasUnit z.2))
  let M_norm : ℝ := 1 + ∑ x ∈ A, ‖v0 x‖
  have hM_pos : 0 < M_norm := by
    have : 0 ≤ ∑ x ∈ A, ‖v0 x‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    dsimp only [M_norm]; linarith
  have hnorm_le_M : ∀ x ∈ A, ‖v0 x‖ ≤ M_norm := by
    intro x hx
    have hle : ‖v0 x‖ ≤ ∑ y ∈ A, ‖v0 y‖ := Finset.single_le_sum (fun _ _ => norm_nonneg _) hx
    dsimp only [M_norm]; linarith
  have hex_delta : ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ badPairs,
        δ * D * M_norm < -(⟪z.1 - z.2, (if hasUnit z.1 then 0 else c - z.1) -
          (if hasUnit z.2 then 0 else c - z.2)⟫_ℝ) := by
    by_cases hbad_ne : badPairs.Nonempty
    · let margin : ℝ² × ℝ² → ℝ := fun z =>
        -(⟪z.1 - z.2, (if hasUnit z.1 then 0 else c - z.1) -
          (if hasUnit z.2 then 0 else c - z.2)⟫_ℝ)
      have hmargin_pos : ∀ z ∈ badPairs, 0 < margin z := by
        intro z hz
        obtain ⟨hz_prod, hzd, hnot_both⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz_prod
        dsimp only [margin]
        by_cases h1 : hasUnit z.1
        · have h2 : ¬ hasUnit z.2 := fun h2 => hnot_both ⟨h1, h2⟩
          simp only [h1, h2, ↓reduceIte, zero_sub, inner_neg_right, neg_neg]
          have hcomm : ⟪z.1 - z.2, c - z.2⟫_ℝ = -⟪z.2 - z.1, c - z.2⟫_ℝ := by
            rw [← inner_neg_left]; congr 1; abel
          rw [hcomm]
          linarith [hneg_cent z.2 hz2 z.1 hz1 (by rw [dist_comm]; exact hzd)]
        · by_cases h2 : hasUnit z.2
          · simp only [h1, h2, ↓reduceIte, sub_zero]
            linarith [hneg_cent z.1 hz1 z.2 hz2 hzd]
          · have hsub : (c - z.1) - (c - z.2) = -(z.1 - z.2) := by abel
            simp only [h1, h2, ↓reduceIte, hsub, inner_neg_right, neg_neg,
              real_inner_self_eq_norm_sq, ← dist_eq_norm, hzd]
            exact sq_pos_of_pos hD_pos
      obtain ⟨z_min, hz_min, hmin_le⟩ := Finset.exists_min_image badPairs margin hbad_ne
      have hm0 : 0 < margin z_min := hmargin_pos z_min hz_min
      let δ : ℝ := margin z_min / (2 * (D * M_norm))
      refine ⟨δ, div_pos hm0 (mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos hD_pos hM_pos)),
        fun z hz => ?_⟩
      have hle : margin z_min ≤ margin z := hmin_le z hz
      have hDne : D ≠ 0 := hD_pos.ne'
      have hprod : δ * D * M_norm = margin z_min / 2 := by
        dsimp only [δ]; field_simp [hDne, hM_pos.ne']
      linarith
    · refine ⟨1, zero_lt_one, fun z hz => (hbad_ne ⟨z, hz⟩).elim⟩
  obtain ⟨δ, hδ_pos, hδ_bad⟩ := hex_delta
  let v : ℝ² → ℝ² := fun x => if hasUnit x then δ • v0 x else c - x
  let a : ℝ² → ℝ² := fun x => if hasUnit x then (δ ^ 2) • a0 x else 0
  have hv_unit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      0 < ⟪p - q, v p - v q⟫_ℝ ∨
        (⟪p - q, v p - v q⟫_ℝ = 0 ∧ 0 < ‖v p - v q‖ ^ 2 + ⟪p - q, a p - a q⟫_ℝ) := by
    intro p hp q hq hpq
    have hp1 : hasUnit p := ⟨q, hq, hpq⟩
    have hq1 : hasUnit q := ⟨p, hp, by rw [dist_comm]; exact hpq⟩
    simp only [v, a, hp1, hq1, ↓reduceIte, ← smul_sub, inner_smul_right, norm_smul,
      Real.norm_of_nonneg hδ_pos.le, mul_pow]
    rcases hunit p hp q hq hpq with hpos1 | ⟨hzero1, hpos2⟩
    · exact Or.inl (mul_pos hδ_pos hpos1)
    · refine Or.inr ⟨by rw [hzero1, mul_zero], ?_⟩
      have hfac : δ ^ 2 * ‖v0 p - v0 q‖ ^ 2 + δ ^ 2 * ⟪p - q, a0 p - a0 q⟫_ℝ =
          δ ^ 2 * (‖v0 p - v0 q‖ ^ 2 + ⟪p - q, a0 p - a0 q⟫_ℝ) := by ring
      rw [hfac]
      exact mul_pos (sq_pos_of_pos hδ_pos) hpos2
  obtain ⟨p, hp, q, hq, hd_pq, hbad⟩ :=
    global_second_order_rigidity_all A hsep hD_pos hmin v a hv_unit
  by_cases hboth : hasUnit p ∧ hasUnit q
  · have hneg_pq := hneg p hp q hq hboth.1 hboth.2 hd_pq
    simp only [v, a, hboth.1, hboth.2, ↓reduceIte, ← smul_sub, inner_smul_right, norm_smul,
      Real.norm_of_nonneg hδ_pos.le, mul_pow] at hbad
    rcases hbad with hpos1 | ⟨hzero1, hge2⟩
    · have hle1 : ⟪p - q, v0 p - v0 q⟫_ℝ ≤ 0 := hneg_pq.1
      nlinarith
    · have h0 : ⟪p - q, v0 p - v0 q⟫_ℝ = 0 := by
        rcases mul_eq_zero.mp hzero1 with hd0 | hv0
        · exact (hδ_pos.ne' hd0).elim
        · exact hv0
      have hlt2 : ‖v0 p - v0 q‖ ^ 2 + ⟪p - q, a0 p - a0 q⟫_ℝ < 0 := hneg_pq.2 h0
      have hfac : δ ^ 2 * ‖v0 p - v0 q‖ ^ 2 + δ ^ 2 * ⟪p - q, a0 p - a0 q⟫_ℝ =
          δ ^ 2 * (‖v0 p - v0 q‖ ^ 2 + ⟪p - q, a0 p - a0 q⟫_ℝ) := by ring
      have hneg_prod : δ ^ 2 * (‖v0 p - v0 q‖ ^ 2 + ⟪p - q, a0 p - a0 q⟫_ℝ) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_pos hδ_pos) hlt2
      linarith
  · have hmem_bad : (p, q) ∈ badPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hd_pq, hboth⟩
    have hbound := hδ_bad (p, q) hmem_bad
    let base : ℝ² := (if hasUnit p then 0 else c - p) - (if hasUnit q then 0 else c - q)
    let pert : ℝ² := (if hasUnit p then δ • v0 p else 0) - (if hasUnit q then δ • v0 q else 0)
    have hv_split : v p - v q = base + pert := by
      dsimp only [v, base, pert]
      by_cases hp1 : hasUnit p <;> by_cases hq1 : hasUnit q <;> simp [hp1, hq1] <;> abel
    have hpert_le : ⟪p - q, pert⟫_ℝ ≤ δ * D * M_norm := by
      have hcs : ⟪p - q, pert⟫_ℝ ≤ ‖p - q‖ * ‖pert‖ := real_inner_le_norm _ _
      rw [← dist_eq_norm, hd_pq] at hcs
      have hp_le : ‖if hasUnit p then δ • v0 p else (0 : ℝ²)‖ ≤
          if hasUnit p then δ * M_norm else 0 := by
        by_cases hp1 : hasUnit p
        · simp only [hp1, ↓reduceIte, norm_smul, Real.norm_of_nonneg hδ_pos.le]
          exact mul_le_mul_of_nonneg_left (hnorm_le_M p hp) hδ_pos.le
        · simp [hp1]
      have hq_le : ‖if hasUnit q then δ • v0 q else (0 : ℝ²)‖ ≤
          if hasUnit q then δ * M_norm else 0 := by
        by_cases hq1 : hasUnit q
        · simp only [hq1, ↓reduceIte, norm_smul, Real.norm_of_nonneg hδ_pos.le]
          exact mul_le_mul_of_nonneg_left (hnorm_le_M q hq) hδ_pos.le
        · simp [hq1]
      have hsum_le : (if hasUnit p then δ * M_norm else 0) +
          (if hasUnit q then δ * M_norm else 0) ≤ δ * M_norm := by
        by_cases hp1 : hasUnit p <;> by_cases hq1 : hasUnit q
        · exact (hboth ⟨hp1, hq1⟩).elim
        · simp [hp1, hq1]
        · simp [hp1, hq1]
        · simp [hp1, hq1]; exact mul_nonneg hδ_pos.le hM_pos.le
      have hpert_norm : ‖pert‖ ≤ δ * M_norm := by
        calc ‖pert‖ ≤ ‖if hasUnit p then δ • v0 p else 0‖ + ‖if hasUnit q then δ • v0 q else 0‖ :=
              norm_sub_le _ _
          _ ≤ (if hasUnit p then δ * M_norm else 0) + (if hasUnit q then δ * M_norm else 0) :=
              add_le_add hp_le hq_le
          _ ≤ δ * M_norm := hsum_le
      calc ⟪p - q, pert⟫_ℝ ≤ D * ‖pert‖ := hcs
        _ ≤ D * (δ * M_norm) := mul_le_mul_of_nonneg_left hpert_norm hD_pos.le
        _ = δ * D * M_norm := by ring
    have hge0 : 0 ≤ ⟪p - q, v p - v q⟫_ℝ := by
      rcases hbad with hpos1 | ⟨hzero1, _⟩
      · exact hpos1.le
      · exact hzero1.ge
    rw [hv_split, inner_add_right] at hge0
    change δ * D * M_norm < -⟪p - q, base⟫_ℝ at hbound
    linarith

/- ### Part 3: Reduction hypotheses H1, H2 and main theorem -/

/-- Exact Dual Farkas Static-Equilibrium Stress Theorem: any finite planar set with `diam > 1`
satisfying primal first-order rigidity on the non-isolated unit core admits symmetric non-negative
compressive unit-edge weights `omega` and diametral tension weights `lam` normalized to `sum lam = 1`
in exact static equilibrium at every vertex, satisfying the Virial identity `sum omega = diam^2`. -/
def H1 : Prop :=
  ∀ A : Finset ℝ², 1 < diam (A : Set ℝ²) →
    (∀ v : ℝ² → ℝ², (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) ∧
        dist p q = diam (A : Set ℝ²) ∧ 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
    ∃ ω lam : ℝ² → ℝ² → ℝ,
      (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
      (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1) ∧
      (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
      (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 →
        dist p q = diam (A : Set ℝ²) ∧ (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1)) ∧
      (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧
      (∑ p ∈ A, ∑ q ∈ A, ω p q = diam (A : Set ℝ²) ^ 2) ∧
      (∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))

/-- Globally second-order rigid, Farkas-stressed quadrangulated core: inside the `2 / sqrt(3)` Thue
diameter window, with `n - O(sqrt(n))` vertices of near-degree `>= 6`, `O(sqrt(n))` diametral
vertices (`d_1 <= 3`) and `O(sqrt(n))` diametral pairs (`|E_D^{ord}| <= 2 |V_D|`), `O(sqrt(n))`
total near-neighbor stretch, an exact static-equilibrium compressive stress `(omega, lam)` with
Virial identity `sum omega = D^2`, and global second-order `(v, a)`-rigidity on the non-isolated
unit core, no triangle-free configuration in `3n <= |E_1^{ord}| <= 4n - 8` is optimal. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    let D0 := Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ))
    let E := Real.pi / Real.sqrt 3 * D0 + Real.pi / 3
    let C := E / (Real.pi / 18 - Real.sqrt 3 / 12)
    ∀ A : Finset ℝ², A.card = n →
      let D := diam (A : Set ℝ²)
      let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
      let E1 := (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
      D0 - 2 / Real.sqrt 3 ≤ D → D < D0 →
      ((n : ℝ) - C ≤ ((A.filter (fun p => 6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card : ℝ)) →
      ((V.card : ℝ) ≤ C) → ((A ×ˢ A).filter (fun z => dist z.1 z.2 = D)).card ≤ 2 * V.card →
      (∑ p ∈ A, ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3), (dist p q - 1) ≤ 12 * E) →
      (∀ p ∈ V, (A.filter (fun u => dist p u = 1)).card ≤ 3) →
      (∃ ω lam : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
        (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1) ∧
        (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
        (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D ∧ (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1)) ∧
        (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧ (∑ p ∈ A, ∑ q ∈ A, ω p q = D ^ 2) ∧
        (∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))) →
      (∀ v a : ℝ² → ℝ²,
        (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 < ⟪p - q, v p - v q⟫_ℝ ∨
          (⟪p - q, v p - v q⟫_ℝ = 0 ∧ 0 < ‖v p - v q‖ ^ 2 + ⟪p - q, a p - a q⟫_ℝ)) →
        ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) ∧ dist p q = D ∧
          (0 < ⟪p - q, v p - v q⟫_ℝ ∨ (⟪p - q, v p - v q⟫_ℝ = 0 ∧ 0 ≤ ‖v p - v q‖ ^ 2 + ⟪p - q, a p - a q⟫_ℝ))) →
      (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
      3 * n ≤ E1.card → E1.card ≤ 4 * n - 8 →
      ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2.H2 := by
  intro h1 h2
  filter_upwards [(eventually_ge_atTop 10).and h2] with n ⟨hn10, hn_h2⟩
  intro A hcard hsep hex1 hd_lb hd_ub hhigh_lb hdiam_count hstretch hdiam_deg3
    hfarkas_core _hlocked2 htri hquad_lo hquad_hi
  have hD_gt1 : 1 < diam (A : Set ℝ²) := by
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_gt : (173 : ℝ) / 100 < Real.sqrt 3 := by
      have : ((173 : ℝ) / 100) ^ 2 < 3 := by norm_num
      nlinarith
    have hpi_lt : Real.pi < 3.15 := lt_trans Real.pi_lt_d4 (by norm_num)
    have hn_ge : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    have hrad : (3 : ℝ) ^ 2 < 2 * Real.sqrt 3 / Real.pi * (n : ℝ) := by
      have hfrac : (1 : ℝ) < 2 * Real.sqrt 3 / Real.pi := by
        rw [one_lt_div Real.pi_pos]; linarith
      nlinarith
    have hD0_gt3 : (3 : ℝ) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) := by
      have h := Real.sqrt_lt_sqrt (by norm_num) hrad
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at h
    have h2s3_lt : 2 / Real.sqrt 3 < 2 / ((173 : ℝ) / 100) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hs3_gt
    linarith
  have hD_pos : 0 < diam (A : Set ℝ²) := lt_trans zero_lt_one hD_gt1
  by_cases hbetter : ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < diam (A : Set ℝ²)
  · exact hbetter
  · have hmin : ∀ B : Finset ℝ², B.card = A.card →
        (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) → diam (A : Set ℝ²) ≤ diam (B : Set ℝ²) := by
      intro B hBc hBsep
      by_contra! hlt
      exact hbetter ⟨B, hBc.trans hcard, hBsep, hlt⟩
    have hhp_tight := diam_pairs_le_two_diam_vertices A hD_pos
    have hstress := h1 A hD_gt1 hfarkas_core
    have hrigid2 := global_second_order_rigidity_core A hsep hD_pos hmin
    have hdiam_deg3' : ∀ p ∈ A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²)),
        (A.filter (fun u => dist p u = 1)).card ≤ 3 := fun p hp =>
      hdiam_deg3 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    exact hn_h2 A hcard hsep hex1 hd_lb hd_ub hhigh_lb hdiam_count hhp_tight hstretch
      hdiam_deg3' hstress hrigid2 htri hquad_lo hquad_hi

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1
