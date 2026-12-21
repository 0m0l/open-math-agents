import OMAReductions.R_wp_in_parallelohedron_R1_H1_R1_H2_R1

-- Proof of wp-in-parallelohedron.R1.H1.R1.H2.R1.H1
-- Credit: @para1lel

namespace OMA.P_wp_in_parallelohedron_R1_H1_R1_H2_R1_H1

open Set Module Finset OMA.S_wp_in_parallelohedron
open scoped RealInnerProductSpace BigOperators Pointwise Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### Part 1: Elementary 2D Euclidean linear algebra -/

private def mkE2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

private lemma mkE2_zero (a b : ℝ) : (mkE2 a b) 0 = a := rfl
private lemma mkE2_one (a b : ℝ) : (mkE2 a b) 1 = b := rfl

private lemma e2_ext {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private def rot90 (v : E2) : E2 := mkE2 (-(v 1)) (v 0)

private def cross (u v : E2) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma rot90_zero (v : E2) : (rot90 v) 0 = -(v 1) := rfl
private lemma rot90_one (v : E2) : (rot90 v) 1 = v 0 := rfl

private lemma inner_eq (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_eq (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

private lemma rot90_add (x y : E2) : rot90 (x + y) = rot90 x + rot90 y := by
  apply e2_ext
  · change -((x + y) 1) = -(x 1) + -(y 1); simp [PiLp.add_apply]; ring
  · change (x + y) 0 = x 0 + y 0; simp [PiLp.add_apply]

private lemma rot90_sub (x y : E2) : rot90 (x - y) = rot90 x - rot90 y := by
  apply e2_ext
  · change -((x - y) 1) = -(x 1) - -(y 1); simp [PiLp.sub_apply]; ring
  · change (x - y) 0 = x 0 - y 0; simp [PiLp.sub_apply]

private lemma rot90_smul (c : ℝ) (x : E2) : rot90 (c • x) = c • rot90 x := by
  apply e2_ext
  · change -((c • x) 1) = c * -(x 1); simp [PiLp.smul_apply]
  · change (c • x) 0 = c * x 0; simp [PiLp.smul_apply]

private lemma rot90_neg (x : E2) : rot90 (-x) = -rot90 x := by
  apply e2_ext
  · change -((-x) 1) = -(-(x 1)); simp [PiLp.neg_apply]
  · change (-x) 0 = -(x 0); simp [PiLp.neg_apply]

private lemma rot90_rot90 (x : E2) : rot90 (rot90 x) = -x := by
  apply e2_ext
  · change -(x 0) = (-x) 0; simp [PiLp.neg_apply]
  · change -(x 1) = (-x) 1; simp [PiLp.neg_apply]

private lemma norm_rot90 (u : E2) : ‖rot90 u‖ = ‖u‖ := by
  have hsq : ‖rot90 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, rot90_zero, rot90_one]
    ring
  nlinarith [norm_nonneg (rot90 u), norm_nonneg u]

private lemma inner_rot90_self (u : E2) : ⟪u, rot90 u⟫ = 0 := by
  rw [inner_eq, rot90_zero, rot90_one]
  ring

private lemma inner_rot90_left (u v : E2) : ⟪rot90 u, v⟫ = cross u v := by
  rw [inner_eq, rot90_zero, rot90_one, cross]
  ring

private lemma inner_rot90_right (u v : E2) : ⟪u, rot90 v⟫ = -cross u v := by
  rw [inner_eq, rot90_zero, rot90_one, cross]
  ring

private lemma cross_anticomm (u v : E2) : cross u v = -cross v u := by
  simp [cross]; ring

private lemma cross_self (u : E2) : cross u u = 0 := by
  simp [cross]; ring

private lemma decomp_orthonormal {u : E2} (hu : ‖u‖ = 1) (x : E2) :
    x = ⟪u, x⟫ • u + ⟪rot90 u, x⟫ • rot90 u := by
  have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_eq u
    rw [hu] at this
    linarith
  apply e2_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq, rot90_zero, rot90_one]
    calc
      x 0 = (u 0 ^ 2 + u 1 ^ 2) * x 0 := by rw [h1, one_mul]
      _ = (u 0 * x 0 + u 1 * x 1) * u 0 + (-u 1 * x 0 + u 0 * x 1) * -u 1 := by ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq, rot90_zero, rot90_one]
    calc
      x 1 = (u 0 ^ 2 + u 1 ^ 2) * x 1 := by rw [h1, one_mul]
      _ = (u 0 * x 0 + u 1 * x 1) * u 1 + (-u 1 * x 0 + u 0 * x 1) * u 0 := by ring

private lemma inner_decomp_unit {u : E2} (hu : ‖u‖ = 1) (a b : ℝ) :
    ⟪u, a • u + b • rot90 u⟫ = a ∧ ⟪rot90 u, a • u + b • rot90 u⟫ = b := by
  have h1 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h2 : ⟪rot90 u, rot90 u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow]
  have h3 : ⟪u, rot90 u⟫ = 0 := inner_rot90_self u
  have h4 : ⟪rot90 u, u⟫ = 0 := by rw [real_inner_comm, h3]
  constructor
  · rw [inner_add_right, inner_smul_right, inner_smul_right, h1, h3]; ring
  · rw [inner_add_right, inner_smul_right, inner_smul_right, h4, h2]; ring

private lemma unit_eq_or_neg_of_cross_zero {u v : E2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hc : cross u v = 0) : v = u ∨ v = -u := by
  have hdec := decomp_orthonormal hu v
  rw [inner_rot90_left, hc, zero_smul, add_zero] at hdec
  have hnorm : |⟪u, v⟫| = 1 := by
    have h2 : ‖v‖ = |⟪u, v⟫| * ‖u‖ := by
      conv_lhs => rw [hdec]
      rw [norm_smul, Real.norm_eq_abs]
    rw [hu, hv, mul_one] at h2
    exact h2.symm
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with h | h
  · left; rw [h, one_smul] at hdec; exact hdec
  · right; rw [h, neg_one_smul] at hdec; exact hdec

private lemma unit_eq_or_neg_of_inner_zero {u w : E2} (hu : ‖u‖ = 1) (hw : w ≠ 0)
    (hi : ⟪u, w⟫ = 0) :
    u = ‖rot90 w‖⁻¹ • rot90 w ∨ u = -(‖rot90 w‖⁻¹ • rot90 w) := by
  have hrw : ‖rot90 w‖ ≠ 0 := by rw [norm_rot90]; exact norm_ne_zero_iff.mpr hw
  set v : E2 := ‖rot90 w‖⁻¹ • rot90 w
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hrw]
  have hc : cross v u = 0 := by
    rw [← inner_rot90_left]
    change ⟪rot90 (‖rot90 w‖⁻¹ • rot90 w), u⟫ = 0
    rw [rot90_smul, rot90_rot90, inner_smul_left, inner_neg_left, real_inner_comm, hi]
    simp
  exact unit_eq_or_neg_of_cross_zero hv hu hc

/-! ### Part 2: H-representation and faces of a 2D convex polygon -/

private noncomputable def hSupp (S : Finset E2) (hS : S.Nonempty) (u : E2) : ℝ :=
  S.sup' hS (fun s => ⟪u, s⟫)

private lemma inner_le_hSupp {S : Finset E2} {hS : S.Nonempty} {u x : E2}
    (hx : x ∈ convexHull ℝ (S : Set E2)) : ⟪u, x⟫ ≤ hSupp S hS u := by
  have hconv : Convex ℝ {y : E2 | ⟪u, y⟫ ≤ hSupp S hS u} := by
    intro a ha b hb t₁ t₂ ht₁ ht₂ hsum
    have ha' : ⟪u, a⟫ ≤ hSupp S hS u := ha
    have hb' : ⟪u, b⟫ ≤ hSupp S hS u := hb
    change ⟪u, t₁ • a + t₂ • b⟫ ≤ hSupp S hS u
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc
      t₁ * ⟪u, a⟫ + t₂ * ⟪u, b⟫ ≤ t₁ * hSupp S hS u + t₂ * hSupp S hS u := by gcongr
      _ = (t₁ + t₂) * hSupp S hS u := by ring
      _ = hSupp S hS u := by rw [hsum, one_mul]
  have hsub : (S : Set E2) ⊆ {y : E2 | ⟪u, y⟫ ≤ hSupp S hS u} := by
    intro s hs
    exact Finset.le_sup' (f := fun s => ⟪u, s⟫) (Finset.mem_coe.mp hs)
  exact convexHull_min hsub hconv hx

private lemma exists_mem_S_inner_eq_hSupp (S : Finset E2) (hS : S.Nonempty) (u : E2) :
    ∃ s ∈ S, ⟪u, s⟫ = hSupp S hS u := by
  obtain ⟨s, hs, h⟩ := Finset.exists_mem_eq_sup' hS (fun s => ⟪u, s⟫)
  exact ⟨s, hs, h.symm⟩

private lemma hSupp_smul_pos {S : Finset E2} {hS : S.Nonempty} {c : ℝ} (hc : 0 < c) (u : E2) :
    hSupp S hS (c • u) = c * hSupp S hS u := by
  apply le_antisymm
  · rw [hSupp, Finset.sup'_le_iff]
    intro s hs
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun s => ⟪u, s⟫) hs) hc.le
  · obtain ⟨s, hs, hseq⟩ := exists_mem_S_inner_eq_hSupp S hS u
    rw [← hseq]
    have hle : ⟪c • u, s⟫ ≤ hSupp S hS (c • u) :=
      Finset.le_sup' (f := fun s => ⟪c • u, s⟫) hs
    rw [inner_smul_left] at hle
    simpa only [RCLike.conj_to_real] using hle

private lemma face_eq_convexHull_filter {S : Finset E2} (hS : S.Nonempty) (u : E2) :
    {x ∈ convexHull ℝ (S : Set E2) | ⟪u, x⟫ = hSupp S hS u} =
      convexHull ℝ ((S.filter fun s => ⟪u, s⟫ = hSupp S hS u) : Set E2) := by
  ext x
  constructor
  · rintro ⟨hx, hux⟩
    rw [_root_.convexHull_eq] at hx
    rcases hx with ⟨ι, t, w, z, hw, hwsum, hz, rfl⟩
    have hcm : t.centerMass w z = ∑ i ∈ t, w i • z i := by
      rw [Finset.centerMass, hwsum, inv_one, one_smul]
    rw [hcm] at hux ⊢
    have hdiff_nonneg : ∀ i ∈ t, 0 ≤ w i * (hSupp S hS u - ⟪u, z i⟫) := by
      intro i hi
      refine mul_nonneg (hw i hi) ?_
      have hzi : z i ∈ S := Finset.mem_coe.mp (hz i hi)
      have hle : ⟪u, z i⟫ ≤ hSupp S hS u := Finset.le_sup' (f := fun s => ⟪u, s⟫) hzi
      linarith
    have hdiff_sum : ∑ i ∈ t, w i * (hSupp S hS u - ⟪u, z i⟫) = 0 := by
      have h1 : ∑ i ∈ t, w i * (hSupp S hS u - ⟪u, z i⟫) =
          (∑ i ∈ t, w i) * hSupp S hS u - ∑ i ∈ t, w i * ⟪u, z i⟫ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have h2 : ∑ i ∈ t, w i * ⟪u, z i⟫ = ⟪u, ∑ i ∈ t, w i • z i⟫ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_right]
      rw [h1, hwsum, one_mul, h2, hux, sub_self]
    have hall : ∀ i ∈ t, w i * (hSupp S hS u - ⟪u, z i⟫) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_sum
    let t' := t.filter (fun i => w i ≠ 0)
    have ht'_sum : ∑ i ∈ t', w i = 1 := by
      rw [← hwsum]
      exact Finset.sum_filter_of_ne fun i _ hne => hne
    have ht'_val : ∑ i ∈ t', w i • z i = ∑ i ∈ t, w i • z i := by
      refine Finset.sum_filter_of_ne fun i _ hne => ?_
      intro hw0
      exact hne (by rw [hw0, zero_smul])
    rw [_root_.convexHull_eq]
    refine ⟨ι, t', w, z, ?_, ht'_sum, ?_, ?_⟩
    · intro i hi; exact hw i (Finset.mem_filter.mp hi).1
    · intro i hi
      obtain ⟨hit, hwnz⟩ := Finset.mem_filter.mp hi
      have hmul0 := hall i hit
      rcases mul_eq_zero.mp hmul0 with h0 | hsub0
      · exact (hwnz h0).elim
      · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hz i hit), by linarith⟩)
    · rw [Finset.centerMass, ht'_sum, inv_one, one_smul, ht'_val]
  · intro hx
    have hsub : ((S.filter fun s => ⟪u, s⟫ = hSupp S hS u) : Set E2) ⊆ (S : Set E2) := by
      intro s hs; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).1
    refine ⟨convexHull_mono hsub hx, ?_⟩
    have hconv : Convex ℝ {y : E2 | ⟪u, y⟫ = hSupp S hS u} := by
      intro a ha b hb t₁ t₂ _ _ hsum
      have ha' : ⟪u, a⟫ = hSupp S hS u := ha
      have hb' : ⟪u, b⟫ = hSupp S hS u := hb
      change ⟪u, t₁ • a + t₂ • b⟫ = hSupp S hS u
      rw [inner_add_right, inner_smul_right, inner_smul_right, ha', hb']
      calc
        t₁ * hSupp S hS u + t₂ * hSupp S hS u = (t₁ + t₂) * hSupp S hS u := by ring
        _ = hSupp S hS u := by rw [hsum, one_mul]
    have hsub2 : ((S.filter fun s => ⟪u, s⟫ = hSupp S hS u) : Set E2) ⊆
        {y : E2 | ⟪u, y⟫ = hSupp S hS u} := by
      intro s hs; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
    exact convexHull_min hsub2 hconv hx

private noncomputable def candNormals (S : Finset E2) : Finset E2 :=
  (S.offDiag.image fun p => ‖rot90 (p.2 - p.1)‖⁻¹ • rot90 (p.2 - p.1)) ∪
    (S.offDiag.image fun p => -(‖rot90 (p.2 - p.1)‖⁻¹ • rot90 (p.2 - p.1)))

private noncomputable def edgeNormals (S : Finset E2) (hS : S.Nonempty) : Finset E2 :=
  (candNormals S).filter fun u =>
    ‖u‖ = 1 ∧ 2 ≤ (S.filter fun s => ⟪u, s⟫ = hSupp S hS u).card

private lemma mem_edgeNormals_iff {S : Finset E2} (hS : S.Nonempty) {u : E2} (hu : ‖u‖ = 1) :
    u ∈ edgeNormals S hS ↔ 2 ≤ (S.filter fun s => ⟪u, s⟫ = hSupp S hS u).card := by
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2.2
  · intro hcard
    refine Finset.mem_filter.mpr ⟨?_, hu, hcard⟩
    obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by norm_num) hcard)
    obtain ⟨hs₁S, hs₁eq⟩ := Finset.mem_filter.mp hs₁
    obtain ⟨hs₂S, hs₂eq⟩ := Finset.mem_filter.mp hs₂
    have hdiff : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hperp : ⟪u, s₂ - s₁⟫ = 0 := by rw [inner_sub_right, hs₂eq, hs₁eq, sub_self]
    have hmem_off : (s₁, s₂) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨hs₁S, hs₂S, hne⟩
    rcases unit_eq_or_neg_of_inner_zero hu hdiff hperp with h | h
    · rw [candNormals, Finset.mem_union]
      left
      exact Finset.mem_image.mpr ⟨(s₁, s₂), hmem_off, h.symm⟩
    · rw [candNormals, Finset.mem_union]
      right
      exact Finset.mem_image.mpr ⟨(s₁, s₂), hmem_off, h.symm⟩

private lemma two_le_filter_of_exists_ne_in_face {S : Finset E2} (hS : S.Nonempty) (u : E2)
    {x y : E2} (hx : x ∈ convexHull ℝ (S : Set E2)) (hux : ⟪u, x⟫ = hSupp S hS u)
    (hy : y ∈ convexHull ℝ (S : Set E2)) (huy : ⟪u, y⟫ = hSupp S hS u) (hxy : x ≠ y) :
    2 ≤ (S.filter fun s => ⟪u, s⟫ = hSupp S hS u).card := by
  have hx' : x ∈ convexHull ℝ ((S.filter fun s => ⟪u, s⟫ = hSupp S hS u) : Set E2) := by
    rw [← face_eq_convexHull_filter hS u]; exact ⟨hx, hux⟩
  have hy' : y ∈ convexHull ℝ ((S.filter fun s => ⟪u, s⟫ = hSupp S hS u) : Set E2) := by
    rw [← face_eq_convexHull_filter hS u]; exact ⟨hy, huy⟩
  by_contra hlt
  have hle1 : (S.filter fun s => ⟪u, s⟫ = hSupp S hS u).card ≤ 1 := by omega
  rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨p, hp⟩
  have hsub : ((S.filter fun s => ⟪u, s⟫ = hSupp S hS u) : Set E2) ⊆ ({p} : Set E2) := by
    intro z hz
    exact Finset.mem_singleton.mp (hp (Finset.mem_coe.mp hz))
  have hx'' : x ∈ ({p} : Set E2) := by
    rw [← convexHull_singleton (𝕜 := ℝ) p]
    exact convexHull_mono hsub hx'
  have hy'' : y ∈ ({p} : Set E2) := by
    rw [← convexHull_singleton (𝕜 := ℝ) p]
    exact convexHull_mono hsub hy'
  exact hxy (by rw [Set.mem_singleton_iff.mp hx'', Set.mem_singleton_iff.mp hy''])

private lemma inner_lt_hSupp_of_mem_interior {S : Finset E2} (hS : S.Nonempty)
    {x u : E2} (hx : x ∈ interior (convexHull ℝ (S : Set E2))) (hu : u ≠ 0) :
    ⟪u, x⟫ < hSupp S hS u := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨ε, hε, hball⟩ := hx
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set t : ℝ := ε / (2 * ‖u‖)
  have ht_pos : 0 < t := by positivity
  have hdist : dist (x + t • u) x < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    calc
      ε / (2 * ‖u‖) * ‖u‖ = ε / 2 := by field_simp [hnorm_pos.ne']
      _ < ε := by linarith
  have hmem : x + t • u ∈ convexHull ℝ (S : Set E2) := hball hdist
  have hle := inner_le_hSupp (hS := hS) (u := u) hmem
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
  have hpos : 0 < t * ‖u‖ ^ 2 := by positivity
  linarith

private lemma polygon_eq_iInter_halfspaces {S : Finset E2} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set E2))).Nonempty) :
    convexHull ℝ (S : Set E2) =
      ⋂ u ∈ edgeNormals S hS, {x : E2 | ⟪u, x⟫ ≤ hSupp S hS u} := by
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hx u _
    exact inner_le_hSupp hx
  · intro hall
    by_contra hxnot
    have hclosed : IsClosed (convexHull ℝ (S : Set E2)) :=
      (Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet).isClosed
    obtain ⟨f, α, hfx, hfP⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ (S : Set E2)) hclosed hxnot
    let v : E2 := -((InnerProductSpace.toDual ℝ E2).symm f)
    have hv_eq : ∀ y : E2, ⟪v, y⟫ = -f y := fun y => by
      simp [v]
    have hv_ne : v ≠ 0 := by
      intro hv0
      obtain ⟨s, hs⟩ := hS
      have h1 := hfP s (subset_convexHull ℝ (S : Set E2) (Finset.mem_coe.mpr hs))
      have h2 : f x = 0 := by
        have := hv_eq x; rw [hv0, inner_zero_left] at this; linarith
      have h3 : f s = 0 := by
        have := hv_eq s; rw [hv0, inner_zero_left] at this; linarith
      linarith
    set u : E2 := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have hux_gt : hSupp S hS u < ⟪u, x⟫ := by
      obtain ⟨s, hs, hseq⟩ := exists_mem_S_inner_eq_hSupp S hS u
      rw [← hseq]
      have hfs := hfP s (subset_convexHull ℝ (S : Set E2) (Finset.mem_coe.mpr hs))
      have h1 : ⟪u, s⟫ = ‖v‖⁻¹ * (-f s) := by
        rw [inner_smul_left]; simp only [RCLike.conj_to_real]; rw [hv_eq]
      have h2 : ⟪u, x⟫ = ‖v‖⁻¹ * (-f x) := by
        rw [inner_smul_left]; simp only [RCLike.conj_to_real]; rw [hv_eq]
      rw [h1, h2]
      exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr (norm_pos_iff.mpr hv_ne))
    let Su := S.filter fun s => ⟪u, s⟫ = hSupp S hS u
    by_cases hcard : 2 ≤ Su.card
    · have hu_mem : u ∈ edgeNormals S hS := (mem_edgeNormals_iff hS hu_norm).mpr hcard
      linarith [hall u hu_mem]
    · obtain ⟨s₀, hs₀S, hs₀eq⟩ := exists_mem_S_inner_eq_hSupp S hS u
      have hs₀Su : s₀ ∈ Su := Finset.mem_filter.mpr ⟨hs₀S, hs₀eq⟩
      have hSu_uniq : ∀ s ∈ Su, s = s₀ := by
        intro s hs
        by_contra hne
        have h2 : 2 ≤ Su.card := Finset.one_lt_card.mpr ⟨s, hs, s₀, hs₀Su, hne⟩
        exact hcard h2
      let T := S.erase s₀
      have hT_lt : ∀ s ∈ T, ⟪u, s - s₀⟫ < 0 := by
        intro s hs
        obtain ⟨hne, hsS⟩ := Finset.mem_erase.mp hs
        have hle : ⟪u, s⟫ ≤ hSupp S hS u := Finset.le_sup' (f := fun s => ⟪u, s⟫) hsS
        have hlt : ⟪u, s⟫ < hSupp S hS u := by
          refine lt_of_le_of_ne hle fun heq => hne (hSu_uniq s (Finset.mem_filter.mpr ⟨hsS, heq⟩))
        rw [inner_sub_right, hs₀eq]
        linarith
      have hT_ne : T.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hSsub : (S : Set E2) ⊆ ({s₀} : Set E2) := by
          intro s hs
          by_contra hne
          have hmemT : s ∈ T := Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp hs⟩
          rw [hemp] at hmemT
          exact Finset.notMem_empty s hmemT
        obtain ⟨p, hp⟩ := hint
        have hp' : p ∈ ({s₀} : Set E2) := by
          rw [← convexHull_singleton (𝕜 := ℝ) s₀]
          exact convexHull_mono hSsub (interior_subset hp)
        have hu_ne : u ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
        have hlt := inner_lt_hSupp_of_mem_interior hS (u := u) hp hu_ne
        rw [Set.mem_singleton_iff.mp hp', hs₀eq] at hlt
        exact lt_irrefl _ hlt
      let slope : E2 → ℝ := fun s => ⟪rot90 u, s - s₀⟫ / (-⟪u, s - s₀⟫)
      obtain ⟨s₁, hs₁T, hs₁min⟩ := Finset.exists_min_image T slope hT_ne
      obtain ⟨s₂, hs₂T, hs₂max⟩ := Finset.exists_max_image T slope hT_ne
      set m₁ := slope s₁
      set m₂ := slope s₂
      have hm_lt : m₁ < m₂ := by
        refine lt_of_le_of_ne (hs₁min s₂ hs₂T) fun hmeq => ?_
        -- All points of S lie on the line orthogonal to rot90 u + m₁ • u
        set w : E2 := rot90 u + m₁ • u
        have hw_ne : w ≠ 0 := by
          intro hw0
          have h0 : ⟪rot90 u, w⟫ = 0 := by rw [hw0, inner_zero_right]
          have h1 : ⟪rot90 u, w⟫ = 1 := by
            have heq : w = m₁ • u + (1 : ℝ) • rot90 u := by
              rw [one_smul, add_comm]
            rw [heq]
            exact (inner_decomp_unit hu_norm m₁ 1).2
          linarith
        have hwall : ∀ s ∈ S, ⟪w, s⟫ = ⟪w, s₀⟫ := by
          intro s hs
          by_cases hss₀ : s = s₀
          · rw [hss₀]
          · have hsT : s ∈ T := Finset.mem_erase.mpr ⟨hss₀, hs⟩
            have hsm : slope s = m₁ := le_antisymm (hmeq ▸ hs₂max s hsT) (hs₁min s hsT)
            have hneg : 0 < -⟪u, s - s₀⟫ := by linarith [hT_lt s hsT]
            have hnum : ⟪rot90 u, s - s₀⟫ = m₁ * (-⟪u, s - s₀⟫) := by
              have := (div_eq_iff hneg.ne').mp hsm
              exact this
            have hsub0 : ⟪w, s - s₀⟫ = 0 := by
              rw [inner_add_left, inner_smul_left]
              simp only [RCLike.conj_to_real]
              linarith
            rw [inner_sub_right] at hsub0
            linarith
        have hSup_eq : hSupp S hS w = ⟪w, s₀⟫ := by
          apply le_antisymm
          · rw [hSupp, Finset.sup'_le_iff]; intro s hs; exact (hwall s hs).le
          · exact Finset.le_sup' (f := fun s => ⟪w, s⟫) hs₀S
        have hSup_neg : hSupp S hS (-w) = -⟪w, s₀⟫ := by
          apply le_antisymm
          · rw [hSupp, Finset.sup'_le_iff]
            intro s hs
            rw [inner_neg_left, hwall s hs]
          · have hle : ⟪-w, s₀⟫ ≤ hSupp S hS (-w) := Finset.le_sup' (f := fun s => ⟪-w, s⟫) hs₀S
            rwa [inner_neg_left] at hle
        obtain ⟨p, hp⟩ := hint
        have h1 := inner_lt_hSupp_of_mem_interior hS hp hw_ne
        have h2 := inner_lt_hSupp_of_mem_interior hS hp (neg_ne_zero.mpr hw_ne)
        rw [hSup_eq] at h1
        rw [hSup_neg, inner_neg_left] at h2
        linarith
      set wPlus : E2 := rot90 u + m₂ • u
      set wMinus : E2 := -rot90 u - m₁ • u
      have hwPlus_le : ∀ s ∈ S, ⟪wPlus, s - s₀⟫ ≤ 0 := by
        intro s hs
        by_cases hss₀ : s = s₀
        · rw [hss₀, sub_self, inner_zero_right]
        · have hsT : s ∈ T := Finset.mem_erase.mpr ⟨hss₀, hs⟩
          have hneg : 0 < -⟪u, s - s₀⟫ := by linarith [hT_lt s hsT]
          have hle : slope s ≤ m₂ := hs₂max s hsT
          have h1 : ⟪rot90 u, s - s₀⟫ ≤ m₂ * (-⟪u, s - s₀⟫) :=
            (div_le_iff₀ hneg).mp hle
          rw [inner_add_left, inner_smul_left]
          simp only [RCLike.conj_to_real]
          linarith
      have hwPlus_s2 : ⟪wPlus, s₂ - s₀⟫ = 0 := by
        have hneg : 0 < -⟪u, s₂ - s₀⟫ := by linarith [hT_lt s₂ hs₂T]
        have h1 : ⟪rot90 u, s₂ - s₀⟫ = m₂ * (-⟪u, s₂ - s₀⟫) :=
          (div_eq_iff hneg.ne').mp rfl
        rw [inner_add_left, inner_smul_left]
        simp only [RCLike.conj_to_real]
        linarith
      have hwMinus_le : ∀ s ∈ S, ⟪wMinus, s - s₀⟫ ≤ 0 := by
        intro s hs
        by_cases hss₀ : s = s₀
        · rw [hss₀, sub_self, inner_zero_right]
        · have hsT : s ∈ T := Finset.mem_erase.mpr ⟨hss₀, hs⟩
          have hneg : 0 < -⟪u, s - s₀⟫ := by linarith [hT_lt s hsT]
          have hle : m₁ ≤ slope s := hs₁min s hsT
          have h1 : m₁ * (-⟪u, s - s₀⟫) ≤ ⟪rot90 u, s - s₀⟫ :=
            (le_div_iff₀ hneg).mp hle
          rw [inner_sub_left, inner_neg_left, inner_smul_left]
          simp only [RCLike.conj_to_real]
          linarith
      have hwMinus_s1 : ⟪wMinus, s₁ - s₀⟫ = 0 := by
        have hneg : 0 < -⟪u, s₁ - s₀⟫ := by linarith [hT_lt s₁ hs₁T]
        have h1 : ⟪rot90 u, s₁ - s₀⟫ = m₁ * (-⟪u, s₁ - s₀⟫) :=
          (div_eq_iff hneg.ne').mp rfl
        rw [inner_sub_left, inner_neg_left, inner_smul_left]
        simp only [RCLike.conj_to_real]
        linarith
      have hsum_w : wPlus + wMinus = (m₂ - m₁) • u := by
        simp only [wPlus, wMinus, sub_smul]
        abel
      have hsum_pos : 0 < ⟪wPlus, x - s₀⟫ + ⟪wMinus, x - s₀⟫ := by
        rw [← inner_add_left, hsum_w, inner_smul_left]
        simp only [RCLike.conj_to_real]
        have hux_sub : 0 < ⟪u, x - s₀⟫ := by rw [inner_sub_right, hs₀eq]; linarith
        exact mul_pos (sub_pos.mpr hm_lt) hux_sub
      have hwPlus_ne : wPlus ≠ 0 := by
        intro h0
        have h1 : ⟪rot90 u, wPlus⟫ = 0 := by rw [h0, inner_zero_right]
        have h2 : ⟪rot90 u, wPlus⟫ = 1 := by
          have heq : wPlus = m₂ • u + (1 : ℝ) • rot90 u := by
            rw [one_smul, add_comm]
          rw [heq]
          exact (inner_decomp_unit hu_norm m₂ 1).2
        linarith
      have hwMinus_ne : wMinus ≠ 0 := by
        intro h0
        have h1 : ⟪rot90 u, wMinus⟫ = 0 := by rw [h0, inner_zero_right]
        have h2 : ⟪rot90 u, wMinus⟫ = -1 := by
          have heq : wMinus = (-m₁) • u + (-1 : ℝ) • rot90 u := by
            simp only [wMinus, neg_smul, one_smul, sub_eq_add_neg]
            rw [add_comm]
          rw [heq]
          exact (inner_decomp_unit hu_norm (-m₁) (-1)).2
        linarith
      have hfinish : ∀ (w : E2) (sw : E2), w ≠ 0 → sw ∈ S → sw ≠ s₀ →
          (∀ s ∈ S, ⟪w, s - s₀⟫ ≤ 0) → ⟪w, sw - s₀⟫ = 0 → 0 < ⟪w, x - s₀⟫ → False := by
        intro w sw hwne hswS hswne hwle hwsweq hwxpos
        set uw : E2 := ‖w‖⁻¹ • w
        have huw_norm : ‖uw‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwne)]
        have hinv_pos : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hwne)
        have hSup_uw : hSupp S hS uw = ⟪uw, s₀⟫ := by
          apply le_antisymm
          · rw [hSupp, Finset.sup'_le_iff]
            intro s hs
            have h1 := hwle s hs
            rw [inner_sub_right] at h1
            rw [inner_smul_left, inner_smul_left]
            simp only [RCLike.conj_to_real]
            exact mul_le_mul_of_nonneg_left (by linarith) hinv_pos.le
          · exact Finset.le_sup' (f := fun s => ⟪uw, s⟫) hs₀S
        have hsw_eq : ⟪uw, sw⟫ = hSupp S hS uw := by
          rw [hSup_uw, inner_smul_left, inner_smul_left]
          simp only [RCLike.conj_to_real]
          rw [inner_sub_right] at hwsweq
          have hEq : ⟪w, sw⟫ = ⟪w, s₀⟫ := by linarith
          rw [hEq]
        have hcard2 : 2 ≤ (S.filter fun s => ⟪uw, s⟫ = hSupp S hS uw).card :=
          Finset.one_lt_card.mpr ⟨sw, Finset.mem_filter.mpr ⟨hswS, hsw_eq⟩,
            s₀, Finset.mem_filter.mpr ⟨hs₀S, hSup_uw.symm⟩, hswne⟩
        have huw_mem : uw ∈ edgeNormals S hS := (mem_edgeNormals_iff hS huw_norm).mpr hcard2
        have hle_x := hall uw huw_mem
        rw [hSup_uw, inner_smul_left, inner_smul_left] at hle_x
        simp only [RCLike.conj_to_real] at hle_x
        rw [inner_sub_right] at hwxpos
        have : ⟪w, x⟫ ≤ ⟪w, s₀⟫ := le_of_mul_le_mul_left hle_x hinv_pos
        linarith
      by_cases hp : 0 < ⟪wPlus, x - s₀⟫
      · exact hfinish wPlus s₂ hwPlus_ne (Finset.mem_erase.mp hs₂T).2 (Finset.mem_erase.mp hs₂T).1
          hwPlus_le hwPlus_s2 hp
      · exact hfinish wMinus s₁ hwMinus_ne (Finset.mem_erase.mp hs₁T).2 (Finset.mem_erase.mp hs₁T).1
          hwMinus_le hwMinus_s1 (by linarith)

private lemma interior_polygon_eq {S : Finset E2} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set E2))).Nonempty) :
    interior (convexHull ℝ (S : Set E2)) =
      ⋂ u ∈ edgeNormals S hS, {x : E2 | ⟪u, x⟫ < hSupp S hS u} := by
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hx u hu
    have hu_norm : ‖u‖ = 1 := (Finset.mem_filter.mp hu).2.1
    exact inner_lt_hSupp_of_mem_interior hS hx (by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm)
  · intro hlt
    have hopen : IsOpen (⋂ u ∈ edgeNormals S hS, {y : E2 | ⟪u, y⟫ < hSupp S hS u}) := by
      refine (edgeNormals S hS).finite_toSet.isOpen_biInter fun u _ => ?_
      exact isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hsub : (⋂ u ∈ edgeNormals S hS, {y : E2 | ⟪u, y⟫ < hSupp S hS u}) ⊆
        convexHull ℝ (S : Set E2) := by
      rw [polygon_eq_iInter_halfspaces hS hint]
      intro y hy
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hy ⊢
      exact fun u hu => (hy u hu).le
    exact interior_maximal hsub hopen (by simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact hlt)

private lemma closure_interior_polygon_eq {S : Finset E2} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set E2))).Nonempty) :
    closure (interior (convexHull ℝ (S : Set E2))) = convexHull ℝ (S : Set E2) := by
  apply Set.Subset.antisymm
  · exact closure_minimal interior_subset (Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet).isClosed
  · intro x hx
    obtain ⟨x₀, hx₀⟩ := hint
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx_le : ∀ u ∈ edgeNormals S hS, ⟪u, x⟫ ≤ hSupp S hS u := fun u _ => inner_le_hSupp hx
    have hx₀_lt : ∀ u ∈ edgeNormals S hS, ⟪u, x₀⟫ < hSupp S hS u := by
      rw [interior_polygon_eq hS ⟨x₀, hx₀⟩] at hx₀
      simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using hx₀
    set d := ‖x₀ - x‖ + 1
    have hd_pos : 0 < d := by positivity
    set t : ℝ := min (1 / 2) (ε / (2 * d))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨(1 - t) • x + t • x₀, ?_, ?_⟩
    · rw [interior_polygon_eq hS ⟨x₀, hx₀⟩]
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro u hu
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1 : (1 - t) * ⟪u, x⟫ ≤ (1 - t) * hSupp S hS u :=
        mul_le_mul_of_nonneg_left (hx_le u hu) (by linarith)
      have h2 : t * ⟪u, x₀⟫ < t * hSupp S hS u :=
        mul_lt_mul_of_pos_left (hx₀_lt u hu) ht_pos
      linarith
    · rw [dist_eq_norm]
      have heq : x - ((1 - t) • x + t • x₀) = (-t) • (x₀ - x) := by module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      have ht_le : t ≤ ε / (2 * d) := min_le_right _ _
      calc
        t * ‖x₀ - x‖ ≤ (ε / (2 * d)) * d := by
          gcongr
          linarith
        _ = ε / 2 := by field_simp [hd_pos.ne']
        _ < ε := by linarith

/-! ### Part 3: Face intervals, lattice finiteness, and opposite edges of equal length -/

private lemma edgeNormals_norm {S : Finset E2} {hS : S.Nonempty} {u : E2}
    (hu : u ∈ edgeNormals S hS) : ‖u‖ = 1 :=
  (Finset.mem_filter.mp hu).2.1

private lemma edgeNormals_ne_zero {S : Finset E2} {hS : S.Nonempty} {u : E2}
    (hu : u ∈ edgeNormals S hS) : u ≠ 0 := by
  intro h0
  have h1 := edgeNormals_norm hu
  rw [h0, norm_zero] at h1
  norm_num at h1

private lemma edgeNormals_card_ge_two {S : Finset E2} {hS : S.Nonempty} {u : E2}
    (hu : u ∈ edgeNormals S hS) : 2 ≤ (S.filter fun s => ⟪u, s⟫ = hSupp S hS u).card :=
  (Finset.mem_filter.mp hu).2.2

private lemma edgeNormals_face_nonempty {S : Finset E2} {hS : S.Nonempty} {u : E2}
    (hu : u ∈ edgeNormals S hS) : (S.filter fun s => ⟪u, s⟫ = hSupp S hS u).Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) (edgeNormals_card_ge_two hu))

private noncomputable def edgeMin {S : Finset E2} {hS : S.Nonempty} (u : E2)
    (hu : u ∈ edgeNormals S hS) : ℝ :=
  (S.filter fun s => ⟪u, s⟫ = hSupp S hS u).inf' (edgeNormals_face_nonempty hu) (fun s => ⟪rot90 u, s⟫)

private noncomputable def edgeMax {S : Finset E2} {hS : S.Nonempty} (u : E2)
    (hu : u ∈ edgeNormals S hS) : ℝ :=
  (S.filter fun s => ⟪u, s⟫ = hSupp S hS u).sup' (edgeNormals_face_nonempty hu) (fun s => ⟪rot90 u, s⟫)

private lemma edgeMin_lt_edgeMax {S : Finset E2} {hS : S.Nonempty} {u : E2}
    (hu : u ∈ edgeNormals S hS) : edgeMin u hu < edgeMax u hu := by
  have hcard := edgeNormals_card_ge_two hu
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by norm_num) hcard)
  have hu_norm := edgeNormals_norm hu
  have h1 : ⟪u, s₁⟫ = hSupp S hS u := (Finset.mem_filter.mp hs₁).2
  have h2 : ⟪u, s₂⟫ = hSupp S hS u := (Finset.mem_filter.mp hs₂).2
  have hdiff : ⟪rot90 u, s₁⟫ ≠ ⟪rot90 u, s₂⟫ := by
    intro heq
    apply hne
    rw [decomp_orthonormal hu_norm s₁, decomp_orthonormal hu_norm s₂, h1, h2, heq]
  have hle₁ : edgeMin u hu ≤ ⟪rot90 u, s₁⟫ :=
    Finset.inf'_le (f := fun s => ⟪rot90 u, s⟫) hs₁
  have hle₂ : edgeMin u hu ≤ ⟪rot90 u, s₂⟫ :=
    Finset.inf'_le (f := fun s => ⟪rot90 u, s⟫) hs₂
  have hge₁ : ⟪rot90 u, s₁⟫ ≤ edgeMax u hu :=
    Finset.le_sup' (f := fun s => ⟪rot90 u, s⟫) hs₁
  have hge₂ : ⟪rot90 u, s₂⟫ ≤ edgeMax u hu :=
    Finset.le_sup' (f := fun s => ⟪rot90 u, s⟫) hs₂
  rcases lt_or_gt_of_ne hdiff with hlt | hgt
  · linarith
  · linarith

private lemma mem_face_iff_coord {S : Finset E2} {hS : S.Nonempty} {u : E2}
    (hu : u ∈ edgeNormals S hS) (x : E2) :
    (x ∈ convexHull ℝ (S : Set E2) ∧ ⟪u, x⟫ = hSupp S hS u) ↔
      ∃ t ∈ Set.Icc (edgeMin u hu) (edgeMax u hu), x = hSupp S hS u • u + t • rot90 u := by
  have hu_norm := edgeNormals_norm hu
  let Su := S.filter fun s => ⟪u, s⟫ = hSupp S hS u
  have hSu_ne : Su.Nonempty := edgeNormals_face_nonempty hu
  constructor
  · rintro ⟨hx, hux⟩
    have hxf : x ∈ convexHull ℝ (Su : Set E2) := by
      rw [← face_eq_convexHull_filter hS u]; exact ⟨hx, hux⟩
    have hconv : Convex ℝ {y : E2 | edgeMin u hu ≤ ⟪rot90 u, y⟫ ∧ ⟪rot90 u, y⟫ ≤ edgeMax u hu} := by
      intro a ha b hb t₁ t₂ ht₁ ht₂ hsum
      obtain ⟨ha1, ha2⟩ := ha
      obtain ⟨hb1, hb2⟩ := hb
      change edgeMin u hu ≤ ⟪rot90 u, t₁ • a + t₂ • b⟫ ∧ ⟪rot90 u, t₁ • a + t₂ • b⟫ ≤ edgeMax u hu
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      constructor
      · calc
          edgeMin u hu = (t₁ + t₂) * edgeMin u hu := by rw [hsum, one_mul]
          _ = t₁ * edgeMin u hu + t₂ * edgeMin u hu := by ring
          _ ≤ t₁ * ⟪rot90 u, a⟫ + t₂ * ⟪rot90 u, b⟫ := by gcongr
      · calc
          t₁ * ⟪rot90 u, a⟫ + t₂ * ⟪rot90 u, b⟫ ≤ t₁ * edgeMax u hu + t₂ * edgeMax u hu := by gcongr
          _ = (t₁ + t₂) * edgeMax u hu := by ring
          _ = edgeMax u hu := by rw [hsum, one_mul]
    have hsub : (Su : Set E2) ⊆
        {y : E2 | edgeMin u hu ≤ ⟪rot90 u, y⟫ ∧ ⟪rot90 u, y⟫ ≤ edgeMax u hu} := by
      intro s hs
      have hs' := Finset.mem_coe.mp hs
      exact ⟨Finset.inf'_le (f := fun s => ⟪rot90 u, s⟫) hs',
        Finset.le_sup' (f := fun s => ⟪rot90 u, s⟫) hs'⟩
    have hxI := convexHull_min hsub hconv hxf
    refine ⟨⟪rot90 u, x⟫, hxI, ?_⟩
    conv_lhs => rw [decomp_orthonormal hu_norm x, hux]
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    obtain ⟨s₁, hs₁, hs₁eq⟩ := Finset.exists_mem_eq_inf' hSu_ne (fun s => ⟪rot90 u, s⟫)
    obtain ⟨s₂, hs₂, hs₂eq⟩ := Finset.exists_mem_eq_sup' hSu_ne (fun s => ⟪rot90 u, s⟫)
    have hlen : 0 < edgeMax u hu - edgeMin u hu := sub_pos.mpr (edgeMin_lt_edgeMax hu)
    have hs₁_decomp : s₁ = hSupp S hS u • u + edgeMin u hu • rot90 u := by
      conv_lhs => rw [decomp_orthonormal hu_norm s₁]
      rw [(Finset.mem_filter.mp hs₁).2, ← hs₁eq]
      rfl
    have hs₂_decomp : s₂ = hSupp S hS u • u + edgeMax u hu • rot90 u := by
      conv_lhs => rw [decomp_orthonormal hu_norm s₂]
      rw [(Finset.mem_filter.mp hs₂).2, ← hs₂eq]
      rfl
    let w₂ : ℝ := (t - edgeMin u hu) / (edgeMax u hu - edgeMin u hu)
    let w₁ : ℝ := 1 - w₂
    have hw₂_nn : 0 ≤ w₂ := div_nonneg (by linarith) hlen.le
    have hw₁_nn : 0 ≤ w₁ := by
      have : w₂ ≤ 1 := (div_le_one hlen).mpr (by linarith)
      linarith
    have hcomb : hSupp S hS u • u + t • rot90 u = w₁ • s₁ + w₂ • s₂ := by
      rw [hs₁_decomp, hs₂_decomp]
      have hsum : w₁ + w₂ = 1 := by ring
      have ht_eq : w₁ * edgeMin u hu + w₂ * edgeMax u hu = t := by
        simp only [w₁, w₂]
        field_simp [hlen.ne']
        ring
      calc
        hSupp S hS u • u + t • rot90 u
            = ((w₁ + w₂) * hSupp S hS u) • u + (w₁ * edgeMin u hu + w₂ * edgeMax u hu) • rot90 u := by
              rw [hsum, one_mul, ht_eq]
        _ = w₁ • (hSupp S hS u • u + edgeMin u hu • rot90 u) +
            w₂ • (hSupp S hS u • u + edgeMax u hu • rot90 u) := by
              rw [add_mul, add_smul, add_smul, smul_add, smul_add, mul_smul, mul_smul,
                mul_smul, mul_smul]
              abel
    have hs₁P : s₁ ∈ convexHull ℝ (S : Set E2) :=
      subset_convexHull ℝ (S : Set E2) (Finset.mem_coe.mpr (Finset.mem_filter.mp hs₁).1)
    have hs₂P : s₂ ∈ convexHull ℝ (S : Set E2) :=
      subset_convexHull ℝ (S : Set E2) (Finset.mem_coe.mpr (Finset.mem_filter.mp hs₂).1)
    constructor
    · rw [hcomb]
      exact (convex_convexHull ℝ (S : Set E2)) hs₁P hs₂P hw₁_nn hw₂_nn (by ring)
    · exact (inner_decomp_unit hu_norm (hSupp S hS u) t).1

private lemma relint_face_strict_other {S : Finset E2} {hS : S.Nonempty}
    (hint : (interior (convexHull ℝ (S : Set E2))).Nonempty)
    {u : E2} (hu : u ∈ edgeNormals S hS) {t : ℝ}
    (ht : t ∈ Set.Ioo (edgeMin u hu) (edgeMax u hu)) :
    ∀ w ∈ edgeNormals S hS, w ≠ u → ⟪w, hSupp S hS u • u + t • rot90 u⟫ < hSupp S hS w := by
  intro w hw hwu
  set x := hSupp S hS u • u + t • rot90 u
  have hxP : x ∈ convexHull ℝ (S : Set E2) :=
    ((mem_face_iff_coord hu x).mpr ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩).1
  have hle : ⟪w, x⟫ ≤ hSupp S hS w := inner_le_hSupp hxP
  refine lt_of_le_of_ne hle fun heq => ?_
  have hu_norm := edgeNormals_norm hu
  have hw_norm := edgeNormals_norm hw
  have hwnu : w ≠ -u := by
    intro hneg
    obtain ⟨x₀, hx₀⟩ := hint
    have h1 := inner_lt_hSupp_of_mem_interior hS hx₀ (edgeNormals_ne_zero hu)
    have h2 := inner_lt_hSupp_of_mem_interior hS hx₀ (edgeNormals_ne_zero hw)
    have h3 : ⟪u, x⟫ = hSupp S hS u := (inner_decomp_unit hu_norm (hSupp S hS u) t).1
    rw [hneg, inner_neg_left, h3] at heq
    rw [hneg, inner_neg_left] at h2
    linarith
  have hcne : cross u w ≠ 0 := by
    intro hc0
    rcases unit_eq_or_neg_of_cross_zero hu_norm hw_norm hc0 with h | h
    · exact hwu h
    · exact hwnu h
  have hwr_ne : ⟪w, rot90 u⟫ ≠ 0 := by
    rw [inner_rot90_right, cross_anticomm]
    simpa using hcne
  set ε := min (t - edgeMin u hu) (edgeMax u hu - t)
  have hε_pos : 0 < ε := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have hx_plus : hSupp S hS u • u + (t + ε) • rot90 u ∈ convexHull ℝ (S : Set E2) :=
    ((mem_face_iff_coord hu _).mpr ⟨t + ε,
      ⟨by linarith [ht.1], by linarith [min_le_right (t - edgeMin u hu) (edgeMax u hu - t)]⟩, rfl⟩).1
  have hx_minus : hSupp S hS u • u + (t - ε) • rot90 u ∈ convexHull ℝ (S : Set E2) :=
    ((mem_face_iff_coord hu _).mpr ⟨t - ε,
      ⟨by linarith [min_le_left (t - edgeMin u hu) (edgeMax u hu - t)], by linarith [ht.2]⟩, rfl⟩).1
  have h1 : ⟪w, x + ε • rot90 u⟫ ≤ hSupp S hS w := by
    have hxp : x + ε • rot90 u = hSupp S hS u • u + (t + ε) • rot90 u := by
      simp only [x, add_smul]; abel
    rw [hxp]; exact inner_le_hSupp hx_plus
  have h2 : ⟪w, x - ε • rot90 u⟫ ≤ hSupp S hS w := by
    have hxm : x - ε • rot90 u = hSupp S hS u • u + (t - ε) • rot90 u := by
      simp only [x, sub_smul]; abel
    rw [hxm]; exact inner_le_hSupp hx_minus
  rw [inner_add_right, inner_smul_right, heq] at h1
  rw [inner_sub_right, inner_smul_right, heq] at h2
  have hpos1 : ε * ⟪w, rot90 u⟫ ≤ 0 := by linarith
  have hpos2 : 0 ≤ ε * ⟪w, rot90 u⟫ := by linarith
  have hzero : ε * ⟪w, rot90 u⟫ = 0 := le_antisymm hpos1 hpos2
  rcases mul_eq_zero.mp hzero with h | h
  · linarith
  · exact hwr_ne h

private lemma relint_face_halfball_in_interior {S : Finset E2} {hS : S.Nonempty}
    (hint : (interior (convexHull ℝ (S : Set E2))).Nonempty)
    {u : E2} (hu : u ∈ edgeNormals S hS) {t : ℝ}
    (ht : t ∈ Set.Ioo (edgeMin u hu) (edgeMax u hu)) :
    ∃ δ > 0, ∀ y : E2, ‖y - (hSupp S hS u • u + t • rot90 u)‖ < δ →
      ⟪u, y⟫ < hSupp S hS u → y ∈ interior (convexHull ℝ (S : Set E2)) := by
  set x := hSupp S hS u • u + t • rot90 u
  let others := (edgeNormals S hS).erase u
  by_cases hemp : others.Nonempty
  · obtain ⟨w₀, hw₀, hw₀min⟩ := Finset.exists_min_image others (fun w => hSupp S hS w - ⟪w, x⟫) hemp
    have hδ_pos : 0 < hSupp S hS w₀ - ⟪w₀, x⟫ := by
      obtain ⟨hne, hw₀mem⟩ := Finset.mem_erase.mp hw₀
      linarith [relint_face_strict_other hint hu ht w₀ hw₀mem hne]
    refine ⟨hSupp S hS w₀ - ⟪w₀, x⟫, hδ_pos, fun y hy huy => ?_⟩
    rw [interior_polygon_eq hS hint]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro w hw
    by_cases hwu : w = u
    · rwa [hwu]
    · have hwo : w ∈ others := Finset.mem_erase.mpr ⟨hwu, hw⟩
      have hmin := hw₀min w hwo
      have hcs : ⟪w, y - x⟫ ≤ ‖w‖ * ‖y - x‖ := real_inner_le_norm w (y - x)
      rw [edgeNormals_norm hw, one_mul, inner_sub_right] at hcs
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine ⟨1, one_pos, fun y _ huy => ?_⟩
    rw [interior_polygon_eq hS hint]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro w hw
    by_cases hwu : w = u
    · rwa [hwu]
    · have : w ∈ others := Finset.mem_erase.mpr ⟨hwu, hw⟩
      rw [hemp] at this
      exact (Finset.notMem_empty w this).elim

private lemma interval_sum_le_of_disjoint {ι : Type*} [DecidableEq ι] :
    ∀ (n : ℕ) (F : Finset ι), F.card = n →
      ∀ (α β : ι → ℝ) (a b : ℝ), a ≤ b →
      (∀ i ∈ F, a ≤ α i ∧ α i < β i ∧ β i ≤ b) →
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (Set.Ioo (α i) (β i)) (Set.Ioo (α j) (β j))) →
      ∑ i ∈ F, (β i - α i) ≤ b - a := by
  intro n
  induction n with
  | zero =>
    intro F hF α β a b hab _ _
    rw [Finset.card_eq_zero.mp hF, Finset.sum_empty]
    linarith
  | succ k ih =>
    intro F hF α β a b hab hsub hdisj
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image F β hFne
    have hle_α : ∀ j ∈ F.erase i₀, β j ≤ α i₀ := by
      intro j hj
      obtain ⟨hjne, hjF⟩ := Finset.mem_erase.mp hj
      by_contra hgt
      push Not at hgt
      have hβj : β j ≤ β i₀ := hmax j hjF
      have hαj : α j < β j := (hsub j hjF).2.1
      let m := (max (α j) (α i₀) + β j) / 2
      have hmlt : max (α j) (α i₀) < β j := max_lt hαj hgt
      have hm1 : m ∈ Set.Ioo (α j) (β j) := by
        dsimp only [m]
        exact ⟨by linarith [le_max_left (α j) (α i₀)], by linarith⟩
      have hm2 : m ∈ Set.Ioo (α i₀) (β i₀) := by
        dsimp only [m]
        exact ⟨by linarith [le_max_right (α j) (α i₀)], by linarith⟩
      exact Set.disjoint_left.mp (hdisj j hjF i₀ hi₀ hjne) hm1 hm2
    have hcard' : (F.erase i₀).card = k := by
      rw [Finset.card_erase_of_mem hi₀, hF]; omega
    have ha_le_α : a ≤ α i₀ := (hsub i₀ hi₀).1
    have hih := ih (F.erase i₀) hcard' α β a (α i₀) ha_le_α
      (fun j hj => ⟨(hsub j (Finset.mem_erase.mp hj).2).1,
        (hsub j (Finset.mem_erase.mp hj).2).2.1, hle_α j hj⟩)
      (fun j hj l hl hne => hdisj j (Finset.mem_erase.mp hj).2 l (Finset.mem_erase.mp hl).2 hne)
    rw [← Finset.add_sum_erase F (fun i => β i - α i) hi₀]
    linarith [(hsub i₀ hi₀).2.2]

private lemma sub_le_interval_sum_of_cover {ι : Type*} [DecidableEq ι] :
    ∀ (n : ℕ) (F : Finset ι), F.card = n →
      ∀ (α β : ι → ℝ) (a b : ℝ) (E : Set ℝ), E.Finite → a ≤ b →
      (∀ i ∈ F, a ≤ α i ∧ α i < β i ∧ β i ≤ b) →
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (Set.Ioo (α i) (β i)) (Set.Ioo (α j) (β j))) →
      Set.Ioo a b ⊆ (⋃ i ∈ F, Set.Icc (α i) (β i)) ∪ E →
      b - a ≤ ∑ i ∈ F, (β i - α i) := by
  intro n
  induction n with
  | zero =>
    intro F hF α β a b E hE hab _ _ hcov
    rw [Finset.card_eq_zero.mp hF] at hcov ⊢
    rw [Finset.sum_empty]
    by_contra hlt
    have hab_lt : a < b := by linarith
    have hsubE : Set.Ioo a b ⊆ E := by
      intro t ht
      rcases hcov ht with hU | hEt
      · simp at hU
      · exact hEt
    exact (Set.Ioo_infinite hab_lt) (hE.subset hsubE)
  | succ k ih =>
    intro F hF α β a b E hE hab hsub hdisj hcov
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image F β hFne
    have hβ_eq : β i₀ = b := by
      refine le_antisymm (hsub i₀ hi₀).2.2 ?_
      by_contra hlt
      push Not at hlt
      have hsubE : Set.Ioo (β i₀) b ⊆ E := by
        intro t ht
        have ht_ab : t ∈ Set.Ioo a b := ⟨lt_trans (lt_of_le_of_lt (hsub i₀ hi₀).1 (hsub i₀ hi₀).2.1) ht.1, ht.2⟩
        rcases hcov ht_ab with hU | hEt
        · simp only [Set.mem_iUnion, Set.mem_Icc] at hU
          obtain ⟨j, hjF, _, htj⟩ := hU
          linarith [hmax j hjF, ht.1]
        · exact hEt
      exact (Set.Ioo_infinite hlt) (hE.subset hsubE)
    have hle_α : ∀ j ∈ F.erase i₀, β j ≤ α i₀ := by
      intro j hj
      obtain ⟨hjne, hjF⟩ := Finset.mem_erase.mp hj
      by_contra hgt
      push Not at hgt
      have hβj : β j ≤ β i₀ := hmax j hjF
      have hαj : α j < β j := (hsub j hjF).2.1
      let m := (max (α j) (α i₀) + β j) / 2
      have hmlt : max (α j) (α i₀) < β j := max_lt hαj hgt
      have hm1 : m ∈ Set.Ioo (α j) (β j) := by
        dsimp only [m]
        exact ⟨by linarith [le_max_left (α j) (α i₀)], by linarith⟩
      have hm2 : m ∈ Set.Ioo (α i₀) (β i₀) := by
        dsimp only [m]
        exact ⟨by linarith [le_max_right (α j) (α i₀)], by linarith⟩
      exact Set.disjoint_left.mp (hdisj j hjF i₀ hi₀ hjne) hm1 hm2
    have hcard' : (F.erase i₀).card = k := by
      rw [Finset.card_erase_of_mem hi₀, hF]; omega
    have hcov' : Set.Ioo a (α i₀) ⊆ (⋃ j ∈ F.erase i₀, Set.Icc (α j) (β j)) ∪ E := by
      intro t ht
      have ht_ab : t ∈ Set.Ioo a b :=
        ⟨ht.1, lt_of_lt_of_le (lt_trans ht.2 (hsub i₀ hi₀).2.1) (hsub i₀ hi₀).2.2⟩
      rcases hcov ht_ab with hU | hEt
      · left
        simp only [Set.mem_iUnion, Set.mem_Icc] at hU ⊢
        obtain ⟨j, hjF, ht1, ht2⟩ := hU
        have hjne : j ≠ i₀ := by
          intro heq; rw [heq] at ht1; linarith [ht.2]
        exact ⟨j, Finset.mem_erase.mpr ⟨hjne, hjF⟩, ht1, ht2⟩
      · right; exact hEt
    have hih := ih (F.erase i₀) hcard' α β a (α i₀) E hE (hsub i₀ hi₀).1
      (fun j hj => ⟨(hsub j (Finset.mem_erase.mp hj).2).1,
        (hsub j (Finset.mem_erase.mp hj).2).2.1, hle_α j hj⟩)
      (fun j hj l hl hne => hdisj j (Finset.mem_erase.mp hj).2 l (Finset.mem_erase.mp hl).2 hne)
      hcov'
    rw [← Finset.add_sum_erase F (fun i => β i - α i) hi₀, hβ_eq]
    linarith

private lemma lattice_repr_int (b : Basis (Fin 2) ℝ E2) {v : E2} (hv : v ∈ lattice b)
    (i : Fin 2) : ∃ k : ℤ, b.repr v i = (k : ℝ) := by
  refine Submodule.span_induction (p := fun w _ => ∃ k : ℤ, b.repr w i = (k : ℝ))
    ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j, rfl⟩
    rw [Basis.repr_self, Finsupp.single_apply]
    by_cases hji : j = i
    · refine ⟨1, ?_⟩; simp [hji]
    · refine ⟨0, ?_⟩; simp [hji]
  · refine ⟨0, ?_⟩; simp
  · rintro x y _ _ ⟨kx, hkx⟩ ⟨ky, hky⟩
    refine ⟨kx + ky, ?_⟩
    rw [map_add, Finsupp.add_apply, hkx, hky, Int.cast_add]
  · rintro z x _ ⟨kx, hkx⟩
    refine ⟨z * kx, ?_⟩
    rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, zsmul_eq_mul, hkx, Int.cast_mul]

private lemma finite_lattice_norm_le (b : Basis (Fin 2) ℝ E2) (R : ℝ) :
    {v : E2 | v ∈ lattice b ∧ ‖v‖ ≤ R}.Finite := by
  let L : E2 →L[ℝ] (Fin 2 → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  have hL : ∀ x : E2, ∀ i : Fin 2, |b.repr x i| ≤ ‖L‖ * ‖x‖ := by
    intro x i
    have h1 : ‖L x i‖ ≤ ‖L x‖ := norm_le_pi_norm (L x) i
    have h2 : ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
    have h3 : L x i = b.repr x i := rfl
    rw [h3, Real.norm_eq_abs] at h1
    exact h1.trans h2
  set M : ℤ := Int.ceil (‖L‖ * max R 0) + 1
  let φ : E2 → (Fin 2 → ℤ) := fun v i => Int.floor (b.repr v i)
  have hinj : Set.InjOn φ {v : E2 | v ∈ lattice b ∧ ‖v‖ ≤ R} := by
    intro v₁ hv₁ v₂ hv₂ hEq
    apply b.repr.injective
    ext i
    obtain ⟨k₁, hk₁⟩ := lattice_repr_int b hv₁.1 i
    obtain ⟨k₂, hk₂⟩ := lattice_repr_int b hv₂.1 i
    have hf1 : φ v₁ i = k₁ := by simp [φ, hk₁]
    have hf2 : φ v₂ i = k₂ := by simp [φ, hk₂]
    have hk : k₁ = k₂ := by rw [← hf1, ← hf2, hEq]
    rw [hk₁, hk₂, hk]
  have hbox : (φ '' {v : E2 | v ∈ lattice b ∧ ‖v‖ ≤ R}) ⊆
      Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-M) M) := by
    rintro _ ⟨v, ⟨hvL, hvR⟩, rfl⟩ i _
    obtain ⟨k, hk⟩ := lattice_repr_int b hvL i
    have hφ : φ v i = k := by simp [φ, hk]
    have habs : |(k : ℝ)| ≤ ‖L‖ * max R 0 := by
      rw [← hk]
      exact (hL v i).trans (mul_le_mul_of_nonneg_left (hvR.trans (le_max_left R 0)) (norm_nonneg L))
    have hleM : (k : ℝ) ≤ (M : ℝ) := by
      have h1 : (k : ℝ) ≤ |(k : ℝ)| := le_abs_self _
      have h2 : ‖L‖ * max R 0 ≤ Int.ceil (‖L‖ * max R 0) := Int.le_ceil _
      have h3 : (M : ℝ) = (Int.ceil (‖L‖ * max R 0) : ℝ) + 1 := by simp [M]
      linarith
    have hgeM : ((-M : ℤ) : ℝ) ≤ (k : ℝ) := by
      have h1 : -(k : ℝ) ≤ |(k : ℝ)| := neg_le_abs _
      have h2 : ‖L‖ * max R 0 ≤ Int.ceil (‖L‖ * max R 0) := Int.le_ceil _
      have h3 : (M : ℝ) = (Int.ceil (‖L‖ * max R 0) : ℝ) + 1 := by simp [M]
      simp only [Int.cast_neg]
      linarith
    rw [hφ]
    exact ⟨Int.cast_le.mp hgeM, Int.cast_le.mp hleM⟩
  have hfin_box : (Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-M) M)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc (-M) M
  exact Set.Finite.of_finite_image (hfin_box.subset hbox) hinj

private lemma parallelohedron_opposite_edge {S : Finset E2} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set E2))).Nonempty)
    (b : Basis (Fin 2) ℝ E2)
    (hcov : ∀ x : E2, ∃ v ∈ lattice b, x - v ∈ convexHull ℝ (S : Set E2))
    (hdisj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S : Set E2)))
        ((fun x => w + x) '' interior (convexHull ℝ (S : Set E2))))
    {u : E2} (hu : u ∈ edgeNormals S hS) :
    ∃ (hnu : -u ∈ edgeNormals S hS),
      edgeMax (-u) hnu - edgeMin (-u) hnu = edgeMax u hu - edgeMin u hu ∧
      ∃ v ∈ lattice b, v ≠ 0 ∧ ∃ x : E2,
        x ∈ convexHull ℝ (S : Set E2) ∧ ⟪u, x⟫ = hSupp S hS u ∧
        edgeMin u hu < ⟪rot90 u, x⟫ ∧ ⟪rot90 u, x⟫ < edgeMax u hu ∧
        x - v ∈ convexHull ℝ (S : Set E2) ∧ ⟪-u, x - v⟫ = hSupp S hS (-u) ∧
        edgeMin (-u) hnu < ⟪rot90 (-u), x - v⟫ ∧ ⟪rot90 (-u), x - v⟫ < edgeMax (-u) hnu := by
  let P := convexHull ℝ (S : Set E2)
  have hP_compact : IsCompact P := Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet
  have hP_closed : IsClosed P := hP_compact.isClosed
  have hP_conv : Convex ℝ P := convex_convexHull ℝ (S : Set E2)
  obtain ⟨R, hR⟩ := hP_compact.isBounded.subset_closedBall (0 : E2)
  have hP_norm : ∀ y ∈ P, ‖y‖ ≤ R := fun y hy => by
    have := hR hy; simpa [Metric.mem_closedBall, dist_eq_norm] using this
  have hR_nn : 0 ≤ R := by
    obtain ⟨s, hs⟩ := hS
    exact (norm_nonneg s).trans (hP_norm s (subset_convexHull ℝ (S : Set E2) (Finset.mem_coe.mpr hs)))
  have hV_fin : {v : E2 | v ∈ lattice b ∧ ‖v‖ ≤ 2 * R + 1}.Finite :=
    finite_lattice_norm_le b (2 * R + 1)
  let Vall : Finset E2 := hV_fin.toFinset.erase 0
  have hVall_mem : ∀ v : E2, v ∈ Vall ↔ v ≠ 0 ∧ v ∈ lattice b ∧ ‖v‖ ≤ 2 * R + 1 := by
    intro v
    simp [Vall, Set.Finite.mem_toFinset]
  -- Core separation lemma: for ANY edge normal w and ANY v ∈ L \ {0} whose translate meets F(w) in 2 points
  have hsep : ∀ (w : E2) (hw : w ∈ edgeNormals S hS) (v : E2), v ∈ lattice b → v ≠ 0 →
      ∀ (t₁ t₂ : ℝ), t₁ < t₂ →
        t₁ ∈ Set.Icc (edgeMin w hw) (edgeMax w hw) →
        t₂ ∈ Set.Icc (edgeMin w hw) (edgeMax w hw) →
        hSupp S hS w • w + t₁ • rot90 w - v ∈ P →
        hSupp S hS w • w + t₂ • rot90 w - v ∈ P →
        (∃ hnw : -w ∈ edgeNormals S hS,
          hSupp S hS (-w) = ⟪w, v⟫ - hSupp S hS w) := by
    intro w hw v hvL hvne t₁ t₂ htlt ht₁ ht₂ hp₁ hp₂
    have hw_norm := edgeNormals_norm hw
    let tm := (t₁ + t₂) / 2
    have htm_oo : tm ∈ Set.Ioo (edgeMin w hw) (edgeMax w hw) := by
      dsimp only [tm]
      exact ⟨by linarith [ht₁.1], by linarith [ht₂.2]⟩
    set xm := hSupp S hS w • w + tm • rot90 w
    have hxm_sub : xm - v ∈ P := by
      have heq : xm - v = (1 / 2 : ℝ) • (hSupp S hS w • w + t₁ • rot90 w - v) +
          (1 / 2 : ℝ) • (hSupp S hS w • w + t₂ • rot90 w - v) := by
        simp only [xm, tm]
        have h1 : ((t₁ + t₂) / 2) • rot90 w = (1 / 2 : ℝ) • (t₁ • rot90 w) + (1 / 2 : ℝ) • (t₂ • rot90 w) := by
          rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
        rw [h1]
        module
      rw [heq]
      exact hP_conv hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
    -- Step 1: ∀ p ∈ P, ⟪w, v + p⟫ ≥ hSupp S hS w
    have hge_all : ∀ p ∈ P, hSupp S hS w ≤ ⟪w, v + p⟫ := by
      intro p hp
      by_contra hlt
      push Not at hlt
      -- Approximate p by p' ∈ interior P with ⟪w, v + p'⟫ < hSupp w
      have hp_cl : p ∈ closure (interior P) := by rw [closure_interior_polygon_eq hS hint]; exact hp
      rw [Metric.mem_closure_iff] at hp_cl
      have hgap : 0 < hSupp S hS w - ⟪w, v + p⟫ := by linarith
      obtain ⟨p', hp'int, hdistp⟩ := hp_cl (hSupp S hS w - ⟪w, v + p⟫) hgap
      have hp'_lt : ⟪w, v + p'⟫ < hSupp S hS w := by
        have hcs : ⟪w, p' - p⟫ ≤ ‖w‖ * ‖p' - p‖ := real_inner_le_norm w (p' - p)
        rw [hw_norm, one_mul, inner_sub_right] at hcs
        have hdp : ‖p' - p‖ < hSupp S hS w - ⟪w, v + p⟫ := by
          rw [dist_eq_norm, norm_sub_rev] at hdistp; exact hdistp
        rw [inner_add_right] at hdp ⊢
        linarith
      obtain ⟨δ, hδpos, hhalf⟩ := relint_face_halfball_in_interior hint hw htm_oo
      set d := ‖v + p' - xm‖ + 1
      have hd_pos : 0 < d := by positivity
      set ε := min (1 / 2) (δ / (2 * d))
      have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      set q := (1 - ε) • (xm - v) + ε • p'
      have hq_int : q ∈ interior P := by
        rw [interior_polygon_eq hS hint]
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro w' hw'
        have h1 : ⟪w', xm - v⟫ ≤ hSupp S hS w' := inner_le_hSupp hxm_sub
        have h2 : ⟪w', p'⟫ < hSupp S hS w' := by
          rw [interior_polygon_eq hS hint] at hp'int
          exact (Set.mem_iInter₂.mp hp'int) w' hw'
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        have hm1 : (1 - ε) * ⟪w', xm - v⟫ ≤ (1 - ε) * hSupp S hS w' :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        have hm2 : ε * ⟪w', p'⟫ < ε * hSupp S hS w' := mul_lt_mul_of_pos_left h2 hε_pos
        linarith
      set y := v + q
      have hy_eq : y = (1 - ε) • xm + ε • (v + p') := by simp only [y, q]; module
      have hy_dist : ‖y - xm‖ < δ := by
        have hsub : y - xm = ε • (v + p' - xm) := by rw [hy_eq]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        calc
          ε * ‖v + p' - xm‖ ≤ (δ / (2 * d)) * d := by
            gcongr
            · exact min_le_right _ _
            · linarith
          _ = δ / 2 := by field_simp [hd_pos.ne']
          _ < δ := by linarith
      have hy_lt : ⟪w, y⟫ < hSupp S hS w := by
        rw [hy_eq, inner_add_right, inner_smul_right, inner_smul_right]
        have hxm_w : ⟪w, xm⟫ = hSupp S hS w := (inner_decomp_unit hw_norm (hSupp S hS w) tm).1
        rw [hxm_w]
        nlinarith
      have hy_int0 : y ∈ (fun x => (0 : E2) + x) '' interior P :=
        ⟨y, hhalf y hy_dist hy_lt, zero_add y⟩
      have hy_intv : y ∈ (fun x => v + x) '' interior P := ⟨q, hq_int, rfl⟩
      exact Set.disjoint_left.mp (hdisj 0 (zero_mem _) v hvL hvne.symm) hy_int0 hy_intv
    have hSupp_neg : hSupp S hS (-w) = ⟪w, v⟫ - hSupp S hS w := by
      apply le_antisymm
      · rw [hSupp, Finset.sup'_le_iff]
        intro s hs
        have h1 := hge_all s (subset_convexHull ℝ (S : Set E2) (Finset.mem_coe.mpr hs))
        rw [inner_add_right] at h1
        rw [inner_neg_left]
        linarith
      · have hle := inner_le_hSupp (hS := hS) (u := -w) hxm_sub
        have hxm_w : ⟪w, xm⟫ = hSupp S hS w := (inner_decomp_unit hw_norm (hSupp S hS w) tm).1
        rw [inner_neg_left, inner_sub_right, hxm_w] at hle
        linarith
    have hnw_norm : ‖-w‖ = 1 := by rw [norm_neg, hw_norm]
    have hx1_eq : ⟪-w, hSupp S hS w • w + t₁ • rot90 w - v⟫ = hSupp S hS (-w) := by
      rw [hSupp_neg, inner_neg_left, inner_sub_right,
        (inner_decomp_unit hw_norm (hSupp S hS w) t₁).1]
      ring
    have hx2_eq : ⟪-w, hSupp S hS w • w + t₂ • rot90 w - v⟫ = hSupp S hS (-w) := by
      rw [hSupp_neg, inner_neg_left, inner_sub_right,
        (inner_decomp_unit hw_norm (hSupp S hS w) t₂).1]
      ring
    have hne12 : hSupp S hS w • w + t₁ • rot90 w - v ≠ hSupp S hS w • w + t₂ • rot90 w - v := by
      intro heq
      have h1 : ⟪rot90 w, hSupp S hS w • w + t₁ • rot90 w⟫ =
          ⟪rot90 w, hSupp S hS w • w + t₂ • rot90 w⟫ := by
        have : hSupp S hS w • w + t₁ • rot90 w = hSupp S hS w • w + t₂ • rot90 w :=
          sub_left_inj.mp heq
        rw [this]
      rw [(inner_decomp_unit hw_norm _ t₁).2, (inner_decomp_unit hw_norm _ t₂).2] at h1
      linarith
    have hnw_mem : -w ∈ edgeNormals S hS :=
      (mem_edgeNormals_iff hS hnw_norm).mpr
        (two_le_filter_of_exists_ne_in_face hS (-w) hp₁ hx1_eq hp₂ hx2_eq hne12)
    exact ⟨hnw_mem, hSupp_neg⟩
  -- Step 2: For any edge normal w, cover (edgeMin w, edgeMax w) by Vall
  have hcover_edge : ∀ (w : E2) (hw : w ∈ edgeNormals S hS) (t : ℝ),
      t ∈ Set.Ioo (edgeMin w hw) (edgeMax w hw) →
      ∃ v ∈ Vall, hSupp S hS w • w + t • rot90 w - v ∈ P := by
    intro w hw t ht
    have hw_norm := edgeNormals_norm hw
    set x := hSupp S hS w • w + t • rot90 w
    have hxP : x ∈ P := ((mem_face_iff_coord hw x).mpr ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩).1
    have hstep : ∀ n : ℕ, ∃ v ∈ Vall, x + ((n + 1 : ℝ)⁻¹) • w - v ∈ P := by
      intro n
      set xn := x + ((n + 1 : ℝ)⁻¹) • w
      obtain ⟨v, hvL, hxv⟩ := hcov xn
      have hvne : v ≠ 0 := by
        intro hv0
        rw [hv0, sub_zero] at hxv
        have hle := inner_le_hSupp (hS := hS) (u := w) hxv
        have hxw : ⟪w, x⟫ = hSupp S hS w := (inner_decomp_unit hw_norm (hSupp S hS w) t).1
        rw [inner_add_right, inner_smul_right, hxw, real_inner_self_eq_norm_sq, hw_norm,
          one_pow, mul_one] at hle
        have hpos : (0 : ℝ) < ((n + 1 : ℝ)⁻¹) := inv_pos.mpr (by positivity)
        linarith
      have hvn : ‖v‖ ≤ 2 * R + 1 := by
        have hveq : v = x + ((n + 1 : ℝ)⁻¹) • w - (xn - v) := by simp [xn]
        calc
          ‖v‖ = ‖x + ((n + 1 : ℝ)⁻¹) • w - (xn - v)‖ := congrArg norm hveq
          _ ≤ ‖x + ((n + 1 : ℝ)⁻¹) • w‖ + ‖xn - v‖ := norm_sub_le _ _
          _ ≤ (‖x‖ + ‖((n + 1 : ℝ)⁻¹) • w‖) + R := by
              gcongr
              · exact norm_add_le _ _
              · exact hP_norm _ hxv
          _ ≤ (R + 1) + R := by
              have h1 : ‖x‖ ≤ R := hP_norm x hxP
              have h2 : ‖((n + 1 : ℝ)⁻¹) • w‖ ≤ 1 := by
                rw [norm_smul, hw_norm, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
                exact inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
              linarith
          _ = 2 * R + 1 := by ring
      exact ⟨v, (hVall_mem v).mpr ⟨hvne, hvL, hvn⟩, hxv⟩
    choose f hfV hfP using hstep
    have hinf : ∃ v ∈ Vall, Set.Infinite {n : ℕ | f n = v} := by
      have hrange : Set.range f ⊆ (Vall : Set E2) := by
        rintro _ ⟨n, rfl⟩; exact hfV n
      have hfin : (Set.range f).Finite := Vall.finite_toSet.subset hrange
      obtain ⟨y, hyinf⟩ := Finite.exists_infinite_fiber (f := fun n : ℕ => (⟨f n, hfV n⟩ : {v // v ∈ Vall}))
      refine ⟨y.1, y.2, ?_⟩
      have hinf_set : ((fun n : ℕ => (⟨f n, hfV n⟩ : {v // v ∈ Vall})) ⁻¹' {y}).Infinite :=
        Set.infinite_coe_iff.mp hyinf
      refine hinf_set.mono ?_
      intro n hn
      exact congrArg Subtype.val (Set.mem_singleton_iff.mp hn)
    obtain ⟨v, hvV, hvinf⟩ := hinf
    refine ⟨v, hvV, ?_⟩
    -- x - v is in closure P = P
    rw [← hP_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    obtain ⟨n, hn_eq, hn_ge⟩ := hvinf.exists_gt N
    refine ⟨x + ((n + 1 : ℝ)⁻¹) • w - v, ?_, ?_⟩
    · have := hfP n; rwa [hn_eq] at this
    · rw [dist_eq_norm]
      have hdiff : x - v - (x + ((n + 1 : ℝ)⁻¹) • w - v) = -(((n + 1 : ℝ)⁻¹) • w) := by abel
      rw [hdiff, norm_neg, norm_smul, hw_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (by positivity))]
      have hNlt : 1 / ε < (n : ℝ) + 1 := by
        have h1 : (N : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn_ge
        linarith
      have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc
        ((n : ℝ) + 1)⁻¹ < (1 / ε)⁻¹ := inv_strictAnti₀ (by positivity) hNlt
        _ = ε := by field_simp [hε.ne']
  -- Step 3: Show some v ∈ Vall hits F(u) in ≥ 2 points, giving -u ∈ edgeNormals
  have hex_two : ∃ v ∈ Vall, ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
      t₁ ∈ Set.Icc (edgeMin u hu) (edgeMax u hu) ∧
      t₂ ∈ Set.Icc (edgeMin u hu) (edgeMax u hu) ∧
      hSupp S hS u • u + t₁ • rot90 u - v ∈ P ∧
      hSupp S hS u • u + t₂ • rot90 u - v ∈ P := by
    by_contra hno
    push Not at hno
    -- For each v ∈ Vall, {t ∈ Ioo | ... ∈ P} has at most 1 point, contradicting infinite Ioo
    have hsub_fin : (Set.Ioo (edgeMin u hu) (edgeMax u hu)).Finite := by
      have hcovU : Set.Ioo (edgeMin u hu) (edgeMax u hu) ⊆
          ⋃ v ∈ Vall, {t ∈ Set.Ioo (edgeMin u hu) (edgeMax u hu) | hSupp S hS u • u + t • rot90 u - v ∈ P} := by
        intro t ht
        obtain ⟨v, hvV, hvp⟩ := hcover_edge u hu t ht
        exact Set.mem_iUnion₂.mpr ⟨v, hvV, ht, hvp⟩
      refine (Vall.finite_toSet.biUnion fun v hvV => ?_).subset hcovU
      refine Set.Subsingleton.finite ?_
      intro t₁ ht₁ t₂ ht₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hno v hvV t₁ t₂ hlt (Set.Ioo_subset_Icc_self ht₁.1) (Set.Ioo_subset_Icc_self ht₂.1) ht₁.2 ht₂.2
      · exact hno v hvV t₂ t₁ hgt (Set.Ioo_subset_Icc_self ht₂.1) (Set.Ioo_subset_Icc_self ht₁.1) ht₂.2 ht₁.2
    exact (Set.Ioo_infinite (edgeMin_lt_edgeMax hu)) hsub_fin
  obtain ⟨v₀, hv₀V, t₁₀, t₂₀, htlt₀, ht₁₀, ht₂₀, hp₁₀, hp₂₀⟩ := hex_two
  obtain ⟨hv₀ne, hv₀L, _⟩ := (hVall_mem v₀).mp hv₀V
  obtain ⟨hnu, _⟩ := hsep u hu v₀ hv₀L hv₀ne t₁₀ t₂₀ htlt₀ ht₁₀ ht₂₀ hp₁₀ hp₂₀
  -- Step 4: Now for BOTH u and -u, characterize the nondegenerate overlap intervals and prove length equality!
  have hlen_formula : ∀ (w : E2) (hw : w ∈ edgeNormals S hS) (hnw : -w ∈ edgeNormals S hS),
      let α : E2 → ℝ := fun v => max (edgeMin w hw) (⟪rot90 w, v⟫ - edgeMax (-w) hnw)
      let β : E2 → ℝ := fun v => min (edgeMax w hw) (⟪rot90 w, v⟫ - edgeMin (-w) hnw)
      let F : Finset E2 := Vall.filter fun v =>
        hSupp S hS (-w) = ⟪w, v⟫ - hSupp S hS w ∧ α v < β v
      edgeMax w hw - edgeMin w hw = ∑ v ∈ F, (β v - α v) := by
    intro w hw hnw
    dsimp only
    set α : E2 → ℝ := fun v => max (edgeMin w hw) (⟪rot90 w, v⟫ - edgeMax (-w) hnw)
    set β : E2 → ℝ := fun v => min (edgeMax w hw) (⟪rot90 w, v⟫ - edgeMin (-w) hnw)
    set F : Finset E2 := Vall.filter fun v =>
      hSupp S hS (-w) = ⟪w, v⟫ - hSupp S hS w ∧ α v < β v
    have hw_norm := edgeNormals_norm hw
    -- Characterization when hSupp (-w) = ⟪w, v⟫ - hSupp w
    have hmem_Icc : ∀ (v : E2), hSupp S hS (-w) = ⟪w, v⟫ - hSupp S hS w →
        ∀ t ∈ Set.Icc (edgeMin w hw) (edgeMax w hw),
          (hSupp S hS w • w + t • rot90 w - v ∈ P ↔ t ∈ Set.Icc (α v) (β v)) := by
      intro v hsup t ht
      have hnw_inner : ⟪-w, hSupp S hS w • w + t • rot90 w - v⟫ = hSupp S hS (-w) := by
        rw [hsup, inner_neg_left, inner_sub_right, (inner_decomp_unit hw_norm _ t).1]
        ring
      have hrot_inner : ⟪rot90 (-w), hSupp S hS w • w + t • rot90 w - v⟫ = ⟪rot90 w, v⟫ - t := by
        rw [rot90_neg, inner_neg_left, inner_sub_right, (inner_decomp_unit hw_norm _ t).2]
        ring
      constructor
      · intro hmem
        obtain ⟨s, hsI, hseq⟩ := (mem_face_iff_coord hnw _).mp ⟨hmem, hnw_inner⟩
        have hs_val : s = ⟪rot90 w, v⟫ - t := by
          have := congrArg (fun z => ⟪rot90 (-w), z⟫) hseq
          rw [hrot_inner, (inner_decomp_unit (edgeNormals_norm hnw) _ s).2] at this
          exact this.symm
        rw [hs_val] at hsI
        exact ⟨max_le ht.1 (by linarith [hsI.2]), le_min ht.2 (by linarith [hsI.1])⟩
      · intro htI
        refine ((mem_face_iff_coord hnw _).mpr ⟨⟪rot90 w, v⟫ - t,
          ⟨by linarith [(le_min_iff.mp htI.2).2], by linarith [(max_le_iff.mp htI.1).2]⟩, ?_⟩).1
        conv_lhs => rw [decomp_orthonormal (edgeNormals_norm hnw) (hSupp S hS w • w + t • rot90 w - v)]
        rw [hnw_inner, hrot_inner]
    have hF_sub : ∀ v ∈ F, edgeMin w hw ≤ α v ∧ α v < β v ∧ β v ≤ edgeMax w hw := by
      intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      exact ⟨le_max_left _ _, hv'.2, min_le_left _ _⟩
    have hF_disj : ∀ v₁ ∈ F, ∀ v₂ ∈ F, v₁ ≠ v₂ →
        Disjoint (Set.Ioo (α v₁) (β v₁)) (Set.Ioo (α v₂) (β v₂)) := by
      intro v₁ hv₁ v₂ hv₂ hne
      rw [Set.disjoint_left]
      intro t ht₁ ht₂
      obtain ⟨hv₁V, hsup₁, _⟩ := Finset.mem_filter.mp hv₁
      obtain ⟨hv₂V, hsup₂, _⟩ := Finset.mem_filter.mp hv₂
      obtain ⟨_, hv₁L, _⟩ := (hVall_mem v₁).mp hv₁V
      obtain ⟨_, hv₂L, _⟩ := (hVall_mem v₂).mp hv₂V
      set x := hSupp S hS w • w + t • rot90 w
      have hcoord : ∀ (v : E2), hSupp S hS (-w) = ⟪w, v⟫ - hSupp S hS w →
          t ∈ Set.Ioo (α v) (β v) →
          x - v = hSupp S hS (-w) • (-w) + (⟪rot90 w, v⟫ - t) • rot90 (-w) ∧
          ⟪rot90 w, v⟫ - t ∈ Set.Ioo (edgeMin (-w) hnw) (edgeMax (-w) hnw) := by
        intro v hsup htI
        have h1 : ⟪-w, x - v⟫ = hSupp S hS (-w) := by
          rw [hsup, inner_neg_left, inner_sub_right, (inner_decomp_unit hw_norm _ t).1]; ring
        have h2 : ⟪rot90 (-w), x - v⟫ = ⟪rot90 w, v⟫ - t := by
          rw [rot90_neg, inner_neg_left, inner_sub_right, (inner_decomp_unit hw_norm _ t).2]; ring
        constructor
        · conv_lhs => rw [decomp_orthonormal (edgeNormals_norm hnw) (x - v)]
          rw [h1, h2]
        · constructor
          · have : t < ⟪rot90 w, v⟫ - edgeMin (-w) hnw := lt_of_lt_of_le htI.2 (min_le_right _ _)
            linarith
          · have : ⟪rot90 w, v⟫ - edgeMax (-w) hnw < t := lt_of_le_of_lt (le_max_right _ _) htI.1
            linarith
      obtain ⟨heq₁, hoo₁⟩ := hcoord v₁ hsup₁ ht₁
      obtain ⟨heq₂, hoo₂⟩ := hcoord v₂ hsup₂ ht₂
      obtain ⟨δ₁, hδ₁, hhb₁⟩ := relint_face_halfball_in_interior hint hnw hoo₁
      obtain ⟨δ₂, hδ₂, hhb₂⟩ := relint_face_halfball_in_interior hint hnw hoo₂
      let ε := min δ₁ δ₂ / 2
      have hε_pos : 0 < ε := by dsimp only [ε]; positivity
      have hε_lt1 : ε < δ₁ := by dsimp only [ε]; linarith [min_le_left δ₁ δ₂]
      have hε_lt2 : ε < δ₂ := by dsimp only [ε]; linarith [min_le_right δ₁ δ₂]
      have hmem_int : ∀ (v : E2) (δ : ℝ),
          (∀ y, ‖y - (x - v)‖ < δ → ⟪-w, y⟫ < hSupp S hS (-w) → y ∈ interior P) →
          hSupp S hS (-w) = ⟪w, v⟫ - hSupp S hS w → ε < δ →
          x + ε • w ∈ (fun z => v + z) '' interior P := by
        intro v δ hhb hsup hεlt
        refine ⟨(x - v) + ε • w, hhb ((x - v) + ε • w) ?_ ?_, by abel⟩
        · rw [add_sub_cancel_left, norm_smul, hw_norm, mul_one, Real.norm_eq_abs, abs_of_pos hε_pos]
          exact hεlt
        · rw [inner_add_right, inner_smul_right, inner_neg_left, inner_sub_right,
            (inner_decomp_unit hw_norm _ t).1, inner_neg_left, real_inner_self_eq_norm_sq,
            hw_norm, one_pow]
          linarith
      have hm1 := hmem_int v₁ δ₁ (by rwa [← heq₁] at hhb₁) hsup₁ hε_lt1
      have hm2 := hmem_int v₂ δ₂ (by rwa [← heq₂] at hhb₂) hsup₂ hε_lt2
      exact Set.disjoint_left.mp (hdisj v₁ hv₁L v₂ hv₂L hne) hm1 hm2
    -- Build finite exception set E for v ∈ Vall \ F (each hits Ioo in at most 1 point)
    let E : Set ℝ := ⋃ v ∈ Vall \ F,
      {t ∈ Set.Ioo (edgeMin w hw) (edgeMax w hw) | hSupp S hS w • w + t • rot90 w - v ∈ P}
    have hE_fin : E.Finite := by
      refine (Vall \ F).finite_toSet.biUnion fun v hv => ?_
      obtain ⟨hvV, hvnotF⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨hvne, hvL, _⟩ := (hVall_mem v).mp hvV
      refine Set.Subsingleton.finite ?_
      intro t₁ ht₁ t₂ ht₂
      by_contra hne
      have htwo : ∀ a b : ℝ, a < b → a ∈ Set.Ioo (edgeMin w hw) (edgeMax w hw) →
          b ∈ Set.Ioo (edgeMin w hw) (edgeMax w hw) →
          hSupp S hS w • w + a • rot90 w - v ∈ P →
          hSupp S hS w • w + b • rot90 w - v ∈ P → False := by
        intro a b hab ha hb hpa hpb
        obtain ⟨_, hsup⟩ := hsep w hw v hvL hvne a b hab
          (Set.Ioo_subset_Icc_self ha) (Set.Ioo_subset_Icc_self hb) hpa hpb
        have haI := (hmem_Icc v hsup a (Set.Ioo_subset_Icc_self ha)).mp hpa
        have hbI := (hmem_Icc v hsup b (Set.Ioo_subset_Icc_self hb)).mp hpb
        have hlt : α v < β v := lt_of_le_of_lt haI.1 (lt_of_lt_of_le hab hbI.2)
        exact hvnotF (Finset.mem_filter.mpr ⟨hvV, hsup, hlt⟩)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact htwo t₁ t₂ hlt ht₁.1 ht₂.1 ht₁.2 ht₂.2
      · exact htwo t₂ t₁ hgt ht₂.1 ht₁.1 ht₂.2 ht₁.2
    have hcov_F : Set.Ioo (edgeMin w hw) (edgeMax w hw) ⊆
        (⋃ v ∈ F, Set.Icc (α v) (β v)) ∪ E := by
      intro t ht
      obtain ⟨v, hvV, hvp⟩ := hcover_edge w hw t ht
      by_cases hvF : v ∈ F
      · left
        have hsup := (Finset.mem_filter.mp hvF).2.1
        exact Set.mem_iUnion₂.mpr ⟨v, hvF, (hmem_Icc v hsup t (Set.Ioo_subset_Icc_self ht)).mp hvp⟩
      · right
        exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hvV, hvF⟩, ht, hvp⟩
    exact le_antisymm
      (sub_le_interval_sum_of_cover F.card F rfl α β _ _ E hE_fin
        (edgeMin_lt_edgeMax hw).le hF_sub hF_disj hcov_F)
      (interval_sum_le_of_disjoint F.card F rfl α β _ _ (edgeMin_lt_edgeMax hw).le hF_sub hF_disj)
  -- Compare F_u and F_{-u} via v ↦ -v!
  have hlu := hlen_formula u hu hnu
  dsimp only at hlu
  have hlnu := hlen_formula (-u) hnu (by rwa [neg_neg])
  dsimp only at hlnu
  have hmin_nn : edgeMin (-(-u)) (by rwa [neg_neg]) = edgeMin u hu := by
    simp only [edgeMin, neg_neg]
  have hmax_nn : edgeMax (-(-u)) (by rwa [neg_neg]) = edgeMax u hu := by
    simp only [edgeMax, neg_neg]
  set αu : E2 → ℝ := fun v => max (edgeMin u hu) (⟪rot90 u, v⟫ - edgeMax (-u) hnu)
  set βu : E2 → ℝ := fun v => min (edgeMax u hu) (⟪rot90 u, v⟫ - edgeMin (-u) hnu)
  set Fu : Finset E2 := Vall.filter fun v =>
    hSupp S hS (-u) = ⟪u, v⟫ - hSupp S hS u ∧ αu v < βu v
  set αnu : E2 → ℝ := fun v => max (edgeMin (-u) hnu) (⟪rot90 (-u), v⟫ - edgeMax u hu)
  set βnu : E2 → ℝ := fun v => min (edgeMax (-u) hnu) (⟪rot90 (-u), v⟫ - edgeMin u hu)
  set Fnu : Finset E2 := Vall.filter fun v =>
    hSupp S hS u = ⟪-u, v⟫ - hSupp S hS (-u) ∧ αnu v < βnu v
  have hlu' : edgeMax u hu - edgeMin u hu = ∑ v ∈ Fu, (βu v - αu v) := hlu
  have hlnu' : edgeMax (-u) hnu - edgeMin (-u) hnu = ∑ v ∈ Fnu, (βnu v - αnu v) := by
    rw [hlnu]
    refine Finset.sum_congr ?_ fun v _ => ?_
    · ext v
      simp only [Fnu, Finset.mem_filter, neg_neg, αnu, βnu]
    · simp only [αnu, βnu, hmin_nn, hmax_nn]
  have hterm_eq : ∀ v : E2, βnu (-v) - αnu (-v) = βu v - αu v := by
    intro v
    have hc : ⟪rot90 (-u), -v⟫ = ⟪rot90 u, v⟫ := by
      rw [rot90_neg, inner_neg_left, inner_neg_right, neg_neg]
    simp only [αnu, βnu, αu, βu, hc]
    set c := ⟪rot90 u, v⟫
    set a₁ := edgeMin u hu
    set b₁ := edgeMax u hu
    set a₂ := edgeMin (-u) hnu
    set b₂ := edgeMax (-u) hnu
    -- Case split on min/max via linarith!
    rcases le_total b₂ (c - a₁) with h1 | h1 <;>
    rcases le_total a₂ (c - b₁) with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2, min_eq_left (by linarith : b₁ ≤ c - a₂),
        max_eq_right (by linarith : a₁ ≤ c - b₂)]; ring
    · rw [min_eq_left h1, max_eq_left h2, min_eq_right (by linarith : c - a₂ ≤ b₁),
        max_eq_right (by linarith : a₁ ≤ c - b₂)]; ring
    · rw [min_eq_right h1, max_eq_right h2, min_eq_left (by linarith : b₁ ≤ c - a₂),
        max_eq_left (by linarith : c - b₂ ≤ a₁)]; ring
    · rw [min_eq_right h1, max_eq_left h2, min_eq_right (by linarith : c - a₂ ≤ b₁),
        max_eq_left (by linarith : c - b₂ ≤ a₁)]; ring
  have hbij : ∑ v ∈ Fnu, (βnu v - αnu v) = ∑ v ∈ Fu, (βu v - αu v) := by
    refine Finset.sum_nbij (fun v => -v) ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨hvV, hsup, hlt⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvne, hvL, hvn⟩ := (hVall_mem v).mp hvV
      refine Finset.mem_filter.mpr ⟨(hVall_mem (-v)).mpr ⟨neg_ne_zero.mpr hvne, neg_mem hvL, by rwa [norm_neg]⟩, ?_, ?_⟩
      · rw [inner_neg_left] at hsup
        rw [inner_neg_right]; linarith
      · have := hterm_eq (-v); rw [neg_neg] at this; linarith
    · intro v₁ _ v₂ _ h; exact neg_injective h
    · intro v hv
      obtain ⟨hvV, hsup, hlt⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvne, hvL, hvn⟩ := (hVall_mem v).mp hvV
      refine ⟨-v, Finset.mem_filter.mpr ⟨(hVall_mem (-v)).mpr ⟨neg_ne_zero.mpr hvne, neg_mem hvL, by rwa [norm_neg]⟩, ?_, ?_⟩, neg_neg v⟩
      · rw [inner_neg_left, inner_neg_right, neg_neg]; linarith
      · have := hterm_eq v; linarith
    · intro v _
      have := hterm_eq (-v); rw [neg_neg] at this; exact this
  have hlen_eq : edgeMax (-u) hnu - edgeMin (-u) hnu = edgeMax u hu - edgeMin u hu := by
    rw [hlnu', hbij, ← hlu']
  -- Extract witness (v, x) from Fu nonempty (since sum > 0)
  have hFu_ne : Fu.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hlu'
    linarith [edgeMin_lt_edgeMax hu]
  obtain ⟨v, hvFu⟩ := hFu_ne
  obtain ⟨hvV, hsup, hlt⟩ := Finset.mem_filter.mp hvFu
  obtain ⟨hvne, hvL, _⟩ := (hVall_mem v).mp hvV
  let t := (αu v + βu v) / 2
  have ht_oo : t ∈ Set.Ioo (αu v) (βu v) := by dsimp only [t]; exact ⟨by linarith, by linarith⟩
  have ht_u : edgeMin u hu < t ∧ t < edgeMax u hu :=
    ⟨lt_of_le_of_lt (le_max_left _ _) ht_oo.1, lt_of_lt_of_le ht_oo.2 (min_le_left _ _)⟩
  have ht_nu : edgeMin (-u) hnu < ⟪rot90 u, v⟫ - t ∧ ⟪rot90 u, v⟫ - t < edgeMax (-u) hnu := by
    have h1 : ⟪rot90 u, v⟫ - edgeMax (-u) hnu < t := lt_of_le_of_lt (le_max_right _ _) ht_oo.1
    have h2 : t < ⟪rot90 u, v⟫ - edgeMin (-u) hnu := lt_of_lt_of_le ht_oo.2 (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  set x := hSupp S hS u • u + t • rot90 u
  have hxP : x ∈ P := ((mem_face_iff_coord hu x).mpr ⟨t, ⟨ht_u.1.le, ht_u.2.le⟩, rfl⟩).1
  have hxu : ⟪u, x⟫ = hSupp S hS u := (inner_decomp_unit (edgeNormals_norm hu) _ t).1
  have hxrot : ⟪rot90 u, x⟫ = t := (inner_decomp_unit (edgeNormals_norm hu) _ t).2
  have hxv_nu : ⟪-u, x - v⟫ = hSupp S hS (-u) := by
    rw [hsup, inner_neg_left, inner_sub_right, hxu]; ring
  have hxv_rot : ⟪rot90 (-u), x - v⟫ = ⟪rot90 u, v⟫ - t := by
    rw [rot90_neg, inner_neg_left, inner_sub_right, hxrot]; ring
  have hxvP : x - v ∈ P := by
    refine ((mem_face_iff_coord hnu (x - v)).mpr ⟨⟪rot90 u, v⟫ - t, ⟨ht_nu.1.le, ht_nu.2.le⟩, ?_⟩).1
    conv_lhs => rw [decomp_orthonormal (edgeNormals_norm hnu) (x - v)]
    rw [hxv_nu, hxv_rot]
  refine ⟨hnu, hlen_eq, v, hvL, hvne, x, hxP, hxu, ?_, ?_, hxvP, hxv_nu, ?_, ?_⟩
  · rw [hxrot]; exact ht_u.1
  · rw [hxrot]; exact ht_u.2
  · rw [hxv_rot]; exact ht_nu.1
  · rw [hxv_rot]; exact ht_nu.2

/-! ### Part 4: Equal opposite edges imply P = c + Z (zonogon representation) -/

private def isUpper (u : E2) : Prop := 0 < u 1 ∨ (u 1 = 0 ∧ 0 < u 0)

private lemma isUpper_or_neg {u : E2} (hu : ‖u‖ = 1) : isUpper u ∨ isUpper (-u) := by
  by_cases h1 : 0 < u 1
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : u 1 < 0
    · right; left; simp [PiLp.neg_apply]; linarith
    · have hu1 : u 1 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      have hsq : u 0 ^ 2 = 1 := by
        have := norm_sq_eq u; rw [hu, hu1] at this; nlinarith
      have hne : u 0 ≠ 0 := by intro h0; rw [h0] at hsq; norm_num at hsq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; right; simp [PiLp.neg_apply, hu1]; linarith
      · left; right; exact ⟨hu1, hgt⟩

private lemma not_isUpper_neg {u : E2} (hu : isUpper u) : ¬ isUpper (-u) := by
  intro hneg
  rcases hu with h1 | ⟨h1, h0⟩ <;> rcases hneg with hn1 | ⟨hn1, hn0⟩
  · simp [PiLp.neg_apply] at hn1; linarith
  · simp [PiLp.neg_apply] at hn1; linarith
  · simp [PiLp.neg_apply] at hn1; linarith
  · simp [PiLp.neg_apply] at hn0; linarith

private lemma cramer_e2 (a b c : E2) :
    cross b c • a + cross a b • c = cross a c • b := by
  apply e2_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross]; ring

private lemma cross_neg_left (u v : E2) : cross (-u) v = -cross u v := by
  simp [cross, PiLp.neg_apply]; ring

private lemma cross_neg_right (u v : E2) : cross u (-v) = -cross u v := by
  simp [cross, PiLp.neg_apply]; ring

private lemma cross_smul_left (c : ℝ) (u v : E2) : cross (c • u) v = c * cross u v := by
  simp [cross, PiLp.smul_apply]; ring

private lemma cross_smul_right (c : ℝ) (u v : E2) : cross u (c • v) = c * cross u v := by
  simp [cross, PiLp.smul_apply]; ring

private lemma cross_rot90_rot90 (u v : E2) : cross (rot90 u) (rot90 v) = cross u v := by
  simp [cross, rot90_zero, rot90_one]; ring

private lemma upper_cross_trans {u v w : E2}
    (hu : ‖u‖ = 1 ∧ isUpper u) (hv : ‖v‖ = 1 ∧ isUpper v) (hw : ‖w‖ = 1 ∧ isUpper w)
    (huv : 0 < cross u v) (hvw : 0 < cross v w) : 0 < cross u w := by
  have hv1_pos : 0 < v 1 := by
    rcases hv.2 with h | ⟨hv1, hv0⟩
    · exact h
    · have hu1_nn : 0 ≤ u 1 := by rcases hu.2 with h | ⟨h, _⟩ <;> linarith
      have hc : cross u v = -u 1 * v 0 := by simp [cross, hv1]
      nlinarith
  have hu1_nn : 0 ≤ u 1 := by rcases hu.2 with h | ⟨h, _⟩ <;> linarith
  have hw1_nn : 0 ≤ w 1 := by rcases hw.2 with h | ⟨h, _⟩ <;> linarith
  have hid : v 1 * cross u w = u 1 * cross v w + w 1 * cross u v := by
    simp only [cross]; ring
  have hsum_pos : 0 < u 1 * cross v w + w 1 * cross u v := by
    by_cases hu1 : 0 < u 1
    · have h1 : 0 < u 1 * cross v w := mul_pos hu1 hvw
      have h2 : 0 ≤ w 1 * cross u v := mul_nonneg hw1_nn huv.le
      linarith
    · have hu1z : u 1 = 0 := le_antisymm (not_lt.mp hu1) hu1_nn
      by_cases hw1 : 0 < w 1
      · have h1 : 0 ≤ u 1 * cross v w := mul_nonneg hu1_nn hvw.le
        have h2 : 0 < w 1 * cross u v := mul_pos hw1 huv
        linarith
      · have hw1z : w 1 = 0 := le_antisymm (not_lt.mp hw1) hw1_nn
        have hu0 : u 0 = 1 := by
          have hsq := norm_sq_eq u; rw [hu.1, hu1z] at hsq
          have hpos : 0 < u 0 := by rcases hu.2 with h | ⟨_, h⟩; linarith; exact h
          nlinarith
        have hw0 : w 0 = 1 := by
          have hsq := norm_sq_eq w; rw [hw.1, hw1z] at hsq
          have hpos : 0 < w 0 := by rcases hw.2 with h | ⟨_, h⟩; linarith; exact h
          nlinarith
        have huw : u = w := e2_ext (by linarith) (by linarith)
        rw [huw] at huv
        rw [cross_anticomm] at hvw
        linarith
  nlinarith

private lemma upper_trichotomy {u v : E2}
    (hu : ‖u‖ = 1 ∧ isUpper u) (hv : ‖v‖ = 1 ∧ isUpper v) (hne : u ≠ v) :
    0 < cross u v ∨ 0 < cross v u := by
  have hcne : cross u v ≠ 0 := by
    intro hc0
    rcases unit_eq_or_neg_of_cross_zero hu.1 hv.1 hc0 with h | h
    · exact hne h.symm
    · rw [h] at hv; exact not_isUpper_neg hu.2 hv.2
  rcases lt_or_gt_of_ne hcne with hlt | hgt
  · right; rw [cross_anticomm]; linarith
  · left; exact hgt

private lemma exists_min_upper : ∀ (n : ℕ) (F : Finset E2), F.card = n + 1 →
    (∀ u ∈ F, ‖u‖ = 1 ∧ isUpper u) →
    ∃ x ∈ F, ∀ y ∈ F, y ≠ x → 0 < cross x y := by
  intro n
  induction n with
  | zero =>
    intro F hF _
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hF
    refine ⟨x, by simp [hx], fun y hy hne => ?_⟩
    rw [hx, Finset.mem_singleton] at hy
    exact (hne hy).elim
  | succ k ih =>
    intro F hF hup
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    have hcard' : (F.erase a).card = k + 1 := by rw [Finset.card_erase_of_mem ha, hF]; omega
    obtain ⟨x, hx, hxmin⟩ := ih (F.erase a) hcard' (fun u hu => hup u (Finset.mem_erase.mp hu).2)
    have hxF : x ∈ F := (Finset.mem_erase.mp hx).2
    have hax : a ≠ x := (Finset.mem_erase.mp hx).1.symm
    rcases upper_trichotomy (hup a ha) (hup x hxF) hax with hax_lt | hxa_lt
    · refine ⟨a, ha, fun y hy hya => ?_⟩
      by_cases hyx : y = x
      · rwa [hyx]
      · exact upper_cross_trans (hup a ha) (hup x hxF) (hup y hy) hax_lt
          (hxmin y (Finset.mem_erase.mpr ⟨hya, hy⟩) hyx)
    · refine ⟨x, hxF, fun y hy hyx => ?_⟩
      by_cases hya : y = a
      · rwa [hya]
      · exact hxmin y (Finset.mem_erase.mpr ⟨hya, hy⟩) hyx

private lemma exists_sorted_upper : ∀ (n : ℕ) (F : Finset E2), F.card = n →
    (∀ u ∈ F, ‖u‖ = 1 ∧ isUpper u) →
    ∃ u : Fin n → E2,
      (∀ i, u i ∈ F) ∧ (∀ x ∈ F, ∃ i, u i = x) ∧
      (∀ i j : Fin n, i < j → 0 < cross (u i) (u j)) := by
  intro n
  induction n with
  | zero =>
    intro F hF _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun x hx => ?_, fun i => Fin.elim0 i⟩
    rw [Finset.card_eq_zero.mp hF] at hx
    exact (Finset.notMem_empty x hx).elim
  | succ k ih =>
    intro F hF hup
    obtain ⟨x₀, hx₀, hx₀min⟩ := exists_min_upper k F hF hup
    have hcard' : (F.erase x₀).card = k := by rw [Finset.card_erase_of_mem hx₀, hF]; omega
    obtain ⟨u', hu'mem, hu'surj, hu'ord⟩ := ih (F.erase x₀) hcard'
      (fun u hu => hup u (Finset.mem_erase.mp hu).2)
    refine ⟨Fin.cons x₀ u', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hx₀ (fun j => (Finset.mem_erase.mp (hu'mem j)).2) i
    · intro x hx
      by_cases hxx₀ : x = x₀
      · exact ⟨0, by simp [hxx₀]⟩
      · obtain ⟨j, hj⟩ := hu'surj x (Finset.mem_erase.mpr ⟨hxx₀, hx⟩)
        exact ⟨j.succ, by simp [hj]⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ hij).elim
        | succ j' =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hjmem := Finset.mem_erase.mp (hu'mem j')
          exact hx₀min (u' j') hjmem.2 hjmem.1
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact (Nat.not_lt_zero _ hij).elim
        | succ j' =>
          simp only [Fin.cons_succ]
          exact hu'ord i' j' (Fin.succ_lt_succ_iff.mp hij)

-- Standalone cyclic helpers for 2m normals!
private def cycVec {m : ℕ} (u : Fin m → E2) (k : Fin (2 * m)) : E2 :=
  if h : k.1 < m then u ⟨k.1, h⟩ else -(u ⟨k.1 - m, by omega⟩)

private def cycNext {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) : Fin (2 * m) :=
  if h : k.1 + 1 < 2 * m then ⟨k.1 + 1, h⟩ else ⟨0, by omega⟩

private def cycDist {m : ℕ} (k r : Fin (2 * m)) : ℕ :=
  if k.1 ≤ r.1 then r.1 - k.1 else r.1 + 2 * m - k.1

private lemma cycDist_lt {m : ℕ} (k r : Fin (2 * m)) : cycDist k r < 2 * m := by
  unfold cycDist; split_ifs <;> omega

private lemma cycNext_val {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    (cycNext hm k).1 = if k.1 + 1 < 2 * m then k.1 + 1 else 0 := by
  unfold cycNext; split_ifs <;> rfl

private lemma cycDist_next {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    cycDist k (cycNext hm k) = 1 := by
  unfold cycDist
  rw [cycNext_val]
  split_ifs <;> omega

private lemma cycDist_shift {m : ℕ} (hm : 0 < m) (k r : Fin (2 * m)) (hne : cycDist k r ≠ 0) :
    cycDist (cycNext hm k) r = cycDist k r - 1 := by
  unfold cycDist at hne ⊢
  rw [cycNext_val]
  split_ifs at hne ⊢ <;> omega

private lemma cycDist_step {m : ℕ} (hm : 0 < m) (r k : Fin (2 * m)) :
    cycDist r (cycNext hm k) = if cycDist r k + 1 < 2 * m then cycDist r k + 1 else 0 := by
  unfold cycDist
  rw [cycNext_val]
  split_ifs <;> omega

private lemma cycVec_low {m : ℕ} (u : Fin m → E2) (k : ℕ) (hk : k < m) :
    cycVec u ⟨k, by omega⟩ = u ⟨k, hk⟩ := by
  unfold cycVec; simp [hk]

private lemma cycVec_high {m : ℕ} (u : Fin m → E2) (k : ℕ) (hk : k < m) :
    cycVec u ⟨k + m, by omega⟩ = -(u ⟨k, hk⟩) := by
  unfold cycVec
  have hnot : ¬ (k + m < m) := by omega
  rw [dif_neg hnot]
  congr 1; apply congrArg u; exact Fin.ext (by dsimp only; omega)

private lemma cycVec_cross_pos {m : ℕ} (u : Fin m → E2)
    (huord : ∀ i j : Fin m, i < j → 0 < cross (u i) (u j))
    (k r : Fin (2 * m)) (h1 : 0 < cycDist k r) (h2 : cycDist k r < m) :
    0 < cross (cycVec u k) (cycVec u r) := by
  unfold cycDist at h1 h2
  unfold cycVec
  by_cases hle : k.1 ≤ r.1
  · rw [if_pos hle] at h1 h2
    by_cases hk : k.1 < m <;> by_cases hr : r.1 < m
    · rw [dif_pos hk, dif_pos hr]
      exact huord ⟨k.1, hk⟩ ⟨r.1, hr⟩ (by change k.1 < r.1; omega)
    · rw [dif_pos hk, dif_neg hr, cross_neg_right]
      have := huord ⟨r.1 - m, by omega⟩ ⟨k.1, hk⟩ (by change r.1 - m < k.1; omega)
      rw [cross_anticomm] at this; linarith
    · omega
    · rw [dif_neg hk, dif_neg hr, cross_neg_left, cross_neg_right, neg_neg]
      exact huord ⟨k.1 - m, by omega⟩ ⟨r.1 - m, by omega⟩ (by change k.1 - m < r.1 - m; omega)
  · rw [if_neg hle] at h1 h2
    have hk : ¬ (k.1 < m) := by omega
    have hr : r.1 < m := by omega
    rw [dif_neg hk, dif_pos hr, cross_neg_left]
    have := huord ⟨r.1, hr⟩ ⟨k.1 - m, by omega⟩ (by change r.1 < k.1 - m; omega)
    rw [cross_anticomm] at this; linarith

private lemma cycVec_eq_of_dist_zero {m : ℕ} (u : Fin m → E2) (k r : Fin (2 * m))
    (h0 : cycDist k r = 0) : cycVec u r = cycVec u k := by
  unfold cycDist at h0
  have hkr : r = k := Fin.ext (by split_ifs at h0 <;> omega)
  rw [hkr]

private lemma cycVec_neg_of_dist_m {m : ℕ} (u : Fin m → E2) (k r : Fin (2 * m))
    (hm : cycDist k r = m) : cycVec u r = -(cycVec u k) := by
  unfold cycDist at hm
  unfold cycVec
  by_cases hle : k.1 ≤ r.1
  · rw [if_pos hle] at hm
    have hk : k.1 < m := by omega
    have hr : ¬ (r.1 < m) := by omega
    rw [dif_pos hk, dif_neg hr]
    congr 1; apply congrArg u; exact Fin.ext (by dsimp only; omega)
  · rw [if_neg hle] at hm
    have hk : ¬ (k.1 < m) := by omega
    have hr : r.1 < m := by omega
    rw [dif_neg hk, dif_pos hr, neg_neg]
    apply congrArg u; exact Fin.ext (by dsimp only; omega)

private lemma cycVec_cross_neg {m : ℕ} (u : Fin m → E2)
    (huord : ∀ i j : Fin m, i < j → 0 < cross (u i) (u j))
    (k r : Fin (2 * m)) (hgt : m < cycDist k r) :
    cross (cycVec u k) (cycVec u r) < 0 := by
  have hrev1 : 0 < cycDist r k := by unfold cycDist at hgt ⊢; split_ifs at hgt ⊢ <;> omega
  have hrev2 : cycDist r k < m := by unfold cycDist at hgt ⊢; split_ifs at hgt ⊢ <;> omega
  have hpos := cycVec_cross_pos u huord r k hrev1 hrev2
  rw [cross_anticomm] at hpos
  linarith

private lemma adjacent_vertices_match {S : Finset E2} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set E2))).Nonempty)
    {m : ℕ} (hm : 2 ≤ m) (u : Fin m → E2)
    (huord : ∀ i j : Fin m, i < j → 0 < cross (u i) (u j))
    (hv_edge : ∀ k : Fin (2 * m), cycVec u k ∈ edgeNormals S hS)
    (hv_surj : ∀ w ∈ edgeNormals S hS, ∃ k : Fin (2 * m), cycVec u k = w)
    (k : Fin (2 * m)) :
    let hm0 : 0 < m := by omega
    let v := cycVec u
    hSupp S hS (v k) • v k + edgeMax (v k) (hv_edge k) • rot90 (v k) =
      hSupp S hS (v (cycNext hm0 k)) • v (cycNext hm0 k) +
      edgeMin (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k)) • rot90 (v (cycNext hm0 k)) := by
  intro hm0 v
  let P := convexHull ℝ (S : Set E2)
  have hv_norm : ∀ j : Fin (2 * m), ‖v j‖ = 1 := fun j => edgeNormals_norm (hv_edge j)
  have hcross_nxt : 0 < cross (v k) (v (cycNext hm0 k)) :=
    cycVec_cross_pos u huord k (cycNext hm0 k)
      (by rw [cycDist_next]; omega) (by rw [cycDist_next]; omega)
  let pPlus : E2 := hSupp S hS (v k) • v k + edgeMax (v k) (hv_edge k) • rot90 (v k)
  have hpP : pPlus ∈ P :=
    ((mem_face_iff_coord (hv_edge k) pPlus).mpr
      ⟨edgeMax (v k) (hv_edge k), ⟨(edgeMin_lt_edgeMax (hv_edge k)).le, le_rfl⟩, rfl⟩).1
  have hp_vk : ⟪v k, pPlus⟫ = hSupp S hS (v k) := (inner_decomp_unit (hv_norm k) _ _).1
  have hex_r : ∃ r : Fin (2 * m), 0 < cross (v k) (v r) ∧ ⟪v r, pPlus⟫ = hSupp S hS (v r) := by
    by_contra hno
    push Not at hno
    let Pos := (edgeNormals S hS).filter fun w => 0 < ⟪w, rot90 (v k)⟫
    have hstrict : ∀ w ∈ Pos, ⟪w, pPlus⟫ < hSupp S hS w := by
      intro w hw
      obtain ⟨hwE, hwpos⟩ := Finset.mem_filter.mp hw
      obtain ⟨r, rfl⟩ := hv_surj w hwE
      have hcr : 0 < cross (v k) (v r) := by
        rw [inner_rot90_right, cross_anticomm] at hwpos; linarith
      exact lt_of_le_of_ne (inner_le_hSupp hpP) (hno r hcr)
    have hex_ε : ∃ ε > 0, ∀ w ∈ Pos, ε * ⟪w, rot90 (v k)⟫ ≤ hSupp S hS w - ⟪w, pPlus⟫ := by
      by_cases hne : Pos.Nonempty
      · obtain ⟨w₀, hw₀, hw₀min⟩ := Finset.exists_min_image Pos
          (fun w => (hSupp S hS w - ⟪w, pPlus⟫) / ⟪w, rot90 (v k)⟫) hne
        have hpos0 : 0 < (hSupp S hS w₀ - ⟪w₀, pPlus⟫) / ⟪w₀, rot90 (v k)⟫ :=
          div_pos (sub_pos.mpr (hstrict w₀ hw₀)) (Finset.mem_filter.mp hw₀).2
        refine ⟨_, hpos0, fun w hw => ?_⟩
        exact (le_div_iff₀ (Finset.mem_filter.mp hw).2).mp (hw₀min w hw)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, one_pos, fun w hw => by rw [hne] at hw; exact (Finset.notMem_empty w hw).elim⟩
    obtain ⟨ε, hεpos, hε⟩ := hex_ε
    set y := pPlus + ε • rot90 (v k)
    have hyP : y ∈ P := by
      change y ∈ convexHull ℝ (S : Set E2)
      rw [polygon_eq_iInter_halfspaces hS hint]
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro w hw
      rw [inner_add_right, inner_smul_right]
      by_cases hpos : 0 < ⟪w, rot90 (v k)⟫
      · linarith [hε w (Finset.mem_filter.mpr ⟨hw, hpos⟩)]
      · have h1 : ε * ⟪w, rot90 (v k)⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hεpos.le (not_lt.mp hpos)
        linarith [inner_le_hSupp (hS := hS) (u := w) hpP]
    have hy_vk : ⟪v k, y⟫ = hSupp S hS (v k) := by
      rw [inner_add_right, inner_smul_right, hp_vk, inner_rot90_self, mul_zero, add_zero]
    obtain ⟨t, htI, hteq⟩ := (mem_face_iff_coord (hv_edge k) y).mp ⟨hyP, hy_vk⟩
    have ht_val : t = edgeMax (v k) (hv_edge k) + ε := by
      have h1 := congrArg (fun z => ⟪rot90 (v k), z⟫) hteq
      rw [(inner_decomp_unit (hv_norm k) _ t).2] at h1
      have h2 : ⟪rot90 (v k), y⟫ = edgeMax (v k) (hv_edge k) + ε := by
        simp only [y, pPlus]
        rw [inner_add_right, inner_smul_right, (inner_decomp_unit (hv_norm k) _ _).2,
          real_inner_self_eq_norm_sq, norm_rot90, hv_norm k, one_pow, mul_one]
      linarith
    linarith [htI.2]
  obtain ⟨r, hcr_pos, hr_eq⟩ := hex_r
  have hr_eq_nxt : r = cycNext hm0 k := by
    by_contra hne
    have hlt2m := cycDist_lt k r
    have hd_lt : 0 < cycDist k r ∧ cycDist k r < m := by
      by_contra hnot
      by_cases hd0 : cycDist k r = 0
      · have hEq : v r = v k := cycVec_eq_of_dist_zero u k r hd0
        rw [hEq, cross_self] at hcr_pos; linarith
      · by_cases hdm : cycDist k r = m
        · have hNeg : v r = -(v k) := cycVec_neg_of_dist_m u k r hdm
          rw [hNeg, cross_neg_right, cross_self, neg_zero] at hcr_pos; linarith
        · linarith [cycVec_cross_neg u huord k r (by omega)]
    have hd_ne1 : cycDist k r ≠ 1 := by
      intro hd1
      apply hne
      apply Fin.ext
      rw [cycNext_val]
      unfold cycDist at hd1
      split_ifs at hd1 ⊢ <;> omega
    have hcr_nxt_r : 0 < cross (v (cycNext hm0 k)) (v r) := by
      have hd' := cycDist_shift hm0 k r (by omega)
      exact cycVec_cross_pos u huord (cycNext hm0 k) r (by omega) (by omega)
    let α : ℝ := cross (v (cycNext hm0 k)) (v r) / cross (v k) (v r)
    let β : ℝ := cross (v k) (v (cycNext hm0 k)) / cross (v k) (v r)
    have hα_pos : 0 < α := div_pos hcr_nxt_r hcr_pos
    have hβ_pos : 0 < β := div_pos hcross_nxt hcr_pos
    have hcomb : v (cycNext hm0 k) = α • v k + β • v r := by
      have hcr := cramer_e2 (v k) (v (cycNext hm0 k)) (v r)
      have hinv : (cross (v k) (v r))⁻¹ • (cross (v (cycNext hm0 k)) (v r) • v k +
          cross (v k) (v (cycNext hm0 k)) • v r) = v (cycNext hm0 k) := by
        rw [hcr, smul_smul, inv_mul_cancel₀ hcr_pos.ne', one_smul]
      rw [← hinv, smul_add, smul_smul, smul_smul]
      simp only [α, β, div_eq_inv_mul]
    have hSup_nxt : hSupp S hS (v (cycNext hm0 k)) = α * hSupp S hS (v k) + β * hSupp S hS (v r) := by
      apply le_antisymm
      · rw [hSupp, Finset.sup'_le_iff]
        intro s hs
        rw [hcomb, inner_add_left, inner_smul_left, inner_smul_left]
        simp only [RCLike.conj_to_real]
        have h1 : ⟪v k, s⟫ ≤ hSupp S hS (v k) := Finset.le_sup' (f := fun s => ⟪v k, s⟫) hs
        have h2 : ⟪v r, s⟫ ≤ hSupp S hS (v r) := Finset.le_sup' (f := fun s => ⟪v r, s⟫) hs
        have hm1 := mul_le_mul_of_nonneg_left h1 hα_pos.le
        have hm2 := mul_le_mul_of_nonneg_left h2 hβ_pos.le
        linarith
      · have hle : ⟪v (cycNext hm0 k), pPlus⟫ ≤ hSupp S hS (v (cycNext hm0 k)) := inner_le_hSupp hpP
        have hlhs : ⟪v (cycNext hm0 k), pPlus⟫ = α * hSupp S hS (v k) + β * hSupp S hS (v r) := by
          rw [hcomb, inner_add_left, inner_smul_left, inner_smul_left]
          simp only [RCLike.conj_to_real]
          rw [hp_vk, hr_eq]
        linarith
    have huniq : ∀ y ∈ P, ⟪v (cycNext hm0 k), y⟫ = hSupp S hS (v (cycNext hm0 k)) → y = pPlus := by
      intro y hyP hynxt
      rw [hSup_nxt] at hynxt
      rw [hcomb, inner_add_left, inner_smul_left, inner_smul_left] at hynxt
      simp only [RCLike.conj_to_real] at hynxt
      have h1 : ⟪v k, y⟫ ≤ hSupp S hS (v k) := inner_le_hSupp hyP
      have h2 : ⟪v r, y⟫ ≤ hSupp S hS (v r) := inner_le_hSupp hyP
      have hyk : ⟪v k, y⟫ = hSupp S hS (v k) := by nlinarith
      have hyr : ⟪v r, y⟫ = hSupp S hS (v r) := by nlinarith
      have hdk : ⟪v k, y - pPlus⟫ = 0 := by rw [inner_sub_right, hyk, hp_vk, sub_self]
      have hdr : ⟪v r, y - pPlus⟫ = 0 := by rw [inner_sub_right, hyr, hr_eq, sub_self]
      have hrot_z : ⟪rot90 (v k), y - pPlus⟫ = 0 := by
        have hdec := decomp_orthonormal (hv_norm k) (y - pPlus)
        rw [hdk, zero_smul, zero_add] at hdec
        have h3 : ⟪v r, ⟪rot90 (v k), y - pPlus⟫ • rot90 (v k)⟫ = 0 := by rwa [← hdec]
        rw [inner_smul_right, inner_rot90_right, cross_anticomm] at h3
        rcases mul_eq_zero.mp h3 with h0 | h0
        · exact h0
        · linarith
      have hdiff0 : y - pPlus = 0 := by
        rw [decomp_orthonormal (hv_norm k) (y - pPlus), hdk, hrot_z, zero_smul, zero_smul, add_zero]
      exact sub_eq_zero.mp hdiff0
    let qMin : E2 := hSupp S hS (v (cycNext hm0 k)) • v (cycNext hm0 k) +
      edgeMin (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k)) • rot90 (v (cycNext hm0 k))
    let qMax : E2 := hSupp S hS (v (cycNext hm0 k)) • v (cycNext hm0 k) +
      edgeMax (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k)) • rot90 (v (cycNext hm0 k))
    have h1 : qMin = pPlus :=
      huniq qMin
        (((mem_face_iff_coord (hv_edge (cycNext hm0 k)) qMin).mpr
          ⟨edgeMin (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k)), ⟨le_rfl, (edgeMin_lt_edgeMax _).le⟩, rfl⟩).1)
        (inner_decomp_unit (hv_norm (cycNext hm0 k)) _ _).1
    have h2 : qMax = pPlus :=
      huniq qMax
        (((mem_face_iff_coord (hv_edge (cycNext hm0 k)) qMax).mpr
          ⟨edgeMax (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k)), ⟨(edgeMin_lt_edgeMax _).le, le_rfl⟩, rfl⟩).1)
        (inner_decomp_unit (hv_norm (cycNext hm0 k)) _ _).1
    have hcoord := congrArg (fun z => ⟪rot90 (v (cycNext hm0 k)), z⟫) (h1.trans h2.symm)
    rw [(inner_decomp_unit (hv_norm (cycNext hm0 k)) _ _).2,
      (inner_decomp_unit (hv_norm (cycNext hm0 k)) _ _).2] at hcoord
    linarith [edgeMin_lt_edgeMax (hv_edge (cycNext hm0 k))]
  rw [hr_eq_nxt] at hr_eq
  obtain ⟨t, htI, hteq⟩ := (mem_face_iff_coord (hv_edge (cycNext hm0 k)) pPlus).mp ⟨hpP, hr_eq⟩
  have ht_eq_min : t = edgeMin (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k)) := by
    refine le_antisymm ?_ htI.1
    by_contra hgt
    push Not at hgt
    let ε := t - edgeMin (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k))
    have hεpos : 0 < ε := by dsimp only [ε]; linarith
    let z := hSupp S hS (v (cycNext hm0 k)) • v (cycNext hm0 k) +
      edgeMin (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k)) • rot90 (v (cycNext hm0 k))
    have hzP : z ∈ P :=
      ((mem_face_iff_coord (hv_edge (cycNext hm0 k)) z).mpr
        ⟨edgeMin (v (cycNext hm0 k)) (hv_edge (cycNext hm0 k)), ⟨le_rfl, (edgeMin_lt_edgeMax _).le⟩, rfl⟩).1
    have hzeq : z = pPlus - ε • rot90 (v (cycNext hm0 k)) := by
      rw [hteq]; simp only [z, ε, sub_smul]; abel
    have hle := inner_le_hSupp (hS := hS) (u := v k) hzP
    rw [hzeq, inner_sub_right, inner_smul_right, hp_vk, inner_rot90_right] at hle
    have hpos : 0 < ε * cross (v k) (v (cycNext hm0 k)) := mul_pos hεpos hcross_nxt
    linarith
  change pPlus = _
  rw [hteq, ht_eq_min]

private lemma zonogon_sector_decomp {m : ℕ} (hm : 2 ≤ m) (u : Fin m → E2)
    (hu_norm : ∀ i, ‖u i‖ = 1) (hu_up : ∀ i, isUpper (u i))
    (huord : ∀ i j : Fin m, i < j → 0 < cross (u i) (u j))
    (len : Fin m → ℝ) (_hlen_pos : ∀ i, 0 < len i)
    {q : E2} (hq_norm : ‖q‖ = 1) :
    let hm0 : 0 < m := by omega
    let v := cycVec u
    let w : Fin m → E2 := fun i => (len i / 2) • rot90 (u i)
    ∃ (k : Fin (2 * m)) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧
      q = a • v k + b • v (cycNext hm0 k) ∧
      (∑ i : Fin m, |⟪q, w i⟫|) =
        a * (∑ i : Fin m, |⟪v k, w i⟫|) + b * (∑ i : Fin m, |⟪v (cycNext hm0 k), w i⟫|) := by
  intro hm0 v w
  have hcross_nxt : ∀ k : Fin (2 * m), 0 < cross (v k) (v (cycNext hm0 k)) := fun k =>
    cycVec_cross_pos u huord k (cycNext hm0 k)
      (by rw [cycDist_next]; omega) (by rw [cycDist_next]; omega)
  have hfind : ∃ k : Fin (2 * m), 0 ≤ cross (v k) q ∧ 0 ≤ cross q (v (cycNext hm0 k)) := by
    by_cases hmem : ∃ k : Fin (2 * m), v k = q
    · obtain ⟨k, hk⟩ := hmem
      exact ⟨k, by rw [hk, cross_self], by rw [← hk]; exact (hcross_nxt k).le⟩
    · push Not at hmem
      have hfind_upper : ∀ q' : E2, ‖q'‖ = 1 → isUpper q' → (∀ i : Fin m, u i ≠ q') →
          ∃ k : Fin (2 * m), 0 ≤ cross (v k) q' ∧ 0 ≤ cross q' (v (cycNext hm0 k)) := by
        intro q' hq'n hq'u hq'ne
        let Before := Finset.univ.filter fun i : Fin m => 0 < cross (u i) q'
        by_cases hBne : Before.Nonempty
        · obtain ⟨i₀, hi₀, hi₀max⟩ := Finset.exists_max_image Before Fin.val hBne
          have hcr1 : 0 < cross (u i₀) q' := (Finset.mem_filter.mp hi₀).2
          refine ⟨⟨i₀.1, by omega⟩, by rw [show v ⟨i₀.1, by omega⟩ = u i₀ from cycVec_low u i₀.1 i₀.2]; exact hcr1.le, ?_⟩
          have hnxt_eq : cycNext hm0 ⟨i₀.1, by omega⟩ = ⟨i₀.1 + 1, by omega⟩ := by
            apply Fin.ext; rw [cycNext_val]; dsimp only; split_ifs <;> omega
          rw [hnxt_eq]
          by_cases hlt : i₀.1 + 1 < m
          · rw [show v ⟨i₀.1 + 1, by omega⟩ = u ⟨i₀.1 + 1, hlt⟩ from cycVec_low u (i₀.1 + 1) hlt]
            rcases upper_trichotomy ⟨hq'n, hq'u⟩ ⟨hu_norm _, hu_up _⟩ (hq'ne _).symm with h | h
            · exact h.le
            · exfalso
              have hmemB : (⟨i₀.1 + 1, hlt⟩ : Fin m) ∈ Before := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              have := hi₀max _ hmemB
              change i₀.1 + 1 ≤ i₀.1 at this
              omega
          · have hi0_top : i₀.1 + 1 = m := by omega
            have hv_n : v ⟨i₀.1 + 1, by omega⟩ = -(u ⟨0, by omega⟩) := by
              have hidx : (⟨i₀.1 + 1, by omega⟩ : Fin (2 * m)) = ⟨0 + m, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hidx]; exact cycVec_high u 0 (by omega)
            rw [hv_n, cross_neg_right, cross_anticomm, neg_neg]
            by_cases hi00 : i₀ = ⟨0, by omega⟩
            · rw [← hi00]; exact hcr1.le
            · have h0lt : (⟨0, by omega⟩ : Fin m) < i₀ := by
                change 0 < i₀.1; exact Nat.pos_of_ne_zero fun hz => hi00 (Fin.ext hz)
              exact (upper_cross_trans ⟨hu_norm _, hu_up _⟩ ⟨hu_norm i₀, hu_up i₀⟩ ⟨hq'n, hq'u⟩
                (huord _ i₀ h0lt) hcr1).le
        · rw [Finset.not_nonempty_iff_eq_empty] at hBne
          have hcr_all : ∀ i : Fin m, 0 < cross q' (u i) := by
            intro i
            rcases upper_trichotomy ⟨hq'n, hq'u⟩ ⟨hu_norm i, hu_up i⟩ (hq'ne i).symm with h | h
            · exact h
            · exfalso
              have : i ∈ Before := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              rw [hBne] at this; exact Finset.notMem_empty i this
          refine ⟨⟨2 * m - 1, by omega⟩, ?_, ?_⟩
          · have hv_last : v ⟨2 * m - 1, by omega⟩ = -(u ⟨m - 1, by omega⟩) := by
              have hidx : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) = ⟨(m - 1) + m, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hidx]; exact cycVec_high u (m - 1) (by omega)
            rw [hv_last, cross_neg_left, cross_anticomm, neg_neg]
            exact (hcr_all ⟨m - 1, by omega⟩).le
          · have hnxt_last : cycNext hm0 ⟨2 * m - 1, by omega⟩ = ⟨0, by omega⟩ := by
              apply Fin.ext; rw [cycNext_val]; dsimp only; split_ifs <;> omega
            rw [hnxt_last, show v ⟨0, by omega⟩ = u ⟨0, by omega⟩ from cycVec_low u 0 (by omega)]
            exact (hcr_all ⟨0, by omega⟩).le
      rcases isUpper_or_neg hq_norm with hqu | hqnu
      · exact hfind_upper q hq_norm hqu (fun i heq => hmem ⟨i.1, by omega⟩ (by
          change cycVec u ⟨i.1, by omega⟩ = q; rw [cycVec_low u i.1 i.2]; exact heq))
      · obtain ⟨k, hk1, hk2⟩ := hfind_upper (-q) (by rw [norm_neg, hq_norm]) hqnu
          (fun i heq => hmem ⟨i.1 + m, by omega⟩ (by
            change cycVec u ⟨i.1 + m, by omega⟩ = q; rw [cycVec_high u i.1 i.2, heq, neg_neg]))
        let k' : Fin (2 * m) := if h : k.1 < m then ⟨k.1 + m, by omega⟩ else ⟨k.1 - m, by omega⟩
        have hk'_val : k'.1 = if k.1 < m then k.1 + m else k.1 - m := by
          dsimp only [k']; split_ifs <;> rfl
        have hvk' : v k' = -(v k) := by
          refine cycVec_neg_of_dist_m u k k' ?_
          unfold cycDist; rw [hk'_val]; split_ifs <;> omega
        have hvnxtk' : v (cycNext hm0 k') = -(v (cycNext hm0 k)) := by
          refine cycVec_neg_of_dist_m u (cycNext hm0 k) (cycNext hm0 k') ?_
          unfold cycDist; rw [cycNext_val, cycNext_val, hk'_val]; split_ifs <;> omega
        refine ⟨k', ?_, ?_⟩
        · rw [hvk', cross_neg_left]; rw [cross_neg_right] at hk1; linarith
        · rw [hvnxtk', cross_neg_right]; rw [cross_neg_left] at hk2; linarith
  obtain ⟨k, hcr1, hcr2⟩ := hfind
  have hden : 0 < cross (v k) (v (cycNext hm0 k)) := hcross_nxt k
  let a : ℝ := cross q (v (cycNext hm0 k)) / cross (v k) (v (cycNext hm0 k))
  let b : ℝ := cross (v k) q / cross (v k) (v (cycNext hm0 k))
  have ha : 0 ≤ a := div_nonneg hcr2 hden.le
  have hb : 0 ≤ b := div_nonneg hcr1 hden.le
  have hq_eq : q = a • v k + b • v (cycNext hm0 k) := by
    have hcr := cramer_e2 (v k) q (v (cycNext hm0 k))
    have hinv : (cross (v k) (v (cycNext hm0 k)))⁻¹ •
        (cross q (v (cycNext hm0 k)) • v k + cross (v k) q • v (cycNext hm0 k)) = q := by
      rw [hcr, smul_smul, inv_mul_cancel₀ hden.ne', one_smul]
    rw [← hinv, smul_add, smul_smul, smul_smul]
    simp only [a, b, div_eq_inv_mul]
  have hsame_sign : ∀ i : Fin m, 0 ≤ ⟪v k, w i⟫ * ⟪v (cycNext hm0 k), w i⟫ := by
    intro i
    have hwi : ∀ z : E2, ⟪z, w i⟫ = (len i / 2) * cross (u i) z := fun z => by
      dsimp only [w]
      rw [inner_smul_right, inner_rot90_right, cross_anticomm]
      ring
    rw [hwi (v k), hwi (v (cycNext hm0 k))]
    have hsq : 0 ≤ (len i / 2) * (len i / 2) := mul_self_nonneg _
    have hprod : 0 ≤ cross (u i) (v k) * cross (u i) (v (cycNext hm0 k)) := by
      let r : Fin (2 * m) := ⟨i.1, by omega⟩
      have hui : u i = v r := (cycVec_low u i.1 i.2).symm
      rw [hui]
      have hd2 := cycDist_step hm0 r k
      have hlt1 := cycDist_lt r k
      by_cases h0 : cycDist r k = 0
      · have hEq : v k = v r := cycVec_eq_of_dist_zero u r k h0
        rw [hEq, cross_self, zero_mul]
      · by_cases hm' : cycDist r k = m
        · have hNeg : v k = -(v r) := cycVec_neg_of_dist_m u r k hm'
          rw [hNeg, cross_neg_right, cross_self, neg_zero, zero_mul]
        · by_cases hm1 : cycDist r k = m - 1
          · have hd2m : cycDist r (cycNext hm0 k) = m := by rw [hd2]; split_ifs <;> omega
            have hNeg : v (cycNext hm0 k) = -(v r) := cycVec_neg_of_dist_m u r (cycNext hm0 k) hd2m
            rw [hNeg, cross_neg_right, cross_self, neg_zero, mul_zero]
          · by_cases h2m1 : cycDist r k = 2 * m - 1
            · have hd20 : cycDist r (cycNext hm0 k) = 0 := by rw [hd2]; split_ifs <;> omega
              have hEq : v (cycNext hm0 k) = v r := cycVec_eq_of_dist_zero u r (cycNext hm0 k) hd20
              rw [hEq, cross_self, mul_zero]
            · by_cases hlow : cycDist r k < m
              · have hd2_lt1 : 0 < cycDist r (cycNext hm0 k) := by rw [hd2]; split_ifs <;> omega
                have hd2_lt2 : cycDist r (cycNext hm0 k) < m := by rw [hd2]; split_ifs <;> omega
                exact mul_nonneg (cycVec_cross_pos u huord r k (by omega) hlow).le
                  (cycVec_cross_pos u huord r (cycNext hm0 k) hd2_lt1 hd2_lt2).le
              · have hd2_gt : m < cycDist r (cycNext hm0 k) := by rw [hd2]; split_ifs <;> omega
                exact mul_nonneg_of_nonpos_of_nonpos
                  (cycVec_cross_neg u huord r k (by omega)).le
                  (cycVec_cross_neg u huord r (cycNext hm0 k) hd2_gt).le
    have hmul : (len i / 2) * cross (u i) (v k) * ((len i / 2) * cross (u i) (v (cycNext hm0 k))) =
        ((len i / 2) * (len i / 2)) * (cross (u i) (v k) * cross (u i) (v (cycNext hm0 k))) := by ring
    rw [hmul]
    exact mul_nonneg hsq hprod
  refine ⟨k, a, b, ha, hb, hq_eq, ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hq_eq, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  have hprod_nn : 0 ≤ (a * ⟪v k, w i⟫) * (b * ⟪v (cycNext hm0 k), w i⟫) := by
    have : (a * ⟪v k, w i⟫) * (b * ⟪v (cycNext hm0 k), w i⟫) =
        (a * b) * (⟪v k, w i⟫ * ⟪v (cycNext hm0 k), w i⟫) := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg ha hb) (hsame_sign i)
  have habs_add : ∀ x y : ℝ, 0 ≤ x * y → |x + y| = |x| + |y| := by
    intro x y hxy
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg hx, abs_of_nonneg hy]
    · have h0 : x * y = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hx hy) hxy
      rcases mul_eq_zero.mp h0 with rfl | rfl <;> simp
    · have h0 : x * y = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg hx hy) hxy
      rcases mul_eq_zero.mp h0 with rfl | rfl <;> simp
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos hx, abs_of_nonpos hy]; ring
  rw [habs_add _ _ hprod_nn, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma zonogon_of_equal_opposite_edges {S : Finset E2} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set E2))).Nonempty)
    (hneg : ∀ u ∈ edgeNormals S hS, -u ∈ edgeNormals S hS)
    (hlen : ∀ u (hu : u ∈ edgeNormals S hS),
      edgeMax (-u) (hneg u hu) - edgeMin (-u) (hneg u hu) = edgeMax u hu - edgeMin u hu) :
    ∃ (m : ℕ) (c : E2) (u : Fin m → E2) (len : Fin m → ℝ),
      2 ≤ m ∧
      (∀ i, u i ∈ edgeNormals S hS) ∧
      (∀ i, isUpper (u i)) ∧
      (∀ i j : Fin m, i < j → 0 < cross (u i) (u j)) ∧
      (∀ i, 0 < len i) ∧
      (∀ i, hSupp S hS (u i) - hSupp S hS (-(u i)) = 2 * ⟪u i, c⟫) ∧
      (∀ x : E2, x ∈ convexHull ℝ (S : Set E2) ↔ 2 • c - x ∈ convexHull ℝ (S : Set E2)) ∧
      convexHull ℝ (S : Set E2) =
        {x : E2 | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧
          c + ∑ i : Fin m, t i • ((len i / 2) • rot90 (u i)) = x} := by
  classical
  let P := convexHull ℝ (S : Set E2)
  have hP_compact : IsCompact P := Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet
  obtain ⟨R, hR⟩ := hP_compact.isBounded.subset_closedBall (0 : E2)
  have hP_norm : ∀ y ∈ P, ‖y‖ ≤ R := fun y hy => by
    have := hR hy; simpa [Metric.mem_closedBall, dist_eq_norm] using this
  let Uplus : Finset E2 := (edgeNormals S hS).filter isUpper
  set m := Uplus.card
  obtain ⟨u, humem, husurj, huord⟩ := exists_sorted_upper m Uplus rfl
    (fun w hw => ⟨edgeNormals_norm (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩)
  have hu_edge : ∀ i : Fin m, u i ∈ edgeNormals S hS := fun i => (Finset.mem_filter.mp (humem i)).1
  have hu_up : ∀ i : Fin m, isUpper (u i) := fun i => (Finset.mem_filter.mp (humem i)).2
  have hu_norm : ∀ i : Fin m, ‖u i‖ = 1 := fun i => edgeNormals_norm (hu_edge i)
  have hall_edge : ∀ w ∈ edgeNormals S hS, ∃ i : Fin m, w = u i ∨ w = -(u i) := by
    intro w hw
    rcases isUpper_or_neg (edgeNormals_norm hw) with hup | hnup
    · obtain ⟨i, hi⟩ := husurj w (Finset.mem_filter.mpr ⟨hw, hup⟩)
      exact ⟨i, Or.inl hi.symm⟩
    · obtain ⟨i, hi⟩ := husurj (-w) (Finset.mem_filter.mpr ⟨hneg w hw, hnup⟩)
      exact ⟨i, Or.inr (by rw [hi, neg_neg])⟩
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hcases : m = 0 ∨ m = 1 := by omega
    obtain ⟨x₀, hx₀⟩ := hint
    have hx₀P : x₀ ∈ P := interior_subset hx₀
    rcases hcases with hm0 | hm1
    · have hUempty : edgeNormals S hS = ∅ := by
        ext w; simp only [Finset.notMem_empty, iff_false]
        intro hw
        obtain ⟨i, _⟩ := hall_edge w hw
        have := i.2; omega
      have hmem : x₀ + (R + ‖x₀‖ + 1) • mkE2 1 0 ∈ P := by
        change x₀ + (R + ‖x₀‖ + 1) • mkE2 1 0 ∈ convexHull ℝ (S : Set E2)
        rw [polygon_eq_iInter_halfspaces hS ⟨x₀, hx₀⟩, hUempty]; simp
      have hnorm := hP_norm _ hmem
      have h1 : ‖mkE2 1 0‖ = 1 := by
        have hsq : ‖mkE2 1 0‖ ^ 2 = 1 := by rw [norm_sq_eq, mkE2_zero, mkE2_one]; norm_num
        nlinarith [norm_nonneg (mkE2 1 0)]
      have h2 : R + 1 ≤ ‖x₀ + (R + ‖x₀‖ + 1) • mkE2 1 0‖ := by
        have htri := norm_sub_le (x₀ + (R + ‖x₀‖ + 1) • mkE2 1 0) x₀
        rw [add_sub_cancel_left, norm_smul, h1, mul_one, Real.norm_eq_abs,
          abs_of_pos (by linarith [norm_nonneg x₀, hP_norm x₀ hx₀P])] at htri
        linarith
      linarith
    · let i0 : Fin m := ⟨0, by omega⟩
      have hmem : x₀ + (R + ‖x₀‖ + 1) • rot90 (u i0) ∈ P := by
        change x₀ + (R + ‖x₀‖ + 1) • rot90 (u i0) ∈ convexHull ℝ (S : Set E2)
        rw [polygon_eq_iInter_halfspaces hS ⟨x₀, hx₀⟩]
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro w hw
        obtain ⟨j, hj⟩ := hall_edge w hw
        have hji : j = i0 := Fin.ext (by omega)
        rw [hji] at hj
        rcases hj with rfl | rfl
        · rw [inner_add_right, inner_smul_right, inner_rot90_self, mul_zero, add_zero]
          exact inner_le_hSupp hx₀P
        · rw [inner_add_right, inner_smul_right, inner_neg_left (u i0) (rot90 (u i0)),
            inner_rot90_self, neg_zero, mul_zero, add_zero]
          exact inner_le_hSupp hx₀P
      have hnorm := hP_norm _ hmem
      have h1 : ‖rot90 (u i0)‖ = 1 := by rw [norm_rot90, hu_norm i0]
      have h2 : R + 1 ≤ ‖x₀ + (R + ‖x₀‖ + 1) • rot90 (u i0)‖ := by
        have htri := norm_sub_le (x₀ + (R + ‖x₀‖ + 1) • rot90 (u i0)) x₀
        rw [add_sub_cancel_left, norm_smul, h1, mul_one, Real.norm_eq_abs,
          abs_of_pos (by linarith [norm_nonneg x₀, hP_norm x₀ hx₀P])] at htri
        linarith
      linarith
  have hm0 : 0 < m := by omega
  let v := cycVec u
  have hv_edge : ∀ k : Fin (2 * m), v k ∈ edgeNormals S hS := by
    intro k; unfold v cycVec; split_ifs with h
    · exact hu_edge ⟨k.1, h⟩
    · exact hneg _ (hu_edge ⟨k.1 - m, by omega⟩)
  have hv_norm : ∀ k : Fin (2 * m), ‖v k‖ = 1 := fun k => edgeNormals_norm (hv_edge k)
  have hv_surj : ∀ w ∈ edgeNormals S hS, ∃ k : Fin (2 * m), v k = w := by
    intro w hw
    obtain ⟨i, rfl | rfl⟩ := hall_edge w hw
    · exact ⟨⟨i.1, by omega⟩, cycVec_low u i.1 i.2⟩
    · exact ⟨⟨i.1 + m, by omega⟩, cycVec_high u i.1 i.2⟩
  let pMinus : Fin (2 * m) → E2 := fun k =>
    hSupp S hS (v k) • v k + edgeMin (v k) (hv_edge k) • rot90 (v k)
  let pPlus : Fin (2 * m) → E2 := fun k =>
    hSupp S hS (v k) • v k + edgeMax (v k) (hv_edge k) • rot90 (v k)
  have hpPlus_eq : ∀ k : Fin (2 * m), pPlus k = pMinus (cycNext hm0 k) :=
    fun k => adjacent_vertices_match hS hint hm_ge2 u huord hv_edge hv_surj k
  let len : Fin m → ℝ := fun i => edgeMax (u i) (hu_edge i) - edgeMin (u i) (hu_edge i)
  have hlen_pos : ∀ i : Fin m, 0 < len i := fun i => sub_pos.mpr (edgeMin_lt_edgeMax (hu_edge i))
  let w : Fin m → E2 := fun i => (len i / 2) • rot90 (u i)
  have hstep_low : ∀ (k : ℕ) (hk : k < m),
      pMinus ⟨k + 1, by omega⟩ = pMinus ⟨k, by omega⟩ + (2 : ℝ) • w ⟨k, hk⟩ := by
    intro k hk
    have hnxt : cycNext hm0 ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
      apply Fin.ext; rw [cycNext_val]; dsimp only; split_ifs <;> omega
    rw [← hnxt, ← hpPlus_eq ⟨k, by omega⟩]
    have hv_eq : v ⟨k, by omega⟩ = u ⟨k, hk⟩ := cycVec_low u k hk
    have hdiff : pPlus ⟨k, by omega⟩ - pMinus ⟨k, by omega⟩ =
        (edgeMax (v ⟨k, by omega⟩) (hv_edge ⟨k, by omega⟩) -
         edgeMin (v ⟨k, by omega⟩) (hv_edge ⟨k, by omega⟩)) • rot90 (v ⟨k, by omega⟩) := by
      simp only [pPlus, pMinus, sub_smul]; abel
    have hlen_k : edgeMax (v ⟨k, by omega⟩) (hv_edge ⟨k, by omega⟩) -
        edgeMin (v ⟨k, by omega⟩) (hv_edge ⟨k, by omega⟩) = len ⟨k, hk⟩ := by
      simp only [len, edgeMax, edgeMin, hv_eq]
    have h2w : (2 : ℝ) • w ⟨k, hk⟩ = len ⟨k, hk⟩ • rot90 (u ⟨k, hk⟩) := by
      simp only [w, smul_smul]; congr 1; ring
    rw [h2w, ← hv_eq, ← hlen_k, ← hdiff]
    abel
  have hstep_high : ∀ (k : ℕ) (hk : k + 1 < m),
      pMinus ⟨k + 1 + m, by omega⟩ = pMinus ⟨k + m, by omega⟩ - (2 : ℝ) • w ⟨k, by omega⟩ := by
    intro k hk
    have hnxt : cycNext hm0 ⟨k + m, by omega⟩ = ⟨k + 1 + m, by omega⟩ := by
      apply Fin.ext; rw [cycNext_val]; dsimp only; split_ifs <;> omega
    rw [← hnxt, ← hpPlus_eq ⟨k + m, by omega⟩]
    have hv_eq : v ⟨k + m, by omega⟩ = -(u ⟨k, by omega⟩) := cycVec_high u k (by omega)
    have hdiff : pPlus ⟨k + m, by omega⟩ - pMinus ⟨k + m, by omega⟩ =
        (edgeMax (v ⟨k + m, by omega⟩) (hv_edge ⟨k + m, by omega⟩) -
         edgeMin (v ⟨k + m, by omega⟩) (hv_edge ⟨k + m, by omega⟩)) • rot90 (v ⟨k + m, by omega⟩) := by
      simp only [pPlus, pMinus, sub_smul]; abel
    have hlen_k : edgeMax (v ⟨k + m, by omega⟩) (hv_edge ⟨k + m, by omega⟩) -
        edgeMin (v ⟨k + m, by omega⟩) (hv_edge ⟨k + m, by omega⟩) = len ⟨k, by omega⟩ := by
      have heq_len := hlen (u ⟨k, by omega⟩) (hu_edge ⟨k, by omega⟩)
      simp only [len, edgeMax, edgeMin, hv_eq] at heq_len ⊢
      exact heq_len
    have h2w : -((2 : ℝ) • w ⟨k, by omega⟩) = len ⟨k, by omega⟩ • rot90 (-(u ⟨k, by omega⟩)) := by
      simp only [w, rot90_neg, smul_neg, smul_smul]
      congr 1; congr 1; ring
    have hsub : pPlus ⟨k + m, by omega⟩ - pMinus ⟨k + m, by omega⟩ = -((2 : ℝ) • w ⟨k, by omega⟩) := by
      rw [hdiff, hlen_k, hv_eq, ← h2w]
    calc
      pPlus ⟨k + m, by omega⟩ = pMinus ⟨k + m, by omega⟩ + (pPlus ⟨k + m, by omega⟩ - pMinus ⟨k + m, by omega⟩) := by abel
      _ = pMinus ⟨k + m, by omega⟩ + -((2 : ℝ) • w ⟨k, by omega⟩) := by rw [hsub]
      _ = pMinus ⟨k + m, by omega⟩ - (2 : ℝ) • w ⟨k, by omega⟩ := by abel
  have hprefix_low : ∀ (k : ℕ) (hk : k ≤ m),
      pMinus ⟨k, by omega⟩ = pMinus ⟨0, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), (2 : ℝ) • w i := by
    intro k
    induction k with
    | zero =>
      intro _
      have hemp : (Finset.univ.filter (fun i : Fin m => i.1 < 0)) = ∅ := by ext i; simp
      rw [hemp, Finset.sum_empty, add_zero]
    | succ k ih =>
      intro hk
      rw [hstep_low k (by omega), ih (by omega), add_assoc]
      congr 1
      have hfilt : (Finset.univ.filter (fun i : Fin m => i.1 < k + 1)) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin m => i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨k, by omega⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m => i.1 < k) := by simp
      rw [hfilt, Finset.sum_insert hnotmem, add_comm]
  have hprefix_high : ∀ (k : ℕ) (hk : k < m),
      pMinus ⟨k + m, by omega⟩ = pMinus ⟨m, by omega⟩ -
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), (2 : ℝ) • w i := by
    intro k
    induction k with
    | zero =>
      intro _
      have hemp : (Finset.univ.filter (fun i : Fin m => i.1 < 0)) = ∅ := by ext i; simp
      have hz : (⟨0 + m, by omega⟩ : Fin (2 * m)) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hz, hemp, Finset.sum_empty, sub_zero]
    | succ k ih =>
      intro hk
      rw [hstep_high k hk, ih (by omega)]
      have hfilt : (Finset.univ.filter (fun i : Fin m => i.1 < k + 1)) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin m => i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨k, by omega⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m => i.1 < k) := by simp
      rw [hfilt, Finset.sum_insert hnotmem]
      abel
  let c : E2 := pMinus ⟨0, by omega⟩ + ∑ i : Fin m, w i
  have hpMinus_low_c : ∀ k : Fin m,
      pMinus ⟨k.1, by omega⟩ - c =
        ∑ i : Fin m, (if i.1 < k.1 then (1 : ℝ) else (-1 : ℝ)) • w i := by
    intro k
    rw [hprefix_low k.1 (le_of_lt k.2)]
    dsimp only [c]
    have hsplit : ∑ i : Fin m, w i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k.1), w i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < k.1), w i) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.1 < k.1) w).symm
    have hsplit2 : ∑ i : Fin m, (if i.1 < k.1 then (1 : ℝ) else (-1 : ℝ)) • w i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k.1), (1 : ℝ) • w i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < k.1), (-1 : ℝ) • w i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.1 < k.1)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_; rw [if_pos (Finset.mem_filter.mp hi).2]
      · refine Finset.sum_congr rfl fun i hi => ?_; rw [if_neg (Finset.mem_filter.mp hi).2]
    rw [hsplit2, hsplit, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum]
    simp only [one_smul, neg_one_smul, two_smul]
    abel
  have hpMinus_high_c : ∀ k : Fin m,
      pMinus ⟨k.1 + m, by omega⟩ - c = -(pMinus ⟨k.1, by omega⟩ - c) := by
    intro k
    rw [hprefix_high k.1 k.2, hprefix_low m le_rfl, hprefix_low k.1 (le_of_lt k.2)]
    have hall : (Finset.univ.filter (fun i : Fin m => i.1 < m)) = Finset.univ := by ext i; simp
    rw [hall]
    dsimp only [c]
    rw [← Finset.smul_sum, two_smul]
    abel
  let hZ : E2 → ℝ := fun q => ∑ i : Fin m, |⟪q, w i⟫|
  have hSupp_u_eq : ∀ k : Fin m, hSupp S hS (u k) = ⟪u k, c⟫ + hZ (u k) := by
    intro k
    have hv_eq : v ⟨k.1, by omega⟩ = u k := cycVec_low u k.1 k.2
    have h1 : ⟪u k, pMinus ⟨k.1, by omega⟩ - c⟫ = hSupp S hS (u k) - ⟪u k, c⟫ := by
      rw [inner_sub_right]
      have h2 : ⟪v ⟨k.1, by omega⟩, pMinus ⟨k.1, by omega⟩⟫ = hSupp S hS (v ⟨k.1, by omega⟩) :=
        (inner_decomp_unit (hv_norm ⟨k.1, by omega⟩) _ _).1
      rw [hv_eq] at h2; linarith
    have h2 : ⟪u k, pMinus ⟨k.1, by omega⟩ - c⟫ = hZ (u k) := by
      rw [hpMinus_low_c k, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right]
      have hiw : ⟪u k, w i⟫ = (len i / 2) * cross (u i) (u k) := by
        dsimp only [w]; rw [inner_smul_right, inner_rot90_right, cross_anticomm]; ring
      by_cases hik : i.1 < k.1
      · rw [if_pos hik, one_mul]
        have hpos : 0 ≤ ⟪u k, w i⟫ := by
          rw [hiw]; exact mul_nonneg (by linarith [hlen_pos i]) (huord i k hik).le
        exact (abs_of_nonneg hpos).symm
      · rw [if_neg hik]
        by_cases heq : i = k
        · rw [hiw, heq, cross_self, mul_zero]; simp
        · have hgt : k < i := lt_of_le_of_ne (not_lt.mp hik) (Ne.symm heq)
          have hneg' : ⟪u k, w i⟫ ≤ 0 := by
            have h1' : ⟪u k, w i⟫ = -((len i / 2) * cross (u k) (u i)) := by
              rw [hiw, cross_anticomm]; ring
            rw [h1']
            have := mul_nonneg (show 0 ≤ len i / 2 by linarith [hlen_pos i]) (huord k i hgt).le
            linarith
          rw [abs_of_nonpos hneg']; ring
    linarith
  have hSupp_neg_u_eq : ∀ k : Fin m, hSupp S hS (-(u k)) = ⟪-(u k), c⟫ + hZ (-(u k)) := by
    intro k
    have hv_eq : v ⟨k.1 + m, by omega⟩ = -(u k) := cycVec_high u k.1 k.2
    have h1 : ⟪-(u k), pMinus ⟨k.1 + m, by omega⟩ - c⟫ = hSupp S hS (-(u k)) - ⟪-(u k), c⟫ := by
      rw [inner_sub_right]
      have h2 : ⟪v ⟨k.1 + m, by omega⟩, pMinus ⟨k.1 + m, by omega⟩⟫ =
          hSupp S hS (v ⟨k.1 + m, by omega⟩) :=
        (inner_decomp_unit (hv_norm ⟨k.1 + m, by omega⟩) _ _).1
      rw [hv_eq] at h2; linarith
    have h2 : ⟪-(u k), pMinus ⟨k.1 + m, by omega⟩ - c⟫ = hZ (-(u k)) := by
      rw [hpMinus_high_c k, inner_neg_left, inner_neg_right, neg_neg]
      have hZneg : hZ (-(u k)) = hZ (u k) := by
        refine Finset.sum_congr rfl fun i _ => ?_; rw [inner_neg_left, abs_neg]
      rw [hZneg]
      have h3 := hSupp_u_eq k
      have h4 : ⟪u k, pMinus ⟨k.1, by omega⟩ - c⟫ = hSupp S hS (u k) - ⟪u k, c⟫ := by
        rw [inner_sub_right]
        have hv0 : v ⟨k.1, by omega⟩ = u k := cycVec_low u k.1 k.2
        have h5 : ⟪v ⟨k.1, by omega⟩, pMinus ⟨k.1, by omega⟩⟫ = hSupp S hS (v ⟨k.1, by omega⟩) :=
          (inner_decomp_unit (hv_norm ⟨k.1, by omega⟩) _ _).1
        rw [hv0] at h5; linarith
      linarith
    linarith
  have hSupp_v_eq : ∀ k : Fin (2 * m), hSupp S hS (v k) = ⟪v k, c⟫ + hZ (v k) := by
    intro k; unfold v cycVec; split_ifs with hk
    · exact hSupp_u_eq ⟨k.1, hk⟩
    · exact hSupp_neg_u_eq ⟨k.1 - m, by omega⟩
  let cZ : Set E2 := {x : E2 | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ c + ∑ i : Fin m, t i • w i = x}
  have hP_eq_cZ : P = cZ := by
    apply Set.Subset.antisymm
    · have hcZ_conv : Convex ℝ cZ := by
        rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hsum
        refine ⟨fun i => a * t₁ i + b * t₂ i, fun i => ?_, ?_⟩
        · calc
            |a * t₁ i + b * t₂ i| ≤ |a * t₁ i| + |b * t₂ i| := abs_add_le _ _
            _ = a * |t₁ i| + b * |t₂ i| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
            _ ≤ a * 1 + b * 1 := by gcongr; exact ht₁ i; exact ht₂ i
            _ = 1 := by linarith
        · have hcomb : ∑ i : Fin m, (a * t₁ i + b * t₂ i) • w i =
              a • (∑ i : Fin m, t₁ i • w i) + b • (∑ i : Fin m, t₂ i • w i) := by
            rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [add_smul, mul_smul, mul_smul]
          rw [hcomb]
          calc
            c + (a • ∑ i, t₁ i • w i + b • ∑ i, t₂ i • w i)
                = (a + b) • c + (a • ∑ i, t₁ i • w i + b • ∑ i, t₂ i • w i) := by rw [hsum, one_smul]
            _ = a • (c + ∑ i, t₁ i • w i) + b • (c + ∑ i, t₂ i • w i) := by
                simp only [add_smul, smul_add]; abel
      have hcZ_closed : IsClosed cZ := by
        let box : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
        have hbox_comp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
        let F : (Fin m → ℝ) → E2 := fun t => c + ∑ i : Fin m, t i • w i
        have hF_cont : Continuous F :=
          continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)
        have himg : F '' box = cZ := by
          ext x
          constructor
          · rintro ⟨t, ht, rfl⟩
            exact ⟨t, fun i => abs_le.mpr (ht i (Set.mem_univ i)), rfl⟩
          · rintro ⟨t, ht, rfl⟩
            exact ⟨t, fun i _ => abs_le.mp (ht i), rfl⟩
        rw [← himg]
        exact (hbox_comp.image hF_cont).isClosed
      intro x hxP
      by_contra hxnot
      obtain ⟨f, α, hfx, hfZ⟩ := geometric_hahn_banach_point_closed hcZ_conv hcZ_closed hxnot
      let q0 : E2 := -((InnerProductSpace.toDual ℝ E2).symm f)
      have hq0_eq : ∀ y : E2, ⟪q0, y⟫ = -f y := fun y => by simp [q0]
      have hq0_ne : q0 ≠ 0 := by
        intro h0
        have hc_mem : c ∈ cZ := ⟨0, fun _ => by norm_num, by simp⟩
        have h1 := hfZ c hc_mem
        have h2 : f x = 0 := by have := hq0_eq x; rw [h0, inner_zero_left] at this; linarith
        have h3 : f c = 0 := by have := hq0_eq c; rw [h0, inner_zero_left] at this; linarith
        linarith
      set q : E2 := ‖q0‖⁻¹ • q0
      have hq_norm : ‖q‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq0_ne)]
      have hq_gt : hZ q < ⟪q, x - c⟫ := by
        let t : Fin m → ℝ := fun i => if 0 ≤ ⟪q, w i⟫ then 1 else -1
        have htz : c + ∑ i, t i • w i ∈ cZ := ⟨t, fun i => by dsimp only [t]; split_ifs <;> norm_num, rfl⟩
        have hfz := hfZ _ htz
        have h1 : ⟪q, c + ∑ i, t i • w i⟫ < ⟪q, x⟫ := by
          rw [inner_smul_left, inner_smul_left]
          simp only [RCLike.conj_to_real]
          rw [hq0_eq, hq0_eq]
          exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr (norm_pos_iff.mpr hq0_ne))
        have h2 : ⟪q, ∑ i, t i • w i⟫ = hZ q := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_smul_right]; dsimp only [t]
          split_ifs with hnn
          · rw [one_mul, abs_of_nonneg hnn]
          · rw [abs_of_neg (not_le.mp hnn)]; ring
        rw [inner_add_right, h2] at h1
        rw [inner_sub_right]; linarith
      obtain ⟨k, a, b, ha, hb, hq_eq, hZ_lin⟩ :=
        zonogon_sector_decomp hm_ge2 u hu_norm hu_up huord len hlen_pos hq_norm
      have h1 : ⟪v k, x - c⟫ ≤ hZ (v k) := by
        rw [inner_sub_right]; linarith [inner_le_hSupp (hS := hS) (u := v k) hxP, hSupp_v_eq k]
      have h2 : ⟪v (cycNext hm0 k), x - c⟫ ≤ hZ (v (cycNext hm0 k)) := by
        rw [inner_sub_right]; linarith [inner_le_hSupp (hS := hS) (u := v (cycNext hm0 k)) hxP, hSupp_v_eq (cycNext hm0 k)]
      have hle_q : ⟪q, x - c⟫ ≤ hZ q := by
        have hZ_lin' : hZ q = a * hZ (v k) + b * hZ (v (cycNext hm0 k)) := hZ_lin
        rw [hZ_lin', hq_eq, inner_add_left, inner_smul_left, inner_smul_left]
        simp only [RCLike.conj_to_real]
        have hm1 := mul_le_mul_of_nonneg_left h1 ha
        have hm2 := mul_le_mul_of_nonneg_left h2 hb
        linarith
      linarith
    · rintro _ ⟨t, ht, rfl⟩
      change c + ∑ i : Fin m, t i • w i ∈ convexHull ℝ (S : Set E2)
      rw [polygon_eq_iInter_halfspaces hS hint]
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro q hq
      obtain ⟨k, rfl⟩ := hv_surj q hq
      rw [hSupp_v_eq k, inner_add_right]
      have hz : ⟪v k, ∑ i : Fin m, t i • w i⟫ ≤ hZ (v k) := by
        rw [inner_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [inner_smul_right]
        calc
          t i * ⟪v k, w i⟫ ≤ |t i * ⟪v k, w i⟫| := le_abs_self _
          _ = |t i| * |⟪v k, w i⟫| := abs_mul _ _
          _ ≤ 1 * |⟪v k, w i⟫| := mul_le_mul_of_nonneg_right (ht i) (abs_nonneg _)
          _ = |⟪v k, w i⟫| := one_mul _
      linarith
  refine ⟨m, c, u, len, hm_ge2, hu_edge, hu_up, huord, hlen_pos, ?_, ?_, hP_eq_cZ⟩
  · intro i
    have hZneg : hZ (-(u i)) = hZ (u i) := by
      refine Finset.sum_congr rfl fun j _ => ?_; rw [inner_neg_left, abs_neg]
    have h1 := hSupp_u_eq i
    have h2 := hSupp_neg_u_eq i
    rw [inner_neg_left, hZneg] at h2
    linarith
  · intro x
    change x ∈ P ↔ 2 • c - x ∈ P
    rw [hP_eq_cZ]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun i => -t i, fun i => by rw [abs_neg]; exact ht i, ?_⟩
      simp only [neg_smul, Finset.sum_neg_distrib, two_smul]
      abel
    · rintro ⟨t, ht, heq⟩
      refine ⟨fun i => -t i, fun i => by rw [abs_neg]; exact ht i, ?_⟩
      have hx : x = 2 • c - (c + ∑ i : Fin m, t i • w i) := by rw [heq]; abel
      rw [hx]
      simp only [neg_smul, Finset.sum_neg_distrib, two_smul]
      abel

/-! ### Part 5: Minkowski mod-2L parity bound (m ≤ 3) and classification into hexagon -/

private lemma half_mem_lattice_of_even (b : Basis (Fin 2) ℝ E2) {v : E2} (hv : v ∈ lattice b)
    (heven : ∀ j : Fin 2, ((Int.floor (b.repr v j) : ℤ) : ZMod 2) = 0) :
    (1 / 2 : ℝ) • v ∈ lattice b := by
  have hcoord : ∀ j : Fin 2, ∃ r : ℤ, b.repr v j = (2 * r : ℝ) := by
    intro j
    obtain ⟨k, hk⟩ := lattice_repr_int b hv j
    have hfl : Int.floor (b.repr v j) = k := by rw [hk, Int.floor_intCast]
    have hz : (k : ZMod 2) = 0 := by rw [← hfl]; exact heven j
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp hz
    refine ⟨r, ?_⟩
    rw [hk, hr]
    push_cast
    ring
  choose r hr using hcoord
  have hv_sum : v = ∑ j : Fin 2, b.repr v j • b j := (b.sum_repr v).symm
  have hhalf : (1 / 2 : ℝ) • v = ∑ j : Fin 2, (r j : ℤ) • b j := by
    rw [hv_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hr j, smul_smul]
    have h1 : (1 / 2 : ℝ) * (2 * (r j : ℝ)) = (r j : ℝ) := by ring
    rw [h1]
    exact (Int.cast_smul_eq_zsmul ℝ (r j) (b j))
  rw [hhalf]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (r j) (Submodule.subset_span (Set.mem_range_self j))

private lemma linearEquiv_of_cross_ne_zero {e₀ e₁ : E2} (hc : cross e₀ e₁ ≠ 0) :
    ∃ L : (Fin 2 → ℝ) ≃ₗ[ℝ] E2, ∀ t : Fin 2 → ℝ, L t = t 0 • e₀ + t 1 • e₁ := by
  let D := cross e₀ e₁
  have hD : D ≠ 0 := hc
  let toF : (Fin 2 → ℝ) → E2 := fun t => t 0 • e₀ + t 1 • e₁
  let invF : E2 → (Fin 2 → ℝ) := fun x =>
    ![(x 0 * e₁ 1 - x 1 * e₁ 0) / D, (e₀ 0 * x 1 - e₀ 1 * x 0) / D]
  refine ⟨{
    toFun := toF
    invFun := invF
    map_add' := fun s t => by
      simp only [toF, Pi.add_apply, add_smul]; abel
    map_smul' := fun a t => by
      simp only [toF, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
    left_inv := fun t => by
      ext i
      fin_cases i
      · change (toF t 0 * e₁ 1 - toF t 1 * e₁ 0) / D = t 0
        simp only [toF, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_eq_iff hD]
        dsimp only [D, cross]; ring
      · change (e₀ 0 * toF t 1 - e₀ 1 * toF t 0) / D = t 1
        simp only [toF, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_eq_iff hD]
        dsimp only [D, cross]; ring
    right_inv := fun x => by
      apply e2_ext
      · change (x 0 * e₁ 1 - x 1 * e₁ 0) / D * e₀ 0 + (e₀ 0 * x 1 - e₀ 1 * x 0) / D * e₁ 0 = x 0
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
        dsimp only [D, cross]; ring
      · change (x 0 * e₁ 1 - x 1 * e₁ 0) / D * e₀ 1 + (e₀ 0 * x 1 - e₀ 1 * x 0) / D * e₁ 1 = x 1
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
        dsimp only [D, cross]; ring
  }, fun _ => rfl⟩

private lemma two_d_parallelohedron_is_hexagon :
    OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1.H1 := by
  intro P hP hnot
  obtain ⟨⟨S, hPS⟩, hint_ne, b, hcov, hdisj⟩ := hP
  subst hPS
  let P := convexHull ℝ (S : Set E2)
  have hS : S.Nonempty := by
    obtain ⟨p, hp⟩ := hint_ne
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hpP : p ∈ convexHull ℝ (S : Set E2) := interior_subset hp
    rw [hemp, Finset.coe_empty, convexHull_empty] at hpP
    exact hpP
  have hopp := fun (u : E2) (hu : u ∈ edgeNormals S hS) =>
    parallelohedron_opposite_edge hS hint_ne b hcov hdisj hu
  have hneg : ∀ u ∈ edgeNormals S hS, -u ∈ edgeNormals S hS := fun u hu => (hopp u hu).1
  have hlen : ∀ u (hu : u ∈ edgeNormals S hS),
      edgeMax (-u) (hneg u hu) - edgeMin (-u) (hneg u hu) = edgeMax u hu - edgeMin u hu :=
    fun u hu => (hopp u hu).2.1
  obtain ⟨m, c, u, len, hm_ge2, hu_edge, hu_up, huord, hlen_pos, hsup_diff, hsymm, hP_eq_cZ⟩ :=
    zonogon_of_equal_opposite_edges hS hint_ne hneg hlen
  -- Center c lies in interior P
  have hc_int : c ∈ interior P := by
    rw [interior_polygon_eq hS hint_ne]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro q hq
    obtain ⟨p, hp⟩ := hint_ne
    have hp1 := inner_lt_hSupp_of_mem_interior hS hp (edgeNormals_ne_zero hq)
    have hp2 := inner_lt_hSupp_of_mem_interior hS hp (neg_ne_zero.mpr (edgeNormals_ne_zero hq))
    rw [inner_neg_left] at hp2
    have hqc : hSupp S hS q - hSupp S hS (-q) = 2 * ⟪q, c⟫ := by
      have hle1 : hSupp S hS q - 2 * ⟪q, c⟫ ≤ hSupp S hS (-q) := by
        obtain ⟨s, hs, hseq⟩ := exists_mem_S_inner_eq_hSupp S hS q
        have hsP : s ∈ P := subset_convexHull ℝ (S : Set E2) (Finset.mem_coe.mpr hs)
        have hsym : 2 • c - s ∈ P := (hsymm s).mp hsP
        have h1 := inner_le_hSupp (hS := hS) (u := -q) hsym
        rw [inner_neg_left, inner_sub_right, two_smul, inner_add_right, hseq] at h1
        linarith
      have hle2 : hSupp S hS (-q) + 2 * ⟪q, c⟫ ≤ hSupp S hS q := by
        obtain ⟨s, hs, hseq⟩ := exists_mem_S_inner_eq_hSupp S hS (-q)
        have hsP : s ∈ P := subset_convexHull ℝ (S : Set E2) (Finset.mem_coe.mpr hs)
        have hsym : 2 • c - s ∈ P := (hsymm s).mp hsP
        have h1 := inner_le_hSupp (hS := hS) (u := q) hsym
        rw [inner_sub_right, two_smul, inner_add_right] at h1
        rw [inner_neg_left] at hseq
        linarith
      linarith
    linarith
  -- For each i : Fin m, extract lattice neighbor v_vec i ≠ 0 with c + (1/2)•v_vec i ∈ relint(face P (u i))!
  have hmid : ∀ i : Fin m, ∃ v ∈ lattice b, v ≠ 0 ∧
      ∃ t ∈ Set.Ioo (edgeMin (u i) (hu_edge i)) (edgeMax (u i) (hu_edge i)),
        c + (1 / 2 : ℝ) • v = hSupp S hS (u i) • u i + t • rot90 (u i) := by
    intro i
    obtain ⟨hnu, _, v, hvL, hvne, x, hxP, hxu, hxt1, hxt2, hxvP, hxv_nu, hxv_t1, hxv_t2⟩ :=
      hopp (u i) (hu_edge i)
    have hui_norm := edgeNormals_norm (hu_edge i)
    -- Relate edgeMin/edgeMax of -u i to edgeMin/edgeMax of u i via central symmetry hsymm!
    have hmin_rel : edgeMin (u i) (hu_edge i) = 2 * ⟪rot90 (u i), c⟫ + edgeMin (-(u i)) hnu := by
      apply le_antisymm
      · let z₀ := hSupp S hS (-(u i)) • (-(u i)) + edgeMin (-(u i)) hnu • rot90 (-(u i))
        have hz₀P : z₀ ∈ P := ((mem_face_iff_coord hnu z₀).mpr
          ⟨edgeMin (-(u i)) hnu, ⟨le_rfl, (edgeMin_lt_edgeMax hnu).le⟩, rfl⟩).1
        have hyP : 2 • c - z₀ ∈ P := (hsymm z₀).mp hz₀P
        have hyu : ⟪u i, 2 • c - z₀⟫ = hSupp S hS (u i) := by
          rw [inner_sub_right, two_smul, inner_add_right]
          have hz_nu : ⟪-(u i), z₀⟫ = hSupp S hS (-(u i)) :=
            (inner_decomp_unit (edgeNormals_norm hnu) _ _).1
          rw [inner_neg_left] at hz_nu
          linarith [hsup_diff i]
        obtain ⟨t, htI, hteq⟩ := (mem_face_iff_coord (hu_edge i) (2 • c - z₀)).mp ⟨hyP, hyu⟩
        have ht_val : t = 2 * ⟪rot90 (u i), c⟫ + edgeMin (-(u i)) hnu := by
          have h1 := congrArg (fun q => ⟪rot90 (u i), q⟫) hteq
          rw [(inner_decomp_unit hui_norm _ t).2, inner_sub_right, two_smul, inner_add_right] at h1
          have hz_rot : ⟪rot90 (-(u i)), z₀⟫ = edgeMin (-(u i)) hnu :=
            (inner_decomp_unit (edgeNormals_norm hnu) _ _).2
          rw [rot90_neg, inner_neg_left] at hz_rot
          linarith
        linarith [htI.1]
      · let q₀ := hSupp S hS (u i) • u i + edgeMin (u i) (hu_edge i) • rot90 (u i)
        have hq₀P : q₀ ∈ P := ((mem_face_iff_coord (hu_edge i) q₀).mpr
          ⟨edgeMin (u i) (hu_edge i), ⟨le_rfl, (edgeMin_lt_edgeMax (hu_edge i)).le⟩, rfl⟩).1
        have hzP : 2 • c - q₀ ∈ P := (hsymm q₀).mp hq₀P
        have hznu : ⟪-(u i), 2 • c - q₀⟫ = hSupp S hS (-(u i)) := by
          rw [inner_neg_left, inner_sub_right, two_smul, inner_add_right, (inner_decomp_unit hui_norm _ _).1]
          linarith [hsup_diff i]
        obtain ⟨t, htI, hteq⟩ := (mem_face_iff_coord hnu (2 • c - q₀)).mp ⟨hzP, hznu⟩
        have ht_val : t = edgeMin (u i) (hu_edge i) - 2 * ⟪rot90 (u i), c⟫ := by
          have h1 := congrArg (fun q => ⟪rot90 (-(u i)), q⟫) hteq
          rw [(inner_decomp_unit (edgeNormals_norm hnu) _ t).2, rot90_neg, inner_neg_left,
            inner_sub_right, two_smul, inner_add_right, (inner_decomp_unit hui_norm _ _).2] at h1
          linarith
        linarith [htI.1]
    have hmax_rel : edgeMax (u i) (hu_edge i) = 2 * ⟪rot90 (u i), c⟫ + edgeMax (-(u i)) hnu := by
      have hle := hlen (u i) (hu_edge i)
      linarith
    let y := 2 • c - (x - v)
    let mid := c + (1 / 2 : ℝ) • v
    have hmid_eq : mid = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
      simp only [mid, y]
      have h2c : (1 / 2 : ℝ) • (2 • c) = c := by rw [two_smul, smul_add, ← add_smul]; norm_num
      calc
        c + (1 / 2 : ℝ) • v = (1 / 2 : ℝ) • (2 • c) + (1 / 2 : ℝ) • v := by rw [h2c]
        _ = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (2 • c - (x - v)) := by module
    have hmid_u : ⟪u i, mid⟫ = hSupp S hS (u i) := by
      rw [hmid_eq, inner_add_right, inner_smul_right, inner_smul_right, hxu]
      have hyu : ⟪u i, y⟫ = hSupp S hS (u i) := by
        simp only [y]
        rw [inner_sub_right, two_smul, inner_add_right]
        rw [inner_neg_left] at hxv_nu
        linarith [hsup_diff i]
      rw [hyu]; ring
    let tm := ⟪rot90 (u i), mid⟫
    have htm_oo : tm ∈ Set.Ioo (edgeMin (u i) (hu_edge i)) (edgeMax (u i) (hu_edge i)) := by
      have hyrot : ⟪rot90 (u i), y⟫ = 2 * ⟪rot90 (u i), c⟫ + ⟪rot90 (-(u i)), x - v⟫ := by
        simp only [y]; rw [inner_sub_right, two_smul, inner_add_right, rot90_neg, inner_neg_left]; ring
      have htm_eq : tm = (1 / 2 : ℝ) * ⟪rot90 (u i), x⟫ + (1 / 2 : ℝ) * ⟪rot90 (u i), y⟫ := by
        simp only [tm, hmid_eq, inner_add_right, inner_smul_right]
      constructor <;> linarith
    refine ⟨v, hvL, hvne, tm, htm_oo, ?_⟩
    conv_lhs => rw [decomp_orthonormal hui_norm (c + (1 / 2 : ℝ) • v)]
    rw [hmid_u]
  choose v_vec hvL hvne t_vec ht_oo hmid_eq using hmid
  -- Parity map par : Fin m → (Fin 2 → ZMod 2)
  let par : Fin m → (Fin 2 → ZMod 2) := fun i j => ((Int.floor (b.repr (v_vec i) j) : ℤ) : ZMod 2)
  have hpar_ne_zero : ∀ i : Fin m, par i ≠ 0 := by
    intro i hpar0
    have heven : ∀ j : Fin 2, ((Int.floor (b.repr (v_vec i) j) : ℤ) : ZMod 2) = 0 := fun j =>
      congrFun hpar0 j
    let w := (1 / 2 : ℝ) • v_vec i
    have hwL : w ∈ lattice b := half_mem_lattice_of_even b (hvL i) heven
    have hwne : w ≠ 0 := smul_ne_zero (by norm_num) (hvne i)
    have hcw_P : c + w ∈ P := by
      rw [show c + w = hSupp S hS (u i) • u i + t_vec i • rot90 (u i) from hmid_eq i]
      exact ((mem_face_iff_coord (hu_edge i) _).mpr ⟨t_vec i, Set.Ioo_subset_Icc_self (ht_oo i), rfl⟩).1
    have hcw_cl : c + w ∈ closure (interior P) := by
      rw [closure_interior_polygon_eq hS hint_ne]; exact hcw_P
    have hopen_w : IsOpen ((fun x => w + x) '' interior P) :=
      (isOpenMap_add_left w) _ isOpen_interior
    have hcw_in : c + w ∈ (fun x => w + x) '' interior P := ⟨c, hc_int, add_comm w c⟩
    obtain ⟨z, hz_w, hz_int⟩ := mem_closure_iff.mp hcw_cl _ hopen_w hcw_in
    have hz_0 : z ∈ (fun x => (0 : E2) + x) '' interior P := ⟨z, hz_int, zero_add z⟩
    exact Set.disjoint_left.mp (hdisj 0 (zero_mem _) w hwL hwne.symm) hz_0 hz_w
  have hpar_inj : Function.Injective par := by
    intro i j hij
    by_contra hne
    have hsubL : v_vec i - v_vec j ∈ lattice b := sub_mem (hvL i) (hvL j)
    have heven : ∀ l : Fin 2, ((Int.floor (b.repr (v_vec i - v_vec j) l) : ℤ) : ZMod 2) = 0 := by
      intro l
      obtain ⟨ki, hki⟩ := lattice_repr_int b (hvL i) l
      obtain ⟨kj, hkj⟩ := lattice_repr_int b (hvL j) l
      have hfl_i : Int.floor (b.repr (v_vec i) l) = ki := by rw [hki, Int.floor_intCast]
      have hfl_j : Int.floor (b.repr (v_vec j) l) = kj := by rw [hkj, Int.floor_intCast]
      have hsub_r : b.repr (v_vec i - v_vec j) l = ((ki - kj : ℤ) : ℝ) := by
        rw [map_sub, Finsupp.sub_apply, hki, hkj, Int.cast_sub]
      have hfl_s : Int.floor (b.repr (v_vec i - v_vec j) l) = ki - kj := by
        rw [hsub_r, Int.floor_intCast]
      rw [hfl_s, Int.cast_sub]
      have heq_l : (ki : ZMod 2) = (kj : ZMod 2) := by
        rw [← hfl_i, ← hfl_j]; exact congrFun hij l
      exact sub_eq_zero.mpr heq_l
    let w := (1 / 2 : ℝ) • (v_vec i - v_vec j)
    have hwL : w ∈ lattice b := half_mem_lattice_of_even b hsubL heven
    have hui_ne_uj : u i ≠ u j := by
      intro heq
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := huord i j hlt; rw [heq, cross_self] at this; linarith
      · have := huord j i hgt; rw [heq, cross_self] at this; linarith
    have hwne : w ≠ 0 := by
      intro hw0
      have hv_eq : v_vec i = v_vec j := by
        have h1 : v_vec i - v_vec j = 0 := (smul_eq_zero.mp hw0).resolve_left (by norm_num)
        exact sub_eq_zero.mp h1
      have hmi_eq : hSupp S hS (u i) • u i + t_vec i • rot90 (u i) =
          hSupp S hS (u j) • u j + t_vec j • rot90 (u j) := by
        rw [← hmid_eq i, ← hmid_eq j, hv_eq]
      have hlt := relint_face_strict_other hint_ne (hu_edge i) (ht_oo i) (u j) (hu_edge j) hui_ne_uj.symm
      rw [hmi_eq, (inner_decomp_unit (edgeNormals_norm (hu_edge j)) _ _).1] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨δi, hδi, hhbi⟩ := relint_face_halfball_in_interior hint_ne (hu_edge i) (ht_oo i)
    obtain ⟨δj, hδj, hhbj⟩ := relint_face_halfball_in_interior hint_ne (hu_edge j) (ht_oo j)
    let d := -(u i + u j)
    have hd_ne : u i + u j ≠ 0 := by
      intro h0
      have hneg' : u j = -(u i) := eq_neg_of_add_eq_zero_right h0
      have := hu_up j
      rw [hneg'] at this
      exact not_isUpper_neg (hu_up i) this
    have hdot_pos : 0 < 1 + ⟪u i, u j⟫ := by
      have hnorm_pos : 0 < ‖u i + u j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        edgeNormals_norm (hu_edge i), edgeNormals_norm (hu_edge j), one_pow,
        real_inner_comm (u i) (u j)] at hnorm_pos
      linarith
    have hdi : ⟪u i, d⟫ < 0 := by
      dsimp only [d]
      rw [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq,
        edgeNormals_norm (hu_edge i), one_pow]
      linarith
    have hdj : ⟪u j, d⟫ < 0 := by
      dsimp only [d]
      rw [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq,
        edgeNormals_norm (hu_edge j), one_pow, real_inner_comm (u i) (u j)]
      linarith
    have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr (neg_ne_zero.mpr hd_ne)
    let ε := min δi δj / (2 * ‖d‖)
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    have hεd_lt_i : ε * ‖d‖ < δi := by
      dsimp only [ε]
      have h1 : min δi δj / (2 * ‖d‖) * ‖d‖ = min δi δj / 2 := by field_simp [hd_norm_pos.ne']
      rw [h1]; linarith [min_le_left δi δj]
    have hεd_lt_j : ε * ‖d‖ < δj := by
      dsimp only [ε]
      have h1 : min δi δj / (2 * ‖d‖) * ‖d‖ = min δi δj / 2 := by field_simp [hd_norm_pos.ne']
      rw [h1]; linarith [min_le_right δi δj]
    let mi := c + (1 / 2 : ℝ) • v_vec i
    let mj := c + (1 / 2 : ℝ) • v_vec j
    have hmi_int : mi + ε • d ∈ interior P := by
      refine hhbi (mi + ε • d) ?_ ?_
      · rw [← hmid_eq i, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        exact hεd_lt_i
      · rw [inner_add_right, inner_smul_right, show ⟪u i, mi⟫ = hSupp S hS (u i) by
          rw [show mi = hSupp S hS (u i) • u i + t_vec i • rot90 (u i) from hmid_eq i]
          exact (inner_decomp_unit (edgeNormals_norm (hu_edge i)) _ _).1]
        nlinarith
    have hmj_int : mj + ε • d ∈ interior P := by
      refine hhbj (mj + ε • d) ?_ ?_
      · rw [← hmid_eq j, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        exact hεd_lt_j
      · rw [inner_add_right, inner_smul_right, show ⟪u j, mj⟫ = hSupp S hS (u j) by
          rw [show mj = hSupp S hS (u j) • u j + t_vec j • rot90 (u j) from hmid_eq j]
          exact (inner_decomp_unit (edgeNormals_norm (hu_edge j)) _ _).1]
        nlinarith
    have hshift : w + (mj + ε • d) = mi + ε • d := by
      simp only [w, mi, mj, smul_sub]; abel
    have hz0 : mi + ε • d ∈ (fun x => (0 : E2) + x) '' interior P := ⟨mi + ε • d, hmi_int, zero_add _⟩
    have hzw : mi + ε • d ∈ (fun x => w + x) '' interior P := ⟨mj + ε • d, hmj_int, hshift⟩
    exact Set.disjoint_left.mp (hdisj 0 (zero_mem _) w hwL hwne.symm) hz0 hzw
  have hm_le3 : m ≤ 3 := by
    have hcard_img : (Finset.univ.image par).card = m := by
      rw [Finset.card_image_of_injective _ hpar_inj, Finset.card_fin]
    have hsub : Finset.univ.image par ⊆ (Finset.univ : Finset (Fin 2 → ZMod 2)).erase 0 := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_erase.mpr ⟨hpar_ne_zero i, Finset.mem_univ _⟩
    have hcard3 : ((Finset.univ : Finset (Fin 2 → ZMod 2)).erase 0).card = 3 := by decide
    have hle := Finset.card_le_card hsub
    omega
  -- Rule out m = 2 (parallelogram contradicts hnot)
  have hm_ne2 : m ≠ 2 := by
    intro hm2
    subst hm2
    let w : Fin 2 → E2 := fun i => (len i / 2) • rot90 (u i)
    have hcr : 0 < cross (w 0) (w 1) := by
      dsimp only [w]
      rw [cross_smul_left, cross_smul_right, cross_rot90_rot90]
      have h1 : 0 < len 0 / 2 := by linarith [hlen_pos 0]
      have h2 : 0 < len 1 / 2 := by linarith [hlen_pos 1]
      have h3 : 0 < cross (u 0) (u 1) := huord 0 1 (by decide)
      positivity
    obtain ⟨L, hL⟩ := linearEquiv_of_cross_ne_zero hcr.ne'
    let eEq : E2 ≃ₗ[ℝ] (Fin 2 → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ))
    let A : E2 ≃ᵃ[ℝ] E2 := (eEq.trans L).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E2 c)
    apply hnot
    refine ⟨A, ?_⟩
    rw [hP_eq_cZ]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨eEq.symm t, ?_, ?_⟩
      · intro i; exact ht i
      · simp only [A, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, LinearEquiv.trans_apply,
          LinearEquiv.apply_symm_apply, AffineEquiv.constVAdd_apply, vadd_eq_add, hL, Fin.sum_univ_two]
        abel
    · rintro ⟨y, hy, rfl⟩
      refine ⟨eEq y, fun i => hy i, ?_⟩
      simp only [A, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, LinearEquiv.trans_apply,
        AffineEquiv.constVAdd_apply, vadd_eq_add, hL, Fin.sum_univ_two]
      abel
  -- Therefore m = 3: construct the hexagon basis e and positive weights a!
  have hm3 : m = 3 := by omega
  subst hm3
  let w : Fin 3 → E2 := fun i => (len i / 2) • rot90 (u i)
  have hcr01 : 0 < cross (w 0) (w 1) := by
    dsimp only [w]; rw [cross_smul_left, cross_smul_right, cross_rot90_rot90]
    have h1 : 0 < len 0 / 2 := by linarith [hlen_pos 0]
    have h2 : 0 < len 1 / 2 := by linarith [hlen_pos 1]
    have h3 : 0 < cross (u 0) (u 1) := huord 0 1 (by decide)
    positivity
  have hcr12 : 0 < cross (w 1) (w 2) := by
    dsimp only [w]; rw [cross_smul_left, cross_smul_right, cross_rot90_rot90]
    have h1 : 0 < len 1 / 2 := by linarith [hlen_pos 1]
    have h2 : 0 < len 2 / 2 := by linarith [hlen_pos 2]
    have h3 : 0 < cross (u 1) (u 2) := huord 1 2 (by decide)
    positivity
  have hcr02 : 0 < cross (w 0) (w 2) := by
    dsimp only [w]; rw [cross_smul_left, cross_smul_right, cross_rot90_rot90]
    have h1 : 0 < len 0 / 2 := by linarith [hlen_pos 0]
    have h2 : 0 < len 2 / 2 := by linarith [hlen_pos 2]
    have h3 : 0 < cross (u 0) (u 2) := huord 0 2 (by decide)
    positivity
  let α : ℝ := cross (w 1) (w 2) / cross (w 0) (w 2)
  let β : ℝ := cross (w 0) (w 1) / cross (w 0) (w 2)
  have hα_pos : 0 < α := div_pos hcr12 hcr02
  have hβ_pos : 0 < β := div_pos hcr01 hcr02
  let e₀ : E2 := α • w 0
  let e₁ : E2 := β • w 2
  have he_sum : e₀ + e₁ = w 1 := by
    have hcr := cramer_e2 (w 0) (w 1) (w 2)
    have hinv : (cross (w 0) (w 2))⁻¹ •
        (cross (w 1) (w 2) • w 0 + cross (w 0) (w 1) • w 2) = w 1 := by
      rw [hcr, smul_smul, inv_mul_cancel₀ hcr02.ne', one_smul]
    calc
      e₀ + e₁ = ((cross (w 0) (w 2))⁻¹ * cross (w 1) (w 2)) • w 0 +
          ((cross (w 0) (w 2))⁻¹ * cross (w 0) (w 1)) • w 2 := by
        simp only [e₀, e₁, α, β, div_eq_inv_mul]
      _ = (cross (w 0) (w 2))⁻¹ • (cross (w 1) (w 2) • w 0 + cross (w 0) (w 1) • w 2) := by
        rw [smul_add, mul_smul, mul_smul]
      _ = w 1 := hinv
  have hcr_e : cross e₀ e₁ ≠ 0 := by
    dsimp only [e₀, e₁]
    rw [cross_smul_left, cross_smul_right]
    exact ne_of_gt (mul_pos hα_pos (mul_pos hβ_pos hcr02))
  obtain ⟨L, hL⟩ := linearEquiv_of_cross_ne_zero hcr_e
  let e : Basis (Fin 2) ℝ E2 := Basis.ofEquivFun L.symm
  have he0 : e 0 = e₀ := by
    apply L.symm.injective
    have h1 : L.symm (e 0) = Pi.single (0 : Fin 2) (1 : ℝ) := by
      change e.equivFun (e 0) = Pi.single 0 1
      ext i
      rw [Basis.equivFun_self]
      fin_cases i <;> simp
    rw [h1, LinearEquiv.eq_symm_apply, hL]
    simp
  have he1 : e 1 = e₁ := by
    apply L.symm.injective
    have h1 : L.symm (e 1) = Pi.single (1 : Fin 2) (1 : ℝ) := by
      change e.equivFun (e 1) = Pi.single 1 1
      ext i
      rw [Basis.equivFun_self]
      fin_cases i <;> simp
    rw [h1, LinearEquiv.eq_symm_apply, hL]
    simp
  let a : Fin 3 → ℝ := ![α⁻¹, β⁻¹, 1]
  have ha_pos : ∀ i : Fin 3, 0 < a i := by
    intro i; fin_cases i
    · exact inv_pos.mpr hα_pos
    · exact inv_pos.mpr hβ_pos
    · exact one_pos
  refine ⟨c, e, a, ha_pos, ?_⟩
  rw [hP_eq_cZ]
  ext x
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, he0, he1, he_sum]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨![s 0 * α⁻¹, s 2 * β⁻¹, s 1], ?_, ?_⟩
    · intro i; fin_cases i
      · change |s 0 * α⁻¹| ≤ α⁻¹
        rw [abs_mul, abs_of_pos (inv_pos.mpr hα_pos)]
        calc |s 0| * α⁻¹ ≤ 1 * α⁻¹ := mul_le_mul_of_nonneg_right (hs 0) (inv_pos.mpr hα_pos).le
          _ = α⁻¹ := one_mul _
      · change |s 2 * β⁻¹| ≤ β⁻¹
        rw [abs_mul, abs_of_pos (inv_pos.mpr hβ_pos)]
        calc |s 2| * β⁻¹ ≤ 1 * β⁻¹ := mul_le_mul_of_nonneg_right (hs 2) (inv_pos.mpr hβ_pos).le
          _ = β⁻¹ := one_mul _
      · change |s 1| ≤ 1; exact hs 1
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, e₀, e₁, w, smul_smul]
      have h1 : s 0 * α⁻¹ * (α * (len 0 / 2)) = s 0 * (len 0 / 2) := by field_simp [hα_pos.ne']
      have h2 : s 2 * β⁻¹ * (β * (len 2 / 2)) = s 2 * (len 2 / 2) := by field_simp [hβ_pos.ne']
      rw [h1, h2]
      abel
  · rintro ⟨t, ht, rfl⟩
    refine ⟨![t 0 * α, t 2, t 1 * β], ?_, ?_⟩
    · intro i; fin_cases i
      · change |t 0 * α| ≤ 1
        rw [abs_mul, abs_of_pos hα_pos]
        have hle : |t 0| ≤ α⁻¹ := ht 0
        calc |t 0| * α ≤ α⁻¹ * α := mul_le_mul_of_nonneg_right hle hα_pos.le
          _ = 1 := inv_mul_cancel₀ hα_pos.ne'
      · change |t 2| ≤ 1
        exact ht 2
      · change |t 1 * β| ≤ 1
        rw [abs_mul, abs_of_pos hβ_pos]
        have hle : |t 1| ≤ β⁻¹ := ht 1
        calc |t 1| * β ≤ β⁻¹ * β := mul_le_mul_of_nonneg_right hle hβ_pos.le
          _ = 1 := inv_mul_cancel₀ hβ_pos.ne'
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, e₀, e₁, w, smul_smul]
      have h1 : t 0 * α * (len 0 / 2) = t 0 * (α * (len 0 / 2)) := by ring
      have h2 : t 1 * β * (len 2 / 2) = t 1 * (β * (len 2 / 2)) := by ring
      rw [h1, h2]
      abel

end OMA.P_wp_in_parallelohedron_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1.H1 :=
  OMA.P_wp_in_parallelohedron_R1_H1_R1_H2_R1_H1.two_d_parallelohedron_is_hexagon
