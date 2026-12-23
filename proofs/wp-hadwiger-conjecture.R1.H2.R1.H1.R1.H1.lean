import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1_H1_R1

-- Proof of step wp-hadwiger-conjecture.R1.H2.R1.H1.R1.H1
-- Establishes sharp smaller positive homothetic coverings (and hence CoveredBy K 7) for three
-- classical families of centrally symmetric 3D convex bodies:
--   1. All smooth 3D convex bodies (unique outward supporting direction at every boundary point,
--      subsuming all ellipsoids, all l^p balls for 1 < p < infinity, and all C^1 bodies):
--      proved CoveredBy K 4 via Boltyanski's illumination theorem (Hahn-Banach separation with
--      four regular-tetrahedral directions + compactness conversion to uniform homothets).
--   2. All 3D affine cross-polytopes (regular octahedra): reduced by affine invariance to the
--      l^1 unit ball and covered explicitly by 6 homothets of uniform scale 3 / 4.
--   3. All 3D affine circular cylinders: reduced by affine invariance to the standard circular
--      cylinder and covered explicitly by 6 homothets of uniform scale 255 / 256.

namespace OMA.SmoothOctahedronCylinderHadwiger

open OMA.S_wp_hadwiger_conjecture

private lemma coveredBy_mono {n m₁ m₂ : ℕ} {K : Set (Fin n → ℝ)}
    (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂) (h : CoveredBy K m₁) : CoveredBy K m₂ := by
  rcases h with ⟨s, v, hs, hcov⟩
  have h0 : 0 < m₁ := by omega
  let pad : Fin m₂ → Fin m₁ := fun j =>
    if hj : j.1 < m₁ then ⟨j.1, hj⟩ else ⟨0, h0⟩
  refine ⟨fun j => s (pad j), fun j => v (pad j), fun j => hs (pad j), ?_⟩
  intro y hy
  obtain ⟨i, hx⟩ := Set.mem_iUnion.1 (hcov hy)
  refine Set.mem_iUnion.2 ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩, ?_⟩
  have hpad : pad ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ = i := by
    simp only [pad, dif_pos i.2]
  simpa [hpad] using hx

private lemma affine_apply_decomp {n : ℕ} (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (z : Fin n → ℝ) : f z = f.linear z + f 0 := by
  have hz : z = z +ᵥ (0 : Fin n → ℝ) := by simp [vadd_eq_add]
  conv_lhs => rw [hz]
  simpa [vadd_eq_add] using f.toAffineMap.map_vadd (0 : Fin n → ℝ) z

private lemma coveredBy_affine_image {n m : ℕ} {K : Set (Fin n → ℝ)}
    (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (h : CoveredBy K m) :
    CoveredBy (f '' K) m := by
  rcases h with ⟨s, v, hs, hcov⟩
  refine ⟨s, fun i => f.linear (v i) + (1 - s i) • f 0, hs, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨i, x, hx, hxy⟩ := Set.mem_iUnion.1 (hcov hy)
  refine Set.mem_iUnion.2 ⟨i, f x, ⟨x, hx, rfl⟩, ?_⟩
  rw [← hxy, affine_apply_decomp f (s i • x + v i), affine_apply_decomp f x,
    map_add, map_smul]
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def tetDir (j : Fin 4) (i : Fin 3) : ℝ :=
  if j = 0 then 1
  else if j = 1 then (if i = 0 then 1 else -1)
  else if j = 2 then (if i = 1 then 1 else -1)
  else (if i = 2 then 1 else -1)

private lemma exists_tetDir_dot_neg (u : Fin 3 → ℝ) (hu : u ≠ 0) :
    ∃ j : Fin 4, ∑ i : Fin 3, u i * tetDir j i < 0 := by
  by_contra h
  push Not at h
  have h0 : 0 ≤ ∑ i : Fin 3, u i * tetDir 0 i := h 0
  have h1 : 0 ≤ ∑ i : Fin 3, u i * tetDir 1 i := h 1
  have h2 : 0 ≤ ∑ i : Fin 3, u i * tetDir 2 i := h 2
  have h3 : 0 ≤ ∑ i : Fin 3, u i * tetDir 3 i := h 3
  simp [Fin.sum_univ_three, tetDir] at h0 h1 h2 h3
  apply hu
  ext i
  fin_cases i
  · change u 0 = 0
    linarith
  · change u 1 = 0
    linarith
  · change u 2 = 0
    linarith

private lemma clm_eq_dot (f : (Fin 3 → ℝ) →L[ℝ] ℝ) (z : Fin 3 → ℝ) :
    f z = ∑ i : Fin 3, f (fun k : Fin 3 => if k = i then (1 : ℝ) else 0) * z i := by
  have hz : z = ∑ i : Fin 3, z i • (fun k : Fin 3 => if k = i then (1 : ℝ) else 0) := by
    ext k
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [hz]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma le_on_of_le_on_interior {K : Set (Fin 3 → ℝ)} (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) (f : (Fin 3 → ℝ) →L[ℝ] ℝ) (c : ℝ)
    (h : ∀ y ∈ interior K, f y ≤ c) : ∀ y ∈ K, f y ≤ c := by
  obtain ⟨z₀, hz₀⟩ := hi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z₀ hz₀
  intro y hy
  by_contra hlt
  push Not at hlt
  let d : ℝ := f y - c
  have hd : 0 < d := by dsimp [d]; linarith
  let M : ℝ := |f z₀ - f y| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let ε : ℝ := min (1 / 2 : ℝ) (d / (2 * M))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_bound : ε ≤ d / (2 * M) := min_le_right _ _
  let w : Fin 3 → ℝ := ε • z₀ + (1 - ε) • y
  have hw_int : w ∈ interior K := by
    refine mem_interior.2 ⟨Metric.ball w (ε * r), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (mul_pos hε0 hr)⟩
    intro q hq
    rw [Metric.mem_ball] at hq
    let p : Fin 3 → ℝ := z₀ + (1 / ε) • (q - w)
    have hp_ball : p ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : p - z₀ = (1 / ε) • (q - w) := by
        ext i
        simp only [p, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ε),
        ← dist_eq_norm]
      have hεne : ε ≠ 0 := ne_of_gt hε0
      calc
        (1 / ε) * dist q w < (1 / ε) * (ε * r) :=
          mul_lt_mul_of_pos_left hq (by positivity)
        _ = r := by field_simp
    have hp_mem : p ∈ K := interior_subset (hball hp_ball)
    have hq_eq : ε • p + (1 - ε) • y = q := by
      ext i
      simp only [p, w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hεne : ε ≠ 0 := ne_of_gt hε0
      field_simp
      ring
    rw [← hq_eq]
    exact hv hp_mem hy (le_of_lt hε0) (by linarith) (by ring)
  have hfw : f w ≤ c := h w hw_int
  have hfw_eq : f w = f y - ε * (f y - f z₀) := by
    simp only [w, map_add, map_smul, smul_eq_mul]
    ring
  have hdiff : f y - f z₀ ≤ M := by
    have habs : -(f z₀ - f y) ≤ |f z₀ - f y| := neg_le_abs (f z₀ - f y)
    dsimp [M]
    linarith
  have hmul : ε * (f y - f z₀) ≤ d / 2 := by
    calc
      ε * (f y - f z₀) ≤ ε * M := mul_le_mul_of_nonneg_left hdiff (le_of_lt hε0)
      _ ≤ (d / (2 * M)) * M := mul_le_mul_of_nonneg_right hε_bound (le_of_lt hM)
      _ = d / 2 := by
        have hMne : M ≠ 0 := ne_of_gt hM
        field_simp
  dsimp [d] at hmul
  linarith

private lemma smooth_illuminated
    (K : Set (Fin 3 → ℝ)) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (hsmooth : ∀ x ∈ frontier K, ∀ u v : Fin 3 → ℝ, u ≠ 0 → v ≠ 0 →
      (∀ y ∈ K, ∑ i, u i * y i ≤ ∑ i, u i * x i) →
      (∀ y ∈ K, ∑ i, v i * y i ≤ ∑ i, v i * x i) →
      ∃ t : ℝ, 0 < t ∧ u = t • v)
    {x : Fin 3 → ℝ} (hx : x ∈ K) :
    ∃ j : Fin 4, ∃ t : ℝ, 0 < t ∧ x + t • tetDir j ∈ interior K := by
  by_cases hxint : x ∈ interior K
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hxint
    let t : ℝ := r / (2 * (‖tetDir 0‖ + 1))
    have ht : 0 < t := by dsimp [t]; positivity
    refine ⟨0, t, ht, hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (x + t • tetDir 0) - x = t • tetDir 0 := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
    have hden : 0 < 2 * (‖tetDir 0‖ + 1) := by positivity
    have hle : t * ‖tetDir 0‖ ≤ r / 2 := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
      nlinarith [norm_nonneg (tetDir 0)]
    linarith
  · have hxfr : x ∈ frontier K := ⟨subset_closure hx, hxint⟩
    obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hv.interior isOpen_interior hxint
    let f' : (Fin 3 → ℝ) →L[ℝ] ℝ := -f
    let u : Fin 3 → ℝ := fun i => f' (fun k : Fin 3 => if k = i then (1 : ℝ) else 0)
    have hf'_dot : ∀ z : Fin 3 → ℝ, f' z = ∑ i : Fin 3, u i * z i := clm_eq_dot f'
    have hf'_int : ∀ y ∈ interior K, f' y < f' x := by
      intro y hy
      change -f y < -f x
      linarith [hf y hy]
    have hu_sup : ∀ y ∈ K, ∑ i : Fin 3, u i * y i ≤ ∑ i : Fin 3, u i * x i := by
      intro y hy
      rw [← hf'_dot y, ← hf'_dot x]
      exact le_on_of_le_on_interior hv hi f' (f' x) (fun z hz => le_of_lt (hf'_int z hz)) y hy
    have hu_ne : u ≠ 0 := by
      intro hu0
      obtain ⟨z₀, hz₀⟩ := hi
      have hlt := hf'_int z₀ hz₀
      rw [hf'_dot z₀, hf'_dot x, hu0] at hlt
      simp at hlt
    obtain ⟨j, hdot⟩ := exists_tetDir_dot_neg u hu_ne
    refine ⟨j, ?_⟩
    by_contra hno
    push Not at hno
    let R : Set (Fin 3 → ℝ) := {z | ∃ t : ℝ, 0 < t ∧ z = x + t • tetDir j}
    have hR_conv : Convex ℝ R := by
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
      have hpos : 0 < a * t₁ + b * t₂ := by
        by_cases ha0 : 0 < a
        · nlinarith
        · have hb0 : 0 < b := by linarith
          nlinarith
      refine ⟨a * t₁ + b * t₂, hpos, ?_⟩
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        a * (x i + t₁ * tetDir j i) + b * (x i + t₂ * tetDir j i)
            = (a + b) * x i + (a * t₁ + b * t₂) * tetDir j i := by ring
        _ = x i + (a * t₁ + b * t₂) * tetDir j i := by rw [hab, one_mul]
    have hdisj : Disjoint (interior K) R := by
      rw [Set.disjoint_left]
      rintro z hz ⟨t, ht, rfl⟩
      exact hno t ht hz
    obtain ⟨g, α, hg_lt, hg_ge⟩ :=
      geometric_hahn_banach_open hv.interior isOpen_interior hR_conv hdisj
    let v : Fin 3 → ℝ := fun i => g (fun k : Fin 3 => if k = i then (1 : ℝ) else 0)
    have hg_dot : ∀ z : Fin 3 → ℝ, g z = ∑ i : Fin 3, v i * z i := clm_eq_dot g
    have hg_le_K : ∀ y ∈ K, g y ≤ α :=
      le_on_of_le_on_interior hv hi g α (fun y hy => le_of_lt (hg_lt y hy))
    have hgx_le : g x ≤ α := hg_le_K x hx
    have hα_le_gx : α ≤ g x := by
      by_contra hlt
      push Not at hlt
      let t : ℝ := (α - g x) / (2 * (|g (tetDir j)| + 1))
      have ht : 0 < t := by dsimp [t]; positivity
      have hmemR : x + t • tetDir j ∈ R := ⟨t, ht, rfl⟩
      have hge := hg_ge (x + t • tetDir j) hmemR
      rw [map_add, map_smul, smul_eq_mul] at hge
      have hden : 0 < 2 * (|g (tetDir j)| + 1) := by positivity
      have hbound : t * g (tetDir j) ≤ (α - g x) / 2 := by
        have h1 : g (tetDir j) ≤ |g (tetDir j)| := le_abs_self _
        have h2 : t * g (tetDir j) ≤ t * |g (tetDir j)| :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt ht)
        have h3 : t * |g (tetDir j)| ≤ (α - g x) / 2 := by
          dsimp [t]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
          nlinarith [abs_nonneg (g (tetDir j))]
        linarith
      linarith
    have hgx_eq : g x = α := le_antisymm hgx_le hα_le_gx
    have hv_sup : ∀ y ∈ K, ∑ i : Fin 3, v i * y i ≤ ∑ i : Fin 3, v i * x i := by
      intro y hy
      rw [← hg_dot y, ← hg_dot x, hgx_eq]
      exact hg_le_K y hy
    have hv_ne : v ≠ 0 := by
      intro hv0
      obtain ⟨z₀, hz₀⟩ := hi
      have hlt := hg_lt z₀ hz₀
      rw [← hgx_eq, hg_dot z₀, hg_dot x, hv0] at hlt
      simp at hlt
    have hgd_nonneg : 0 ≤ ∑ i : Fin 3, v i * tetDir j i := by
      have hmemR : x + (1 : ℝ) • tetDir j ∈ R := ⟨1, by norm_num, rfl⟩
      have hge := hg_ge (x + (1 : ℝ) • tetDir j) hmemR
      rw [map_add, one_smul, hgx_eq] at hge
      rw [← hg_dot (tetDir j)]
      linarith
    obtain ⟨c, hc_pos, hvu⟩ := hsmooth x hxfr v u hv_ne hu_ne hv_sup hu_sup
    have hscale : ∑ i : Fin 3, v i * tetDir j i = c * ∑ i : Fin 3, u i * tetDir j i := by
      rw [hvu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hneg : c * ∑ i : Fin 3, u i * tetDir j i < 0 :=
      mul_neg_of_pos_of_neg hc_pos hdot
    linarith

private lemma smooth_coveredBy_four
    (K : Set (Fin 3 → ℝ)) (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (hsmooth : ∀ x ∈ frontier K, ∀ u v : Fin 3 → ℝ, u ≠ 0 → v ≠ 0 →
      (∀ y ∈ K, ∑ i, u i * y i ≤ ∑ i, u i * x i) →
      (∀ y ∈ K, ∑ i, v i * y i ≤ ∑ i, v i * x i) →
      ∃ t : ℝ, 0 < t ∧ u = t • v) :
    CoveredBy K 4 := by
  have hlocal : ∀ a : K,
      ∃ j : Fin 4, ∃ r : ℝ, 0 < r ∧ ∃ M : ℕ, 2 ≤ M ∧
        ∀ m : ℕ, M ≤ m → ∀ x' ∈ K, dist x' a.1 < r →
          (1 / (1 - 1 / ((m : ℝ) ^ 2))) • (x' + (1 / (m : ℝ)) • tetDir j) ∈ K := by
    intro a
    obtain ⟨j, t, ht, hw_int⟩ := smooth_illuminated K hv hi hsmooth a.2
    let w : Fin 3 → ℝ := a.1 + t • tetDir j
    obtain ⟨r₂, hr₂, hball⟩ := Metric.isOpen_iff.1 isOpen_interior w hw_int
    let r : ℝ := r₂ / 2
    have hr : 0 < r := by dsimp [r]; linarith
    let C : ℝ := ‖a.1‖ + r + ‖tetDir j‖
    have hC0 : 0 ≤ C := by dsimp [C]; positivity
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (2 : ℝ) (max (1 / t) ((2 * t * C) / r)))
    have hM2_real : (2 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
    have hM2 : 2 ≤ M := by
      have : (2 : ℝ) ≤ (M : ℝ) := le_of_lt hM2_real
      exact_mod_cast this
    have hMt_gt : 1 / t < (M : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hM_gt
    have hMC_gt : (2 * t * C) / r < (M : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hM_gt
    refine ⟨j, r, hr, M, hM2, fun m hm x' hx' hdist => ?_⟩
    have hm_ge_M : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by linarith
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
    have hm_sq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    let s : ℝ := 1 - 1 / ((m : ℝ) ^ 2)
    have hs_pos : 0 < s := by
      dsimp [s]
      have hle : 1 / ((m : ℝ) ^ 2) ≤ (1 / 4 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    let α : ℝ := 1 / ((m : ℝ) * t)
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hmt_gt : (1 : ℝ) < (m : ℝ) * t := by
      have h1 : 1 / t < (m : ℝ) := lt_of_lt_of_le hMt_gt hm_ge_M
      have h2 := (div_lt_iff₀ ht).1 h1
      linarith
    have hα_lt : α < 1 := by
      dsimp [α]
      rw [div_lt_one (mul_pos hm0 ht)]
      exact hmt_gt
    let w' : Fin 3 → ℝ := x' + t • tetDir j
    let lam : ℝ := (1 / s - 1) / α
    let z' : Fin 3 → ℝ := w' + lam • (x' + (1 / (m : ℝ)) • tetDir j)
    have hlam_eq : lam = ((m : ℝ) * t) / ((m : ℝ) ^ 2 - 1) := by
      dsimp [lam, s, α]
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm0
      have ht_ne : t ≠ 0 := ne_of_gt ht
      have hm2_sub_ne : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp
      ring
    have hlam_nonneg : 0 ≤ lam := by
      rw [hlam_eq]
      exact div_nonneg (by positivity) (by nlinarith)
    have hlam_le : lam ≤ (2 * t) / (m : ℝ) := by
      rw [hlam_eq, div_le_div_iff₀ (by nlinarith) hm0]
      nlinarith
    have hnorm_x' : ‖x'‖ ≤ ‖a.1‖ + r := by
      have h1 : ‖x'‖ = ‖a.1 + (x' - a.1)‖ := by congr 1; abel
      rw [h1]
      calc
        ‖a.1 + (x' - a.1)‖ ≤ ‖a.1‖ + ‖x' - a.1‖ := norm_add_le _ _
        _ = ‖a.1‖ + dist x' a.1 := by rw [dist_eq_norm]
        _ ≤ ‖a.1‖ + r := by linarith
    have hnorm_sum : ‖x' + (1 / (m : ℝ)) • tetDir j‖ ≤ C := by
      have h1 : ‖(1 / (m : ℝ)) • tetDir j‖ ≤ ‖tetDir j‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))]
        have hle1 : 1 / (m : ℝ) ≤ 1 := by
          rw [div_le_one hm0]
          linarith
        nlinarith [norm_nonneg (tetDir j)]
      calc
        ‖x' + (1 / (m : ℝ)) • tetDir j‖
            ≤ ‖x'‖ + ‖(1 / (m : ℝ)) • tetDir j‖ := norm_add_le _ _
        _ ≤ (‖a.1‖ + r) + ‖tetDir j‖ := by linarith
        _ = C := rfl
    have hdist_z'w' : dist z' w' < r := by
      rw [dist_eq_norm]
      have hsub : z' - w' = lam • (x' + (1 / (m : ℝ)) • tetDir j) := by
        ext i
        simp only [z', Pi.add_apply, Pi.sub_apply]
        ring
      rw [hsub, norm_smul, Real.norm_of_nonneg hlam_nonneg]
      have h1 : lam * ‖x' + (1 / (m : ℝ)) • tetDir j‖ ≤ ((2 * t) / (m : ℝ)) * C :=
        mul_le_mul hlam_le hnorm_sum (norm_nonneg _) (by positivity)
      have h2 : ((2 * t) / (m : ℝ)) * C < r := by
        have hltm : (2 * t * C) / r < (m : ℝ) := lt_of_lt_of_le hMC_gt hm_ge_M
        have hmul := (div_lt_iff₀ hr).1 hltm
        rw [div_mul_eq_mul_div, div_lt_iff₀ hm0]
        linarith
      linarith
    have hdist_w'w : dist w' w < r := by
      dsimp [w', w]
      rwa [dist_add_right]
    have hz'_mem : z' ∈ K := by
      have hz'_ball : z' ∈ Metric.ball w r₂ := by
        rw [Metric.mem_ball]
        calc
          dist z' w ≤ dist z' w' + dist w' w := dist_triangle z' w' w
          _ < r + r := add_lt_add hdist_z'w' hdist_w'w
          _ = r₂ := by dsimp [r]; ring
      exact interior_subset (hball hz'_ball)
    have hcomb : (1 - α) • x' + α • z' = (1 / s) • (x' + (1 / (m : ℝ)) • tetDir j) := by
      ext i
      simp only [z', w', lam, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hα_ne : α ≠ 0 := ne_of_gt hα_pos
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm0
      have ht_ne : t ≠ 0 := ne_of_gt ht
      have hαt : α * t = 1 / (m : ℝ) := by
        dsimp [α]
        field_simp
      calc
        (1 - α) * x' i + α * (x' i + t * tetDir j i + ((1 / s - 1) / α) * (x' i + (1 / (m : ℝ)) * tetDir j i))
            = x' i + (α * t) * tetDir j i + (α * ((1 / s - 1) / α)) * (x' i + (1 / (m : ℝ)) * tetDir j i) := by ring
        _ = x' i + (1 / (m : ℝ)) * tetDir j i + (1 / s - 1) * (x' i + (1 / (m : ℝ)) * tetDir j i) := by
            rw [hαt, mul_div_cancel₀ _ hα_ne]
        _ = (1 / s) * (x' i + (1 / (m : ℝ)) * tetDir j i) := by ring
    rw [← hcomb]
    exact hv hx' hz'_mem (by linarith) (le_of_lt hα_pos) (by ring)
  choose j r hr M hM hprop using hlocal
  have hcover : K ⊆ ⋃ a : K, Metric.ball a.1 (r a) := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨F, hF⟩ := hc.elim_finite_subcover (fun a : K => Metric.ball a.1 (r a))
    (fun a => Metric.isOpen_ball) hcover
  let M₀ : ℕ := max 2 (F.sup M)
  have hM₀2 : 2 ≤ M₀ := le_max_left _ _
  have hM₀_real : (2 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀2
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by linarith
  have hM₀_sq : (4 : ℝ) ≤ (M₀ : ℝ) ^ 2 := by nlinarith
  let s : ℝ := 1 - 1 / ((M₀ : ℝ) ^ 2)
  have hs0 : 0 < s := by
    dsimp [s]
    have hle : 1 / ((M₀ : ℝ) ^ 2) ≤ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hs1 : s < 1 := by
    dsimp [s]
    have hpos : 0 < 1 / ((M₀ : ℝ) ^ 2) := by positivity
    linarith
  refine ⟨fun _ => s, fun k => -(1 / (M₀ : ℝ)) • tetDir k, fun _ => ⟨hs0, hs1⟩, ?_⟩
  intro x' hx'
  have hxF := hF hx'
  simp only [Set.mem_iUnion, exists_prop] at hxF
  obtain ⟨a, haF, hball⟩ := hxF
  rw [Metric.mem_ball] at hball
  have hleM : M a ≤ M₀ := le_trans (Finset.le_sup haF) (le_max_right _ _)
  have hy_mem := hprop a M₀ hleM x' hx' hball
  refine Set.mem_iUnion.2 ⟨j a, (1 / s) • (x' + (1 / (M₀ : ℝ)) • tetDir (j a)), hy_mem, ?_⟩
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hs_ne : s ≠ 0 := ne_of_gt hs0
  field_simp
  ring

private lemma octahedron_coveredBy_six :
    CoveredBy {x : Fin 3 → ℝ | |x 0| + |x 1| + |x 2| ≤ 1} 6 := by
  let v : Fin 6 → (Fin 3 → ℝ) := fun j i =>
    if j = 0 then (if i = 0 then 1 / 4 else 0)
    else if j = 1 then (if i = 0 then -(1 / 4) else 0)
    else if j = 2 then (if i = 1 then 1 / 4 else 0)
    else if j = 3 then (if i = 1 then -(1 / 4) else 0)
    else if j = 4 then (if i = 2 then 1 / 4 else 0)
    else (if i = 2 then -(1 / 4) else 0)
  refine ⟨fun _ => 3 / 4, v, fun _ => by norm_num, ?_⟩
  intro x hx
  have hsum : |x 0| + |x 1| + |x 2| ≤ 1 := hx
  suffices h : ∃ j : Fin 6, |x 0 - v j 0| + |x 1 - v j 1| + |x 2 - v j 2| ≤ 3 / 4 by
    obtain ⟨j, hj⟩ := h
    refine Set.mem_iUnion.2 ⟨j, fun i => (4 / 3 : ℝ) * (x i - v j i), ?_, ?_⟩
    · change |(4 / 3 : ℝ) * (x 0 - v j 0)| + |(4 / 3 : ℝ) * (x 1 - v j 1)| +
        |(4 / 3 : ℝ) * (x 2 - v j 2)| ≤ 1
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
      linarith
    · ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  by_cases hx0p : (1 / 4 : ℝ) ≤ x 0
  · refine ⟨0, ?_⟩
    simp [v]
    have h1 : |x 0 - 1 / 4| = x 0 - 1 / 4 := abs_of_nonneg (by linarith)
    have h2 : |x 0| = x 0 := abs_of_nonneg (by linarith)
    linarith
  · by_cases hx0n : x 0 ≤ -(1 / 4 : ℝ)
    · refine ⟨1, ?_⟩
      simp [v]
      have h1 : |x 0 + (4 : ℝ)⁻¹| = -(x 0 + (4 : ℝ)⁻¹) := abs_of_nonpos (by linarith)
      have h2 : |x 0| = -x 0 := abs_of_nonpos (by linarith)
      linarith
    · by_cases hx1p : (1 / 4 : ℝ) ≤ x 1
      · refine ⟨2, ?_⟩
        simp [v]
        have h1 : |x 1 - 1 / 4| = x 1 - 1 / 4 := abs_of_nonneg (by linarith)
        have h2 : |x 1| = x 1 := abs_of_nonneg (by linarith)
        linarith
      · by_cases hx1n : x 1 ≤ -(1 / 4 : ℝ)
        · refine ⟨3, ?_⟩
          simp [v]
          have h1 : |x 1 + (4 : ℝ)⁻¹| = -(x 1 + (4 : ℝ)⁻¹) := abs_of_nonpos (by linarith)
          have h2 : |x 1| = -x 1 := abs_of_nonpos (by linarith)
          linarith
        · by_cases hx2p : (1 / 4 : ℝ) ≤ x 2
          · refine ⟨4, ?_⟩
            simp [v]
            have h1 : |x 2 - 1 / 4| = x 2 - 1 / 4 := abs_of_nonneg (by linarith)
            have h2 : |x 2| = x 2 := abs_of_nonneg (by linarith)
            linarith
          · by_cases hx2n : x 2 ≤ -(1 / 4 : ℝ)
            · refine ⟨5, ?_⟩
              simp [v]
              have h1 : |x 2 + (4 : ℝ)⁻¹| = -(x 2 + (4 : ℝ)⁻¹) := abs_of_nonpos (by linarith)
              have h2 : |x 2| = -x 2 := abs_of_nonpos (by linarith)
              linarith
            · have ha1 : |x 1| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
              have ha2 : |x 2| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
              by_cases hx0s : 0 ≤ x 0
              · refine ⟨0, ?_⟩
                simp [v]
                have h1 : |x 0 - 1 / 4| = 1 / 4 - x 0 := by
                  rw [abs_of_nonpos (by linarith)]
                  ring
                linarith
              · refine ⟨1, ?_⟩
                simp [v]
                have h1 : |x 0 + (4 : ℝ)⁻¹| = x 0 + (4 : ℝ)⁻¹ := abs_of_nonneg (by linarith)
                linarith

private lemma disk_covered_three (a b : ℝ) (h : a ^ 2 + b ^ 2 ≤ 1) :
    (a ^ 2 + (b - 1 / 8) ^ 2 ≤ (255 / 256 : ℝ) ^ 2) ∨
      ((a - 1 / 8) ^ 2 + (b + 1 / 16) ^ 2 ≤ (255 / 256 : ℝ) ^ 2) ∨
      ((a + 1 / 8) ^ 2 + (b + 1 / 16) ^ 2 ≤ (255 / 256 : ℝ) ^ 2) := by
  by_cases hb1 : (1 / 4 : ℝ) ≤ b
  · left
    nlinarith
  · by_cases ha1 : (1 / 4 : ℝ) ≤ a
    · right; left
      nlinarith
    · by_cases ha2 : a ≤ -(1 / 4 : ℝ)
      · right; right
        nlinarith
      · by_cases hb2 : b ≤ -(1 / 4 : ℝ)
        · by_cases ha0 : 0 ≤ a
          · right; left
            nlinarith
          · right; right
            nlinarith
        · left
          nlinarith

private lemma cylinder_coveredBy_six :
    CoveredBy {x : Fin 3 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 ∧ |x 2| ≤ 1} 6 := by
  let s : ℝ := 255 / 256
  let v : Fin 6 → (Fin 3 → ℝ) := fun j i =>
    if j = 0 then (if i = 1 then 1 / 8 else if i = 2 then 1 / 256 else 0)
    else if j = 1 then (if i = 0 then 1 / 8 else if i = 1 then -(1 / 16) else 1 / 256)
    else if j = 2 then (if i = 0 then -(1 / 8) else if i = 1 then -(1 / 16) else 1 / 256)
    else if j = 3 then (if i = 1 then 1 / 8 else if i = 2 then -(1 / 256) else 0)
    else if j = 4 then (if i = 0 then 1 / 8 else if i = 1 then -(1 / 16) else -(1 / 256))
    else (if i = 0 then -(1 / 8) else if i = 1 then -(1 / 16) else -(1 / 256))
  refine ⟨fun _ => s, v, fun _ => by dsimp [s]; norm_num, ?_⟩
  rintro x ⟨hdisk, hz⟩
  suffices h : ∃ j : Fin 6,
      (x 0 - v j 0) ^ 2 + (x 1 - v j 1) ^ 2 ≤ s ^ 2 ∧ |x 2 - v j 2| ≤ s by
    obtain ⟨j, hxy, hzj⟩ := h
    refine Set.mem_iUnion.2 ⟨j, fun i => (x i - v j i) / s, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · change ((x 0 - v j 0) / s) ^ 2 + ((x 1 - v j 1) / s) ^ 2 ≤ 1
        have hs2 : 0 < s ^ 2 := by dsimp [s]; norm_num
        simp only [div_pow]
        rw [← add_div, div_le_one hs2]
        exact hxy
      · change |(x 2 - v j 2) / s| ≤ 1
        have hs0 : 0 < s := by dsimp [s]; norm_num
        rw [abs_div, abs_of_pos hs0, div_le_one hs0]
        exact hzj
    · ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsne : s ≠ 0 := by dsimp [s]; norm_num
      field_simp
      ring
  obtain ⟨hz_lo, hz_hi⟩ := abs_le.1 hz
  rcases disk_covered_three (x 0) (x 1) hdisk with hd0 | hd1 | hd2
  · by_cases hz0 : 0 ≤ x 2
    · refine ⟨0, ?_, ?_⟩
      · simp [v, s]; nlinarith [hd0]
      · simp [v, s]; exact abs_le.2 ⟨by linarith, by linarith⟩
    · refine ⟨3, ?_, ?_⟩
      · simp [v, s]; nlinarith [hd0]
      · simp [v, s]; exact abs_le.2 ⟨by linarith, by linarith⟩
  · by_cases hz0 : 0 ≤ x 2
    · refine ⟨1, ?_, ?_⟩
      · simp [v, s]; nlinarith [hd1]
      · simp [v, s]; exact abs_le.2 ⟨by linarith, by linarith⟩
    · refine ⟨4, ?_, ?_⟩
      · simp [v, s]; nlinarith [hd1]
      · simp [v, s]; exact abs_le.2 ⟨by linarith, by linarith⟩
  · by_cases hz0 : 0 ≤ x 2
    · refine ⟨2, ?_, ?_⟩
      · simp [v, s]; nlinarith [hd2]
      · simp [v, s]; exact abs_le.2 ⟨by linarith, by linarith⟩
    · refine ⟨5, ?_, ?_⟩
      · simp [v, s]; nlinarith [hd2]
      · simp [v, s]; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem main : OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro K hc hv hi _hsym hfam
  rcases hfam with hsmooth | ⟨f, rfl⟩ | ⟨f, rfl⟩
  · exact coveredBy_mono (by omega) (by omega) (smooth_coveredBy_four K hc hv hi hsmooth)
  · exact coveredBy_mono (by omega) (by omega)
      (coveredBy_affine_image f octahedron_coveredBy_six)
  · exact coveredBy_mono (by omega) (by omega)
      (coveredBy_affine_image f cylinder_coveredBy_six)

end OMA.SmoothOctahedronCylinderHadwiger

theorem OMA.solution : OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H1_R1.H1 :=
  OMA.SmoothOctahedronCylinderHadwiger.main
