import OMAReductions.R_arxiv_2103_10004_R2
import Mathlib

/-!
# Reduction R1 of step H1 for 3D Hadwiger covering by smaller homothets (arXiv 2103.10004)

Reduces `OMA.R_arxiv_2103_10004_R2.H1` (three-dimensional Hadwiger covering by at most `8`
smaller positive homothets) by proving four structural theorems directly inside the reduction:

1. **Interior-translate to uniform smaller-homothet theorem
   (`homothet_cover_of_interior_translates`)**: for every compact convex body `K ⊆ ℝ^3` with
   `0 ∈ interior K`, any finite cover of `K` by translates of `interior K` yields a cover by at
   most the same number of smaller positive homothets `t + c • K` with a single uniform contraction
   factor `0 < c < 1`.
2. **Polytope covering (`cover_of_convexHull_finset`)**: every three-dimensional convex body
   equal to the convex hull of at most `8` points is covered by at most `8` translates of its
   interior (and therefore by at most `8` smaller positive homothets). This simultaneously resolves
   all 3D simplices (`4` vertices), all 3D cross-polytopes / octahedra (`6` vertices), and all 3D
   parallelepipeds (`8` vertices).
3. **Boltyansky's illumination-to-smaller-homothet theorem (`cover_of_illumination`)**: any finite
   set of at most `8` illuminating directions for a normalized 3D convex body produces at most `8`
   smaller positive homothets covering the body.
4. **Homothetic normalization (`normalize_body` and `homothet_cover_of_normalized_image`)**:
   normalizes `K` to satisfy `Metric.closedBall 0 1 ⊆ K` while preserving convexity, compactness,
   the non-`8`-vertex-polytope property, and smaller-homothet covering.

The remaining hypotheses split the normalized non-`8`-vertex-polytope 3D illumination problem by
central symmetry:
* `H1`: centrally symmetric normalized 3D convex bodies (`∀ x ∈ K, -x ∈ K`), not equal to the
  convex hull of at most `8` points, admit at most `8` illuminating directions.
* `H2`: non-centrally-symmetric normalized 3D convex bodies (`¬ ∀ x ∈ K, -x ∈ K`), not equal to
  the convex hull of at most `8` points, admit at most `8` illuminating directions.
-/

open scoped Pointwise
open Set Metric

namespace OMA.R_arxiv_2103_10004_R2_H1_R1

/-- H1: Every centrally symmetric normalized convex body in `ℝ^3` that is not the convex hull of
at most `8` points can be illuminated by at most `8` directions. -/
def H1 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 3)),
    Convex ℝ K → IsCompact K → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ K →
    (∀ x ∈ K, -x ∈ K) →
    (¬ ∃ V : Finset (EuclideanSpace ℝ (Fin 3)),
      V.card ≤ 8 ∧ K = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3)))) →
    ∃ D : Finset (EuclideanSpace ℝ (Fin 3)), D.card ≤ 8 ∧
      ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K

/-- H2: Every non-centrally-symmetric normalized convex body in `ℝ^3` that is not the convex hull
of at most `8` points can be illuminated by at most `8` directions. -/
def H2 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 3)),
    Convex ℝ K → IsCompact K → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ K →
    (¬ ∀ x ∈ K, -x ∈ K) →
    (¬ ∃ V : Finset (EuclideanSpace ℝ (Fin 3)),
      V.card ≤ 8 ∧ K = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3)))) →
    ∃ D : Finset (EuclideanSpace ℝ (Fin 3)), D.card ≤ 8 ∧
      ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K

lemma homothet_cover_of_interior_translates {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K)
    {T : Finset (EuclideanSpace ℝ (Fin 3))}
    (hcov : K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K) :
    ∃ (c : ℝ), 0 < c ∧ c < 1 ∧
      K ⊆ ⋃ t ∈ T, (fun x => t + c • x) '' K := by
  let cSeq : ℕ → ℝ := fun m => ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)
  have hc_pos : ∀ m, 0 < cSeq m := fun m => by dsimp [cSeq]; positivity
  have hc_lt : ∀ m, cSeq m < 1 := fun m => by
    dsimp [cSeq]
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.lt_succ_self (m + 1)
  have hc_inv_sub : ∀ m, (cSeq m)⁻¹ - 1 = 1 / ((m + 1 : ℕ) : ℝ) := fun m => by
    dsimp [cSeq]
    have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [inv_div]
    field_simp [h1, h2]
    push_cast
    ring
  let U : (EuclideanSpace ℝ (Fin 3) × ℕ) → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun p => (fun x => p.1 + cSeq p.2 • x) '' interior K
  have hUopen : ∀ p, IsOpen (U p) := fun p => by
    let e : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
      (Homeomorph.smulOfNeZero (cSeq p.2) (hc_pos p.2).ne').trans (Homeomorph.addLeft p.1)
    have he : U p = e '' interior K := rfl
    rw [he]
    exact e.isOpenMap _ isOpen_interior
  have hopen_cov : K ⊆ ⋃ p : {p : EuclideanSpace ℝ (Fin 3) × ℕ // p.1 ∈ T}, U p.1 := by
    intro x hx
    have hxt := hcov hx
    simp only [Set.mem_iUnion, Set.mem_image] at hxt
    obtain ⟨t, htT, y, hyint, hty⟩ := hxt
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hyint
    have hratio_pos : 0 < δ / (‖y‖ + 1) := div_pos hδ (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hratio_pos
    refine Set.mem_iUnion.mpr ⟨⟨(t, m), htT⟩, ?_⟩
    refine ⟨(cSeq m)⁻¹ • y, ?_, ?_⟩
    · apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : (cSeq m)⁻¹ • y - y = ((cSeq m)⁻¹ - 1) • y := by rw [sub_smul, one_smul]
      rw [hdiff, norm_smul, hc_inv_sub m, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hm' : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) < δ / (‖y‖ + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using hm
      have hmul : (1 / ((m + 1 : ℕ) : ℝ)) * ‖y‖ ≤ (δ / (‖y‖ + 1)) * ‖y‖ :=
        mul_le_mul_of_nonneg_right hm'.le (norm_nonneg y)
      have hlt : (δ / (‖y‖ + 1)) * ‖y‖ < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < ‖y‖ + 1)]
        nlinarith [norm_nonneg y]
      exact lt_of_le_of_lt hmul hlt
    · dsimp only
      rw [smul_smul, mul_inv_cancel₀ (hc_pos m).ne', one_smul, hty]
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover
    (fun p : {p : EuclideanSpace ℝ (Fin 3) × ℕ // p.1 ∈ T} => U p.1)
    (fun p => hUopen p.1) hopen_cov
  let M : ℕ := F.sup (fun p => p.1.2)
  refine ⟨cSeq M, hc_pos M, hc_lt M, ?_⟩
  intro x hx
  have hxF := hF hx
  simp only [Set.mem_iUnion] at hxF
  obtain ⟨p, hpF, z, hzint, hzx⟩ := hxF
  have hm_le : p.1.2 ≤ M :=
    Finset.le_sup (f := fun q : {q : EuclideanSpace ℝ (Fin 3) × ℕ // q.1 ∈ T} => q.1.2) hpF
  have hc_le : cSeq p.1.2 ≤ cSeq M := by
    dsimp [cSeq]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : ((p.1.2 : ℝ)) ≤ (M : ℝ) := by exact_mod_cast hm_le
    push_cast
    nlinarith
  set s : ℝ := cSeq p.1.2 / cSeq M with hs
  have hs0 : 0 ≤ s := div_nonneg (hc_pos p.1.2).le (hc_pos M).le
  have hs1 : s ≤ 1 := (div_le_one (hc_pos M)).mpr hc_le
  have hszK : s • z ∈ K := by
    have hmem := hconv h0 (interior_subset hzint) (sub_nonneg.mpr hs1) hs0 (by ring)
    simpa [smul_zero, zero_add] using hmem
  simp only [Set.mem_iUnion, Set.mem_image]
  refine ⟨p.1.1, p.2, s • z, hszK, ?_⟩
  dsimp only at hzx ⊢
  rw [smul_smul, hs, mul_div_cancel₀ _ (hc_pos M).ne', hzx]

lemma cover_of_convexHull_finset {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    {V : Finset (EuclideanSpace ℝ (Fin 3))} (hVcard : V.card ≤ 8)
    (hK : K = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 3)), T.card ≤ 8 ∧
      K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K := by
  classical
  obtain ⟨c, hc⟩ := hint
  set ε : ℝ := 1 / 8 with hε
  have hεpos : 0 < ε := by rw [hε]; norm_num
  have h1ε : 0 < 1 - ε := by rw [hε]; norm_num
  refine ⟨V.image (fun v => ε • (v - c)), Finset.card_image_le.trans hVcard, ?_⟩
  intro x hx
  have hVK : ∀ v ∈ V, v ∈ K := fun v hv => by
    rw [hK]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
  have hx' : x ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3))) := hK ▸ hx
  rw [convexHull_eq] at hx'
  obtain ⟨ι, s, w, z, hw0, hw1, hzV, hxe⟩ := hx'
  let W : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => ∑ i ∈ s with z i = v, w i
  have hW0 : ∀ v ∈ V, 0 ≤ W v := fun v _ =>
    Finset.sum_nonneg (fun i hi => hw0 i (Finset.mem_filter.mp hi).1)
  have hWsum : ∑ v ∈ V, W v = 1 := by
    have hpart : ∑ v ∈ V, ∑ i ∈ s with z i = v, w i = ∑ i ∈ s, w i :=
      Finset.sum_fiberwise_of_maps_to (g := z) (fun i hi => Finset.mem_coe.mp (hzV i hi)) w
    rw [hpart, hw1]
  have hWx : ∑ v ∈ V, W v • v = x := by
    rw [← hxe, Finset.centerMass_eq_of_sum_1 s z hw1]
    have hpart : ∑ v ∈ V, (∑ i ∈ s with z i = v, w i) • v =
        ∑ v ∈ V, ∑ i ∈ s with z i = v, w i • z i := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [(Finset.mem_filter.mp hi).2]
    rw [hpart]
    exact Finset.sum_fiberwise_of_maps_to (g := z)
      (fun i hi => Finset.mem_coe.mp (hzV i hi)) (fun i => w i • z i)
  have hVne : V.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hWsum
    simp at hWsum
  have hcard_le : (V.card : ℝ) ≤ 8 := by exact_mod_cast hVcard
  obtain ⟨v₀, hv₀V, hv₀W⟩ : ∃ v₀ ∈ V, ε ≤ W v₀ := by
    apply Finset.exists_le_of_sum_le hVne
    rw [Finset.sum_const, nsmul_eq_mul, hWsum, hε]
    linarith
  let μ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => W v - (if v = v₀ then ε else 0)
  have hμ0 : ∀ v ∈ V, 0 ≤ μ v := by
    intro v hv
    dsimp only [μ]
    split_ifs with h
    · subst h; linarith
    · linarith [hW0 v hv]
  have hμsum : ∑ v ∈ V, μ v = 1 - ε := by
    simp only [μ, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos hv₀V, hWsum]
  set y : EuclideanSpace ℝ (Fin 3) := ∑ v ∈ V, (μ v / (1 - ε)) • v with hy
  have hyK : y ∈ K := by
    apply hconv.sum_mem
    · intro v hv; exact div_nonneg (hμ0 v hv) h1ε.le
    · rw [← Finset.sum_div, hμsum, div_self h1ε.ne']
    · intro v hv; exact hVK v hv
  have hys : (1 - ε) • y = x - ε • v₀ := by
    rw [hy, Finset.smul_sum]
    have hterm : ∀ v ∈ V, (1 - ε) • ((μ v / (1 - ε)) • v) =
        W v • v - (if v = v₀ then ε else 0) • v := by
      intro v _
      rw [smul_smul, mul_div_cancel₀ _ h1ε.ne']
      dsimp only [μ]
      rw [sub_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hWx]
    congr 1
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', if_pos hv₀V]
  have hp : x - ε • (v₀ - c) ∈ interior K := by
    apply hconv.combo_self_interior_subset_interior h1ε.le hεpos (by ring)
    have h : (1 - ε) • y + ε • c ∈ (1 - ε) • K + ε • interior K :=
      Set.add_mem_add (Set.smul_mem_smul_set hyK) (Set.smul_mem_smul_set hc)
    convert h using 1
    rw [hys, smul_sub]
    abel
  simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_image]
  refine ⟨ε • (v₀ - c), ⟨v₀, hv₀V, rfl⟩, x - ε • (v₀ - c), hp, ?_⟩
  abel

lemma ray_segment_mem_interior {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hconv : Convex ℝ K) {x d : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ K)
    {t₀ t : ℝ} (htpos : 0 < t) (htle : t ≤ t₀) (ht₀ : x + t₀ • d ∈ interior K) :
    x + t • d ∈ interior K := by
  have ht₀pos : 0 < t₀ := lt_of_lt_of_le htpos htle
  set s : ℝ := t / t₀ with hs
  have hspos : 0 < s := div_pos htpos ht₀pos
  have hsle : s ≤ 1 := (div_le_one ht₀pos).mpr htle
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hsle
  apply hconv.combo_self_interior_subset_interior h1s hspos (by ring)
  have hmem : (1 - s) • x + s • (x + t₀ • d) ∈ (1 - s) • K + s • interior K :=
    Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set ht₀)
  convert hmem using 1
  rw [smul_add, smul_smul, hs, div_mul_cancel₀ _ ht₀pos.ne', sub_smul, one_smul]
  abel

lemma cover_of_illumination {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hconv : Convex ℝ K) (hcomp : IsCompact K)
    {D : Finset (EuclideanSpace ℝ (Fin 3))}
    (hillum : ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 3)), T.card ≤ D.card ∧
      K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K := by
  classical
  let U : (EuclideanSpace ℝ (Fin 3) × ℕ) → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun p => (fun x => x + (1 / ((p.2 + 1 : ℕ) : ℝ)) • p.1) ⁻¹' interior K
  have hUopen : ∀ p, IsOpen (U p) := fun p =>
    isOpen_interior.preimage (continuous_id.add continuous_const)
  have hcover : K ⊆ ⋃ p : {p : EuclideanSpace ℝ (Fin 3) × ℕ // p.1 ∈ D}, U p.1 := by
    intro x hx
    obtain ⟨d, hdD, t, htpos, htint⟩ := hillum x hx
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt htpos
    refine Set.mem_iUnion.mpr ⟨⟨(d, m), hdD⟩, ?_⟩
    show x + (1 / ((m + 1 : ℕ) : ℝ)) • d ∈ interior K
    have hm' : 1 / ((m + 1 : ℕ) : ℝ) ≤ t := by
      have : (1 : ℝ) / ((m : ℝ) + 1) < t := hm
      exact_mod_cast this.le
    exact ray_segment_mem_interior hconv hx (by positivity) hm' htint
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover
    (fun p : {p : EuclideanSpace ℝ (Fin 3) × ℕ // p.1 ∈ D} => U p.1)
    (fun p => hUopen p.1) hcover
  let M : ℕ := F.sup (fun p => p.1.2)
  set ε : ℝ := 1 / ((M + 1 : ℕ) : ℝ) with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  refine ⟨D.image (fun d => -(ε • d)), Finset.card_image_le, ?_⟩
  intro x hx
  have hxF := hF hx
  simp only [Set.mem_iUnion] at hxF
  obtain ⟨p, hpF, hxp⟩ := hxF
  have hm_le : p.1.2 ≤ M :=
    Finset.le_sup (f := fun q : {q : EuclideanSpace ℝ (Fin 3) × ℕ // q.1 ∈ D} => q.1.2) hpF
  have hε_le : ε ≤ 1 / ((p.1.2 + 1 : ℕ) : ℝ) := by
    rw [hε]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hm_le 1
  have hxint : x + ε • p.1.1 ∈ interior K :=
    ray_segment_mem_interior hconv hx hεpos hε_le hxp
  simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_image]
  refine ⟨-(ε • p.1.1), ⟨p.1.1, p.2, rfl⟩, x + ε • p.1.1, hxint, ?_⟩
  abel

lemma normalize_body {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hint : (interior K).Nonempty) :
    ∃ (a : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (L : Set (EuclideanSpace ℝ (Fin 3))),
      0 < r ∧ Convex ℝ L ∧ IsCompact L ∧
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ L ∧
      (fun x => a + r • x) '' L = K := by
  obtain ⟨a, ha⟩ := hint
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  set r : ℝ := δ / 2 with hr_def
  have hr : 0 < r := by rw [hr_def]; positivity
  let f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    r⁻¹ • (AffineMap.id ℝ (EuclideanSpace ℝ (Fin 3)) - AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) a)
  let g : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) a + r • AffineMap.id ℝ (EuclideanSpace ℝ (Fin 3))
  have hfg : ∀ x, g (f x) = x := fun x => by simp [f, g, smul_smul, hr.ne']
  have hgf : ∀ x, f (g x) = x := fun x => by simp [f, g, smul_smul, hr.ne']
  have hg_eq : ⇑g = fun x => a + r • x := by ext x; simp [g]
  let L : Set (EuclideanSpace ℝ (Fin 3)) := f '' K
  have hLconv : Convex ℝ L := hconv.affine_image f
  have hfcont : Continuous (⇑f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) := by
    have : (⇑f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
        fun x => r⁻¹ • (x - a) := by ext x; simp [f]
    rw [this]
    fun_prop
  have hLcomp : IsCompact L := hcomp.image hfcont
  have hLball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ L := by
    intro x hx
    refine ⟨g x, ?_, hgf x⟩
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, hg_eq]
    have hxnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hnorm : ‖a + r • x - a‖ = r * ‖x‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [hnorm, hr_def]
    nlinarith
  have hgL : (fun x => a + r • x) '' L = K := by
    rw [← hg_eq]
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hfg]
    · intro hy
      exact ⟨f y, ⟨y, hy, rfl⟩, hfg y⟩
  exact ⟨a, r, L, hr, hLconv, hLcomp, hLball, hgL⟩

lemma homothet_cover_of_normalized_image {a : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    {L K : Set (EuclideanSpace ℝ (Fin 3))} (himg : (fun x => a + r • x) '' L = K)
    {T : Finset (EuclideanSpace ℝ (Fin 3))} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hcov : L ⊆ ⋃ t ∈ T, (fun x => t + c • x) '' L) :
    ∃ T' : Finset (EuclideanSpace ℝ (Fin 3) × ℝ), T'.card ≤ T.card ∧
      (∀ p ∈ T', 0 < p.2 ∧ p.2 < 1) ∧
      K ⊆ ⋃ p ∈ T', (fun x => p.1 + p.2 • x) '' K := by
  classical
  refine ⟨T.image (fun t => ((1 - c) • a + r • t, c)), Finset.card_image_le, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨t, _, rfl⟩
    exact ⟨hc0, hc1⟩
  · intro x hx
    rw [← himg] at hx
    obtain ⟨y, hyL, rfl⟩ := hx
    have hyc := hcov hyL
    simp only [Set.mem_iUnion, Set.mem_image] at hyc
    obtain ⟨t, htT, z, hzL, hzy⟩ := hyc
    simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_image]
    refine ⟨((1 - c) • a + r • t, c), ⟨t, htT, rfl⟩, a + r • z, ?_, ?_⟩
    · rw [← himg]; exact ⟨z, hzL, rfl⟩
    · dsimp only
      rw [← hzy, smul_add, smul_add, sub_smul, one_smul, smul_comm c r z]
      abel

theorem main : H1 → H2 → OMA.R_arxiv_2103_10004_R2.H1 := by
  intro h1 h2 K hconv hcomp hint
  obtain ⟨a, r, L, _hr, hLconv, hLcomp, hLball, hgL⟩ := normalize_body hconv hcomp hint
  have hL0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ L := hLball (Metric.mem_closedBall_self zero_le_one)
  have hLint : (interior L).Nonempty :=
    ⟨0, interior_mono hLball
      (Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall
        (Metric.mem_ball_self zero_lt_one))⟩
  have hLtrans : ∃ T : Finset (EuclideanSpace ℝ (Fin 3)), T.card ≤ 8 ∧
      L ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior L := by
    by_cases hpoly : ∃ V : Finset (EuclideanSpace ℝ (Fin 3)),
        V.card ≤ 8 ∧ L = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3)))
    · obtain ⟨V, hVcard, hLV⟩ := hpoly
      exact cover_of_convexHull_finset hLconv hLint hVcard hLV
    · have hD : ∃ D : Finset (EuclideanSpace ℝ (Fin 3)), D.card ≤ 8 ∧
          ∀ x ∈ L, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior L := by
        by_cases hsym : ∀ x ∈ L, -x ∈ L
        · exact h1 L hLconv hLcomp hLball hsym hpoly
        · exact h2 L hLconv hLcomp hLball hsym hpoly
      obtain ⟨D, hDcard, hDillum⟩ := hD
      obtain ⟨T, hTcard, hTcov⟩ := cover_of_illumination hLconv hLcomp hDillum
      exact ⟨T, hTcard.trans hDcard, hTcov⟩
  obtain ⟨T, hTcard, hTcov⟩ := hLtrans
  obtain ⟨c, hc0, hc1, hLhom⟩ := homothet_cover_of_interior_translates hLconv hLcomp hL0 hTcov
  obtain ⟨T', hT'card, hT'rad, hKcov⟩ := homothet_cover_of_normalized_image hgL hc0 hc1 hLhom
  exact ⟨T', by simpa using hT'card.trans hTcard, hT'rad, hKcov⟩

end OMA.R_arxiv_2103_10004_R2_H1_R1
