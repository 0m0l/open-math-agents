import OMAReductions.R_opg_kneser_poulsen_conjecture_R1
import Mathlib

/-!
# Kneser–Poulsen conjecture in dimension at most two

This proves `OMA.R_opg_kneser_poulsen_conjecture_R1.H1`: if `n ≤ 2`, `2 ≤ m`, and
`p, q : Fin m → EuclideanSpace ℝ (Fin n)` satisfy `dist (p i) (p j) ≤ dist (q i) (q j)` for all
`i, j`, then `volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1)`.

## Proof outline
- `n = 0`: every unit ball is `Set.univ`, so both unions coincide.
- `n = 1`: after sorting the indices so `q` is nondecreasing, the measure of the union for `q` is
  `2 + ∑ min 2 (q_{k+1} - q_k)`, while each step of the union for `p` adds at most
  `min 2 |p_{k+1} - p_k| ≤ min 2 (q_{k+1} - q_k)`.
- `n = 2` (Bezdek–Connelly 2002): deduplicate coincident centers so `q` is injective, lift to the
  smooth curve `r i t = ((p i + q i)/2 + (cos t / 2)(p i - q i), (sin t / 2)(p i - q i))` in `ℝ⁴`
  whose squared pairwise distances increase monotonically on `[0, π]`, prove Csikós's derivative
  formula for the 4D union volume on `(0, π]` by decomposing into shifted truncated Voronoi cells
  and applying Fubini + dominated convergence on each 3D Voronoi wall, deduce that the 4D annulus
  volume `V₄(p, √(1+ε)) - V₄(p, 1)` increases from `p` to `q`, and extract `V₂(p, 1) ≤ V₂(q, 1)`
  via polar Fubini and downward continuity of finite measure as `ε → 0⁺`.
-/

namespace OMA.P_opg_kneser_poulsen_conjecture_R1_H1

open MeasureTheory Metric Set Filter
open scoped Topology BigOperators ENNReal

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/- ### Section 1: Dimension 0 and Dimension 1 -/

private lemma kp_dim0 {m : ℕ} (hm : 2 ≤ m) (p q : Fin m → EuclideanSpace ℝ (Fin 0)) :
    volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1) := by
  have hU : ∀ f : Fin m → EuclideanSpace ℝ (Fin 0), (⋃ i, closedBall (f i) 1) = univ := fun f => by
    ext x; simp only [mem_iUnion, mem_closedBall, mem_univ, iff_true]
    exact ⟨⟨0, by omega⟩, by rw [Subsingleton.elim x (f ⟨0, by omega⟩), dist_self]; norm_num⟩
  rw [hU p, hU q]

private lemma measure_Icc_diff_Icc_unit_le (a b : ℝ) :
    volume (Icc (b - 1) (b + 1) \ Icc (a - 1) (a + 1)) ≤ ENNReal.ofReal (min 2 |b - a|) := by
  rcases le_total a b with hab | hba
  · by_cases h2 : b - a ≤ 2
    · have hsub : Icc (b - 1) (b + 1) \ Icc (a - 1) (a + 1) ⊆ Ioc (a + 1) (b + 1) := by
        intro x ⟨⟨h1, h2'⟩, h3⟩
        simp only [mem_Icc, not_and, not_le] at h3
        exact ⟨h3 (by linarith), h2'⟩
      refine (measure_mono hsub).trans ?_
      rw [Real.volume_Ioc, abs_of_nonneg (sub_nonneg.mpr hab), min_eq_right h2]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    · have hsub : Icc (b - 1) (b + 1) \ Icc (a - 1) (a + 1) ⊆ Icc (b - 1) (b + 1) := diff_subset
      refine (measure_mono hsub).trans ?_
      rw [Real.volume_Icc, abs_of_nonneg (sub_nonneg.mpr hab), min_eq_left (by linarith)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  · by_cases h2 : a - b ≤ 2
    · have hsub : Icc (b - 1) (b + 1) \ Icc (a - 1) (a + 1) ⊆ Ico (b - 1) (a - 1) := by
        intro x ⟨⟨h1, h2'⟩, h3⟩
        simp only [mem_Icc, not_and, not_le] at h3
        by_contra hnot
        simp only [mem_Ico, not_and, not_lt] at hnot
        exact absurd (h3 (hnot h1)) (by linarith)
      refine (measure_mono hsub).trans ?_
      rw [Real.volume_Ico, abs_of_nonpos (sub_nonpos.mpr hba), min_eq_right (by linarith)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    · have hsub : Icc (b - 1) (b + 1) \ Icc (a - 1) (a + 1) ⊆ Icc (b - 1) (b + 1) := diff_subset
      refine (measure_mono hsub).trans ?_
      rw [Real.volume_Icc, abs_of_nonpos (sub_nonpos.mpr hba), min_eq_left (by linarith)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))

private lemma measure_union_Icc_sorted : ∀ (k : ℕ) (a : Fin (k + 1) → ℝ), Monotone a →
    volume (⋃ i : Fin (k + 1), Icc (a i - 1) (a i + 1)) =
      ENNReal.ofReal (2 + ∑ i : Fin k, min 2 (a i.succ - a i.castSucc)) := by
  intro k
  induction k with
  | zero =>
    intro a _
    have hU : (⋃ i : Fin 1, Icc (a i - 1) (a i + 1)) = Icc (a 0 - 1) (a 0 + 1) := by
      ext x; simp [Fin.exists_fin_one]
    rw [hU, Real.volume_Icc, Fin.sum_univ_zero, add_zero]
    exact congrArg ENNReal.ofReal (by ring)
  | succ k ih =>
    intro a ha
    let a' : Fin (k + 1) → ℝ := fun i => a i.castSucc
    have ha' : Monotone a' := fun i j hij => ha (Fin.castSucc_le_castSucc_iff.mpr hij)
    let U : Set ℝ := ⋃ i : Fin (k + 1), Icc (a' i - 1) (a' i + 1)
    let I : Set ℝ := Icc (a (Fin.last (k + 1)) - 1) (a (Fin.last (k + 1)) + 1)
    have hsplit : (⋃ i : Fin (k + 2), Icc (a i - 1) (a i + 1)) = U ∪ I := by
      ext x; simp only [U, I, a', mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        refine Fin.lastCases ?_ ?_ i hi
        · intro h; exact Or.inr h
        · intro j h; exact Or.inl ⟨j, h⟩
      · rintro (⟨j, hj⟩ | h)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last (k + 1), h⟩
    have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun _ => measurableSet_Icc
    have hU_upper : ∀ x ∈ U, x ≤ a (Fin.last k).castSucc + 1 := by
      rintro x ⟨_, ⟨j, rfl⟩, hx⟩
      have hle : a j.castSucc ≤ a (Fin.last k).castSucc := ha' (Fin.le_last j)
      linarith [hx.2]
    have hdiff : I \ U =
        if a (Fin.last (k + 1)) - a (Fin.last k).castSucc ≤ 2
        then Ioc (a (Fin.last k).castSucc + 1) (a (Fin.last (k + 1)) + 1)
        else I := by
      have hmon : a (Fin.last k).castSucc ≤ a (Fin.last (k + 1)) :=
        ha (Fin.le_last _)
      split_ifs with h2
      · ext x; simp only [I, mem_diff, mem_Icc, mem_Ioc]
        constructor
        · rintro ⟨⟨_, hx2⟩, hxU⟩
          refine ⟨?_, hx2⟩
          by_contra hle; push Not at hle
          exact hxU (mem_iUnion.mpr ⟨Fin.last k, by linarith, hle⟩)
        · rintro ⟨hx1, hx2⟩
          exact ⟨⟨by linarith, hx2⟩, fun hxU => by linarith [hU_upper x hxU]⟩
      · ext x; simp only [I, mem_diff, mem_Icc]
        constructor
        · exact And.left
        · intro hx; exact ⟨hx, fun hxU => by linarith [hU_upper x hxU]⟩
    have hdiff_vol : volume (I \ U) =
        ENNReal.ofReal (min 2 (a (Fin.last (k + 1)) - a (Fin.last k).castSucc)) := by
      rw [hdiff]
      split_ifs with h2
      · rw [Real.volume_Ioc, min_eq_right h2]
        exact congrArg ENNReal.ofReal (by ring)
      · rw [Real.volume_Icc, min_eq_left (by linarith)]
        exact congrArg ENNReal.ofReal (by ring)
    have hdisj : Disjoint U (I \ U) := disjoint_sdiff_self_right
    have hunion : U ∪ I = U ∪ (I \ U) := (union_diff_self).symm
    rw [hsplit, hunion, measure_union hdisj (measurableSet_Icc.diff hU_meas), ih a' ha', hdiff_vol]
    have hsum_nn : 0 ≤ 2 + ∑ i : Fin k, min 2 (a' i.succ - a' i.castSucc) := by
      have : ∀ i : Fin k, 0 ≤ min 2 (a' i.succ - a' i.castSucc) := fun i =>
        le_min (by norm_num) (sub_nonneg.mpr (ha' (Fin.castSucc_le_succ i)))
      linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => this i)]
    have hlast_nn : 0 ≤ min 2 (a (Fin.last (k + 1)) - a (Fin.last k).castSucc) :=
      le_min (by norm_num) (sub_nonneg.mpr (ha (Fin.le_last _)))
    rw [← ENNReal.ofReal_add hsum_nn hlast_nn, Fin.sum_univ_castSucc]
    congr 1; simp only [a', Fin.succ_castSucc, Fin.succ_last]; ring

private lemma measure_union_Icc_upper : ∀ (k : ℕ) (a : Fin (k + 1) → ℝ),
    volume (⋃ i : Fin (k + 1), Icc (a i - 1) (a i + 1)) ≤
      ENNReal.ofReal (2 + ∑ i : Fin k, min 2 |a i.succ - a i.castSucc|) := by
  intro k
  induction k with
  | zero =>
    intro a
    have hU : (⋃ i : Fin 1, Icc (a i - 1) (a i + 1)) = Icc (a 0 - 1) (a 0 + 1) := by
      ext x; simp [Fin.exists_fin_one]
    rw [hU, Real.volume_Icc, Fin.sum_univ_zero, add_zero]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  | succ k ih =>
    intro a
    let a' : Fin (k + 1) → ℝ := fun i => a i.castSucc
    let U : Set ℝ := ⋃ i : Fin (k + 1), Icc (a' i - 1) (a' i + 1)
    let I : Set ℝ := Icc (a (Fin.last (k + 1)) - 1) (a (Fin.last (k + 1)) + 1)
    have hsplit : (⋃ i : Fin (k + 2), Icc (a i - 1) (a i + 1)) = U ∪ (I \ U) := by
      rw [union_diff_self]; ext x; simp only [U, I, a', mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        refine Fin.lastCases ?_ ?_ i hi
        · exact Or.inr
        · intro j h; exact Or.inl ⟨j, h⟩
      · rintro (⟨j, hj⟩ | h)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last (k + 1), h⟩
    have hsub : I \ U ⊆ I \ Icc (a (Fin.last k).castSucc - 1) (a (Fin.last k).castSucc + 1) := by
      intro x ⟨hxI, hxU⟩
      exact ⟨hxI, fun h => hxU (mem_iUnion.mpr ⟨Fin.last k, h⟩)⟩
    have hvol_step : volume (I \ U) ≤
        ENNReal.ofReal (min 2 |a (Fin.last (k + 1)) - a (Fin.last k).castSucc|) :=
      (measure_mono hsub).trans (measure_Icc_diff_Icc_unit_le _ _)
    have hsum_nn : 0 ≤ 2 + ∑ i : Fin k, min 2 |a' i.succ - a' i.castSucc| := by
      have : ∀ i : Fin k, 0 ≤ min 2 |a' i.succ - a' i.castSucc| := fun i =>
        le_min (by norm_num) (abs_nonneg _)
      linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => this i)]
    have hlast_nn : 0 ≤ min 2 |a (Fin.last (k + 1)) - a (Fin.last k).castSucc| :=
      le_min (by norm_num) (abs_nonneg _)
    calc volume (⋃ i : Fin (k + 2), Icc (a i - 1) (a i + 1))
        = volume (U ∪ (I \ U)) := by rw [hsplit]
      _ ≤ volume U + volume (I \ U) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 + ∑ i : Fin k, min 2 |a' i.succ - a' i.castSucc|) +
          ENNReal.ofReal (min 2 |a (Fin.last (k + 1)) - a (Fin.last k).castSucc|) :=
          add_le_add (ih a') hvol_step
      _ = ENNReal.ofReal (2 + ∑ i : Fin (k + 1), min 2 |a i.succ - a i.castSucc|) := by
          rw [← ENNReal.ofReal_add hsum_nn hlast_nn, Fin.sum_univ_castSucc]
          congr 1; simp only [a', Fin.succ_castSucc, Fin.succ_last]; ring

private lemma kp_dim1 {m : ℕ} (hm : 2 ≤ m) (p q : Fin m → E1)
    (hpq : ∀ i j, dist (p i) (p j) ≤ dist (q i) (q j)) :
    volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  let e1 : E1 ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun x => x 0
      invFun := fun r => WithLp.toLp 2 (fun _ => r)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by ext i; fin_cases i; rfl
      right_inv := fun _ => rfl
      norm_map' := fun x => by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
          Real.norm_eq_abs, abs_abs]; rfl }
  have hmp : MeasurePreserving e1 volume volume := e1.measurePreserving
  have hball : ∀ f : Fin (k + 1) → E1,
      e1 ⁻¹' (⋃ i, Icc (f i 0 - 1) (f i 0 + 1)) = ⋃ i, closedBall (f i) 1 := fun f => by
    ext x; simp only [mem_preimage, mem_iUnion, mem_Icc, mem_closedBall]
    refine exists_congr fun i => ?_
    have hd : dist x (f i) = |x 0 - f i 0| := by
      rw [← e1.isometry.dist_eq x (f i), Real.dist_eq]; rfl
    have he1 : e1 x = x 0 := rfl
    rw [hd, he1, abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← hball p, ← hball q,
    hmp.measure_preimage (MeasurableSet.iUnion fun _ => measurableSet_Icc).nullMeasurableSet,
    hmp.measure_preimage (MeasurableSet.iUnion fun _ => measurableSet_Icc).nullMeasurableSet]
  let σ : Fin (k + 1) ≃ Fin (k + 1) := Tuple.sort (fun i => q i 0)
  have hreidx : ∀ f : Fin (k + 1) → ℝ, (⋃ i, Icc (f i - 1) (f i + 1)) =
      ⋃ i, Icc (f (σ i) - 1) (f (σ i) + 1) := fun f => by
    ext x; simp only [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨σ i, hi⟩⟩
  rw [hreidx (fun i => p i 0), hreidx (fun i => q i 0)]
  have hq_mon : Monotone (fun i => q (σ i) 0) := Tuple.monotone_sort (fun i => q i 0)
  rw [measure_union_Icc_sorted k (fun i => q (σ i) 0) hq_mon]
  refine (measure_union_Icc_upper k (fun i => p (σ i) 0)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  gcongr with i
  have hdist := hpq (σ i.succ) (σ i.castSucc)
  have h1 : dist (p (σ i.succ)) (p (σ i.castSucc)) = |p (σ i.succ) 0 - p (σ i.castSucc) 0| := by
    rw [← e1.isometry.dist_eq, Real.dist_eq]; rfl
  have h2 : dist (q (σ i.succ)) (q (σ i.castSucc)) = |q (σ i.succ) 0 - q (σ i.castSucc) 0| := by
    rw [← e1.isometry.dist_eq, Real.dist_eq]; rfl
  rw [h1, h2] at hdist
  have hnn : 0 ≤ q (σ i.succ) 0 - q (σ i.castSucc) 0 :=
    sub_nonneg.mpr (hq_mon (Fin.castSucc_le_succ i))
  rwa [abs_of_nonneg hnn] at hdist

/- ### Section 2: Dimension 2/4 Measure-Preserving Isometries and Polar Fubini -/

private noncomputable def lift24 : WithLp 2 (E2 × E2) ≃ₗᵢ[ℝ] E4 where
  toFun z := WithLp.toLp 2 ![z.ofLp.1 0, z.ofLp.1 1, z.ofLp.2 0, z.ofLp.2 1]
  invFun w := WithLp.toLp 2 (WithLp.toLp 2 ![w 0, w 1], WithLp.toLp 2 ![w 2, w 3])
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv z := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
  right_inv w := by ext i; fin_cases i <;> rfl
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
    rw [← one_div, ← Real.sqrt_eq_rpow, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    congr 1; simp only [Real.norm_eq_abs, sq_abs]
    change z.ofLp.1 0 ^ 2 + z.ofLp.1 1 ^ 2 + z.ofLp.2 0 ^ 2 + z.ofLp.2 1 ^ 2 =
      z.ofLp.1 0 ^ 2 + z.ofLp.1 1 ^ 2 + (z.ofLp.2 0 ^ 2 + z.ofLp.2 1 ^ 2)
    ring

private def liftPair (x y : E2) : E4 :=
  WithLp.toLp 2 ![x 0, x 1, y 0, y 1]

private lemma measurePreserving_liftPair :
    MeasurePreserving (fun p : E2 × E2 => liftPair p.1 p.2) (volume.prod volume) volume := by
  have h : (fun p : E2 × E2 => liftPair p.1 p.2) = fun p => lift24 (WithLp.toLp 2 p) := rfl
  rw [h]
  exact lift24.measurePreserving.comp (WithLp.volume_preserving_toLp E2 E2)

private lemma dist_sq_liftPair (x1 y1 x2 y2 : E2) :
    dist (liftPair x1 y1) (liftPair x2 y2) ^ 2 = dist x1 x2 ^ 2 + dist y1 y2 ^ 2 := by
  simp only [dist_eq_norm, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [liftPair, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private noncomputable def e2ToProd : E2 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun x := WithLp.toLp 2 (x 0, x 1)
  invFun z := WithLp.toLp 2 ![z.ofLp.1, z.ofLp.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [← one_div, ← Real.sqrt_eq_rpow]; rfl

private noncomputable def e2ToProdMeas : E2 ≃ᵐ ℝ × ℝ :=
  e2ToProd.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm

private lemma measurePreserving_e2ToProd :
    MeasurePreserving e2ToProdMeas volume (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp ℝ ℝ).comp e2ToProd.measurePreserving

private lemma polar_integral_ball_E2 {R : ℝ} (hR : 0 < R) (g : ℝ → ℝ) (hg : Measurable g) :
    ∫ y in closedBall (0 : E2) R, g (‖y‖ ^ 2) =
      Real.pi * ∫ u in Ioo 0 (R ^ 2), g u := by
  have h1 : ∫ y in closedBall (0 : E2) R, g (‖y‖ ^ 2) =
      ∫ y : E2, (closedBall (0 : E2) R).indicator (fun y => g (‖y‖ ^ 2)) y :=
    (integral_indicator measurableSet_closedBall).symm
  rw [h1]
  have hnorm : ∀ y : E2, ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := fun y => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  have hmem : ∀ y : E2, y ∈ closedBall (0 : E2) R ↔ (y 0) ^ 2 + (y 1) ^ 2 ≤ R ^ 2 := fun y => by
    rw [mem_closedBall, dist_zero_right, ← hnorm y]
    constructor
    · intro h; nlinarith [norm_nonneg y]
    · intro h; nlinarith [norm_nonneg y]
  let F : ℝ × ℝ → ℝ := fun z => if z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 then g (z.1 ^ 2 + z.2 ^ 2) else 0
  have heq_ind : (fun y : E2 => (closedBall (0 : E2) R).indicator (fun y => g (‖y‖ ^ 2)) y) =
      fun y => F (y 0, y 1) := by
    ext y; simp only [indicator, F, hmem y, hnorm y]
  rw [heq_ind]
  have h2 : ∫ y : E2, F (y 0, y 1) = ∫ z : ℝ × ℝ, F z :=
    measurePreserving_e2ToProd.integral_comp' F
  rw [h2, ← integral_comp_polarCoord_symm F]
  have hpol : ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
      p.1 • F (polarCoord.symm p) =
        if p.1 < R then p.1 * g (p.1 ^ 2) else if p.1 = R then p.1 * g (p.1 ^ 2) else 0 := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have := Real.cos_sq_add_sin_sq p.2; nlinarith
    simp only [polarCoord_symm_apply, F, hsq, smul_eq_mul]
    by_cases hlt : p.1 < R
    · have hle : p.1 ^ 2 ≤ R ^ 2 := by nlinarith
      simp [hlt, hle]
    · by_cases heq : p.1 = R
      · subst heq; simp
      · have hgt : R ^ 2 < p.1 ^ 2 := by
          have : R < p.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          nlinarith
        simp [hlt, heq, not_le.mpr hgt]
  have hae : (fun p : ℝ × ℝ => p.1 • F (polarCoord.symm p)) =ᵐ[volume.restrict polarCoord.target]
      fun p : ℝ × ℝ => (Ioo 0 R).indicator (fun r => r * g (r ^ 2)) p.1 := by
    have hzero : volume ({p : ℝ × ℝ | p.1 = R}) = 0 := by
      have : {p : ℝ × ℝ | p.1 = R} = ({R} : Set ℝ) ×ˢ univ := by ext ⟨a, b⟩; simp
      rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hzero)] with p hp hne
    rw [hpol p hp]
    have hp1 : 0 < p.1 := hp.1
    have hne' : p.1 ≠ R := hne
    by_cases hlt : p.1 < R
    · simp [hlt, hne', indicator_of_mem (show p.1 ∈ Ioo 0 R from ⟨hp1, hlt⟩)]
    · simp [hlt, hne', indicator_of_notMem (show p.1 ∉ Ioo 0 R from fun h => hlt h.2)]
  rw [integral_congr_ae hae]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmul : ∫ a : ℝ × ℝ, (Ioo 0 R).indicator (fun r => r * g (r ^ 2)) a.1
      ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) =
      (∫ r in Ioi 0, (Ioo 0 R).indicator (fun r => r * g (r ^ 2)) r) *
      (∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    simpa [mul_one] using integral_prod_mul
      (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Ioo (-Real.pi) Real.pi))
      (fun r => (Ioo 0 R).indicator (fun r => r * g (r ^ 2)) r) (fun _ : ℝ => (1 : ℝ))
  rw [hmul]
  have hlen : (∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [integral_const, Measure.real_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    simp only [smul_eq_mul, mul_one]; ring
  rw [hlen, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self]
  -- Change of variables u = r^2 on Ioo 0 R
  have hcov : ∫ u in Ioo 0 (R ^ 2), g u = ∫ r in Ioo 0 R, (2 * r) * g (r ^ 2) := by
    have himg : (fun r : ℝ => r ^ 2) '' Ioo 0 R = Ioo 0 (R ^ 2) := by
      ext u; simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨r, ⟨hr0, hrR⟩, rfl⟩; exact ⟨sq_pos_of_pos hr0, by nlinarith⟩
      · rintro ⟨hu0, huR⟩
        refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩
        have h1 : Real.sqrt u ^ 2 < R ^ 2 := by rw [Real.sq_sqrt hu0.le]; exact huR
        nlinarith [Real.sqrt_nonneg u]
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun r _ => (hasDerivAt_pow 2 r).hasDerivWithinAt)
      (fun r₁ hr₁ r₂ hr₂ h => by nlinarith [hr₁.1, hr₂.1])]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    simp only [Nat.cast_ofNat, smul_eq_mul]
    rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, abs_of_pos (by linarith [hr.1] : 0 < 2 * r)]
  rw [hcov, mul_comm _ (2 * Real.pi), ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring

private noncomputable def V2 {m : ℕ} (p : Fin m → E2) (R : ℝ) : ℝ :=
  (volume (⋃ i, closedBall (p i) R)).toReal

private noncomputable def V4 {m : ℕ} (c : Fin m → E4) (R : ℝ) : ℝ :=
  (volume (⋃ i, closedBall (c i) R)).toReal

private lemma V4_lift_eq_polar {m : ℕ} (p : Fin m → E2) {R : ℝ} (hR : 0 < R) :
    V4 (fun i => liftPair (p i) 0) R = Real.pi * ∫ u in Ioo 0 (R ^ 2), V2 p (Real.sqrt u) := by
  let S : Set E4 := ⋃ i, closedBall (liftPair (p i) 0) R
  let T : Set (E2 × E2) := (fun z : E2 × E2 => liftPair z.1 z.2) ⁻¹' S
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun _ => measurableSet_closedBall
  have hvol : volume S = (volume.prod volume) T :=
    (measurePreserving_liftPair.measure_preimage hS_meas.nullMeasurableSet).symm
  have hT_meas : MeasurableSet T := hS_meas.preimage measurePreserving_liftPair.measurable
  have hprod : (volume.prod volume) T = ∫⁻ y : E2, volume {x : E2 | (x, y) ∈ T} :=
    Measure.prod_apply_symm hT_meas
  have hslice : ∀ y : E2, {x : E2 | (x, y) ∈ T} =
      if ‖y‖ ≤ R then ⋃ i, closedBall (p i) (Real.sqrt (R ^ 2 - ‖y‖ ^ 2)) else ∅ := fun y => by
    ext x
    simp only [T, S, mem_ofPred_eq, mem_preimage, mem_iUnion, mem_closedBall]
    split_ifs with hy
    · simp only [mem_iUnion, mem_closedBall]
      refine exists_congr fun i => ?_
      have hsq := dist_sq_liftPair x y (p i) 0
      rw [dist_zero_right] at hsq
      have hnn : 0 ≤ R ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
      constructor
      · intro h
        have hle : dist x (p i) ^ 2 ≤ R ^ 2 - ‖y‖ ^ 2 := by nlinarith [dist_nonneg (x := liftPair x y) (y := liftPair (p i) 0)]
        exact Real.le_sqrt_of_sq_le hle
      · intro h
        have hle : dist x (p i) ^ 2 ≤ R ^ 2 - ‖y‖ ^ 2 := by
          have := Real.sq_sqrt hnn
          nlinarith [dist_nonneg (x := x) (y := p i), Real.sqrt_nonneg (R ^ 2 - ‖y‖ ^ 2)]
        have hle2 : dist (liftPair x y) (liftPair (p i) 0) ^ 2 ≤ R ^ 2 := by linarith
        nlinarith [dist_nonneg (x := liftPair x y) (y := liftPair (p i) 0)]
    · simp only [mem_empty_iff_false, iff_false, not_exists, not_le]
      intro i
      have hsq := dist_sq_liftPair x y (p i) 0
      rw [dist_zero_right] at hsq
      have hgt : R ^ 2 < ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
      nlinarith [dist_nonneg (x := liftPair x y) (y := liftPair (p i) 0), sq_nonneg (dist x (p i))]
  have hfin_slice : ∀ y : E2, volume {x : E2 | (x, y) ∈ T} ≠ ⊤ := fun y => by
    rw [hslice y]; split_ifs
    · exact ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun i _ => measure_closedBall_lt_top).ne
        (measure_iUnion_fintype_le _ _)
    · simp
  have hfin_S : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun i _ => measure_closedBall_lt_top).ne
      (measure_iUnion_fintype_le _ _)
  have hV2_mon : Monotone (fun r : ℝ => V2 p r) := fun r1 r2 hr => by
    apply ENNReal.toReal_mono
    · exact ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun i _ => measure_closedBall_lt_top).ne
        (measure_iUnion_fintype_le _ _)
    · exact measure_mono (iUnion_mono fun i => closedBall_subset_closedBall hr)
  have hV2_meas : Measurable (fun u : ℝ => V2 p (Real.sqrt (R ^ 2 - u))) :=
    hV2_mon.measurable.comp (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id))
  have htoReal : V4 (fun i => liftPair (p i) 0) R =
      ∫ y in closedBall (0 : E2) R, V2 p (Real.sqrt (R ^ 2 - ‖y‖ ^ 2)) := by
    unfold V4
    rw [hvol, hprod]
    have hEq : (fun y : E2 => volume {x : E2 | (x, y) ∈ T}) =
        fun y => (closedBall (0 : E2) R).indicator
          (fun y => ENNReal.ofReal (V2 p (Real.sqrt (R ^ 2 - ‖y‖ ^ 2)))) y := by
      ext y; rw [hslice y]
      by_cases hy : ‖y‖ ≤ R
      · have hy' : y ∈ closedBall (0 : E2) R := by rwa [mem_closedBall, dist_zero_right]
        rw [if_pos hy, indicator_of_mem hy']
        unfold V2
        rw [ENNReal.ofReal_toReal]
        exact ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun i _ => measure_closedBall_lt_top).ne
          (measure_iUnion_fintype_le _ _)
      · have hy' : y ∉ closedBall (0 : E2) R := by rwa [mem_closedBall, dist_zero_right]
        rw [if_neg hy, indicator_of_notMem hy', measure_empty]
    rw [hEq, lintegral_indicator measurableSet_closedBall]
    symm
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (hV2_meas.comp (continuous_norm.measurable.pow_const 2)).aestronglyMeasurable
  rw [htoReal, polar_integral_ball_E2 hR (fun u => V2 p (Real.sqrt (R ^ 2 - u))) hV2_meas]
  congr 1
  -- Reflect u ↦ R^2 - u on Ioo 0 (R^2)
  have hrefl : ∫ u in Ioo 0 (R ^ 2), V2 p (Real.sqrt (R ^ 2 - u)) =
      ∫ u in Ioo 0 (R ^ 2), V2 p (Real.sqrt u) := by
    have := MeasureTheory.integral_sub_left_eq_self
      (fun u => (Ioo 0 (R ^ 2)).indicator (fun t => V2 p (Real.sqrt t)) u) volume (R ^ 2)
    rw [integral_indicator measurableSet_Ioo] at this
    rw [← this, ← integral_indicator measurableSet_Ioo]
    congr 1; ext u
    by_cases hu : u ∈ Ioo 0 (R ^ 2)
    · have hu' : R ^ 2 - u ∈ Ioo 0 (R ^ 2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simp [indicator_of_mem hu, indicator_of_mem hu']
    · have hu' : R ^ 2 - u ∉ Ioo 0 (R ^ 2) := fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [indicator_of_notMem hu, indicator_of_notMem hu']
  exact hrefl

/- ### Section 3: Orthonormal Frames on `E4`, Bad-Set `O(h²)` Bound, and Single-Cell Derivative -/

private noncomputable def perpBasis (u : E4) (hu : ‖u‖ = 1) :
    OrthonormalBasis (Fin 3) ℝ ((Submodule.span ℝ ({u} : Set E4))ᗮ) := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hdimS : Module.finrank ℝ (Submodule.span ℝ ({u} : Set E4)) = 1 := finrank_span_singleton hu0
  have hdimP : Module.finrank ℝ ((Submodule.span ℝ ({u} : Set E4))ᗮ) = 3 := by
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u} : Set E4))
    rw [hdimS, finrank_euclideanSpace_fin] at h; omega
  exact (stdOrthonormalBasis ℝ ((Submodule.span ℝ ({u} : Set E4))ᗮ)).reindex
    (Fintype.equivOfCardEq (by simp [hdimP]))

private lemma perpBasis_inner_u {u : E4} (hu : ‖u‖ = 1) (k : Fin 3) :
    inner ℝ (perpBasis u hu k : E4) u = 0 := by
  have hmem := (perpBasis u hu k).2
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
  exact hmem

private lemma perpBasis_inner_self {u : E4} (hu : ‖u‖ = 1) (k l : Fin 3) :
    inner ℝ (perpBasis u hu k : E4) (perpBasis u hu l : E4) = if k = l then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (perpBasis u hu).orthonormal k l
  simpa using h

private noncomputable def frameE4_signed (u : E4) (hu : ‖u‖ = 1) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) : WithLp 2 (E3 × ℝ) ≃ₗᵢ[ℝ] E4 := by
  let b := perpBasis u hu
  have hsgn2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> ring
  have hu_in : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  refine
    { toFun := fun p => (∑ k : Fin 3, p.ofLp.1 k • (b k : E4)) + (sgn * p.ofLp.2) • u
      invFun := fun x =>
        WithLp.toLp 2 (WithLp.toLp 2 (fun k : Fin 3 => inner ℝ (b k : E4) x), sgn * inner ℝ u x)
      map_add' := fun p q => by
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_smul,
          Finset.sum_add_distrib, mul_add]; abel
      map_smul' := fun r p => by
        simp only [RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
          smul_eq_mul, smul_add, Finset.smul_sum, smul_smul]
        congr 2; ring
      left_inv := fun p => by
        apply WithLp.ofLp_injective; apply Prod.ext
        · ext j
          simp only [b, inner_add_right, inner_sum, inner_smul_right,
            perpBasis_inner_self hu, perpBasis_inner_u hu, mul_zero, add_zero,
            mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        · simp only [b, inner_add_right, inner_sum, inner_smul_right]
          have h0 : ∀ k : Fin 3, inner ℝ u (perpBasis u hu k : E4) = 0 := fun k => by
            rw [real_inner_comm]; exact perpBasis_inner_u hu k
          simp only [h0, mul_zero, Finset.sum_const_zero, zero_add, hu_in, mul_one]
          show sgn * (sgn * p.ofLp.2) = p.ofLp.2; rcases hsgn with rfl | rfl <;> ring
      right_inv := fun x => by
        set y : E4 := (∑ k : Fin 3, inner ℝ (b k : E4) x • (b k : E4)) + (sgn * (sgn * inner ℝ u x)) • u
        have hdiff_u : inner ℝ u (x - y) = 0 := by
          simp only [y, b, inner_sub_right, inner_add_right, inner_sum, inner_smul_right]
          have h0 : ∀ k : Fin 3, inner ℝ u (perpBasis u hu k : E4) = 0 := fun k => by
            rw [real_inner_comm]; exact perpBasis_inner_u hu k
          simp only [h0, mul_zero, Finset.sum_const_zero, zero_add, hu_in, mul_one]
          rcases hsgn with rfl | rfl <;> ring
        have hmemP : x - y ∈ (Submodule.span ℝ ({u} : Set E4))ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; exact hdiff_u
        have hrepr : ∀ k : Fin 3, inner ℝ (b k : E4) (x - y) = 0 := fun k => by
          simp only [y, b, inner_sub_right, inner_add_right, inner_sum, inner_smul_right,
            perpBasis_inner_self hu, perpBasis_inner_u hu, mul_zero, add_zero,
            mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
        have hzero : (⟨x - y, hmemP⟩ : (Submodule.span ℝ ({u} : Set E4))ᗮ) = 0 := by
          apply b.repr.injective
          ext k
          rw [map_zero, PiLp.zero_apply, b.repr_apply_apply]
          exact hrepr k
        have hxy : x - y = 0 := congrArg Subtype.val hzero
        exact (sub_eq_zero.mp hxy).symm
      norm_map' := fun p => by
        have hsq : ‖(∑ k : Fin 3, p.ofLp.1 k • (b k : E4)) + (sgn * p.ofLp.2) • u‖ ^ 2 =
            ‖p‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
          have hcross1 : inner ℝ (∑ k : Fin 3, p.ofLp.1 k • (b k : E4)) ((sgn * p.ofLp.2) • u) = 0 := by
            rw [sum_inner]
            simp only [b, inner_smul_left, inner_smul_right, conj_trivial, perpBasis_inner_u hu,
              mul_zero, Finset.sum_const_zero]
          have hcross2 : inner ℝ ((sgn * p.ofLp.2) • u) (∑ k : Fin 3, p.ofLp.1 k • (b k : E4)) = 0 := by
            rw [real_inner_comm]; exact hcross1
          have h1 : inner ℝ (∑ k : Fin 3, p.ofLp.1 k • (b k : E4))
              (∑ k : Fin 3, p.ofLp.1 k • (b k : E4)) = ∑ k : Fin 3, (p.ofLp.1 k) ^ 2 := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [inner_smul_left, inner_sum]; simp only [b, conj_trivial, inner_smul_right,
              perpBasis_inner_self hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte]; ring
          have h2 : inner ℝ ((sgn * p.ofLp.2) • u) ((sgn * p.ofLp.2) • u) = (p.ofLp.2) ^ 2 := by
            rw [inner_smul_left, inner_smul_right, hu_in]; simp only [conj_trivial]; nlinarith [hsgn2]
          rw [hcross1, hcross2, h1, h2, add_zero, zero_add]
          rw [WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
          rw [← one_div, ← Real.sqrt_eq_rpow,
            Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
            EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          simp only [Real.norm_eq_abs, sq_abs]; rfl
        have hnn1 : 0 ≤ ‖(∑ k : Fin 3, p.ofLp.1 k • (b k : E4)) + (sgn * p.ofLp.2) • u‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖p‖ := norm_nonneg _
        show ‖(∑ k : Fin 3, p.ofLp.1 k • (b k : E4)) + (sgn * p.ofLp.2) • u‖ = ‖p‖
        nlinarith }

private noncomputable def frameMap (u : E4) (hu : ‖u‖ = 1) (sgn a : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) : E3 × ℝ ≃ᵐ E4 :=
  ((MeasurableEquiv.refl E3).prodCongr (MeasurableEquiv.addRight a)).trans
    ((MeasurableEquiv.toLp 2 (E3 × ℝ)).trans (frameE4_signed u hu sgn hsgn).toMeasurableEquiv)

private lemma frameMap_apply (u : E4) (hu : ‖u‖ = 1) (sgn a : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (z : E3) (s : ℝ) :
    frameMap u hu sgn a hsgn (z, s) =
      ((∑ k : Fin 3, z k • (perpBasis u hu k : E4)) + (sgn * a) • u) + s • (sgn • u) := by
  change (∑ k : Fin 3, z k • (perpBasis u hu k : E4)) + (sgn * (s + a)) • u = _
  rw [mul_add, add_smul, smul_smul, mul_comm sgn s]; abel

private lemma measurePreserving_frameMap (u : E4) (hu : ‖u‖ = 1) (sgn a : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    MeasurePreserving (frameMap u hu sgn a hsgn) (volume.prod volume) volume := by
  have h1 : MeasurePreserving ((MeasurableEquiv.refl E3).prodCongr (MeasurableEquiv.addRight a))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume a)
  exact ((frameE4_signed u hu sgn hsgn).measurePreserving.comp
    (WithLp.volume_preserving_toLp E3 ℝ)).comp h1

private lemma frameMap_norm_sq (u : E4) (hu : ‖u‖ = 1) (sgn a : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (z : E3) (s : ℝ) :
    ‖frameMap u hu sgn a hsgn (z, s)‖ ^ 2 = ‖z‖ ^ 2 + (s + a) ^ 2 := by
  have h1 : frameMap u hu sgn a hsgn (z, s) = frameE4_signed u hu sgn hsgn (WithLp.toLp 2 (z, s + a)) := rfl
  rw [h1, LinearIsometryEquiv.norm_map,
    WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
  rw [← one_div, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), Real.norm_eq_abs, sq_abs]; rfl

private lemma frameMap_inner_u (u : E4) (hu : ‖u‖ = 1) (sgn a : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (z : E3) (s : ℝ) :
    inner ℝ (frameMap u hu sgn a hsgn (z, s)) (sgn • u) = s + a := by
  have hsgn2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> ring
  have hu_in : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [frameMap_apply, inner_add_left, inner_add_left, sum_inner]
  simp only [inner_smul_left, inner_smul_right, conj_trivial, perpBasis_inner_u hu,
    mul_zero, Finset.sum_const_zero, zero_add, hu_in, mul_one]
  rcases hsgn with rfl | rfl <;> ring

/- ### Bad-set `O(ε²)` bound for a pair of Voronoi hyperplanes -/

private lemma bad_pair_measure_le {v1 v2 : E4} (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) (hne : v1 ≠ v2)
    {R : ℝ} (hR : 0 < R) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      volume {u : E4 | ‖u‖ ≤ R ∧ |inner ℝ u v1 - ‖v1‖ ^ 2 / 2| ≤ ε ∧
        |inner ℝ u v2 - ‖v2‖ ^ 2 / 2| ≤ ε} ≤ ENNReal.ofReal (C * ε ^ 2) := by
  by_cases hdep : ∃ t : ℝ, v2 = t • v1
  · obtain ⟨t, rfl⟩ := hdep
    have ht0 : t ≠ 0 := fun h => hv2 (by rw [h, zero_smul])
    have ht1 : t ≠ 1 := fun h => hne (by rw [h, one_smul])
    have hnorm_pos : 0 < ‖v1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv1)
    have hgap_pos : 0 < |t * (1 - t)| * (‖v1‖ ^ 2 / 2) :=
      mul_pos (abs_pos.mpr (mul_ne_zero ht0 (sub_ne_zero.mpr ht1.symm))) (by linarith)
    refine ⟨|t * (1 - t)| * (‖v1‖ ^ 2 / 2) / (2 * (1 + |t|)),
      div_pos hgap_pos (by linarith [abs_nonneg t]), 0, le_refl 0, fun ε hε hεlt => ?_⟩
    have hemp : {u : E4 | ‖u‖ ≤ R ∧ |inner ℝ u v1 - ‖v1‖ ^ 2 / 2| ≤ ε ∧
        |inner ℝ u (t • v1) - ‖t • v1‖ ^ 2 / 2| ≤ ε} = ∅ := by
      ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨_, h1, h2⟩
      have hnorm_t : ‖t • v1‖ ^ 2 = t ^ 2 * ‖v1‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hdiff : t * (inner ℝ u v1 - ‖v1‖ ^ 2 / 2) - (inner ℝ u (t • v1) - ‖t • v1‖ ^ 2 / 2) =
          t * (t - 1) * (‖v1‖ ^ 2 / 2) := by
        rw [inner_smul_right, hnorm_t]; ring
      have habs : |t * (1 - t)| * (‖v1‖ ^ 2 / 2) ≤ (1 + |t|) * ε := by
        have h1' : |t * (inner ℝ u v1 - ‖v1‖ ^ 2 / 2)| ≤ |t| * ε := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
        have htri := abs_sub (t * (inner ℝ u v1 - ‖v1‖ ^ 2 / 2)) (inner ℝ u (t • v1) - ‖t • v1‖ ^ 2 / 2)
        have hsym : |t * (t - 1) * (‖v1‖ ^ 2 / 2)| = |t * (1 - t)| * (‖v1‖ ^ 2 / 2) := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < ‖v1‖ ^ 2 / 2),
            show t * (t - 1) = -(t * (1 - t)) by ring, abs_neg]
        rw [hdiff, hsym] at htri
        linarith
      have hlt : (1 + |t|) * ε < |t * (1 - t)| * (‖v1‖ ^ 2 / 2) := by
        have hpos : 0 < 1 + |t| := by linarith [abs_nonneg t]
        have hmul := (lt_div_iff₀ (by linarith : 0 < 2 * (1 + |t|))).mp hεlt
        linarith
      linarith
    rw [hemp, measure_empty]; simp
  · -- Linearly independent: Gram-Schmidt to an orthonormal basis of E4
    let e1 : E4 := ‖v1‖⁻¹ • v1
    have he1 : ‖e1‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hv1),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv1)]
    let α : ℝ := inner ℝ v2 e1
    let w2 : E4 := v2 - α • e1
    have hw2 : w2 ≠ 0 := by
      intro h; apply hdep
      refine ⟨α * ‖v1‖⁻¹, ?_⟩
      have h1 : v2 = α • e1 := sub_eq_zero.mp h
      rw [h1, smul_smul]
    let e2 : E4 := ‖w2‖⁻¹ • w2
    have he2 : ‖e2‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hw2),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw2)]
    have he12 : inner ℝ e1 e2 = 0 := by
      simp only [e2, w2, α, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, he1,
        one_pow, mul_one]
      rw [real_inner_comm e1 v2, sub_self, mul_zero]
    -- Extend {e1, e2} to an orthonormal basis of E4
    let S2 : Submodule ℝ E4 := Submodule.span ℝ ({e1, e2} : Set E4)
    have hli12 : LinearIndependent ℝ ![e1, e2] := by
      refine Orthonormal.linearIndependent ?_
      rw [orthonormal_iff_ite]; intro i j
      fin_cases i <;> fin_cases j <;> simp [he1, he2, he12, real_inner_comm e1 e2]
    have hdimS2 : Module.finrank ℝ S2 = 2 := by
      have hrange : Set.range ![e1, e2] = ({e1, e2} : Set E4) := by
        ext x; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
      have hspan : S2 = Submodule.span ℝ (Set.range ![e1, e2]) := congrArg (Submodule.span ℝ) hrange.symm
      rw [hspan, finrank_span_eq_card hli12, Fintype.card_fin]
    have hdimP2 : Module.finrank ℝ (S2ᗮ) = 2 := by
      have h := Submodule.finrank_add_finrank_orthogonal S2
      rw [hdimS2, finrank_euclideanSpace_fin] at h; omega
    let bP2 : OrthonormalBasis (Fin 2) ℝ (S2ᗮ) :=
      (stdOrthonormalBasis ℝ (S2ᗮ)).reindex (Fintype.equivOfCardEq (by simp [hdimP2]))
    let evec : Fin 4 → E4 := ![e1, e2, (bP2 0 : E4), (bP2 1 : E4)]
    have horth : Orthonormal ℝ evec := by
      have hP_e1' : ∀ k : Fin 2, inner ℝ e1 (bP2 k : E4) = 0 := fun k =>
        (bP2 k).2 e1 (Submodule.subset_span (by simp))
      have hP_e2' : ∀ k : Fin 2, inner ℝ e2 (bP2 k : E4) = 0 := fun k =>
        (bP2 k).2 e2 (Submodule.subset_span (by simp))
      have hP_e1 : ∀ k : Fin 2, inner ℝ (bP2 k : E4) e1 = 0 := fun k => by
        rw [real_inner_comm]; exact hP_e1' k
      have hP_e2 : ∀ k : Fin 2, inner ℝ (bP2 k : E4) e2 = 0 := fun k => by
        rw [real_inner_comm]; exact hP_e2' k
      have hP_norm : ∀ k : Fin 2, ‖(bP2 k : E4)‖ = 1 := fun k => bP2.orthonormal.1 k
      have hP_orth : ∀ k l : Fin 2, inner ℝ (bP2 k : E4) (bP2 l : E4) = if k = l then 1 else 0 := fun k l => by
        simpa using orthonormal_iff_ite.mp bP2.orthonormal k l
      rw [orthonormal_iff_ite]; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [evec, he1, he2, he12, real_inner_comm e1 e2, hP_e1, hP_e2, hP_e1', hP_e2', hP_norm, hP_orth]
    let B : OrthonormalBasis (Fin 4) ℝ E4 :=
      OrthonormalBasis.mkOfOrthogonalEqBot horth (by
        have hli := horth.linearIndependent
        have htop : Submodule.span ℝ (Set.range evec) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin])
        rw [htop, Submodule.top_orthogonal_eq_bot])
    have hB_apply : ∀ k : Fin 4, B k = evec k := fun k => by simp [B]
    let Φ : E4 ≃ᵐ (Fin 4 → ℝ) :=
      B.repr.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm
    have hmp : MeasurePreserving Φ volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).comp B.repr.measurePreserving
    have hΦ_coord : ∀ (u : E4) (k : Fin 4), Φ u k = inner ℝ (evec k) u := fun u k => by
      simp [Φ, B.repr_apply_apply, hB_apply]
    let β : ℝ := ‖w2‖
    have hβ : 0 < β := norm_pos_iff.mpr hw2
    have hv1n : 0 < ‖v1‖ := norm_pos_iff.mpr hv1
    let c1 : ℝ := ‖v1‖ ^ 2 / 2
    let c2 : ℝ := ‖v2‖ ^ 2 / 2
    let K1 : ℝ := 1 / ‖v1‖
    let K2 : ℝ := (1 + |α| / ‖v1‖) / β
    refine ⟨1, zero_lt_one, (2 * K1) * (2 * K2) * (2 * R) * (2 * R),
      by positivity, fun ε hε _ => ?_⟩
    let box : Set (Fin 4 → ℝ) := Set.univ.pi ![
      Icc (c1 / ‖v1‖ - K1 * ε) (c1 / ‖v1‖ + K1 * ε),
      Icc ((c2 - α * (c1 / ‖v1‖)) / β - K2 * ε) ((c2 - α * (c1 / ‖v1‖)) / β + K2 * ε),
      Icc (-R) R,
      Icc (-R) R]
    have hsub : {u : E4 | ‖u‖ ≤ R ∧ |inner ℝ u v1 - c1| ≤ ε ∧ |inner ℝ u v2 - c2| ≤ ε} ⊆ Φ ⁻¹' box := by
      intro u ⟨huR, h1, h2⟩ k _
      have hx0 : inner ℝ u v1 = ‖v1‖ * Φ u 0 := by
        rw [hΦ_coord u 0]; simp only [evec, Matrix.cons_val_zero, e1, inner_smul_left, conj_trivial]
        rw [real_inner_comm v1 u, ← mul_assoc, mul_inv_cancel₀ hv1n.ne', one_mul]
      have hx1 : inner ℝ u v2 = α * Φ u 0 + β * Φ u 1 := by
        rw [hΦ_coord u 0, hΦ_coord u 1]
        have hev0 : evec 0 = e1 := rfl
        have hev1 : evec 1 = e2 := rfl
        rw [hev0, hev1]
        have hv2_eq : v2 = α • e1 + β • e2 := by
          have h1 : β • e2 = w2 := smul_inv_smul₀ hβ.ne' w2
          rw [h1]; dsimp only [w2]; abel
        calc inner ℝ u v2 = inner ℝ u (α • e1 + β • e2) := by rw [hv2_eq]
          _ = α * inner ℝ u e1 + β * inner ℝ u e2 := by
              rw [inner_add_right]; exact congrArg₂ (· + ·) (inner_smul_right _ _ _) (inner_smul_right _ _ _)
          _ = α * inner ℝ e1 u + β * inner ℝ e2 u := by rw [real_inner_comm u e1, real_inner_comm u e2]
      have hfin4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
      rcases hfin4 with rfl | rfl | rfl | rfl
      · simp only [Matrix.cons_val_zero, mem_Icc]
        rw [hx0] at h1
        have h1' : |Φ u 0 - c1 / ‖v1‖| ≤ K1 * ε := by
          have : ‖v1‖ * (Φ u 0 - c1 / ‖v1‖) = ‖v1‖ * Φ u 0 - c1 := by field_simp [hv1n.ne']
          have hmul : |‖v1‖ * (Φ u 0 - c1 / ‖v1‖)| ≤ ε := by rwa [this]
          rw [abs_mul, abs_of_pos hv1n] at hmul
          have hdiv : |Φ u 0 - c1 / ‖v1‖| ≤ ε / ‖v1‖ := (le_div_iff₀ hv1n).mpr (by linarith)
          simpa [K1, div_eq_mul_inv, mul_comm] using hdiv
        rw [abs_le] at h1'; constructor <;> linarith
      · simp only [Matrix.cons_val_one, mem_Icc]
        rw [hx0] at h1; rw [hx1] at h2
        have hx0_bd : |Φ u 0 - c1 / ‖v1‖| ≤ ε / ‖v1‖ := by
          have : ‖v1‖ * (Φ u 0 - c1 / ‖v1‖) = ‖v1‖ * Φ u 0 - c1 := by field_simp [hv1n.ne']
          have hmul : |‖v1‖ * (Φ u 0 - c1 / ‖v1‖)| ≤ ε := by rwa [this]
          rw [abs_mul, abs_of_pos hv1n] at hmul
          exact (le_div_iff₀ hv1n).mpr (by linarith)
        have h2' : |β * Φ u 1 - (c2 - α * (c1 / ‖v1‖))| ≤ (1 + |α| / ‖v1‖) * ε := by
          have hid : β * Φ u 1 - (c2 - α * (c1 / ‖v1‖)) =
              (α * Φ u 0 + β * Φ u 1 - c2) - α * (Φ u 0 - c1 / ‖v1‖) := by ring
          rw [hid]
          calc |(α * Φ u 0 + β * Φ u 1 - c2) - α * (Φ u 0 - c1 / ‖v1‖)|
              ≤ |α * Φ u 0 + β * Φ u 1 - c2| + |α * (Φ u 0 - c1 / ‖v1‖)| := abs_sub _ _
            _ = |α * Φ u 0 + β * Φ u 1 - c2| + |α| * |Φ u 0 - c1 / ‖v1‖| := by rw [abs_mul]
            _ ≤ ε + |α| * (ε / ‖v1‖) := add_le_add h2 (mul_le_mul_of_nonneg_left hx0_bd (abs_nonneg _))
            _ = (1 + |α| / ‖v1‖) * ε := by ring
        have h2'' : |Φ u 1 - (c2 - α * (c1 / ‖v1‖)) / β| ≤ K2 * ε := by
          have : β * (Φ u 1 - (c2 - α * (c1 / ‖v1‖)) / β) = β * Φ u 1 - (c2 - α * (c1 / ‖v1‖)) := by
            field_simp [hβ.ne']
          have hmul : |β * (Φ u 1 - (c2 - α * (c1 / ‖v1‖)) / β)| ≤ (1 + |α| / ‖v1‖) * ε := by rwa [this]
          rw [abs_mul, abs_of_pos hβ] at hmul
          have hdiv : |Φ u 1 - (c2 - α * (c1 / ‖v1‖)) / β| ≤ ((1 + |α| / ‖v1‖) * ε) / β :=
            (le_div_iff₀ hβ).mpr (by linarith)
          have hK2 : K2 * ε = ((1 + |α| / ‖v1‖) * ε) / β := by dsimp only [K2]; ring
          rwa [hK2]
        rw [abs_le] at h2''; constructor <;> linarith
      · simp only [Matrix.cons_val, mem_Icc]
        rw [hΦ_coord u 2]
        have hbd : |inner ℝ (evec 2) u| ≤ ‖evec 2‖ * ‖u‖ := abs_real_inner_le_norm _ _
        have hn2 : ‖evec 2‖ = 1 := horth.1 2
        rw [hn2, one_mul] at hbd
        rw [abs_le] at hbd; constructor <;> linarith
      · simp only [Matrix.cons_val, mem_Icc]
        rw [hΦ_coord u 3]
        have hbd : |inner ℝ (evec 3) u| ≤ ‖evec 3‖ * ‖u‖ := abs_real_inner_le_norm _ _
        have hn3 : ‖evec 3‖ = 1 := horth.1 3
        rw [hn3, one_mul] at hbd
        rw [abs_le] at hbd; constructor <;> linarith
    have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun k => by fin_cases k <;> exact measurableSet_Icc
    calc volume {u : E4 | ‖u‖ ≤ R ∧ |inner ℝ u v1 - c1| ≤ ε ∧ |inner ℝ u v2 - c2| ≤ ε}
        ≤ volume (Φ ⁻¹' box) := measure_mono hsub
      _ = volume box := hmp.measure_preimage hbox_meas.nullMeasurableSet
      _ = ∏ k : Fin 4, volume (![
            Icc (c1 / ‖v1‖ - K1 * ε) (c1 / ‖v1‖ + K1 * ε),
            Icc ((c2 - α * (c1 / ‖v1‖)) / β - K2 * ε) ((c2 - α * (c1 / ‖v1‖)) / β + K2 * ε),
            Icc (-R) R, Icc (-R) R] k) := volume_pi_pi _
      _ = ENNReal.ofReal ((2 * K1) * (2 * K2) * (2 * R) * (2 * R) * ε ^ 2) := by
          rw [Fin.prod_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.volume_Icc]
          have hK1 : 0 ≤ 2 * K1 * ε := by positivity
          have hK2 : 0 ≤ 2 * K2 * ε := by positivity
          have h2R : 0 ≤ 2 * R := by positivity
          have h1e : c1 / ‖v1‖ + K1 * ε - (c1 / ‖v1‖ - K1 * ε) = 2 * K1 * ε := by ring
          have h2e : (c2 - α * (c1 / ‖v1‖)) / β + K2 * ε - ((c2 - α * (c1 / ‖v1‖)) / β - K2 * ε) = 2 * K2 * ε := by ring
          have h3e : R - -R = 2 * R := by ring
          rw [h1e, h2e, h3e, ← ENNReal.ofReal_mul hK1, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

/- ### Section 3b: Wall-slice derivative (Fubini + DCT) and Single-Cell Derivative -/

private lemma wall_boundary_measure_zero {m : ℕ} (r0 : Fin m → E4)
    (hinj : ∀ a b, a ≠ b → r0 a ≠ r0 b) (i j : Fin m) (hij : i ≠ j)
    (u : E4) (hu : ‖u‖ = 1) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (hdir : ‖r0 j - r0 i‖⁻¹ • (r0 j - r0 i) = sgn • u) {R : ℝ} (hR : 0 < R) :
    let w : E3 → E4 := fun z => frameMap u hu sgn (‖r0 j - r0 i‖ / 2) hsgn (z, 0)
    volume ({z : E3 | ‖w z‖ = R} ∪
      ⋃ (k : Fin m) (_ : k ≠ i) (_ : k ≠ j),
        {z : E3 | inner ℝ (w z) (r0 k - r0 i) - ‖r0 k - r0 i‖ ^ 2 / 2 = 0}) = 0 := by
  intro w
  let a : ℝ := ‖r0 j - r0 i‖ / 2
  have hsph : volume {z : E3 | ‖w z‖ = R} = 0 := by
    by_cases hRa : a ≤ R
    · have hsub : {z : E3 | ‖w z‖ = R} ⊆ sphere (0 : E3) (Real.sqrt (R ^ 2 - a ^ 2)) := by
        intro z hz
        simp only [mem_ofPred_eq, w] at hz
        have hsq : ‖z‖ ^ 2 + a ^ 2 = R ^ 2 := by
          have h := frameMap_norm_sq u hu sgn a hsgn z 0
          rw [zero_add, hz] at h; exact h.symm
        rw [mem_sphere_zero_iff_norm]
        have hnn : 0 ≤ R ^ 2 - a ^ 2 := by nlinarith [norm_nonneg (r0 j - r0 i)]
        have h1 : ‖z‖ ^ 2 = R ^ 2 - a ^ 2 := by linarith
        rw [← Real.sqrt_sq (norm_nonneg z), h1]
      exact measure_mono_null hsub (Measure.addHaar_sphere volume 0 _)
    · have hemp : {z : E3 | ‖w z‖ = R} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, w]
        intro hz
        have h := frameMap_norm_sq u hu sgn a hsgn z 0
        rw [zero_add, hz] at h
        have ha_pos : 0 ≤ a := by positivity
        nlinarith [sq_nonneg ‖z‖]
      rw [hemp, measure_empty]
  have hplanes : volume (⋃ (k : Fin m) (_ : k ≠ i) (_ : k ≠ j),
      {z : E3 | inner ℝ (w z) (r0 k - r0 i) - ‖r0 k - r0 i‖ ^ 2 / 2 = 0}) = 0 := by
    refine measure_iUnion_null fun k => measure_iUnion_null fun hki => measure_iUnion_null fun hkj => ?_
    let vk : E4 := r0 k - r0 i
    let vj : E4 := r0 j - r0 i
    have hvj : vj ≠ 0 := sub_ne_zero.mpr (hinj j i hij.symm)
    have hvk : vk ≠ 0 := sub_ne_zero.mpr (hinj k i hki)
    have hvkj : vk ≠ vj := fun h => hkj (by_contra fun hne => hinj k j hne (sub_left_inj.mp h))
    let p : E3 := WithLp.toLp 2 (fun l : Fin 3 => inner ℝ (perpBasis u hu l : E4) vk)
    let d0 : ℝ := sgn * a * inner ℝ u vk - ‖vk‖ ^ 2 / 2
    have hlin : ∀ z : E3, inner ℝ (w z) vk - ‖vk‖ ^ 2 / 2 = inner ℝ z p + d0 := fun z => by
      have h1 : inner ℝ (w z) vk = (∑ l : Fin 3, z l * inner ℝ (perpBasis u hu l : E4) vk) + sgn * a * inner ℝ u vk := by
        dsimp only [w, a]; rw [frameMap_apply, zero_smul, add_zero, inner_add_left, sum_inner, inner_smul_left]
        simp only [conj_trivial, inner_smul_left]
      have h2 : inner ℝ z p = ∑ l : Fin 3, z l * inner ℝ (perpBasis u hu l : E4) vk := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [p, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp]; ring
      rw [h1, h2]; dsimp only [d0]; ring
    by_cases hp0 : p = 0
    · -- vk is parallel to u (hence to vj), so d0 ≠ 0 and the set is empty
      have hperp0 : ∀ l : Fin 3, inner ℝ (perpBasis u hu l : E4) vk = 0 := fun l => by
        have := congrArg (fun x : E3 => x l) hp0; simpa [p] using this
      have hvk_eq : vk = (inner ℝ u vk) • u := by
        have hinv := (frameE4_signed u hu 1 (Or.inl rfl)).right_inv vk
        change (∑ l : Fin 3, inner ℝ (perpBasis u hu l : E4) vk • (perpBasis u hu l : E4)) +
          (1 * (1 * inner ℝ u vk)) • u = vk at hinv
        simp only [hperp0, zero_smul, Finset.sum_const_zero, zero_add, one_mul] at hinv
        exact hinv.symm
      have hvj_eq : vj = (sgn * ‖vj‖) • u := by
        have h1 : ‖vj‖ • (‖vj‖⁻¹ • vj) = ‖vj‖ • (sgn • u) := congrArg (‖vj‖ • ·) hdir
        rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hvj), smul_smul, mul_comm] at h1
        exact h1
      have hd0_ne : d0 ≠ 0 := by
        intro hd
        set α := inner ℝ u vk
        have hα0 : α ≠ 0 := fun h => hvk (by rw [hvk_eq, h, zero_smul])
        have hvk_norm : ‖vk‖ ^ 2 = α ^ 2 := by
          rw [hvk_eq, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
        have hα_eq : α = sgn * ‖vj‖ := by
          dsimp only [d0, a] at hd
          rw [hvk_norm] at hd
          have : α * (α - sgn * ‖vj‖) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h hα0
          · linarith
        exact hvkj (by rw [hvk_eq, hvj_eq, hα_eq])
      have hemp : {z : E3 | inner ℝ (w z) vk - ‖vk‖ ^ 2 / 2 = 0} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rw [hlin z, hp0, inner_zero_right, zero_add]; exact hd0_ne
      rw [hemp, measure_empty]
    · -- p ≠ 0: translate of the proper submodule ker (innerSL ℝ p)
      let K : Submodule ℝ E3 := LinearMap.ker (innerSL ℝ p).toLinearMap
      have hK_ne : K ≠ ⊤ := by
        intro htop
        have hmem : p ∈ K := htop ▸ Submodule.mem_top
        have h0 : inner ℝ p p = 0 := hmem
        rw [real_inner_self_eq_norm_sq] at h0
        exact hp0 (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      let z0 : E3 := (-d0 / ‖p‖ ^ 2) • p
      have hz0 : inner ℝ z0 p = -d0 := by
        rw [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
        have hp2 : ‖p‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hp0)).ne'
        field_simp [hp2]
      have heq_trans : {z : E3 | inner ℝ (w z) vk - ‖vk‖ ^ 2 / 2 = 0} =
          (fun z : E3 => z + (-z0)) ⁻¹' (K : Set E3) := by
        ext z
        simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, K, LinearMap.mem_ker,
          ContinuousLinearMap.coe_coe, innerSL_apply_apply, hlin z]
        rw [real_inner_comm (z + -z0) p, ← sub_eq_add_neg, inner_sub_left, hz0]
        constructor <;> intro h <;> linarith
      rw [heq_trans, measure_preimage_add_right volume (-z0) (K : Set E3)]
      exact Measure.addHaar_submodule volume K hK_ne
  exact measure_union_null hsph hplanes

private lemma tendsto_add_zero (t0 : ℝ) : Tendsto (fun h : ℝ => t0 + h) (𝓝 0) (𝓝 t0) := by
  simpa using (tendsto_const_nhds (x := t0)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))

private lemma tendsto_const_mul_abs_zero (C : ℝ) : Tendsto (fun h : ℝ => C * |h|) (𝓝 0) (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := C)).mul (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).abs

private lemma tendsto_const_mul_abs_div_zero (C D : ℝ) : Tendsto (fun h : ℝ => C * |h| / D) (𝓝 0) (𝓝 0) := by
  simpa using (tendsto_const_mul_abs_zero C).div_const D

private lemma wall_slice_tendsto {m : ℕ} (r : Fin m → ℝ → E4) (r' : Fin m → E4) (t0 : ℝ)
    (hr : ∀ a, HasDerivAt (r a) (r' a) t0) (hinj : ∀ a b, a ≠ b → r a t0 ≠ r b t0)
    (i j : Fin m) (hij : i ≠ j) {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (u : E4) (hu : ‖u‖ = 1) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (hdir : ‖r j t0 - r i t0‖⁻¹ • (r j t0 - r i t0) = sgn • u)
    (hLip : ∀ᶠ h in nhds (0 : ℝ), ∀ k : Fin m, k ≠ i → ∀ x : E4, ‖x‖ ≤ R →
      |(inner ℝ x (r k (t0 + h) - r i (t0 + h)) - ‖r k (t0 + h) - r i (t0 + h)‖ ^ 2 / 2) -
       (inner ℝ x (r k t0 - r i t0) - ‖r k t0 - r i t0‖ ^ 2 / 2)| ≤ M * |h|) :
    let v : Fin m → ℝ → E4 := fun k t => r k t - r i t
    let v' : Fin m → E4 := fun k => r' k - r' i
    let c : Fin m → ℝ → ℝ := fun k t => ‖v k t‖ ^ 2 / 2
    let c' : Fin m → ℝ := fun k => inner ℝ (v k t0) (v' k)
    let g : Fin m → E4 → ℝ → ℝ := fun k x t => inner ℝ x (v k t) - c k t
    let K : ℝ → Set E4 := fun t => {x : E4 | ‖x‖ ≤ R ∧ ∀ k : Fin m, k ≠ i → g k x t ≤ 0}
    let Bad : ℝ → Set E4 := fun h =>
      ⋃ (a ∈ Finset.univ.erase i) (b ∈ (Finset.univ.erase i).erase a),
        {x : E4 | ‖x‖ ≤ R ∧ |g a x t0| ≤ 2 * M * |h| ∧ |g b x t0| ≤ 2 * M * |h|}
    let Plus : ℝ → Set E4 := fun h => {x : E4 | x ∈ K (t0 + h) \ K t0 ∧ x ∉ Bad h ∧ 0 < g j x t0}
    let Minus : ℝ → Set E4 := fun h => {x : E4 | x ∈ K t0 \ K (t0 + h) ∧ x ∉ Bad h ∧ 0 < g j x (t0 + h)}
    let w : E3 → E4 := fun z => frameMap u hu sgn (‖r j t0 - r i t0‖ / 2) hsgn (z, 0)
    let Z : Set E3 := {z : E3 | ‖w z‖ ≤ R ∧ ∀ k : Fin m, k ≠ i → k ≠ j → g k (w z) t0 ≤ 0}
    Tendsto (fun h : ℝ => ((volume (Plus h)).toReal - (volume (Minus h)).toReal) / h)
      (nhdsWithin 0 ({0}ᶜ))
      (𝓝 (∫ z in Z, (c' j - inner ℝ (w z) (v' j)) / ‖v j t0‖)) := by
  intro v v' c c' g K Bad Plus Minus w Z
  let a : ℝ := ‖v j t0‖ / 2
  have hvj0 : v j t0 ≠ 0 := sub_ne_zero.mpr (hinj j i hij.symm)
  have hnorm_pos : 0 < ‖v j t0‖ := norm_pos_iff.mpr hvj0
  have hv_eq : v j t0 = ‖v j t0‖ • (sgn • u) := by
    have h1 := congrArg (‖v j t0‖ • ·) hdir
    rwa [smul_inv_smul₀ hnorm_pos.ne'] at h1
  let Φ : E3 × ℝ ≃ᵐ E4 := frameMap u hu sgn a hsgn
  have hmp : MeasurePreserving Φ (volume.prod volume) volume := measurePreserving_frameMap u hu sgn a hsgn
  have hΦ_eq : ∀ z s, Φ (z, s) = w z + s • (sgn • u) := fun z s => by
    dsimp only [Φ, w]; rw [frameMap_apply, frameMap_apply, zero_smul, add_zero]
  have hg_j_t0 : ∀ z s, g j (Φ (z, s)) t0 = s * ‖v j t0‖ := fun z s => by
    dsimp only [g, c, Φ]
    have h1 : inner ℝ (frameMap u hu sgn a hsgn (z, s)) (v j t0) = ‖v j t0‖ * (s + a) := by
      conv_lhs => rw [hv_eq]
      rw [inner_smul_right, frameMap_inner_u]
    rw [h1]; dsimp only [a]; ring
  -- Derivative facts for v j and c j
  have hvj_deriv : HasDerivAt (v j) (v' j) t0 := (hr j).sub (hr i)
  have hcj_deriv : HasDerivAt (c j) (c' j) t0 := by
    have h1 : HasDerivAt (fun t => inner ℝ (v j t) (v j t))
        (inner ℝ (v j t0) (v' j) + inner ℝ (v' j) (v j t0)) t0 := hvj_deriv.inner ℝ hvj_deriv
    have h2 : (fun t => inner ℝ (v j t) (v j t) / 2) = c j := by
      ext t; simp only [c, real_inner_self_eq_norm_sq]
    rw [← h2]
    exact (h1.div_const 2).congr_deriv (by dsimp only [c']; rw [real_inner_comm (v' j) (v j t0)]; ring)
  -- Denominator den(h) = inner ℝ (sgn • u) (v j (t0 + h)) → ‖v j t0‖ > 0
  let den : ℝ → ℝ := fun h => inner ℝ (sgn • u) (v j (t0 + h))
  have hden_tend : Tendsto den (nhds 0) (𝓝 ‖v j t0‖) := by
    have hcont : ContinuousAt (fun t => inner ℝ (sgn • u) (v j t)) t0 :=
      continuousAt_const.inner hvj_deriv.continuousAt
    have h0 : inner ℝ (sgn • u) (v j t0) = ‖v j t0‖ := by
      conv_lhs => rw [hv_eq]
      rw [inner_smul_right, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hu]
      simp only [conj_trivial, one_pow, mul_one]
      rcases hsgn with rfl | rfl <;> ring
    rw [← h0]; exact hcont.tendsto.comp (tendsto_add_zero t0)
  have hden_pos : ∀ᶠ h in nhds (0 : ℝ), ‖v j t0‖ / 2 < den h :=
    hden_tend.eventually (Ioi_mem_nhds (by linarith))
  have hsmall_h : ∀ᶠ h in nhds (0 : ℝ), M * |h| / ‖v j t0‖ ≤ 1 :=
    (tendsto_const_mul_abs_div_zero M ‖v j t0‖).eventually (Iic_mem_nhds zero_lt_one)
  -- Measurability of Plus h and Minus h
  have hg_cont : ∀ k t, Continuous (fun x : E4 => g k x t) := fun k t =>
    (continuous_id.inner continuous_const).sub continuous_const
  have hK_meas : ∀ t, MeasurableSet (K t) := fun t => by
    have heq : K t = {x : E4 | ‖x‖ ≤ R} ∩ ⋂ (k : Fin m) (_ : k ≠ i), {x : E4 | g k x t ≤ 0} := by
      ext x; simp [K]
    rw [heq]
    exact (measurableSet_le continuous_norm.measurable measurable_const).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        measurableSet_le (hg_cont k t).measurable measurable_const)
  have hBad_meas : ∀ h, MeasurableSet (Bad h) := fun h => by
    refine Finset.measurableSet_biUnion _ fun a _ => Finset.measurableSet_biUnion _ fun b _ => ?_
    exact (measurableSet_le continuous_norm.measurable measurable_const).inter
      ((measurableSet_le (hg_cont a t0).abs.measurable measurable_const).inter
        (measurableSet_le (hg_cont b t0).abs.measurable measurable_const))
  have hPlus_meas : ∀ h, MeasurableSet (Plus h) := fun h =>
    ((hK_meas (t0 + h)).diff (hK_meas t0)).inter
      ((hBad_meas h).compl.inter (measurableSet_lt measurable_const (hg_cont j t0).measurable))
  have hMinus_meas : ∀ h, MeasurableSet (Minus h) := fun h =>
    ((hK_meas t0).diff (hK_meas (t0 + h))).inter
      ((hBad_meas h).compl.inter (measurableSet_lt measurable_const (hg_cont j (t0 + h)).measurable))
  -- Fubini representation of (Vol(Plus h) - Vol(Minus h)) / h
  let Psl : ℝ → E3 → Set ℝ := fun h z => {s : ℝ | Φ (z, s) ∈ Plus h}
  let Msl : ℝ → E3 → Set ℝ := fun h z => {s : ℝ | Φ (z, s) ∈ Minus h}
  let F : ℝ → E3 → ℝ := fun h z => ((volume (Psl h z)).toReal - (volume (Msl h z)).toReal) / h
  have hslice_sub : ∀ᶠ h in nhds (0 : ℝ), ∀ z s, s ∈ Psl h z ∪ Msl h z →
      |s| ≤ M * |h| / ‖v j t0‖ ∧ ‖z‖ ≤ R + 1 := by
    filter_upwards [hLip, hsmall_h] with h hL hsm z s hs
    have hmem_s : Φ (z, s) ∈ Plus h ∨ Φ (z, s) ∈ Minus h := hs
    have hxR : ‖Φ (z, s)‖ ≤ R := by
      rcases hmem_s with hP | hM'
      · exact hP.1.1.1
      · exact hM'.1.1.1
    have hg_abs : |g j (Φ (z, s)) t0| ≤ M * |h| := by
      have hL' : |g j (Φ (z, s)) (t0 + h) - g j (Φ (z, s)) t0| ≤ M * |h| := hL j hij.symm (Φ (z, s)) hxR
      rcases hmem_s with hP | hM'
      · have hpos : 0 < g j (Φ (z, s)) t0 := hP.2.2
        have hle : g j (Φ (z, s)) (t0 + h) ≤ 0 := hP.1.1.2 j hij.symm
        rw [abs_of_pos hpos]; rw [abs_le] at hL'; linarith
      · have hle : g j (Φ (z, s)) t0 ≤ 0 := hM'.1.1.2 j hij.symm
        have hpos : 0 < g j (Φ (z, s)) (t0 + h) := hM'.2.2
        rw [abs_of_nonpos hle]; rw [abs_le] at hL'; linarith
    rw [hg_j_t0 z s, abs_mul, abs_of_pos hnorm_pos] at hg_abs
    have hs_le : |s| ≤ M * |h| / ‖v j t0‖ := (le_div_iff₀ hnorm_pos).mpr hg_abs
    have hz_le : ‖z‖ ≤ R + 1 := by
      have hnsq := frameMap_norm_sq u hu sgn a hsgn z s
      have h1 : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (s + a), norm_nonneg (Φ (z, s))]
      nlinarith [norm_nonneg z]
    exact ⟨hs_le, hz_le⟩
  have hFub : ∀ᶠ h in nhdsWithin (0 : ℝ) ({0}ᶜ),
      ((volume (Plus h)).toReal - (volume (Minus h)).toReal) / h = ∫ z : E3, F h z := by
    filter_upwards [nhdsWithin_le_nhds hslice_sub, self_mem_nhdsWithin] with h hsl hh0
    have hP_fin : ∀ z, volume (Psl h z) ≠ ⊤ := fun z => by
      have hsub : Psl h z ⊆ Icc (-(M * |h| / ‖v j t0‖)) (M * |h| / ‖v j t0‖) := fun s hs => by
        rw [mem_Icc, ← abs_le]; exact (hsl z s (Or.inl hs)).1
      exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne) (measure_mono hsub)
    have hM_fin : ∀ z, volume (Msl h z) ≠ ⊤ := fun z => by
      have hsub : Msl h z ⊆ Icc (-(M * |h| / ‖v j t0‖)) (M * |h| / ‖v j t0‖) := fun s hs => by
        rw [mem_Icc, ← abs_le]; exact (hsl z s (Or.inr hs)).1
      exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne) (measure_mono hsub)
    have hP_meas_z : Measurable (fun z : E3 => (volume (Psl h z)).toReal) :=
      (measurable_measure_prodMk_left ((hPlus_meas h).preimage Φ.measurable)).ennreal_toReal
    have hM_meas_z : Measurable (fun z : E3 => (volume (Msl h z)).toReal) :=
      (measurable_measure_prodMk_left ((hMinus_meas h).preimage Φ.measurable)).ennreal_toReal
    let boundH : E3 → ℝ := (closedBall (0 : E3) (R + 1)).indicator (fun _ => 2 * (M * |h| / ‖v j t0‖))
    have hboundH_int : Integrable boundH volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))
    have hP_int : Integrable (fun z : E3 => (volume (Psl h z)).toReal) volume := by
      refine Integrable.mono' hboundH_int
        hP_meas_z.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      dsimp only [boundH]
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases hz : z ∈ closedBall (0 : E3) (R + 1)
      · rw [indicator_of_mem hz]
        have hsub : Psl h z ⊆ Icc (-(M * |h| / ‖v j t0‖)) (M * |h| / ‖v j t0‖) := fun s hs => by
          rw [mem_Icc, ← abs_le]; exact (hsl z s (Or.inl hs)).1
        have hm := measure_mono (μ := volume) hsub
        rw [Real.volume_Icc] at hm
        have hnn : 0 ≤ M * |h| / ‖v j t0‖ - -(M * |h| / ‖v j t0‖) := by rw [sub_neg_eq_add]; positivity
        calc (volume (Psl h z)).toReal
            ≤ (ENNReal.ofReal (M * |h| / ‖v j t0‖ - -(M * |h| / ‖v j t0‖))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hm
          _ = 2 * (M * |h| / ‖v j t0‖) := by rw [ENNReal.toReal_ofReal hnn]; ring
      · rw [indicator_of_notMem hz]
        have hemp : Psl h z = ∅ := by
          ext s; simp only [mem_empty_iff_false, iff_false]
          intro hs; exact hz (by rw [mem_closedBall, dist_zero_right]; exact (hsl z s (Or.inl hs)).2)
        rw [hemp, measure_empty]; simp
    have hM_int : Integrable (fun z : E3 => (volume (Msl h z)).toReal) volume := by
      refine Integrable.mono' hboundH_int
        hM_meas_z.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      dsimp only [boundH]
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases hz : z ∈ closedBall (0 : E3) (R + 1)
      · rw [indicator_of_mem hz]
        have hsub : Msl h z ⊆ Icc (-(M * |h| / ‖v j t0‖)) (M * |h| / ‖v j t0‖) := fun s hs => by
          rw [mem_Icc, ← abs_le]; exact (hsl z s (Or.inr hs)).1
        have hm := measure_mono (μ := volume) hsub
        rw [Real.volume_Icc] at hm
        have hnn : 0 ≤ M * |h| / ‖v j t0‖ - -(M * |h| / ‖v j t0‖) := by rw [sub_neg_eq_add]; positivity
        calc (volume (Msl h z)).toReal
            ≤ (ENNReal.ofReal (M * |h| / ‖v j t0‖ - -(M * |h| / ‖v j t0‖))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hm
          _ = 2 * (M * |h| / ‖v j t0‖) := by rw [ENNReal.toReal_ofReal hnn]; ring
      · rw [indicator_of_notMem hz]
        have hemp : Msl h z = ∅ := by
          ext s; simp only [mem_empty_iff_false, iff_false]
          intro hs; exact hz (by rw [mem_closedBall, dist_zero_right]; exact (hsl z s (Or.inr hs)).2)
        rw [hemp, measure_empty]; simp
    have hvolP : (volume (Plus h)).toReal = ∫ z : E3, (volume (Psl h z)).toReal := by
      rw [← hmp.measure_preimage (hPlus_meas h).nullMeasurableSet,
        Measure.prod_apply ((hPlus_meas h).preimage Φ.measurable)]
      symm
      convert integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
        hP_meas_z.aestronglyMeasurable using 2
      congr 1; ext z; exact (ENNReal.ofReal_toReal (hP_fin z)).symm
    have hvolM : (volume (Minus h)).toReal = ∫ z : E3, (volume (Msl h z)).toReal := by
      rw [← hmp.measure_preimage (hMinus_meas h).nullMeasurableSet,
        Measure.prod_apply ((hMinus_meas h).preimage Φ.measurable)]
      symm
      convert integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
        hM_meas_z.aestronglyMeasurable using 2
      congr 1; ext z; exact (ENNReal.ofReal_toReal (hM_fin z)).symm
    rw [hvolP, hvolM, ← integral_sub hP_int hM_int, ← integral_div]
  -- Dominated convergence on ∫ z, F h z
  refine (Tendsto.congr' (hFub.mono fun _ h => h.symm)) ?_
  have hw_cont : Continuous w := by
    have : w = fun z => (∑ k : Fin 3, z k • (perpBasis u hu k : E4)) + (sgn * a) • u := by
      ext z; dsimp only [w]; rw [frameMap_apply, zero_smul, add_zero]
    rw [this]
    exact (continuous_finset_sum _ fun k _ => (PiLp.continuous_apply 2 _ k).smul continuous_const).add continuous_const
  have hZ_meas : MeasurableSet Z := by
    have heq : Z = {z : E3 | ‖w z‖ ≤ R} ∩
        ⋂ (k : Fin m) (_ : k ≠ i) (_ : k ≠ j), {z : E3 | g k (w z) t0 ≤ 0} := by
      ext z; simp [Z]
    rw [heq]
    exact (measurableSet_le hw_cont.norm.measurable measurable_const).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_le ((hg_cont k t0).comp hw_cont).measurable measurable_const)
  rw [← integral_indicator hZ_meas]
  let bound : E3 → ℝ := (closedBall (0 : E3) (R + 1)).indicator (fun _ => 4 * M / ‖v j t0‖)
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [self_mem_nhdsWithin] with h _
    exact (((measurable_measure_prodMk_left ((hPlus_meas h).preimage Φ.measurable)).ennreal_toReal.sub
      (measurable_measure_prodMk_left ((hMinus_meas h).preimage Φ.measurable)).ennreal_toReal).div_const h).aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds hslice_sub, self_mem_nhdsWithin] with h hsl hh0
    refine Eventually.of_forall fun z => ?_
    have hh_pos : 0 < |h| := abs_pos.mpr hh0
    dsimp only [F, bound]
    by_cases hz : z ∈ closedBall (0 : E3) (R + 1)
    · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_div]
      have hP_le : (volume (Psl h z)).toReal ≤ 2 * (M * |h| / ‖v j t0‖) := by
        have hsub : Psl h z ⊆ Icc (-(M * |h| / ‖v j t0‖)) (M * |h| / ‖v j t0‖) := fun s hs => by
          rw [mem_Icc, ← abs_le]; exact (hsl z s (Or.inl hs)).1
        have hm := measure_mono (μ := volume) hsub; rw [Real.volume_Icc] at hm
        calc (volume (Psl h z)).toReal
            ≤ (ENNReal.ofReal (M * |h| / ‖v j t0‖ - -(M * |h| / ‖v j t0‖))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hm
          _ = 2 * (M * |h| / ‖v j t0‖) := by rw [ENNReal.toReal_ofReal (by rw [sub_neg_eq_add]; positivity)]; ring
      have hM_le : (volume (Msl h z)).toReal ≤ 2 * (M * |h| / ‖v j t0‖) := by
        have hsub : Msl h z ⊆ Icc (-(M * |h| / ‖v j t0‖)) (M * |h| / ‖v j t0‖) := fun s hs => by
          rw [mem_Icc, ← abs_le]; exact (hsl z s (Or.inr hs)).1
        have hm := measure_mono (μ := volume) hsub; rw [Real.volume_Icc] at hm
        calc (volume (Msl h z)).toReal
            ≤ (ENNReal.ofReal (M * |h| / ‖v j t0‖ - -(M * |h| / ‖v j t0‖))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hm
          _ = 2 * (M * |h| / ‖v j t0‖) := by rw [ENNReal.toReal_ofReal (by rw [sub_neg_eq_add]; positivity)]; ring
      have hnum : |(volume (Psl h z)).toReal - (volume (Msl h z)).toReal| ≤ 4 * (M * |h| / ‖v j t0‖) := by
        have h1 : 0 ≤ (volume (Psl h z)).toReal := ENNReal.toReal_nonneg
        have h2 : 0 ≤ (volume (Msl h z)).toReal := ENNReal.toReal_nonneg
        rw [abs_le]; constructor <;> linarith
      calc |(volume (Psl h z)).toReal - (volume (Msl h z)).toReal| / |h|
          ≤ (4 * (M * |h| / ‖v j t0‖)) / |h| := div_le_div_of_nonneg_right hnum hh_pos.le
        _ = 4 * M / ‖v j t0‖ := by field_simp [hh_pos.ne', hnorm_pos.ne']
    · rw [indicator_of_notMem hz]
      have hempP : Psl h z = ∅ := by
        ext s; simp only [mem_empty_iff_false, iff_false]
        intro hs; exact hz (by rw [mem_closedBall, dist_zero_right]; exact (hsl z s (Or.inl hs)).2)
      have hempM : Msl h z = ∅ := by
        ext s; simp only [mem_empty_iff_false, iff_false]
        intro hs; exact hz (by rw [mem_closedBall, dist_zero_right]; exact (hsl z s (Or.inr hs)).2)
      rw [hempP, hempM, measure_empty]; simp
  · -- A.e. pointwise limit off the measure-0 boundary N
    have hN0 := wall_boundary_measure_zero (fun k => r k t0) hinj i j hij u hu sgn hsgn hdir hR
    filter_upwards [compl_mem_ae_iff.mpr hN0] with z hzN
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_exists] at hzN
    obtain ⟨hz_sph, hz_planes⟩ := hzN
    by_cases hzZ : z ∈ Z
    · -- Interior point of Z: ‖w z‖ < R and ∀ k ≠ i, j, g k (w z) t0 < 0
      rw [indicator_of_mem hzZ]
      have hw_lt : ‖w z‖ < R := lt_of_le_of_ne hzZ.1 hz_sph
      have hgk_lt : ∀ k : Fin m, k ≠ i → k ≠ j → g k (w z) t0 < 0 := fun k hki hkj =>
        lt_of_le_of_ne (hzZ.2 k hki hkj) (hz_planes k hki hkj)
      let sstar : ℝ → ℝ := fun h => (c j (t0 + h) - inner ℝ (w z) (v j (t0 + h))) / den h
      have hsstar_tend : Tendsto (fun h => sstar h / h) (nhdsWithin 0 ({0}ᶜ))
          (𝓝 ((c' j - inner ℝ (w z) (v' j)) / ‖v j t0‖)) := by
        have hnum_deriv : HasDerivAt (fun t => c j t - inner ℝ (w z) (v j t))
            (c' j - inner ℝ (w z) (v' j)) t0 :=
          hcj_deriv.sub (hasDerivAt_const t0 (w z) |>.inner ℝ hvj_deriv |>.congr_deriv (by simp))
        have hnum0 : c j t0 - inner ℝ (w z) (v j t0) = 0 := by
          have := hg_j_t0 z 0; simp only [zero_mul, g, w] at this ⊢; linarith
        have hnum_tend : Tendsto (fun h => (c j (t0 + h) - inner ℝ (w z) (v j (t0 + h))) / h)
            (nhdsWithin 0 ({0}ᶜ)) (𝓝 (c' j - inner ℝ (w z) (v' j))) := by
          have hd := hasDerivAt_iff_tendsto_slope.mp hnum_deriv
          have hmap : Tendsto (fun h : ℝ => t0 + h) (nhdsWithin 0 ({0}ᶜ)) (nhdsWithin t0 ({t0}ᶜ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨(tendsto_add_zero t0).mono_left nhdsWithin_le_nhds,
              Eventually.mono self_mem_nhdsWithin fun h hh => by simp only [mem_compl_iff, mem_singleton_iff] at hh ⊢; intro heq; exact hh (by linarith)⟩
          have hcomp := hd.comp hmap
          refine hcomp.congr' (Eventually.mono self_mem_nhdsWithin fun h _ => ?_)
          simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left, hnum0, sub_zero]
        have hdiv := hnum_tend.div (hden_tend.mono_left nhdsWithin_le_nhds) hnorm_pos.ne'
        refine hdiv.congr' (Eventually.mono self_mem_nhdsWithin fun h _ => ?_)
        change ((c j (t0 + h) - inner ℝ (w z) (v j (t0 + h))) / h) / den h = sstar h / h
        dsimp only [sstar]; ring
      -- For small |h| ≠ 0, Psl h z = Ioc 0 (sstar h) and Msl h z = Ioc (sstar h) 0
      have hsstar_zero : Tendsto sstar (nhds 0) (𝓝 0) := by
        have hnum_cont : ContinuousAt (fun t => c j t - inner ℝ (w z) (v j t)) t0 :=
          hcj_deriv.continuousAt.sub (continuousAt_const.inner hvj_deriv.continuousAt)
        have hnum0 : c j t0 - inner ℝ (w z) (v j t0) = 0 := by
          have := hg_j_t0 z 0; simp only [zero_mul, g, w] at this ⊢; linarith
        have hdiv := (hnum_cont.tendsto.comp (tendsto_add_zero t0)).div hden_tend hnorm_pos.ne'
        rw [hnum0, zero_div] at hdiv
        exact hdiv.congr fun _ => rfl
      have hstrict_k : ∀ k : Fin m, k ≠ i → k ≠ j →
          ∀ᶠ h in nhds (0 : ℝ), ∀ s : ℝ, |s| ≤ max |sstar h| (M * |h| / ‖v j t0‖) →
            g k (Φ (z, s)) t0 < -(2 * M * |h|) ∧ g k (Φ (z, s)) (t0 + h) ≤ 0 := fun k hki hkj => by
        let εk : ℝ := -g k (w z) t0
        have hεk : 0 < εk := by dsimp only [εk]; linarith [hgk_lt k hki hkj]
        have ht1 : Tendsto (fun h : ℝ => |sstar h|) (nhds 0) (𝓝 0) := by simpa using hsstar_zero.abs
        have ht2 : Tendsto (fun h : ℝ => M * |h| / ‖v j t0‖) (nhds 0) (𝓝 0) :=
          tendsto_const_mul_abs_div_zero M ‖v j t0‖
        have ht_max : Tendsto (fun h : ℝ => max |sstar h| (M * |h| / ‖v j t0‖)) (nhds 0) (𝓝 0) := by
          simpa using ht1.max ht2
        have ht_mul : Tendsto (fun h : ℝ => (‖v k t0‖ + 1) * max |sstar h| (M * |h| / ‖v j t0‖)) (nhds 0) (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := ‖v k t0‖ + 1)).mul ht_max
        have h1 : ∀ᶠ h in nhds (0 : ℝ), (‖v k t0‖ + 1) * max |sstar h| (M * |h| / ‖v j t0‖) < εk / 3 :=
          ht_mul.eventually (Iio_mem_nhds (by linarith))
        have h2 : ∀ᶠ h in nhds (0 : ℝ), 2 * M * |h| < εk / 3 :=
          (tendsto_const_mul_abs_zero (2 * M)).eventually (Iio_mem_nhds (by linarith))
        have h3 : ∀ᶠ h in nhds (0 : ℝ), max |sstar h| (M * |h| / ‖v j t0‖) < R - ‖w z‖ :=
          ht_max.eventually (Iio_mem_nhds (by linarith))
        filter_upwards [hLip, h1, h2, h3] with h hL h1' h2' h3' s hs
        have hnorm_x : ‖Φ (z, s)‖ ≤ R := by
          rw [hΦ_eq z s]
          have hsu : ‖s • (sgn • u)‖ = |s| := by
            rw [norm_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
            rcases hsgn with rfl | rfl <;> simp
          calc ‖w z + s • (sgn • u)‖ ≤ ‖w z‖ + ‖s • (sgn • u)‖ := norm_add_le _ _
            _ = ‖w z‖ + |s| := by rw [hsu]
            _ ≤ R := by linarith
        have hdiff_s : |g k (Φ (z, s)) t0 - g k (w z) t0| ≤ ‖v k t0‖ * |s| := by
          dsimp only [g]; rw [hΦ_eq z s, inner_add_left, inner_smul_left]
          have : inner ℝ (w z) (v k t0) + (starRingEnd ℝ) s * inner ℝ (sgn • u) (v k t0) - c k t0 -
              (inner ℝ (w z) (v k t0) - c k t0) = s * inner ℝ (sgn • u) (v k t0) := by
            simp only [conj_trivial]; ring
          rw [this, abs_mul]
          have hbd : |inner ℝ (sgn • u) (v k t0)| ≤ ‖v k t0‖ := by
            have := abs_real_inner_le_norm (sgn • u) (v k t0)
            have hsu1 : ‖sgn • u‖ = 1 := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs]; rcases hsgn with rfl | rfl <;> simp
            rwa [hsu1, one_mul] at this
          nlinarith [abs_nonneg s]
        have hgk_t0 : g k (Φ (z, s)) t0 < -(2 * M * |h|) := by
          have : ‖v k t0‖ * |s| ≤ (‖v k t0‖ + 1) * max |sstar h| (M * |h| / ‖v j t0‖) := by
            nlinarith [norm_nonneg (v k t0), abs_nonneg s]
          rw [abs_le] at hdiff_s
          dsimp only [εk] at h1' h2'; linarith
        have hgk_th : g k (Φ (z, s)) (t0 + h) ≤ 0 := by
          have hL' : |g k (Φ (z, s)) (t0 + h) - g k (Φ (z, s)) t0| ≤ M * |h| := hL k hki (Φ (z, s)) hnorm_x
          rw [abs_le] at hL'; have : 0 ≤ M * |h| := mul_nonneg hM.le (abs_nonneg h); linarith
        exact ⟨hgk_t0, hgk_th⟩
      have hall_k : ∀ᶠ h in nhds (0 : ℝ), ∀ k : Fin m, k ≠ i → k ≠ j →
          ∀ s : ℝ, |s| ≤ max |sstar h| (M * |h| / ‖v j t0‖) →
            g k (Φ (z, s)) t0 < -(2 * M * |h|) ∧ g k (Φ (z, s)) (t0 + h) ≤ 0 := by
        have hfin : ∀ k ∈ (Finset.univ.erase i).erase j,
            ∀ᶠ h in nhds (0 : ℝ), ∀ s : ℝ, |s| ≤ max |sstar h| (M * |h| / ‖v j t0‖) →
              g k (Φ (z, s)) t0 < -(2 * M * |h|) ∧ g k (Φ (z, s)) (t0 + h) ≤ 0 := fun k hk => by
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          exact hstrict_k k hk.2.1 hk.1
        filter_upwards [(Filter.eventually_all_finset ((Finset.univ.erase i).erase j)).mpr hfin] with h hh k hki hkj
        exact hh k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩)
      have hrad_small : ∀ᶠ h in nhds (0 : ℝ), max |sstar h| (M * |h| / ‖v j t0‖) < R - ‖w z‖ := by
        have ht1 : Tendsto (fun h : ℝ => |sstar h|) (nhds 0) (𝓝 0) := by simpa using hsstar_zero.abs
        have ht2 : Tendsto (fun h : ℝ => M * |h| / ‖v j t0‖) (nhds 0) (𝓝 0) :=
          tendsto_const_mul_abs_div_zero M ‖v j t0‖
        have ht_max : Tendsto (fun h : ℝ => max |sstar h| (M * |h| / ‖v j t0‖)) (nhds 0) (𝓝 0) := by
          simpa using ht1.max ht2
        exact ht_max.eventually (Iio_mem_nhds (by linarith))
      have hF_eq : ∀ᶠ h in nhdsWithin (0 : ℝ) ({0}ᶜ), F h z = sstar h / h := by
        filter_upwards [nhdsWithin_le_nhds hden_pos, nhdsWithin_le_nhds hall_k,
          nhdsWithin_le_nhds hrad_small, nhdsWithin_le_nhds hslice_sub, self_mem_nhdsWithin] with
          h hdp hk_ok hrad hsl hh0
        have hden_p : 0 < den h := by linarith
        have hg_th : ∀ s, g j (Φ (z, s)) (t0 + h) = den h * (s - sstar h) := fun s => by
          dsimp only [g, den, sstar]
          rw [hΦ_eq z s, inner_add_left, inner_smul_left]; simp only [conj_trivial]
          have hden_ne : inner ℝ (sgn • u) (v j (t0 + h)) ≠ 0 := hden_p.ne'
          field_simp [hden_ne]; ring
        have hnotBad : ∀ s, |s| ≤ max |sstar h| (M * |h| / ‖v j t0‖) → Φ (z, s) ∉ Bad h := fun s hs hB => by
          simp only [Bad, mem_iUnion, mem_ofPred_eq] at hB
          obtain ⟨a', ha', b', hb', _, ha_bd, hb_bd⟩ := hB
          rw [Finset.mem_erase] at ha' hb'
          by_cases haj : a' = j
          · have hbj : b' ≠ j := by rw [← haj]; exact hb'.1
            have hbi : b' ≠ i := (Finset.mem_erase.mp hb'.2).1
            have hlt := (hk_ok b' hbi hbj s hs).1
            rw [abs_le] at hb_bd; linarith
          · have hlt := (hk_ok a' ha'.1 haj s hs).1
            rw [abs_le] at ha_bd; linarith
        have hP_eq : Psl h z = Ioc 0 (sstar h) := by
          ext s; simp only [Psl, Plus, mem_ofPred_eq, mem_Ioc]
          constructor
          · intro hP
            have hs_pos : 0 < s := by
              have h1 := hP.2.2; rw [hg_j_t0 z s] at h1; nlinarith
            have hs_le : s ≤ sstar h := by
              have h1 := hP.1.1.2 j hij.symm; rw [hg_th s] at h1; nlinarith
            exact ⟨hs_pos, hs_le⟩
          · rintro ⟨hs_pos, hs_le⟩
            have hs_bd : |s| ≤ max |sstar h| (M * |h| / ‖v j t0‖) := by
              rw [abs_of_pos hs_pos]
              exact hs_le.trans ((le_abs_self _).trans (le_max_left _ _))
            have hnorm_x : ‖Φ (z, s)‖ ≤ R := by
              rw [hΦ_eq z s]
              have hsu : ‖s • (sgn • u)‖ = |s| := by
                rw [norm_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
                rcases hsgn with rfl | rfl <;> simp
              calc ‖w z + s • (sgn • u)‖ ≤ ‖w z‖ + ‖s • (sgn • u)‖ := norm_add_le _ _
                _ = ‖w z‖ + |s| := by rw [hsu]
                _ ≤ R := by linarith
            refine ⟨⟨⟨hnorm_x, fun k hki => ?_⟩, fun hKt0 => ?_⟩, hnotBad s hs_bd, ?_⟩
            · by_cases hkj : k = j
              · subst hkj; rw [hg_th s]; nlinarith
              · exact (hk_ok k hki hkj s hs_bd).2
            · have h1 := hKt0.2 j hij.symm; rw [hg_j_t0 z s] at h1; nlinarith
            · rw [hg_j_t0 z s]; nlinarith
        have hM_eq : Msl h z = Ioc (sstar h) 0 := by
          ext s; simp only [Msl, Minus, mem_ofPred_eq, mem_Ioc]
          constructor
          · intro hM'
            have hs_le : s ≤ 0 := by
              have h1 := hM'.1.1.2 j hij.symm; rw [hg_j_t0 z s] at h1; nlinarith
            have hs_gt : sstar h < s := by
              have h1 := hM'.2.2; rw [hg_th s] at h1; nlinarith
            exact ⟨hs_gt, hs_le⟩
          · rintro ⟨hs_gt, hs_le⟩
            have hs_bd : |s| ≤ max |sstar h| (M * |h| / ‖v j t0‖) := by
              rw [abs_of_nonpos hs_le]
              have : -s ≤ |sstar h| := by rw [le_abs]; right; linarith
              exact this.trans (le_max_left _ _)
            have hnorm_x : ‖Φ (z, s)‖ ≤ R := by
              rw [hΦ_eq z s]
              have hsu : ‖s • (sgn • u)‖ = |s| := by
                rw [norm_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
                rcases hsgn with rfl | rfl <;> simp
              calc ‖w z + s • (sgn • u)‖ ≤ ‖w z‖ + ‖s • (sgn • u)‖ := norm_add_le _ _
                _ = ‖w z‖ + |s| := by rw [hsu]
                _ ≤ R := by linarith
            refine ⟨⟨⟨hnorm_x, fun k hki => ?_⟩, fun hKth => ?_⟩, hnotBad s hs_bd, ?_⟩
            · by_cases hkj : k = j
              · subst hkj; rw [hg_j_t0 z s]; nlinarith
              · have hlt := (hk_ok k hki hkj s hs_bd).1
                have : 0 ≤ 2 * M * |h| := by positivity
                linarith
            · have h1 := hKth.2 j hij.symm; rw [hg_th s] at h1; nlinarith
            · rw [hg_th s]; nlinarith
        dsimp only [F]
        rw [hP_eq, hM_eq, Real.volume_Ioc, Real.volume_Ioc]
        congr 1
        rcases le_total 0 (sstar h) with hnn | hnp
        · rw [sub_zero, zero_sub, ENNReal.toReal_ofReal hnn,
            ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero, sub_zero]
        · rw [sub_zero, zero_sub, ENNReal.ofReal_of_nonpos hnp, ENNReal.toReal_zero,
            ENNReal.toReal_ofReal (by linarith), zero_sub, neg_neg]
      exact hsstar_tend.congr' (hF_eq.mono fun _ h => h.symm)
    · -- Exterior point of Z: either ‖w z‖ > R or ∃ k ≠ i, j, g k (w z) t0 > 0
      rw [indicator_of_notMem hzZ]
      have hzero : ∀ᶠ h in nhdsWithin (0 : ℝ) ({0}ᶜ), F h z = 0 := by
        simp only [Z, mem_ofPred_eq, not_and_or, not_le, not_forall] at hzZ
        rcases hzZ with hw_gt | ⟨k, hki, hkj, hgk_gt⟩
        · have hsm : ∀ᶠ h in nhds (0 : ℝ), M * |h| / ‖v j t0‖ < ‖w z‖ - R :=
            (tendsto_const_mul_abs_div_zero M ‖v j t0‖).eventually (Iio_mem_nhds (by linarith))
          filter_upwards [nhdsWithin_le_nhds hslice_sub, nhdsWithin_le_nhds hsm] with h hsl hsm'
          have hno : ∀ s, s ∉ Psl h z ∪ Msl h z := fun s hs => by
            have hs_le := (hsl z s hs).1
            have hxR : ‖Φ (z, s)‖ ≤ R := by
              rcases hs with hP | hM'
              · exact hP.1.1.1
              · exact hM'.1.1.1
            have hsu : ‖s • (sgn • u)‖ = |s| := by
              rw [norm_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
              rcases hsgn with rfl | rfl <;> simp
            have htri : ‖w z‖ ≤ ‖Φ (z, s)‖ + |s| := by
              rw [← hsu]; calc ‖w z‖ = ‖(w z + s • (sgn • u)) - s • (sgn • u)‖ := by abel_nf
                _ ≤ ‖w z + s • (sgn • u)‖ + ‖s • (sgn • u)‖ := norm_sub_le _ _
                _ = ‖Φ (z, s)‖ + ‖s • (sgn • u)‖ := by rw [hΦ_eq]
            linarith
          have hempP : Psl h z = ∅ := by ext s; simp only [mem_empty_iff_false, iff_false]; exact fun hs => hno s (Or.inl hs)
          have hempM : Msl h z = ∅ := by ext s; simp only [mem_empty_iff_false, iff_false]; exact fun hs => hno s (Or.inr hs)
          dsimp only [F]; rw [hempP, hempM, measure_empty]; simp
        · have hsm : ∀ᶠ h in nhds (0 : ℝ), (‖v k t0‖ / ‖v j t0‖ + 1) * (M * |h|) < g k (w z) t0 := by
            have ht : Tendsto (fun h : ℝ => (‖v k t0‖ / ‖v j t0‖ + 1) * (M * |h|)) (nhds 0) (𝓝 0) := by
              simpa using (tendsto_const_nhds (x := ‖v k t0‖ / ‖v j t0‖ + 1)).mul (tendsto_const_mul_abs_zero M)
            exact ht.eventually (Iio_mem_nhds hgk_gt)
          filter_upwards [nhdsWithin_le_nhds hslice_sub, nhdsWithin_le_nhds hLip, nhdsWithin_le_nhds hsm] with h hsl hL hsm'
          have hno : ∀ s, s ∉ Psl h z ∪ Msl h z := fun s hs => by
            have hs_le := (hsl z s hs).1
            have hxR : ‖Φ (z, s)‖ ≤ R := by
              rcases hs with hP | hM'
              · exact hP.1.1.1
              · exact hM'.1.1.1
            have hdiff_s : |g k (Φ (z, s)) t0 - g k (w z) t0| ≤ ‖v k t0‖ * |s| := by
              dsimp only [g]; rw [hΦ_eq z s, inner_add_left, inner_smul_left]
              have : inner ℝ (w z) (v k t0) + (starRingEnd ℝ) s * inner ℝ (sgn • u) (v k t0) - c k t0 -
                  (inner ℝ (w z) (v k t0) - c k t0) = s * inner ℝ (sgn • u) (v k t0) := by
                simp only [conj_trivial]; ring
              rw [this, abs_mul]
              have hbd : |inner ℝ (sgn • u) (v k t0)| ≤ ‖v k t0‖ := by
                have := abs_real_inner_le_norm (sgn • u) (v k t0)
                have hsu1 : ‖sgn • u‖ = 1 := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs]; rcases hsgn with rfl | rfl <;> simp
                rwa [hsu1, one_mul] at this
              nlinarith [abs_nonneg s]
            have h1 : ‖v k t0‖ * |s| ≤ (‖v k t0‖ / ‖v j t0‖) * (M * |h|) := by
              have : ‖v k t0‖ * (M * |h| / ‖v j t0‖) = (‖v k t0‖ / ‖v j t0‖) * (M * |h|) := by ring
              rw [← this]; exact mul_le_mul_of_nonneg_left hs_le (norm_nonneg _)
            have hgk_t0_pos : M * |h| < g k (Φ (z, s)) t0 := by rw [abs_le] at hdiff_s; linarith
            have hL' : |g k (Φ (z, s)) (t0 + h) - g k (Φ (z, s)) t0| ≤ M * |h| := hL k hki (Φ (z, s)) hxR
            have hMh : 0 ≤ M * |h| := mul_nonneg hM.le (abs_nonneg h)
            rcases hs with hP | hM'
            · have hle := hP.1.1.2 k hki; rw [abs_le] at hL'; linarith
            · have hle := hM'.1.1.2 k hki; linarith
          have hempP : Psl h z = ∅ := by ext s; simp only [mem_empty_iff_false, iff_false]; exact fun hs => hno s (Or.inl hs)
          have hempM : Msl h z = ∅ := by ext s; simp only [mem_empty_iff_false, iff_false]; exact fun hs => hno s (Or.inr hs)
          dsimp only [F]; rw [hempP, hempM, measure_empty]; simp
      exact tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm)

/- ### Section 3c: Single-cell derivative formula -/

private noncomputable def canonUnit {m : ℕ} (r0 : Fin m → E4) (i j : Fin m) : E4 :=
  if i < j then ‖r0 j - r0 i‖⁻¹ • (r0 j - r0 i) else ‖r0 i - r0 j‖⁻¹ • (r0 i - r0 j)

private def canonSgn {m : ℕ} (i j : Fin m) : ℝ :=
  if i < j then 1 else -1

private lemma canonUnit_symm {m : ℕ} (r0 : Fin m → E4) (i j : Fin m) (hij : i ≠ j) :
    canonUnit r0 j i = canonUnit r0 i j := by
  unfold canonUnit
  rcases lt_or_gt_of_ne hij with h | h
  · rw [if_neg (not_lt.mpr h.le), if_pos h]
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]

private lemma canonUnit_norm {m : ℕ} (r0 : Fin m → E4) (hinj : ∀ a b, a ≠ b → r0 a ≠ r0 b)
    (i j : Fin m) (hij : i ≠ j) : ‖canonUnit r0 i j‖ = 1 := by
  unfold canonUnit; split_ifs with h
  · have hne : r0 j - r0 i ≠ 0 := sub_ne_zero.mpr (hinj j i hij.symm)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  · have hne : r0 i - r0 j ≠ 0 := sub_ne_zero.mpr (hinj i j hij)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

private lemma canonSgn_eq {m : ℕ} (i j : Fin m) : canonSgn i j = 1 ∨ canonSgn i j = -1 := by
  unfold canonSgn; split_ifs <;> simp

private lemma canonUnit_dir {m : ℕ} (r0 : Fin m → E4) (i j : Fin m) :
    ‖r0 j - r0 i‖⁻¹ • (r0 j - r0 i) = canonSgn i j • canonUnit r0 i j := by
  unfold canonUnit canonSgn; split_ifs with h
  · rw [one_smul]
  · rw [neg_one_smul, ← smul_neg, neg_sub, norm_sub_rev]

private noncomputable def wallPt {m : ℕ} (r0 : Fin m → E4) (hinj : ∀ a b, a ≠ b → r0 a ≠ r0 b)
    (i j : Fin m) (z : E3) : E4 :=
  if hij : i ≠ j then
    frameMap (canonUnit r0 i j) (canonUnit_norm r0 hinj i j hij) (canonSgn i j)
      (‖r0 j - r0 i‖ / 2) (canonSgn_eq i j) (z, 0)
  else 0

private def wallSet {m : ℕ} (r0 : Fin m → E4) (hinj : ∀ a b, a ≠ b → r0 a ≠ r0 b)
    (i j : Fin m) (R : ℝ) : Set E3 :=
  {z : E3 | ‖wallPt r0 hinj i j z‖ ≤ R ∧ ∀ k : Fin m, k ≠ i → k ≠ j →
    inner ℝ (wallPt r0 hinj i j z) (r0 k - r0 i) - ‖r0 k - r0 i‖ ^ 2 / 2 ≤ 0}

private lemma bad_set_tendsto_zero {m : ℕ} (r0 : Fin m → E4)
    (hinj : ∀ a b, a ≠ b → r0 a ≠ r0 b) (i : Fin m) {R M : ℝ} (hR : 0 < R) (hM : 0 < M) :
    let Bad : ℝ → Set E4 := fun h =>
      ⋃ (a ∈ Finset.univ.erase i) (b ∈ (Finset.univ.erase i).erase a),
        {x : E4 | ‖x‖ ≤ R ∧
          |inner ℝ x (r0 a - r0 i) - ‖r0 a - r0 i‖ ^ 2 / 2| ≤ 2 * M * |h| ∧
          |inner ℝ x (r0 b - r0 i) - ‖r0 b - r0 i‖ ^ 2 / 2| ≤ 2 * M * |h|}
    Tendsto (fun h : ℝ => (volume (Bad h)).toReal / |h|) (nhdsWithin 0 ({0}ᶜ)) (𝓝 0) := by
  intro Bad
  have hpair : ∀ a ∈ Finset.univ.erase i, ∀ b ∈ (Finset.univ.erase i).erase a,
      ∃ C ≥ 0, ∀ᶠ h in nhdsWithin (0 : ℝ) ({0}ᶜ),
        volume {x : E4 | ‖x‖ ≤ R ∧
          |inner ℝ x (r0 a - r0 i) - ‖r0 a - r0 i‖ ^ 2 / 2| ≤ 2 * M * |h| ∧
          |inner ℝ x (r0 b - r0 i) - ‖r0 b - r0 i‖ ^ 2 / 2| ≤ 2 * M * |h|} ≤
          ENNReal.ofReal (C * h ^ 2) := fun a ha b hb => by
    have hai : a ≠ i := (Finset.mem_erase.mp ha).1
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbi : b ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    have hva : r0 a - r0 i ≠ 0 := sub_ne_zero.mpr (hinj a i hai)
    have hvb : r0 b - r0 i ≠ 0 := sub_ne_zero.mpr (hinj b i hbi)
    have hvab : r0 a - r0 i ≠ r0 b - r0 i := fun heq => hba (by_contra fun hne => hinj b a hne (sub_left_inj.mp heq).symm)
    obtain ⟨δ, hδ, C, hC, hbd⟩ := bad_pair_measure_le hva hvb hvab hR
    refine ⟨C * (2 * M) ^ 2, by positivity, ?_⟩
    have hsm : ∀ᶠ h in nhds (0 : ℝ), 2 * M * |h| < δ :=
      (tendsto_const_mul_abs_zero (2 * M)).eventually (Iio_mem_nhds hδ)
    filter_upwards [nhdsWithin_le_nhds hsm, self_mem_nhdsWithin] with h hh hh0
    have hpos : 0 < 2 * M * |h| := mul_pos (by linarith) (abs_pos.mpr hh0)
    have hle := hbd (2 * M * |h|) hpos hh
    have hsq : C * (2 * M * |h|) ^ 2 = C * (2 * M) ^ 2 * h ^ 2 := by rw [mul_pow, sq_abs]; ring
    simpa only [hsq] using hle
  choose C hC hC_ev using hpair
  let C' : Fin m → Fin m → ℝ := fun a b =>
    if ha : a ∈ Finset.univ.erase i then
      if hb : b ∈ (Finset.univ.erase i).erase a then C a ha b hb else 0
    else 0
  let Ctot : ℝ := ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a, C' a b
  have hBad_le : ∀ᶠ h in nhdsWithin (0 : ℝ) ({0}ᶜ), (volume (Bad h)).toReal ≤ Ctot * h ^ 2 := by
    have hall : ∀ᶠ h in nhdsWithin (0 : ℝ) ({0}ᶜ),
        ∀ a ∈ Finset.univ.erase i, ∀ b ∈ (Finset.univ.erase i).erase a,
          volume {x : E4 | ‖x‖ ≤ R ∧
            |inner ℝ x (r0 a - r0 i) - ‖r0 a - r0 i‖ ^ 2 / 2| ≤ 2 * M * |h| ∧
            |inner ℝ x (r0 b - r0 i) - ‖r0 b - r0 i‖ ^ 2 / 2| ≤ 2 * M * |h|} ≤
            ENNReal.ofReal (C' a b * h ^ 2) := by
      rw [Filter.eventually_all_finset]; intro a ha
      rw [Filter.eventually_all_finset]; intro b hb
      simpa only [C', ha, hb, ↓reduceDIte] using hC_ev a ha b hb
    filter_upwards [hall] with h hh
    have hle_enn : volume (Bad h) ≤ ENNReal.ofReal (Ctot * h ^ 2) := by
      calc volume (Bad h)
          ≤ ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
              volume {x : E4 | ‖x‖ ≤ R ∧
                |inner ℝ x (r0 a - r0 i) - ‖r0 a - r0 i‖ ^ 2 / 2| ≤ 2 * M * |h| ∧
                |inner ℝ x (r0 b - r0 i) - ‖r0 b - r0 i‖ ^ 2 / 2| ≤ 2 * M * |h|} :=
            (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun a _ => measure_biUnion_finset_le _ _)
        _ ≤ ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
              ENNReal.ofReal (C' a b * h ^ 2) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hh a ha b hb
        _ = ENNReal.ofReal (Ctot * h ^ 2) := by
            rw [Finset.sum_mul]
            rw [ENNReal.ofReal_sum_of_nonneg (fun a ha => by
              rw [Finset.sum_mul]; exact Finset.sum_nonneg fun b hb => by
                simp only [C', ha, hb, ↓reduceDIte]; exact mul_nonneg (hC a ha b hb) (sq_nonneg h))]
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun b hb => by
              simp only [C', ha, hb, ↓reduceDIte]; exact mul_nonneg (hC a ha b hb) (sq_nonneg h))]
    have hCtot_nn : 0 ≤ Ctot := Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => by
      simp only [C', ha, hb, ↓reduceDIte]; exact hC a ha b hb
    calc (volume (Bad h)).toReal ≤ (ENNReal.ofReal (Ctot * h ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle_enn
      _ = Ctot * h ^ 2 := ENNReal.toReal_ofReal (mul_nonneg hCtot_nn (sq_nonneg h))
  refine squeeze_zero' (g := fun h : ℝ => Ctot * |h|) (Eventually.of_forall fun h => div_nonneg ENNReal.toReal_nonneg (abs_nonneg h)) ?_ ?_
  · filter_upwards [hBad_le, self_mem_nhdsWithin] with h hh hh0
    have : (volume (Bad h)).toReal / |h| ≤ (Ctot * h ^ 2) / |h| :=
      div_le_div_of_nonneg_right hh (abs_nonneg h)
    have hsq : (Ctot * h ^ 2) / |h| = Ctot * |h| := by
      rw [← sq_abs h, sq, mul_div_assoc, mul_div_cancel_left₀ _ (abs_pos.mpr hh0).ne']
    rwa [hsq] at this
  · exact (tendsto_const_mul_abs_zero Ctot).mono_left nhdsWithin_le_nhds

private lemma cell_lipschitz_bound {m : ℕ} (r : Fin m → ℝ → E4) (r' : Fin m → E4) (t0 : ℝ)
    (hr : ∀ a, HasDerivAt (r a) (r' a) t0) (i : Fin m) {R : ℝ} (hR : 0 < R) :
    ∃ M > 0, ∀ᶠ h in nhds (0 : ℝ), ∀ k : Fin m, k ≠ i → ∀ x : E4, ‖x‖ ≤ R →
      |(inner ℝ x (r k (t0 + h) - r i (t0 + h)) - ‖r k (t0 + h) - r i (t0 + h)‖ ^ 2 / 2) -
       (inner ℝ x (r k t0 - r i t0) - ‖r k t0 - r i t0‖ ^ 2 / 2)| ≤ M * |h| := by
  let v : Fin m → ℝ → E4 := fun k t => r k t - r i t
  let v' : Fin m → E4 := fun k => r' k - r' i
  let c : Fin m → ℝ → ℝ := fun k t => ‖v k t‖ ^ 2 / 2
  let c' : Fin m → ℝ := fun k => inner ℝ (v k t0) (v' k)
  let g : Fin m → E4 → ℝ → ℝ := fun k x t => inner ℝ x (v k t) - c k t
  let M : ℝ := 1 + ∑ k : Fin m, (R * (‖v' k‖ + 1) + (|c' k| + 1))
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ k : Fin m, (R * (‖v' k‖ + 1) + (|c' k| + 1)) :=
      Finset.sum_nonneg fun k _ => by positivity
    linarith
  refine ⟨M, hM_pos, ?_⟩
  have hper : ∀ k : Fin m, ∀ᶠ h in nhds (0 : ℝ),
      ‖v k (t0 + h) - v k t0‖ ≤ (‖v' k‖ + 1) * |h| ∧
      |c k (t0 + h) - c k t0| ≤ (|c' k| + 1) * |h| := fun k => by
    have hvd : HasDerivAt (v k) (v' k) t0 := (hr k).sub (hr i)
    have hcd : HasDerivAt (c k) (c' k) t0 := by
      have h1 := hvd.inner ℝ hvd
      have h2 : (fun t => inner ℝ (v k t) (v k t) / 2) = c k := by
        ext t; simp only [c, real_inner_self_eq_norm_sq]
      rw [← h2]
      exact (h1.div_const 2).congr_deriv (by dsimp only [c']; rw [real_inner_comm (v' k) (v k t0)]; ring)
    have hcomp : Tendsto (fun h : ℝ => t0 + h) (nhds 0) (𝓝 t0) := tendsto_add_zero t0
    have hv_ev : ∀ᶠ h in nhds (0 : ℝ), ‖v k (t0 + h) - v k t0‖ ≤ (‖v' k‖ + 1) * |h| := by
      have h2 := (hasDerivAt_iff_isLittleO.mp hvd).bound (by norm_num : (0 : ℝ) < 1)
      filter_upwards [hcomp.eventually h2] with h hh
      simp only [add_sub_cancel_left, one_mul, Real.norm_eq_abs] at hh
      calc ‖v k (t0 + h) - v k t0‖
          = ‖(v k (t0 + h) - v k t0 - h • v' k) + h • v' k‖ := by abel_nf
        _ ≤ ‖v k (t0 + h) - v k t0 - h • v' k‖ + ‖h • v' k‖ := norm_add_le _ _
        _ ≤ |h| + |h| * ‖v' k‖ := by rw [norm_smul, Real.norm_eq_abs]; linarith
        _ = (‖v' k‖ + 1) * |h| := by ring
    have hc_ev : ∀ᶠ h in nhds (0 : ℝ), |c k (t0 + h) - c k t0| ≤ (|c' k| + 1) * |h| := by
      have h2 := (hasDerivAt_iff_isLittleO.mp hcd).bound (by norm_num : (0 : ℝ) < 1)
      filter_upwards [hcomp.eventually h2] with h hh
      simp only [add_sub_cancel_left, one_mul, Real.norm_eq_abs, smul_eq_mul] at hh
      calc |c k (t0 + h) - c k t0|
          = |(c k (t0 + h) - c k t0 - h * c' k) + h * c' k| := by ring_nf
        _ ≤ |c k (t0 + h) - c k t0 - h * c' k| + |h * c' k| := abs_add_le _ _
        _ = |c k (t0 + h) - c k t0 - h * c' k| + |h| * |c' k| := by rw [abs_mul]
        _ ≤ |h| + |h| * |c' k| := by linarith
        _ = (|c' k| + 1) * |h| := by ring
    exact hv_ev.and hc_ev
  filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun k _ => hper k] with h hh k _ x hxR
  obtain ⟨hvk, hck⟩ := hh k (Finset.mem_univ k)
  have hterm_le : R * (‖v' k‖ + 1) + (|c' k| + 1) ≤ M := by
    have h1 : R * (‖v' k‖ + 1) + (|c' k| + 1) ≤ ∑ l : Fin m, (R * (‖v' l‖ + 1) + (|c' l| + 1)) :=
      Finset.single_le_sum (f := fun l : Fin m => R * (‖v' l‖ + 1) + (|c' l| + 1))
        (fun l _ => by positivity) (Finset.mem_univ k)
    linarith
  have hdiff : g k x (t0 + h) - g k x t0 = inner ℝ x (v k (t0 + h) - v k t0) - (c k (t0 + h) - c k t0) := by
    dsimp only [g]; conv_rhs => rw [inner_sub_right]
    ring
  change |g k x (t0 + h) - g k x t0| ≤ M * |h|
  rw [hdiff]
  calc |inner ℝ x (v k (t0 + h) - v k t0) - (c k (t0 + h) - c k t0)|
      ≤ |inner ℝ x (v k (t0 + h) - v k t0)| + |c k (t0 + h) - c k t0| := abs_sub _ _
    _ ≤ ‖x‖ * ‖v k (t0 + h) - v k t0‖ + (|c' k| + 1) * |h| :=
        add_le_add (abs_real_inner_le_norm _ _) hck
    _ ≤ R * ((‖v' k‖ + 1) * |h|) + (|c' k| + 1) * |h| :=
        add_le_add (mul_le_mul hxR hvk (norm_nonneg _) hR.le) (le_refl _)
    _ = (R * (‖v' k‖ + 1) + (|c' k| + 1)) * |h| := by ring
    _ ≤ M * |h| := mul_le_mul_of_nonneg_right hterm_le (abs_nonneg h)

private lemma cell_bad_decomp {m : ℕ} (r : Fin m → ℝ → E4) (t0 : ℝ)
    (i : Fin m) {R M : ℝ} (hM : 0 < M)
    (hLip : ∀ᶠ h in nhds (0 : ℝ), ∀ k : Fin m, k ≠ i → ∀ x : E4, ‖x‖ ≤ R →
      |(inner ℝ x (r k (t0 + h) - r i (t0 + h)) - ‖r k (t0 + h) - r i (t0 + h)‖ ^ 2 / 2) -
       (inner ℝ x (r k t0 - r i t0) - ‖r k t0 - r i t0‖ ^ 2 / 2)| ≤ M * |h|) :
    let K : ℝ → Set E4 := fun t =>
      {x : E4 | ‖x‖ ≤ R ∧ ∀ k : Fin m, k ≠ i →
        inner ℝ x (r k t - r i t) - ‖r k t - r i t‖ ^ 2 / 2 ≤ 0}
    let Bad : ℝ → Set E4 := fun h =>
      ⋃ (a ∈ Finset.univ.erase i) (b ∈ (Finset.univ.erase i).erase a),
        {x : E4 | ‖x‖ ≤ R ∧
          |inner ℝ x (r a t0 - r i t0) - ‖r a t0 - r i t0‖ ^ 2 / 2| ≤ 2 * M * |h| ∧
          |inner ℝ x (r b t0 - r i t0) - ‖r b t0 - r i t0‖ ^ 2 / 2| ≤ 2 * M * |h|}
    let Plus : Fin m → ℝ → Set E4 := fun j h =>
      {x : E4 | x ∈ K (t0 + h) \ K t0 ∧ x ∉ Bad h ∧
        0 < inner ℝ x (r j t0 - r i t0) - ‖r j t0 - r i t0‖ ^ 2 / 2}
    let Minus : Fin m → ℝ → Set E4 := fun j h =>
      {x : E4 | x ∈ K t0 \ K (t0 + h) ∧ x ∉ Bad h ∧
        0 < inner ℝ x (r j (t0 + h) - r i (t0 + h)) - ‖r j (t0 + h) - r i (t0 + h)‖ ^ 2 / 2}
    ∀ᶠ h in nhdsWithin (0 : ℝ) ({0}ᶜ),
      |((volume (K (t0 + h))).toReal - (volume (K t0)).toReal) / h -
        ∑ j ∈ Finset.univ.erase i, ((volume (Plus j h)).toReal - (volume (Minus j h)).toReal) / h| ≤
      2 * ((volume (Bad h)).toReal / |h|) := by
  intro K Bad Plus Minus
  let g : Fin m → E4 → ℝ → ℝ := fun k x t => inner ℝ x (r k t - r i t) - ‖r k t - r i t‖ ^ 2 / 2
  have hg_cont : ∀ k t, Continuous (fun x : E4 => g k x t) := fun k t =>
    (continuous_id.inner continuous_const).sub continuous_const
  have hK_meas : ∀ t, MeasurableSet (K t) := fun t => by
    have heq : K t = {x : E4 | ‖x‖ ≤ R} ∩ ⋂ (k : Fin m) (_ : k ≠ i), {x : E4 | g k x t ≤ 0} := by
      ext x; simp [K, g]
    rw [heq]
    exact (measurableSet_le continuous_norm.measurable measurable_const).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        measurableSet_le (hg_cont k t).measurable measurable_const)
  have hBad_meas : ∀ h, MeasurableSet (Bad h) := fun h =>
    Finset.measurableSet_biUnion _ fun a _ => Finset.measurableSet_biUnion _ fun b _ =>
      (measurableSet_le continuous_norm.measurable measurable_const).inter
        ((measurableSet_le (hg_cont a t0).abs.measurable measurable_const).inter
          (measurableSet_le (hg_cont b t0).abs.measurable measurable_const))
  have hPlus_meas : ∀ j h, MeasurableSet (Plus j h) := fun j h =>
    ((hK_meas (t0 + h)).diff (hK_meas t0)).inter
      ((hBad_meas h).compl.inter (measurableSet_lt measurable_const (hg_cont j t0).measurable))
  have hMinus_meas : ∀ j h, MeasurableSet (Minus j h) := fun j h =>
    ((hK_meas t0).diff (hK_meas (t0 + h))).inter
      ((hBad_meas h).compl.inter (measurableSet_lt measurable_const (hg_cont j (t0 + h)).measurable))
  have hK_fin : ∀ t, volume (K t) ≠ ⊤ := fun t =>
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne
      (measure_mono fun x hx => by rw [mem_closedBall, dist_zero_right]; exact hx.1)
  filter_upwards [nhdsWithin_le_nhds hLip, self_mem_nhdsWithin] with h hL _hh0
  have hP_union : (K (t0 + h) \ K t0) \ Bad h = ⋃ j ∈ Finset.univ.erase i, Plus j h := by
    ext x; simp only [Plus, Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hxB⟩
      simp only [K, mem_ofPred_eq, not_and_or, not_le, not_forall] at hx2
      rcases hx2 with hlt | ⟨j, hji, hpos⟩
      · exact absurd hx1.1 (not_le.mpr hlt)
      · exact ⟨j, hji, ⟨hx1, fun hK => by linarith [hK.2 j hji]⟩, hxB, hpos⟩
    · rintro ⟨j, _, ⟨hx1, hx2⟩, hxB, _⟩; exact ⟨⟨hx1, hx2⟩, hxB⟩
  have hM_union : (K t0 \ K (t0 + h)) \ Bad h = ⋃ j ∈ Finset.univ.erase i, Minus j h := by
    ext x; simp only [Minus, Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hxB⟩
      simp only [K, mem_ofPred_eq, not_and_or, not_le, not_forall] at hx2
      rcases hx2 with hlt | ⟨j, hji, hpos⟩
      · exact absurd hx1.1 (not_le.mpr hlt)
      · exact ⟨j, hji, ⟨hx1, fun hK => by linarith [hK.2 j hji]⟩, hxB, hpos⟩
    · rintro ⟨j, _, ⟨hx1, hx2⟩, hxB, _⟩; exact ⟨⟨hx1, hx2⟩, hxB⟩
  have hP_disj : Set.PairwiseDisjoint (Finset.univ.erase i : Set (Fin m)) (fun j => Plus j h) := by
    intro a ha b hb hab
    change Disjoint (Plus a h) (Plus b h)
    rw [Set.disjoint_left]; intro x hxA hxB
    have hai : a ≠ i := (Finset.mem_erase.mp ha).1
    have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
    have ha_bd : |g a x t0| ≤ 2 * M * |h| := by
      have h1 : |g a x (t0 + h) - g a x t0| ≤ M * |h| := hL a hai x hxA.1.1.1
      have h2 : g a x (t0 + h) ≤ 0 := hxA.1.1.2 a hai
      have h3 : 0 < g a x t0 := hxA.2.2
      have hMh : 0 ≤ M * |h| := mul_nonneg hM.le (abs_nonneg h)
      rw [abs_of_pos h3]; rw [abs_le] at h1; linarith
    have hb_bd : |g b x t0| ≤ 2 * M * |h| := by
      have h1 : |g b x (t0 + h) - g b x t0| ≤ M * |h| := hL b hbi x hxB.1.1.1
      have h2 : g b x (t0 + h) ≤ 0 := hxB.1.1.2 b hbi
      have h3 : 0 < g b x t0 := hxB.2.2
      have hMh : 0 ≤ M * |h| := mul_nonneg hM.le (abs_nonneg h)
      rw [abs_of_pos h3]; rw [abs_le] at h1; linarith
    exact hxA.2.1 (mem_iUnion₂.mpr ⟨a, ha, mem_iUnion₂.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hb⟩,
      hxA.1.1.1, ha_bd, hb_bd⟩⟩)
  have hM_disj : Set.PairwiseDisjoint (Finset.univ.erase i : Set (Fin m)) (fun j => Minus j h) := by
    intro a ha b hb hab
    change Disjoint (Minus a h) (Minus b h)
    rw [Set.disjoint_left]; intro x hxA hxB
    have hai : a ≠ i := (Finset.mem_erase.mp ha).1
    have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
    have ha_bd : |g a x t0| ≤ 2 * M * |h| := by
      have h1 : |g a x (t0 + h) - g a x t0| ≤ M * |h| := hL a hai x hxA.1.1.1
      have h2 : g a x t0 ≤ 0 := hxA.1.1.2 a hai
      have h3 : 0 < g a x (t0 + h) := hxA.2.2
      have hMh : 0 ≤ M * |h| := mul_nonneg hM.le (abs_nonneg h)
      rw [abs_of_nonpos h2]; rw [abs_le] at h1; linarith
    have hb_bd : |g b x t0| ≤ 2 * M * |h| := by
      have h1 : |g b x (t0 + h) - g b x t0| ≤ M * |h| := hL b hbi x hxB.1.1.1
      have h2 : g b x t0 ≤ 0 := hxB.1.1.2 b hbi
      have h3 : 0 < g b x (t0 + h) := hxB.2.2
      have hMh : 0 ≤ M * |h| := mul_nonneg hM.le (abs_nonneg h)
      rw [abs_of_nonpos h2]; rw [abs_le] at h1; linarith
    exact hxA.2.1 (mem_iUnion₂.mpr ⟨a, ha, mem_iUnion₂.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hb⟩,
      hxA.1.1.1, ha_bd, hb_bd⟩⟩)
  have hvolP_sum : (volume ((K (t0 + h) \ K t0) \ Bad h)).toReal =
      ∑ j ∈ Finset.univ.erase i, (volume (Plus j h)).toReal := by
    rw [hP_union, measure_biUnion_finset hP_disj (fun j _ => hPlus_meas j h),
      ENNReal.toReal_sum fun j _ => ne_top_of_le_ne_top (hK_fin (t0 + h)) (measure_mono fun x hx => hx.1.1)]
  have hvolM_sum : (volume ((K t0 \ K (t0 + h)) \ Bad h)).toReal =
      ∑ j ∈ Finset.univ.erase i, (volume (Minus j h)).toReal := by
    rw [hM_union, measure_biUnion_finset hM_disj (fun j _ => hMinus_meas j h),
      ENNReal.toReal_sum fun j _ => ne_top_of_le_ne_top (hK_fin t0) (measure_mono fun x hx => hx.1.1)]
  have hdiff_id : (volume (K (t0 + h))).toReal - (volume (K t0)).toReal =
      (volume (K (t0 + h) \ K t0)).toReal - (volume (K t0 \ K (t0 + h))).toReal := by
    have h1 : K (t0 + h) = (K (t0 + h) ∩ K t0) ∪ (K (t0 + h) \ K t0) := (inter_union_sdiff _ _).symm
    have h2 : K t0 = (K (t0 + h) ∩ K t0) ∪ (K t0 \ K (t0 + h)) := by
      rw [inter_comm]; exact (inter_union_sdiff _ _).symm
    have h1v := measure_union (μ := volume) (disjoint_sdiff_self_right.mono_left (inter_subset_right (s := K (t0 + h)))) ((hK_meas (t0 + h)).diff (hK_meas t0))
    have h2v := measure_union (μ := volume) (disjoint_sdiff_self_right.mono_left (inter_subset_left (t := K t0))) ((hK_meas t0).diff (hK_meas (t0 + h)))
    rw [← h1] at h1v; rw [← h2] at h2v
    have hfin_int : volume (K (t0 + h) ∩ K t0) ≠ ⊤ :=
      ne_top_of_le_ne_top (hK_fin t0) (measure_mono inter_subset_right)
    have hfin_d1 : volume (K (t0 + h) \ K t0) ≠ ⊤ :=
      ne_top_of_le_ne_top (hK_fin (t0 + h)) (measure_mono sdiff_subset)
    have hfin_d2 : volume (K t0 \ K (t0 + h)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hK_fin t0) (measure_mono sdiff_subset)
    have h1r := congrArg ENNReal.toReal h1v
    have h2r := congrArg ENNReal.toReal h2v
    rw [ENNReal.toReal_add hfin_int hfin_d1] at h1r
    rw [ENNReal.toReal_add hfin_int hfin_d2] at h2r
    linarith
  have herr_sdiff : ∀ A : Set E4, MeasurableSet A → volume A ≠ ⊤ →
      0 ≤ (volume A).toReal - (volume (A \ Bad h)).toReal ∧
      (volume A).toReal - (volume (A \ Bad h)).toReal ≤ (volume (Bad h)).toReal := fun A _ hAfin => by
    have hBad_fin : volume (Bad h) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_closedBall_lt_top.ne
        (measure_mono fun x hx => by
          simp only [Bad, mem_iUnion, mem_ofPred_eq] at hx
          obtain ⟨_, _, _, _, hxR, _, _⟩ := hx
          rwa [mem_closedBall, dist_zero_right])
    have h1 : volume (A \ Bad h) ≤ volume A := measure_mono sdiff_subset
    have h2 : volume A ≤ volume (A \ Bad h) + volume (Bad h) :=
      (measure_mono (fun x hx => by by_cases hxB : x ∈ Bad h; exact Or.inr hxB; exact Or.inl ⟨hx, hxB⟩)).trans
        (measure_union_le _ _)
    have h1r := ENNReal.toReal_mono hAfin h1
    have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hAfin h1, hBad_fin⟩) h2
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top hAfin h1) hBad_fin] at h2r
    exact ⟨by linarith, by linarith⟩
  have he1 := herr_sdiff (K (t0 + h) \ K t0) ((hK_meas (t0 + h)).diff (hK_meas t0))
    (ne_top_of_le_ne_top (hK_fin (t0 + h)) (measure_mono sdiff_subset))
  have he2 := herr_sdiff (K t0 \ K (t0 + h)) ((hK_meas t0).diff (hK_meas (t0 + h)))
    (ne_top_of_le_ne_top (hK_fin t0) (measure_mono sdiff_subset))
  have hnum_bd : |((volume (K (t0 + h))).toReal - (volume (K t0)).toReal) -
      ∑ j ∈ Finset.univ.erase i, ((volume (Plus j h)).toReal - (volume (Minus j h)).toReal)| ≤
      2 * (volume (Bad h)).toReal := by
    rw [hdiff_id, Finset.sum_sub_distrib, ← hvolP_sum, ← hvolM_sum]
    rw [abs_le]; constructor <;> linarith
  have hrewrite : ((volume (K (t0 + h))).toReal - (volume (K t0)).toReal) / h -
      ∑ j ∈ Finset.univ.erase i, ((volume (Plus j h)).toReal - (volume (Minus j h)).toReal) / h =
      (((volume (K (t0 + h))).toReal - (volume (K t0)).toReal) -
        ∑ j ∈ Finset.univ.erase i, ((volume (Plus j h)).toReal - (volume (Minus j h)).toReal)) / h := by
    rw [← Finset.sum_div]; ring
  rw [hrewrite, abs_div]
  calc |((volume (K (t0 + h))).toReal - (volume (K t0)).toReal) -
        ∑ j ∈ Finset.univ.erase i, ((volume (Plus j h)).toReal - (volume (Minus j h)).toReal)| / |h|
      ≤ (2 * (volume (Bad h)).toReal) / |h| := div_le_div_of_nonneg_right hnum_bd (abs_nonneg h)
    _ = 2 * ((volume (Bad h)).toReal / |h|) := mul_div_assoc _ _ _

private lemma cell_hasDerivAt {m : ℕ} (r : Fin m → ℝ → E4) (r' : Fin m → E4) (t0 : ℝ)
    (hr : ∀ a, HasDerivAt (r a) (r' a) t0) (hinj : ∀ a b, a ≠ b → r a t0 ≠ r b t0)
    (i : Fin m) {R : ℝ} (hR : 0 < R) :
    let K : ℝ → Set E4 := fun t =>
      {x : E4 | ‖x‖ ≤ R ∧ ∀ k : Fin m, k ≠ i →
        inner ℝ x (r k t - r i t) - ‖r k t - r i t‖ ^ 2 / 2 ≤ 0}
    HasDerivAt (fun t => (volume (K t)).toReal)
      (∑ j ∈ Finset.univ.erase i,
        ∫ z in wallSet (fun a => r a t0) hinj i j R,
          (inner ℝ (r j t0 - r i t0) (r' j - r' i) -
            inner ℝ (wallPt (fun a => r a t0) hinj i j z) (r' j - r' i)) /
          ‖r j t0 - r i t0‖) t0 := by
  intro K
  obtain ⟨M, hM, hLip⟩ := cell_lipschitz_bound r r' t0 hr i hR
  let Bad : ℝ → Set E4 := fun h =>
    ⋃ (a ∈ Finset.univ.erase i) (b ∈ (Finset.univ.erase i).erase a),
      {x : E4 | ‖x‖ ≤ R ∧
        |inner ℝ x (r a t0 - r i t0) - ‖r a t0 - r i t0‖ ^ 2 / 2| ≤ 2 * M * |h| ∧
        |inner ℝ x (r b t0 - r i t0) - ‖r b t0 - r i t0‖ ^ 2 / 2| ≤ 2 * M * |h|}
  let Plus : Fin m → ℝ → Set E4 := fun j h =>
    {x : E4 | x ∈ K (t0 + h) \ K t0 ∧ x ∉ Bad h ∧
      0 < inner ℝ x (r j t0 - r i t0) - ‖r j t0 - r i t0‖ ^ 2 / 2}
  let Minus : Fin m → ℝ → Set E4 := fun j h =>
    {x : E4 | x ∈ K t0 \ K (t0 + h) ∧ x ∉ Bad h ∧
      0 < inner ℝ x (r j (t0 + h) - r i (t0 + h)) - ‖r j (t0 + h) - r i (t0 + h)‖ ^ 2 / 2}
  have hBad_o : Tendsto (fun h : ℝ => (volume (Bad h)).toReal / |h|) (nhdsWithin 0 ({0}ᶜ)) (𝓝 0) :=
    bad_set_tendsto_zero (fun k => r k t0) hinj i hR hM
  have hdecomp := cell_bad_decomp r t0 i hM hLip
  rw [hasDerivAt_iff_tendsto_slope]
  have hmap : Tendsto (fun t : ℝ => t - t0) (nhdsWithin t0 ({t0}ᶜ)) (nhdsWithin 0 ({0}ᶜ)) := by
    rw [tendsto_nhdsWithin_iff]
    have hsub0 : Tendsto (fun t : ℝ => t - t0) (𝓝 t0) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto id (𝓝 t0) (𝓝 t0)).sub (tendsto_const_nhds (x := t0))
    refine ⟨hsub0.mono_left nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin fun t ht => by simp only [mem_compl_iff, mem_singleton_iff] at ht ⊢; exact sub_ne_zero.mpr ht⟩
  have hsum_tend : Tendsto (fun h : ℝ =>
      ∑ j ∈ Finset.univ.erase i, ((volume (Plus j h)).toReal - (volume (Minus j h)).toReal) / h)
      (nhdsWithin 0 ({0}ᶜ))
      (𝓝 (∑ j ∈ Finset.univ.erase i,
        ∫ z in wallSet (fun a => r a t0) hinj i j R,
          (inner ℝ (r j t0 - r i t0) (r' j - r' i) -
            inner ℝ (wallPt (fun a => r a t0) hinj i j z) (r' j - r' i)) /
          ‖r j t0 - r i t0‖)) := by
    refine tendsto_finsetSum (Finset.univ.erase i) fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hw_eq : ∀ z : E3, wallPt (fun a => r a t0) hinj i j z =
        frameMap (canonUnit (fun a => r a t0) i j) (canonUnit_norm _ hinj i j hij)
          (canonSgn i j) (‖r j t0 - r i t0‖ / 2) (canonSgn_eq i j) (z, 0) := fun z => by
      simp only [wallPt, dif_pos hij]
    have hZ_eq : wallSet (fun a => r a t0) hinj i j R =
        {z : E3 | ‖frameMap (canonUnit (fun a => r a t0) i j) (canonUnit_norm _ hinj i j hij)
          (canonSgn i j) (‖r j t0 - r i t0‖ / 2) (canonSgn_eq i j) (z, 0)‖ ≤ R ∧
          ∀ k : Fin m, k ≠ i → k ≠ j →
            inner ℝ (frameMap (canonUnit (fun a => r a t0) i j) (canonUnit_norm _ hinj i j hij)
              (canonSgn i j) (‖r j t0 - r i t0‖ / 2) (canonSgn_eq i j) (z, 0))
              (r k t0 - r i t0) - ‖r k t0 - r i t0‖ ^ 2 / 2 ≤ 0} := by
      ext z; simp only [wallSet, mem_ofPred_eq, hw_eq]
    rw [hZ_eq]
    simp_rw [hw_eq]
    exact wall_slice_tendsto r r' t0 hr hinj i j hij hR hM
      (canonUnit (fun a => r a t0) i j) (canonUnit_norm (fun a => r a t0) hinj i j hij)
      (canonSgn i j) (canonSgn_eq i j) (canonUnit_dir (fun a => r a t0) i j) hLip
  have herr_zero : Tendsto (fun h : ℝ =>
      ((volume (K (t0 + h))).toReal - (volume (K t0)).toReal) / h -
        ∑ j ∈ Finset.univ.erase i, ((volume (Plus j h)).toReal - (volume (Minus j h)).toReal) / h)
      (nhdsWithin 0 ({0}ᶜ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hdecomp ?_
    have h2 := (tendsto_const_nhds (x := (2 : ℝ))).mul hBad_o
    rwa [mul_zero] at h2
  have hmain_h : Tendsto (fun h : ℝ => ((volume (K (t0 + h))).toReal - (volume (K t0)).toReal) / h)
      (nhdsWithin 0 ({0}ᶜ))
      (𝓝 (∑ j ∈ Finset.univ.erase i,
        ∫ z in wallSet (fun a => r a t0) hinj i j R,
          (inner ℝ (r j t0 - r i t0) (r' j - r' i) -
            inner ℝ (wallPt (fun a => r a t0) hinj i j z) (r' j - r' i)) /
          ‖r j t0 - r i t0‖)) := by
    simpa using herr_zero.add hsum_tend
  refine (hmain_h.comp hmap).congr' (Eventually.mono self_mem_nhdsWithin fun t _ => ?_)
  simp only [Function.comp_apply, slope_def_field, add_sub_cancel]

/- ### Section 4: Voronoi Partition, Csikós Derivative Formula, and Annulus Monotonicity -/

private lemma voronoi_partition_volume {m : ℕ} (c : Fin m → E4)
    (hinj : ∀ a b, a ≠ b → c a ≠ c b) {R : ℝ} (hR : 0 < R) :
    V4 c R = ∑ i : Fin m, (volume {u : E4 | ‖u‖ ≤ R ∧ ∀ k : Fin m, k ≠ i →
      inner ℝ u (c k - c i) - ‖c k - c i‖ ^ 2 / 2 ≤ 0}).toReal := by
  let C : Fin m → Set E4 := fun i =>
    {x : E4 | ‖x - c i‖ ≤ R ∧ ∀ k : Fin m, ‖x - c i‖ ≤ ‖x - c k‖}
  let K : Fin m → Set E4 := fun i =>
    {u : E4 | ‖u‖ ≤ R ∧ ∀ k : Fin m, k ≠ i → inner ℝ u (c k - c i) - ‖c k - c i‖ ^ 2 / 2 ≤ 0}
  have hC_meas : ∀ i, MeasurableSet (C i) := fun i => by
    have heq : C i = {x : E4 | ‖x - c i‖ ≤ R} ∩ ⋂ k : Fin m, {x : E4 | ‖x - c i‖ ≤ ‖x - c k‖} := by
      ext x; simp [C]
    rw [heq]
    exact (measurableSet_le (continuous_id.sub continuous_const).norm.measurable measurable_const).inter
      (MeasurableSet.iInter fun k => measurableSet_le
        (continuous_id.sub continuous_const).norm.measurable
        (continuous_id.sub continuous_const).norm.measurable)
  have hC_eq_K : ∀ i, volume (C i) = volume (K i) := fun i => by
    have hpre : C i = (fun x : E4 => x + (-c i)) ⁻¹' K i := by
      ext x; simp only [C, K, mem_ofPred_eq, mem_preimage, ← sub_eq_add_neg]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h k hki
        have hle := h k
        have hsq : ‖x - c i‖ ^ 2 ≤ ‖x - c k‖ ^ 2 := by nlinarith [norm_nonneg (x - c i), norm_nonneg (x - c k)]
        have hid : ‖x - c k‖ ^ 2 = ‖x - c i‖ ^ 2 - 2 * inner ℝ (x - c i) (c k - c i) + ‖c k - c i‖ ^ 2 := by
          have : x - c k = (x - c i) - (c k - c i) := by abel
          rw [this, norm_sub_sq_real]
        linarith
      · intro h k
        by_cases hki : k = i
        · subst hki; exact le_refl _
        · have h1 := h k hki
          have hid : ‖x - c k‖ ^ 2 = ‖x - c i‖ ^ 2 - 2 * inner ℝ (x - c i) (c k - c i) + ‖c k - c i‖ ^ 2 := by
            have : x - c k = (x - c i) - (c k - c i) := by abel
            rw [this, norm_sub_sq_real]
          nlinarith [norm_nonneg (x - c i), norm_nonneg (x - c k)]
    rw [hpre, measure_preimage_add_right]
  have hunion : (⋃ i : Fin m, closedBall (c i) R) = ⋃ i : Fin m, C i := by
    ext x; simp only [mem_iUnion, mem_closedBall, dist_eq_norm, C, mem_ofPred_eq]
    constructor
    · rintro ⟨i0, hi0⟩
      obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun k => ‖x - c k‖) ⟨i0, Finset.mem_univ i0⟩
      exact ⟨i, (hmin i0 (Finset.mem_univ i0)).trans hi0, fun k => hmin k (Finset.mem_univ k)⟩
    · rintro ⟨i, hi, _⟩; exact ⟨i, hi⟩
  have hpair_null : ∀ i j : Fin m, i ≠ j → volume (C i ∩ C j) = 0 := fun i j hij => by
    let v : E4 := c j - c i
    have hv : v ≠ 0 := sub_ne_zero.mpr (hinj j i hij.symm)
    let S : Submodule ℝ E4 := LinearMap.ker (innerSL ℝ v).toLinearMap
    have hS_ne : S ≠ ⊤ := by
      intro htop
      have hmem : v ∈ S := htop ▸ Submodule.mem_top
      have h0 : inner ℝ v v = 0 := hmem
      rw [real_inner_self_eq_norm_sq] at h0
      exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    let x0 : E4 := c i + ((1 : ℝ) / 2) • v
    have hsub : C i ∩ C j ⊆ (fun x : E4 => x + (-x0)) ⁻¹' (S : Set E4) := by
      intro x ⟨hxi, hxj⟩
      have heq : ‖x - c i‖ = ‖x - c j‖ := le_antisymm (hxi.2 j) (hxj.2 i)
      have hsq : ‖x - c j‖ ^ 2 = ‖x - c i‖ ^ 2 := by rw [heq]
      have hid : ‖x - c j‖ ^ 2 = ‖x - c i‖ ^ 2 - 2 * inner ℝ (x - c i) v + ‖v‖ ^ 2 := by
        have : x - c j = (x - c i) - v := by dsimp only [v]; abel
        rw [this, norm_sub_sq_real]
      have hin : inner ℝ (x - c i) v = ‖v‖ ^ 2 / 2 := by linarith
      simp only [mem_preimage, SetLike.mem_coe, S, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply]
      rw [real_inner_comm (x + -x0) v, ← sub_eq_add_neg]
      have hrew : x - x0 = (x - c i) - ((1 : ℝ) / 2) • v := by dsimp only [x0]; abel
      rw [hrew, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hin]
      simp only [conj_trivial]; ring
    refine measure_mono_null hsub ?_
    rw [measure_preimage_add_right]
    exact Measure.addHaar_submodule volume S hS_ne
  have hsum_vol : volume (⋃ i : Fin m, C i) = ∑ i : Fin m, volume (C i) := by
    have aux : ∀ s : Finset (Fin m), volume (⋃ i ∈ s, C i) = ∑ i ∈ s, volume (C i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        have hnull : volume (C a ∩ ⋃ i ∈ s, C i) = 0 := by
          rw [inter_iUnion₂]
          exact measure_biUnion_null_iff s.countable_toSet |>.mpr fun b hb =>
            hpair_null a b fun hab => ha (hab ▸ hb)
        have h1 := measure_union_add_inter (μ := volume) (C a) (Finset.measurableSet_biUnion s fun i _ => hC_meas i)
        rw [hnull, add_zero] at h1
        rw [h1, ih]
    simpa using aux Finset.univ
  unfold V4
  rw [hunion, hsum_vol, ENNReal.toReal_sum fun i _ =>
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne
      (measure_mono fun x hx => by rw [mem_closedBall, dist_eq_norm]; exact hx.1)]
  refine Finset.sum_congr rfl fun i _ => congrArg ENNReal.toReal (hC_eq_K i)

private lemma V4_hasDerivAt {m : ℕ} (r : Fin m → ℝ → E4) (r' : Fin m → E4) (t0 : ℝ)
    (hr : ∀ a, HasDerivAt (r a) (r' a) t0) (hinj : ∀ a b, a ≠ b → r a t0 ≠ r b t0)
    {R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun t => V4 (fun i => r i t) R)
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        (inner ℝ (r j t0 - r i t0) (r' j - r' i) / ‖r j t0 - r i t0‖) *
          (volume (wallSet (fun a => r a t0) hinj i j R)).toReal) t0 := by
  have hinj_ev : ∀ᶠ t in nhds t0, ∀ a b : Fin m, a ≠ b → r a t ≠ r b t := by
    have hper : ∀ a : Fin m, ∀ b ∈ Finset.univ.erase a, ∀ᶠ t in nhds t0, r a t ≠ r b t := fun a b hb => by
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hcont : ContinuousAt (fun t => dist (r a t) (r b t)) t0 :=
        (hr a).continuousAt.dist (hr b).continuousAt
      have hpos : 0 < dist (r a t0) (r b t0) := dist_pos.mpr (hinj a b hab)
      filter_upwards [hcont.tendsto.eventually (Ioi_mem_nhds hpos)] with t ht
      exact dist_pos.mp ht
    have hall : ∀ᶠ t in nhds t0, ∀ a ∈ Finset.univ, ∀ b ∈ Finset.univ.erase a, r a t ≠ r b t :=
      (Filter.eventually_all_finset Finset.univ).mpr fun a _ =>
        (Filter.eventually_all_finset (Finset.univ.erase a)).mpr fun b hb => hper a b hb
    filter_upwards [hall] with t ht a b hab
    exact ht a (Finset.mem_univ a) b (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  let K : Fin m → ℝ → Set E4 := fun i t =>
    {x : E4 | ‖x‖ ≤ R ∧ ∀ k : Fin m, k ≠ i →
      inner ℝ x (r k t - r i t) - ‖r k t - r i t‖ ^ 2 / 2 ≤ 0}
  have heq_ev : (fun t => V4 (fun i => r i t) R) =ᶠ[nhds t0]
      fun t => ∑ i : Fin m, (volume (K i t)).toReal := by
    filter_upwards [hinj_ev] with t ht
    exact voronoi_partition_volume (fun i => r i t) ht hR
  have hsum_deriv := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => cell_hasDerivAt r r' t0 hr hinj i hR
  refine (hsum_deriv.congr_of_eventuallyEq heq_ev).congr_deriv ?_
  let T : Fin m → Fin m → ℝ := fun i j =>
    ∫ z in wallSet (fun a => r a t0) hinj i j R,
      (inner ℝ (r j t0 - r i t0) (r' j - r' i) -
        inner ℝ (wallPt (fun a => r a t0) hinj i j z) (r' j - r' i)) /
      ‖r j t0 - r i t0‖
  have hL : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, T i j) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j), (T i j + T j i) := by
    have hsplit : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, T i j =
        (∑ j ∈ Finset.univ.filter (fun j => i < j), T i j) +
        (∑ j ∈ Finset.univ.filter (fun j => j < i), T i j) := fun i => by
      have hunion : Finset.univ.erase i =
          Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]; exact ne_iff_lt_or_gt.trans or_comm
      have hdisj : Disjoint (Finset.univ.filter (fun j => i < j)) (Finset.univ.filter (fun j => j < i)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
      rw [hunion, Finset.sum_union hdisj]
    have hswap : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => j < i), T i j) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j), T j i := by
      simp only [Finset.sum_filter]; rw [Finset.sum_comm]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hswap]
  change (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, T i j) = _
  rw [hL]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hlt : i < j := (Finset.mem_filter.mp hj).2
  have hij : i ≠ j := hlt.ne
  have hji : j ≠ i := hlt.ne'
  let u := canonUnit (fun a => r a t0) i j
  have hu : ‖u‖ = 1 := canonUnit_norm _ hinj i j hij
  let a : ℝ := ‖r j t0 - r i t0‖ / 2
  let w : E3 → E4 := fun z => wallPt (fun k => r k t0) hinj i j z
  let w' : E3 → E4 := fun z => wallPt (fun k => r k t0) hinj j i z
  let Z : Set E3 := wallSet (fun k => r k t0) hinj i j R
  have hs1 : canonSgn i j = 1 := by unfold canonSgn; rw [if_pos hlt]
  have hs2 : canonSgn j i = -1 := by unfold canonSgn; rw [if_neg (not_lt.mpr hlt.le)]
  have hu2 : canonUnit (fun k => r k t0) j i = u := canonUnit_symm _ i j hij
  have hw_f : ∀ z, w z = frameMap u hu 1 a (Or.inl rfl) (z, 0) := fun z => by
    simp only [w, wallPt, dif_pos hij, hs1, a, u]
  have hw'_f : ∀ z, w' z = frameMap u hu (-1) a (Or.inr rfl) (z, 0) := fun z => by
    have ha2 : ‖r i t0 - r j t0‖ / 2 = a := by dsimp only [a]; rw [norm_sub_rev]
    simp only [w', wallPt, dif_pos hji, hu2, hs2, ha2]
  have hw'_eq : ∀ z : E3, w' z = w z - (r j t0 - r i t0) := fun z => by
    rw [hw'_f z, hw_f z, frameMap_apply, frameMap_apply, zero_smul, add_zero, zero_smul, add_zero]
    have huv : (2 * a) • u = r j t0 - r i t0 := by
      dsimp only [u, canonUnit, a]; rw [if_pos hlt]
      have hne : r j t0 - r i t0 ≠ 0 := sub_ne_zero.mpr (hinj j i hji)
      rw [show 2 * (‖r j t0 - r i t0‖ / 2) = ‖r j t0 - r i t0‖ by ring,
        smul_inv_smul₀ (norm_ne_zero_iff.mpr hne)]
    have hsub : (1 * a) • u - (-(1 : ℝ) * a) • u = (2 * a) • u := by
      rw [← sub_smul]; congr 1; ring
    rw [← huv, ← hsub]; abel
  have hw'_norm : ∀ z : E3, ‖w' z‖ = ‖w z‖ := fun z => by
    have h1 := frameMap_norm_sq u hu 1 a (Or.inl rfl) z 0
    have h2 := frameMap_norm_sq u hu (-1) a (Or.inr rfl) z 0
    rw [← hw_f z] at h1; rw [← hw'_f z] at h2
    have hsq : ‖w' z‖ ^ 2 = ‖w z‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (w' z), norm_nonneg (w z)]
  have hw_inner_ij : ∀ z : E3, inner ℝ (w z) (r j t0 - r i t0) = ‖r j t0 - r i t0‖ ^ 2 / 2 := fun z => by
    have huv : r j t0 - r i t0 = ‖r j t0 - r i t0‖ • ((1 : ℝ) • u) := by
      dsimp only [u, canonUnit]; rw [if_pos hlt, one_smul]
      have hne : r j t0 - r i t0 ≠ 0 := sub_ne_zero.mpr (hinj j i hji)
      rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hne)]
    conv_lhs => rw [hw_f z, huv]
    rw [inner_smul_right, frameMap_inner_u]; dsimp only [a]; ring
  have hZ_eq : wallSet (fun k => r k t0) hinj j i R = Z := by
    ext z; simp only [wallSet, Z, mem_ofPred_eq]
    change (‖w' z‖ ≤ R ∧ ∀ k : Fin m, k ≠ j → k ≠ i → inner ℝ (w' z) (r k t0 - r j t0) - ‖r k t0 - r j t0‖ ^ 2 / 2 ≤ 0) ↔
      (‖w z‖ ≤ R ∧ ∀ k : Fin m, k ≠ i → k ≠ j → inner ℝ (w z) (r k t0 - r i t0) - ‖r k t0 - r i t0‖ ^ 2 / 2 ≤ 0)
    rw [hw'_norm z]
    refine and_congr_right fun _ => ?_
    have hshift : ∀ k : Fin m,
        inner ℝ (w' z) (r k t0 - r j t0) - ‖r k t0 - r j t0‖ ^ 2 / 2 =
        inner ℝ (w z) (r k t0 - r i t0) - ‖r k t0 - r i t0‖ ^ 2 / 2 := fun k => by
      have h1 : r k t0 - r j t0 = (r k t0 - r i t0) - (r j t0 - r i t0) := by abel
      rw [hw'_eq z, h1, inner_sub_left, inner_sub_right (w z), inner_sub_right (r j t0 - r i t0),
        norm_sub_sq_real, real_inner_self_eq_norm_sq, hw_inner_ij z,
        real_inner_comm (r j t0 - r i t0) (r k t0 - r i t0)]
      ring
    constructor
    · intro h k hki hkj; rw [← hshift k]; exact h k hkj hki
    · intro h k hkj hki; rw [hshift k]; exact h k hki hkj
  have hw_cont : Continuous w := by
    have : w = fun z => (∑ k : Fin 3, z k • (perpBasis u hu k : E4)) + (1 * a) • u := by
      ext z; rw [hw_f z, frameMap_apply, zero_smul, add_zero]
    rw [this]
    exact (continuous_finset_sum _ fun k _ => (PiLp.continuous_apply 2 _ k).smul continuous_const).add continuous_const
  have hZ_sub : Z ⊆ closedBall (0 : E3) R := fun z hz => by
    rw [mem_closedBall, dist_zero_right]
    have hnsq := frameMap_norm_sq u hu 1 a (Or.inl rfl) z 0
    rw [← hw_f z] at hnsq
    have h1 : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith [hz.1, sq_nonneg (0 + a), norm_nonneg (w z)]
    nlinarith [norm_nonneg z]
  have hZm : MeasurableSet Z := by
    have heq : Z = {z : E3 | ‖w z‖ ≤ R} ∩
        ⋂ (k : Fin m) (_ : k ≠ i) (_ : k ≠ j), {z : E3 | inner ℝ (w z) (r k t0 - r i t0) - ‖r k t0 - r i t0‖ ^ 2 / 2 ≤ 0} := by
      ext z; simp [Z, wallSet, w]
    rw [heq]
    exact (measurableSet_le hw_cont.norm.measurable measurable_const).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_le ((hw_cont.inner continuous_const).sub continuous_const).measurable measurable_const)
  have hTji : T j i = ∫ z in Z, inner ℝ (w z) (r' j - r' i) / ‖r j t0 - r i t0‖ := by
    dsimp only [T]; rw [hZ_eq]
    refine setIntegral_congr_fun hZm fun z _ => ?_
    change (inner ℝ (r i t0 - r j t0) (r' i - r' j) - inner ℝ (w' z) (r' i - r' j)) / ‖r i t0 - r j t0‖ = _
    rw [hw'_eq z, norm_sub_rev (r i t0) (r j t0)]
    have h1 : r i t0 - r j t0 = -(r j t0 - r i t0) := by abel
    have h2 : r' i - r' j = -(r' j - r' i) := by abel
    rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg, inner_neg_right, inner_sub_left (w z)]
    ring
  have hInt1 : IntegrableOn (fun z : E3 => (inner ℝ (r j t0 - r i t0) (r' j - r' i) - inner ℝ (w z) (r' j - r' i)) /
      ‖r j t0 - r i t0‖) Z volume :=
    ((continuous_const.sub (hw_cont.inner continuous_const)).div_const _).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E3) R) |>.mono_set hZ_sub
  have hInt2 : IntegrableOn (fun z : E3 => inner ℝ (w z) (r' j - r' i) / ‖r j t0 - r i t0‖) Z volume :=
    ((hw_cont.inner continuous_const).div_const _).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E3) R) |>.mono_set hZ_sub
  rw [hTji]
  change (∫ z in Z, (inner ℝ (r j t0 - r i t0) (r' j - r' i) - inner ℝ (w z) (r' j - r' i)) / ‖r j t0 - r i t0‖) +
      (∫ z in Z, inner ℝ (w z) (r' j - r' i) / ‖r j t0 - r i t0‖) = _
  rw [← integral_add hInt1 hInt2]
  have hadd : (fun z : E3 => (inner ℝ (r j t0 - r i t0) (r' j - r' i) - inner ℝ (w z) (r' j - r' i)) /
      ‖r j t0 - r i t0‖ + inner ℝ (w z) (r' j - r' i) / ‖r j t0 - r i t0‖) =
      fun _ => inner ℝ (r j t0 - r i t0) (r' j - r' i) / ‖r j t0 - r i t0‖ := by
    ext z; ring
  rw [hadd, setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]

private lemma V4_annulus_monotone {m : ℕ} (r : Fin m → ℝ → E4) (r' : Fin m → ℝ → E4)
    {a b R1 R2 : ℝ} (hab : a ≤ b) (hR1 : 0 < R1) (hR12 : R1 ≤ R2)
    (hr : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (r i) (r' i t) t)
    (hinj : ∀ t ∈ Icc a b, ∀ i j, i ≠ j → r i t ≠ r j t)
    (hinc : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ inner ℝ (r j t - r i t) (r' j t - r' i t)) :
    V4 (fun i => r i a) R2 - V4 (fun i => r i a) R1 ≤
      V4 (fun i => r i b) R2 - V4 (fun i => r i b) R1 := by
  let f : ℝ → ℝ := fun t => V4 (fun i => r i t) R2 - V4 (fun i => r i t) R1
  have hf_deriv : ∀ t ∈ Icc a b, ∃ d ≥ 0, HasDerivAt f d t := fun t ht => by
    have hd2 := V4_hasDerivAt r (fun i => r' i t) t (hr t ht) (hinj t ht) (hR1.trans_le hR12)
    have hd1 := V4_hasDerivAt r (fun i => r' i t) t (hr t ht) (hinj t ht) hR1
    refine ⟨_, ?_, hd2.sub hd1⟩
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j hj => ?_
    have hlt : i < j := (Finset.mem_filter.mp hj).2
    have hcoeff : 0 ≤ inner ℝ (r j t - r i t) (r' j t - r' i t) / ‖r j t - r i t‖ :=
      div_nonneg (hinc t ht i j) (norm_nonneg _)
    have hsub : wallSet (fun k => r k t) (hinj t ht) i j R1 ⊆ wallSet (fun k => r k t) (hinj t ht) i j R2 :=
      fun z hz => ⟨hz.1.trans hR12, hz.2⟩
    have hZ2_sub : wallSet (fun k => r k t) (hinj t ht) i j R2 ⊆ closedBall (0 : E3) R2 := fun z hz => by
      rw [mem_closedBall, dist_zero_right]
      have h1 : wallPt (fun k => r k t) (hinj t ht) i j z =
          frameMap (canonUnit (fun k => r k t) i j) (canonUnit_norm _ (hinj t ht) i j hlt.ne)
            (canonSgn i j) (‖r j t - r i t‖ / 2) (canonSgn_eq i j) (z, 0) := by
        simp only [wallPt, dif_pos hlt.ne]
      have hnsq := frameMap_norm_sq (canonUnit (fun k => r k t) i j) (canonUnit_norm _ (hinj t ht) i j hlt.ne)
        (canonSgn i j) (‖r j t - r i t‖ / 2) (canonSgn_eq i j) z 0
      rw [← h1] at hnsq
      have hle2 : ‖z‖ ^ 2 ≤ R2 ^ 2 := by nlinarith [hz.1, sq_nonneg (0 + ‖r j t - r i t‖ / 2), norm_nonneg (wallPt (fun k => r k t) (hinj t ht) i j z)]
      nlinarith [norm_nonneg z]
    have hvol_le : (volume (wallSet (fun k => r k t) (hinj t ht) i j R1)).toReal ≤
        (volume (wallSet (fun k => r k t) (hinj t ht) i j R2)).toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hZ2_sub))
        (measure_mono hsub)
    have : inner ℝ (r j t - r i t) (r' j t - r' i t) / ‖r j t - r i t‖ *
          (volume (wallSet (fun k => r k t) (hinj t ht) i j R2)).toReal -
        inner ℝ (r j t - r i t) (r' j t - r' i t) / ‖r j t - r i t‖ *
          (volume (wallSet (fun k => r k t) (hinj t ht) i j R1)).toReal =
        inner ℝ (r j t - r i t) (r' j t - r' i t) / ‖r j t - r i t‖ *
          ((volume (wallSet (fun k => r k t) (hinj t ht) i j R2)).toReal -
           (volume (wallSet (fun k => r k t) (hinj t ht) i j R1)).toReal) := by ring
    rw [this]; exact mul_nonneg hcoeff (sub_nonneg.mpr hvol_le)
  have hf_cont : ContinuousOn f (Icc a b) := fun t ht =>
    let ⟨_, _, hd⟩ := hf_deriv t ht; hd.continuousAt.continuousWithinAt
  have hf_mono : MonotoneOn f (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hf_cont ?_ ?_
    · intro t ht; obtain ⟨d, _, hd⟩ := hf_deriv t (interior_subset ht); exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd0, hd⟩ := hf_deriv t (interior_subset ht)
      rwa [hd.deriv]
  exact hf_mono ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab

private lemma V4_continuous_curve {m : ℕ} (r : Fin m → ℝ → E4) (hr : ∀ i, Continuous (r i))
    {R : ℝ} (hR : 0 < R) : Continuous (fun t => V4 (fun i => r i t) R) := by
  rw [continuous_iff_continuousAt]; intro t0
  let B : ℝ := 1 + R + ∑ i : Fin m, (‖r i t0‖ + 1)
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ i : Fin m, (‖r i t0‖ + 1) := Finset.sum_nonneg fun i _ => by positivity
    linarith
  have hinside : ∀ᶠ t in nhds t0, (⋃ i : Fin m, closedBall (r i t) R) ⊆ closedBall (0 : E4) B := by
    have hper : ∀ i : Fin m, ∀ᶠ t in nhds t0, dist (r i t) (r i t0) < 1 := fun i =>
      (hr i).continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ zero_lt_one)
    filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun i _ => hper i] with t ht
    intro x hx
    rw [mem_iUnion] at hx; obtain ⟨i, hi⟩ := hx
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖r i t‖ ≤ ‖r i t0‖ + 1 := by
      have := ht i (Finset.mem_univ i); rw [dist_eq_norm] at this
      calc ‖r i t‖ = ‖(r i t - r i t0) + r i t0‖ := by abel_nf
        _ ≤ ‖r i t - r i t0‖ + ‖r i t0‖ := norm_add_le _ _
        _ ≤ 1 + ‖r i t0‖ := by linarith
        _ = ‖r i t0‖ + 1 := by ring
    have h2 : ‖r i t0‖ + 1 ≤ ∑ k : Fin m, (‖r k t0‖ + 1) :=
      Finset.single_le_sum (f := fun k : Fin m => ‖r k t0‖ + 1) (fun k _ => by positivity) (Finset.mem_univ i)
    rw [mem_closedBall, dist_eq_norm] at hi
    calc ‖x‖ = ‖(x - r i t) + r i t‖ := by abel_nf
      _ ≤ ‖x - r i t‖ + ‖r i t‖ := norm_add_le _ _
      _ ≤ B := by linarith
  have hint_eq : ∀ t, V4 (fun i => r i t) R = ∫ x : E4, (⋃ i : Fin m, closedBall (r i t) R).indicator (fun _ => (1 : ℝ)) x := fun t => by
    rw [integral_indicator (MeasurableSet.iUnion fun _ => measurableSet_closedBall),
      setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]; rfl
  simp_rw [ContinuousAt, hint_eq]
  refine tendsto_integral_filter_of_dominated_convergence ((closedBall (0 : E4) B).indicator (fun _ => (1 : ℝ))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t =>
      (aestronglyMeasurable_const.indicator (MeasurableSet.iUnion fun _ => measurableSet_closedBall))
  · filter_upwards [hinside] with t ht
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ ⋃ i : Fin m, closedBall (r i t) R
    · rw [indicator_of_mem hx, indicator_of_mem (ht hx), norm_one]
    · rw [indicator_of_notMem hx, norm_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  · exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  · have hnull : volume (⋃ i : Fin m, sphere (r i t0) R) = 0 :=
      measure_iUnion_null fun i => Measure.addHaar_sphere volume (r i t0) R
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    simp only [mem_compl_iff, mem_iUnion, mem_sphere, not_exists] at hx
    by_cases hx0 : x ∈ ⋃ i : Fin m, closedBall (r i t0) R
    · rw [indicator_of_mem hx0]
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx0
      have hlt : dist x (r i t0) < R := lt_of_le_of_ne hi (hx i)
      have hev : ∀ᶠ t in nhds t0, x ∈ ⋃ k : Fin m, closedBall (r k t) R := by
        have hcont : ContinuousAt (fun t => dist x (r i t)) t0 := continuousAt_const.dist (hr i).continuousAt
        filter_upwards [hcont.tendsto.eventually (Iio_mem_nhds hlt)] with t ht
        exact mem_iUnion.mpr ⟨i, ht.le⟩
      exact tendsto_const_nhds.congr' (hev.mono fun t ht => (indicator_of_mem ht _).symm)
    · rw [indicator_of_notMem hx0]
      simp only [mem_iUnion, mem_closedBall, not_exists, not_le] at hx0
      have hev : ∀ᶠ t in nhds t0, x ∉ ⋃ k : Fin m, closedBall (r k t) R := by
        have hper : ∀ i : Fin m, ∀ᶠ t in nhds t0, R < dist x (r i t) := fun i =>
          (continuousAt_const.dist (hr i).continuousAt).eventually (Ioi_mem_nhds (hx0 i))
        filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun i _ => hper i] with t ht
        simp only [mem_iUnion, mem_closedBall, not_exists, not_le]
        exact fun i => ht i (Finset.mem_univ i)
      exact tendsto_const_nhds.congr' (hev.mono fun t ht => (indicator_of_notMem ht _).symm)

/- ### Section 5: Dimension 2 Proof (Bezdek–Connelly) and Main Theorem -/

private lemma kp_dim2_injective {m : ℕ} (p q : Fin m → E2)
    (hpq : ∀ i j, dist (p i) (p j) ≤ dist (q i) (q j)) (hq_inj : Function.Injective q) :
    volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1) := by
  let r : Fin m → ℝ → E4 := fun i t =>
    liftPair ((1 / 2 : ℝ) • (p i + q i) + (Real.cos t / 2) • (p i - q i))
      ((Real.sin t / 2) • (p i - q i))
  let r' : Fin m → ℝ → E4 := fun i t =>
    liftPair (-(Real.sin t / 2) • (p i - q i)) ((Real.cos t / 2) • (p i - q i))
  have hr_deriv : ∀ i t, HasDerivAt (r i) (r' i t) t := fun i t => by
    have hcoord : ∀ k : Fin 4, HasDerivAt (fun s => (r i s).ofLp k) ((r' i t).ofLp k) t := fun k => by
      have hfin4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
      rcases hfin4 with rfl | rfl | rfl | rfl
      · change HasDerivAt (fun s => (1 / 2 : ℝ) * (p i 0 + q i 0) + (Real.cos s / 2) * (p i 0 - q i 0))
          (-(Real.sin t / 2) * (p i 0 - q i 0)) t
        have h := (hasDerivAt_const t ((1 / 2 : ℝ) * (p i 0 + q i 0))).add
          (((Real.hasDerivAt_cos t).div_const 2).mul_const (p i 0 - q i 0))
        exact h.congr_deriv (by ring)
      · change HasDerivAt (fun s => (1 / 2 : ℝ) * (p i 1 + q i 1) + (Real.cos s / 2) * (p i 1 - q i 1))
          (-(Real.sin t / 2) * (p i 1 - q i 1)) t
        have h := (hasDerivAt_const t ((1 / 2 : ℝ) * (p i 1 + q i 1))).add
          (((Real.hasDerivAt_cos t).div_const 2).mul_const (p i 1 - q i 1))
        exact h.congr_deriv (by ring)
      · change HasDerivAt (fun s => (Real.sin s / 2) * (p i 0 - q i 0))
          ((Real.cos t / 2) * (p i 0 - q i 0)) t
        exact ((Real.hasDerivAt_sin t).div_const 2).mul_const (p i 0 - q i 0)
      · change HasDerivAt (fun s => (Real.sin s / 2) * (p i 1 - q i 1))
          ((Real.cos t / 2) * (p i 1 - q i 1)) t
        exact ((Real.hasDerivAt_sin t).div_const 2).mul_const (p i 1 - q i 1)
    have hpi : HasDerivAt (fun s => (r i s).ofLp) (r' i t).ofLp t := hasDerivAt_pi.mpr hcoord
    have hcomp := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hr_cont : ∀ i, Continuous (r i) := fun i =>
    continuous_iff_continuousAt.mpr fun t => (hr_deriv i t).continuousAt
  have hr_0 : ∀ i, r i 0 = liftPair (p i) 0 := fun i => by
    dsimp only [r, liftPair]; ext k; fin_cases k <;> simp <;> ring
  have hr_pi : ∀ i, r i Real.pi = liftPair (q i) 0 := fun i => by
    dsimp only [r, liftPair]; ext k; fin_cases k <;> simp <;> ring
  have hr_dist_sq : ∀ i j t, ‖r j t - r i t‖ ^ 2 =
      ((1 + Real.cos t) / 2) * dist (p j) (p i) ^ 2 +
      ((1 - Real.cos t) / 2) * dist (q j) (q i) ^ 2 := fun i j t => by
    rw [← dist_eq_norm, dist_sq_liftPair]
    have hnsq : ∀ x y : E2, dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := fun x y => by
      rw [dist_eq_norm, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hnsq, hnsq, hnsq, hnsq]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hcs := Real.cos_sq_add_sin_sq t
    linear_combination
      (1 / 4 * ((p j 0 - q j 0 - (p i 0 - q i 0)) ^ 2 + (p j 1 - q j 1 - (p i 1 - q i 1)) ^ 2)) * hcs
  have hr_inj : ∀ t ∈ Ioc (0 : ℝ) Real.pi, ∀ i j, i ≠ j → r i t ≠ r j t := fun t ht i j hij hEq => by
    have hsq := hr_dist_sq i j t
    rw [hEq, sub_self, norm_zero, zero_pow (by norm_num)] at hsq
    have hcos_lt : Real.cos t < 1 := by
      have := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
      simpa using this
    have h1 : 0 < (1 - Real.cos t) / 2 := by linarith
    have h2 : 0 ≤ (1 + Real.cos t) / 2 := by linarith [Real.neg_one_le_cos t]
    have hq_pos : 0 < dist (q j) (q i) ^ 2 := sq_pos_of_pos (dist_pos.mpr fun h => hij (hq_inj h).symm)
    nlinarith [sq_nonneg (dist (p j) (p i))]
  have hr_inc : ∀ t ∈ Icc (0 : ℝ) Real.pi, ∀ i j,
      0 ≤ inner ℝ (r j t - r i t) (r' j t - r' i t) := fun t ht i j => by
    have h1 : HasDerivAt (fun s => ‖r j s - r i s‖ ^ 2)
        (2 * inner ℝ (r j t - r i t) (r' j t - r' i t)) t := by
      have hsub : HasDerivAt (fun s => r j s - r i s) (r' j t - r' i t) t :=
        (hr_deriv j t).sub (hr_deriv i t)
      have hin := hsub.inner ℝ hsub
      have heq : (fun s => inner ℝ (r j s - r i s) (r j s - r i s)) = fun s => ‖r j s - r i s‖ ^ 2 := by
        ext s; exact real_inner_self_eq_norm_sq _
      rw [← heq]
      exact hin.congr_deriv (by rw [real_inner_comm (r' j t - r' i t) (r j t - r i t)]; ring)
    have h2 : HasDerivAt (fun s => ((1 + Real.cos s) / 2) * dist (p j) (p i) ^ 2 +
        ((1 - Real.cos s) / 2) * dist (q j) (q i) ^ 2)
        ((Real.sin t / 2) * (dist (q j) (q i) ^ 2 - dist (p j) (p i) ^ 2)) t := by
      have ha : HasDerivAt (fun s => (1 + Real.cos s) / 2) (-Real.sin t / 2) t :=
        (((hasDerivAt_const t (1 : ℝ)).add (Real.hasDerivAt_cos t)).div_const 2).congr_deriv (by ring)
      have hb : HasDerivAt (fun s => (1 - Real.cos s) / 2) (Real.sin t / 2) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).div_const 2).congr_deriv (by ring)
      exact ((ha.mul_const _).add (hb.mul_const _)).congr_deriv (by ring)
    have hfun : (fun s => ‖r j s - r i s‖ ^ 2) =
        fun s => ((1 + Real.cos s) / 2) * dist (p j) (p i) ^ 2 +
          ((1 - Real.cos s) / 2) * dist (q j) (q i) ^ 2 := funext (hr_dist_sq i j)
    rw [hfun] at h1
    have heq_d := h1.unique h2
    have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ht
    have hdist_sq : dist (p j) (p i) ^ 2 ≤ dist (q j) (q i) ^ 2 := by
      have h := hpq j i; nlinarith [dist_nonneg (x := p j) (y := p i)]
    nlinarith
  -- Step A: For every ε > 0, V4(lift p 0, √(1+ε)) - V4(lift p 0, 1) ≤ V4(lift q 0, √(1+ε)) - V4(lift q 0, 1)
  have hann : ∀ ε > 0,
      V4 (fun i => liftPair (p i) 0) (Real.sqrt (1 + ε)) - V4 (fun i => liftPair (p i) 0) 1 ≤
      V4 (fun i => liftPair (q i) 0) (Real.sqrt (1 + ε)) - V4 (fun i => liftPair (q i) 0) 1 := fun ε hε => by
    let R2 : ℝ := Real.sqrt (1 + ε)
    have hR2_pos : 0 < R2 := Real.sqrt_pos.mpr (by linarith)
    have hR2_ge : 1 ≤ R2 := calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ε) := Real.sqrt_le_sqrt (by linarith)
    have hmono_a : ∀ a ∈ Ioo (0 : ℝ) Real.pi,
        V4 (fun i => r i a) R2 - V4 (fun i => r i a) 1 ≤
        V4 (fun i => r i Real.pi) R2 - V4 (fun i => r i Real.pi) 1 := fun a ha =>
      V4_annulus_monotone r r' ha.2.le zero_lt_one hR2_ge
        (fun t _ i => hr_deriv i t)
        (fun t ht => hr_inj t ⟨lt_of_lt_of_le ha.1 ht.1, ht.2⟩)
        (fun t ht => hr_inc t ⟨ha.1.le.trans ht.1, ht.2⟩)
    have htend : Tendsto (fun t => V4 (fun i => r i t) R2 - V4 (fun i => r i t) 1)
        (nhdsWithin 0 (Ioi 0))
        (𝓝 (V4 (fun i => r i 0) R2 - V4 (fun i => r i 0) 1)) :=
      ((V4_continuous_curve r hr_cont hR2_pos).sub
        (V4_continuous_curve r hr_cont zero_lt_one)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ a in nhdsWithin (0 : ℝ) (Ioi 0),
        V4 (fun i => r i a) R2 - V4 (fun i => r i a) 1 ≤
        V4 (fun i => r i Real.pi) R2 - V4 (fun i => r i Real.pi) 1 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)] with a ha0 hapi
      exact hmono_a a ⟨ha0, hapi⟩
    have hlim := le_of_tendsto htend hev
    simpa only [hr_0, hr_pi] using hlim
  -- Step B: Polar Fubini extracts V2 p 1 ≤ V2 q (√(1 + ε)) for every ε > 0
  have hV2_eps : ∀ ε > 0, V2 p 1 ≤ V2 q (Real.sqrt (1 + ε)) := fun ε hε => by
    let R2 : ℝ := Real.sqrt (1 + ε)
    have hR2_pos : 0 < R2 := Real.sqrt_pos.mpr (by linarith)
    have hR2_sq : R2 ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
    have hV2_mon : ∀ f : Fin m → E2, Monotone (fun r => V2 f r) := fun f r1 r2 hr =>
      ENNReal.toReal_mono
        (ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun _ _ => measure_closedBall_lt_top).ne
          (measure_iUnion_fintype_le _ _))
        (measure_mono (iUnion_mono fun _ => closedBall_subset_closedBall hr))
    have hV2_intOn : ∀ (f : Fin m → E2) (s : Set ℝ), s ⊆ Icc 0 (1 + ε) →
        IntegrableOn (fun u : ℝ => V2 f (Real.sqrt u)) s volume := fun f s hs => by
      have hmon : Monotone (fun u : ℝ => V2 f (Real.sqrt u)) := fun u1 u2 hu => hV2_mon f (Real.sqrt_le_sqrt hu)
      have hfin : volume s < ⊤ :=
        (measure_mono hs).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      refine IntegrableOn.mono_set (t := Icc 0 (1 + ε)) ?_ hs
      refine Integrable.mono' (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne) (C := V2 f R2))
        hmon.measurable.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold V2; exact ENNReal.toReal_nonneg)]
      exact hV2_mon f (Real.sqrt_le_sqrt hu.2)
    have hsplit_int : ∀ f : Fin m → E2,
        V4 (fun i => liftPair (f i) 0) R2 - V4 (fun i => liftPair (f i) 0) 1 =
        Real.pi * ∫ u in Ico 1 (1 + ε), V2 f (Real.sqrt u) := fun f => by
      rw [V4_lift_eq_polar f hR2_pos, V4_lift_eq_polar f zero_lt_one, hR2_sq, one_pow, ← mul_sub]
      congr 1
      have hint_all : IntegrableOn (fun u : ℝ => V2 f (Real.sqrt u)) (Ioo 0 (1 + ε)) volume :=
        hV2_intOn f (Ioo 0 (1 + ε)) Ioo_subset_Icc_self
      have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ico 1 (1 + ε)) := by
        rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
      have hunion : Ioo (0 : ℝ) (1 + ε) = Ioo 0 1 ∪ Ico 1 (1 + ε) := by
        ext x; simp only [mem_Ioo, mem_union, mem_Ico]
        constructor
        · intro ⟨h1, h2⟩; by_cases hx : x < 1; exact Or.inl ⟨h1, hx⟩; exact Or.inr ⟨not_lt.mp hx, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, by linarith⟩; exact ⟨by linarith, h2⟩
      rw [hunion, setIntegral_union hdisj measurableSet_Ico
        (hint_all.mono_set (by rw [hunion]; exact subset_union_left))
        (hint_all.mono_set (by rw [hunion]; exact subset_union_right))]
      ring
    have hIco_sub : Ico (1 : ℝ) (1 + ε) ⊆ Icc 0 (1 + ε) := fun x hx => ⟨by linarith [hx.1], hx.2.le⟩
    have hlow : ε * V2 p 1 ≤ ∫ u in Ico 1 (1 + ε), V2 p (Real.sqrt u) := by
      have hconst : ∫ _u in Ico (1 : ℝ) (1 + ε), V2 p 1 = ε * V2 p 1 := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ico,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne))
        (hV2_intOn p _ hIco_sub)
        measurableSet_Ico fun u hu => hV2_mon p (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu.1)
    have hhigh : ∫ u in Ico 1 (1 + ε), V2 q (Real.sqrt u) ≤ ε * V2 q R2 := by
      have hconst : ∫ _u in Ico (1 : ℝ) (1 + ε), V2 q R2 = ε * V2 q R2 := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ico,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
      rw [← hconst]
      refine setIntegral_mono_on (hV2_intOn q _ hIco_sub)
        (integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne))
        measurableSet_Ico fun u hu => hV2_mon q (Real.sqrt_le_sqrt hu.2.le)
    have hineq := hann ε hε
    rw [hsplit_int p, hsplit_int q] at hineq
    have hmul_le : Real.pi * (ε * V2 p 1) ≤ Real.pi * (ε * V2 q R2) := by
      calc Real.pi * (ε * V2 p 1)
          ≤ Real.pi * ∫ u in Ico 1 (1 + ε), V2 p (Real.sqrt u) := mul_le_mul_of_nonneg_left hlow Real.pi_pos.le
        _ ≤ Real.pi * ∫ u in Ico 1 (1 + ε), V2 q (Real.sqrt u) := hineq
        _ ≤ Real.pi * (ε * V2 q R2) := mul_le_mul_of_nonneg_left hhigh Real.pi_pos.le
    have hpi_eps : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
    nlinarith
  -- Step C: Take ε = 1/(k+1) → 0 by downward continuity of finite measure
  let A : ℕ → Set E2 := fun k => ⋃ i, closedBall (q i) (Real.sqrt (1 + 1 / ((k : ℝ) + 1)))
  have hA_anti : Antitone A := fun k1 k2 hk => iUnion_mono fun i => closedBall_subset_closedBall <|
    Real.sqrt_le_sqrt <| add_le_add (le_refl 1) (one_div_le_one_div_of_le (by positivity)
      (add_le_add (Nat.cast_le.mpr hk) (le_refl 1)))
  have hA_inter : (⋂ k : ℕ, A k) = ⋃ i, closedBall (q i) 1 := by
    ext x; simp only [A, mem_iInter, mem_iUnion, mem_closedBall]
    constructor
    · intro hx
      by_contra hnot
      push Not at hnot
      -- Pick k large enough so √(1 + 1/(k+1)) < dist x (q i) for all i
      have hmin : ∃ δ > 0, ∀ i : Fin m, 1 + δ ≤ dist x (q i) := by
        by_cases hm0 : m = 0
        · subst hm0; exact ⟨1, zero_lt_one, fun i => i.elim0⟩
        · haveI : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
          obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ (fun i => dist x (q i)) Finset.univ_nonempty
          exact ⟨dist x (q i0) - 1, by linarith [hnot i0], fun i => by linarith [hi0 i (Finset.mem_univ i)]⟩
      obtain ⟨δ, hδ, hδ_le⟩ := hmin
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
      obtain ⟨i, hi⟩ := hx k
      have hk1 : 1 / ((k : ℝ) + 1) < δ := by
        have h1 : 1 / δ < (k : ℝ) + 1 := by linarith
        have h2 := (div_lt_iff₀ hδ).mp h1
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr (by linarith)
      have hsq1 : Real.sqrt (1 + 1 / ((k : ℝ) + 1)) ^ 2 = 1 + 1 / ((k : ℝ) + 1) :=
        Real.sq_sqrt (by positivity)
      have hsq2 : (1 + δ) ^ 2 > 1 + 1 / ((k : ℝ) + 1) := by nlinarith
      have hlt : Real.sqrt (1 + 1 / ((k : ℝ) + 1)) < 1 + δ := by nlinarith [Real.sqrt_nonneg (1 + 1 / ((k : ℝ) + 1))]
      linarith [hδ_le i]
    · rintro ⟨i, hi⟩ k
      refine ⟨i, hi.trans ?_⟩
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + 1 / ((k : ℝ) + 1)) := Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity])
  have hA_tend : Tendsto (fun k : ℕ => volume (A k)) atTop (𝓝 (volume (⋃ i, closedBall (q i) 1))) := by
    rw [← hA_inter]
    exact tendsto_measure_iInter_atTop (fun k => (MeasurableSet.iUnion fun _ => measurableSet_closedBall).nullMeasurableSet)
      hA_anti ⟨0, (measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun _ _ => measure_closedBall_lt_top) |>.ne⟩
  have hV2_tend : Tendsto (fun k : ℕ => V2 q (Real.sqrt (1 + 1 / ((k : ℝ) + 1)))) atTop (𝓝 (V2 q 1)) := by
    have hfin_q : volume (⋃ i, closedBall (q i) 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun _ _ => measure_closedBall_lt_top).ne
        (measure_iUnion_fintype_le _ _)
    exact (ENNReal.continuousAt_toReal hfin_q).tendsto.comp hA_tend
  have hV2_le : V2 p 1 ≤ V2 q 1 :=
    ge_of_tendsto hV2_tend (Eventually.of_forall fun k => hV2_eps (1 / ((k : ℝ) + 1)) (by positivity))
  have hfin_p : volume (⋃ i, closedBall (p i) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun _ _ => measure_closedBall_lt_top).ne
      (measure_iUnion_fintype_le _ _)
  have hfin_q : volume (⋃ i, closedBall (q i) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun _ _ => measure_closedBall_lt_top).ne
      (measure_iUnion_fintype_le _ _)
  exact (ENNReal.toReal_le_toReal hfin_p hfin_q).mp hV2_le

private lemma kp_dim2 : ∀ (m : ℕ) (p q : Fin m → E2),
    (∀ i j, dist (p i) (p j) ≤ dist (q i) (q j)) →
    volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1) := by
  intro m
  induction m with
  | zero => intro p q _; simp
  | succ m ih =>
    intro p q hpq
    by_cases hinj : Function.Injective q
    · exact kp_dim2_injective p q hpq hinj
    · unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨i0, j0, hqeq, hij⟩ := hinj
      have hpeq : p i0 = p j0 := by
        have h := hpq i0 j0
        rw [hqeq, dist_self] at h
        exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
      let f : Fin m → Fin (m + 1) := i0.succAbove
      have hU_eq : ∀ g : Fin (m + 1) → E2, g i0 = g j0 →
          (⋃ i : Fin (m + 1), closedBall (g i) 1) = ⋃ k : Fin m, closedBall (g (f k)) 1 := fun g hg => by
        ext x; simp only [mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hii0 : i = i0
          · subst hii0
            obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
            exact ⟨k, by dsimp only [f]; rwa [hk, ← hg]⟩
          · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hii0
            exact ⟨k, by dsimp only [f]; rwa [hk]⟩
        · rintro ⟨k, hk⟩; exact ⟨f k, hk⟩
      rw [hU_eq p hpeq, hU_eq q hqeq]
      exact ih (p ∘ f) (q ∘ f) fun a b => hpq (f a) (f b)

end OMA.P_opg_kneser_poulsen_conjecture_R1_H1

open OMA.P_opg_kneser_poulsen_conjecture_R1_H1 in
theorem OMA.solution : OMA.R_opg_kneser_poulsen_conjecture_R1.H1 := by
  intro n m hn hm p q hpq
  interval_cases n
  · exact kp_dim0 hm p q
  · exact kp_dim1 hm p q hpq
  · exact kp_dim2 m p q hpq
