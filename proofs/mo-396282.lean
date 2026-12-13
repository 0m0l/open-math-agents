import OMAStatements.S_mo_396282
import Mathlib

/-!
# Counterexample to Denjoy–Perron Integrability of a.e. Derivatives of Continuous $VBG_*$ Functions (MO 396282)

We construct an explicit continuous function `counterF : ℝ → ℝ` on `[0, 1]` and an explicit function
`counterDeriv : ℝ → ℝ` such that:
1. `counterF` is continuous on `[0, 1]` and `IsVBGStarOn counterF (Set.Icc 0 1)`: on each dyadic
   subinterval `[uPt n j, vPt n j]` of `[1/(n+2), 1/(n+1)]` (`0 ≤ j < 2^(n+1)`), `counterF` rises
   monotonically from `0` to `2^{-(n+1)}` via a rescaled Cantor function (`cantorFun`), and on
   `[vPt n j, wPt n j]` it drops linearly from `2^{-(n+1)}` back to `0`. Thus `[0, 1]` is covered
   by `{0}` and countably many closed monotone/antitone pieces on each of which `counterF` has
   bounded restricted variation.
2. `HasDerivWithinAt counterF (counterDeriv x) (Set.Icc 0 1) x` holds Lebesgue-a.e. on `[0, 1]`,
   where `counterDeriv` equals `-2 / (1/(n+1) - 1/(n+2))` on `(vPt n j, wPt n j)` and `0` elsewhere
   (using `HasDerivAt cantorFun 0 x` a.e. on `[0, 1]`).
3. `counterDeriv` is not Henstock–Kurzweil (`DenjoyPerronIntegrableOn`) integrable on `[0, 1]`:
   evaluating a putative Henstock convergence gauge at `0` on `[0, 1/(n+1)]` and `[0, 1/(n+2)]`
   forces `|∫_{1/(n+2)}^{1/(n+1)} counterDeriv| ≤ 1/2`, whereas integrating the explicit piecewise-linear
   primitive `primG n` gives `∫_{1/(n+2)}^{1/(n+1)} counterDeriv = -1`.
-/

namespace OMA.P_mo_396282

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal NNReal
open OMA.S_mo_396282

section CantorFunction

private def c0 (x : ℝ) : ℝ := max 0 (min 1 x)

private noncomputable def cStep (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then (1 / 2) * g (3 * x)
  else if x ≤ 2 / 3 then 1 / 2
  else 1 / 2 + (1 / 2) * g (3 * x - 2)

private noncomputable def cSeq : ℕ → ℝ → ℝ
  | 0 => c0
  | k + 1 => cStep (cSeq k)

private lemma cSeq_nonneg (k : ℕ) (x : ℝ) : 0 ≤ cSeq k x := by
  induction k generalizing x with
  | zero => exact le_max_left 0 _
  | succ k ih =>
    dsimp [cSeq, cStep]
    split_ifs <;> linarith [ih (3 * x), ih (3 * x - 2)]

private lemma cSeq_le_one (k : ℕ) (x : ℝ) : cSeq k x ≤ 1 := by
  induction k generalizing x with
  | zero => exact max_le (by norm_num) (min_le_left 1 x)
  | succ k ih =>
    dsimp [cSeq, cStep]
    split_ifs <;> linarith [ih (3 * x), ih (3 * x - 2)]

private lemma cSeq_of_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) : cSeq k x = 0 := by
  induction k generalizing x with
  | zero =>
    dsimp [cSeq, c0]
    rw [min_eq_right (le_trans hx (by norm_num)), max_eq_left hx]
  | succ k ih =>
    dsimp [cSeq, cStep]
    rw [if_pos (le_trans hx (by norm_num)), ih (by linarith), mul_zero]

private lemma cSeq_of_one_le (k : ℕ) {x : ℝ} (hx : 1 ≤ x) : cSeq k x = 1 := by
  induction k generalizing x with
  | zero =>
    dsimp [cSeq, c0]
    rw [min_eq_left hx, max_eq_right (by norm_num)]
  | succ k ih =>
    dsimp [cSeq, cStep]
    rw [if_neg (by linarith), if_neg (by linarith), ih (by linarith)]
    ring

private lemma cSeq_monotone (k : ℕ) : Monotone (cSeq k) := by
  induction k with
  | zero =>
    intro x y hxy
    exact max_le_max_left 0 (min_le_min_left 1 hxy)
  | succ k ih =>
    intro x y hxy
    dsimp [cSeq, cStep]
    by_cases hx1 : x ≤ 1 / 3 <;> by_cases hy1 : y ≤ 1 / 3
    · rw [if_pos hx1, if_pos hy1]
      exact mul_le_mul_of_nonneg_left (ih (by linarith)) (by norm_num)
    · rw [if_pos hx1, if_neg hy1]
      have hle : cSeq k (3 * x) ≤ 1 := cSeq_le_one k (3 * x)
      split_ifs
      · linarith
      · have h0 : 0 ≤ cSeq k (3 * y - 2) := cSeq_nonneg k (3 * y - 2)
        linarith
    · exact absurd (le_trans hxy hy1) hx1
    · rw [if_neg hx1, if_neg hy1]
      by_cases hx2 : x ≤ 2 / 3 <;> by_cases hy2 : y ≤ 2 / 3
      · rw [if_pos hx2, if_pos hy2]
      · rw [if_pos hx2, if_neg hy2]
        have h0 : 0 ≤ cSeq k (3 * y - 2) := cSeq_nonneg k (3 * y - 2)
        linarith
      · exact absurd (le_trans hxy hy2) hx2
      · rw [if_neg hx2, if_neg hy2]
        linarith [ih (by linarith : 3 * x - 2 ≤ 3 * y - 2)]

private lemma cSeq_continuous (k : ℕ) : Continuous (cSeq k) := by
  induction k with
  | zero => exact continuous_const.max (continuous_const.min continuous_id)
  | succ k ih =>
    dsimp [cSeq, cStep]
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact continuous_const.mul (ih.comp (continuous_const.mul continuous_id))
    · refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
      · exact continuous_const.add
          (continuous_const.mul (ih.comp ((continuous_const.mul continuous_id).sub continuous_const)))
      · intro x hx
        rw [hx]
        norm_num [cSeq_of_nonpos k le_rfl]
    · intro x hx
      rw [hx]
      have h13 : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
      rw [if_pos h13]
      norm_num [cSeq_of_one_le k le_rfl]

private lemma cStep_diff_bound {g₁ g₂ : ℝ → ℝ} {M : ℝ} (hM : ∀ y, ‖g₁ y - g₂ y‖ ≤ M) (x : ℝ) :
    ‖cStep g₁ x - cStep g₂ x‖ ≤ (1 / 2) * M := by
  dsimp [cStep]
  change |cStep g₁ x - cStep g₂ x| ≤ (1 / 2) * M
  dsimp [cStep]
  by_cases hx1 : x ≤ 1 / 3
  · rw [if_pos hx1, if_pos hx1, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (hM (3 * x)) (by norm_num)
  · rw [if_neg hx1, if_neg hx1]
    by_cases hx2 : x ≤ 2 / 3
    · rw [if_pos hx2, if_pos hx2, sub_self, abs_zero]
      have h0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
      positivity
    · rw [if_neg hx2, if_neg hx2]
      have heq : (1 / 2 + 1 / 2 * g₁ (3 * x - 2)) - (1 / 2 + 1 / 2 * g₂ (3 * x - 2)) =
          (1 / 2) * (g₁ (3 * x - 2) - g₂ (3 * x - 2)) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (hM (3 * x - 2)) (by norm_num)

private lemma cSeq_diff_bound (k : ℕ) (x : ℝ) :
    ‖cSeq (k + 1) x - cSeq k x‖ ≤ (1 / 2 : ℝ) ^ k := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Real.norm_eq_abs, abs_sub_le_iff]
    constructor <;> linarith [cSeq_nonneg 0 x, cSeq_le_one 0 x, cSeq_nonneg 1 x, cSeq_le_one 1 x]
  | succ k ih =>
    change ‖cStep (cSeq (k + 1)) x - cStep (cSeq k) x‖ ≤ (1 / 2 : ℝ) ^ (k + 1)
    rw [pow_succ']
    exact cStep_diff_bound ih x

/-- The Cantor function (devil's staircase) on `ℝ`. -/
noncomputable def cantorFun (x : ℝ) : ℝ :=
  cSeq 0 x + ∑' k : ℕ, (cSeq (k + 1) x - cSeq k x)

private lemma cantorFun_summable (x : ℝ) :
    Summable (fun k : ℕ => cSeq (k + 1) x - cSeq k x) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    fun k => cSeq_diff_bound k x

private lemma cSeq_tendsto_cantorFun (x : ℝ) :
    Tendsto (fun n => cSeq n x) atTop (nhds (cantorFun x)) := by
  have hs := (cantorFun_summable x).hasSum
  have ht : Tendsto (fun n => cSeq 0 x + ∑ k ∈ Finset.range n, (cSeq (k + 1) x - cSeq k x)) atTop
      (nhds (cSeq 0 x + ∑' k : ℕ, (cSeq (k + 1) x - cSeq k x))) :=
    tendsto_const_nhds.add hs.tendsto_sum_nat
  refine ht.congr fun n => ?_
  rw [Finset.sum_range_sub (fun k => cSeq k x) n]
  ring

private lemma cantorFun_continuous : Continuous cantorFun := by
  refine (cSeq_continuous 0).add ?_
  exact continuous_tsum (fun k => (cSeq_continuous (k + 1)).sub (cSeq_continuous k))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (fun k x => cSeq_diff_bound k x)

private lemma cantorFun_monotone : Monotone cantorFun := by
  intro x y hxy
  exact le_of_tendsto_of_tendsto (cSeq_tendsto_cantorFun x) (cSeq_tendsto_cantorFun y)
    (Eventually.of_forall fun n => cSeq_monotone n hxy)

private lemma cantorFun_of_nonpos {x : ℝ} (hx : x ≤ 0) : cantorFun x = 0 :=
  tendsto_nhds_unique (cSeq_tendsto_cantorFun x)
    (by simp [cSeq_of_nonpos _ hx])

private lemma cantorFun_of_one_le {x : ℝ} (hx : 1 ≤ x) : cantorFun x = 1 :=
  tendsto_nhds_unique (cSeq_tendsto_cantorFun x)
    (by simp [cSeq_of_one_le _ hx])

private lemma cantorFun_nonneg (x : ℝ) : 0 ≤ cantorFun x := by
  by_cases h : x ≤ 0
  · rw [cantorFun_of_nonpos h]
  · exact (cantorFun_of_nonpos le_rfl).symm ▸ cantorFun_monotone (le_of_not_ge h)

private lemma cantorFun_le_one (x : ℝ) : cantorFun x ≤ 1 := by
  by_cases h : 1 ≤ x
  · rw [cantorFun_of_one_le h]
  · exact (cantorFun_of_one_le le_rfl) ▸ cantorFun_monotone (le_of_not_ge h)

private lemma cantorFun_middle {x : ℝ} (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 2 / 3) :
    cantorFun x = 1 / 2 := by
  have hconst : ∀ n, cSeq (n + 1) x = 1 / 2 := by
    intro n
    dsimp [cSeq, cStep]
    by_cases h1 : x ≤ 1 / 3
    · have hx : x = 1 / 3 := le_antisymm h1 hx1
      rw [if_pos h1, hx]
      norm_num [cSeq_of_one_le n le_rfl]
    · rw [if_neg h1, if_pos hx2]
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (cSeq_tendsto_cantorFun x))
    (by simp [hconst])

private lemma cantorFun_left {x : ℝ} (hx : x ≤ 1 / 3) :
    cantorFun x = (1 / 2) * cantorFun (3 * x) := by
  have hstep : ∀ n, cSeq (n + 1) x = (1 / 2) * cSeq n (3 * x) := by
    intro n; dsimp [cSeq, cStep]; rw [if_pos hx]
  have hlim : Tendsto (fun n => cSeq (n + 1) x) atTop (nhds ((1 / 2) * cantorFun (3 * x))) := by
    simpa [hstep] using tendsto_const_nhds.mul (cSeq_tendsto_cantorFun (3 * x))
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (cSeq_tendsto_cantorFun x)) hlim

private lemma cantorFun_right {x : ℝ} (hx : 2 / 3 ≤ x) :
    cantorFun x = 1 / 2 + (1 / 2) * cantorFun (3 * x - 2) := by
  have hstep : ∀ n, cSeq (n + 1) x = 1 / 2 + (1 / 2) * cSeq n (3 * x - 2) := by
    intro n
    by_cases h2 : x = 2 / 3
    · subst h2; dsimp [cSeq, cStep]; rw [if_neg (by norm_num), if_pos le_rfl]
      norm_num [cSeq_of_nonpos n le_rfl]
    · have hgt : 2 / 3 < x := lt_of_le_of_ne hx (Ne.symm h2)
      dsimp [cSeq, cStep]
      rw [if_neg (by linarith), if_neg (by linarith)]
  have hlim : Tendsto (fun n => cSeq (n + 1) x) atTop
      (nhds (1 / 2 + (1 / 2) * cantorFun (3 * x - 2))) := by
    simpa [hstep] using tendsto_const_nhds.add (tendsto_const_nhds.mul (cSeq_tendsto_cantorFun (3 * x - 2)))
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (cSeq_tendsto_cantorFun x)) hlim

private def flatSet : ℕ → Set ℝ
  | 0 => Set.Ioo (1 / 3) (2 / 3)
  | k + 1 => ((fun x : ℝ => 3 * x) ⁻¹' flatSet k) ∪ ((fun x : ℝ => 3 * x - 2) ⁻¹' flatSet k)

private lemma flatSet_subset_Ioo : ∀ k, flatSet k ⊆ Set.Ioo 0 1
  | 0 => fun _ ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
  | k + 1 => by
    rintro x (hx | hx)
    · obtain ⟨h1, h2⟩ := flatSet_subset_Ioo k hx
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨h1, h2⟩ := flatSet_subset_Ioo k hx
      exact ⟨by linarith, by linarith⟩

private lemma flatSet_isOpen : ∀ k, IsOpen (flatSet k)
  | 0 => isOpen_Ioo
  | k + 1 =>
    ((flatSet_isOpen k).preimage (continuous_const.mul continuous_id)).union
      ((flatSet_isOpen k).preimage ((continuous_const.mul continuous_id).sub continuous_const))

private lemma flatSet_disjoint_zero (k : ℕ) : Disjoint (flatSet 0) (flatSet (k + 1)) := by
  rw [Set.disjoint_left]
  rintro x ⟨hx1, hx2⟩ (hx | hx)
  · obtain ⟨_, h2⟩ := flatSet_subset_Ioo k hx
    linarith
  · obtain ⟨h1, _⟩ := flatSet_subset_Ioo k hx
    linarith

private lemma flatSet_pairwise_disjoint : Pairwise (fun i j => Disjoint (flatSet i) (flatSet j)) := by
  have hlt : ∀ i j, i < j → Disjoint (flatSet i) (flatSet j) := by
    intro i
    induction i with
    | zero =>
      intro j hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
      exact flatSet_disjoint_zero k
    | succ i ih =>
      intro j hj
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_trans (Nat.zero_lt_succ i) hj))
      have hij : i < j' := Nat.succ_lt_succ_iff.mp hj
      have hdisj := ih j' hij
      rw [Set.disjoint_left] at hdisj ⊢
      rintro x (hx | hx) (hy | hy)
      · exact hdisj hx hy
      · have h1 := (flatSet_subset_Ioo i hx).2
        have h2 := (flatSet_subset_Ioo j' hy).1
        linarith
      · have h1 := (flatSet_subset_Ioo i hx).1
        have h2 := (flatSet_subset_Ioo j' hy).2
        linarith
      · exact hdisj hx hy
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

private lemma hasDerivAt_cantorFun_of_mem_flatSet :
    ∀ k x, x ∈ flatSet k → HasDerivAt cantorFun 0 x := by
  intro k
  induction k with
  | zero =>
    intro x ⟨hx1, hx2⟩
    have hev : cantorFun =ᶠ[nhds x] fun _ => (1 / 2 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx1 hx2] with y ⟨hy1, hy2⟩
      exact cantorFun_middle hy1.le hy2.le
    exact (hasDerivAt_const x (1 / 2)).congr_of_eventuallyEq hev
  | succ k ih =>
    rintro x (hx | hx)
    · obtain ⟨h1, h2⟩ := flatSet_subset_Ioo k hx
      have hd := ih (3 * x) hx
      have hev : cantorFun =ᶠ[nhds x] fun y => (1 / 2) * cantorFun (3 * y) := by
        filter_upwards [Iio_mem_nhds (by linarith : x < 1 / 3)] with y hy
        exact cantorFun_left hy.le
      have hmul3 : HasDerivAt (fun y : ℝ => 3 * y) 3 x := by
        simpa using (hasDerivAt_id x).const_mul 3
      have hchain : HasDerivAt (fun y => (1 / 2 : ℝ) * cantorFun (3 * y)) ((1 / 2) * (0 * 3)) x :=
        (hd.comp x hmul3).const_mul (1 / 2)
      simpa using hchain.congr_of_eventuallyEq hev
    · obtain ⟨h1, h2⟩ := flatSet_subset_Ioo k hx
      have hd := ih (3 * x - 2) hx
      have hev : cantorFun =ᶠ[nhds x] fun y => 1 / 2 + (1 / 2) * cantorFun (3 * y - 2) := by
        filter_upwards [Ioi_mem_nhds (by linarith : 2 / 3 < x)] with y hy
        exact cantorFun_right hy.le
      have hsub : HasDerivAt (fun y : ℝ => 3 * y - 2) 3 x := by
        simpa using ((hasDerivAt_id x).const_mul 3).sub_const 2
      have hchain : HasDerivAt (fun y => (1 / 2 : ℝ) + (1 / 2) * cantorFun (3 * y - 2))
          ((1 / 2) * (0 * 3)) x :=
        ((hd.comp x hsub).const_mul (1 / 2)).const_add (1 / 2)
      simpa using hchain.congr_of_eventuallyEq hev

private lemma volume_flatSet (k : ℕ) :
    volume (flatSet k) = ((1 / 3 : ℝ≥0) : ℝ≥0∞) * ((2 / 3 : ℝ≥0) : ℝ≥0∞) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, mul_one, flatSet, Real.volume_Ioo]
    rw [show (2 / 3 - 1 / 3 : ℝ) = ((1 / 3 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
  | succ k ih =>
    rw [flatSet]
    have hdisj : Disjoint ((fun x : ℝ => 3 * x) ⁻¹' flatSet k)
        ((fun x : ℝ => 3 * x - 2) ⁻¹' flatSet k) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1 := (flatSet_subset_Ioo k hx1).2
      have h2 := (flatSet_subset_Ioo k hx2).1
      linarith
    rw [measure_union hdisj
      ((flatSet_isOpen k).measurableSet.preimage (by fun_prop))]
    have hinv3 : ENNReal.ofReal |((3 : ℝ)⁻¹)| = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
      rw [abs_of_pos (by norm_num), show ((3 : ℝ)⁻¹) = ((1 / 3 : ℝ≥0) : ℝ) by norm_num,
        ENNReal.ofReal_coe_nnreal]
    have hL : volume ((fun x : ℝ => 3 * x) ⁻¹' flatSet k) =
        ((1 / 3 : ℝ≥0) : ℝ≥0∞) * volume (flatSet k) := by
      rw [Real.volume_preimage_mul_left (by norm_num), hinv3]
    have hR : volume ((fun x : ℝ => 3 * x - 2) ⁻¹' flatSet k) =
        ((1 / 3 : ℝ≥0) : ℝ≥0∞) * volume (flatSet k) := by
      have heq : (fun x : ℝ => 3 * x - 2) ⁻¹' flatSet k =
          (fun x : ℝ => 3 * x) ⁻¹' ((fun y : ℝ => y - 2) ⁻¹' flatSet k) := rfl
      rw [heq, Real.volume_preimage_mul_left (by norm_num), hinv3]
      have htr : volume ((fun y : ℝ => y - 2) ⁻¹' flatSet k) = volume (flatSet k) := by
        simp [sub_eq_add_neg]
      rw [htr]
    rw [hL, hR, ih]
    norm_cast
    ring

private lemma ae_hasDerivAt_cantorFun_Icc :
    ∀ᵐ x ∂(volume.restrict (Set.Icc 0 1)), HasDerivAt cantorFun 0 x := by
  let U := ⋃ k : ℕ, flatSet k
  have hU_sub : U ⊆ Set.Icc 0 1 :=
    Set.iUnion_subset fun k => (flatSet_subset_Ioo k).trans Set.Ioo_subset_Icc_self
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun k => (flatSet_isOpen k).measurableSet
  have hvolU : volume U = 1 := by
    rw [measure_iUnion flatSet_pairwise_disjoint fun k => (flatSet_isOpen k).measurableSet]
    simp_rw [volume_flatSet, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have h23_le : (2 / 3 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    have hsub_nn : (1 : ℝ≥0) - (2 / 3 : ℝ≥0) = (1 / 3 : ℝ≥0) := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub h23_le]
      norm_num
    have hsub : (1 : ℝ≥0∞) - ((2 / 3 : ℝ≥0) : ℝ≥0∞) = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_one, ← ENNReal.coe_sub, hsub_nn]
    rw [hsub, ← ENNReal.coe_inv (NNReal.coe_ne_zero.mp (by norm_num)), ← ENNReal.coe_mul]
    have hmul_nn : (1 / 3 : ℝ≥0) * (1 / 3 : ℝ≥0)⁻¹ = 1 := by
      apply NNReal.coe_injective
      push_cast
      norm_num
    rw [hmul_nn, ENNReal.coe_one]
  have hdiff_null : volume (Set.Icc (0 : ℝ) 1 \ U) = 0 := by
    rw [measure_sdiff hU_sub hU_meas.nullMeasurableSet (by rw [hvolU]; exact ENNReal.one_ne_top)]
    rw [Real.volume_Icc, hvolU]
    norm_num
  rw [ae_restrict_iff' measurableSet_Icc]
  have hU_ae : ∀ᵐ x ∂volume, x ∉ Set.Icc (0 : ℝ) 1 \ U := by
    rw [ae_iff]
    simp only [not_not]
    exact hdiff_null
  filter_upwards [hU_ae] with x hx hxIcc
  by_contra hnot
  apply hx
  refine ⟨hxIcc, ?_⟩
  intro hxU
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxU
  exact hnot (hasDerivAt_cantorFun_of_mem_flatSet k x hk)

end CantorFunction

section CounterexampleDef

private noncomputable def unitTent (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then cantorFun (2 * t) else max 0 (2 - 2 * t)

private lemma unitTent_of_nonpos {t : ℝ} (ht : t ≤ 0) : unitTent t = 0 := by
  dsimp [unitTent]
  rw [if_pos (le_trans ht (by norm_num)), cantorFun_of_nonpos (by linarith)]

private lemma unitTent_of_one_le {t : ℝ} (ht : 1 ≤ t) : unitTent t = 0 := by
  dsimp [unitTent]
  rw [if_neg (by linarith), max_eq_left (by linarith)]

private lemma unitTent_nonneg (t : ℝ) : 0 ≤ unitTent t := by
  dsimp [unitTent]
  split_ifs
  · exact cantorFun_nonneg _
  · exact le_max_left 0 _

private lemma unitTent_le_one (t : ℝ) : unitTent t ≤ 1 := by
  dsimp [unitTent]
  split_ifs with h
  · exact cantorFun_le_one _
  · exact max_le (by norm_num) (by linarith)

private lemma unitTent_continuous : Continuous unitTent := by
  refine Continuous.if_le (cantorFun_continuous.comp (continuous_const.mul continuous_id))
    (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id)))
    continuous_id continuous_const ?_
  intro t ht
  rw [ht]
  norm_num [cantorFun_of_one_le le_rfl]

private noncomputable def aEnd (n : ℕ) : ℝ := 1 / (n + 2 : ℝ)
private noncomputable def bEnd (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
private def nSub (n : ℕ) : ℕ := 2 ^ (n + 1)
private noncomputable def hAmp (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

private lemma nSub_pos (n : ℕ) : 0 < (nSub n : ℝ) :=
  Nat.cast_pos.mpr (pow_pos (by norm_num) _)

private lemma one_le_nSub (n : ℕ) : 1 ≤ nSub n :=
  Nat.succ_le_of_lt (pow_pos (by norm_num) _)

private lemma aEnd_pos (n : ℕ) : 0 < aEnd n := by
  dsimp [aEnd]; positivity

private lemma aEnd_lt_bEnd (n : ℕ) : aEnd n < bEnd n := by
  dsimp [aEnd, bEnd]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private lemma bEnd_le_one (n : ℕ) : bEnd n ≤ 1 := by
  dsimp [bEnd]
  exact div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma nSub_mul_hAmp (n : ℕ) : (nSub n : ℝ) * hAmp n = 1 := by
  dsimp [nSub, hAmp]
  push_cast
  rw [← mul_pow]
  norm_num

private noncomputable def uPt (n j : ℕ) : ℝ :=
  aEnd n + (j : ℝ) * (bEnd n - aEnd n) / (nSub n : ℝ)

private noncomputable def vPt (n j : ℕ) : ℝ :=
  aEnd n + ((j : ℝ) + 1 / 2) * (bEnd n - aEnd n) / (nSub n : ℝ)

private noncomputable def wPt (n j : ℕ) : ℝ :=
  aEnd n + ((j : ℝ) + 1) * (bEnd n - aEnd n) / (nSub n : ℝ)

private lemma uPt_lt_vPt (n j : ℕ) : uPt n j < vPt n j := by
  have hpos : 0 < bEnd n - aEnd n := sub_pos.mpr (aEnd_lt_bEnd n)
  have hN : 0 < (nSub n : ℝ) := nSub_pos n
  dsimp [uPt, vPt]
  have hdiff : (j : ℝ) * (bEnd n - aEnd n) / nSub n < ((j : ℝ) + 1 / 2) * (bEnd n - aEnd n) / nSub n :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hpos) hN
  linarith

private lemma vPt_lt_wPt (n j : ℕ) : vPt n j < wPt n j := by
  have hpos : 0 < bEnd n - aEnd n := sub_pos.mpr (aEnd_lt_bEnd n)
  have hN : 0 < (nSub n : ℝ) := nSub_pos n
  dsimp [vPt, wPt]
  have hdiff : ((j : ℝ) + 1 / 2) * (bEnd n - aEnd n) / nSub n < ((j : ℝ) + 1) * (bEnd n - aEnd n) / nSub n :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hpos) hN
  linarith

private lemma aEnd_le_uPt (n j : ℕ) : aEnd n ≤ uPt n j := by
  have hpos : 0 < bEnd n - aEnd n := sub_pos.mpr (aEnd_lt_bEnd n)
  have hN : 0 < (nSub n : ℝ) := nSub_pos n
  dsimp [uPt]
  have : 0 ≤ (j : ℝ) * (bEnd n - aEnd n) / nSub n := by positivity
  linarith

private lemma wPt_le_bEnd {n j : ℕ} (hj : j < nSub n) : wPt n j ≤ bEnd n := by
  have hpos : 0 < bEnd n - aEnd n := sub_pos.mpr (aEnd_lt_bEnd n)
  have hN : 0 < (nSub n : ℝ) := nSub_pos n
  dsimp [wPt]
  have hj' : (j : ℝ) + 1 ≤ nSub n := by exact_mod_cast hj
  have hdiv : ((j : ℝ) + 1) * (bEnd n - aEnd n) / (nSub n : ℝ) ≤ bEnd n - aEnd n := by
    rw [div_le_iff₀ hN]
    exact (mul_le_mul_of_nonneg_right hj' hpos.le).trans_eq (mul_comm _ _)
  linarith

private lemma coord_ge_of_uPt_le {n j : ℕ} {x : ℝ} (hx : uPt n j ≤ x) :
    (j : ℝ) ≤ ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n := by
  have hpos : 0 < bEnd n - aEnd n := sub_pos.mpr (aEnd_lt_bEnd n)
  have hN : 0 < (nSub n : ℝ) := nSub_pos n
  dsimp [uPt] at hx
  have h1 : (j : ℝ) * (bEnd n - aEnd n) / (nSub n : ℝ) ≤ x - aEnd n := by linarith
  have h2 : (j : ℝ) * (bEnd n - aEnd n) ≤ (x - aEnd n) * (nSub n : ℝ) := (div_le_iff₀ hN).mp h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact h2

private lemma coord_le_of_le_vPt {n j : ℕ} {x : ℝ} (hx : x ≤ vPt n j) :
    ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n ≤ (j : ℝ) + 1 / 2 := by
  have hpos : 0 < bEnd n - aEnd n := sub_pos.mpr (aEnd_lt_bEnd n)
  have hN : 0 < (nSub n : ℝ) := nSub_pos n
  dsimp [vPt] at hx
  have h1 : x - aEnd n ≤ ((j : ℝ) + 1 / 2) * (bEnd n - aEnd n) / (nSub n : ℝ) := by linarith
  have h2 : (x - aEnd n) * (nSub n : ℝ) ≤ ((j : ℝ) + 1 / 2) * (bEnd n - aEnd n) := (le_div_iff₀ hN).mp h1
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  exact h2

private lemma coord_ge_of_vPt_le {n j : ℕ} {x : ℝ} (hx : vPt n j ≤ x) :
    (j : ℝ) + 1 / 2 ≤ ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n := by
  have hpos : 0 < bEnd n - aEnd n := sub_pos.mpr (aEnd_lt_bEnd n)
  have hN : 0 < (nSub n : ℝ) := nSub_pos n
  dsimp [vPt] at hx
  have h1 : ((j : ℝ) + 1 / 2) * (bEnd n - aEnd n) / (nSub n : ℝ) ≤ x - aEnd n := by linarith
  have h2 : ((j : ℝ) + 1 / 2) * (bEnd n - aEnd n) ≤ (x - aEnd n) * (nSub n : ℝ) := (div_le_iff₀ hN).mp h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact h2

private lemma coord_le_of_le_wPt {n j : ℕ} {x : ℝ} (hx : x ≤ wPt n j) :
    ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n ≤ (j : ℝ) + 1 := by
  have hpos : 0 < bEnd n - aEnd n := sub_pos.mpr (aEnd_lt_bEnd n)
  have hN : 0 < (nSub n : ℝ) := nSub_pos n
  dsimp [wPt] at hx
  have h1 : x - aEnd n ≤ ((j : ℝ) + 1) * (bEnd n - aEnd n) / (nSub n : ℝ) := by linarith
  have h2 : (x - aEnd n) * (nSub n : ℝ) ≤ ((j : ℝ) + 1) * (bEnd n - aEnd n) := (le_div_iff₀ hN).mp h1
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  exact h2

private noncomputable def blockTent (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j : Fin (nSub n), hAmp n * unitTent (((x - aEnd n) / (bEnd n - aEnd n)) * nSub n - j)

private lemma blockTent_continuous (n : ℕ) : Continuous (blockTent n) := by
  refine continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.mul (unitTent_continuous.comp (by fun_prop))

private lemma blockTent_eq_zero_of_le_aEnd {n : ℕ} {x : ℝ} (hx : x ≤ aEnd n) :
    blockTent n x = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have hpos : 0 < bEnd n - aEnd n := sub_pos.mpr (aEnd_lt_bEnd n)
  have hle : ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n - j ≤ 0 := by
    have h1 : (x - aEnd n) / (bEnd n - aEnd n) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hpos.le
    have h2 : (x - aEnd n) / (bEnd n - aEnd n) * nSub n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 (nSub_pos n).le
    linarith [Nat.cast_nonneg (α := ℝ) j.val]
  rw [unitTent_of_nonpos hle, mul_zero]

private lemma blockTent_eq_zero_of_bEnd_le {n : ℕ} {x : ℝ} (hx : bEnd n ≤ x) :
    blockTent n x = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have hpos : 0 < bEnd n - aEnd n := sub_pos.mpr (aEnd_lt_bEnd n)
  have hge1 : 1 ≤ (x - aEnd n) / (bEnd n - aEnd n) :=
    (one_le_div hpos).mpr (by linarith)
  have hj : (j.val + 1 : ℝ) ≤ nSub n := by exact_mod_cast j.isLt
  have hge : 1 ≤ ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n - j := by
    have hmul : (nSub n : ℝ) ≤ (x - aEnd n) / (bEnd n - aEnd n) * nSub n := by
      simpa using mul_le_mul_of_nonneg_right hge1 (nSub_pos n).le
    linarith
  rw [unitTent_of_one_le hge, mul_zero]

private lemma blockTent_bound (n : ℕ) (x : ℝ) : ‖blockTent n x‖ ≤ hAmp n := by
  have hnonneg : 0 ≤ blockTent n x :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by dsimp [hAmp]; positivity) (unitTent_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  unfold blockTent
  let u := ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n
  by_cases hex : ∃ j0 : Fin (nSub n), 0 < u - j0 ∧ u - j0 < 1
  · obtain ⟨j0, hj0⟩ := hex
    have hsingle : ∀ j ∈ (Finset.univ : Finset (Fin (nSub n))),
        j ≠ j0 → hAmp n * unitTent (u - j) = 0 := by
      intro j _ hne
      have hcast : j.val ≠ j0.val := Fin.val_ne_of_ne hne
      rcases lt_or_gt_of_ne hcast with hlt | hgt
      · have hle : (j.val : ℝ) + 1 ≤ j0.val := by exact_mod_cast hlt
        rw [unitTent_of_one_le (by linarith), mul_zero]
      · have hle : (j0.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hgt
        rw [unitTent_of_nonpos (by linarith), mul_zero]
    rw [Finset.sum_eq_single_of_mem j0 (Finset.mem_univ j0) hsingle]
    calc hAmp n * unitTent (u - j0) ≤ hAmp n * 1 :=
          mul_le_mul_of_nonneg_left (unitTent_le_one _) (by dsimp [hAmp]; positivity)
      _ = hAmp n := mul_one _
  · push Not at hex
    have hzero : (∑ j : Fin (nSub n), hAmp n * unitTent (u - j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h0 : 0 < u - j
      · rw [unitTent_of_one_le (hex j h0), mul_zero]
      · rw [unitTent_of_nonpos (le_of_not_gt h0), mul_zero]
    rw [hzero]
    dsimp [hAmp]
    positivity

/-- The continuous `VBG_*` counterexample `F : ℝ → ℝ`. -/
noncomputable def counterF (x : ℝ) : ℝ := ∑' n : ℕ, blockTent n x

lemma counterF_continuous : Continuous counterF := by
  refine continuous_tsum blockTent_continuous
    (by
      have hs : Summable (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine hs.congr fun n => ?_
      dsimp [hAmp]; rw [pow_succ'])
    blockTent_bound

private lemma counterF_eq_blockTent {n : ℕ} {x : ℝ} (h1 : aEnd n ≤ x) (h2 : x ≤ bEnd n) :
    counterF x = blockTent n x := by
  refine tsum_eq_single n ?_
  intro m hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hbm : bEnd n ≤ aEnd m := by
      dsimp [bEnd, aEnd]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ n + 1))
    exact blockTent_eq_zero_of_le_aEnd (le_trans h2 hbm)
  · have ham : bEnd m ≤ aEnd n := by
      dsimp [bEnd, aEnd]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : n + 2 ≤ m + 1))
    exact blockTent_eq_zero_of_bEnd_le (le_trans ham h1)

private lemma counterF_eq_of_uPt_wPt {n : ℕ} {j : Fin (nSub n)} {x : ℝ}
    (h1 : uPt n j ≤ x) (h2 : x ≤ wPt n j) :
    counterF x = hAmp n * unitTent (((x - aEnd n) / (bEnd n - aEnd n)) * nSub n - j) := by
  have ha : aEnd n ≤ x := le_trans (aEnd_le_uPt n j) h1
  have hb : x ≤ bEnd n := le_trans h2 (wPt_le_bEnd j.isLt)
  rw [counterF_eq_blockTent ha hb]
  refine Finset.sum_eq_single j ?_ (fun hj => absurd (Finset.mem_univ j) hj)
  intro j' _ hne
  have hcast : j'.val ≠ j.val := Fin.val_ne_of_ne hne
  have hlo := coord_ge_of_uPt_le h1
  have hhi := coord_le_of_le_wPt h2
  rcases lt_or_gt_of_ne hcast with hlt | hgt
  · have hle : (j'.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
    rw [unitTent_of_one_le (by linarith), mul_zero]
  · have hle : (j.val : ℝ) + 1 ≤ j'.val := by exact_mod_cast hgt
    rw [unitTent_of_nonpos (by linarith), mul_zero]

private lemma counterF_eq_left {n : ℕ} {j : Fin (nSub n)} {x : ℝ}
    (h1 : uPt n j ≤ x) (h2 : x ≤ vPt n j) :
    counterF x = hAmp n * cantorFun (2 * (((x - aEnd n) / (bEnd n - aEnd n)) * nSub n - j)) := by
  rw [counterF_eq_of_uPt_wPt h1 (le_trans h2 (vPt_lt_wPt n j).le)]
  have hle : ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n - j ≤ 1 / 2 := by
    linarith [coord_le_of_le_vPt h2]
  simp only [unitTent, if_pos hle]

private lemma counterF_eq_right {n : ℕ} {j : Fin (nSub n)} {x : ℝ}
    (h1 : vPt n j ≤ x) (h2 : x ≤ wPt n j) :
    counterF x = hAmp n * (2 - 2 * (((x - aEnd n) / (bEnd n - aEnd n)) * nSub n - j)) := by
  rw [counterF_eq_of_uPt_wPt (le_trans (uPt_lt_vPt n j).le h1) h2]
  have hge : 1 / 2 ≤ ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n - j := by
    linarith [coord_ge_of_vPt_le h1]
  have hle : ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n - j ≤ 1 := by
    linarith [coord_le_of_le_wPt h2]
  by_cases heq : ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n - j = 1 / 2
  · simp [unitTent, heq, cantorFun_of_one_le le_rfl]
    norm_num
  · have hgt : 1 / 2 < ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n - j :=
      lt_of_le_of_ne hge (Ne.symm heq)
    dsimp [unitTent]
    rw [if_neg (not_le_of_gt hgt), max_eq_right (by linarith)]

end CounterexampleDef

section VBGStarSection

private lemma hasBoundedRestrictedVariationOn_singleton (F : ℝ → ℝ) (x₀ : ℝ) :
    HasBoundedRestrictedVariationOn F {x₀} := by
  refine ⟨0, fun n lower upper _ => ?_⟩
  have h0 : ∀ i : Fin n, Metric.ediam (F '' Set.Icc (lower i : ℝ) (upper i : ℝ)) = 0 := by
    intro i
    have hl : (lower i : ℝ) = x₀ := (lower i).prop
    have hu : (upper i : ℝ) = x₀ := (upper i).prop
    rw [hl, hu, Set.Icc_self, Set.image_singleton, Metric.ediam_singleton]
  simp [h0]

private lemma hasBoundedRestrictedVariationOn_of_monotoneOn {F : ℝ → ℝ} {p q : ℝ}
    (hpq : p ≤ q) (hmono : MonotoneOn F (Set.Icc p q)) :
    HasBoundedRestrictedVariationOn F (Set.Icc p q) := by
  refine ⟨‖F q - F p‖₊, fun n lower upper ⟨hle, hdisj⟩ => ?_⟩
  have he : ∀ i : Fin n,
      Metric.ediam (F '' Set.Icc (lower i : ℝ) (upper i : ℝ)) ≤
        volume (Set.Ioo (F (lower i : ℝ)) (F (upper i : ℝ))) := by
    intro i
    rw [Real.volume_Ioo]
    refine Metric.ediam_le_of_forall_dist_le ?_
    rintro y ⟨x₁, hx₁, rfl⟩ z ⟨x₂, hx₂, rfl⟩
    have hx₁' : x₁ ∈ Set.Icc p q := ⟨le_trans (lower i).prop.1 hx₁.1, le_trans hx₁.2 (upper i).prop.2⟩
    have hx₂' : x₂ ∈ Set.Icc p q := ⟨le_trans (lower i).prop.1 hx₂.1, le_trans hx₂.2 (upper i).prop.2⟩
    have hy1 : F (lower i : ℝ) ≤ F x₁ := hmono (lower i).prop hx₁' hx₁.1
    have hy2 : F x₁ ≤ F (upper i : ℝ) := hmono hx₁' (upper i).prop hx₁.2
    have hz1 : F (lower i : ℝ) ≤ F x₂ := hmono (lower i).prop hx₂' hx₂.1
    have hz2 : F x₂ ≤ F (upper i : ℝ) := hmono hx₂' (upper i).prop hx₂.2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hdisjF : Pairwise (fun i j : Fin n =>
      Disjoint (Set.Ioo (F (lower i : ℝ)) (F (upper i : ℝ)))
        (Set.Ioo (F (lower j : ℝ)) (F (upper j : ℝ)))) := by
    intro i j hij
    by_cases hi : (lower i : ℝ) < (upper i : ℝ)
    · by_cases hj : (lower j : ℝ) < (upper j : ℝ)
      · have hsep : (upper i : ℝ) ≤ (lower j : ℝ) ∨ (upper j : ℝ) ≤ (lower i : ℝ) := by
          by_contra hnot
          push Not at hnot
          set mid := (max (lower i : ℝ) (lower j : ℝ) + min (upper i : ℝ) (upper j : ℝ)) / 2
          have hm : max (lower i : ℝ) (lower j : ℝ) < min (upper i : ℝ) (upper j : ℝ) :=
            max_lt (lt_min hi hnot.2) (lt_min hnot.1 hj)
          have h1i : (lower i : ℝ) ≤ max (lower i : ℝ) (lower j : ℝ) := le_max_left _ _
          have h2i : min (upper i : ℝ) (upper j : ℝ) ≤ (upper i : ℝ) := min_le_left _ _
          have h1j : (lower j : ℝ) ≤ max (lower i : ℝ) (lower j : ℝ) := le_max_right _ _
          have h2j : min (upper i : ℝ) (upper j : ℝ) ≤ (upper j : ℝ) := min_le_right _ _
          have hmi : mid ∈ Set.Ioo (lower i : ℝ) (upper i : ℝ) := by
            dsimp [mid]; constructor <;> linarith
          have hmj : mid ∈ Set.Ioo (lower j : ℝ) (upper j : ℝ) := by
            dsimp [mid]; constructor <;> linarith
          exact Set.disjoint_left.mp (hdisj hij) hmi hmj
        rw [Set.disjoint_left]
        rintro y ⟨hy1, hy2⟩ ⟨hy3, hy4⟩
        rcases hsep with h | h
        · have := hmono (upper i).prop (lower j).prop h
          linarith
        · have := hmono (upper j).prop (lower i).prop h
          linarith
      · have heq : (lower j : ℝ) = (upper j : ℝ) := le_antisymm (hle j) (le_of_not_gt hj)
        rw [heq, Set.Ioo_self]
        exact disjoint_bot_right
    · have heq : (lower i : ℝ) = (upper i : ℝ) := le_antisymm (hle i) (le_of_not_gt hi)
      rw [heq, Set.Ioo_self]
      exact disjoint_bot_left
  have hsub : ∀ i : Fin n, Set.Ioo (F (lower i : ℝ)) (F (upper i : ℝ)) ⊆ Set.Icc (F p) (F q) := by
    intro i y ⟨hy1, hy2⟩
    exact ⟨le_trans (hmono ⟨le_rfl, hpq⟩ (lower i).prop (lower i).prop.1) hy1.le,
      le_trans hy2.le (hmono (upper i).prop ⟨hpq, le_rfl⟩ (upper i).prop.2)⟩
  calc ∑ i : Fin n, Metric.ediam (F '' Set.Icc (lower i : ℝ) (upper i : ℝ))
      ≤ ∑ i : Fin n, volume (Set.Ioo (F (lower i : ℝ)) (F (upper i : ℝ))) :=
        Finset.sum_le_sum fun i _ => he i
    _ = ∑' i : Fin n, volume (Set.Ioo (F (lower i : ℝ)) (F (upper i : ℝ))) :=
        (tsum_fintype _).symm
    _ = volume (⋃ i : Fin n, Set.Ioo (F (lower i : ℝ)) (F (upper i : ℝ))) :=
        (measure_iUnion hdisjF fun i => measurableSet_Ioo).symm
    _ ≤ volume (Set.Icc (F p) (F q)) :=
        measure_mono (Set.iUnion_subset hsub)
    _ = ENNReal.ofReal (F q - F p) := Real.volume_Icc
    _ ≤ (‖F q - F p‖₊ : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (by simp))

private lemma hasBoundedRestrictedVariationOn_of_antitoneOn {F : ℝ → ℝ} {p q : ℝ}
    (hpq : p ≤ q) (hanti : AntitoneOn F (Set.Icc p q)) :
    HasBoundedRestrictedVariationOn F (Set.Icc p q) := by
  have hmono : MonotoneOn (-F) (Set.Icc p q) := fun _ ha _ hb hab => neg_le_neg (hanti ha hb hab)
  obtain ⟨B, hB⟩ := hasBoundedRestrictedVariationOn_of_monotoneOn hpq hmono
  refine ⟨B, fun n lower upper hcond => ?_⟩
  have heq : ∀ i : Fin n,
      Metric.ediam (F '' Set.Icc (lower i : ℝ) (upper i : ℝ)) =
        Metric.ediam ((-F) '' Set.Icc (lower i : ℝ) (upper i : ℝ)) := by
    intro i
    have him : (-F) '' Set.Icc (lower i : ℝ) (upper i : ℝ) =
        Neg.neg '' (F '' Set.Icc (lower i : ℝ) (upper i : ℝ)) := by
      ext y
      simp only [Set.mem_image, Pi.neg_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨F x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [him, isometry_neg.ediam_image]
  simp_rw [heq]
  exact hB n lower upper hcond

lemma counterF_isVBGStarOn : IsVBGStarOn counterF (Set.Icc 0 1) := by
  let pieceOf : ℕ → Set ℝ
    | 0 => {0}
    | k + 1 =>
      let p := Nat.unpair k
      let n := p.1
      let j := p.2 / 2
      let side := p.2 % 2
      if hj : j < nSub n then
        if side = 0 then Set.Icc (uPt n j) (vPt n j)
        else Set.Icc (vPt n j) (wPt n j)
      else {0}
  refine ⟨pieceOf, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_Icc]
    constructor
    · rintro ⟨k, hk⟩
      rcases k with _ | k
      · rw [Set.mem_singleton_iff.mp hk]; norm_num
      · dsimp [pieceOf] at hk
        split_ifs at hk with hj hside
        · exact ⟨le_trans (aEnd_pos _).le (le_trans (aEnd_le_uPt _ _) hk.1),
            le_trans hk.2 (le_trans (vPt_lt_wPt _ _).le (le_trans (wPt_le_bEnd hj) (bEnd_le_one _)))⟩
        · exact ⟨le_trans (aEnd_pos _).le (le_trans (aEnd_le_uPt _ _) (le_trans (uPt_lt_vPt _ _).le hk.1)),
            le_trans hk.2 (le_trans (wPt_le_bEnd hj) (bEnd_le_one _))⟩
        · rw [Set.mem_singleton_iff.mp hk]; norm_num
    · rintro ⟨hx0, hx1⟩
      rcases eq_or_lt_of_le hx0 with rfl | hpos
      · exact ⟨0, Set.mem_singleton 0⟩
      · have h1x : ((1 : ℕ) : ℝ) ≤ 1 / x := by
          simpa using (one_le_div hpos).mpr hx1
        let m := Nat.floor (1 / x)
        have hm1 : 1 ≤ m := Nat.le_floor h1x
        let n := m - 1
        have hmn : m = n + 1 := (Nat.sub_add_cancel hm1).symm
        have ha : aEnd n ≤ x := by
          have hlt : 1 / x < (n + 2 : ℝ) := by
            have h := Nat.lt_floor_add_one (1 / x)
            have : ((m : ℕ) : ℝ) + 1 = (n + 2 : ℝ) := by exact_mod_cast congrArg (· + 1) hmn
            linarith
          dsimp [aEnd]
          exact ((one_div_lt hpos (by positivity)).mp hlt).le
        have hb : x ≤ bEnd n := by
          have hle : (n + 1 : ℝ) ≤ 1 / x := by
            have h := Nat.floor_le (by positivity : 0 ≤ 1 / x)
            have : ((m : ℕ) : ℝ) = (n + 1 : ℝ) := by exact_mod_cast hmn
            linarith
          dsimp [bEnd]
          exact (le_one_div (by positivity) hpos).mp hle
        have hposLen : 0 < bEnd n - aEnd n := sub_pos.mpr (aEnd_lt_bEnd n)
        have hN : 0 < (nSub n : ℝ) := nSub_pos n
        let t := ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n
        have ht0 : 0 ≤ t := mul_nonneg (div_nonneg (sub_nonneg.mpr ha) hposLen.le) hN.le
        let j := min (nSub n - 1) (Nat.floor t)
        have hj : j < nSub n := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (pow_pos (by norm_num) _) zero_lt_one)
        have hu : uPt n j ≤ x := by
          have hj_le : (j : ℝ) ≤ t := by
            by_cases hfl : Nat.floor t ≤ nSub n - 1
            · rw [show j = Nat.floor t from min_eq_right hfl]
              exact Nat.floor_le ht0
            · rw [show j = nSub n - 1 from min_eq_left (Nat.le_of_not_ge hfl)]
              exact le_trans (by exact_mod_cast Nat.le_of_not_ge hfl) (Nat.floor_le ht0)
          dsimp [uPt]
          have hmul : (j : ℝ) * (bEnd n - aEnd n) ≤ (x - aEnd n) * nSub n :=
            (le_div_iff₀ hposLen).mp (by simpa [t, div_mul_eq_mul_div] using hj_le)
          linarith [(div_le_iff₀ hN).mpr hmul]
        have hw : x ≤ wPt n j := by
          have htN : t ≤ nSub n := by
            have : (x - aEnd n) / (bEnd n - aEnd n) ≤ 1 := (div_le_one hposLen).mpr (by linarith)
            simpa [t] using mul_le_mul_of_nonneg_right this hN.le
          have h_le_j1 : t ≤ (j : ℝ) + 1 := by
            by_cases hfl : Nat.floor t ≤ nSub n - 1
            · rw [show j = Nat.floor t from min_eq_right hfl]
              exact (Nat.lt_floor_add_one t).le
            · rw [show j = nSub n - 1 from min_eq_left (Nat.le_of_not_ge hfl)]
              have heq : ((nSub n - 1 : ℕ) : ℝ) + 1 = nSub n := by
                exact_mod_cast Nat.sub_add_cancel (one_le_nSub n)
              linarith
          dsimp [wPt]
          have hmul : (x - aEnd n) * nSub n ≤ ((j : ℝ) + 1) * (bEnd n - aEnd n) :=
            (div_le_iff₀ hposLen).mp (by simpa [t, div_mul_eq_mul_div] using h_le_j1)
          linarith [(le_div_iff₀ hN).mpr hmul]
        by_cases hv : x ≤ vPt n j
        · refine ⟨Nat.pair n (2 * j + 0) + 1, ?_⟩
          dsimp only [pieceOf]
          rw [Nat.unpair_pair]
          dsimp only
          have hd : (2 * j + 0) / 2 = j := by omega
          have hm : (2 * j + 0) % 2 = 0 := by omega
          simp only [hd, hm, dif_pos hj, ↓reduceIte]
          exact ⟨hu, hv⟩
        · refine ⟨Nat.pair n (2 * j + 1) + 1, ?_⟩
          dsimp only [pieceOf]
          rw [Nat.unpair_pair]
          dsimp only
          have hd : (2 * j + 1) / 2 = j := by omega
          have hm : (2 * j + 1) % 2 = 1 := by omega
          simp only [hd, hm, dif_pos hj, if_neg (by norm_num : (1 : ℕ) ≠ 0)]
          exact ⟨le_of_not_ge hv, hw⟩
  · intro k
    rcases k with _ | k
    · exact hasBoundedRestrictedVariationOn_singleton counterF 0
    · dsimp [pieceOf]
      split_ifs with hj hside
      · refine hasBoundedRestrictedVariationOn_of_monotoneOn (uPt_lt_vPt _ _).le ?_
        intro x hx y hy hxy
        rw [counterF_eq_left (j := ⟨_, hj⟩) hx.1 hx.2, counterF_eq_left (j := ⟨_, hj⟩) hy.1 hy.2]
        refine mul_le_mul_of_nonneg_left (cantorFun_monotone ?_) (by dsimp [hAmp]; positivity)
        have hposLen : 0 < bEnd (Nat.unpair k).1 - aEnd (Nat.unpair k).1 :=
          sub_pos.mpr (aEnd_lt_bEnd _)
        have hN : 0 < (nSub (Nat.unpair k).1 : ℝ) := nSub_pos _
        gcongr
      · refine hasBoundedRestrictedVariationOn_of_antitoneOn (vPt_lt_wPt _ _).le ?_
        intro x hx y hy hxy
        rw [counterF_eq_right (j := ⟨_, hj⟩) hx.1 hx.2, counterF_eq_right (j := ⟨_, hj⟩) hy.1 hy.2]
        refine mul_le_mul_of_nonneg_left ?_ (by dsimp [hAmp]; positivity)
        have hposLen : 0 < bEnd (Nat.unpair k).1 - aEnd (Nat.unpair k).1 :=
          sub_pos.mpr (aEnd_lt_bEnd _)
        have hN : 0 < (nSub (Nat.unpair k).1 : ℝ) := nSub_pos _
        gcongr
      · exact hasBoundedRestrictedVariationOn_singleton counterF 0

end VBGStarSection

section DerivSection

noncomputable def counterDeriv (x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ 1 then
    let n := Nat.floor (1 / x) - 1
    let j := Nat.floor (((x - aEnd n) / (bEnd n - aEnd n)) * nSub n)
    if vPt n j < x then -2 / (bEnd n - aEnd n) else 0
  else 0

private lemma counterDeriv_zero : counterDeriv 0 = 0 := by
  simp [counterDeriv]

private lemma floor_recip_eq {n : ℕ} {x : ℝ} (ha : aEnd n < x) (hb : x < bEnd n) :
    Nat.floor (1 / x) - 1 = n := by
  have hxpos : 0 < x := lt_trans (aEnd_pos n) ha
  have hlow : (n + 1 : ℝ) < 1 / x := by
    dsimp [bEnd] at hb
    exact (lt_one_div hxpos (by positivity)).mp hb
  have hhi : 1 / x < (n + 2 : ℝ) := by
    dsimp [aEnd] at ha
    exact (one_div_lt (by positivity) hxpos).mp ha
  have hfl : Nat.floor (1 / x) = n + 1 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> push_cast <;> linarith
  omega

private lemma floor_coord_eq {n : ℕ} {j : Fin (nSub n)} {x : ℝ} (hu : uPt n j < x) (hw : x < wPt n j) :
    Nat.floor (((x - aEnd n) / (bEnd n - aEnd n)) * nSub n) = j := by
  have hpos : 0 < bEnd n - aEnd n := sub_pos.mpr (aEnd_lt_bEnd n)
  have hN : 0 < (nSub n : ℝ) := nSub_pos n
  have hlow : (j.val : ℝ) < ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n := by
    dsimp [uPt] at hu
    have h1 : (j.val : ℝ) * (bEnd n - aEnd n) < (x - aEnd n) * nSub n :=
      (div_lt_iff₀ hN).mp (by linarith)
    rw [div_mul_eq_mul_div, lt_div_iff₀ hpos]
    exact h1
  have hhi : ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n < (j.val : ℝ) + 1 := by
    dsimp [wPt] at hw
    have h1 : (x - aEnd n) * nSub n < ((j.val : ℝ) + 1) * (bEnd n - aEnd n) :=
      (lt_div_iff₀ hN).mp (by linarith)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    exact h1
  rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlow.le)]
  exact ⟨hlow.le, by exact_mod_cast hhi⟩

private lemma counterDeriv_eq_of_Ioo_right {n : ℕ} {j : Fin (nSub n)} {x : ℝ}
    (hv : vPt n j < x) (hw : x < wPt n j) :
    counterDeriv x = -2 / (bEnd n - aEnd n) := by
  have ha : aEnd n < x := lt_of_le_of_lt (aEnd_le_uPt n j) (lt_trans (uPt_lt_vPt n j) hv)
  have hb : x < bEnd n := lt_of_lt_of_le hw (wPt_le_bEnd j.isLt)
  have hx : 0 < x ∧ x ≤ 1 := ⟨lt_trans (aEnd_pos n) ha, (lt_of_lt_of_le hb (bEnd_le_one n)).le⟩
  dsimp [counterDeriv]
  rw [if_pos hx, floor_recip_eq ha hb, floor_coord_eq (lt_trans (uPt_lt_vPt n j) hv) hw, if_pos hv]

private lemma counterDeriv_eq_of_Ioo_left {n : ℕ} {j : Fin (nSub n)} {x : ℝ}
    (hu : uPt n j < x) (hv : x < vPt n j) :
    counterDeriv x = 0 := by
  have ha : aEnd n < x := lt_of_le_of_lt (aEnd_le_uPt n j) hu
  have hb : x < bEnd n := lt_of_lt_of_le (lt_trans hv (vPt_lt_wPt n j)) (wPt_le_bEnd j.isLt)
  have hx : 0 < x ∧ x ≤ 1 := ⟨lt_trans (aEnd_pos n) ha, (lt_of_lt_of_le hb (bEnd_le_one n)).le⟩
  dsimp [counterDeriv]
  rw [if_pos hx, floor_recip_eq ha hb, floor_coord_eq hu (lt_trans hv (vPt_lt_wPt n j)),
    if_neg (not_lt_of_gt hv)]

private lemma hasDerivAt_counterF_right {n : ℕ} {j : Fin (nSub n)} {x : ℝ}
    (hv : vPt n j < x) (hw : x < wPt n j) :
    HasDerivAt counterF (counterDeriv x) x := by
  rw [counterDeriv_eq_of_Ioo_right hv hw]
  have hev : counterF =ᶠ[nhds x]
      fun y => hAmp n * (2 - 2 * (((y - aEnd n) / (bEnd n - aEnd n)) * nSub n - j)) := by
    filter_upwards [Ioo_mem_nhds hv hw] with y ⟨hy1, hy2⟩
    exact counterF_eq_right hy1.le hy2.le
  have hlin : HasDerivAt
      (fun y : ℝ => hAmp n * (2 - 2 * (((y - aEnd n) / (bEnd n - aEnd n)) * nSub n - j)))
      (hAmp n * (-(2 * ((1 / (bEnd n - aEnd n)) * nSub n)))) x := by
    refine ((((((hasDerivAt_id x).sub_const (aEnd n)).div_const (bEnd n - aEnd n)).mul_const
      (nSub n : ℝ)).sub_const (j.val : ℝ)).const_mul 2).const_sub 2 |>.const_mul (hAmp n)
  have hsl : hAmp n * (-(2 * ((1 / (bEnd n - aEnd n)) * nSub n))) = -2 / (bEnd n - aEnd n) := by
    calc hAmp n * (-(2 * ((1 / (bEnd n - aEnd n)) * nSub n)))
        = -2 * ((nSub n : ℝ) * hAmp n) / (bEnd n - aEnd n) := by ring
      _ = -2 / (bEnd n - aEnd n) := by rw [nSub_mul_hAmp n, mul_one]
  rw [hsl] at hlin
  exact hlin.congr_of_eventuallyEq hev

private noncomputable def affMap (n j : ℕ) (y : ℝ) : ℝ :=
  2 * (((y - aEnd n) / (bEnd n - aEnd n)) * nSub n - j)

lemma ae_hasDerivAt_counterF_Icc :
    ∀ᵐ x ∂(volume.restrict (Set.Icc 0 1)), HasDerivWithinAt counterF (counterDeriv x) (Set.Icc 0 1) x := by
  let Z₀ : Set ℝ := { t | t ∈ Set.Icc 0 1 ∧ ¬ HasDerivAt cantorFun 0 t }
  have hZ₀_null : volume Z₀ = 0 := by
    have h := ae_hasDerivAt_cantorFun_Icc
    rw [ae_restrict_iff' measurableSet_Icc] at h
    simpa [Z₀, ae_iff, Set.mem_Icc, and_assoc] using h
  let pts : Set ℝ := {0} ∪ ⋃ (n : ℕ) (j : Fin (nSub n)), ({uPt n j, vPt n j, wPt n j} : Set ℝ)
  have hpts_count : pts.Countable := by
    refine (Set.countable_singleton 0).union ?_
    exact Set.countable_iUnion fun n => Set.countable_iUnion fun j =>
      ((Set.countable_singleton _).insert _).insert _
  let badPre : Set ℝ := ⋃ (n : ℕ) (j : Fin (nSub n)), affMap n j ⁻¹' Z₀
  have hbadPre_null : volume badPre = 0 := by
    refine measure_iUnion_null fun n => measure_iUnion_null fun j => ?_
    have hc_pos : 0 < 2 * (nSub n : ℝ) / (bEnd n - aEnd n) := by
      have := sub_pos.mpr (aEnd_lt_bEnd n)
      have := nSub_pos n
      positivity
    let c := 2 * (nSub n : ℝ) / (bEnd n - aEnd n)
    let d := -(2 * (aEnd n * nSub n / (bEnd n - aEnd n) + j))
    have haff : ∀ y, affMap n j y = c * y + d := by
      intro y; dsimp [affMap, c, d]; ring
    have heq : affMap n j ⁻¹' Z₀ = (fun y => c * y) ⁻¹' ((fun z => z + d) ⁻¹' Z₀) := by
      ext y; simp [haff]
    rw [heq, Real.volume_preimage_mul_left (ne_of_gt hc_pos)]
    have htr : volume ((fun z : ℝ => z + d) ⁻¹' Z₀) = volume Z₀ := by simp
    rw [htr, hZ₀_null, mul_zero]
  have hbad_null : volume (pts ∪ badPre) = 0 :=
    measure_union_null (hpts_count.measure_zero volume) hbadPre_null
  rw [ae_restrict_iff' measurableSet_Icc]
  have hbad_ae : ∀ᵐ x ∂volume, x ∉ pts ∪ badPre := by
    rw [ae_iff]
    simp only [not_not]
    exact hbad_null
  filter_upwards [hbad_ae] with x hx hxIcc
  have hx_not_pts : x ∉ pts := fun h => hx (Or.inl h)
  have hx_not_bad : x ∉ badPre := fun h => hx (Or.inr h)
  have hx0 : x ≠ 0 := fun h => hx_not_pts (Or.inl h)
  have hpos : 0 < x := lt_of_le_of_ne hxIcc.1 hx0.symm
  have h1x : ((1 : ℕ) : ℝ) ≤ 1 / x := by simpa using (one_le_div hpos).mpr hxIcc.2
  let m := Nat.floor (1 / x)
  have hm1 : 1 ≤ m := Nat.le_floor h1x
  let n := m - 1
  have hmn : m = n + 1 := (Nat.sub_add_cancel hm1).symm
  have ha : aEnd n ≤ x := by
    have hlt : 1 / x < (n + 2 : ℝ) := by
      have h := Nat.lt_floor_add_one (1 / x)
      have : ((m : ℕ) : ℝ) + 1 = (n + 2 : ℝ) := by exact_mod_cast congrArg (· + 1) hmn
      linarith
    dsimp [aEnd]
    exact ((one_div_lt hpos (by positivity)).mp hlt).le
  have hb : x ≤ bEnd n := by
    have hle : (n + 1 : ℝ) ≤ 1 / x := by
      have h := Nat.floor_le (by positivity : 0 ≤ 1 / x)
      have : ((m : ℕ) : ℝ) = (n + 1 : ℝ) := by exact_mod_cast hmn
      linarith
    dsimp [bEnd]
    exact (le_one_div (by positivity) hpos).mp hle
  have hposLen : 0 < bEnd n - aEnd n := sub_pos.mpr (aEnd_lt_bEnd n)
  have hN : 0 < (nSub n : ℝ) := nSub_pos n
  let t := ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n
  have ht0 : 0 ≤ t := mul_nonneg (div_nonneg (sub_nonneg.mpr ha) hposLen.le) hN.le
  let jv := min (nSub n - 1) (Nat.floor t)
  have hj : jv < nSub n := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (pow_pos (by norm_num) _) zero_lt_one)
  let j : Fin (nSub n) := ⟨jv, hj⟩
  have hu : uPt n j ≤ x := by
    have hj_le : (jv : ℝ) ≤ t := by
      by_cases hfl : Nat.floor t ≤ nSub n - 1
      · rw [show jv = Nat.floor t from min_eq_right hfl]; exact Nat.floor_le ht0
      · rw [show jv = nSub n - 1 from min_eq_left (Nat.le_of_not_ge hfl)]
        exact le_trans (by exact_mod_cast Nat.le_of_not_ge hfl) (Nat.floor_le ht0)
    dsimp [uPt]
    have hmul : (jv : ℝ) * (bEnd n - aEnd n) ≤ (x - aEnd n) * nSub n :=
      (le_div_iff₀ hposLen).mp (by simpa [t, div_mul_eq_mul_div] using hj_le)
    linarith [(div_le_iff₀ hN).mpr hmul]
  have hw : x ≤ wPt n j := by
    have htN : t ≤ nSub n := by
      have : (x - aEnd n) / (bEnd n - aEnd n) ≤ 1 := (div_le_one hposLen).mpr (by linarith)
      simpa [t] using mul_le_mul_of_nonneg_right this hN.le
    have h_le_j1 : t ≤ (jv : ℝ) + 1 := by
      by_cases hfl : Nat.floor t ≤ nSub n - 1
      · rw [show jv = Nat.floor t from min_eq_right hfl]; exact (Nat.lt_floor_add_one t).le
      · rw [show jv = nSub n - 1 from min_eq_left (Nat.le_of_not_ge hfl)]
        have heq : ((nSub n - 1 : ℕ) : ℝ) + 1 = nSub n := by
          exact_mod_cast Nat.sub_add_cancel (one_le_nSub n)
        linarith
    dsimp [wPt]
    have hmul : (x - aEnd n) * nSub n ≤ ((jv : ℝ) + 1) * (bEnd n - aEnd n) :=
      (div_le_iff₀ hposLen).mp (by simpa [t, div_mul_eq_mul_div] using h_le_j1)
    linarith [(le_div_iff₀ hN).mpr hmul]
  have hne_u : x ≠ uPt n j := fun h => hx_not_pts (Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨j, Or.inl h⟩⟩))
  have hne_v : x ≠ vPt n j := fun h => hx_not_pts (Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨j, Or.inr (Or.inl h)⟩⟩))
  have hne_w : x ≠ wPt n j := fun h => hx_not_pts (Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨j, Or.inr (Or.inr h)⟩⟩))
  have hu' : uPt n j < x := lt_of_le_of_ne hu hne_u.symm
  have hw' : x < wPt n j := lt_of_le_of_ne hw hne_w
  rcases lt_or_gt_of_ne hne_v with hv | hv
  · refine (HasDerivAt.hasDerivWithinAt ?_)
    rw [counterDeriv_eq_of_Ioo_left hu' hv]
    have hx_not_pre : x ∉ affMap n j ⁻¹' Z₀ :=
      fun h => hx_not_bad (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨j, h⟩⟩)
    have hL_Icc : affMap n j x ∈ Set.Icc 0 1 := by
      have h1 : (j.val : ℝ) ≤ ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n := coord_ge_of_uPt_le hu
      have h2 : ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n ≤ (j.val : ℝ) + 1 / 2 := coord_le_of_le_vPt hv.le
      dsimp [affMap]; constructor <;> linarith
    have hd_c : HasDerivAt cantorFun 0 (affMap n j x) := by
      by_contra hnot
      exact hx_not_pre ⟨hL_Icc, hnot⟩
    have haff_d : HasDerivAt (affMap n j) (2 * ((1 / (bEnd n - aEnd n)) * nSub n)) x := by
      unfold affMap
      exact (((((hasDerivAt_id x).sub_const (aEnd n)).div_const (bEnd n - aEnd n)).mul_const
        (nSub n : ℝ)).sub_const (j.val : ℝ)).const_mul 2
    have hcomp : HasDerivAt (fun y => hAmp n * cantorFun (affMap n j y)) 0 x := by
      simpa using (hd_c.comp x haff_d).const_mul (hAmp n)
    have hev : counterF =ᶠ[nhds x] fun y => hAmp n * cantorFun (affMap n j y) := by
      filter_upwards [Ioo_mem_nhds hu' hv] with y ⟨hy1, hy2⟩
      exact counterF_eq_left hy1.le hy2.le
    exact hcomp.congr_of_eventuallyEq hev
  · exact (hasDerivAt_counterF_right hv hw').hasDerivWithinAt

end DerivSection

section BoxIntegralDisproof

private noncomputable def primG (n : ℕ) (x : ℝ) : ℝ :=
  -(∑ j : Fin (nSub n),
    hAmp n * max 0 (min 1 (2 * (((x - aEnd n) / (bEnd n - aEnd n)) * nSub n - j) - 1)))

private lemma primG_continuous (n : ℕ) : Continuous (primG n) := by
  unfold primG
  refine Continuous.neg (continuous_finsetSum _ fun j _ => ?_)
  exact continuous_const.mul (continuous_const.max (continuous_const.min (by fun_prop)))

private lemma primG_aEnd (n : ℕ) : primG n (aEnd n) = 0 := by
  unfold primG
  have hsum : (∑ j : Fin (nSub n),
      hAmp n * max 0 (min 1 (2 * (((aEnd n - aEnd n) / (bEnd n - aEnd n)) * nSub n - j) - 1))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hle : 2 * (((aEnd n - aEnd n) / (bEnd n - aEnd n)) * nSub n - j) - 1 ≤ 0 := by
      simp only [sub_self, zero_div, zero_mul, zero_sub]
      linarith [Nat.cast_nonneg (α := ℝ) j.val]
    rw [min_eq_right (le_trans hle (by norm_num)), max_eq_left hle, mul_zero]
  rw [hsum, neg_zero]

private lemma primG_bEnd (n : ℕ) : primG n (bEnd n) = -1 := by
  unfold primG
  have hpos : bEnd n - aEnd n ≠ 0 := ne_of_gt (sub_pos.mpr (aEnd_lt_bEnd n))
  have hsum : (∑ j : Fin (nSub n),
      hAmp n * max 0 (min 1 (2 * (((bEnd n - aEnd n) / (bEnd n - aEnd n)) * nSub n - j) - 1))) = 1 := by
    have hterm : ∀ j : Fin (nSub n),
        hAmp n * max 0 (min 1 (2 * (((bEnd n - aEnd n) / (bEnd n - aEnd n)) * nSub n - j) - 1)) =
          hAmp n := by
      intro j
      rw [div_self hpos, one_mul]
      have hj : (j.val + 1 : ℝ) ≤ nSub n := by exact_mod_cast j.isLt
      have hge : 1 ≤ 2 * ((nSub n : ℝ) - j) - 1 := by linarith
      rw [min_eq_left hge, max_eq_right (by linarith), mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nSub_mul_hAmp]
  rw [hsum]

private noncomputable def diffMap (F₀ : ℝ → ℝ) (I₀ : WithTop (BoxIntegral.Box (Fin 1))) :
    BoxIntegral.BoxAdditiveMap (Fin 1) ℝ I₀ :=
  BoxIntegral.BoxAdditiveMap.ofMapSplitAdd
    (fun J => F₀ (J.upper 0) - F₀ (J.lower 0)) I₀
    (by
      intro I _ i x hx
      fin_cases i
      have hlo_lt : ∀ j : Fin 1, I.lower j < Function.update I.upper 0 x j := by
        intro j; fin_cases j; simpa using hx.1
      have hup_lt : ∀ j : Fin 1, Function.update I.lower 0 x j < I.upper j := by
        intro j; fin_cases j; simpa using hx.2
      rw [I.splitLower_def hx hlo_lt, I.splitUpper_def hx hup_lt]
      dsimp only [Option.elim']
      simp)

private lemma hasDerivAt_primG_of_Ioo_left {n : ℕ} {j : Fin (nSub n)} {x : ℝ}
    (hu : uPt n j < x) (hv : x < vPt n j) :
    HasDerivAt (primG n) (counterDeriv x) x := by
  rw [counterDeriv_eq_of_Ioo_left hu hv]
  let term : Fin (nSub n) → ℝ → ℝ := fun j' y =>
    hAmp n * max 0 (min 1 (2 * (((y - aEnd n) / (bEnd n - aEnd n)) * nSub n - j') - 1))
  have hsub : ∀ j' : Fin (nSub n), HasDerivAt (term j') 0 x := by
    intro j'
    rcases lt_trichotomy j'.val j.val with hlt | heq | hgt
    · have h1 : (j'.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      have hev : term j' =ᶠ[nhds x] fun _ => hAmp n := by
        filter_upwards [Ioo_mem_nhds hu hv] with y ⟨hy1, hy2⟩
        have hlo := coord_ge_of_uPt_le hy1.le
        have hge : 1 ≤ 2 * (((y - aEnd n) / (bEnd n - aEnd n)) * nSub n - j') - 1 := by linarith
        dsimp [term]
        rw [min_eq_left hge, max_eq_right (by linarith), mul_one]
      exact (hasDerivAt_const x (hAmp n)).congr_of_eventuallyEq hev
    · have hjeq : j' = j := Fin.ext heq
      subst hjeq
      have hev : term j' =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hu hv] with y ⟨hy1, hy2⟩
        have hhi := coord_le_of_le_vPt hy2.le
        have hle : 2 * (((y - aEnd n) / (bEnd n - aEnd n)) * nSub n - j') - 1 ≤ 0 := by linarith
        dsimp [term]
        rw [min_eq_right (le_trans hle (by norm_num)), max_eq_left hle, mul_zero]
      exact (hasDerivAt_const x 0).congr_of_eventuallyEq hev
    · have h1 : (j.val : ℝ) + 1 ≤ j'.val := by exact_mod_cast hgt
      have hev : term j' =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hu hv] with y ⟨hy1, hy2⟩
        have hhi := coord_le_of_le_vPt hy2.le
        have hle : 2 * (((y - aEnd n) / (bEnd n - aEnd n)) * nSub n - j') - 1 ≤ 0 := by linarith
        dsimp [term]
        rw [min_eq_right (le_trans hle (by norm_num)), max_eq_left hle, mul_zero]
      exact (hasDerivAt_const x 0).congr_of_eventuallyEq hev
  have hsum : HasDerivAt (∑ j' : Fin (nSub n), term j') 0 x := by
    simpa using HasDerivAt.sum fun j' (_ : j' ∈ Finset.univ) => hsub j'
  have hneg : HasDerivAt (-(∑ j' : Fin (nSub n), term j')) (-0) x := hsum.neg
  rw [neg_zero] at hneg
  refine hneg.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp [primG, term]

private lemma hasDerivAt_primG_of_Ioo_right {n : ℕ} {j : Fin (nSub n)} {x : ℝ}
    (hv : vPt n j < x) (hw : x < wPt n j) :
    HasDerivAt (primG n) (counterDeriv x) x := by
  rw [counterDeriv_eq_of_Ioo_right hv hw]
  let term : Fin (nSub n) → ℝ → ℝ := fun j' y =>
    hAmp n * max 0 (min 1 (2 * (((y - aEnd n) / (bEnd n - aEnd n)) * nSub n - j') - 1))
  have hterm : ∀ j' : Fin (nSub n),
      HasDerivAt (term j') (if j' = j then 2 / (bEnd n - aEnd n) else 0) x := by
    intro j'
    rcases lt_trichotomy j'.val j.val with hlt | heq | hgt
    · rw [if_neg (Fin.val_ne_iff.mp (ne_of_lt hlt))]
      have h1 : (j'.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      have hev : term j' =ᶠ[nhds x] fun _ => hAmp n := by
        filter_upwards [Ioo_mem_nhds hv hw] with y ⟨hy1, hy2⟩
        have hlo := coord_ge_of_vPt_le hy1.le
        have hge : 1 ≤ 2 * (((y - aEnd n) / (bEnd n - aEnd n)) * nSub n - j') - 1 := by linarith
        dsimp [term]
        rw [min_eq_left hge, max_eq_right (by linarith), mul_one]
      exact (hasDerivAt_const x (hAmp n)).congr_of_eventuallyEq hev
    · have hjeq : j' = j := Fin.ext heq
      rw [if_pos hjeq]
      subst hjeq
      have hev : term j' =ᶠ[nhds x] fun y =>
          hAmp n * (2 * (((y - aEnd n) / (bEnd n - aEnd n)) * nSub n - j') - 1) := by
        filter_upwards [Ioo_mem_nhds hv hw] with y ⟨hy1, hy2⟩
        have hlo := coord_ge_of_vPt_le hy1.le
        have hhi := coord_le_of_le_wPt hy2.le
        dsimp [term]
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have hlin : HasDerivAt
          (fun y : ℝ => hAmp n * (2 * (((y - aEnd n) / (bEnd n - aEnd n)) * nSub n - j') - 1))
          (hAmp n * (2 * ((1 / (bEnd n - aEnd n)) * nSub n))) x := by
        refine ((((((hasDerivAt_id x).sub_const (aEnd n)).div_const (bEnd n - aEnd n)).mul_const
          (nSub n : ℝ)).sub_const (j'.val : ℝ)).const_mul 2 |>.sub_const 1).const_mul (hAmp n)
      have hsl : hAmp n * (2 * ((1 / (bEnd n - aEnd n)) * nSub n)) = 2 / (bEnd n - aEnd n) := by
        calc hAmp n * (2 * ((1 / (bEnd n - aEnd n)) * nSub n))
            = 2 * ((nSub n : ℝ) * hAmp n) / (bEnd n - aEnd n) := by ring
          _ = 2 / (bEnd n - aEnd n) := by rw [nSub_mul_hAmp n, mul_one]
      rw [hsl] at hlin
      exact hlin.congr_of_eventuallyEq hev
    · rw [if_neg (Fin.val_ne_iff.mp (ne_of_gt hgt))]
      have h1 : (j.val : ℝ) + 1 ≤ j'.val := by exact_mod_cast hgt
      have hev : term j' =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hv hw] with y ⟨hy1, hy2⟩
        have hhi := coord_le_of_le_wPt hy2.le
        have hle : 2 * (((y - aEnd n) / (bEnd n - aEnd n)) * nSub n - j') - 1 ≤ 0 := by linarith
        dsimp [term]
        rw [min_eq_right (le_trans hle (by norm_num)), max_eq_left hle, mul_zero]
      exact (hasDerivAt_const x 0).congr_of_eventuallyEq hev
  have hsum : HasDerivAt (∑ j' : Fin (nSub n), term j') (2 / (bEnd n - aEnd n)) x := by
    simpa [Finset.sum_ite_eq'] using HasDerivAt.sum fun j' (_ : j' ∈ Finset.univ) => hterm j'
  have hneg : HasDerivAt (-(∑ j' : Fin (nSub n), term j')) (-2 / (bEnd n - aEnd n)) x := by
    simpa [neg_div] using hsum.neg
  refine hneg.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp [primG, term]

private lemma memBaseSet_single_zero {I₀ J : BoxIntegral.Box (Fin 1)} (hJ : J ≤ I₀)
    (h0J : (0 : Fin 1 → ℝ) ∈ BoxIntegral.Box.Icc J)
    (h0I₀ : (0 : Fin 1 → ℝ) ∈ BoxIntegral.Box.Icc I₀)
    (r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ))
    (hr : BoxIntegral.Box.Icc J ⊆ Metric.closedBall 0 (r 0)) :
    BoxIntegral.IntegrationParams.Henstock.MemBaseSet I₀ 0 r
      (BoxIntegral.TaggedPrepartition.single I₀ J hJ 0 h0I₀) :=
  { isSubordinate := (BoxIntegral.TaggedPrepartition.isSubordinate_single hJ h0I₀).mpr hr
    isHenstock := fun _ _ hK => by
      rw [BoxIntegral.TaggedPrepartition.mem_single] at hK
      subst hK
      simpa using h0J
    distortion_le := fun h => absurd h (by decide)
    exists_compl := fun h => absurd h (by decide) }

private lemma hasDerivAt_primG_outside (n : ℕ) {x : ℝ}
    (ha : aEnd n < x) (hb : x < bEnd n)
    (hx_not : x ∉ (⋃ j : Fin (nSub n), ({uPt n j, vPt n j, wPt n j} : Set ℝ))) :
    HasDerivAt (primG n) (counterDeriv x) x := by
  have hposLen : 0 < bEnd n - aEnd n := sub_pos.mpr (aEnd_lt_bEnd n)
  have hN : 0 < (nSub n : ℝ) := nSub_pos n
  let t := ((x - aEnd n) / (bEnd n - aEnd n)) * nSub n
  have ht0 : 0 ≤ t := mul_nonneg (div_nonneg (sub_nonneg.mpr ha.le) hposLen.le) hN.le
  let jv := min (nSub n - 1) (Nat.floor t)
  have hj : jv < nSub n := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (pow_pos (by norm_num) _) zero_lt_one)
  let j : Fin (nSub n) := ⟨jv, hj⟩
  have hu : uPt n j ≤ x := by
    have hj_le : (jv : ℝ) ≤ t := by
      by_cases hfl : Nat.floor t ≤ nSub n - 1
      · rw [show jv = Nat.floor t from min_eq_right hfl]; exact Nat.floor_le ht0
      · rw [show jv = nSub n - 1 from min_eq_left (Nat.le_of_not_ge hfl)]
        exact le_trans (by exact_mod_cast Nat.le_of_not_ge hfl) (Nat.floor_le ht0)
    dsimp [uPt]
    have hmul : (jv : ℝ) * (bEnd n - aEnd n) ≤ (x - aEnd n) * nSub n :=
      (le_div_iff₀ hposLen).mp (by simpa [t, div_mul_eq_mul_div] using hj_le)
    linarith [(div_le_iff₀ hN).mpr hmul]
  have hw : x ≤ wPt n j := by
    have htN : t ≤ nSub n := by
      have : (x - aEnd n) / (bEnd n - aEnd n) ≤ 1 := (div_le_one hposLen).mpr (by linarith)
      simpa [t] using mul_le_mul_of_nonneg_right this hN.le
    have h_le_j1 : t ≤ (jv : ℝ) + 1 := by
      by_cases hfl : Nat.floor t ≤ nSub n - 1
      · rw [show jv = Nat.floor t from min_eq_right hfl]; exact (Nat.lt_floor_add_one t).le
      · rw [show jv = nSub n - 1 from min_eq_left (Nat.le_of_not_ge hfl)]
        have heq : ((nSub n - 1 : ℕ) : ℝ) + 1 = nSub n := by
          exact_mod_cast Nat.sub_add_cancel (one_le_nSub n)
        linarith
    dsimp [wPt]
    have hmul : (x - aEnd n) * nSub n ≤ ((jv : ℝ) + 1) * (bEnd n - aEnd n) :=
      (div_le_iff₀ hposLen).mp (by simpa [t, div_mul_eq_mul_div] using h_le_j1)
    linarith [(le_div_iff₀ hN).mpr hmul]
  have hne_u : x ≠ uPt n j := fun h => hx_not (Set.mem_iUnion.mpr ⟨j, Or.inl h⟩)
  have hne_v : x ≠ vPt n j := fun h => hx_not (Set.mem_iUnion.mpr ⟨j, Or.inr (Or.inl h)⟩)
  have hne_w : x ≠ wPt n j := fun h => hx_not (Set.mem_iUnion.mpr ⟨j, Or.inr (Or.inr h)⟩)
  have hu' : uPt n j < x := lt_of_le_of_ne hu hne_u.symm
  have hw' : x < wPt n j := lt_of_le_of_ne hw hne_w
  rcases lt_or_gt_of_ne hne_v with hv | hv
  · exact hasDerivAt_primG_of_Ioo_left hu' hv
  · exact hasDerivAt_primG_of_Ioo_right hv hw'

lemma not_denjoyPerronIntegrableOn_counterDeriv :
    ¬ DenjoyPerronIntegrableOn counterDeriv 0 1 := by
  rintro (h01 | ⟨h01, hInt⟩)
  · norm_num at h01
  · let B0 : BoxIntegral.Box (Fin 1) := ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩
    change BoxIntegral.Integrable B0 BoxIntegral.IntegrationParams.Henstock
      (fun x => counterDeriv (x 0)) BoxIntegral.BoxAdditiveMap.volume at hInt
    let r := hInt.convergenceR (1 / 4) 0
    have hr0 : 0 < (r 0 : ℝ) := (r 0).prop
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr0
    have hbn_lt_r : bEnd n < (r 0 : ℝ) := by
      simpa [bEnd] using hn
    let K₁ : BoxIntegral.Box (Fin 1) :=
      ⟨fun _ => 0, fun _ => aEnd n, fun _ => aEnd_pos n⟩
    let K₂ : BoxIntegral.Box (Fin 1) :=
      ⟨fun _ => aEnd n, fun _ => bEnd n, fun _ => aEnd_lt_bEnd n⟩
    let Jtail : BoxIntegral.Box (Fin 1) :=
      ⟨fun _ => 0, fun _ => bEnd n, fun _ => lt_trans (aEnd_pos n) (aEnd_lt_bEnd n)⟩
    have hK1 : K₁ ≤ B0 := by
      rw [BoxIntegral.Box.le_def]
      intro y hy i; fin_cases i
      have hi := hy 0
      exact ⟨hi.1, le_trans hi.2 (lt_of_lt_of_le (aEnd_lt_bEnd n) (bEnd_le_one n)).le⟩
    have hK2 : K₂ ≤ B0 := by
      rw [BoxIntegral.Box.le_def]
      intro y hy i; fin_cases i
      have hi := hy 0
      exact ⟨lt_trans (aEnd_pos n) hi.1, le_trans hi.2 (bEnd_le_one n)⟩
    have hJtail : Jtail ≤ B0 := by
      rw [BoxIntegral.Box.le_def]
      intro y hy i; fin_cases i
      have hi := hy 0
      exact ⟨hi.1, le_trans hi.2 (bEnd_le_one n)⟩
    have h0B0 : (0 : Fin 1 → ℝ) ∈ BoxIntegral.Box.Icc B0 := by
      rw [BoxIntegral.Box.Icc_eq_pi, Set.mem_univ_pi]
      intro i; fin_cases i; exact ⟨le_rfl, zero_le_one⟩
    have h0K1 : (0 : Fin 1 → ℝ) ∈ BoxIntegral.Box.Icc K₁ := by
      rw [BoxIntegral.Box.Icc_eq_pi, Set.mem_univ_pi]
      intro i; fin_cases i; exact ⟨le_rfl, (aEnd_pos n).le⟩
    have h0J : (0 : Fin 1 → ℝ) ∈ BoxIntegral.Box.Icc Jtail := by
      rw [BoxIntegral.Box.Icc_eq_pi, Set.mem_univ_pi]
      intro i; fin_cases i; exact ⟨le_rfl, (lt_trans (aEnd_pos n) (aEnd_lt_bEnd n)).le⟩
    have hsubK1 : BoxIntegral.Box.Icc K₁ ⊆ Metric.closedBall 0 (r 0) := by
      intro y hy
      rw [BoxIntegral.Box.Icc_eq_pi, Set.mem_univ_pi] at hy
      rw [Metric.mem_closedBall, dist_pi_le_iff (r 0).prop.le]
      intro i; fin_cases i
      change dist (y 0) 0 ≤ ↑(r 0)
      have hy0 := hy 0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy0.1]
      exact le_trans hy0.2 (lt_trans (aEnd_lt_bEnd n) hbn_lt_r).le
    have hsubJ : BoxIntegral.Box.Icc Jtail ⊆ Metric.closedBall 0 (r 0) := by
      intro y hy
      rw [BoxIntegral.Box.Icc_eq_pi, Set.mem_univ_pi] at hy
      rw [Metric.mem_closedBall, dist_pi_le_iff (r 0).prop.le]
      intro i; fin_cases i
      change dist (y 0) 0 ≤ ↑(r 0)
      have hy0 := hy 0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy0.1]
      exact le_trans hy0.2 hbn_lt_r.le
    let π₁ := BoxIntegral.TaggedPrepartition.single B0 K₁ hK1 0 h0B0
    let π_tail := BoxIntegral.TaggedPrepartition.single B0 Jtail hJtail 0 h0B0
    have hm1 := memBaseSet_single_zero hK1 h0K1 h0B0 r hsubK1
    have hmt := memBaseSet_single_zero hJtail h0J h0B0 r hsubJ
    have hsum_single : ∀ (J : BoxIntegral.Box (Fin 1)) (hJ : J ≤ B0),
        BoxIntegral.integralSum (fun x => counterDeriv (x 0)) BoxIntegral.BoxAdditiveMap.volume
          (BoxIntegral.TaggedPrepartition.single B0 J hJ 0 h0B0) = 0 := by
      intro J hJ
      unfold BoxIntegral.integralSum
      simp [BoxIntegral.TaggedPrepartition.single, counterDeriv_zero]
    have hdist1 : dist (0 : ℝ) (BoxIntegral.integral K₁ BoxIntegral.IntegrationParams.Henstock
        (fun x => counterDeriv (x 0)) BoxIntegral.BoxAdditiveMap.volume) ≤ 1 / 4 := by
      have hd := hInt.dist_integralSum_sum_integral_le_of_memBaseSet_of_iUnion_eq
        (π := π₁) (π₀ := BoxIntegral.Prepartition.single B0 K₁ hK1)
        (by norm_num) hm1 (by simp [π₁])
      simpa [π₁, hsum_single K₁ hK1] using hd
    have hdisj : Disjoint (BoxIntegral.Prepartition.single B0 K₁ hK1).iUnion
        (BoxIntegral.Prepartition.single B0 K₂ hK2).iUnion := by
      rw [BoxIntegral.Prepartition.iUnion_single, BoxIntegral.Prepartition.iUnion_single,
        Set.disjoint_left]
      intro x hx1 hx2
      have h1 := (hx1 0).2
      have h2 := (hx2 0).1
      linarith
    let π₀ := (BoxIntegral.Prepartition.single B0 K₁ hK1).disjUnion
      (BoxIntegral.Prepartition.single B0 K₂ hK2) hdisj
    have hiU : π_tail.iUnion = π₀.iUnion := by
      rw [BoxIntegral.TaggedPrepartition.iUnion_single]
      dsimp [π₀]
      rw [BoxIntegral.Prepartition.iUnion_disjUnion,
        BoxIntegral.Prepartition.iUnion_single, BoxIntegral.Prepartition.iUnion_single]
      ext x
      simp only [Set.mem_union, BoxIntegral.Box.mem_coe]
      constructor
      · intro hJ
        have hx0 := (hJ 0).1
        have hxb := (hJ 0).2
        by_cases hxa : x 0 ≤ aEnd n
        · exact Or.inl fun i => by fin_cases i; exact ⟨hx0, hxa⟩
        · exact Or.inr fun i => by fin_cases i; exact ⟨lt_of_not_ge hxa, hxb⟩
      · rintro (hK₁ | hK₂) i
        · fin_cases i; exact ⟨(hK₁ 0).1, le_trans (hK₁ 0).2 (aEnd_lt_bEnd n).le⟩
        · fin_cases i; exact ⟨lt_trans (aEnd_pos n) (hK₂ 0).1, (hK₂ 0).2⟩
    have hdist_tail := hInt.dist_integralSum_sum_integral_le_of_memBaseSet_of_iUnion_eq
      (π := π_tail) (π₀ := π₀) (by norm_num) hmt hiU
    have hneK : K₁ ≠ K₂ := by
      intro heq
      have hu : K₁.upper 0 = K₂.upper 0 := congrArg (fun K => K.upper 0) heq
      exact (aEnd_lt_bEnd n).ne hu
    have hsum_boxes : (∑ J ∈ π₀.boxes, BoxIntegral.integral J BoxIntegral.IntegrationParams.Henstock
        (fun x => counterDeriv (x 0)) BoxIntegral.BoxAdditiveMap.volume) =
        BoxIntegral.integral K₁ BoxIntegral.IntegrationParams.Henstock
          (fun x => counterDeriv (x 0)) BoxIntegral.BoxAdditiveMap.volume +
        BoxIntegral.integral K₂ BoxIntegral.IntegrationParams.Henstock
          (fun x => counterDeriv (x 0)) BoxIntegral.BoxAdditiveMap.volume := by
      classical
      dsimp [π₀]
      rw [BoxIntegral.Prepartition.disjUnion_boxes]
      have h1 : (BoxIntegral.Prepartition.single B0 K₁ hK1).boxes = {K₁} := rfl
      have h2 : (BoxIntegral.Prepartition.single B0 K₂ hK2).boxes = {K₂} := rfl
      rw [h1, h2, Finset.singleton_union, Finset.sum_insert (Finset.notMem_singleton.mpr hneK),
        Finset.sum_singleton]
    rw [hsum_single Jtail hJtail, hsum_boxes] at hdist_tail
    have hI2_le : |BoxIntegral.integral K₂ BoxIntegral.IntegrationParams.Henstock
        (fun x => counterDeriv (x 0)) BoxIntegral.BoxAdditiveMap.volume| ≤ 1 / 2 := by
      rw [Real.dist_eq, zero_sub, abs_neg] at hdist1 hdist_tail
      have htri : |BoxIntegral.integral K₂ BoxIntegral.IntegrationParams.Henstock
            (fun x => counterDeriv (x 0)) BoxIntegral.BoxAdditiveMap.volume| ≤
          |BoxIntegral.integral K₁ BoxIntegral.IntegrationParams.Henstock
            (fun x => counterDeriv (x 0)) BoxIntegral.BoxAdditiveMap.volume +
           BoxIntegral.integral K₂ BoxIntegral.IntegrationParams.Henstock
            (fun x => counterDeriv (x 0)) BoxIntegral.BoxAdditiveMap.volume| +
          |BoxIntegral.integral K₁ BoxIntegral.IntegrationParams.Henstock
            (fun x => counterDeriv (x 0)) BoxIntegral.BoxAdditiveMap.volume| := by
        simpa [add_sub_cancel_left] using abs_sub
          (BoxIntegral.integral K₁ BoxIntegral.IntegrationParams.Henstock
            (fun x => counterDeriv (x 0)) BoxIntegral.BoxAdditiveMap.volume +
           BoxIntegral.integral K₂ BoxIntegral.IntegrationParams.Henstock
            (fun x => counterDeriv (x 0)) BoxIntegral.BoxAdditiveMap.volume)
          (BoxIntegral.integral K₁ BoxIntegral.IntegrationParams.Henstock
            (fun x => counterDeriv (x 0)) BoxIntegral.BoxAdditiveMap.volume)
      linarith
    let S_pts : Set ℝ := {aEnd n, bEnd n} ∪ ⋃ j : Fin (nSub n), ({uPt n j, vPt n j, wPt n j} : Set ℝ)
    let S : Set (Fin 1 → ℝ) := (fun p : ℝ => (fun _ : Fin 1 => p)) '' S_pts
    have hS_count : S.Countable := by
      refine Set.Countable.image ?_ _
      refine ((Set.countable_singleton _).insert _).union ?_
      exact Set.countable_iUnion fun j => ((Set.countable_singleton _).insert _).insert _
    let B := diffMap id (↑K₂)
    let g := diffMap (primG n) (↑K₂)
    have hB_nonneg : ∀ J : BoxIntegral.Box (Fin 1), 0 ≤ B J := by
      intro J; exact sub_nonneg.mpr (J.lower_lt_upper 0).le
    have hHasInt : BoxIntegral.HasIntegral K₂ BoxIntegral.IntegrationParams.Henstock
        (fun x => counterDeriv (x 0)) BoxIntegral.BoxAdditiveMap.volume (g K₂) := by
      refine BoxIntegral.HasIntegral.of_le_Henstock_of_forall_isLittleO le_rfl B hB_nonneg g S hS_count
        ?_ ?_
      · intro c x ⟨hxK, hxS⟩ ε hε
        have hcont := Metric.continuousAt_iff.mp ((primG_continuous n).continuousAt (x := x 0)) (ε / 4) (by linarith)
        obtain ⟨δ₁, hδ1_pos, hδ1⟩ := hcont
        let M : ℝ := |counterDeriv (x 0)| + 1
        have hM_pos : 0 < M := by positivity
        let δ := min (δ₁ / 2) (ε / (4 * M))
        refine ⟨δ, lt_min (by positivity) (by positivity), fun J hJ hJsub hxJ _ => ?_⟩
        have hlo_ball : dist (J.lower 0) (x 0) < δ₁ := by
          have hmem := hJsub J.lower_mem_Icc
          rw [Metric.mem_closedBall, dist_pi_le_iff (lt_min (by positivity) (by positivity)).le] at hmem
          have h1 := hmem 0
          have h2 : δ ≤ δ₁ / 2 := min_le_left _ _
          linarith
        have hhi_ball : dist (J.upper 0) (x 0) < δ₁ := by
          have hmem := hJsub J.upper_mem_Icc
          rw [Metric.mem_closedBall, dist_pi_le_iff (lt_min (by positivity) (by positivity)).le] at hmem
          have h1 := hmem 0
          have h2 : δ ≤ δ₁ / 2 := min_le_left _ _
          linarith
        have hg_bound : |g J| ≤ ε / 2 := by
          have d1 := hδ1 hlo_ball
          have d2 := hδ1 hhi_ball
          rw [Real.dist_eq] at d1 d2
          change |primG n (J.upper 0) - primG n (J.lower 0)| ≤ ε / 2
          calc |primG n (J.upper 0) - primG n (J.lower 0)|
              = |(primG n (J.upper 0) - primG n (x 0)) - (primG n (J.lower 0) - primG n (x 0))| := by
                  ring_nf
            _ ≤ |primG n (J.upper 0) - primG n (x 0)| + |primG n (J.lower 0) - primG n (x 0)| :=
                  abs_sub _ _
            _ ≤ ε / 4 + ε / 4 := by linarith
            _ = ε / 2 := by ring
        have hlen_bound : J.upper 0 - J.lower 0 ≤ 2 * δ := by
          have hmem_lo := hJsub J.lower_mem_Icc
          have hmem_hi := hJsub J.upper_mem_Icc
          rw [Metric.mem_closedBall, dist_pi_le_iff (lt_min (by positivity) (by positivity)).le] at hmem_lo hmem_hi
          have dlo := hmem_lo 0
          have dhi := hmem_hi 0
          rw [Real.dist_eq, abs_le] at dlo dhi
          linarith
        have hvol_bound : |(BoxIntegral.BoxAdditiveMap.volume J) (counterDeriv (x 0))| ≤ ε / 2 := by
          rw [BoxIntegral.BoxAdditiveMap.volume_apply, Fin.prod_univ_one, smul_eq_mul, abs_mul,
            abs_of_nonneg (sub_nonneg.mpr (J.lower_lt_upper 0).le)]
          have hd2 : δ ≤ ε / (4 * M) := min_le_right _ _
          calc (J.upper 0 - J.lower 0) * |counterDeriv (x 0)|
              ≤ (2 * δ) * M := mul_le_mul hlen_bound (by linarith [abs_nonneg (counterDeriv (x 0))])
                  (abs_nonneg _) (by positivity)
            _ ≤ (2 * (ε / (4 * M))) * M := by gcongr
            _ = ε / 2 := by field_simp; norm_num
        rw [Real.dist_eq]
        calc |(BoxIntegral.BoxAdditiveMap.volume J) (counterDeriv (x 0)) - g J|
            ≤ |(BoxIntegral.BoxAdditiveMap.volume J) (counterDeriv (x 0))| + |g J| := abs_sub _ _
          _ ≤ ε / 2 + ε / 2 := add_le_add hvol_bound hg_bound
          _ = ε := by ring
      · intro c x ⟨hxK, hxS⟩ ε hε
        have hx0_ne_a : x 0 ≠ aEnd n := fun h => hxS ⟨x 0, Or.inl (Or.inl h), by ext i; fin_cases i; rfl⟩
        have hx0_ne_b : x 0 ≠ bEnd n := fun h => hxS ⟨x 0, Or.inl (Or.inr h), by ext i; fin_cases i; rfl⟩
        have hx0_not_u : x 0 ∉ (⋃ j : Fin (nSub n), ({uPt n j, vPt n j, wPt n j} : Set ℝ)) :=
          fun h => hxS ⟨x 0, Or.inr h, by ext i; fin_cases i; rfl⟩
        rw [BoxIntegral.Box.Icc_eq_pi, Set.mem_univ_pi] at hxK
        have hxK0 := hxK 0
        have ha_lt : aEnd n < x 0 := lt_of_le_of_ne hxK0.1 hx0_ne_a.symm
        have hb_lt : x 0 < bEnd n := lt_of_le_of_ne hxK0.2 hx0_ne_b
        have hd := hasDerivAt_primG_outside n ha_lt hb_lt hx0_not_u
        have heps := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd) ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := heps
        refine ⟨δ / 2, by positivity, fun J hJ hJsub hxJ _ => ?_⟩
        rw [BoxIntegral.Box.Icc_eq_pi, Set.mem_univ_pi] at hxJ
        have hlo_le : J.lower 0 ≤ x 0 := (hxJ 0).1
        have hx_le_hi : x 0 ≤ J.upper 0 := (hxJ 0).2
        have hmem_lo := hJsub J.lower_mem_Icc
        have hmem_hi := hJsub J.upper_mem_Icc
        rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity : 0 ≤ δ / 2)] at hmem_lo hmem_hi
        have hdist_lo : dist (J.lower 0) (x 0) < δ := lt_of_le_of_lt (hmem_lo 0) (by linarith)
        have hdist_hi : dist (J.upper 0) (x 0) < δ := lt_of_le_of_lt (hmem_hi 0) (by linarith)
        have herr_lo : |primG n (J.lower 0) - primG n (x 0) - counterDeriv (x 0) * (J.lower 0 - x 0)| ≤
            ε * (x 0 - J.lower 0) := by
          rcases eq_or_lt_of_le hlo_le with h_eq | h_lt
          · simp [h_eq]
          · have h1 := hδ (ne_of_lt h_lt) hdist_lo
            rw [Real.dist_eq, slope_def_field, div_sub', abs_div,
              abs_of_neg (sub_neg.mpr h_lt),
              show -(J.lower 0 - x 0) = x 0 - J.lower 0 by ring,
              div_lt_iff₀ (sub_pos.mpr h_lt)] at h1
            · simpa [mul_comm (counterDeriv (x 0))] using h1.le
            · exact sub_ne_zero.mpr (ne_of_lt h_lt)
        have herr_hi : |primG n (J.upper 0) - primG n (x 0) - counterDeriv (x 0) * (J.upper 0 - x 0)| ≤
            ε * (J.upper 0 - x 0) := by
          rcases eq_or_lt_of_le hx_le_hi with h_eq | h_lt
          · simp [h_eq]
          · have h1 := hδ (ne_of_gt h_lt) hdist_hi
            rw [Real.dist_eq, slope_def_field, div_sub', abs_div,
              abs_of_pos (sub_pos.mpr h_lt), div_lt_iff₀ (sub_pos.mpr h_lt)] at h1
            · simpa [mul_comm (counterDeriv (x 0))] using h1.le
            · exact sub_ne_zero.mpr (ne_of_gt h_lt)
        rw [Real.dist_eq, BoxIntegral.BoxAdditiveMap.volume_apply, Fin.prod_univ_one, smul_eq_mul]
        change |(J.upper 0 - J.lower 0) * counterDeriv (x 0) - (primG n (J.upper 0) - primG n (J.lower 0))| ≤
          ε * (J.upper 0 - J.lower 0)
        calc |(J.upper 0 - J.lower 0) * counterDeriv (x 0) - (primG n (J.upper 0) - primG n (J.lower 0))|
            = |(primG n (J.upper 0) - primG n (x 0) - counterDeriv (x 0) * (J.upper 0 - x 0)) -
               (primG n (J.lower 0) - primG n (x 0) - counterDeriv (x 0) * (J.lower 0 - x 0))| := by
                rw [abs_sub_comm]; congr 1; ring
          _ ≤ |primG n (J.upper 0) - primG n (x 0) - counterDeriv (x 0) * (J.upper 0 - x 0)| +
              |primG n (J.lower 0) - primG n (x 0) - counterDeriv (x 0) * (J.lower 0 - x 0)| :=
                abs_sub _ _
          _ ≤ ε * (J.upper 0 - x 0) + ε * (x 0 - J.lower 0) := add_le_add herr_hi herr_lo
          _ = ε * (J.upper 0 - J.lower 0) := by ring
    have hg_eq : g K₂ = -1 := by
      change primG n (bEnd n) - primG n (aEnd n) = -1
      rw [primG_bEnd, primG_aEnd, sub_zero]
    rw [hHasInt.integral_eq, hg_eq] at hI2_le
    norm_num at hI2_le

end BoxIntegralDisproof

end OMA.P_mo_396282

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_396282.main) := by
  intro hmain
  have hdp := hmain 0 1 zero_le_one OMA.P_mo_396282.counterDeriv
    ⟨OMA.P_mo_396282.counterF, OMA.P_mo_396282.counterF_continuous.continuousOn,
      OMA.P_mo_396282.counterF_isVBGStarOn, OMA.P_mo_396282.ae_hasDerivAt_counterF_Icc⟩
  exact OMA.P_mo_396282.not_denjoyPerronIntegrableOn_counterDeriv hdp
