import OMAStatements.S_mo_421597
import Mathlib

/-!
# Proof of Maximal function in Orlicz space (MO-421597)

Credit: @Andyi955

We prove that for every `n ≥ 1`, `t ≥ 0`, and `f ∈ L^1_loc(ℝ^n)`, if the centered
Hardy-Littlewood maximal function satisfies `Mf ∈ (L^1 log^t L)_loc(ℝ^n)`, then
`f ∈ (L^1 log^{1 + t} L)_loc(ℝ^n)`.
-/

namespace OMA.P_mo_421597

open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
open OMA.S_mo_421597

/-! ### Section 1: Properties of `xLogPow` and `hardyLittlewoodMaximal` -/

private lemma xLogPow_mono {s : ℝ} (hs : 0 ≤ s) : Monotone (xLogPow s) := by
  intro a b hab
  unfold xLogPow
  by_cases hb : b = ⊤
  · simp [hb]
  · have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
    simp only [ha, hb, ↓reduceIte]
    refine mul_le_mul' hab (ENNReal.ofReal_le_ofReal ?_)
    refine Real.rpow_le_rpow (le_max_left _ _) ?_ hs
    by_cases ha1 : a.toReal ≤ 1
    · have hlog : Real.log a.toReal ≤ 0 := by
        by_cases ha0 : a.toReal = 0
        · simp [ha0]
        · exact Real.log_nonpos ENNReal.toReal_nonneg ha1
      rw [max_eq_left hlog]
      exact le_max_left _ _
    · push Not at ha1
      exact max_le_max_left 0
        (Real.log_le_log (lt_trans zero_lt_one ha1) (ENNReal.toReal_mono hb hab))

private lemma xLogPow_lt_top_of_ne_top {s : ℝ} {u : ENNReal} (hu : u ≠ ⊤) :
    xLogPow s u < ⊤ := by
  unfold xLogPow
  simp only [hu, ↓reduceIte]
  exact ENNReal.mul_lt_top hu.lt_top ENNReal.ofReal_lt_top

private lemma volume_ball_eq {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) =
      ENNReal.ofReal r ^ n * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := Measure.addHaar_ball (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) x hr
  rw [finrank_euclideanSpace_fin] at h
  rw [h, ENNReal.ofReal_pow hr]

private lemma volume_unit_ball_pos {n : ℕ} :
    0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  Metric.measure_ball_pos volume 0 zero_lt_one

private lemma volume_unit_ball_lt_top {n : ℕ} :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) < ⊤ :=
  measure_ball_lt_top

private lemma lowerSemicontinuous_hardyLittlewoodMaximal {n : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    LowerSemicontinuous (hardyLittlewoodMaximal f) := by
  intro x₀ a ha
  unfold hardyLittlewoodMaximal at ha
  simp only [lt_iSup_iff] at ha
  rcases ha with ⟨r, hr, hlt⟩
  let I : ENNReal := ∫⁻ y in Metric.ball x₀ r, ENNReal.ofReal |f y|
  let V₁ : ENNReal := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hV₁_pos : 0 < V₁ := volume_unit_ball_pos
  have hV₁_top : V₁ < ⊤ := volume_unit_ball_lt_top
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ a < (ENNReal.ofReal (r + δ) ^ n * V₁)⁻¹ * I := by
    by_cases hI_top : I = ⊤
    · refine ⟨1, zero_lt_one, ?_⟩
      have hne_top : ENNReal.ofReal (r + 1) ^ n * V₁ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hV₁_top.ne
      rw [hI_top, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hne_top)]
      exact lt_of_lt_of_le hlt le_top
    · have ha_ne_top : a ≠ ⊤ := ne_top_of_lt hlt
      let φ : ℝ → ℝ := fun δ => ((r + δ) ^ n * V₁.toReal)⁻¹ * I.toReal
      have hV₁_real_pos : 0 < V₁.toReal := ENNReal.toReal_pos hV₁_pos.ne' hV₁_top.ne
      have hcont : ContinuousAt φ 0 := by
        have hden_ne : (r + 0) ^ n * V₁.toReal ≠ 0 := by
          simp only [add_zero]
          exact mul_ne_zero (pow_ne_zero n hr.ne') hV₁_real_pos.ne'
        have h1 : ContinuousAt (fun δ : ℝ => (r + δ) ^ n * V₁.toReal) 0 :=
          ((continuous_const.add continuous_id).pow n).continuousAt.mul continuousAt_const
        exact (h1.inv₀ hden_ne).mul continuousAt_const
      have hφ_eq : ∀ δ : ℝ, 0 ≤ δ →
          ENNReal.ofReal (φ δ) = (ENNReal.ofReal (r + δ) ^ n * V₁)⁻¹ * I := by
        intro δ hδ
        have hrδ : 0 < r + δ := by linarith
        have hden_pos : 0 < (r + δ) ^ n * V₁.toReal := mul_pos (pow_pos hrδ n) hV₁_real_pos
        dsimp only [φ]
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le),
          ENNReal.ofReal_inv_of_pos hden_pos,
          ENNReal.ofReal_mul (pow_nonneg hrδ.le n),
          ENNReal.ofReal_pow hrδ.le,
          ENNReal.ofReal_toReal hV₁_top.ne,
          ENNReal.ofReal_toReal hI_top]
      have ha_lt_φ0 : a.toReal < φ 0 := by
        have hlt0 : a < ENNReal.ofReal (φ 0) := by
          rw [hφ_eq 0 le_rfl, add_zero, ← volume_ball_eq hn x₀ hr.le]
          exact hlt
        rw [← ENNReal.ofReal_toReal ha_ne_top] at hlt0
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp hlt0
      have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), a.toReal < φ δ :=
        hcont.eventually (Ioi_mem_nhds ha_lt_φ0)
      rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hε_prop⟩
      refine ⟨ε / 2, half_pos hε, ?_⟩
      have hlt_real : a.toReal < φ (ε / 2) := by
        apply hε_prop
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      rw [← hφ_eq (ε / 2) (half_pos hε).le, ← ENNReal.ofReal_toReal ha_ne_top]
      exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hlt_real) |>.mpr hlt_real
  rcases hex_δ with ⟨δ, hδ_pos, hδ_lt⟩
  refine Filter.mem_of_superset (Metric.ball_mem_nhds x₀ hδ_pos) ?_
  intro x hx
  have hsub : Metric.ball x₀ r ⊆ Metric.ball x (r + δ) := by
    intro y hy
    rw [Metric.mem_ball] at hx hy ⊢
    calc dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
      _ < r + δ := add_lt_add hy (by rwa [dist_comm])
  have hpos : 0 < r + δ := add_pos hr hδ_pos
  calc a < (ENNReal.ofReal (r + δ) ^ n * V₁)⁻¹ * I := hδ_lt
    _ = (volume (Metric.ball x (r + δ)))⁻¹ * I := by
        rw [volume_ball_eq hn x hpos.le]
    _ ≤ (volume (Metric.ball x (r + δ)))⁻¹ *
        ∫⁻ y in Metric.ball x (r + δ), ENNReal.ofReal |f y| :=
        mul_le_mul' le_rfl (lintegral_mono_set hsub)
    _ ≤ hardyLittlewoodMaximal f x := by
        unfold hardyLittlewoodMaximal
        exact le_iSup₂_of_le (r + δ) hpos le_rfl

private lemma measurable_hardyLittlewoodMaximal {n : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measurable (hardyLittlewoodMaximal f) :=
  (lowerSemicontinuous_hardyLittlewoodMaximal hn f).measurable

/-! ### Section 2: Dyadic cubes in `EuclideanSpace ℝ (Fin n)` -/

/-- Side length of a generation-`k` dyadic subcube of `[-R, R)^n`. -/
private noncomputable def dyadicSide (R : ℝ) (k : ℕ) : ℝ :=
  2 * R / (2 : ℝ) ^ k

private lemma dyadicSide_pos {R : ℝ} (hR : 0 < R) (k : ℕ) : 0 < dyadicSide R k := by
  unfold dyadicSide
  positivity

private lemma dyadicSide_succ (R : ℝ) (k : ℕ) :
    dyadicSide R (k + 1) * 2 = dyadicSide R k := by
  unfold dyadicSide
  rw [pow_succ]
  field_simp

/-- The generation-`k` half-open dyadic subcube of `[-R, R)^n` indexed by `α`. -/
private def dyadicCube {n : ℕ} (R : ℝ) (k : ℕ) (α : Fin n → Fin (2 ^ k)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n,
    -R + (α i : ℝ) * dyadicSide R k ≤ x i ∧
    x i < -R + ((α i : ℝ) + 1) * dyadicSide R k}

/-- The base half-open cube `[-R, R)^n`. -/
private def baseCube (n : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, -R ≤ x i ∧ x i < R}

/-- The closed cube `[-R, R]^n`. -/
private def closedCube (n : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, -R ≤ x i ∧ x i ≤ R}

private lemma baseCube_subset_closedCube (n : ℕ) (R : ℝ) :
    baseCube n R ⊆ closedCube n R :=
  fun _ hx i => ⟨(hx i).1, (hx i).2.le⟩

private lemma isCompact_closedCube (n : ℕ) (R : ℝ) : IsCompact (closedCube n R) := by
  have heq : closedCube n R =
      (EuclideanSpace.equiv (Fin n) ℝ).symm ''
        Set.pi Set.univ (fun _ : Fin n => Set.Icc (-R) R) := by
    ext x
    constructor
    · intro hx
      refine ⟨EuclideanSpace.equiv (Fin n) ℝ x, ?_, by simp⟩
      intro i _
      exact hx i
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (Set.mem_univ i)
  rw [heq]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

private lemma dyadicCube_eq_preimage {n : ℕ} (R : ℝ) (k : ℕ) (α : Fin n → Fin (2 ^ k)) :
    dyadicCube R k α =
      (WithLp.equiv 2 (Fin n → ℝ)) ⁻¹'
        Set.pi Set.univ (fun i =>
          Set.Ico (-R + (α i : ℝ) * dyadicSide R k)
                  (-R + ((α i : ℝ) + 1) * dyadicSide R k)) := by
  ext x
  simp [dyadicCube, Set.mem_Ico]

private lemma measurableSet_dyadicCube {n : ℕ} (R : ℝ) (k : ℕ) (α : Fin n → Fin (2 ^ k)) :
    MeasurableSet (dyadicCube R k α) := by
  rw [dyadicCube_eq_preimage]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable

private lemma dyadicCube_zero {n : ℕ} (R : ℝ) (α : Fin n → Fin (2 ^ 0)) :
    dyadicCube R 0 α = baseCube n R := by
  ext x
  simp only [dyadicCube, baseCube, dyadicSide, pow_zero, div_one, Set.mem_ofPred_eq]
  constructor <;> intro h i
  · have hα : (α i : ℕ) = 0 := by omega
    have hi := h i
    simp only [hα, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul] at hi
    exact ⟨hi.1, by linarith [hi.2]⟩
  · have hα : (α i : ℕ) = 0 := by omega
    have hi := h i
    simp only [hα, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
    exact ⟨hi.1, by linarith [hi.2]⟩

private lemma measurableSet_baseCube (n : ℕ) (R : ℝ) : MeasurableSet (baseCube n R) := by
  rw [← dyadicCube_zero R (fun _ => ⟨0, by norm_num⟩)]
  exact measurableSet_dyadicCube R 0 _

private lemma volume_dyadicCube {n : ℕ} (R : ℝ) (k : ℕ)
    (α : Fin n → Fin (2 ^ k)) :
    volume (dyadicCube R k α) = ENNReal.ofReal (dyadicSide R k) ^ n := by
  have hpres := PiLp.volume_preserving_toLp (Fin n)
  let S : Set (Fin n → ℝ) := Set.pi Set.univ fun i =>
    Set.Ico (-R + (α i : ℝ) * dyadicSide R k)
            (-R + ((α i : ℝ) + 1) * dyadicSide R k)
  have hpre : (WithLp.toLp 2) ⁻¹' (dyadicCube R k α) = S := by
    ext x
    simp [S, dyadicCube, Set.mem_Ico]
  have hvol : volume (dyadicCube R k α) = volume S := by
    have := hpres.measure_preimage (measurableSet_dyadicCube R k α).nullMeasurableSet
    rw [hpre] at this
    exact this.symm
  rw [hvol]
  have hsub : ∀ i : Fin n,
      (-R + ((α i : ℝ) + 1) * dyadicSide R k) - (-R + (α i : ℝ) * dyadicSide R k) =
        dyadicSide R k := fun i => by ring
  dsimp only [S]
  rw [Real.volume_pi_Ico]
  simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma volume_baseCube {n : ℕ} (R : ℝ) :
    volume (baseCube n R) = ENNReal.ofReal (2 * R) ^ n := by
  rw [← dyadicCube_zero R (fun _ => ⟨0, by norm_num⟩), volume_dyadicCube R 0]
  simp [dyadicSide]

private lemma volume_dyadicCube_pos {n : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    (α : Fin n → Fin (2 ^ k)) :
    0 < volume (dyadicCube R k α) := by
  rw [volume_dyadicCube R]
  exact pos_iff_ne_zero.mpr (pow_ne_zero n (ENNReal.ofReal_pos.mpr (dyadicSide_pos hR k)).ne')

private lemma volume_dyadicCube_lt_top {n : ℕ} (R : ℝ) (k : ℕ)
    (α : Fin n → Fin (2 ^ k)) :
    volume (dyadicCube R k α) < ⊤ := by
  rw [volume_dyadicCube R]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

private lemma volume_dyadicCube_parent {n : ℕ} (R : ℝ) (k : ℕ)
    (α : Fin n → Fin (2 ^ k)) (β : Fin n → Fin (2 ^ (k + 1))) :
    volume (dyadicCube R k α) = (2 : ENNReal) ^ n * volume (dyadicCube R (k + 1) β) := by
  rw [volume_dyadicCube R k α, volume_dyadicCube R (k + 1) β, ← mul_pow]
  congr 1
  rw [← dyadicSide_succ R k, mul_comm (dyadicSide R (k + 1)) 2,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]

private lemma dyadicCube_pairwise_disjoint {n : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ) :
    Pairwise (Function.onFun Disjoint (@dyadicCube n R k)) := by
  intro α β hab
  rw [Function.onFun, Set.disjoint_left]
  intro x hxα hxβ
  apply hab
  funext i
  have hside := dyadicSide_pos hR k
  have h1 := hxα i
  have h2 := hxβ i
  have hlt1 : (α i : ℝ) < (β i : ℝ) + 1 := by nlinarith
  have hlt2 : (β i : ℝ) < (α i : ℝ) + 1 := by nlinarith
  have hlt1' : (α i : ℕ) < (β i : ℕ) + 1 := by exact_mod_cast hlt1
  have hlt2' : (β i : ℕ) < (α i : ℕ) + 1 := by exact_mod_cast hlt2
  exact Fin.ext (by omega)

private lemma iUnion_dyadicCube {n : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ) :
    (⋃ α : Fin n → Fin (2 ^ k), dyadicCube R k α) = baseCube n R := by
  ext x
  simp only [mem_iUnion, dyadicCube, baseCube, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨α, hα⟩ i
    have hside := dyadicSide_pos hR k
    have hi := hα i
    have h0 : (0 : ℝ) ≤ (α i : ℝ) := Nat.cast_nonneg _
    have h1 : ((α i : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
      have hlt : (α i : ℕ) + 1 ≤ 2 ^ k := (α i).isLt
      exact_mod_cast hlt
    have h2 : (2 : ℝ) ^ k * dyadicSide R k = 2 * R := by
      unfold dyadicSide; field_simp
    constructor
    · nlinarith
    · nlinarith
  · intro hx
    have hside := dyadicSide_pos hR k
    have h2 : (2 : ℝ) ^ k * dyadicSide R k = 2 * R := by
      unfold dyadicSide; field_simp
    have hbd : ∀ i : Fin n, ⌊(x i + R) / dyadicSide R k⌋₊ < 2 ^ k := by
      intro i
      have hi := hx i
      have hdiv : (x i + R) / dyadicSide R k < (2 : ℝ) ^ k := by
        rw [div_lt_iff₀ hside]
        linarith
      exact (Nat.floor_lt (div_nonneg (by linarith) hside.le)).mpr (by exact_mod_cast hdiv)
    refine ⟨fun i => ⟨⌊(x i + R) / dyadicSide R k⌋₊, hbd i⟩, fun i => ?_⟩
    have hi := hx i
    have hnn : 0 ≤ (x i + R) / dyadicSide R k := div_nonneg (by linarith) hside.le
    have hfl1 : (⌊(x i + R) / dyadicSide R k⌋₊ : ℝ) ≤ (x i + R) / dyadicSide R k :=
      Nat.floor_le hnn
    have hfl2 : (x i + R) / dyadicSide R k < (⌊(x i + R) / dyadicSide R k⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [le_div_iff₀ hside] at hfl1
    rw [div_lt_iff₀ hside] at hfl2
    exact ⟨by linarith, by linarith⟩

/-- Ancestor of a generation-`k` dyadic cube at generation `j ≤ k`. -/
private def dyadicAncestor {n : ℕ} {k : ℕ} (j : ℕ) (hj : j ≤ k)
    (α : Fin n → Fin (2 ^ k)) : Fin n → Fin (2 ^ j) :=
  fun i => ⟨(α i : ℕ) / 2 ^ (k - j), by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have hpow : 2 ^ j * 2 ^ (k - j) = 2 ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    rw [hpow]
    exact (α i).isLt⟩

private lemma dyadicCube_subset_ancestor {n : ℕ} {R : ℝ} (hR : 0 < R) {j k : ℕ}
    (hj : j ≤ k) (α : Fin n → Fin (2 ^ k)) :
    dyadicCube R k α ⊆ dyadicCube R j (dyadicAncestor j hj α) := by
  intro x hx i
  have hi := hx i
  have hside_k := dyadicSide_pos hR k
  have hpow : (2 : ℝ) ^ (k - j) * dyadicSide R k = dyadicSide R j := by
    unfold dyadicSide
    have h1 : (2 : ℝ) ^ k = (2 : ℝ) ^ j * (2 : ℝ) ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    rw [h1]
    field_simp
  have hq1 : ((α i : ℕ) / 2 ^ (k - j)) * 2 ^ (k - j) ≤ (α i : ℕ) := Nat.div_mul_le_self _ _
  have hq2 : (α i : ℕ) + 1 ≤ ((α i : ℕ) / 2 ^ (k - j) + 1) * 2 ^ (k - j) := by
    have hlt := Nat.lt_mul_div_succ (α i : ℕ) (show 0 < 2 ^ (k - j) by positivity)
    rw [mul_comm] at hlt
    exact Nat.succ_le_of_lt hlt
  have hq1r : (((α i : ℕ) / 2 ^ (k - j) : ℕ) : ℝ) * (2 : ℝ) ^ (k - j) ≤ (α i : ℝ) := by
    exact_mod_cast hq1
  have hq2r : (α i : ℝ) + 1 ≤ ((((α i : ℕ) / 2 ^ (k - j) : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (k - j) := by
    exact_mod_cast hq2
  simp only [dyadicAncestor, Fin.val_mk]
  constructor
  · have : (((α i : ℕ) / 2 ^ (k - j) : ℕ) : ℝ) * dyadicSide R j ≤
        (α i : ℝ) * dyadicSide R k := by
      rw [← hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hq1r hside_k.le
    linarith
  · have : ((α i : ℝ) + 1) * dyadicSide R k ≤
        ((((α i : ℕ) / 2 ^ (k - j) : ℕ) : ℝ) + 1) * dyadicSide R j := by
      rw [← hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hq2r hside_k.le
    linarith

private lemma dyadicCube_ancestor_trans {n : ℕ} {j₁ j₂ k : ℕ}
    (h12 : j₁ ≤ j₂) (h2k : j₂ ≤ k) (α : Fin n → Fin (2 ^ k)) :
    dyadicAncestor j₁ h12 (dyadicAncestor j₂ h2k α) =
      dyadicAncestor j₁ (le_trans h12 h2k) α := by
  funext i
  ext
  simp only [dyadicAncestor, Fin.val_mk, Nat.div_div_eq_div_mul, ← pow_add]
  congr 2
  omega

private lemma dyadicCube_subset_ball {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (k : ℕ) (α : Fin n → Fin (2 ^ k)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ dyadicCube R k α) :
    dyadicCube R k α ⊆ Metric.ball x (2 * Real.sqrt n * dyadicSide R k) := by
  intro y hy
  rw [Metric.mem_ball, dist_comm, EuclideanSpace.dist_eq]
  have hside := dyadicSide_pos hR k
  have hcoord : ∀ i : Fin n, (x i - y i) ^ 2 ≤ (dyadicSide R k) ^ 2 := by
    intro i
    have hxi := hx i
    have hyi := hy i
    have habs : |x i - y i| ≤ dyadicSide R k := by
      rw [abs_le]
      constructor <;> linarith
    nlinarith [sq_abs (x i - y i)]
  have hsum : ∑ i : Fin n, dist (x i) (y i) ^ 2 ≤ (n : ℝ) * (dyadicSide R k) ^ 2 := by
    calc ∑ i : Fin n, dist (x i) (y i) ^ 2
        = ∑ i : Fin n, (x i - y i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.dist_eq, sq_abs]
      _ ≤ ∑ _i : Fin n, (dyadicSide R k) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = (n : ℝ) * (dyadicSide R k) ^ 2 := by simp
  have hsqrt : Real.sqrt (∑ i : Fin n, dist (x i) (y i) ^ 2) ≤
      Real.sqrt n * dyadicSide R k := by
    calc Real.sqrt (∑ i : Fin n, dist (x i) (y i) ^ 2)
        ≤ Real.sqrt ((n : ℝ) * (dyadicSide R k) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt n * Real.sqrt ((dyadicSide R k) ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg n) _
      _ = Real.sqrt n * dyadicSide R k := by rw [Real.sqrt_sq hside.le]
  have hsn_pos : 0 < Real.sqrt n * dyadicSide R k :=
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hside
  linarith

/-- Dimensional geometric constant `C_n = (2 √n)^n * |B(0, 1)|`. -/
private noncomputable def dimConst (n : ℕ) : ENNReal :=
  ENNReal.ofReal (2 * Real.sqrt n) ^ n *
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)

private lemma dimConst_pos {n : ℕ} (hn : 0 < n) : 0 < dimConst n := by
  unfold dimConst
  refine ENNReal.mul_pos (pow_ne_zero n (ENNReal.ofReal_pos.mpr ?_).ne')
    volume_unit_ball_pos.ne'
  exact mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))

private lemma dimConst_lt_top (n : ℕ) : dimConst n < ⊤ := by
  unfold dimConst
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) volume_unit_ball_lt_top

private lemma maximal_ge_dyadic_avg {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) (α : Fin n → Fin (2 ^ k))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ dyadicCube R k α) :
    (dimConst n)⁻¹ *
      ((volume (dyadicCube R k α))⁻¹ * ∫⁻ y in dyadicCube R k α, ENNReal.ofReal |f y|) ≤
      hardyLittlewoodMaximal f x := by
  set r := 2 * Real.sqrt n * dyadicSide R k
  have hr : 0 < r := mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
    (dyadicSide_pos hR k)
  have hvol_ball : volume (Metric.ball x r) = dimConst n * volume (dyadicCube R k α) := by
    rw [volume_ball_eq hn x hr.le, volume_dyadicCube R, dimConst]
    rw [ENNReal.ofReal_mul (by positivity), mul_pow]
    ring
  have hsub := dyadicCube_subset_ball hn hR k α hx
  calc (dimConst n)⁻¹ *
        ((volume (dyadicCube R k α))⁻¹ * ∫⁻ y in dyadicCube R k α, ENNReal.ofReal |f y|)
      = (dimConst n * volume (dyadicCube R k α))⁻¹ *
        ∫⁻ y in dyadicCube R k α, ENNReal.ofReal |f y| := by
        rw [ENNReal.mul_inv (Or.inl (dimConst_pos hn).ne') (Or.inl (dimConst_lt_top n).ne),
          mul_assoc]
    _ = (volume (Metric.ball x r))⁻¹ * ∫⁻ y in dyadicCube R k α, ENNReal.ofReal |f y| := by
        rw [hvol_ball]
    _ ≤ (volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ENNReal.ofReal |f y| :=
        mul_le_mul' le_rfl (lintegral_mono_set hsub)
    _ ≤ hardyLittlewoodMaximal f x := by
        unfold hardyLittlewoodMaximal
        exact le_iSup₂_of_le r hr le_rfl

/-! ### Section 3: Dyadic conditional expectation and `L^1` differentiation on `Q` -/

/-- Generation-`k` dyadic conditional expectation operator on `baseCube n R`. -/
private noncomputable def dyadicAvg {n : ℕ} (R : ℝ) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ α : Fin n → Fin (2 ^ k),
    (dyadicCube R k α).indicator
      (fun _ => (volume.real (dyadicCube R k α))⁻¹ * ∫ y in dyadicCube R k α, u y) x

private lemma dyadicAvg_eq_on_cube {n : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (α : Fin n → Fin (2 ^ k))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ dyadicCube R k α) :
    dyadicAvg R k u x =
      (volume.real (dyadicCube R k α))⁻¹ * ∫ y in dyadicCube R k α, u y := by
  unfold dyadicAvg
  rw [Finset.sum_eq_single α]
  · simp [Set.indicator_of_mem hx]
  · intro β _ hβα
    have hdisj := dyadicCube_pairwise_disjoint hR k hβα
    have hxβ : x ∉ dyadicCube R k β := Set.disjoint_right.mp hdisj hx
    simp [Set.indicator_of_notMem hxβ]
  · intro h; exact absurd (Finset.mem_univ α) h

private lemma dyadicAvg_sub {n : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IntegrableOn u (baseCube n R) volume)
    (hv : IntegrableOn v (baseCube n R) volume)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ baseCube n R) :
    dyadicAvg R k u x - dyadicAvg R k v x = dyadicAvg R k (fun y => u y - v y) x := by
  rw [← iUnion_dyadicCube hR k, mem_iUnion] at hx
  rcases hx with ⟨α, hxα⟩
  have hsub : dyadicCube R k α ⊆ baseCube n R := by
    rw [← iUnion_dyadicCube hR k]
    exact subset_iUnion _ α
  rw [dyadicAvg_eq_on_cube hR k u α hxα, dyadicAvg_eq_on_cube hR k v α hxα,
    dyadicAvg_eq_on_cube hR k _ α hxα, ← mul_sub,
    ← integral_sub (hu.mono_set hsub) (hv.mono_set hsub)]

private lemma integrableOn_dyadicAvg {n : ℕ} (R : ℝ) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IntegrableOn (dyadicAvg R k u) (baseCube n R) volume := by
  unfold dyadicAvg
  refine integrable_finsetSum Finset.univ fun α _ => ?_
  have hmeas := measurableSet_dyadicCube R k α
  have hfin : volume (dyadicCube R k α) < ⊤ := volume_dyadicCube_lt_top R k α
  have h1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) =>
      (volume.real (dyadicCube R k α))⁻¹ * ∫ y in dyadicCube R k α, u y)
      (dyadicCube R k α) volume :=
    integrableOn_const (hs := hfin.ne)
  exact (h1.integrable_indicator hmeas).integrableOn

private lemma integral_abs_dyadicAvg_le {n : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IntegrableOn u (baseCube n R) volume) :
    ∫ x in baseCube n R, |dyadicAvg R k u x| ≤ ∫ x in baseCube n R, |u x| := by
  have hQ : baseCube n R =
      ⋃ α ∈ (Finset.univ : Finset (Fin n → Fin (2 ^ k))), dyadicCube R k α := by
    rw [← iUnion_dyadicCube hR k]
    simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n → Fin (2 ^ k))) :
      Set (Fin n → Fin (2 ^ k))) (dyadicCube R k) := by
    intro α _ β _ hab
    exact dyadicCube_pairwise_disjoint hR k hab
  have hmeas : ∀ α ∈ (Finset.univ : Finset (Fin n → Fin (2 ^ k))),
      MeasurableSet (dyadicCube R k α) := fun α _ => measurableSet_dyadicCube R k α
  have hsub : ∀ α : Fin n → Fin (2 ^ k), dyadicCube R k α ⊆ baseCube n R := fun α => by
    rw [← iUnion_dyadicCube hR k]; exact subset_iUnion _ α
  have hint_lhs : ∀ α ∈ (Finset.univ : Finset (Fin n → Fin (2 ^ k))),
      IntegrableOn (fun x => |dyadicAvg R k u x|) (dyadicCube R k α) volume := by
    intro α _
    exact IntegrableOn.mono_set (integrableOn_dyadicAvg R k u).abs (hsub α)
  have hint_rhs : ∀ α ∈ (Finset.univ : Finset (Fin n → Fin (2 ^ k))),
      IntegrableOn (fun x => |u x|) (dyadicCube R k α) volume := fun α _ =>
    IntegrableOn.mono_set hu.abs (hsub α)
  rw [hQ, integral_biUnion_finset Finset.univ hmeas hdisj hint_lhs,
    integral_biUnion_finset Finset.univ hmeas hdisj hint_rhs]
  refine Finset.sum_le_sum fun α _ => ?_
  have hcongr : ∫ x in dyadicCube R k α, |dyadicAvg R k u x| =
      ∫ _ in dyadicCube R k α,
        |(volume.real (dyadicCube R k α))⁻¹ * ∫ y in dyadicCube R k α, u y| :=
    setIntegral_congr_fun (measurableSet_dyadicCube R k α) fun x hx => by
      rw [dyadicAvg_eq_on_cube hR k u α hx]
  rw [hcongr, setIntegral_const, smul_eq_mul]
  have hv_pos : 0 < volume.real (dyadicCube R k α) :=
    ENNReal.toReal_pos (volume_dyadicCube_pos hR k α).ne' (volume_dyadicCube_lt_top R k α).ne
  rw [abs_mul, abs_of_pos (inv_pos.mpr hv_pos), ← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]
  exact abs_integral_le_integral_abs

private lemma dyadicAvg_approx_continuous {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (h : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫ x in baseCube n R, |h x - dyadicAvg R k h x| ≤ ε * volume.real (baseCube n R) := by
  have huc : UniformContinuousOn h (closedCube n R) :=
    (isCompact_closedCube n R).uniformContinuousOn_of_continuous h.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc ε hε with ⟨δ, hδ_pos, hδ⟩
  have htend : Tendsto (fun k : ℕ => 2 * Real.sqrt n * dyadicSide R k) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have h1 : Tendsto (fun k : ℕ => (2 * Real.sqrt n * (2 * R)) / (2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h0
    refine h1.congr fun k => ?_
    unfold dyadicSide; ring
  rcases Metric.tendsto_atTop.mp htend δ hδ_pos with ⟨K₀, hK₀⟩
  refine ⟨K₀, fun k hk => ?_⟩
  have hdiam : 2 * Real.sqrt n * dyadicSide R k < δ := by
    have := hK₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (by
      exact mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
        (dyadicSide_pos hR k))] at this
    exact this
  have hpt : ∀ x ∈ baseCube n R, |h x - dyadicAvg R k h x| ≤ ε := by
    intro x hx
    rw [← iUnion_dyadicCube hR k, mem_iUnion] at hx
    rcases hx with ⟨α, hxα⟩
    rw [dyadicAvg_eq_on_cube hR k h α hxα]
    have hv_pos : 0 < volume.real (dyadicCube R k α) :=
      ENNReal.toReal_pos (volume_dyadicCube_pos hR k α).ne' (volume_dyadicCube_lt_top R k α).ne
    have hfin : volume (dyadicCube R k α) < ⊤ := volume_dyadicCube_lt_top R k α
    have hsubQ : dyadicCube R k α ⊆ baseCube n R := by
      rw [← iUnion_dyadicCube hR k]; exact subset_iUnion _ α
    have hint_h : IntegrableOn h (dyadicCube R k α) volume :=
      (h.continuous.continuousOn.integrableOn_compact (isCompact_closedCube n R)).mono_set
        (hsubQ.trans (baseCube_subset_closedCube n R))
    have hconst : h x = (volume.real (dyadicCube R k α))⁻¹ * ∫ _ in dyadicCube R k α, h x := by
      rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hv_pos.ne', one_mul]
    rw [hconst, ← mul_sub, ← integral_sub (integrableOn_const (C := h x) (hs := hfin.ne)) hint_h,
      abs_mul, abs_of_pos (inv_pos.mpr hv_pos)]
    have hbound : |∫ y in dyadicCube R k α, (h x - h y)| ≤
        ε * volume.real (dyadicCube R k α) := by
      calc |∫ y in dyadicCube R k α, (h x - h y)|
          ≤ ∫ y in dyadicCube R k α, |h x - h y| := abs_integral_le_integral_abs
        _ ≤ ∫ _ in dyadicCube R k α, ε := by
            refine setIntegral_mono_on
              ((integrableOn_const (hs := hfin.ne)).sub hint_h).abs
              (integrableOn_const (hs := hfin.ne)) (measurableSet_dyadicCube R k α) ?_
            intro y hy
            have hsubCl : dyadicCube R k α ⊆ closedCube n R :=
              hsubQ.trans (baseCube_subset_closedCube n R)
            have hdist : dist x y < δ := by
              have hball := dyadicCube_subset_ball hn hR k α hxα hy
              rw [Metric.mem_ball, dist_comm] at hball
              exact lt_trans hball hdiam
            have := hδ x (hsubCl hxα) y (hsubCl hy) hdist
            rw [Real.dist_eq] at this
            exact this.le
        _ = ε * volume.real (dyadicCube R k α) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    calc (volume.real (dyadicCube R k α))⁻¹ * |∫ y in dyadicCube R k α, (h x - h y)|
        ≤ (volume.real (dyadicCube R k α))⁻¹ * (ε * volume.real (dyadicCube R k α)) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hv_pos.le)
      _ = ε := by field_simp [hv_pos.ne']
  have hQ_fin : volume (baseCube n R) < ⊤ := by
    rw [volume_baseCube R]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have hint_hQ : IntegrableOn h (baseCube n R) volume :=
    (h.continuous.continuousOn.integrableOn_compact (isCompact_closedCube n R)).mono_set
      (baseCube_subset_closedCube n R)
  have hint_diff : IntegrableOn (fun x => |h x - dyadicAvg R k h x|) (baseCube n R) volume :=
    (hint_hQ.sub (integrableOn_dyadicAvg R k h)).abs
  calc ∫ x in baseCube n R, |h x - dyadicAvg R k h x|
      ≤ ∫ _ in baseCube n R, ε :=
        setIntegral_mono_on hint_diff (integrableOn_const (hs := hQ_fin.ne))
          (measurableSet_baseCube n R) hpt
    _ = ε * volume.real (baseCube n R) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

private lemma dyadicAvg_tendsto_L1 {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IntegrableOn g (baseCube n R) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∫ x in baseCube n R, |g x - dyadicAvg R k g x| ≤ ε := by
  have hvQ_pos : 0 < volume.real (baseCube n R) := by
    have hpos : 0 < volume (baseCube n R) := by
      rw [volume_baseCube R]
      exact pos_iff_ne_zero.mpr (pow_ne_zero n (ENNReal.ofReal_pos.mpr (by linarith)).ne')
    have htop : volume (baseCube n R) < ⊤ := by
      rw [volume_baseCube R]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
    exact ENNReal.toReal_pos hpos.ne' htop.ne
  have hg_ind : Integrable ((baseCube n R).indicator g) volume :=
    hg.integrable_indicator (measurableSet_baseCube n R)
  rcases hg_ind.exists_boundedContinuous_integral_sub_le (show 0 < ε / 3 by positivity) with
    ⟨h, hh_close, hh_int⟩
  have hgh : ∫ x in baseCube n R, |g x - h x| ≤ ε / 3 := by
    calc ∫ x in baseCube n R, |g x - h x|
        = ∫ x in baseCube n R, ‖(baseCube n R).indicator g x - h x‖ :=
          setIntegral_congr_fun (measurableSet_baseCube n R) fun x hx => by
            simp [Set.indicator_of_mem hx, Real.norm_eq_abs]
      _ ≤ ∫ x, ‖(baseCube n R).indicator g x - h x‖ :=
          setIntegral_le_integral (hg_ind.sub hh_int).norm
            (Eventually.of_forall fun _ => norm_nonneg _)
      _ ≤ ε / 3 := hh_close
  rcases dyadicAvg_approx_continuous hn hR h
      (show 0 < ε / (3 * volume.real (baseCube n R)) by positivity) with ⟨K₀, hK₀⟩
  refine ⟨K₀, ?_⟩
  have h2 : ∫ x in baseCube n R, |h x - dyadicAvg R K₀ h x| ≤ ε / 3 := by
    have := hK₀ K₀ le_rfl
    have hmul : ε / (3 * volume.real (baseCube n R)) * volume.real (baseCube n R) = ε / 3 := by
      field_simp [hvQ_pos.ne']
    linarith
  have hint_hQ : IntegrableOn h (baseCube n R) volume :=
    (h.continuous.continuousOn.integrableOn_compact (isCompact_closedCube n R)).mono_set
      (baseCube_subset_closedCube n R)
  have h3 : ∫ x in baseCube n R, |dyadicAvg R K₀ h x - dyadicAvg R K₀ g x| ≤ ε / 3 := by
    have hcongr : ∫ x in baseCube n R, |dyadicAvg R K₀ h x - dyadicAvg R K₀ g x| =
        ∫ x in baseCube n R, |dyadicAvg R K₀ (fun y => h y - g y) x| :=
      setIntegral_congr_fun (measurableSet_baseCube n R) fun x hx => by
        rw [dyadicAvg_sub hR K₀ hint_hQ hg hx]
    rw [hcongr]
    calc ∫ x in baseCube n R, |dyadicAvg R K₀ (fun y => h y - g y) x|
        ≤ ∫ x in baseCube n R, |h x - g x| := integral_abs_dyadicAvg_le hR K₀ (hint_hQ.sub hg)
      _ = ∫ x in baseCube n R, |g x - h x| :=
          setIntegral_congr_fun (measurableSet_baseCube n R) fun x _ => abs_sub_comm _ _
      _ ≤ ε / 3 := hgh
  have htri : ∀ x ∈ baseCube n R,
      |g x - dyadicAvg R K₀ g x| ≤
        (|g x - h x| + |h x - dyadicAvg R K₀ h x|) +
        |dyadicAvg R K₀ h x - dyadicAvg R K₀ g x| := fun x _ => by
    calc |g x - dyadicAvg R K₀ g x|
        = |(g x - h x) + (h x - dyadicAvg R K₀ h x) +
            (dyadicAvg R K₀ h x - dyadicAvg R K₀ g x)| := by ring_nf
      _ ≤ |(g x - h x) + (h x - dyadicAvg R K₀ h x)| +
            |dyadicAvg R K₀ h x - dyadicAvg R K₀ g x| := abs_add_le _ _
      _ ≤ (|g x - h x| + |h x - dyadicAvg R K₀ h x|) +
            |dyadicAvg R K₀ h x - dyadicAvg R K₀ g x| := add_le_add (abs_add_le _ _) le_rfl
  have hint1 : IntegrableOn (fun x => |g x - h x|) (baseCube n R) volume := (hg.sub hint_hQ).abs
  have hint2 : IntegrableOn (fun x => |h x - dyadicAvg R K₀ h x|) (baseCube n R) volume :=
    (hint_hQ.sub (integrableOn_dyadicAvg R K₀ h)).abs
  have hint3 : IntegrableOn (fun x => |dyadicAvg R K₀ h x - dyadicAvg R K₀ g x|)
      (baseCube n R) volume :=
    ((integrableOn_dyadicAvg R K₀ h).sub (integrableOn_dyadicAvg R K₀ g)).abs
  have hint0 : IntegrableOn (fun x => |g x - dyadicAvg R K₀ g x|) (baseCube n R) volume :=
    (hg.sub (integrableOn_dyadicAvg R K₀ g)).abs
  have hadd1 : ∫ x in baseCube n R,
      ((|g x - h x| + |h x - dyadicAvg R K₀ h x|) +
        |dyadicAvg R K₀ h x - dyadicAvg R K₀ g x|) =
      (∫ x in baseCube n R, (|g x - h x| + |h x - dyadicAvg R K₀ h x|)) +
      (∫ x in baseCube n R, |dyadicAvg R K₀ h x - dyadicAvg R K₀ g x|) :=
    integral_add (hint1.add hint2) hint3
  have hadd2 : ∫ x in baseCube n R, (|g x - h x| + |h x - dyadicAvg R K₀ h x|) =
      (∫ x in baseCube n R, |g x - h x|) +
      (∫ x in baseCube n R, |h x - dyadicAvg R K₀ h x|) :=
    integral_add hint1 hint2
  calc ∫ x in baseCube n R, |g x - dyadicAvg R K₀ g x|
      ≤ ∫ x in baseCube n R,
          ((|g x - h x| + |h x - dyadicAvg R K₀ h x|) +
           |dyadicAvg R K₀ h x - dyadicAvg R K₀ g x|) :=
        setIntegral_mono_on hint0 ((hint1.add hint2).add hint3) (measurableSet_baseCube n R) htri
    _ = (∫ x in baseCube n R, |g x - h x|) +
        (∫ x in baseCube n R, |h x - dyadicAvg R K₀ h x|) +
        (∫ x in baseCube n R, |dyadicAvg R K₀ h x - dyadicAvg R K₀ g x|) := by
        rw [hadd1, hadd2]
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### Section 4: Calderón-Zygmund decomposition & Stein's reverse weak-(1, 1) inequality -/

private lemma stein_reverse_weak_one_one {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_ae : ∀ᵐ x ∂(volume.restrict (baseCube n R)), g x = |f x|)
    (hg_int : IntegrableOn g (baseCube n R) volume)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_avg : ∫⁻ x in baseCube n R, ENNReal.ofReal (g x) ≤
      ENNReal.ofReal lam * volume (baseCube n R)) :
    ∫⁻ x in {x ∈ baseCube n R | lam < g x}, ENNReal.ofReal (g x) ≤
      (2 : ENNReal) ^ n * ENNReal.ofReal lam *
        volume {x ∈ baseCube n R |
          (dimConst n)⁻¹ * ENNReal.ofReal lam < hardyLittlewoodMaximal f x} := by
  let Bad : (k : ℕ) → (Fin n → Fin (2 ^ k)) → Prop := fun k α =>
    ENNReal.ofReal lam * volume (dyadicCube R k α) <
      ∫⁻ x in dyadicCube R k α, ENNReal.ofReal (g x)
  let MaxBad : (p : Σ k : ℕ, Fin n → Fin (2 ^ k)) → Prop := fun p =>
    Bad p.1 p.2 ∧ ∀ j (hj : j < p.1), ¬ Bad j (dyadicAncestor j hj.le p.2)
  have hBad0 : ∀ α : Fin n → Fin (2 ^ 0), ¬ Bad 0 α := by
    intro α hbad
    dsimp only [Bad] at hbad
    rw [dyadicCube_zero] at hbad
    exact not_lt_of_ge hlam_avg hbad
  let Ω : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ (p : Σ k : ℕ, Fin n → Fin (2 ^ k)) (_ : MaxBad p), dyadicCube R p.1 p.2
  have hΩ_meas : MeasurableSet Ω :=
    MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => measurableSet_dyadicCube R p.1 p.2
  have hΩ_sub_Q : Ω ⊆ baseCube n R := by
    refine iUnion₂_subset fun p _ => ?_
    rw [← iUnion_dyadicCube hR p.1]
    exact subset_iUnion _ p.2
  -- Pairwise disjointness of MaxBad cubes
  have hMaxBad_disj : ∀ p q : Σ k : ℕ, Fin n → Fin (2 ^ k),
      MaxBad p → MaxBad q → p ≠ q →
      Disjoint (dyadicCube R p.1 p.2) (dyadicCube R q.1 q.2) := by
    intro p q hp hq hpq
    rw [Set.disjoint_left]
    intro x hxp hxq
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · have hx_anc := dyadicCube_subset_ancestor hR hlt.le q.2 hxq
      have hαeq : p.2 = dyadicAncestor p.1 hlt.le q.2 := by
        by_contra hne
        exact Set.disjoint_left.mp (dyadicCube_pairwise_disjoint hR p.1 hne) hxp hx_anc
      exact hq.2 p.1 hlt (hαeq ▸ hp.1)
    · rcases p with ⟨kp, αp⟩
      rcases q with ⟨kq, αq⟩
      dsimp only at heq hxp hxq
      subst heq
      have hne : αp ≠ αq := fun h => hpq (by rw [h])
      exact Set.disjoint_left.mp (dyadicCube_pairwise_disjoint hR kp hne) hxp hxq
    · have hx_anc := dyadicCube_subset_ancestor hR hgt.le p.2 hxp
      have hαeq : q.2 = dyadicAncestor q.1 hgt.le p.2 := by
        by_contra hne
        exact Set.disjoint_left.mp (dyadicCube_pairwise_disjoint hR q.1 hne) hxq hx_anc
      exact hp.2 q.1 hgt (hαeq ▸ hq.1)
  -- Every bad cube is contained in Ω
  have hBad_sub_Ω : ∀ k α, Bad k α → dyadicCube R k α ⊆ Ω := by
    intro k α hbad
    classical
    have hex : ∃ j, ∃ hj : j ≤ k, Bad j (dyadicAncestor j hj α) :=
      ⟨k, le_rfl, by
        convert hbad using 2
        funext i; ext; simp [dyadicAncestor]⟩
    let j₀ := Nat.find hex
    have hj₀_spec : ∃ hj : j₀ ≤ k, Bad j₀ (dyadicAncestor j₀ hj α) := Nat.find_spec hex
    rcases hj₀_spec with ⟨hj₀_le, hbad₀⟩
    have hmax₀ : MaxBad ⟨j₀, dyadicAncestor j₀ hj₀_le α⟩ := by
      refine ⟨hbad₀, fun j hj hbadj => ?_⟩
      have hmin := Nat.find_min hex hj
      apply hmin
      refine ⟨le_trans hj.le hj₀_le, ?_⟩
      rwa [dyadicCube_ancestor_trans hj.le hj₀_le α] at hbadj
    exact (dyadicCube_subset_ancestor hR hj₀_le α).trans
      (subset_iUnion₂_of_subset ⟨j₀, dyadicAncestor j₀ hj₀_le α⟩ hmax₀ subset_rfl)
  -- Step 4a: Upper bound ∫_Ω g ≤ 2^n * lam * volume Ω
  have hΩ_int_le : ∫⁻ x in Ω, ENNReal.ofReal (g x) ≤
      (2 : ENNReal) ^ n * ENNReal.ofReal lam * volume Ω := by
    let S : Set (Σ k : ℕ, Fin n → Fin (2 ^ k)) := {p | MaxBad p}
    have hΩ_eq : Ω = ⋃ p : S, dyadicCube R p.1.1 p.1.2 := by
      ext x; simp [Ω, S]
    have hdisj_S : Pairwise (Function.onFun Disjoint fun p : S => dyadicCube R p.1.1 p.1.2) := by
      intro p q hpq
      exact hMaxBad_disj p.1 q.1 p.2 q.2 (fun h => hpq (Subtype.ext h))
    have hmeas_S : ∀ p : S, MeasurableSet (dyadicCube R p.1.1 p.1.2) :=
      fun p => measurableSet_dyadicCube R p.1.1 p.1.2
    rw [hΩ_eq, lintegral_iUnion hmeas_S hdisj_S, measure_iUnion hdisj_S hmeas_S,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    rcases p with ⟨⟨k, α⟩, hp⟩
    have hk_ne : k ≠ 0 := by
      intro hk0; subst hk0; exact hBad0 α hp.1
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    let β := dyadicAncestor k' (Nat.le_succ k') α
    have hnotbad : ¬ Bad k' β := hp.2 k' (Nat.lt_succ_self k')
    dsimp only [Bad] at hnotbad
    push Not at hnotbad
    calc ∫⁻ x in dyadicCube R (k' + 1) α, ENNReal.ofReal (g x)
        ≤ ∫⁻ x in dyadicCube R k' β, ENNReal.ofReal (g x) :=
          lintegral_mono_set (dyadicCube_subset_ancestor hR (Nat.le_succ k') α)
      _ ≤ ENNReal.ofReal lam * volume (dyadicCube R k' β) := hnotbad
      _ = ENNReal.ofReal lam * ((2 : ENNReal) ^ n * volume (dyadicCube R (k' + 1) α)) := by
          rw [volume_dyadicCube_parent R k' β α]
      _ = (2 : ENNReal) ^ n * ENNReal.ofReal lam * volume (dyadicCube R (k' + 1) α) := by ring
  -- Step 4b: Ω ⊆ {x ∈ baseCube n R | (dimConst n)⁻¹ * ofReal lam < Mf x}
  have hΩ_sub_Mf : Ω ⊆ {x ∈ baseCube n R |
      (dimConst n)⁻¹ * ENNReal.ofReal lam < hardyLittlewoodMaximal f x} := by
    intro x hx
    refine ⟨hΩ_sub_Q hx, ?_⟩
    simp only [Ω, mem_iUnion] at hx
    rcases hx with ⟨⟨k, α⟩, hp, hxα⟩
    have hsubQ : dyadicCube R k α ⊆ baseCube n R := by
      rw [← iUnion_dyadicCube hR k]; exact subset_iUnion _ α
    have hgf_cube : ∫⁻ y in dyadicCube R k α, ENNReal.ofReal (g y) =
        ∫⁻ y in dyadicCube R k α, ENNReal.ofReal |f y| :=
      lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsubQ hg_ae).mono fun y hy => by
        dsimp only; rw [hy])
    have hbad : ENNReal.ofReal lam * volume (dyadicCube R k α) <
        ∫⁻ y in dyadicCube R k α, ENNReal.ofReal |f y| := by
      rw [← hgf_cube]; exact hp.1
    have hv_pos : volume (dyadicCube R k α) ≠ 0 := (volume_dyadicCube_pos hR k α).ne'
    have hv_top : volume (dyadicCube R k α) ≠ ⊤ := (volume_dyadicCube_lt_top R k α).ne
    have havg_lt : ENNReal.ofReal lam <
        (volume (dyadicCube R k α))⁻¹ * ∫⁻ y in dyadicCube R k α, ENNReal.ofReal |f y| := by
      have h1 := ENNReal.mul_lt_mul_left
        (ENNReal.inv_ne_zero.mpr hv_top) (ENNReal.inv_ne_top.mpr hv_pos) hbad
      rw [mul_comm _ (volume (dyadicCube R k α))⁻¹, mul_comm _ (volume (dyadicCube R k α))⁻¹] at h1
      rwa [← mul_assoc, mul_comm (volume (dyadicCube R k α))⁻¹, mul_assoc,
        ENNReal.inv_mul_cancel hv_pos hv_top, mul_one] at h1
    have hC_pos : (dimConst n)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (dimConst_lt_top n).ne
    have hC_top : (dimConst n)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (dimConst_pos hn).ne'
    have hmul_lt : (dimConst n)⁻¹ * ENNReal.ofReal lam <
        (dimConst n)⁻¹ * ((volume (dyadicCube R k α))⁻¹ *
          ∫⁻ y in dyadicCube R k α, ENNReal.ofReal |f y|) := by
      have h2 := ENNReal.mul_lt_mul_left hC_pos hC_top havg_lt
      rwa [mul_comm _ (dimConst n)⁻¹, mul_comm _ (dimConst n)⁻¹] at h2
    exact lt_of_lt_of_le hmul_lt (maximal_ge_dyadic_avg hn hR f k α hxα)
  -- Step 4c: {x ∈ baseCube n R \ Ω | lam < g x} has measure 0 via dyadic L^1 convergence
  have houtside_zero : volume {x ∈ baseCube n R \ Ω | lam < g x} = 0 := by
    have hunion : {x ∈ baseCube n R \ Ω | lam < g x} =
        ⋃ m : ℕ, {x ∈ baseCube n R \ Ω | lam + 1 / ((m : ℝ) + 1) < g x} := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨hx, hlt⟩
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        exact ⟨m, hx, by linarith⟩
      · rintro ⟨m, hx, hlt⟩
        have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        exact ⟨hx, by linarith⟩
    rw [hunion]
    refine measure_iUnion_null fun m => ?_
    set A := {x ∈ baseCube n R \ Ω | lam + 1 / ((m : ℝ) + 1) < g x}
    set η : ℝ := 1 / ((m : ℝ) + 1)
    have hη_pos : 0 < η := by positivity
    have hA_sub_Q : A ⊆ baseCube n R := fun x hx => hx.1.1
    have hA_meas : MeasurableSet A :=
      ((measurableSet_baseCube n R).diff hΩ_meas).inter
        (measurableSet_lt measurable_const hg_meas)
    have hle : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal η * volume A ≤ ENNReal.ofReal δ := by
      intro δ hδ
      rcases dyadicAvg_tendsto_L1 hn hR hg_int hδ with ⟨k, hk⟩
      have hpt : ∀ x ∈ A, ENNReal.ofReal η ≤ ENNReal.ofReal |g x - dyadicAvg R k g x| := by
        intro x hx
        refine ENNReal.ofReal_le_ofReal ?_
        have hxQ : x ∈ baseCube n R := hx.1.1
        rw [← iUnion_dyadicCube hR k, mem_iUnion] at hxQ
        rcases hxQ with ⟨α, hxα⟩
        have hnotbad : ¬ Bad k α := fun hbad => hx.1.2 (hBad_sub_Ω k α hbad hxα)
        dsimp only [Bad] at hnotbad
        push Not at hnotbad
        have havg_le : dyadicAvg R k g x ≤ lam := by
          rw [dyadicAvg_eq_on_cube hR k g α hxα]
          have hv_pos : 0 < volume.real (dyadicCube R k α) :=
            ENNReal.toReal_pos (volume_dyadicCube_pos hR k α).ne'
              (volume_dyadicCube_lt_top R k α).ne
          have hsubQ : dyadicCube R k α ⊆ baseCube n R := by
            rw [← iUnion_dyadicCube hR k]; exact subset_iUnion _ α
          have hint_α : IntegrableOn g (dyadicCube R k α) volume := hg_int.mono_set hsubQ
          have heq_int : ENNReal.ofReal (∫ y in dyadicCube R k α, g y) =
              ∫⁻ y in dyadicCube R k α, ENNReal.ofReal (g y) :=
            ofReal_integral_eq_lintegral_ofReal hint_α (Eventually.of_forall hg_nn)
          have hle_real : ∫ y in dyadicCube R k α, g y ≤
              lam * volume.real (dyadicCube R k α) := by
            rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hlam_pos.le hv_pos.le), heq_int,
              ENNReal.ofReal_mul hlam_pos.le, Measure.real_def,
              ENNReal.ofReal_toReal (volume_dyadicCube_lt_top R k α).ne]
            exact hnotbad
          calc (volume.real (dyadicCube R k α))⁻¹ * ∫ y in dyadicCube R k α, g y
              ≤ (volume.real (dyadicCube R k α))⁻¹ * (lam * volume.real (dyadicCube R k α)) :=
                mul_le_mul_of_nonneg_left hle_real (inv_nonneg.mpr hv_pos.le)
            _ = lam := by field_simp [hv_pos.ne']
        have hgt : lam + η < g x := hx.2
        have : η ≤ g x - dyadicAvg R k g x := by linarith
        exact le_trans this (le_abs_self _)
      have hint_davg : IntegrableOn (dyadicAvg R k g) (baseCube n R) volume :=
        integrableOn_dyadicAvg R k g
      calc ENNReal.ofReal η * volume A
          = ∫⁻ _ in A, ENNReal.ofReal η := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in A, ENNReal.ofReal |g x - dyadicAvg R k g x| :=
            setLIntegral_mono' hA_meas hpt
        _ ≤ ∫⁻ x in baseCube n R, ENNReal.ofReal |g x - dyadicAvg R k g x| :=
            lintegral_mono_set hA_sub_Q
        _ = ENNReal.ofReal (∫ x in baseCube n R, |g x - dyadicAvg R k g x|) :=
            (ofReal_integral_eq_lintegral_ofReal (hg_int.sub hint_davg).abs
              (Eventually.of_forall fun _ => abs_nonneg _)).symm
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hk
    have hzero : ENNReal.ofReal η * volume A = 0 := by
      refine le_antisymm ?_ bot_le
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      by_cases hε_top : ε = ⊤
      · simp [hε_top]
      · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
        have := hle ε.toReal hε_pos
        rwa [ENNReal.ofReal_toReal hε_top] at this
    rcases mul_eq_zero.mp hzero with hη0 | hA0
    · exact absurd hη0 (ENNReal.ofReal_pos.mpr hη_pos).ne'
    · exact hA0
  -- Combine Step 4a, 4b, 4c
  have hsub_ae : ({x ∈ baseCube n R | lam < g x} : Set _) ≤ᵐ[volume] Ω := by
    change ∀ᵐ x ∂volume, x ∈ {x ∈ baseCube n R | lam < g x} → x ∈ Ω
    rw [ae_iff]
    refine measure_mono_null ?_ houtside_zero
    intro x hx
    simp only [Set.mem_ofPred_eq, Classical.not_imp] at hx
    exact ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩
  calc ∫⁻ x in {x ∈ baseCube n R | lam < g x}, ENNReal.ofReal (g x)
      ≤ ∫⁻ x in Ω, ENNReal.ofReal (g x) :=
        lintegral_mono' (Measure.restrict_mono_ae hsub_ae) le_rfl
    _ ≤ (2 : ENNReal) ^ n * ENNReal.ofReal lam * volume Ω := hΩ_int_le
    _ ≤ (2 : ENNReal) ^ n * ENNReal.ofReal lam *
          volume {x ∈ baseCube n R |
            (dimConst n)⁻¹ * ENNReal.ofReal lam < hardyLittlewoodMaximal f x} :=
        mul_le_mul' le_rfl (measure_mono hΩ_sub_Mf)

/-! ### Section 5: Layer-cake / Tonelli integration and main theorem -/

private lemma lintegral_log_deriv {t Λ u : ℝ} (ht : 0 ≤ t) (hΛ : 1 < Λ) (hu : Λ < u) :
    ∫⁻ lam in Set.Ioo Λ u, ENNReal.ofReal ((t + 1) * (Real.log lam) ^ t / lam) =
      ENNReal.ofReal ((Real.log u) ^ (t + 1) - (Real.log Λ) ^ (t + 1)) := by
  have hcont_Icc : ContinuousOn (fun lam => (t + 1) * (Real.log lam) ^ t / lam) (Set.Icc Λ u) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun x hx => by linarith [hx.1, hΛ])
    refine continuousOn_const.mul ?_
    refine ContinuousOn.rpow_const ?_ (fun x hx =>
      Or.inl (Real.log_pos (by linarith [hx.1, hΛ])).ne')
    exact Real.continuousOn_log.mono (fun x hx => by
      simp only [mem_compl_iff, mem_singleton_iff]; linarith [hx.1, hΛ])
  have hcont : ContinuousOn (fun lam => (t + 1) * (Real.log lam) ^ t / lam) (Set.uIcc Λ u) := by
    rwa [Set.uIcc_of_le hu.le]
  have hderiv : ∀ x ∈ Set.uIcc Λ u,
      HasDerivAt (fun lam => (Real.log lam) ^ (t + 1))
        ((t + 1) * (Real.log x) ^ t / x) x := by
    intro x hx
    rw [Set.uIcc_of_le hu.le] at hx
    have hx_gt1 : 1 < x := lt_of_lt_of_le hΛ hx.1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
    have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (by linarith)
    have h2 := h1.rpow_const (p := t + 1) (Or.inl hlog_pos.ne')
    convert h2 using 1
    rw [add_sub_cancel_right, div_eq_mul_inv]
    ring
  have hint_eq : ∫ lam in Λ..u, (t + 1) * (Real.log lam) ^ t / lam =
      (Real.log u) ^ (t + 1) - (Real.log Λ) ^ (t + 1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hnn : ∀ lam ∈ Set.Ioo Λ u, 0 ≤ (t + 1) * (Real.log lam) ^ t / lam := by
    intro lam hlam
    have hlog_pos : 0 < Real.log lam := Real.log_pos (lt_trans hΛ hlam.1)
    have hlam_pos : 0 < lam := lt_trans (lt_trans zero_lt_one hΛ) hlam.1
    positivity
  rw [← hint_eq, intervalIntegral.integral_of_le hu.le, integral_Ioc_eq_integral_Ioo]
  exact (ofReal_integral_eq_lintegral_ofReal
    (hcont_Icc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hnn))).symm

private lemma main_on_baseCube {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {R : ℝ} (hR : 0 < R)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : IntegrableOn f (baseCube n R) volume)
    (hMf : ∫⁻ x in baseCube n R, xLogPow t (hardyLittlewoodMaximal f x) ∂volume < ⊤) :
    ∫⁻ x in baseCube n R, xLogPow (1 + t) (ENNReal.ofReal |f x|) ∂volume < ⊤ := by
  let Q := baseCube n R
  have hQ_meas : MeasurableSet Q := measurableSet_baseCube n R
  have hQ_fin : volume Q < ⊤ := by
    rw [volume_baseCube R]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have hQ_pos : 0 < volume Q := by
    rw [volume_baseCube R]
    exact pos_iff_ne_zero.mpr (pow_ne_zero n (ENNReal.ofReal_pos.mpr (by linarith)).ne')
  -- Replace |f| by a measurable version g =ᵐ[volume.restrict Q] |f|
  let g_raw : EuclideanSpace ℝ (Fin n) → ℝ := fun x => |f x|
  have hg_aem : AEStronglyMeasurable g_raw (volume.restrict Q) := hf.abs.aestronglyMeasurable
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x => |hg_aem.mk g_raw x|
  have hg_meas : Measurable g := hg_aem.stronglyMeasurable_mk.measurable.abs
  have hg_nn : ∀ x, 0 ≤ g x := fun x => abs_nonneg _
  have hg_ae : ∀ᵐ x ∂(volume.restrict Q), g x = |f x| := by
    filter_upwards [hg_aem.ae_eq_mk] with x hx
    simp only [g, ← hx, g_raw, abs_abs]
  have hg_int : IntegrableOn g Q volume := Integrable.congr hf.abs (hg_ae.mono fun _ hx => hx.symm)
  -- Reduce goal to g
  suffices hgoal : ∫⁻ x in Q, xLogPow (1 + t) (ENNReal.ofReal (g x)) ∂volume < ⊤ by
    have heq : ∫⁻ x in Q, xLogPow (1 + t) (ENNReal.ofReal |f x|) ∂volume =
        ∫⁻ x in Q, xLogPow (1 + t) (ENNReal.ofReal (g x)) ∂volume :=
      lintegral_congr_ae (hg_ae.mono fun x hx => by dsimp only; rw [hx])
    rwa [heq]
  -- Define constants c_n and Λ
  let c_n : ℝ := (dimConst n).toReal⁻¹
  have hdim_real_pos : 0 < (dimConst n).toReal :=
    ENNReal.toReal_pos (dimConst_pos hn).ne' (dimConst_lt_top n).ne
  have hc_pos : 0 < c_n := inv_pos.mpr hdim_real_pos
  have hc_eq : ∀ lam : ℝ, 0 ≤ lam →
      ENNReal.ofReal (c_n * lam) = (dimConst n)⁻¹ * ENNReal.ofReal lam := by
    intro lam _
    rw [ENNReal.ofReal_mul hc_pos.le]
    congr 1
    dsimp only [c_n]
    rw [ENNReal.ofReal_inv_of_pos hdim_real_pos, ENNReal.ofReal_toReal (dimConst_lt_top n).ne]
  have hg_l1_lt_top : ∫⁻ x in Q, ENNReal.ofReal (g x) < ⊤ := by
    have := hg_int.2
    simpa only [HasFiniteIntegral, Real.enorm_eq_ofReal_abs, abs_of_nonneg (hg_nn _)] using this
  let avg_g : ℝ := (∫⁻ x in Q, ENNReal.ofReal (g x)).toReal / volume.real Q
  let Λ : ℝ := max (max 2 (avg_g + 1)) (Real.exp 1 / c_n + 1)
  have hΛ_ge2 : 2 ≤ Λ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hΛ_gt1 : 1 < Λ := by linarith
  have hΛ_pos : 0 < Λ := by linarith
  have hΛ_avg : avg_g + 1 ≤ Λ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hΛ_exp : Real.exp 1 / c_n + 1 ≤ Λ := le_max_right _ _
  have hcΛ_ge_e : Real.exp 1 ≤ c_n * Λ := by
    have : Real.exp 1 / c_n ≤ Λ := by linarith
    rwa [div_le_iff₀ hc_pos, mul_comm] at this
  have havg_bound : ∀ lam : ℝ, Λ < lam →
      ∫⁻ x in Q, ENNReal.ofReal (g x) ≤ ENNReal.ofReal lam * volume Q := by
    intro lam hlam
    have hvQ_pos : 0 < volume.real Q := ENNReal.toReal_pos hQ_pos.ne' hQ_fin.ne
    have h1 : (∫⁻ x in Q, ENNReal.ofReal (g x)).toReal ≤ lam * volume.real Q := by
      have : avg_g ≤ lam := by linarith
      rwa [div_le_iff₀ hvQ_pos] at this
    rw [← ENNReal.ofReal_toReal hg_l1_lt_top.ne, ← ENNReal.ofReal_toReal hQ_fin.ne,
      ← Measure.real_def, ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal h1
  -- Weight function w(λ) = (t + 1) * (log λ)^t / λ
  let w : ℝ → ENNReal := fun lam => ENNReal.ofReal ((t + 1) * (Real.log lam) ^ t / lam)
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (Real.measurable_log.pow_const t)).div measurable_id)
  -- Step 5a: Pointwise Stein inequality integrated over λ ∈ Ioi Λ
  have hstein_int :
      ∫⁻ lam in Set.Ioi Λ,
        (∫⁻ x in {x ∈ Q | lam < g x}, ENNReal.ofReal (g x)) * w lam ≤
      ∫⁻ lam in Set.Ioi Λ,
        ((2 : ENNReal) ^ n * ENNReal.ofReal lam *
          volume {x ∈ Q | ENNReal.ofReal (c_n * lam) < hardyLittlewoodMaximal f x}) *
          w lam := by
    refine setLIntegral_mono' measurableSet_Ioi fun lam hlam => ?_
    have hlam_pos : 0 < lam := lt_trans hΛ_pos hlam
    rw [hc_eq lam hlam_pos.le]
    exact mul_le_mul' (stein_reverse_weak_one_one hn hR f g hg_meas hg_nn hg_ae hg_int
      hlam_pos (havg_bound lam hlam)) le_rfl
  -- Step 5b: Evaluate LHS via Tonelli
  have hLHS :
      ∫⁻ x in {x ∈ Q | Λ < g x},
        ENNReal.ofReal (g x) *
          ENNReal.ofReal ((Real.log (g x)) ^ (t + 1) - (Real.log Λ) ^ (t + 1)) =
      ∫⁻ lam in Set.Ioi Λ,
        (∫⁻ x in {x ∈ Q | lam < g x}, ENNReal.ofReal (g x)) * w lam := by
    let F : EuclideanSpace ℝ (Fin n) → ℝ → ENNReal := fun x lam =>
      if lam < g x then ENNReal.ofReal (g x) * w lam else 0
    have hF_meas : Measurable (Function.uncurry F) := by
      refine Measurable.ite ?_
        ((ENNReal.measurable_ofReal.comp (hg_meas.comp measurable_fst)).mul
          (hw_meas.comp measurable_snd)) measurable_const
      exact measurableSet_lt measurable_snd (hg_meas.comp measurable_fst)
    have hswap := lintegral_lintegral_swap (μ := volume.restrict Q)
      (ν := volume.restrict (Set.Ioi Λ)) hF_meas.aemeasurable
    have h1 : ∫⁻ x in Q, ∫⁻ lam in Set.Ioi Λ, F x lam =
        ∫⁻ x in {x ∈ Q | Λ < g x},
          ENNReal.ofReal (g x) *
            ENNReal.ofReal ((Real.log (g x)) ^ (t + 1) - (Real.log Λ) ^ (t + 1)) := by
      have hm : MeasurableSet {x | Λ < g x} := measurableSet_lt measurable_const hg_meas
      have hrhs : ∫⁻ x in {x ∈ Q | Λ < g x},
            ENNReal.ofReal (g x) *
              ENNReal.ofReal ((Real.log (g x)) ^ (t + 1) - (Real.log Λ) ^ (t + 1)) =
          ∫⁻ x in Q, ({x | Λ < g x}).indicator (fun x =>
            ENNReal.ofReal (g x) *
              ENNReal.ofReal ((Real.log (g x)) ^ (t + 1) - (Real.log Λ) ^ (t + 1))) x := by
        rw [lintegral_indicator hm, Measure.restrict_restrict hm, inter_comm]
        rfl
      rw [hrhs]
      refine lintegral_congr fun x => ?_
      by_cases hx : Λ < g x
      · rw [Set.indicator_of_mem (show x ∈ {x | Λ < g x} from hx)]
        have hinner : ∫⁻ lam in Set.Ioi Λ, F x lam =
            ∫⁻ lam in Set.Ioo Λ (g x), ENNReal.ofReal (g x) * w lam := by
          have : ∫⁻ lam in Set.Ioi Λ, F x lam =
              ∫⁻ lam in Set.Ioi Λ, (Set.Iio (g x)).indicator
                (fun lam => ENNReal.ofReal (g x) * w lam) lam := by
            refine lintegral_congr fun lam => ?_
            by_cases hlt : lam < g x <;> simp [F, hlt]
          rw [this, lintegral_indicator measurableSet_Iio,
            Measure.restrict_restrict measurableSet_Iio, inter_comm, Set.Ioi_inter_Iio]
        rw [hinner, lintegral_const_mul _ hw_meas, lintegral_log_deriv ht hΛ_gt1 hx]
      · rw [Set.indicator_of_notMem (show x ∉ {x | Λ < g x} from hx)]
        have : ∀ lam ∈ Set.Ioi Λ, F x lam = 0 := fun lam hlam => by
          have : ¬ lam < g x := by linarith [Set.mem_Ioi.mp hlam, not_lt.mp hx]
          simp [F, this]
        exact setLIntegral_eq_zero measurableSet_Ioi this
    have h2 : ∫⁻ lam in Set.Ioi Λ, ∫⁻ x in Q, F x lam =
        ∫⁻ lam in Set.Ioi Λ,
          (∫⁻ x in {x ∈ Q | lam < g x}, ENNReal.ofReal (g x)) * w lam := by
      refine lintegral_congr fun lam => ?_
      have hm : MeasurableSet {x | lam < g x} := measurableSet_lt measurable_const hg_meas
      have hinner : ∫⁻ x in Q, F x lam =
          ∫⁻ x in {x ∈ Q | lam < g x}, ENNReal.ofReal (g x) * w lam := by
        have : ∫⁻ x in Q, F x lam =
            ∫⁻ x in Q, ({x | lam < g x}).indicator
              (fun x => ENNReal.ofReal (g x) * w lam) x := by
          refine lintegral_congr fun x => ?_
          by_cases hlt : lam < g x <;> simp [F, hlt]
        rw [this, lintegral_indicator hm, Measure.restrict_restrict hm, inter_comm]
        rfl
      rw [hinner, lintegral_mul_const (w lam)
        (show Measurable (fun x => ENNReal.ofReal (g x)) from ENNReal.measurable_ofReal.comp hg_meas)]
    rw [← h1, hswap, h2]
  -- Step 5c: Upper bound RHS via Tonelli
  let K_c : ℝ := c_n⁻¹ * (1 + |Real.log c_n|) ^ t
  have hK_c_nn : 0 ≤ K_c := by positivity
  have hRHS_lt_top :
      ∫⁻ lam in Set.Ioi Λ,
        ((2 : ENNReal) ^ n * ENNReal.ofReal lam *
          volume {x ∈ Q | ENNReal.ofReal (c_n * lam) < hardyLittlewoodMaximal f x}) *
          w lam < ⊤ := by
    have hMf_meas : Measurable (hardyLittlewoodMaximal f) :=
      measurable_hardyLittlewoodMaximal hn f
    have hsimp :
        ∫⁻ lam in Set.Ioi Λ,
          ((2 : ENNReal) ^ n * ENNReal.ofReal lam *
            volume {x ∈ Q | ENNReal.ofReal (c_n * lam) < hardyLittlewoodMaximal f x}) *
            w lam =
        (2 : ENNReal) ^ n * ENNReal.ofReal (t + 1) *
          ∫⁻ lam in Set.Ioi Λ,
            volume {x ∈ Q | ENNReal.ofReal (c_n * lam) < hardyLittlewoodMaximal f x} *
              ENNReal.ofReal ((Real.log lam) ^ t) := by
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp))
        ENNReal.ofReal_ne_top)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun lam hlam => ?_
      have hlam_pos : 0 < lam := lt_trans hΛ_pos hlam
      have hcancel : ENNReal.ofReal lam * w lam =
          ENNReal.ofReal (t + 1) * ENNReal.ofReal ((Real.log lam) ^ t) := by
        dsimp only [w]
        rw [← ENNReal.ofReal_mul hlam_pos.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hlam_pos.ne']
      calc ((2 : ENNReal) ^ n * ENNReal.ofReal lam *
              volume {x ∈ Q | ENNReal.ofReal (c_n * lam) < hardyLittlewoodMaximal f x}) * w lam
          = (2 : ENNReal) ^ n *
              volume {x ∈ Q | ENNReal.ofReal (c_n * lam) < hardyLittlewoodMaximal f x} *
              (ENNReal.ofReal lam * w lam) := by ring
        _ = (2 : ENNReal) ^ n *
              volume {x ∈ Q | ENNReal.ofReal (c_n * lam) < hardyLittlewoodMaximal f x} *
              (ENNReal.ofReal (t + 1) * ENNReal.ofReal ((Real.log lam) ^ t)) := by rw [hcancel]
        _ = (2 : ENNReal) ^ n * ENNReal.ofReal (t + 1) *
              (volume {x ∈ Q | ENNReal.ofReal (c_n * lam) < hardyLittlewoodMaximal f x} *
                ENNReal.ofReal ((Real.log lam) ^ t)) := by ring
    rw [hsimp]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp))
      ENNReal.ofReal_lt_top) ?_
    let G : EuclideanSpace ℝ (Fin n) → ℝ → ENNReal := fun x lam =>
      if ENNReal.ofReal (c_n * lam) < hardyLittlewoodMaximal f x then
        ENNReal.ofReal ((Real.log lam) ^ t)
      else 0
    have hG_meas : Measurable (Function.uncurry G) := by
      refine Measurable.ite ?_
        (ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp measurable_snd).pow_const t))
        measurable_const
      exact measurableSet_lt
        (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_snd))
        (hMf_meas.comp measurable_fst)
    have hswap := lintegral_lintegral_swap (μ := volume.restrict Q)
      (ν := volume.restrict (Set.Ioi Λ)) hG_meas.aemeasurable
    have hG1 : ∫⁻ lam in Set.Ioi Λ, ∫⁻ x in Q, G x lam =
        ∫⁻ lam in Set.Ioi Λ,
          volume {x ∈ Q | ENNReal.ofReal (c_n * lam) < hardyLittlewoodMaximal f x} *
            ENNReal.ofReal ((Real.log lam) ^ t) := by
      refine lintegral_congr fun lam => ?_
      have hm : MeasurableSet {x | ENNReal.ofReal (c_n * lam) < hardyLittlewoodMaximal f x} :=
        measurableSet_lt measurable_const hMf_meas
      have : ∫⁻ x in Q, G x lam =
          ∫⁻ _ in {x ∈ Q | ENNReal.ofReal (c_n * lam) < hardyLittlewoodMaximal f x},
            ENNReal.ofReal ((Real.log lam) ^ t) := by
        have h1 : ∫⁻ x in Q, G x lam =
            ∫⁻ x in Q, ({x | ENNReal.ofReal (c_n * lam) < hardyLittlewoodMaximal f x}).indicator
              (fun _ => ENNReal.ofReal ((Real.log lam) ^ t)) x := by
          refine lintegral_congr fun x => ?_
          by_cases hlt : ENNReal.ofReal (c_n * lam) < hardyLittlewoodMaximal f x <;> simp [G, hlt]
        rw [h1, lintegral_indicator hm, Measure.restrict_restrict hm, inter_comm]
        rfl
      rw [this, setLIntegral_const, mul_comm]
    rw [← hG1, ← hswap]
    have hinner_le : ∀ x, ∫⁻ lam in Set.Ioi Λ, G x lam ≤
        ENNReal.ofReal K_c * xLogPow t (hardyLittlewoodMaximal f x) := by
      intro x
      set u := hardyLittlewoodMaximal f x
      by_cases hu_top : u = ⊤
      · unfold xLogPow
        simp only [hu_top, ↓reduceIte]
        have hKc_pos : 0 < ENNReal.ofReal K_c := by
          refine ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hc_pos) ?_)
          exact Real.rpow_pos_of_pos (by linarith [abs_nonneg (Real.log c_n)]) t
        rw [ENNReal.mul_top hKc_pos.ne']
        exact le_top
      · by_cases hu_le : u ≤ ENNReal.ofReal (c_n * Λ)
        · have hzero : ∀ lam ∈ Set.Ioi Λ, G x lam = 0 := by
            intro lam hlam
            have hnot : ¬ ENNReal.ofReal (c_n * lam) < u := by
              refine not_lt_of_ge (le_trans hu_le (ENNReal.ofReal_le_ofReal ?_))
              exact mul_le_mul_of_nonneg_left (Set.mem_Ioi.mp hlam).le hc_pos.le
            simp [G, u, hnot]
          rw [setLIntegral_eq_zero measurableSet_Ioi hzero]
          exact bot_le
        · push Not at hu_le
          set y : ℝ := u.toReal
          have hy_eq : ENNReal.ofReal y = u := ENNReal.ofReal_toReal hu_top
          have hy_gt : c_n * Λ < y := by
            rw [← hy_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hc_pos.le hΛ_pos.le)]
              at hu_le
            exact hu_le
          have hy_ge_e : Real.exp 1 ≤ y := le_trans hcΛ_ge_e hy_gt.le
          have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy_ge_e
          have hlog_y_ge1 : 1 ≤ Real.log y := by
            rw [← Real.log_exp 1]
            exact Real.log_le_log (Real.exp_pos 1) hy_ge_e
          have hsub : {lam ∈ Set.Ioi Λ | ENNReal.ofReal (c_n * lam) < u} ⊆
              Set.Ioo Λ (y / c_n) := by
            intro lam ⟨hlam, hlt⟩
            refine ⟨hlam, ?_⟩
            rw [lt_div_iff₀ hc_pos, mul_comm]
            have hnn : 0 ≤ c_n * lam := mul_nonneg hc_pos.le (lt_trans hΛ_pos hlam).le
            rwa [← hy_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnn] at hlt
          have hle_const : ∀ lam ∈ Set.Ioo Λ (y / c_n),
              ENNReal.ofReal ((Real.log lam) ^ t) ≤ ENNReal.ofReal ((Real.log (y / c_n)) ^ t) := by
            intro lam hlam
            refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
              (Real.log_nonneg (by linarith [hlam.1]))
              (Real.log_le_log (lt_trans hΛ_pos hlam.1) hlam.2.le) ht)
          have hG_bound : ∫⁻ lam in Set.Ioi Λ, G x lam ≤
              ENNReal.ofReal (y / c_n) * ENNReal.ofReal ((Real.log (y / c_n)) ^ t) := by
            have h1 : ∫⁻ lam in Set.Ioi Λ, G x lam =
                ∫⁻ lam in {lam ∈ Set.Ioi Λ | ENNReal.ofReal (c_n * lam) < u},
                  ENNReal.ofReal ((Real.log lam) ^ t) := by
              have hm : MeasurableSet {lam : ℝ | ENNReal.ofReal (c_n * lam) < u} :=
                measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id))
                  measurable_const
              have : ∫⁻ lam in Set.Ioi Λ, G x lam =
                  ∫⁻ lam in Set.Ioi Λ, ({lam : ℝ | ENNReal.ofReal (c_n * lam) < u}).indicator
                    (fun lam => ENNReal.ofReal ((Real.log lam) ^ t)) lam := by
                refine lintegral_congr fun lam => ?_
                by_cases hlt : ENNReal.ofReal (c_n * lam) < u <;> simp [G, u, hlt]
              rw [this, lintegral_indicator hm, Measure.restrict_restrict hm, inter_comm]
              rfl
            rw [h1]
            calc ∫⁻ lam in {lam ∈ Set.Ioi Λ | ENNReal.ofReal (c_n * lam) < u},
                    ENNReal.ofReal ((Real.log lam) ^ t)
                ≤ ∫⁻ lam in Set.Ioo Λ (y / c_n), ENNReal.ofReal ((Real.log lam) ^ t) :=
                  lintegral_mono_set hsub
              _ ≤ ∫⁻ _ in Set.Ioo Λ (y / c_n), ENNReal.ofReal ((Real.log (y / c_n)) ^ t) :=
                  setLIntegral_mono' measurableSet_Ioo hle_const
              _ = ENNReal.ofReal ((Real.log (y / c_n)) ^ t) * volume (Set.Ioo Λ (y / c_n)) := by
                  rw [setLIntegral_const]
              _ ≤ ENNReal.ofReal ((Real.log (y / c_n)) ^ t) * ENNReal.ofReal (y / c_n) := by
                  rw [Real.volume_Ioo]
                  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
              _ = ENNReal.ofReal (y / c_n) * ENNReal.ofReal ((Real.log (y / c_n)) ^ t) :=
                  mul_comm _ _
          have hlog_div : Real.log (y / c_n) ≤ (1 + |Real.log c_n|) * Real.log y := by
            rw [Real.log_div hy_pos.ne' hc_pos.ne']
            have hneg : -Real.log c_n ≤ |Real.log c_n| := neg_le_abs _
            have habs_nn : 0 ≤ |Real.log c_n| := abs_nonneg _
            nlinarith
          have hlog_div_nn : 0 ≤ Real.log (y / c_n) :=
            Real.log_nonneg (by
              have : Λ < y / c_n := (lt_div_iff₀ hc_pos).mpr (by linarith)
              linarith)
          have hpow_le : (Real.log (y / c_n)) ^ t ≤
              (1 + |Real.log c_n|) ^ t * (Real.log y) ^ t := by
            rw [← Real.mul_rpow (by linarith [abs_nonneg (Real.log c_n)]) (by linarith)]
            exact Real.rpow_le_rpow hlog_div_nn hlog_div ht
          calc ∫⁻ lam in Set.Ioi Λ, G x lam
              ≤ ENNReal.ofReal (y / c_n) * ENNReal.ofReal ((Real.log (y / c_n)) ^ t) := hG_bound
            _ = ENNReal.ofReal ((y / c_n) * (Real.log (y / c_n)) ^ t) :=
                (ENNReal.ofReal_mul (div_nonneg hy_pos.le hc_pos.le)).symm
            _ ≤ ENNReal.ofReal (K_c * (y * (Real.log y) ^ t)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have : (y / c_n) * (Real.log (y / c_n)) ^ t ≤
                    (y / c_n) * ((1 + |Real.log c_n|) ^ t * (Real.log y) ^ t) :=
                  mul_le_mul_of_nonneg_left hpow_le (div_nonneg hy_pos.le hc_pos.le)
                calc (y / c_n) * (Real.log (y / c_n)) ^ t
                    ≤ (y / c_n) * ((1 + |Real.log c_n|) ^ t * (Real.log y) ^ t) := this
                  _ = K_c * (y * (Real.log y) ^ t) := by
                      dsimp only [K_c]; ring
            _ = ENNReal.ofReal K_c * (u * ENNReal.ofReal ((max 0 (Real.log y)) ^ t)) := by
                rw [max_eq_right (by linarith : 0 ≤ Real.log y),
                  ENNReal.ofReal_mul hK_c_nn,
                  ENNReal.ofReal_mul hy_pos.le, hy_eq]
            _ = ENNReal.ofReal K_c * xLogPow t u := by
                unfold xLogPow
                simp only [hu_top, ↓reduceIte, y]
    calc ∫⁻ x in Q, ∫⁻ lam in Set.Ioi Λ, G x lam
        ≤ ∫⁻ x in Q, ENNReal.ofReal K_c * xLogPow t (hardyLittlewoodMaximal f x) :=
          lintegral_mono hinner_le
      _ = ENNReal.ofReal K_c * ∫⁻ x in Q, xLogPow t (hardyLittlewoodMaximal f x) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMf
  -- Step 5d: Deduce ∫_{Q ∩ {g > Λ}} xLogPow (1 + t) (ofReal (g x)) < ⊤
  have hLHS_lt_top :
      ∫⁻ x in {x ∈ Q | Λ < g x},
        ENNReal.ofReal (g x) *
          ENNReal.ofReal ((Real.log (g x)) ^ (t + 1) - (Real.log Λ) ^ (t + 1)) < ⊤ :=
    lt_of_le_of_lt (hLHS.trans_le hstein_int) hRHS_lt_top
  have hhigh_lt_top :
      ∫⁻ x in {x ∈ Q | Λ < g x}, xLogPow (1 + t) (ENNReal.ofReal (g x)) < ⊤ := by
    have hpt : ∀ x ∈ {x ∈ Q | Λ < g x},
        xLogPow (1 + t) (ENNReal.ofReal (g x)) ≤
          ENNReal.ofReal (g x) *
            ENNReal.ofReal ((Real.log (g x)) ^ (t + 1) - (Real.log Λ) ^ (t + 1)) +
          ENNReal.ofReal ((Real.log Λ) ^ (t + 1)) * ENNReal.ofReal (g x) := by
      intro x hx
      have hgx : Λ < g x := hx.2
      have hgx_pos : 0 < g x := lt_trans hΛ_pos hgx
      have hlog_gx : 0 < Real.log (g x) := Real.log_pos (lt_trans hΛ_gt1 hgx)
      have hlog_Λ : 0 < Real.log Λ := Real.log_pos hΛ_gt1
      have hle_pow : (Real.log Λ) ^ (t + 1) ≤ (Real.log (g x)) ^ (t + 1) :=
        Real.rpow_le_rpow hlog_Λ.le (Real.log_le_log hΛ_pos hgx.le) (by linarith)
      unfold xLogPow
      simp only [ENNReal.ofReal_ne_top, ↓reduceIte, ENNReal.toReal_ofReal hgx_pos.le,
        max_eq_right hlog_gx.le, add_comm 1 t]
      rw [mul_comm (ENNReal.ofReal ((Real.log Λ) ^ (t + 1))), ← mul_add,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hle_pow) (Real.rpow_nonneg hlog_Λ.le _),
        sub_add_cancel]
    have hmeas_high : MeasurableSet {x ∈ Q | Λ < g x} :=
      hQ_meas.inter (measurableSet_lt measurable_const hg_meas)
    have h1 := setLIntegral_mono' (μ := volume) hmeas_high hpt
    have h2 : ∫⁻ x in {x ∈ Q | Λ < g x},
        (ENNReal.ofReal (g x) *
          ENNReal.ofReal ((Real.log (g x)) ^ (t + 1) - (Real.log Λ) ^ (t + 1)) +
        ENNReal.ofReal ((Real.log Λ) ^ (t + 1)) * ENNReal.ofReal (g x)) =
        (∫⁻ x in {x ∈ Q | Λ < g x},
          ENNReal.ofReal (g x) *
            ENNReal.ofReal ((Real.log (g x)) ^ (t + 1) - (Real.log Λ) ^ (t + 1))) +
        ENNReal.ofReal ((Real.log Λ) ^ (t + 1)) *
          ∫⁻ x in {x ∈ Q | Λ < g x}, ENNReal.ofReal (g x) := by
      rw [lintegral_add_left' (by
        exact ((ENNReal.measurable_ofReal.comp hg_meas).mul
          (ENNReal.measurable_ofReal.comp
            (((Real.measurable_log.comp hg_meas).pow_const (t + 1)).sub measurable_const))).aemeasurable),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hg_l1 : ∫⁻ x in {x ∈ Q | Λ < g x}, ENNReal.ofReal (g x) < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_set fun _ hx => hx.1) hg_l1_lt_top
    refine lt_of_le_of_lt (h1.trans_eq h2) ?_
    exact ENNReal.add_lt_top.mpr ⟨hLHS_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_l1⟩
  -- Step 5e: Bound ∫_{Q ∩ {g ≤ Λ}} xLogPow (1 + t) (ofReal (g x)) < ⊤ and sum
  have hlow_lt_top :
      ∫⁻ x in {x ∈ Q | g x ≤ Λ}, xLogPow (1 + t) (ENNReal.ofReal (g x)) < ⊤ := by
    have hmeas_low : MeasurableSet {x ∈ Q | g x ≤ Λ} :=
      hQ_meas.inter (measurableSet_le hg_meas measurable_const)
    calc ∫⁻ x in {x ∈ Q | g x ≤ Λ}, xLogPow (1 + t) (ENNReal.ofReal (g x))
        ≤ ∫⁻ _ in {x ∈ Q | g x ≤ Λ}, xLogPow (1 + t) (ENNReal.ofReal Λ) :=
          setLIntegral_mono' hmeas_low fun x hx =>
            xLogPow_mono (by linarith) (ENNReal.ofReal_le_ofReal hx.2)
      _ = xLogPow (1 + t) (ENNReal.ofReal Λ) * volume {x ∈ Q | g x ≤ Λ} := by
          rw [setLIntegral_const]
      _ ≤ xLogPow (1 + t) (ENNReal.ofReal Λ) * volume Q :=
          mul_le_mul' le_rfl (measure_mono fun _ hx => hx.1)
      _ < ⊤ := ENNReal.mul_lt_top (xLogPow_lt_top_of_ne_top ENNReal.ofReal_ne_top) hQ_fin
  have hsplit : Q = {x ∈ Q | Λ < g x} ∪ {x ∈ Q | g x ≤ Λ} := by
    ext x
    simp only [mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hx
      rcases lt_or_ge Λ (g x) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hunion_le := lintegral_union_le (μ := volume)
    (f := fun x => xLogPow (1 + t) (ENNReal.ofReal (g x)))
    {x ∈ Q | Λ < g x} {x ∈ Q | g x ≤ Λ}
  rw [← hsplit] at hunion_le
  exact lt_of_le_of_lt hunion_le (ENNReal.add_lt_top.mpr ⟨hhigh_lt_top, hlow_lt_top⟩)

end OMA.P_mo_421597

theorem OMA.solution : type_of% @OMA.S_mo_421597.main := by
  intro n hn t ht f hf_loc hMf K hK
  rcases hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n)) with ⟨R₀, hR₀⟩
  set R : ℝ := max 1 (R₀ + 1)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_sub : K ⊆ OMA.P_mo_421597.baseCube n R := by
    intro x hx i
    have hnorm : ‖x‖ ≤ R₀ := by
      have := hR₀ hx
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hcoord : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
    have habs : |x i| < R := by
      have : R₀ + 1 ≤ R := le_max_right _ _
      linarith
    exact ⟨by linarith [(abs_lt.mp habs).1], (abs_lt.mp habs).2⟩
  have hclosed_comp : IsCompact (OMA.P_mo_421597.closedCube n R) :=
    OMA.P_mo_421597.isCompact_closedCube n R
  have hf_Q : MeasureTheory.IntegrableOn f (OMA.P_mo_421597.baseCube n R) MeasureTheory.volume :=
    (hf_loc.integrableOn_isCompact hclosed_comp).mono_set
      (OMA.P_mo_421597.baseCube_subset_closedCube n R)
  have hMf_Q : ∫⁻ x in OMA.P_mo_421597.baseCube n R,
      OMA.S_mo_421597.xLogPow t (OMA.S_mo_421597.hardyLittlewoodMaximal f x)
        ∂MeasureTheory.volume < ⊤ :=
    lt_of_le_of_lt
      (MeasureTheory.lintegral_mono_set (OMA.P_mo_421597.baseCube_subset_closedCube n R))
      (hMf _ hclosed_comp)
  exact lt_of_le_of_lt (MeasureTheory.lintegral_mono_set hK_sub)
    (OMA.P_mo_421597.main_on_baseCube hn ht hR f hf_Q hMf_Q)
