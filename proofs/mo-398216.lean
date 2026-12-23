import OMAStatements.S_mo_398216
import Mathlib

open OMA.S_mo_398216 MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
noncomputable section
namespace OMA.Marginal398216
private theorem gamma_eq {z : ℝ} (hz : 0 < z) : eulerGamma z = Real.Gamma z := by
  rw [eulerGamma, ← Real.volume_eq_stieltjes_id, Real.Gamma_eq_integral hz]
  have h (x : ℝ) : gammaIntegrand z x = ENNReal.ofReal (Real.exp (-x) * x ^ (z - 1)) := by
    unfold gammaIntegrand
    rw [mul_comm]
  simp only [h]
  symm
  apply integral_eq_lintegral_of_nonneg_ae
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hx) _)
  · exact ((Real.GammaIntegral_convergent hz).aestronglyMeasurable)

private theorem factor_pos {q : ℕ} {n : ℝ}
    {W : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ}
    (hn : (q : ℝ) < n) (hW : W.PosDef) : 0 < densityFactor n W := by
  unfold densityFactor multiGamma
  apply div_pos (Real.rpow_pos_of_pos hW.det_pos _)
  refine mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) ?_)
  apply Finset.prod_pos
  intro i _
  have hi : (i.val : ℝ) ≤ q := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have hz : 0 < n / 2 - (i.val : ℝ) / 2 := by linarith
  rw [gamma_eq hz]
  exact Real.Gamma_pos_of_pos hz

open Classical in
private theorem empty_case (n a : ℝ) (b : Fin 0 → ℝ)
    (W : Matrix (Unit ⊕ Fin 0) (Unit ⊕ Fin 0) ℝ) (ha : 0 < a) :
    (∫⁻ c : BlockEntries 0 → ℝ,
      if (scaleMatrix a b c).PosDef then ENNReal.ofReal (density n W (scaleMatrix a b c))
      else 0 ∂blockLebesgue 0) = ENNReal.ofReal (density n W (scaleMatrix a b 0)) := by
  classical
  let : IsEmpty (BlockEntries 0) := ⟨fun i => Fin.elim0 i.1.1⟩
  let : Unique (BlockEntries 0 → ℝ) := ⟨⟨0⟩, fun x => funext fun i => isEmptyElim i⟩
  have hm : blockLebesgue 0 univ = 1 := Measure.pi_empty_univ _
  have hD : scaleMatrix a b 0 = Matrix.diagonal (fun _ => a) := by
    ext (i | i) (j | j)
    · cases i; cases j; simp [scaleMatrix]
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i
  rw [lintegral_unique, hm, mul_one]
  change (if (scaleMatrix a b 0).PosDef then _ else _) = _
  have hp : (scaleMatrix a b 0).PosDef := by rw [hD]; exact Matrix.posDef_diagonal_iff.mpr (fun _ => ha)
  rw [if_pos hp]
  rfl

private theorem near_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ι → ℝ) (m : ℝ) (hm : 0 < m) (hd : ∀ i, m ≤ d i) :
    ∀ᶠ A : Matrix ι ι ℝ in 𝓝 (Matrix.diagonal d),
      A.IsHermitian → A.PosDef := by
  let N : ℝ := Fintype.card ι
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  let e := m / (2 * N ^ 2)
  have he : 0 < e := by dsimp [e]; positivity
  have hme : e * N ^ 2 = m / 2 := by dsimp [e]; field_simp
  have H : ∀ᶠ A : Matrix ι ι ℝ in 𝓝 (Matrix.diagonal d),
      ∀ i j, |A i j - Matrix.diagonal d i j| < e := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hc : Continuous fun A : Matrix ι ι ℝ => A i j := continuous_apply_apply i j
    have hh := hc.continuousAt.eventually (Metric.ball_mem_nhds (Matrix.diagonal d i j) he)
    simpa [Metric.mem_ball, Real.dist_eq] using hh
  filter_upwards [H] with A hdist
  intro hHerm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm (fun {x} hx => ?_)
  let S := ∑ i, (x i)^2
  have hs : 0 < S := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    unfold S
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
  have hxi (i : ι) : x i ^ 2 ≤ S :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hab (i j : ι) : |x i * x j| ≤ S := by
    rw [abs_le]
    constructor <;> nlinarith [hxi i, hxi j, sq_nonneg (x i + x j), sq_nonneg (x i - x j)]
  have herr (i j : ι) :
      -(e * S) ≤ x i * ((A i j - Matrix.diagonal d i j) * x j) := by
    have h := mul_le_mul (hdist i j).le (hab i j) (abs_nonneg _) he.le
    rw [← abs_mul] at h
    have eq : (A i j - Matrix.diagonal d i j) * (x i * x j) =
        x i * ((A i j - Matrix.diagonal d i j) * x j) := by ring
    exact (abs_le.mp (eq ▸ h)).1
  have hsum : ∑ i, ∑ j, -(e * S) ≤
      ∑ i, ∑ j, x i * ((A i j - Matrix.diagonal d i j) * x j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => herr i j
  have hconst : (∑ _ : ι, ∑ _ : ι, -(e * S)) = -(m / 2 * S) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      N * (N * -(e * S)) = -(e * N ^ 2 * S) := by ring
      _ = _ := by rw [hme]
  rw [hconst] at hsum
  have hdiag : m * S ≤ ∑ i, ∑ j, x i * (Matrix.diagonal d i j * x j) := by
    simp only [Matrix.diagonal_apply, mul_ite, ite_mul, zero_mul, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    unfold S
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      calc m * x i ^ 2 ≤ d i * x i ^ 2 := mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)
           _ = _ := by ring
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hsplit : (∑ i, ∑ j, x i * ((A i j - Matrix.diagonal d i j) * x j)) +
      (∑ i, ∑ j, x i * (Matrix.diagonal d i j * x j)) =
      ∑ i, ∑ j, x i * (A i j * x j) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← hsplit]
  linarith [mul_pos hm hs]

private def dia (q : ℕ) (s : ℝ) : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => s))

private def center {q : ℕ} (i : BlockEntries q) : ℝ :=
  if i.1.1 = i.1.2 then 1 else 0

private theorem scale_center {q : ℕ} (a : ℝ) :
    scaleMatrix a (0 : Fin q → ℝ) center =
      Matrix.diagonal (Sum.elim (fun _ : Unit => a) (fun _ : Fin q => 1)) := by
  ext (i | i) (j | j)
  · cases i; cases j; simp [scaleMatrix]
  · simp [scaleMatrix]
  · simp [scaleMatrix]
  · by_cases h : i = j
    · subst j; simp [scaleMatrix, symmetricBlock, center]
    · simp [scaleMatrix, symmetricBlock, center, h, Ne.symm h]

private theorem scale_herm {q : ℕ} (a : ℝ) (b : Fin q → ℝ) (c : BlockEntries q → ℝ) :
    (scaleMatrix a b c).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext (i | i) (j | j)
  · simp [scaleMatrix]
  · simp [scaleMatrix]
  · simp [scaleMatrix]
  · by_cases h : i = j
    · subst j; rfl
    · by_cases h' : i ≤ j
      · have hj : ¬ j ≤ i := fun hj => h (le_antisymm h' hj)
        simp [scaleMatrix, symmetricBlock, h', hj]
      · simp [scaleMatrix, symmetricBlock, h', le_of_not_ge h']

private theorem det_dia (q : ℕ) (s : ℝ) : (dia q s).det = s ^ q := by
  simp [dia, Matrix.det_diagonal, Fintype.prod_sum_type]

private theorem inv_dia (q : ℕ) (s : ℝ) (hs : s ≠ 0) : (dia q s)⁻¹ = dia q s⁻¹ := by
  apply Matrix.inv_eq_left_inv
  unfold dia
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  cases i <;> simp [hs]

private theorem scale_eq {q : ℕ} (a : ℝ) (b : Fin q → ℝ) (s : ℝ) (hs : s ≠ 0)
    (c : BlockEntries q → ℝ) :
    scaleMatrix a b c =
      dia q s⁻¹ * scaleMatrix a (fun i => s * b i) (fun i => s ^ 2 * c i) * dia q s⁻¹ := by
  ext (i | i) (j | j) <;>
    simp [dia, Matrix.diagonal_mul, Matrix.mul_diagonal, scaleMatrix, symmetricBlock]
  · field_simp
  · field_simp
  · split <;> field_simp

private theorem scale_rescale {q : ℕ} (a : ℝ) (b : Fin q → ℝ) (s : ℝ) (hs : 0 < s)
    (c : BlockEntries q → ℝ) :
    let M := scaleMatrix a (fun i => s * b i) (fun i => s ^ 2 * c i)
    let V := scaleMatrix a b c
    (M.PosDef → V.PosDef) ∧ V.det = M.det * (s⁻¹ ^ 2) ^ q ∧
      V⁻¹ = dia q s * M⁻¹ * dia q s := by
  dsimp only
  rw [scale_eq a b s hs.ne' c]
  refine ⟨?_, ?_, ?_⟩
  · intro hM
    have hD : (dia q s⁻¹).PosDef := Matrix.posDef_diagonal_iff.mpr
      (fun i => by cases i <;> simp [inv_pos.mpr hs])
    have hstar : (dia q s⁻¹)ᴴ = dia q s⁻¹ := by simp [dia]
    simpa only [hstar] using
      hM.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_det_ne_zero hD.det_pos.ne')
  · rw [Matrix.det_mul, Matrix.det_mul, det_dia, mul_comm (s⁻¹ ^ q), mul_assoc,
        ← mul_pow, ← pow_two]
  · simp only [Matrix.mul_inv_rev, inv_dia q s⁻¹ (inv_ne_zero hs.ne'), inv_inv, Matrix.mul_assoc]

private theorem local_bounds {q : ℕ} (a : ℝ) (ha : 0 < a) (b : Fin q → ℝ)
    (W : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ) :
    ∃ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (s : ℝ) (u : BlockEntries q → ℝ),
      |s| < ε → (∀ i, |u i - center i| < ε) →
      let M := scaleMatrix a (fun i => s * b i) u
      M.PosDef ∧ M.det ≤ K ∧ (dia q s * M⁻¹ * dia q s * W).trace ≤ K := by
  let M := fun p : ℝ × (BlockEntries q → ℝ) => scaleMatrix a (fun i => p.1 * b i) p.2
  let p₀ : ℝ × (BlockEntries q → ℝ) := (0, center)
  let d : Unit ⊕ Fin q → ℝ := Sum.elim (fun _ => a) (fun _ => 1)
  have hc : Continuous M := by
    apply continuous_matrix
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · simpa [M, scaleMatrix] using (continuous_const : Continuous fun _ : ℝ × (BlockEntries q → ℝ) => a)
    · simpa [M, scaleMatrix] using continuous_fst.mul_const (b j)
    · simpa [M, scaleMatrix] using continuous_fst.mul_const (b i)
    · by_cases h : i ≤ j
      · simp only [M, scaleMatrix, Matrix.fromBlocks_apply₂₂, symmetricBlock, Matrix.of_apply, dif_pos h]
        fun_prop
      · simp only [M, scaleMatrix, Matrix.fromBlocks_apply₂₂, symmetricBlock, Matrix.of_apply, dif_neg h]
        fun_prop
  have hc₀ : M p₀ = Matrix.diagonal d := by
    simp only [M, p₀, zero_mul]
    exact scale_center a
  have hp₀ : (M p₀).PosDef := by
    rw [hc₀]
    exact Matrix.posDef_diagonal_iff.mpr (fun i => by cases i <;> simp [d, ha])
  have hp : ∀ᶠ p in 𝓝 p₀, (M p).PosDef := by
    have H := near_diagonal d (min a 1) (lt_min ha zero_lt_one)
      (fun i => by cases i; exact min_le_left _ _; exact min_le_right _ _)
    rw [← hc₀] at H
    exact (hc.continuousAt.eventually H).mono fun p h => h (scale_herm _ _ _)
  have hdet : Continuous fun p => (M p).det := hc.matrix_det
  have hinv : ContinuousAt (fun p => (M p)⁻¹) p₀ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (hdet.continuousAt.inv₀ hp₀.det_pos.ne').smul hc.matrix_adjugate.continuousAt
  have hD : Continuous fun p : ℝ × (BlockEntries q → ℝ) => dia q p.1 := by
    apply continuous_matrix
    intro i j
    by_cases h : i = j
    · subst j
      cases i with
      | inl i => simpa [dia] using (continuous_const : Continuous fun _ : ℝ × (BlockEntries q → ℝ) => (1 : ℝ))
      | inr i => simpa [dia] using (continuous_fst : Continuous fun p : ℝ × (BlockEntries q → ℝ) => p.1)
    · simpa [dia, Matrix.diagonal_apply_ne _ h] using
        (continuous_const : Continuous fun _ : ℝ × (BlockEntries q → ℝ) => (0 : ℝ))
  let tr := fun p => (dia q p.1 * (M p)⁻¹ * dia q p.1 * W).trace
  have htr : ContinuousAt tr p₀ := by
    have hmat := ((hD.continuousAt.mul hinv).mul hD.continuousAt).mul
      (continuousAt_const (x := p₀) (y := W))
    have htrace : Continuous (fun A : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ => A.trace) := by
      unfold Matrix.trace
      fun_prop
    exact htrace.continuousAt.comp hmat
  let K := max ((M p₀).det) (max (tr p₀) 0) + 1
  have hK : 0 < K := by
    dsimp [K]
    linarith [le_max_right (tr p₀) (0 : ℝ), le_max_right ((M p₀).det) (max (tr p₀) 0)]
  have he₁ : ∀ᶠ p in 𝓝 p₀, (M p).det < K :=
    hdet.continuousAt.eventually (gt_mem_nhds (by dsimp [K]; linarith [le_max_left ((M p₀).det) (max (tr p₀) 0)]))
  have he₂ : ∀ᶠ p in 𝓝 p₀, tr p < K :=
    htr.eventually (gt_mem_nhds (by
      have hh := (le_max_left (tr p₀) (0 : ℝ)).trans (le_max_right ((M p₀).det) _)
      dsimp [K]
      linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hp.and (he₁.and he₂))
  refine ⟨ε, hε, K, hK, fun s u hs hu => ?_⟩
  have hmem : (s, u) ∈ Metric.ball p₀ ε := by
    change max (dist s 0) (dist u center) < ε
    exact max_lt (by simpa [Real.dist_eq] using hs)
      ((dist_pi_lt_iff hε).2 (fun i => by simpa [Real.dist_eq] using hu i))
  obtain ⟨hpos, hb₁, hb₂⟩ := hball (s, u) hmem
  exact ⟨hpos, hb₁.le, hb₂.le⟩

private theorem lintegral_infinite {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) (B : ℕ → Set α) (w : ℕ → ℝ≥0∞) (r : ℝ≥0∞) (hr : r ≠ 0)
    (hm : ∀ k, MeasurableSet (B k))
    (hdis : Pairwise fun i j => Disjoint (B i) (B j))
    (hf : ∀ k x, x ∈ B k → w k ≤ f x) (hw : ∀ k, r ≤ w k * μ (B k)) :
    ∫⁻ x, f x ∂μ = ∞ := by
  classical
  let g := fun k => (B k).indicator (fun _ => w k)
  have hg (k : ℕ) : Measurable (g k) := measurable_const.indicator (hm k)
  have hgf (x : α) : ∑' k, g k x ≤ f x := by
    by_cases h : ∃ k, x ∈ B k
    · obtain ⟨k, hk⟩ := h
      rw [tsum_eq_single k]
      · simpa [g, hk] using hf k x hk
      · intro j hj
        have hnj : x ∉ B j := fun hjx => Set.disjoint_left.mp (hdis hj) hjx hk
        simp [g, hnj]
    · push Not at h
      simp [g, h]
  apply top_unique
  calc
    ∞ = ∑' _ : ℕ, r := (ENNReal.tsum_const_eq_top_of_ne_zero hr).symm
    _ ≤ ∑' k, ∫⁻ x, g k x ∂μ := ENNReal.tsum_le_tsum (fun k => by
      rw [lintegral_indicator_const (hm k)]
      exact hw k)
    _ = ∫⁻ x, ∑' k, g k x ∂μ := (lintegral_tsum (fun k => (hg k).aemeasurable)).symm
    _ ≤ ∫⁻ x, f x ∂μ := lintegral_mono hgf

private def box {q : ℕ} (δ t : ℝ) : Set (BlockEntries q → ℝ) :=
  univ.pi (fun i => Ioo ((center i - δ) * t) ((center i + δ) * t))

private theorem box_measure {q : ℕ} (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t) :
    blockLebesgue q (box δ t) = ENNReal.ofReal ((2 * δ * t) ^ Fintype.card (BlockEntries q)) := by
  rw [box, blockLebesgue, Measure.pi_pi]
  simp only [← Real.volume_eq_stieltjes_id, Real.volume_Ioo]
  have h (x : ℝ) : (x + δ) * t - (x - δ) * t = 2 * δ * t := by ring
  simp only [h, Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * δ * t)]

private theorem diag_card (q : ℕ) : q ≤ Fintype.card (BlockEntries q) := by
  simpa using Fintype.card_le_of_injective
    (fun i : Fin q => (⟨(i, i), le_rfl⟩ : BlockEntries q))
    (fun i j h => congrArg (fun x : BlockEntries q => x.1.1) h)

open Classical in
private theorem divergent {q : ℕ} (hq : q ≠ 0) (n a : ℝ) (b : Fin q → ℝ)
    (W : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ)
    (hn : (q : ℝ) < n) (ha : 0 < a) (hW : W.PosDef) :
    (∫⁻ c : BlockEntries q → ℝ,
      if (scaleMatrix a b c).PosDef then ENNReal.ofReal (density n W (scaleMatrix a b c))
      else 0 ∂blockLebesgue q) = ∞ := by
  obtain ⟨ε, hε, K, hK, hlocal⟩ := local_bounds a ha b W
  let δ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδ₁ : δ ≤ 1 / 4 := min_le_right _ _
  let s : ℕ → ℝ := fun k => δ / (2 : ℝ) ^ k
  let t : ℕ → ℝ := fun k => (s k)⁻¹ ^ 2
  have hs (k : ℕ) : 0 < s k := by dsimp [s]; positivity
  have hsδ (k : ℕ) : s k ≤ δ := by
    exact div_le_self hδ.le (one_le_pow₀ (by norm_num))
  have hs₁ (k : ℕ) : s k ≤ 1 := (hsδ k).trans (hδ₁.trans (by norm_num))
  have ht (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have ht₁ (k : ℕ) : 1 ≤ t k := by
    exact one_le_pow₀ ((one_le_inv₀ (hs k)).mpr (hs₁ k))
  have hstep (k : ℕ) : t (k + 1) = 4 * t k := by
    simp only [t, s, inv_div, pow_succ]
    ring
  have hmono : StrictMono t := strictMono_nat_of_lt_succ (fun k => by rw [hstep]; linarith [ht k])
  let L := densityFactor n W * Real.exp (-K / 2) / K
  have hL : 0 < L := div_pos (mul_pos (factor_pos hn hW) (Real.exp_pos _)) hK
  let m := Fintype.card (BlockEntries q)
  let r := ENNReal.ofReal (L * (2 * δ) ^ m)
  have hr : r ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  apply lintegral_infinite (r := r) (B := fun k => box δ (t k))
    (w := fun k => ENNReal.ofReal (L / t k ^ q)) _ _ hr
  · intro k
    exact MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioo)
  · have hlt : ∀ i j : ℕ, i < j → Disjoint (box (q := q) δ (t i)) (box δ (t j)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro x hi hj
      let z : Fin q := ⟨0, Nat.pos_of_ne_zero hq⟩
      let d : BlockEntries q := ⟨(z,z), le_rfl⟩
      have hd : center d = 1 := by simp [center, d]
      have hxi := (Set.mem_pi.mp hi d (Set.mem_univ d)).2
      have hxj := (Set.mem_pi.mp hj d (Set.mem_univ d)).1
      rw [hd] at hxi hxj
      have hcross : (1 + δ) * t i ≤ (1 - δ) * t j := calc
        (1 + δ) * t i ≤ (4 * (1 - δ)) * t i :=
          mul_le_mul_of_nonneg_right (by linarith) (ht i).le
        _ = (1 - δ) * t (i + 1) := by rw [hstep]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmono.monotone (Nat.succ_le_of_lt hij)) (by linarith)
      exact (lt_asymm hxi) (hcross.trans_lt hxj)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt _ _ h
    · exact (hlt _ _ h).symm
  · intro k c hc
    let V := scaleMatrix a b c
    let u : BlockEntries q → ℝ := fun i => s k ^ 2 * c i
    have hu (i : BlockEntries q) : |u i - center i| < ε := by
      have h := Set.mem_pi.mp hc i (Set.mem_univ i)
      have hmul : s k ^ 2 * t k = 1 := by
        dsimp only [t]
        rw [← mul_pow, mul_inv_cancel₀ (hs k).ne', one_pow]
      have lo := mul_lt_mul_of_pos_left h.1 (by positivity : 0 < s k ^ 2)
      have hi := mul_lt_mul_of_pos_left h.2 (by positivity : 0 < s k ^ 2)
      rw [show s k ^ 2 * ((center i - δ) * t k) = center i - δ by
        rw [mul_left_comm, hmul, mul_one]] at lo
      rw [show s k ^ 2 * ((center i + δ) * t k) = center i + δ by
        rw [mul_left_comm, hmul, mul_one]] at hi
      have hh : |u i - center i| < δ := abs_lt.mpr ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
      exact hh.trans hδε
    have hsmall : |s k| < ε := by rw [abs_of_pos (hs k)]; exact (hsδ k).trans_lt hδε
    obtain ⟨hMp, hMd, hMt⟩ := hlocal (s k) u hsmall hu
    obtain ⟨hp, hdet, hinv⟩ := scale_rescale a b (s k) (hs k) c
    have hVp : V.PosDef := hp hMp
    have hVd : V.det ≤ K * t k ^ q := by
      change V.det = _ at hdet
      rw [hdet]
      exact mul_le_mul_of_nonneg_right hMd (by positivity)
    have hVt : (V⁻¹ * W).trace ≤ K := by
      change V⁻¹ = _ at hinv
      rw [hinv]
      exact hMt
    change ENNReal.ofReal (L / t k ^ q) ≤ if V.PosDef then ENNReal.ofReal (density n W V) else 0
    rw [if_pos hVp]
    apply ENNReal.ofReal_le_ofReal
    unfold L density
    rw [div_div]
    calc
      _ ≤ (densityFactor n W * Real.exp (-K / 2)) / V.det :=
        div_le_div_of_nonneg_left (by positivity [factor_pos hn hW]) hVp.det_pos hVd
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hVp.det_pos.le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (factor_pos hn hW).le
  · intro k
    rw [box_measure δ (t k) hδ (ht k), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change L * (2 * δ) ^ m ≤ (L / t k ^ q) * (2 * δ * t k) ^ m
    calc
      _ = (L / t k ^ q) * ((2 * δ) ^ m * t k ^ q) := by
        field_simp [ne_of_gt (ht k)]
      _ ≤ (L / t k ^ q) * ((2 * δ) ^ m * t k ^ m) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (ht₁ k) (diag_card q)) (by positivity))
          (by positivity)
      _ = _ := congrArg (fun y : ℝ => (L / t k ^ q) * y) (mul_pow (2 * δ) (t k) m).symm

end OMA.Marginal398216

theorem OMA.solution : type_of% @OMA.S_mo_398216.main := by
  intro q n a b W hn ha hW
  by_cases hq : q = 0
  · subst q
    rw [if_pos rfl]
    exact OMA.Marginal398216.empty_case n a b W ha
  · rw [if_neg hq]
    exact OMA.Marginal398216.divergent hq n a b W hn ha hW
