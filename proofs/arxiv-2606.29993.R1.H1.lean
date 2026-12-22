import OMAReductions.R_arxiv_2606_29993_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 (1D Liouville Velocity-Averaging Estimate for all 2 < p < ∞)

Complete proof of `OMA.R_arxiv_2606_29993_R1.H1`: for every `2 < p < ∞`, with
`a = (1 - (1 * p)⁻¹)⁻¹ = p / (p - 1)` and `b = 1 * p / (1 + 1) = p / 2`, there exists
`C > 0` such that every measurable `f : Space 1 × Space 1 → ℝ≥0∞` satisfies
`positiveLp p (velocityAverage f) volume ≤ ENNReal.ofReal C * mixedNorm a b f`.

Proof outline:
1. **Minkowski integral inequality (`minkowski_lintegral`)**: for σ-finite measures and `q > 1`,
   proved via duality + Tonelli + Hölder on finite-measure bounded truncations and lifted by
   monotone convergence.
2. **1D reduction, squaring, and 2x2 shear change of variables**: identifying `Space 1` with `ℝ`
   via `volume_preserving_funUnique (Fin 1) ℝ`, squaring `(velocityAverage f)` and applying
   Minkowski for `q = p.toReal / 2 > 1` reduces the squared `L^p` norm to the 1D
   Hardy-Littlewood-Sobolev bilinear form
   `∫⁻ v, ∫⁻ w, g v * g w * ENNReal.ofReal (|v - w| ^ (-2 / p.toReal))`
   with `g v = (∫⁻ x, F (x, v) ^ q) ^ (1 / q)`.
3. **1D Hardy-Littlewood maximal inequality (`hlMax_strong_type`)**: self-contained finite 1D
   Vitali 3x covering lemma gives weak-type `(1, 1)` for `hlMax`, and an `ℝ≥0∞` power
   layer-cake formula yields the Marcinkiewicz strong-type `L^A` bound for all `1 < A < ∞`.
4. **1D Hardy-Littlewood-Sobolev inequality via Hedberg's trick (`hls_1d`)**: splitting the
   Riesz potential at radius `R` into dyadic annuli (near, bounded by `R^(1 - λ) * hlMax g v`)
   and a tail (far, bounded by Hölder with `A` and `P`), optimizing `R`, and applying
   `hlMax_strong_type` and Hölder closes `OMA.solution`.
-/

open MeasureTheory OMA.S_arxiv_2606_29993
open scoped ENNReal

section MinkowskiIntegral

/-- Supremum commutes with positive real powers in `ℝ≥0∞`. -/
private lemma iSup_rpow_of_pos {ι : Type*} (a : ι → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (⨆ i, a i) ^ r = ⨆ i, a i ^ r := by
  apply le_antisymm
  · have hle : ⨆ i, a i ≤ (⨆ i, a i ^ r) ^ r⁻¹ := by
      refine iSup_le (fun i => ?_)
      have h1 : a i = (a i ^ r) ^ r⁻¹ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one]
      rw [h1]
      exact ENNReal.rpow_le_rpow (le_iSup (fun j => a j ^ r) i) (inv_nonneg.mpr hr.le)
    calc
      (⨆ i, a i) ^ r ≤ ((⨆ i, a i ^ r) ^ r⁻¹) ^ r := ENNReal.rpow_le_rpow hle hr.le
      _ = ⨆ i, a i ^ r := by
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]
  · exact iSup_le (fun i => ENNReal.rpow_le_rpow (le_iSup a i) hr.le)

/-- Duality proof of Minkowski's integral inequality when the LHS integral is finite. -/
private lemma minkowski_lintegral_of_ne_top {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {q : ℝ} (hq : 1 < q) {K : α × β → ℝ≥0∞} (hK : Measurable K)
    (hfin : (∫⁻ x, (∫⁻ y, K (x, y) ∂ν) ^ q ∂μ) ≠ ∞) :
    (∫⁻ x, (∫⁻ y, K (x, y) ∂ν) ^ q ∂μ) ^ (1 / q) ≤
      ∫⁻ y, (∫⁻ x, K (x, y) ^ q ∂μ) ^ (1 / q) ∂ν := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let G : α → ℝ≥0∞ := fun x => ∫⁻ y, K (x, y) ∂ν
  have hG : Measurable G := hK.lintegral_prod_right'
  let I : ℝ≥0∞ := ∫⁻ x, G x ^ q ∂μ
  by_cases hI0 : I = 0
  · change I ^ (1 / q) ≤ _
    rw [hI0, ENNReal.zero_rpow_of_pos (div_pos one_pos hq0)]
    exact zero_le
  have hItop : I ≠ ∞ := hfin
  let q' : ℝ := q / (q - 1)
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  have hq'0 : 0 < q' := div_pos hq0 hqm1
  have hqq' : q.HolderConjugate q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    dsimp only [q']
    field_simp [hq0.ne', hqm1.ne']
    ring
  have hmul_exp : (q - 1) * q' = q := by
    dsimp only [q']
    field_simp [hqm1.ne']
  have hstep1 : I = ∫⁻ y, ∫⁻ x, K (x, y) * G x ^ (q - 1) ∂μ ∂ν := by
    have hsplit : ∀ x, G x ^ q = G x * G x ^ (q - 1) := by
      intro x
      have hqeq : q = 1 + (q - 1) := by ring
      conv_lhs => rw [hqeq]
      rw [ENNReal.rpow_add_of_nonneg 1 (q - 1) zero_le_one hqm1.le, ENNReal.rpow_one]
    have hprod_meas : Measurable (fun p : α × β => K p * G p.1 ^ (q - 1)) :=
      hK.mul ((hG.comp measurable_fst).pow_const (q - 1))
    calc
      I = ∫⁻ x, G x * G x ^ (q - 1) ∂μ := lintegral_congr hsplit
      _ = ∫⁻ x, ∫⁻ y, K (x, y) * G x ^ (q - 1) ∂ν ∂μ := by
        refine lintegral_congr (fun x => ?_)
        have hKx : Measurable (fun y => K (x, y)) :=
          hK.comp (measurable_const.prodMk measurable_id)
        exact (lintegral_mul_const (G x ^ (q - 1)) hKx).symm
      _ = ∫⁻ y, ∫⁻ x, K (x, y) * G x ^ (q - 1) ∂μ ∂ν :=
        lintegral_lintegral_swap hprod_meas.aemeasurable
  have hstep2 : I ≤ (∫⁻ y, (∫⁻ x, K (x, y) ^ q ∂μ) ^ (1 / q) ∂ν) * I ^ (1 / q') := by
    conv_lhs => rw [hstep1]
    have hmeas_lhs : Measurable (fun y => (∫⁻ x, K (x, y) ^ q ∂μ) ^ (1 / q)) :=
      ((hK.pow_const q).lintegral_prod_left').pow_const (1 / q)
    rw [← lintegral_mul_const (I ^ (1 / q')) hmeas_lhs]
    refine lintegral_mono (fun y => ?_)
    have hKy : Measurable (fun x => K (x, y)) :=
      hK.comp (measurable_id.prodMk measurable_const)
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hqq' hKy.aemeasurable
      (hG.pow_const (q - 1)).aemeasurable
    refine hholder.trans_eq ?_
    congr 2
    refine lintegral_congr (fun x => ?_)
    rw [← ENNReal.rpow_mul, hmul_exp]
  have hIq'_ne_zero : I ^ (1 / q') ≠ 0 := by
    intro hz
    have h1 := (ENNReal.rpow_eq_zero_iff.mp hz)
    rcases h1 with ⟨h0, _⟩ | ⟨ht, hneg⟩
    · exact hI0 h0
    · exact not_lt_of_ge (div_pos one_pos hq'0).le hneg
  have hIq'_ne_top : I ^ (1 / q') ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one hq'0.le) hItop
  have hI_factor : I = I ^ (1 / q) * I ^ (1 / q') := by
    rw [← ENNReal.rpow_add_of_nonneg (1 / q) (1 / q')
      (div_nonneg zero_le_one hq0.le) (div_nonneg zero_le_one hq'0.le)]
    have hsum : 1 / q + 1 / q' = 1 := by
      simpa [one_div] using hqq'.inv_add_inv_eq_one
    rw [hsum, ENNReal.rpow_one]
  change I ^ (1 / q) ≤ _
  conv_lhs at hstep2 => rw [hI_factor]
  exact (ENNReal.mul_le_mul_iff_left hIq'_ne_zero hIq'_ne_top).mp hstep2

/-- Minkowski's integral inequality for general measurable `ℝ≥0∞`-valued kernels on σ-finite spaces. -/
private lemma minkowski_lintegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    {q : ℝ} (hq : 1 < q) {K : α × β → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ x, (∫⁻ y, K (x, y) ∂ν) ^ q ∂μ) ^ (1 / q) ≤
      ∫⁻ y, (∫⁻ x, K (x, y) ^ q ∂μ) ^ (1 / q) ∂ν := by
  classical
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let A : ℕ → Set α := spanningSets μ
  let B : ℕ → Set β := spanningSets ν
  let Kn : ℕ → α × β → ℝ≥0∞ := fun n p =>
    if p.1 ∈ A n ∧ p.2 ∈ B n then min (K p) (n : ℝ≥0∞) else 0
  have hKn_meas : ∀ n, Measurable (Kn n) := fun n => by
    have hset : MeasurableSet {p : α × β | p.1 ∈ A n ∧ p.2 ∈ B n} :=
      ((measurableSet_spanningSets μ n).preimage measurable_fst).inter
        ((measurableSet_spanningSets ν n).preimage measurable_snd)
    exact Measurable.ite hset (hK.min measurable_const) measurable_const
  have hKn_mono : Monotone Kn := by
    intro m n hmn p
    dsimp only [Kn]
    split_ifs with hm hn
    · exact min_le_min le_rfl (Nat.cast_le.mpr hmn)
    · exfalso
      exact hn ⟨monotone_spanningSets μ hmn hm.1, monotone_spanningSets ν hmn hm.2⟩
    · exact zero_le
    · exact le_rfl
  have hKn_le : ∀ n p, Kn n p ≤ K p := fun n p => by
    dsimp only [Kn]
    split_ifs
    · exact min_le_left _ _
    · exact zero_le
  have hKn_sup : ∀ p, (⨆ n, Kn n p) = K p := by
    intro p
    apply le_antisymm
    · exact iSup_le (fun n => hKn_le n p)
    · have hp1 : ∃ n₁, p.1 ∈ A n₁ := Set.mem_iUnion.mp (by rw [iUnion_spanningSets μ]; trivial)
      have hp2 : ∃ n₂, p.2 ∈ B n₂ := Set.mem_iUnion.mp (by rw [iUnion_spanningSets ν]; trivial)
      obtain ⟨n₁, hn₁⟩ := hp1
      obtain ⟨n₂, hn₂⟩ := hp2
      have hmin_sup : K p = ⨆ m : ℕ, min (K p) (m : ℝ≥0∞) := by
        apply le_antisymm
        · by_cases htop : K p = ∞
          · rw [htop]
            simp only [min_eq_right le_top]
            exact ENNReal.iSup_natCast.symm.le
          · obtain ⟨m, hm⟩ := exists_nat_gt (K p).toReal
            have hKm : K p ≤ (m : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast]
              exact ENNReal.ofReal_le_ofReal hm.le
            calc
              K p = min (K p) (m : ℝ≥0∞) := (min_eq_left hKm).symm
              _ ≤ ⨆ k : ℕ, min (K p) (k : ℝ≥0∞) := le_iSup (fun k : ℕ => min (K p) (k : ℝ≥0∞)) m
        · exact iSup_le (fun m => min_le_left _ _)
      rw [hmin_sup]
      refine iSup_le (fun m => ?_)
      let n := max m (max n₁ n₂)
      have hmem1 : p.1 ∈ A n := monotone_spanningSets μ
        (le_trans (le_max_left n₁ n₂) (le_max_right m _)) hn₁
      have hmem2 : p.2 ∈ B n := monotone_spanningSets ν
        (le_trans (le_max_right n₁ n₂) (le_max_right m _)) hn₂
      have hmn : m ≤ n := le_max_left m _
      calc
        min (K p) (m : ℝ≥0∞) ≤ min (K p) (n : ℝ≥0∞) := min_le_min le_rfl (Nat.cast_le.mpr hmn)
        _ = Kn n p := by simp only [Kn, hmem1, hmem2, and_self, ↓reduceIte]
        _ ≤ ⨆ k, Kn k p := le_iSup (fun k => Kn k p) n
  have hKn_fin : ∀ n, (∫⁻ x, (∫⁻ y, Kn n (x, y) ∂ν) ^ q ∂μ) ≠ ∞ := by
    intro n
    have hbound : ∫⁻ x, (∫⁻ y, Kn n (x, y) ∂ν) ^ q ∂μ ≤
        ((n : ℝ≥0∞) * ν (B n)) ^ q * μ (A n) := by
      have hpt : ∀ x, (∫⁻ y, Kn n (x, y) ∂ν) ^ q ≤
          (A n).indicator (fun _ => ((n : ℝ≥0∞) * ν (B n)) ^ q) x := by
        intro x
        by_cases hx : x ∈ A n
        · rw [Set.indicator_of_mem hx]
          refine ENNReal.rpow_le_rpow ?_ hq0.le
          have hy_le : ∀ y, Kn n (x, y) ≤ (B n).indicator (fun _ => (n : ℝ≥0∞)) y := by
            intro y
            by_cases hy : y ∈ B n
            · rw [Set.indicator_of_mem hy]
              simp only [Kn, hx, hy, and_self, ↓reduceIte, min_le_right]
            · rw [Set.indicator_of_notMem hy]
              simp only [Kn, hx, hy, and_false, ↓reduceIte, le_rfl]
          calc
            ∫⁻ y, Kn n (x, y) ∂ν ≤ ∫⁻ y, (B n).indicator (fun _ => (n : ℝ≥0∞)) y ∂ν :=
              lintegral_mono hy_le
            _ = (n : ℝ≥0∞) * ν (B n) := by
              rw [lintegral_indicator (measurableSet_spanningSets ν n), lintegral_const,
                Measure.restrict_apply_univ]
        · rw [Set.indicator_of_notMem hx]
          have hzero : ∀ y, Kn n (x, y) = 0 := fun y => by simp only [Kn, hx, false_and, ↓reduceIte]
          simp [hzero, ENNReal.zero_rpow_of_pos hq0]
      calc
        ∫⁻ x, (∫⁻ y, Kn n (x, y) ∂ν) ^ q ∂μ
            ≤ ∫⁻ x, (A n).indicator (fun _ => ((n : ℝ≥0∞) * ν (B n)) ^ q) x ∂μ :=
          lintegral_mono hpt
        _ = ((n : ℝ≥0∞) * ν (B n)) ^ q * μ (A n) := by
          rw [lintegral_indicator (measurableSet_spanningSets μ n), lintegral_const,
            Measure.restrict_apply_univ]
    have hlt : ((n : ℝ≥0∞) * ν (B n)) ^ q * μ (A n) < ∞ := by
      refine ENNReal.mul_lt_top ?_ (measure_spanningSets_lt_top μ n)
      exact ENNReal.rpow_lt_top_of_nonneg hq0.le
        (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (measure_spanningSets_lt_top ν n)).ne
    exact (lt_of_le_of_lt hbound hlt).ne
  have hlhs_eq : (∫⁻ x, (∫⁻ y, K (x, y) ∂ν) ^ q ∂μ) ^ (1 / q) =
      ⨆ n, (∫⁻ x, (∫⁻ y, Kn n (x, y) ∂ν) ^ q ∂μ) ^ (1 / q) := by
    rw [← iSup_rpow_of_pos _ (div_pos one_pos hq0)]
    congr 1
    have hmono_x : Monotone (fun n x => (∫⁻ y, Kn n (x, y) ∂ν) ^ q) := by
      intro m n hmn x
      exact ENNReal.rpow_le_rpow (lintegral_mono (fun y => hKn_mono hmn (x, y))) hq0.le
    have hmeas_x : ∀ n, Measurable (fun x => (∫⁻ y, Kn n (x, y) ∂ν) ^ q) := fun n =>
      ((hKn_meas n).lintegral_prod_right').pow_const q
    rw [← lintegral_iSup hmeas_x hmono_x]
    refine lintegral_congr (fun x => ?_)
    rw [← iSup_rpow_of_pos _ hq0]
    congr 1
    have hmeas_y : ∀ n, Measurable (fun y => Kn n (x, y)) := fun n =>
      (hKn_meas n).comp (measurable_const.prodMk measurable_id)
    have hmono_y : Monotone (fun n y => Kn n (x, y)) := fun m n hmn y => hKn_mono hmn (x, y)
    rw [← lintegral_iSup hmeas_y hmono_y]
    exact lintegral_congr (fun y => (hKn_sup (x, y)).symm)
  rw [hlhs_eq]
  refine iSup_le (fun n => ?_)
  calc
    (∫⁻ x, (∫⁻ y, Kn n (x, y) ∂ν) ^ q ∂μ) ^ (1 / q)
        ≤ ∫⁻ y, (∫⁻ x, Kn n (x, y) ^ q ∂μ) ^ (1 / q) ∂ν :=
      minkowski_lintegral_of_ne_top μ ν hq (hKn_meas n) (hKn_fin n)
    _ ≤ ∫⁻ y, (∫⁻ x, K (x, y) ^ q ∂μ) ^ (1 / q) ∂ν := by
      refine lintegral_mono (fun y => ?_)
      exact ENNReal.rpow_le_rpow
        (lintegral_mono (fun x => ENNReal.rpow_le_rpow (hKn_le n (x, y)) hq0.le))
        (div_nonneg zero_le_one hq0.le)

end MinkowskiIntegral

section ShearChangeOfVariables

/-- Scaling of Lebesgue `lintegral` on `ℝ` by a nonzero constant `c`. -/
private lemma lintegral_comp_mul_left_real {c : ℝ} (hc : c ≠ 0)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ t : ℝ, h (c * t) = ENNReal.ofReal |c|⁻¹ * ∫⁻ s : ℝ, h s := by
  have hmap : Measure.map (fun t : ℝ => c * t) (volume : Measure ℝ) =
      ENNReal.ofReal |c|⁻¹ • (volume : Measure ℝ) := by
    have hsmul := Measure.map_addHaar_smul (volume : Measure ℝ) hc
    simpa [smul_eq_mul, Module.finrank_self, pow_one, abs_inv] using hsmul
  have hcomp : ∫⁻ t : ℝ, h (c * t) =
      ∫⁻ s : ℝ, h s ∂(Measure.map (fun t : ℝ => c * t) (volume : Measure ℝ)) := by
    have hmul_meas : Measurable (fun t : ℝ => c * t) := measurable_const.mul measurable_id
    rw [lintegral_map hh hmul_meas]
  rw [hcomp, hmap, lintegral_smul_measure]
  rfl

/-- Exact 2x2 shear change of variables `(t, x) ↦ (x - t * v, x - t * w)` for `v ≠ w`. -/
private lemma lintegral_prod_shear {v w : ℝ} (hvw : v ≠ w)
    {h₁ h₂ : ℝ → ℝ≥0∞} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) :
    ∫⁻ z : ℝ × ℝ, h₁ (z.2 - z.1 * v) * h₂ (z.2 - z.1 * w) =
      ENNReal.ofReal |v - w|⁻¹ * (∫⁻ u₁ : ℝ, h₁ u₁) * (∫⁻ u₂ : ℝ, h₂ u₂) := by
  have hmeas_z : Measurable (fun z : ℝ × ℝ => h₁ (z.2 - z.1 * v) * h₂ (z.2 - z.1 * w)) :=
    (hh₁.comp (measurable_snd.sub (measurable_fst.mul measurable_const))).mul
      (hh₂.comp (measurable_snd.sub (measurable_fst.mul measurable_const)))
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_z.aemeasurable]
  have hshift_x : ∀ t : ℝ,
      (∫⁻ x : ℝ, h₁ (x - t * v) * h₂ (x - t * w)) =
        ∫⁻ u₁ : ℝ, h₁ u₁ * h₂ (u₁ + (v - w) * t) := by
    intro t
    have h1 := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun x : ℝ => h₁ (x - t * v) * h₂ (x - t * w)) (t * v)
    rw [← h1]
    refine lintegral_congr (fun u₁ => ?_)
    have heq1 : u₁ + t * v - t * v = u₁ := by ring
    have heq2 : u₁ + t * v - t * w = u₁ + (v - w) * t := by ring
    rw [heq1, heq2]
  simp_rw [hshift_x]
  have hmeas_tu : Measurable (fun p : ℝ × ℝ => h₁ p.2 * h₂ (p.2 + (v - w) * p.1)) :=
    (hh₁.comp measurable_snd).mul
      (hh₂.comp (measurable_snd.add (measurable_const.mul measurable_fst)))
  rw [lintegral_lintegral_swap hmeas_tu.aemeasurable]
  have hsub : v - w ≠ 0 := sub_ne_zero.mpr hvw
  have hinner : ∀ u₁ : ℝ,
      (∫⁻ t : ℝ, h₁ u₁ * h₂ (u₁ + (v - w) * t)) =
        h₁ u₁ * (ENNReal.ofReal |v - w|⁻¹ * ∫⁻ u₂ : ℝ, h₂ u₂) := by
    intro u₁
    have hmeas_t : Measurable (fun t : ℝ => h₂ (u₁ + (v - w) * t)) :=
      hh₂.comp (measurable_const.add (measurable_const.mul measurable_id))
    rw [lintegral_const_mul _ hmeas_t]
    congr 1
    have hmeas_s : Measurable (fun s : ℝ => h₂ (u₁ + s)) :=
      hh₂.comp (measurable_const.add measurable_id)
    rw [lintegral_comp_mul_left_real hsub hmeas_s]
    congr 1
    exact lintegral_add_left_eq_self h₂ u₁
  simp_rw [hinner]
  rw [lintegral_mul_const _ hh₁]
  ring

/-- Squaring, Minkowski's integral inequality for `q = P / 2 > 1`, and the 2x2 shear change of
variables reduce the squared 1D velocity-averaging norm to the 1D HLS bilinear form. -/
private lemma velocityAverage_1d_sq_le {P : ℝ} (hP : 2 < P)
    {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    let q : ℝ := P / 2
    let lam : ℝ := 2 / P
    let V : ℝ × ℝ → ℝ≥0∞ := fun z => ∫⁻ v : ℝ, F (z.2 - z.1 * v, v)
    let g : ℝ → ℝ≥0∞ := fun v => (∫⁻ x : ℝ, F (x, v) ^ q) ^ (1 / q)
    ((∫⁻ z : ℝ × ℝ, V z ^ P) ^ (1 / P)) ^ (2 : ℝ) ≤
      ∫⁻ v : ℝ, g v * ∫⁻ w : ℝ, g w * ENNReal.ofReal (|v - w| ^ (-lam)) := by
  intro q lam V g
  have hP0 : 0 < P := lt_trans two_pos hP
  have hq1 : 1 < q := by dsimp only [q]; linarith
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have hlam0 : 0 < lam := div_pos two_pos hP0
  have h1q : 1 / q = lam := by dsimp only [q, lam]; field_simp [hP0.ne']
  have h2q : 2 * q = P := by dsimp only [q]; ring
  have hlhs_rewrite : ((∫⁻ z : ℝ × ℝ, V z ^ P) ^ (1 / P)) ^ (2 : ℝ) =
      (∫⁻ z : ℝ × ℝ, (∫⁻ p : ℝ × ℝ, F (z.2 - z.1 * p.1, p.1) * F (z.2 - z.1 * p.2, p.2)) ^ q) ^
        (1 / q) := by
    rw [← ENNReal.rpow_mul]
    have hexp : 1 / P * 2 = 1 / q := by dsimp only [q]; field_simp [hP0.ne']
    rw [hexp]
    congr 1
    refine lintegral_congr (fun z => ?_)
    have hVsq : V z ^ (2 : ℝ) =
        ∫⁻ p : ℝ × ℝ, F (z.2 - z.1 * p.1, p.1) * F (z.2 - z.1 * p.2, p.2) := by
      have h2nat : V z ^ (2 : ℝ) = V z * V z := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
      rw [h2nat]
      have hFz : Measurable (fun v : ℝ => F (z.2 - z.1 * v, v)) :=
        hF.comp ((measurable_const.sub (measurable_const.mul measurable_id)).prodMk measurable_id)
      have hprod_meas : Measurable (fun p : ℝ × ℝ =>
          F (z.2 - z.1 * p.1, p.1) * F (z.2 - z.1 * p.2, p.2)) :=
        (hFz.comp measurable_fst).mul (hFz.comp measurable_snd)
      rw [Measure.volume_eq_prod, lintegral_prod _ hprod_meas.aemeasurable]
      simp_rw [lintegral_const_mul _ hFz]
      rw [lintegral_mul_const _ hFz]
    rw [← hVsq, ← ENNReal.rpow_mul, h2q]
  rw [hlhs_rewrite]
  let K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ :=
    fun zp => F (zp.1.2 - zp.1.1 * zp.2.1, zp.2.1) * F (zp.1.2 - zp.1.1 * zp.2.2, zp.2.2)
  have hK_meas : Measurable K := by
    have h1 : Measurable (fun zp : (ℝ × ℝ) × (ℝ × ℝ) =>
        (zp.1.2 - zp.1.1 * zp.2.1, zp.2.1)) :=
      ((measurable_snd.comp measurable_fst).sub
        ((measurable_fst.comp measurable_fst).mul (measurable_fst.comp measurable_snd))).prodMk
        (measurable_fst.comp measurable_snd)
    have h2 : Measurable (fun zp : (ℝ × ℝ) × (ℝ × ℝ) =>
        (zp.1.2 - zp.1.1 * zp.2.2, zp.2.2)) :=
      ((measurable_snd.comp measurable_fst).sub
        ((measurable_fst.comp measurable_fst).mul (measurable_snd.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd)
    exact (hF.comp h1).mul (hF.comp h2)
  have hmink := minkowski_lintegral (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) hq1 hK_meas
  refine hmink.trans_eq ?_
  have houter_meas : Measurable (fun p : ℝ × ℝ => (∫⁻ z : ℝ × ℝ, K (z, p) ^ q) ^ (1 / q)) :=
    ((hK_meas.pow_const q).lintegral_prod_left').pow_const (1 / q)
  have houter_prod : (∫⁻ p : ℝ × ℝ, (∫⁻ z : ℝ × ℝ, K (z, p) ^ q) ^ (1 / q)) =
      ∫⁻ v : ℝ, ∫⁻ w : ℝ, (∫⁻ z : ℝ × ℝ, K (z, (v, w)) ^ q) ^ (1 / q) := by
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
    calc
      ∫⁻ p : ℝ × ℝ, (∫⁻ z : ℝ × ℝ, K (z, p) ^ q) ^ (1 / q) ∂volume
          = ∫⁻ p : ℝ × ℝ, (∫⁻ z : ℝ × ℝ, K (z, p) ^ q) ^ (1 / q) ∂(volume.prod volume) := by
            rw [hvol]
      _ = ∫⁻ v : ℝ, ∫⁻ w : ℝ, (∫⁻ z : ℝ × ℝ, K (z, (v, w)) ^ q) ^ (1 / q) :=
            lintegral_prod _ houter_meas.aemeasurable
  rw [houter_prod]
  refine lintegral_congr (fun v => ?_)
  have hg_meas : Measurable g :=
    ((hF.pow_const q).lintegral_prod_left').pow_const (1 / q)
  have hk_meas : Measurable (fun w : ℝ => g w * ENNReal.ofReal (|v - w| ^ (-lam))) :=
    hg_meas.mul ((((measurable_const.sub measurable_id).abs).pow_const (-lam)).ennreal_ofReal)
  rw [← lintegral_const_mul (g v) hk_meas]
  refine lintegral_congr_ae ?_
  have hae : ∀ᵐ w : ℝ, v ≠ w := by
    have hnull : volume ({v} : Set ℝ) = 0 := Real.volume_singleton
    rw [ae_iff]
    have hset : {w : ℝ | ¬ v ≠ w} = {v} := by
      ext w
      simp [eq_comm]
    rw [hset]
    exact hnull
  filter_upwards [hae] with w hvw
  have hpow : ∀ z : ℝ × ℝ, K (z, (v, w)) ^ q =
      F (z.2 - z.1 * v, v) ^ q * F (z.2 - z.1 * w, w) ^ q := fun z =>
    ENNReal.mul_rpow_of_nonneg _ _ hq0.le
  simp_rw [hpow]
  have hFv : Measurable (fun x : ℝ => F (x, v) ^ q) :=
    (hF.comp (measurable_id.prodMk measurable_const)).pow_const q
  have hFw : Measurable (fun x : ℝ => F (x, w) ^ q) :=
    (hF.comp (measurable_id.prodMk measurable_const)).pow_const q
  rw [lintegral_prod_shear hvw hFv hFw]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hq0.le),
    ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hq0.le)]
  have hdist_pos : 0 < |v - w| := abs_pos.mpr (sub_ne_zero.mpr hvw)
  have hkernel : ENNReal.ofReal |v - w|⁻¹ ^ (1 / q) = ENNReal.ofReal (|v - w| ^ (-lam)) := by
    rw [h1q, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hdist_pos)]
    congr 1
    rw [Real.inv_rpow hdist_pos.le, Real.rpow_neg hdist_pos.le]
  rw [hkernel]
  change ENNReal.ofReal (|v - w| ^ (-lam)) * g v * g w =
    g v * (g w * ENNReal.ofReal (|v - w| ^ (-lam)))
  ring

end ShearChangeOfVariables

section HardyLittlewoodMaximal

/-- Centered 1D Hardy-Littlewood maximal function for nonnegative `ℝ≥0∞`-valued functions. -/
private noncomputable def hlMax (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ⨆ r ∈ Set.Ioi (0 : ℝ), (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ y in Set.Ioo (x - r) (x + r), g y

private lemma hlMax_add_le {g₁ g₂ : ℝ → ℝ≥0∞} (hg₁ : Measurable g₁) (x : ℝ) :
    hlMax (fun y => g₁ y + g₂ y) x ≤ hlMax g₁ x + hlMax g₂ x := by
  refine iSup₂_le (fun r hr => ?_)
  rw [lintegral_add_left hg₁, mul_add]
  exact add_le_add
    (le_iSup₂_of_le r hr le_rfl)
    (le_iSup₂_of_le r hr le_rfl)

private lemma hlMax_le_const {g : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hg : ∀ y, g y ≤ c) (x : ℝ) :
    hlMax g x ≤ c := by
  refine iSup₂_le (fun r hr => ?_)
  have hr0 : 0 < r := hr
  have hr2 : 0 < 2 * r := by linarith
  have hvol : volume (Set.Ioo (x - r) (x + r)) = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  calc
    (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ y in Set.Ioo (x - r) (x + r), g y
        ≤ (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ _ in Set.Ioo (x - r) (x + r), c :=
      mul_le_mul' le_rfl (lintegral_mono hg)
    _ = (ENNReal.ofReal (2 * r))⁻¹ * (c * ENNReal.ofReal (2 * r)) := by
      rw [setLIntegral_const, hvol]
    _ = c * ((ENNReal.ofReal (2 * r))⁻¹ * ENNReal.ofReal (2 * r)) := by ring
    _ = c := by
      rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr2).ne' ENNReal.ofReal_ne_top, mul_one]

private lemma isOpen_lt_hlMax (g : ℝ → ℝ≥0∞) (t : ℝ≥0∞) :
    IsOpen {x : ℝ | t < hlMax g x} := by
  rw [Metric.isOpen_iff]
  intro x₀ hx₀
  change t < hlMax g x₀ at hx₀
  obtain ⟨r, hr_lt⟩ := lt_iSup_iff.mp hx₀
  obtain ⟨hr_mem, hr_lt⟩ := lt_iSup_iff.mp hr_lt
  have hr : 0 < r := hr_mem
  let I : ℝ≥0∞ := ∫⁻ y in Set.Ioo (x₀ - r) (x₀ + r), g y
  have hr2_pos : 0 < 2 * r := by linarith
  have hof_ne0 : ENNReal.ofReal (2 * r) ≠ 0 := (ENNReal.ofReal_pos.mpr hr2_pos).ne'
  have hof_top : ENNReal.ofReal (2 * r) ≠ ∞ := ENNReal.ofReal_ne_top
  have htI : t * ENNReal.ofReal (2 * r) < I := by
    have h1 := ENNReal.mul_lt_mul_right hof_ne0 hof_top hr_lt
    rwa [mul_comm (ENNReal.ofReal (2 * r)) t, ← mul_assoc,
      ENNReal.mul_inv_cancel hof_ne0 hof_top, one_mul] at h1
  have ht_top : t ≠ ∞ := (lt_of_lt_of_le hx₀ le_top).ne
  have hex_delta : ∃ δ : ℝ, 0 < δ ∧ t * ENNReal.ofReal (2 * (r + δ)) < I := by
    by_cases ht0 : t = 0
    · refine ⟨1, one_pos, ?_⟩
      simpa [ht0] using htI
    · by_cases hItop : I = ∞
      · refine ⟨1, one_pos, ?_⟩
        rw [hItop]
        exact ENNReal.mul_lt_top ht_top.lt_top ENNReal.ofReal_lt_top
      · have ht_pos : 0 < t.toReal := ENNReal.toReal_pos ht0 ht_top
        have hI_gt : t.toReal * (2 * r) < I.toReal := by
          have h1 := (ENNReal.toReal_lt_toReal
            (ENNReal.mul_ne_top ht_top hof_top) hItop).mpr htI
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr2_pos.le] at h1
        let δ : ℝ := (I.toReal / t.toReal - 2 * r) / 4
        have hδ : 0 < δ := by
          dsimp only [δ]
          have hdiv : 2 * r < I.toReal / t.toReal := (lt_div_iff₀ ht_pos).mpr (by linarith)
          linarith
        refine ⟨δ, hδ, ?_⟩
        have hlt_real : t.toReal * (2 * (r + δ)) < I.toReal := by
          have h2 : 2 * (r + δ) = r + I.toReal / t.toReal / 2 := by dsimp only [δ]; ring
          rw [h2]
          have hmul : t.toReal * (r + I.toReal / t.toReal / 2) =
              t.toReal * r + I.toReal / 2 := by
            field_simp [ht_pos.ne']
          linarith
        have hI_pos : 0 < I.toReal := lt_trans (mul_pos ht_pos (by linarith)) hlt_real
        have ht_eq : t = ENNReal.ofReal t.toReal := (ENNReal.ofReal_toReal ht_top).symm
        have hI_eq : I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hItop).symm
        rw [ht_eq, hI_eq, ← ENNReal.ofReal_mul ht_pos.le]
        exact (ENNReal.ofReal_lt_ofReal_iff hI_pos).mpr hlt_real
  obtain ⟨δ, hδ, hδ_lt⟩ := hex_delta
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hdist : |x - x₀| < δ := by simpa [Real.dist_eq] using hx
  have hsub : Set.Ioo (x₀ - r) (x₀ + r) ⊆ Set.Ioo (x - (r + δ)) (x + (r + δ)) := by
    intro y hy
    have h1 := abs_lt.mp hdist
    exact ⟨by linarith [hy.1, h1.1, h1.2], by linarith [hy.2, h1.1, h1.2]⟩
  have hI_le : I ≤ ∫⁻ y in Set.Ioo (x - (r + δ)) (x + (r + δ)), g y :=
    lintegral_mono_set hsub
  have hr'_pos : 0 < r + δ := by linarith
  have h2r'_pos : 0 < 2 * (r + δ) := by linarith
  have hof'_ne0 : ENNReal.ofReal (2 * (r + δ)) ≠ 0 := (ENNReal.ofReal_pos.mpr h2r'_pos).ne'
  have hof'_top : ENNReal.ofReal (2 * (r + δ)) ≠ ∞ := ENNReal.ofReal_ne_top
  have hlt_avg : t < (ENNReal.ofReal (2 * (r + δ)))⁻¹ *
      ∫⁻ y in Set.Ioo (x - (r + δ)) (x + (r + δ)), g y := by
    have hmul : t * ENNReal.ofReal (2 * (r + δ)) <
        ∫⁻ y in Set.Ioo (x - (r + δ)) (x + (r + δ)), g y := lt_of_lt_of_le hδ_lt hI_le
    have h2 := ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr hof'_top)
      (ENNReal.inv_ne_top.mpr hof'_ne0) hmul
    have hcancel : (ENNReal.ofReal (2 * (r + δ)))⁻¹ * (t * ENNReal.ofReal (2 * (r + δ))) = t := by
      rw [mul_comm t, ← mul_assoc, ENNReal.inv_mul_cancel hof'_ne0 hof'_top, one_mul]
    rwa [hcancel] at h2
  exact lt_of_lt_of_le hlt_avg (le_iSup₂_of_le (r + δ) hr'_pos le_rfl)

private lemma measurable_hlMax (g : ℝ → ℝ≥0∞) : Measurable (hlMax g) :=
  measurable_of_Ioi (fun t => (isOpen_lt_hlMax g t).measurableSet)

/-- Finite 1D Vitali 3x covering lemma for open centered intervals. -/
private lemma finite_vitali_1d :
    ∀ n : ℕ, ∀ s : Finset (ℝ × ℝ), s.card ≤ n → (∀ p ∈ s, 0 < p.2) →
      ∃ J : Finset (ℝ × ℝ), J ⊆ s ∧
        Set.PairwiseDisjoint (J : Set (ℝ × ℝ)) (fun p => Set.Ioo (p.1 - p.2) (p.1 + p.2)) ∧
        ∀ p ∈ s, ∃ q ∈ J, Set.Ioo (p.1 - p.2) (p.1 + p.2) ⊆
          Set.Ioo (q.1 - 3 * q.2) (q.1 + 3 * q.2) := by
  intro n
  induction n with
  | zero =>
    intro s hs _
    have hempty : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst hempty
    exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | succ n ih =>
    intro s hs hpos
    by_cases hne : s.Nonempty
    · obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image s Prod.snd hne
      classical
      let s' : Finset (ℝ × ℝ) :=
        s.filter (fun p => Disjoint (Set.Ioo (p.1 - p.2) (p.1 + p.2))
          (Set.Ioo (m.1 - m.2) (m.1 + m.2)))
      have hm_not : m ∉ s' := by
        simp only [s', Finset.mem_filter, not_and]
        intro _ hdisj
        have hm_in : m.1 ∈ Set.Ioo (m.1 - m.2) (m.1 + m.2) :=
          ⟨by linarith [hpos m hm_mem], by linarith [hpos m hm_mem]⟩
        exact Set.disjoint_left.mp hdisj hm_in hm_in
      have hs'_lt : s'.card < s.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ s, fun heq => hm_not (heq ▸ hm_mem)⟩)
      have hs'_le : s'.card ≤ n := Nat.le_of_lt_succ (lt_of_lt_of_le hs'_lt hs)
      have hs'_pos : ∀ p ∈ s', 0 < p.2 := fun p hp => hpos p (Finset.filter_subset _ s hp)
      obtain ⟨J', hJ'_sub, hJ'_disj, hJ'_cov⟩ := ih s' hs'_le hs'_pos
      refine ⟨insert m J', ?_, ?_, ?_⟩
      · exact Finset.insert_subset hm_mem (hJ'_sub.trans (Finset.filter_subset _ s))
      · rw [Finset.coe_insert]
        refine Set.pairwiseDisjoint_insert.mpr ⟨hJ'_disj, fun p hp _ => ?_⟩
        exact ((Finset.mem_filter.mp (hJ'_sub hp)).2).symm
      · intro p hp
        by_cases hp' : p ∈ s'
        · obtain ⟨q, hq_mem, hq_sub⟩ := hJ'_cov p hp'
          exact ⟨q, Finset.mem_insert_of_mem hq_mem, hq_sub⟩
        · refine ⟨m, Finset.mem_insert_self m J', ?_⟩
          have hnot_disj : ¬ Disjoint (Set.Ioo (p.1 - p.2) (p.1 + p.2))
              (Set.Ioo (m.1 - m.2) (m.1 + m.2)) := by
            intro hd
            exact hp' (Finset.mem_filter.mpr ⟨hp, hd⟩)
          rw [Set.not_disjoint_iff] at hnot_disj
          obtain ⟨z, hzp, hzm⟩ := hnot_disj
          have hple : p.2 ≤ m.2 := hm_max p hp
          intro y hy
          exact ⟨by linarith [hy.1, hzp.2, hzm.1, hple],
            by linarith [hy.2, hzp.1, hzm.2, hple]⟩
    · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hempty
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

/-- Weak-type `(1, 1)` inequality for the 1D Hardy-Littlewood maximal function. -/
private lemma hlMax_weak_type_one (g : ℝ → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    volume {x : ℝ | ENNReal.ofReal t < hlMax g x} ≤ ENNReal.ofReal (3 / t) * ∫⁻ y : ℝ, g y := by
  let U : Set ℝ := {x : ℝ | ENNReal.ofReal t < hlMax g x}
  have hU_open : IsOpen U := isOpen_lt_hlMax g (ENNReal.ofReal t)
  rw [hU_open.measure_eq_iSup_isCompact]
  refine iSup₂_le (fun K hKU => iSup_le (fun hK_comp => ?_))
  have hchoice : ∀ x : K, ∃ r : ℝ, 0 < r ∧
      ENNReal.ofReal t * ENNReal.ofReal (2 * r) ≤ ∫⁻ y in Set.Ioo (x.1 - r) (x.1 + r), g y := by
    intro x
    have hxU : ENNReal.ofReal t < hlMax g x.1 := hKU x.2
    obtain ⟨r, hr_lt⟩ := lt_iSup_iff.mp hxU
    obtain ⟨hr_mem, hr_lt⟩ := lt_iSup_iff.mp hr_lt
    have hr : 0 < r := hr_mem
    have hr2 : 0 < 2 * r := by linarith
    have hof_ne0 : ENNReal.ofReal (2 * r) ≠ 0 := (ENNReal.ofReal_pos.mpr hr2).ne'
    have hof_top : ENNReal.ofReal (2 * r) ≠ ∞ := ENNReal.ofReal_ne_top
    have hle : ENNReal.ofReal t * ENNReal.ofReal (2 * r) ≤
        ∫⁻ y in Set.Ioo (x.1 - r) (x.1 + r), g y := by
      have h1 := mul_le_mul' hr_lt.le (le_refl (ENNReal.ofReal (2 * r)))
      rwa [mul_comm ((ENNReal.ofReal (2 * r))⁻¹), mul_assoc,
        ENNReal.inv_mul_cancel hof_ne0 hof_top, mul_one] at h1
    exact ⟨r, hr, hle⟩
  choose r hr_pos hr_bound using hchoice
  have hcov : K ⊆ ⋃ x : K, Set.Ioo (x.1 - r x) (x.1 + r x) := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    exact ⟨by linarith [hr_pos ⟨y, hy⟩], by linarith [hr_pos ⟨y, hy⟩]⟩
  obtain ⟨F, hF_cov⟩ := hK_comp.elim_finite_subcover
    (fun x : K => Set.Ioo (x.1 - r x) (x.1 + r x))
    (fun _ => isOpen_Ioo) hcov
  classical
  let s : Finset (ℝ × ℝ) := F.image (fun x : K => (x.1, r x))
  have hs_pos : ∀ p ∈ s, 0 < p.2 := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    exact hr_pos x
  have hs_bound : ∀ p ∈ s, ENNReal.ofReal t * ENNReal.ofReal (2 * p.2) ≤
      ∫⁻ y in Set.Ioo (p.1 - p.2) (p.1 + p.2), g y := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    exact hr_bound x
  obtain ⟨J, hJ_sub, hJ_disj, hJ_cov⟩ := finite_vitali_1d s.card s le_rfl hs_pos
  have hK_sub_J : K ⊆ ⋃ q ∈ J, Set.Ioo (q.1 - 3 * q.2) (q.1 + 3 * q.2) := by
    intro y hy
    obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF_cov hy)
    have hmem_s : (x.1, r x) ∈ s := Finset.mem_image_of_mem _ hxF
    obtain ⟨q, hqJ, hq_sub⟩ := hJ_cov (x.1, r x) hmem_s
    exact Set.mem_biUnion hqJ (hq_sub hyx)
  have hvol_K : volume K ≤ ∑ q ∈ J, ENNReal.ofReal (6 * q.2) := by
    calc
      volume K ≤ volume (⋃ q ∈ J, Set.Ioo (q.1 - 3 * q.2) (q.1 + 3 * q.2)) :=
        measure_mono hK_sub_J
      _ ≤ ∑ q ∈ J, volume (Set.Ioo (q.1 - 3 * q.2) (q.1 + 3 * q.2)) :=
        measure_biUnion_finset_le J _
      _ = ∑ q ∈ J, ENNReal.ofReal (6 * q.2) := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [Real.volume_Ioo]
        congr 1
        ring
  have h6_eq : ∀ q ∈ J, ENNReal.ofReal (6 * q.2) =
      ENNReal.ofReal (3 / t) * (ENNReal.ofReal t * ENNReal.ofReal (2 * q.2)) := by
    intro q hq
    have hq_pos : 0 < q.2 := hs_pos q (hJ_sub hq)
    rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (div_nonneg (by norm_num) ht.le)]
    congr 1
    field_simp [ht.ne']
    ring
  calc
    volume K ≤ ∑ q ∈ J, ENNReal.ofReal (6 * q.2) := hvol_K
    _ = ∑ q ∈ J, ENNReal.ofReal (3 / t) * (ENNReal.ofReal t * ENNReal.ofReal (2 * q.2)) :=
      Finset.sum_congr rfl h6_eq
    _ = ENNReal.ofReal (3 / t) * ∑ q ∈ J, ENNReal.ofReal t * ENNReal.ofReal (2 * q.2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (3 / t) * ∑ q ∈ J, ∫⁻ y in Set.Ioo (q.1 - q.2) (q.1 + q.2), g y := by
      refine mul_le_mul' le_rfl ?_
      exact Finset.sum_le_sum (fun q hq => hs_bound q (hJ_sub hq))
    _ = ENNReal.ofReal (3 / t) *
          ∫⁻ y in (⋃ q ∈ J, Set.Ioo (q.1 - q.2) (q.1 + q.2)), g y := by
      rw [lintegral_biUnion_finset hJ_disj (fun _ _ => measurableSet_Ioo)]
    _ ≤ ENNReal.ofReal (3 / t) * ∫⁻ y : ℝ, g y :=
      mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

/-- Evaluation of `∫⁻ t in Ioo 0 c, ENNReal.ofReal (t ^ r)` for `r > -1` and `c > 0`. -/
private lemma lintegral_Ioo_rpow {r c : ℝ} (hr : -1 < r) (hc : 0 < c) :
    ∫⁻ t in Set.Ioo (0 : ℝ) c, ENNReal.ofReal (t ^ r) =
      ENNReal.ofReal (c ^ (r + 1) / (r + 1)) := by
  have hint_iv : IntervalIntegrable (fun t : ℝ => t ^ r) volume 0 c :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hint_Ioc : IntegrableOn (fun t : ℝ => t ^ r) (Set.Ioc 0 c) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).mp hint_iv
  have hIoo_Ioc : (volume : Measure ℝ).restrict (Set.Ioo 0 c) =
      (volume : Measure ℝ).restrict (Set.Ioc 0 c) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [hIoo_Ioc]
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioc 0 c)] (fun t : ℝ => t ^ r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le r
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn]
  congr 1
  rw [← intervalIntegral.integral_of_le hc.le, integral_rpow (Or.inl hr)]
  have hr1 : 0 < r + 1 := by linarith
  rw [Real.zero_rpow hr1.ne', sub_zero]

/-- `ℝ≥0∞` power layer-cake formula: for `a > 0` and measurable `h : ℝ → ℝ≥0∞`,
`∫⁻ x, (h x) ^ a = ENNReal.ofReal a * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (a - 1)) * vol {x | t < h x}`. -/
private lemma lintegral_rpow_eq_layercake {a : ℝ} (ha : 0 < a)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x : ℝ, h x ^ a =
      ENNReal.ofReal a *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1)) *
          volume {x : ℝ | ENNReal.ofReal t < h x} := by
  have hpt : ∀ y : ℝ≥0∞, y ^ a =
      ENNReal.ofReal a *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          if ENNReal.ofReal t < y then ENNReal.ofReal (t ^ (a - 1)) else 0 := by
    intro y
    by_cases hy0 : y = 0
    · simp [hy0, ENNReal.zero_rpow_of_pos ha]
    · by_cases hytop : y = ∞
      · rw [hytop, ENNReal.top_rpow_of_pos ha]
        have hinf : (∫⁻ t in Set.Ioi (0 : ℝ),
            if ENNReal.ofReal t < ∞ then ENNReal.ofReal (t ^ (a - 1)) else 0) = ∞ := by
          rw [eq_top_iff]
          refine le_of_forall_lt (fun M hM => ?_)
          let c : ℝ := max 1 ((a * (M.toReal + 1)) ^ a⁻¹)
          have hc_pos : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
          have hsub : Set.Ioo (0 : ℝ) c ⊆ Set.Ioi (0 : ℝ) := fun t ht => ht.1
          have hge : ENNReal.ofReal (c ^ a / a) ≤
              ∫⁻ t in Set.Ioi (0 : ℝ),
                if ENNReal.ofReal t < ∞ then ENNReal.ofReal (t ^ (a - 1)) else 0 := by
            have h1 := lintegral_Ioo_rpow (r := a - 1) (c := c) (by linarith) hc_pos
            have h2 : a - 1 + 1 = a := by ring
            rw [h2] at h1
            rw [← h1]
            calc
              ∫⁻ t in Set.Ioo (0 : ℝ) c, ENNReal.ofReal (t ^ (a - 1))
                  = ∫⁻ t in Set.Ioo (0 : ℝ) c,
                      if ENNReal.ofReal t < ∞ then ENNReal.ofReal (t ^ (a - 1)) else 0 := by
                    refine lintegral_congr (fun t => ?_)
                    simp [ENNReal.ofReal_lt_top]
              _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
                    if ENNReal.ofReal t < ∞ then ENNReal.ofReal (t ^ (a - 1)) else 0 :=
                lintegral_mono_set hsub
          refine lt_of_lt_of_le ?_ hge
          have hMfin : M ≠ ∞ := hM.ne
          rw [← ENNReal.ofReal_toReal hMfin]
          refine (ENNReal.ofReal_lt_ofReal_iff (div_pos (Real.rpow_pos_of_pos hc_pos _) ha)).mpr ?_
          have hbase_nn : 0 ≤ a * (M.toReal + 1) :=
            mul_nonneg ha.le (by linarith [ENNReal.toReal_nonneg (a := M)])
          have hca : a * (M.toReal + 1) ≤ c ^ a := by
            calc
              a * (M.toReal + 1) = ((a * (M.toReal + 1)) ^ a⁻¹) ^ a := by
                rw [← Real.rpow_mul hbase_nn, inv_mul_cancel₀ ha.ne', Real.rpow_one]
              _ ≤ c ^ a := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) (le_max_right _ _) ha.le
          have hdiv : M.toReal + 1 ≤ c ^ a / a := (le_div_iff₀ ha).mpr (by linarith)
          linarith
        rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne']
      · have hy_pos : 0 < y.toReal := ENNReal.toReal_pos hy0 hytop
        have hIoo : (∫⁻ t in Set.Ioi (0 : ℝ),
            if ENNReal.ofReal t < y then ENNReal.ofReal (t ^ (a - 1)) else 0) =
            ∫⁻ t in Set.Ioo (0 : ℝ) y.toReal, ENNReal.ofReal (t ^ (a - 1)) := by
          have hset : Set.Ioo (0 : ℝ) y.toReal =
              Set.Ioi (0 : ℝ) ∩ {t : ℝ | ENNReal.ofReal t < y} := by
            ext t
            simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨ht0, hty⟩
              refine ⟨ht0, ?_⟩
              rw [← ENNReal.ofReal_toReal hytop]
              exact (ENNReal.ofReal_lt_ofReal_iff hy_pos).mpr hty
            · rintro ⟨ht0, hty⟩
              refine ⟨ht0, ?_⟩
              rw [← ENNReal.ofReal_toReal hytop] at hty
              exact (ENNReal.ofReal_lt_ofReal_iff hy_pos).mp hty
          have hind : ∀ t : ℝ,
              (if ENNReal.ofReal t < y then ENNReal.ofReal (t ^ (a - 1)) else 0) =
                {s : ℝ | ENNReal.ofReal s < y}.indicator (fun s => ENNReal.ofReal (s ^ (a - 1))) t := by
            intro t
            by_cases hlt : ENNReal.ofReal t < y
            · simp [Set.indicator, hlt]
            · simp [Set.indicator, hlt]
          simp_rw [hind]
          have hmeas_lt : MeasurableSet {s : ℝ | ENNReal.ofReal s < y} :=
            measurableSet_lt ENNReal.measurable_ofReal measurable_const
          rw [lintegral_indicator hmeas_lt, Measure.restrict_restrict hmeas_lt,
            Set.inter_comm, ← hset]
        rw [hIoo, lintegral_Ioo_rpow (by linarith) hy_pos]
        have h2 : a - 1 + 1 = a := by ring
        rw [h2, ← ENNReal.ofReal_mul ha.le]
        have hcancel : a * (y.toReal ^ a / a) = y.toReal ^ a := by field_simp [ha.ne']
        rw [hcancel, ← ENNReal.ofReal_rpow_of_pos hy_pos, ENNReal.ofReal_toReal hytop]
  simp_rw [hpt]
  have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
      if ENNReal.ofReal p.2 < h p.1 then ENNReal.ofReal (p.2 ^ (a - 1)) else 0) :=
    Measurable.ite
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hh.comp measurable_fst))
      ((measurable_snd.pow_const (a - 1)).ennreal_ofReal)
      measurable_const
  rw [lintegral_const_mul _ (hmeas_prod.lintegral_prod_right')]
  congr 1
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  refine lintegral_congr (fun t => ?_)
  have hind : ∀ x : ℝ,
      (if ENNReal.ofReal t < h x then ENNReal.ofReal (t ^ (a - 1)) else 0) =
        {x : ℝ | ENNReal.ofReal t < h x}.indicator (fun _ => ENNReal.ofReal (t ^ (a - 1))) x := by
    intro x
    by_cases hlt : ENNReal.ofReal t < h x
    · simp [Set.indicator, hlt]
    · simp [Set.indicator, hlt]
  simp_rw [hind]
  rw [lintegral_indicator (measurableSet_lt measurable_const hh), lintegral_const,
    Measure.restrict_apply_univ]

/-- Strong-type `(A, A)` inequality (`1 < A < ∞`) for the 1D Hardy-Littlewood maximal function
via Marcinkiewicz real interpolation. -/
private lemma hlMax_strong_type {A : ℝ} (hA : 1 < A) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : ℝ, hlMax g x ^ A ≤
      ENNReal.ofReal (6 * A * (2 : ℝ) ^ (A - 1) / (A - 1)) * ∫⁻ x : ℝ, g x ^ A := by
  have hA0 : 0 < A := lt_trans zero_lt_one hA
  have hAm1 : 0 < A - 1 := sub_pos.mpr hA
  rw [lintegral_rpow_eq_layercake hA0 (measurable_hlMax g)]
  have htail : ∀ t : ℝ, 0 < t →
      volume {x : ℝ | ENNReal.ofReal t < hlMax g x} ≤
        ENNReal.ofReal (6 / t) *
          ∫⁻ x : ℝ, if ENNReal.ofReal (t / 2) < g x then g x else 0 := by
    intro t ht
    let g₁ : ℝ → ℝ≥0∞ := fun y => if ENNReal.ofReal (t / 2) < g y then g y else 0
    let g₂ : ℝ → ℝ≥0∞ := fun y => if ENNReal.ofReal (t / 2) < g y then 0 else g y
    have hg₁_meas : Measurable g₁ :=
      Measurable.ite (measurableSet_lt measurable_const hg) hg measurable_const
    have hsplit : g = fun y => g₁ y + g₂ y := by
      funext y
      dsimp only [g₁, g₂]
      split_ifs <;> simp
    have hg₂_le : ∀ y, g₂ y ≤ ENNReal.ofReal (t / 2) := by
      intro y
      dsimp only [g₂]
      split_ifs with hlt
      · exact zero_le
      · exact le_of_not_gt hlt
    have hsub : {x : ℝ | ENNReal.ofReal t < hlMax g x} ⊆
        {x : ℝ | ENNReal.ofReal (t / 2) < hlMax g₁ x} := by
      intro x hx
      by_contra hle
      have h1 : hlMax g₁ x ≤ ENNReal.ofReal (t / 2) := le_of_not_gt hle
      have h2 : hlMax g₂ x ≤ ENNReal.ofReal (t / 2) := hlMax_le_const hg₂_le x
      have h3 : hlMax g x ≤ ENNReal.ofReal t := by
        calc
          hlMax g x = hlMax (fun y => g₁ y + g₂ y) x := by rw [← hsplit]
          _ ≤ hlMax g₁ x + hlMax g₂ x := hlMax_add_le hg₁_meas x
          _ ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := add_le_add h1 h2
          _ = ENNReal.ofReal t := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
            congr 1
            ring
      exact not_lt_of_ge h3 hx
    calc
      volume {x : ℝ | ENNReal.ofReal t < hlMax g x}
          ≤ volume {x : ℝ | ENNReal.ofReal (t / 2) < hlMax g₁ x} := measure_mono hsub
      _ ≤ ENNReal.ofReal (3 / (t / 2)) * ∫⁻ y : ℝ, g₁ y :=
        hlMax_weak_type_one g₁ (half_pos ht)
      _ = ENNReal.ofReal (6 / t) *
            ∫⁻ x : ℝ, if ENNReal.ofReal (t / 2) < g x then g x else 0 := by
        congr 2
        ring
  have hstep1 :
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (A - 1)) * volume {x : ℝ | ENNReal.ofReal t < hlMax g x} ≤
      ENNReal.ofReal 6 *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ∫⁻ x : ℝ, if ENNReal.ofReal (t / 2) < g x
            then g x * ENNReal.ofReal (t ^ (A - 2)) else 0 := by
    have hmeas_inner : Measurable (fun p : ℝ × ℝ =>
        if ENNReal.ofReal (p.1 / 2) < g p.2
        then g p.2 * ENNReal.ofReal (p.1 ^ (A - 2)) else 0) :=
      Measurable.ite
        (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_fst.div_const 2))
          (hg.comp measurable_snd))
        ((hg.comp measurable_snd).mul ((measurable_fst.pow_const (A - 2)).ennreal_ofReal))
        measurable_const
    rw [← lintegral_const_mul _ (hmeas_inner.lintegral_prod_right')]
    refine setLIntegral_mono_ae' measurableSet_Ioi ?_
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    have ht0 : 0 < t := ht
    have hcoeff : ENNReal.ofReal (t ^ (A - 1)) * ENNReal.ofReal (6 / t) =
        ENNReal.ofReal 6 * ENNReal.ofReal (t ^ (A - 2)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
      congr 1
      have hpow : t ^ (A - 1) * t⁻¹ = t ^ (A - 2) := by
        rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0]
        congr 1
        ring
      calc
        t ^ (A - 1) * (6 / t) = 6 * (t ^ (A - 1) * t⁻¹) := by ring
        _ = 6 * t ^ (A - 2) := by rw [hpow]
    have hmeas_t : Measurable (fun x : ℝ => if ENNReal.ofReal (t / 2) < g x then g x else 0) :=
      Measurable.ite (measurableSet_lt measurable_const hg) hg measurable_const
    calc
      ENNReal.ofReal (t ^ (A - 1)) * volume {x : ℝ | ENNReal.ofReal t < hlMax g x}
          ≤ ENNReal.ofReal (t ^ (A - 1)) *
              (ENNReal.ofReal (6 / t) *
                ∫⁻ x : ℝ, if ENNReal.ofReal (t / 2) < g x then g x else 0) :=
        mul_le_mul' le_rfl (htail t ht0)
      _ = ENNReal.ofReal 6 *
            ((∫⁻ x : ℝ, if ENNReal.ofReal (t / 2) < g x then g x else 0) *
              ENNReal.ofReal (t ^ (A - 2))) := by
        rw [← mul_assoc, hcoeff, mul_assoc, mul_comm (ENNReal.ofReal (t ^ (A - 2)))]
      _ = ENNReal.ofReal 6 *
            ∫⁻ x : ℝ, if ENNReal.ofReal (t / 2) < g x
              then g x * ENNReal.ofReal (t ^ (A - 2)) else 0 := by
        congr 1
        rw [← lintegral_mul_const _ hmeas_t]
        refine lintegral_congr (fun x => ?_)
        split_ifs <;> simp
  have hmeas_swap : Measurable (fun p : ℝ × ℝ =>
      if ENNReal.ofReal (p.1 / 2) < g p.2
      then g p.2 * ENNReal.ofReal (p.1 ^ (A - 2)) else 0) :=
    Measurable.ite
      (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_fst.div_const 2))
        (hg.comp measurable_snd))
      ((hg.comp measurable_snd).mul ((measurable_fst.pow_const (A - 2)).ennreal_ofReal))
      measurable_const
  have hswap :
      (∫⁻ t in Set.Ioi (0 : ℝ),
        ∫⁻ x : ℝ, if ENNReal.ofReal (t / 2) < g x
          then g x * ENNReal.ofReal (t ^ (A - 2)) else 0) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (A - 1) / (A - 1)) * ∫⁻ x : ℝ, g x ^ A := by
    rw [lintegral_lintegral_swap hmeas_swap.aemeasurable, ← lintegral_const_mul _ (hg.pow_const A)]
    refine lintegral_mono (fun x => ?_)
    let y := g x
    change (∫⁻ t in Set.Ioi (0 : ℝ),
        if ENNReal.ofReal (t / 2) < y then y * ENNReal.ofReal (t ^ (A - 2)) else 0) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (A - 1) / (A - 1)) * y ^ A
    by_cases hy0 : y = 0
    · simp [hy0]
    · by_cases hytop : y = ∞
      · have hc_pos : 0 < (2 : ℝ) ^ (A - 1) / (A - 1) :=
          div_pos (Real.rpow_pos_of_pos two_pos _) hAm1
        rw [hytop, ENNReal.top_rpow_of_pos hA0,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
        exact le_top
      · have hy_pos : 0 < y.toReal := ENNReal.toReal_pos hy0 hytop
        have hIoo : (∫⁻ t in Set.Ioi (0 : ℝ),
            if ENNReal.ofReal (t / 2) < y then y * ENNReal.ofReal (t ^ (A - 2)) else 0) =
            y * ∫⁻ t in Set.Ioo (0 : ℝ) (2 * y.toReal), ENNReal.ofReal (t ^ (A - 2)) := by
          have hpull : ∀ t : ℝ,
              (if ENNReal.ofReal (t / 2) < y then y * ENNReal.ofReal (t ^ (A - 2)) else 0) =
                y * ({s : ℝ | ENNReal.ofReal (s / 2) < y}.indicator
                  (fun s => ENNReal.ofReal (s ^ (A - 2))) t) := by
            intro t
            by_cases hlt : ENNReal.ofReal (t / 2) < y
            · simp [Set.indicator, hlt]
            · simp [Set.indicator, hlt]
          simp_rw [hpull]
          have hmeas_lt : MeasurableSet {s : ℝ | ENNReal.ofReal (s / 2) < y} :=
            measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_id.div_const 2))
              measurable_const
          have hind_meas : Measurable ({s : ℝ | ENNReal.ofReal (s / 2) < y}.indicator
              (fun s => ENNReal.ofReal (s ^ (A - 2)))) :=
            ((measurable_id.pow_const (A - 2)).ennreal_ofReal).indicator hmeas_lt
          rw [lintegral_const_mul _ hind_meas]
          congr 1
          rw [lintegral_indicator hmeas_lt, Measure.restrict_restrict hmeas_lt]
          have hset : {s : ℝ | ENNReal.ofReal (s / 2) < y} ∩ Set.Ioi (0 : ℝ) =
              Set.Ioo (0 : ℝ) (2 * y.toReal) := by
            ext t
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ioo]
            constructor
            · rintro ⟨hlt, ht0⟩
              refine ⟨ht0, ?_⟩
              rw [← ENNReal.ofReal_toReal hytop] at hlt
              have hdiv : t / 2 < y.toReal := (ENNReal.ofReal_lt_ofReal_iff hy_pos).mp hlt
              linarith
            · rintro ⟨ht0, ht2y⟩
              refine ⟨?_, ht0⟩
              rw [← ENNReal.ofReal_toReal hytop]
              exact (ENNReal.ofReal_lt_ofReal_iff hy_pos).mpr (by linarith)
          rw [hset]
        rw [hIoo, lintegral_Ioo_rpow (by linarith) (by linarith)]
        have h2 : A - 2 + 1 = A - 1 := by ring
        let Y : ℝ := y.toReal
        have hy_eq : y = ENNReal.ofReal Y := (ENNReal.ofReal_toReal hytop).symm
        change y * ENNReal.ofReal ((2 * Y) ^ (A - 2 + 1) / (A - 2 + 1)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (A - 1) / (A - 1)) * y ^ A
        rw [h2, hy_eq, ← ENNReal.ofReal_mul hy_pos.le,
          ENNReal.ofReal_rpow_of_pos hy_pos,
          ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg two_pos.le _) hAm1.le)]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        rw [Real.mul_rpow two_pos.le hy_pos.le]
        have hyA : Y * Y ^ (A - 1) = Y ^ A := by
          conv_lhs => arg 1; rw [← Real.rpow_one Y]
          rw [← Real.rpow_add hy_pos]
          congr 1
          ring
        calc
          Y * ((2 : ℝ) ^ (A - 1) * Y ^ (A - 1) / (A - 1))
              = (2 : ℝ) ^ (A - 1) / (A - 1) * (Y * Y ^ (A - 1)) := by ring
          _ = (2 : ℝ) ^ (A - 1) / (A - 1) * Y ^ A := by rw [hyA]
  calc
    ENNReal.ofReal A *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (A - 1)) * volume {x : ℝ | ENNReal.ofReal t < hlMax g x}
        ≤ ENNReal.ofReal A * (ENNReal.ofReal 6 *
            ∫⁻ t in Set.Ioi (0 : ℝ),
              ∫⁻ x : ℝ, if ENNReal.ofReal (t / 2) < g x
                then g x * ENNReal.ofReal (t ^ (A - 2)) else 0) :=
      mul_le_mul' le_rfl hstep1
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal 6 *
          (ENNReal.ofReal ((2 : ℝ) ^ (A - 1) / (A - 1)) * ∫⁻ x : ℝ, g x ^ A)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl hswap)
    _ = ENNReal.ofReal (6 * A * (2 : ℝ) ^ (A - 1) / (A - 1)) * ∫⁻ x : ℝ, g x ^ A := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hA0.le,
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ A * 6)]
      congr 2
      ring

end HardyLittlewoodMaximal

section HedbergHLS

/-- 1D Riesz potential of order `1 - lam` (`0 < lam < 1`). -/
private noncomputable def riesz1D (lam : ℝ) (g : ℝ → ℝ≥0∞) (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ w : ℝ, g w * ENNReal.ofReal (|v - w| ^ (-lam))

/-- Near part of Hedberg's splitting (`|v - w| < R`) via dyadic annuli. -/
private lemma riesz1D_near_le {lam R : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hR : 0 < R)
    (g : ℝ → ℝ≥0∞) (v : ℝ) :
    (∫⁻ w in {w : ℝ | |v - w| < R}, g w * ENNReal.ofReal (|v - w| ^ (-lam))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 + lam) / (1 - (2 : ℝ) ^ (lam - 1)) * R ^ (1 - lam)) *
        hlMax g v := by
  let S : Set ℝ := {w : ℝ | |v - w| < R}
  let Ak : ℕ → Set ℝ := fun k =>
    {w : ℝ | R / (2 : ℝ) ^ (k + 1) ≤ |v - w| ∧ |v - w| < R / (2 : ℝ) ^ k}
  have hS_ae : (volume : Measure ℝ).restrict S = (volume : Measure ℝ).restrict (S \ {v}) := by
    refine Measure.restrict_congr_set ?_
    have hnull : volume ({v} : Set ℝ) = 0 := Real.volume_singleton
    exact (Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨by simp,
      measure_mono_null (fun x hx => by
        simp only [Set.mem_sdiff, not_and, not_not] at hx
        exact hx.2 hx.1) hnull⟩))
  have hcov : S \ {v} ⊆ ⋃ k : ℕ, Ak k := by
    intro w hw
    have hlt : |v - w| < R := hw.1
    have hne : w ≠ v := hw.2
    have hpos : 0 < |v - w| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    have hex : ∃ k : ℕ, R / (2 : ℝ) ^ (k + 1) ≤ |v - w| := by
      obtain ⟨n, hn⟩ := exists_nat_gt (R / |v - w|)
      refine ⟨n, ?_⟩
      have h2n : (n : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        have hnat : n ≤ 2 ^ (n + 1) := le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
        exact_mod_cast hnat
      have hdiv : R / |v - w| ≤ (2 : ℝ) ^ (n + 1) := le_trans hn.le h2n
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      rw [div_le_iff₀ hpow_pos]
      have hmul := (div_le_iff₀ hpos).mp hdiv
      linarith
    classical
    refine Set.mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    cases hk : Nat.find hex with
    | zero => simpa using hlt
    | succ m =>
      have hm_lt : m < Nat.find hex := by omega
      have hmin := Nat.find_min hex hm_lt
      exact lt_of_not_ge hmin
  have hann : ∀ k : ℕ,
      (∫⁻ w in Ak k, g w * ENNReal.ofReal (|v - w| ^ (-lam))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (1 + lam) * R ^ (1 - lam)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (lam - 1))) ^ k * hlMax g v := by
    intro k
    have hrad_pos : 0 < R / (2 : ℝ) ^ k := by positivity
    have hrad1_pos : 0 < R / (2 : ℝ) ^ (k + 1) := by positivity
    have hAk_sub : Ak k ⊆ Set.Ioo (v - R / (2 : ℝ) ^ k) (v + R / (2 : ℝ) ^ k) := by
      intro w hw
      have h1 := abs_lt.mp hw.2
      exact ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩
    have hker_le : ∀ w ∈ Ak k,
        g w * ENNReal.ofReal (|v - w| ^ (-lam)) ≤
          ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-lam)) * g w := by
      intro w hw
      rw [mul_comm (g w)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      exact Real.rpow_le_rpow_of_nonpos hrad1_pos hw.1 (by linarith)
    have havg_le : (∫⁻ w in Set.Ioo (v - R / (2 : ℝ) ^ k) (v + R / (2 : ℝ) ^ k), g w) ≤
        ENNReal.ofReal (2 * (R / (2 : ℝ) ^ k)) * hlMax g v := by
      have h1 : (ENNReal.ofReal (2 * (R / (2 : ℝ) ^ k)))⁻¹ *
          (∫⁻ w in Set.Ioo (v - R / (2 : ℝ) ^ k) (v + R / (2 : ℝ) ^ k), g w) ≤ hlMax g v :=
        le_iSup₂_of_le (R / (2 : ℝ) ^ k) hrad_pos le_rfl
      have h2r : 0 < 2 * (R / (2 : ℝ) ^ k) := by positivity
      have hne0 : ENNReal.ofReal (2 * (R / (2 : ℝ) ^ k)) ≠ 0 := (ENNReal.ofReal_pos.mpr h2r).ne'
      have htop : ENNReal.ofReal (2 * (R / (2 : ℝ) ^ k)) ≠ ∞ := ENNReal.ofReal_ne_top
      have h2 := mul_le_mul' (le_refl (ENNReal.ofReal (2 * (R / (2 : ℝ) ^ k)))) h1
      rwa [← mul_assoc, ENNReal.mul_inv_cancel hne0 htop, one_mul] at h2
    have hcoeff_eq :
        ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-lam)) *
          ENNReal.ofReal (2 * (R / (2 : ℝ) ^ k)) =
        ENNReal.ofReal ((2 : ℝ) ^ (1 + lam) * R ^ (1 - lam)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (lam - 1))) ^ k := by
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg two_pos.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hrad1_pos.le _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg hR.le _))]
      congr 1
      have hpow1 : (R / (2 : ℝ) ^ (k + 1)) ^ (-lam) =
          R ^ (-lam) * (2 : ℝ) ^ (((k : ℝ) + 1) * lam) := by
        rw [Real.div_rpow hR.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1)),
          div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1)),
          neg_neg, ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul two_pos.le]
        push_cast
        rfl
      have hpow2 : (2 : ℝ) * (R / (2 : ℝ) ^ k) =
          (2 : ℝ) ^ (1 - (k : ℝ)) * R := by
        rw [← Real.rpow_natCast (2 : ℝ) k, div_eq_mul_inv,
          ← Real.rpow_neg two_pos.le]
        calc
          (2 : ℝ) * (R * (2 : ℝ) ^ (-(k : ℝ))) = ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) * R := by
            rw [Real.rpow_one]; ring
          _ = (2 : ℝ) ^ (1 - (k : ℝ)) * R := by
            rw [← Real.rpow_add two_pos, sub_eq_add_neg]
      rw [hpow1, hpow2]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (lam - 1)) k, ← Real.rpow_mul two_pos.le]
      have hR_comb : R ^ (-lam) * R = R ^ (1 - lam) := by
        conv_lhs => arg 2; rw [← Real.rpow_one R]
        rw [← Real.rpow_add hR]
        congr 1
        ring
      have h2_comb : (2 : ℝ) ^ (((k : ℝ) + 1) * lam) * (2 : ℝ) ^ (1 - (k : ℝ)) =
          (2 : ℝ) ^ (1 + lam) * (2 : ℝ) ^ ((lam - 1) * (k : ℝ)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1
        ring
      calc
        R ^ (-lam) * (2 : ℝ) ^ (((k : ℝ) + 1) * lam) * ((2 : ℝ) ^ (1 - (k : ℝ)) * R)
            = ((2 : ℝ) ^ (((k : ℝ) + 1) * lam) * (2 : ℝ) ^ (1 - (k : ℝ))) * (R ^ (-lam) * R) := by
              ring
        _ = (2 : ℝ) ^ (1 + lam) * (2 : ℝ) ^ ((lam - 1) * (k : ℝ)) * R ^ (1 - lam) := by
          rw [h2_comb, hR_comb]
        _ = (2 : ℝ) ^ (1 + lam) * R ^ (1 - lam) * (2 : ℝ) ^ ((lam - 1) * (k : ℝ)) := by ring
    calc
      (∫⁻ w in Ak k, g w * ENNReal.ofReal (|v - w| ^ (-lam)))
          ≤ ∫⁻ w in Ak k, ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-lam)) * g w :=
        setLIntegral_mono_ae' (by
          have hm1 : Measurable (fun w : ℝ => |v - w|) := (measurable_const.sub measurable_id).abs
          exact (measurableSet_le measurable_const hm1).inter (measurableSet_lt hm1 measurable_const))
          (Filter.Eventually.of_forall hker_le)
      _ ≤ ∫⁻ w in Set.Ioo (v - R / (2 : ℝ) ^ k) (v + R / (2 : ℝ) ^ k),
            ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-lam)) * g w :=
        lintegral_mono_set hAk_sub
      _ = ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-lam)) *
            ∫⁻ w in Set.Ioo (v - R / (2 : ℝ) ^ k) (v + R / (2 : ℝ) ^ k), g w :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-lam)) *
            (ENNReal.ofReal (2 * (R / (2 : ℝ) ^ k)) * hlMax g v) :=
        mul_le_mul' le_rfl havg_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + lam) * R ^ (1 - lam)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (lam - 1))) ^ k * hlMax g v := by
        rw [← mul_assoc, hcoeff_eq]
  have hr_lt1 : (2 : ℝ) ^ (lam - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr_pos : 0 < (2 : ℝ) ^ (lam - 1) := Real.rpow_pos_of_pos two_pos _
  have hgeom : (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (lam - 1))) ^ k) =
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (lam - 1))⁻¹) := by
    rw [ENNReal.tsum_geometric]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr_pos.le,
      ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr_lt1)]
  calc
    (∫⁻ w in S, g w * ENNReal.ofReal (|v - w| ^ (-lam)))
        = ∫⁻ w in S \ {v}, g w * ENNReal.ofReal (|v - w| ^ (-lam)) := by rw [hS_ae]
    _ ≤ ∫⁻ w in ⋃ k : ℕ, Ak k, g w * ENNReal.ofReal (|v - w| ^ (-lam)) :=
      lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ w in Ak k, g w * ENNReal.ofReal (|v - w| ^ (-lam)) :=
      lintegral_iUnion_le Ak _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (1 + lam) * R ^ (1 - lam)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (lam - 1))) ^ k * hlMax g v :=
      ENNReal.tsum_le_tsum hann
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + lam) * R ^ (1 - lam)) *
          (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (lam - 1))) ^ k) * hlMax g v := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + lam) / (1 - (2 : ℝ) ^ (lam - 1)) * R ^ (1 - lam)) *
          hlMax g v := by
      rw [hgeom, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg two_pos.le _)
        (Real.rpow_nonneg hR.le _))]
      congr 2
      ring

/-- Tail integral `∫⁻ w in {w | R ≤ |v - w|}, ENNReal.ofReal (|v - w| ^ (-2 : ℝ)) ≤ 2 / R`. -/
private lemma lintegral_tail_inv_sq {R : ℝ} (hR : 0 < R) (v : ℝ) :
    (∫⁻ w in {w : ℝ | R ≤ |v - w|}, ENNReal.ofReal (|v - w| ^ (-2 : ℝ))) ≤
      ENNReal.ofReal (2 / R) := by
  have hIoi : (∫⁻ u in Set.Ioi R, ENNReal.ofReal (u ^ (-2 : ℝ))) = ENNReal.ofReal (R⁻¹) := by
    have hint : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Set.Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR
    have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi R)] (fun u : ℝ => u ^ (-2 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact Real.rpow_nonneg (lt_trans hR hu).le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR]
    congr 1
    have hexp : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
    ring
  have hsub : {w : ℝ | R ≤ |v - w|} ⊆ Set.Iic (v - R) ∪ Set.Ici (v + R) := by
    intro w hw
    rcases le_abs.mp (show R ≤ |v - w| from hw) with h1 | h2
    · exact Or.inl (show w ≤ v - R by linarith)
    · exact Or.inr (show v + R ≤ w by linarith)
  have hright : (∫⁻ w in Set.Ici (v + R), ENNReal.ofReal (|v - w| ^ (-2 : ℝ))) =
      ENNReal.ofReal (R⁻¹) := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have hshift : (∫⁻ w in Set.Ioi (v + R), ENNReal.ofReal (|v - w| ^ (-2 : ℝ))) =
        ∫⁻ u in Set.Ioi R, ENNReal.ofReal (u ^ (-2 : ℝ)) := by
      have hmp : MeasurePreserving (fun u : ℝ => v + u) volume volume :=
        measurePreserving_add_left volume v
      have hpre : (fun u : ℝ => v + u) ⁻¹' Set.Ioi (v + R) = Set.Ioi R := by
        ext u
        simp only [Set.mem_preimage, Set.mem_Ioi]
        constructor <;> intro h <;> linarith
      rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft v), hpre]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      have hu_pos : 0 < u := lt_trans hR hu
      have habs : |v - (v + u)| = u := by
        rw [show v - (v + u) = -u by ring, abs_neg, abs_of_pos hu_pos]
      rw [habs]
    rw [hshift, hIoi]
  have hleft : (∫⁻ w in Set.Iic (v - R), ENNReal.ofReal (|v - w| ^ (-2 : ℝ))) =
      ENNReal.ofReal (R⁻¹) := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    have hshift : (∫⁻ w in Set.Iio (v - R), ENNReal.ofReal (|v - w| ^ (-2 : ℝ))) =
        ∫⁻ u in Set.Ioi R, ENNReal.ofReal (u ^ (-2 : ℝ)) := by
      have hmp : MeasurePreserving (fun u : ℝ => v - u) volume volume := by
        have h1 := (measurePreserving_add_left (volume : Measure ℝ) v).comp
          (Measure.measurePreserving_neg (volume : Measure ℝ))
        simpa [Function.comp_def, sub_eq_add_neg] using h1
      have hpre : (fun u : ℝ => v - u) ⁻¹' Set.Iio (v - R) = Set.Ioi R := by
        ext u
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
        constructor <;> intro h <;> linarith
      rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subLeft v), hpre]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      have hu_pos : 0 < u := lt_trans hR hu
      have habs : |v - (v - u)| = u := by
        rw [show v - (v - u) = u by ring, abs_of_pos hu_pos]
      rw [habs]
    rw [hshift, hIoi]
  calc
    (∫⁻ w in {w : ℝ | R ≤ |v - w|}, ENNReal.ofReal (|v - w| ^ (-2 : ℝ)))
        ≤ ∫⁻ w in Set.Iic (v - R) ∪ Set.Ici (v + R), ENNReal.ofReal (|v - w| ^ (-2 : ℝ)) :=
      lintegral_mono_set hsub
    _ ≤ (∫⁻ w in Set.Iic (v - R), ENNReal.ofReal (|v - w| ^ (-2 : ℝ))) +
          (∫⁻ w in Set.Ici (v + R), ENNReal.ofReal (|v - w| ^ (-2 : ℝ))) :=
      lintegral_union_le _ _ _
    _ = ENNReal.ofReal (R⁻¹) + ENNReal.ofReal (R⁻¹) := by rw [hleft, hright]
    _ = ENNReal.ofReal (2 / R) := by
      rw [← ENNReal.ofReal_add (inv_nonneg.mpr hR.le) (inv_nonneg.mpr hR.le)]
      congr 1
      ring

/-- Far part of Hedberg's splitting (`R ≤ |v - w|`) via Hölder's inequality (`A` and `P`). -/
private lemma riesz1D_far_le {P R : ℝ} (hP : 2 < P) (hR : 0 < R)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (v : ℝ) :
    let A : ℝ := P / (P - 1)
    let lam : ℝ := 2 / P
    (∫⁻ w in {w : ℝ | R ≤ |v - w|}, g w * ENNReal.ofReal (|v - w| ^ (-lam))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 / P) * R ^ (-(1 / P))) * (∫⁻ w : ℝ, g w ^ A) ^ (1 / A) := by
  intro A lam
  have hP0 : 0 < P := lt_trans two_pos hP
  have hPm1 : 0 < P - 1 := by linarith
  have hA1 : 1 < A := by
    dsimp only [A]
    rw [one_lt_div hPm1]
    linarith
  have hA0 : 0 < A := lt_trans zero_lt_one hA1
  have hAP : A.HolderConjugate P := by
    rw [Real.holderConjugate_iff]
    refine ⟨hA1, ?_⟩
    dsimp only [A]
    field_simp [hP0.ne', hPm1.ne']
    ring
  let S : Set ℝ := {w : ℝ | R ≤ |v - w|}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const ((measurable_const.sub measurable_id).abs)
  have hker_meas : Measurable (fun w : ℝ => ENNReal.ofReal (|v - w| ^ (-lam))) :=
    (((measurable_const.sub measurable_id).abs).pow_const (-lam)).ennreal_ofReal
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hAP
    hg.aemeasurable hker_meas.aemeasurable
  have hfirst : (∫⁻ w in S, g w ^ A) ^ (1 / A) ≤ (∫⁻ w : ℝ, g w ^ A) ^ (1 / A) :=
    ENNReal.rpow_le_rpow (setLIntegral_le_lintegral S _) (div_nonneg zero_le_one hA0.le)
  have hsecond : (∫⁻ w in S, ENNReal.ofReal (|v - w| ^ (-lam)) ^ P) ^ (1 / P) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 / P) * R ^ (-(1 / P))) := by
    have hcongr : (∫⁻ w in S, ENNReal.ofReal (|v - w| ^ (-lam)) ^ P) =
        ∫⁻ w in S, ENNReal.ofReal (|v - w| ^ (-2 : ℝ)) := by
      refine setLIntegral_congr_fun hS_meas (fun w hw => ?_)
      have hdist : 0 < |v - w| := lt_of_lt_of_le hR hw
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hdist _),
        ← Real.rpow_mul hdist.le]
      congr 2
      dsimp only [lam]
      field_simp [hP0.ne']
    rw [hcongr]
    calc
      (∫⁻ w in S, ENNReal.ofReal (|v - w| ^ (-2 : ℝ))) ^ (1 / P)
          ≤ ENNReal.ofReal (2 / R) ^ (1 / P) :=
        ENNReal.rpow_le_rpow (lintegral_tail_inv_sq hR v) (div_nonneg zero_le_one hP0.le)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / P) * R ^ (-(1 / P))) := by
        rw [ENNReal.ofReal_rpow_of_pos (div_pos two_pos hR)]
        congr 1
        rw [Real.div_rpow two_pos.le hR.le, div_eq_mul_inv, Real.rpow_neg hR.le]
  calc
    (∫⁻ w in S, g w * ENNReal.ofReal (|v - w| ^ (-lam)))
        ≤ (∫⁻ w in S, g w ^ A) ^ (1 / A) *
            (∫⁻ w in S, ENNReal.ofReal (|v - w| ^ (-lam)) ^ P) ^ (1 / P) := hholder
    _ ≤ (∫⁻ w : ℝ, g w ^ A) ^ (1 / A) *
          ENNReal.ofReal ((2 : ℝ) ^ (1 / P) * R ^ (-(1 / P))) :=
      mul_le_mul' hfirst hsecond
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / P) * R ^ (-(1 / P))) *
          (∫⁻ w : ℝ, g w ^ A) ^ (1 / A) := mul_comm _ _

/-- Pointwise Hedberg bound for the 1D Riesz potential when `0 < ‖g‖_{L^A} < ∞`. -/
private lemma riesz1D_hedberg_pointwise {P : ℝ} (hP : 2 < P)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hN0 : (∫⁻ w : ℝ, g w ^ (P / (P - 1))) ^ (1 / (P / (P - 1))) ≠ 0)
    (hNtop : (∫⁻ w : ℝ, g w ^ (P / (P - 1))) ^ (1 / (P / (P - 1))) ≠ ∞) (v : ℝ) :
    let A : ℝ := P / (P - 1)
    let lam : ℝ := 2 / P
    let N : ℝ≥0∞ := (∫⁻ w : ℝ, g w ^ A) ^ (1 / A)
    let C₂ : ℝ := (2 : ℝ) ^ (1 + lam) / (1 - (2 : ℝ) ^ (lam - 1)) + (2 : ℝ) ^ (1 / P)
    riesz1D lam g v ≤ ENNReal.ofReal C₂ * N ^ (1 - A / P) * hlMax g v ^ (A / P) := by
  intro A lam N C₂
  have hP0 : 0 < P := lt_trans two_pos hP
  have hPm1 : 0 < P - 1 := by linarith
  have hA1 : 1 < A := by dsimp only [A]; rw [one_lt_div hPm1]; linarith
  have hA0 : 0 < A := lt_trans zero_lt_one hA1
  have hlam0 : 0 < lam := div_pos two_pos hP0
  have hlam1 : lam < 1 := by dsimp only [lam]; rw [div_lt_one hP0]; exact hP
  have hAP_pos : 0 < A / P := div_pos hA0 hP0
  have hAP_lt1 : A / P < 1 := by
    dsimp only [A]
    rw [div_lt_one hP0, div_lt_iff₀ hPm1]
    nlinarith
  have hC1_pos : 0 < (2 : ℝ) ^ (1 + lam) / (1 - (2 : ℝ) ^ (lam - 1)) := by
    refine div_pos (Real.rpow_pos_of_pos two_pos _) ?_
    exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hC2_pos : 0 < C₂ := add_pos hC1_pos (Real.rpow_pos_of_pos two_pos _)
  by_cases hMtop : hlMax g v = ∞
  · rw [hMtop, ENNReal.top_rpow_of_pos hAP_pos]
    have hNpow_ne0 : N ^ (1 - A / P) ≠ 0 := by
      intro hz
      rcases ENNReal.rpow_eq_zero_iff.mp hz with ⟨h0, _⟩ | ⟨ht, hneg⟩
      · exact hN0 h0
      · exact not_lt_of_ge (sub_pos.mpr hAP_lt1).le hneg
    have hcoeff_ne0 : ENNReal.ofReal C₂ * N ^ (1 - A / P) ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr hC2_pos).ne' hNpow_ne0
    rw [ENNReal.mul_top hcoeff_ne0]
    exact le_top
  · by_cases hM0 : hlMax g v = 0
    · have hg_zero : ∫⁻ w : ℝ, g w = 0 := by
        have huniv : (Set.univ : Set ℝ) = ⋃ n : ℕ, Set.Ioo (v - ((n : ℝ) + 1)) (v + ((n : ℝ) + 1)) := by
          ext w
          simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Ioo, true_iff]
          obtain ⟨n, hn⟩ := exists_nat_gt |w - v|
          refine ⟨n, ?_, ?_⟩
          · have := (abs_lt.mp hn).1; linarith
          · have := (abs_lt.mp hn).2; linarith
        have hzero_n : ∀ n : ℕ, ∫⁻ w in Set.Ioo (v - ((n : ℝ) + 1)) (v + ((n : ℝ) + 1)), g w = 0 := by
          intro n
          have hr : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hle : (ENNReal.ofReal (2 * ((n : ℝ) + 1)))⁻¹ *
              ∫⁻ w in Set.Ioo (v - ((n : ℝ) + 1)) (v + ((n : ℝ) + 1)), g w ≤ 0 := by
            rw [← hM0]
            exact le_iSup₂_of_le ((n : ℝ) + 1) hr le_rfl
          have heq0 := le_antisymm hle zero_le
          rcases mul_eq_zero.mp heq0 with hinv | hint
          · exact absurd hinv (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
          · exact hint
        have hle0 : ∫⁻ w : ℝ, g w ≤ 0 := by
          calc
            ∫⁻ w : ℝ, g w = ∫⁻ w in (Set.univ : Set ℝ), g w := by rw [Measure.restrict_univ]
            _ = ∫⁻ w in ⋃ n : ℕ, Set.Ioo (v - ((n : ℝ) + 1)) (v + ((n : ℝ) + 1)), g w := by
              rw [huniv]
            _ ≤ ∑' n : ℕ, ∫⁻ w in Set.Ioo (v - ((n : ℝ) + 1)) (v + ((n : ℝ) + 1)), g w :=
              lintegral_iUnion_le _ _
            _ = 0 := by simp [hzero_n]
        exact le_antisymm hle0 zero_le
      have hae0 : g =ᵐ[volume] 0 := (lintegral_eq_zero_iff hg).mp hg_zero
      have hI0 : riesz1D lam g v = 0 := by
        dsimp only [riesz1D]
        have hker0 : (fun w => g w * ENNReal.ofReal (|v - w| ^ (-lam))) =ᵐ[volume] 0 := by
          filter_upwards [hae0] with w hw
          simp [hw]
        rw [lintegral_congr_ae hker0]
        simp
      rw [hI0]
      exact zero_le
    · have hN_pos : 0 < N.toReal := ENNReal.toReal_pos hN0 hNtop
      have hM_pos : 0 < (hlMax g v).toReal := ENNReal.toReal_pos hM0 hMtop
      let R : ℝ := (N.toReal / (hlMax g v).toReal) ^ A
      have hR : 0 < R := Real.rpow_pos_of_pos (div_pos hN_pos hM_pos) A
      have hsplit : riesz1D lam g v ≤
          (∫⁻ w in {w : ℝ | |v - w| < R}, g w * ENNReal.ofReal (|v - w| ^ (-lam))) +
          (∫⁻ w in {w : ℝ | R ≤ |v - w|}, g w * ENNReal.ofReal (|v - w| ^ (-lam))) := by
        have huniv : (Set.univ : Set ℝ) = {w : ℝ | |v - w| < R} ∪ {w : ℝ | R ≤ |v - w|} := by
          ext w
          simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
          exact lt_or_ge _ _
        dsimp only [riesz1D]
        rw [← setLIntegral_univ, huniv]
        exact lintegral_union_le _ _ _
      have hnear := riesz1D_near_le hlam0 hlam1 hR g v
      have hfar := riesz1D_far_le hP hR hg v
      have hexp1 : A * (1 - lam) = 1 - A / P := by
        dsimp only [A, lam]
        field_simp [hP0.ne', hPm1.ne']
        ring
      have hbal1 : R ^ (1 - lam) * (hlMax g v).toReal =
          N.toReal ^ (1 - A / P) * (hlMax g v).toReal ^ (A / P) := by
        dsimp only [R]
        rw [← Real.rpow_mul (div_nonneg hN_pos.le hM_pos.le), hexp1,
          Real.div_rpow hN_pos.le hM_pos.le, div_eq_mul_inv, mul_assoc]
        congr 1
        rw [← Real.rpow_neg hM_pos.le]
        conv_lhs => arg 2; rw [← Real.rpow_one (hlMax g v).toReal]
        rw [← Real.rpow_add hM_pos]
        congr 1
        ring
      have hbal2 : R ^ (-(1 / P)) * N.toReal =
          N.toReal ^ (1 - A / P) * (hlMax g v).toReal ^ (A / P) := by
        dsimp only [R]
        rw [← Real.rpow_mul (div_nonneg hN_pos.le hM_pos.le)]
        have hexp2 : A * -(1 / P) = -(A / P) := by ring
        rw [hexp2, Real.div_rpow hN_pos.le hM_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hM_pos.le, neg_neg]
        rw [mul_comm (N.toReal ^ (-(A / P))), mul_assoc, mul_comm ((hlMax g v).toReal ^ (A / P))]
        congr 1
        conv_lhs => arg 2; rw [← Real.rpow_one N.toReal]
        rw [← Real.rpow_add hN_pos]
        congr 1
        ring
      let Nr : ℝ := N.toReal
      let Mr : ℝ := (hlMax g v).toReal
      have hN_eq : N = ENNReal.ofReal Nr := (ENNReal.ofReal_toReal hNtop).symm
      have hM_eq : hlMax g v = ENNReal.ofReal Mr := (ENNReal.ofReal_toReal hMtop).symm
      have hnear' :
          ENNReal.ofReal ((2 : ℝ) ^ (1 + lam) / (1 - (2 : ℝ) ^ (lam - 1)) * R ^ (1 - lam)) *
            hlMax g v =
          ENNReal.ofReal ((2 : ℝ) ^ (1 + lam) / (1 - (2 : ℝ) ^ (lam - 1))) *
            (N ^ (1 - A / P) * hlMax g v ^ (A / P)) := by
        rw [hM_eq, hN_eq,
          ENNReal.ofReal_rpow_of_pos hN_pos, ENNReal.ofReal_rpow_of_pos hM_pos,
          ← ENNReal.ofReal_mul (mul_nonneg hC1_pos.le (Real.rpow_nonneg hR.le _)),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hN_pos.le _),
          ← ENNReal.ofReal_mul hC1_pos.le]
        congr 1
        rw [mul_assoc, hbal1]
      have hfar' :
          ENNReal.ofReal ((2 : ℝ) ^ (1 / P) * R ^ (-(1 / P))) * N =
          ENNReal.ofReal ((2 : ℝ) ^ (1 / P)) * (N ^ (1 - A / P) * hlMax g v ^ (A / P)) := by
        rw [hM_eq, hN_eq,
          ENNReal.ofReal_rpow_of_pos hN_pos, ENNReal.ofReal_rpow_of_pos hM_pos,
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg hR.le _)),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hN_pos.le _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]
        congr 1
        rw [mul_assoc, hbal2]
      calc
        riesz1D lam g v
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 + lam) / (1 - (2 : ℝ) ^ (lam - 1)) * R ^ (1 - lam)) *
                hlMax g v +
              ENNReal.ofReal ((2 : ℝ) ^ (1 / P) * R ^ (-(1 / P))) * N :=
          hsplit.trans (add_le_add hnear hfar)
        _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + lam) / (1 - (2 : ℝ) ^ (lam - 1))) *
              (N ^ (1 - A / P) * hlMax g v ^ (A / P)) +
            ENNReal.ofReal ((2 : ℝ) ^ (1 / P)) * (N ^ (1 - A / P) * hlMax g v ^ (A / P)) := by
          rw [hnear', hfar']
        _ = (ENNReal.ofReal ((2 : ℝ) ^ (1 + lam) / (1 - (2 : ℝ) ^ (lam - 1))) +
              ENNReal.ofReal ((2 : ℝ) ^ (1 / P))) * (N ^ (1 - A / P) * hlMax g v ^ (A / P)) :=
          (add_mul _ _ _).symm
        _ = ENNReal.ofReal C₂ * N ^ (1 - A / P) * hlMax g v ^ (A / P) := by
          rw [← ENNReal.ofReal_add hC1_pos.le (Real.rpow_nonneg two_pos.le _), mul_assoc]

/-- 1D Hardy-Littlewood-Sobolev bilinear inequality for `P > 2`, `A = P / (P - 1)`, `lam = 2 / P`. -/
private lemma hls_1d {P : ℝ} (hP : 2 < P) :
    let A : ℝ := P / (P - 1)
    let lam : ℝ := 2 / P
    ∃ K : ℝ, 0 < K ∧ ∀ g : ℝ → ℝ≥0∞, Measurable g →
      (∫⁻ v : ℝ, g v * riesz1D lam g v) ≤
        ENNReal.ofReal K * ((∫⁻ v : ℝ, g v ^ A) ^ (1 / A)) ^ (2 : ℝ) := by
  intro A lam
  have hP0 : 0 < P := lt_trans two_pos hP
  have hPm1 : 0 < P - 1 := by linarith
  have hA1 : 1 < A := by dsimp only [A]; rw [one_lt_div hPm1]; linarith
  have hA0 : 0 < A := lt_trans zero_lt_one hA1
  have hAm1 : 0 < A - 1 := sub_pos.mpr hA1
  have hlam1 : lam < 1 := by dsimp only [lam]; rw [div_lt_one hP0]; exact hP
  have hC1_pos : 0 < (2 : ℝ) ^ (1 + lam) / (1 - (2 : ℝ) ^ (lam - 1)) := by
    refine div_pos (Real.rpow_pos_of_pos two_pos _) ?_
    exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  let C₂ : ℝ := (2 : ℝ) ^ (1 + lam) / (1 - (2 : ℝ) ^ (lam - 1)) + (2 : ℝ) ^ (1 / P)
  have hC2_pos : 0 < C₂ := add_pos hC1_pos (Real.rpow_pos_of_pos two_pos _)
  let KA : ℝ := 6 * A * (2 : ℝ) ^ (A - 1) / (A - 1)
  have hKA_pos : 0 < KA := by
    dsimp only [KA]
    exact div_pos (mul_pos (mul_pos (by norm_num) hA0) (Real.rpow_pos_of_pos two_pos _)) hAm1
  let K : ℝ := C₂ * KA ^ (1 / P)
  have hK_pos : 0 < K := mul_pos hC2_pos (Real.rpow_pos_of_pos hKA_pos _)
  refine ⟨K, hK_pos, fun g hg => ?_⟩
  let N : ℝ≥0∞ := (∫⁻ v : ℝ, g v ^ A) ^ (1 / A)
  by_cases hNtop : N = ∞
  · change (∫⁻ v : ℝ, g v * riesz1D lam g v) ≤ ENNReal.ofReal K * N ^ (2 : ℝ)
    rw [hNtop, ENNReal.top_rpow_of_pos two_pos,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK_pos).ne']
    exact le_top
  · by_cases hN0 : N = 0
    · have hgA0 : ∫⁻ v : ℝ, g v ^ A = 0 := by
        rcases ENNReal.rpow_eq_zero_iff.mp hN0 with ⟨h0, _⟩ | ⟨ht, hneg⟩
        · exact h0
        · exact absurd (div_pos one_pos hA0) (not_lt.mpr hneg.le)
      have hae0 : g =ᵐ[volume] 0 :=
        ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero hA0.le hg.aemeasurable hgA0
      have hzero : (∫⁻ v : ℝ, g v * riesz1D lam g v) = 0 := by
        have hmul0 : (fun v => g v * riesz1D lam g v) =ᵐ[volume] 0 := by
          filter_upwards [hae0] with v hv
          simp [hv]
        rw [lintegral_congr_ae hmul0]
        simp
      rw [hzero]
      exact zero_le
    · have hAP : A.HolderConjugate P := by
        rw [Real.holderConjugate_iff]
        refine ⟨hA1, ?_⟩
        dsimp only [A]
        field_simp [hP0.ne', hPm1.ne']
        ring
      have hriesz_meas : Measurable (riesz1D lam g) := by
        have hker : Measurable (fun p : ℝ × ℝ => g p.2 * ENNReal.ofReal (|p.1 - p.2| ^ (-lam))) :=
          (hg.comp measurable_snd).mul
            ((((measurable_fst.sub measurable_snd).abs).pow_const (-lam)).ennreal_ofReal)
        exact hker.lintegral_prod_right'
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hAP
        hg.aemeasurable hriesz_meas.aemeasurable
      have hLp_riesz : (∫⁻ v : ℝ, riesz1D lam g v ^ P) ^ (1 / P) ≤ ENNReal.ofReal K * N := by
        have hptP : ∀ v : ℝ, riesz1D lam g v ^ P ≤
            (ENNReal.ofReal C₂ ^ P * N ^ (P - A)) * hlMax g v ^ A := by
          intro v
          have hhed := riesz1D_hedberg_pointwise hP hg hN0 hNtop v
          have h1 : (N ^ (1 - A / P)) ^ P = N ^ (P - A) := by
            rw [← ENNReal.rpow_mul]
            congr 1
            field_simp [hP0.ne']
          have h2 : (hlMax g v ^ (A / P)) ^ P = hlMax g v ^ A := by
            rw [← ENNReal.rpow_mul]
            congr 1
            field_simp [hP0.ne']
          calc
            riesz1D lam g v ^ P
                ≤ (ENNReal.ofReal C₂ * N ^ (1 - A / P) * hlMax g v ^ (A / P)) ^ P :=
              ENNReal.rpow_le_rpow hhed hP0.le
            _ = ENNReal.ofReal C₂ ^ P * (N ^ (1 - A / P)) ^ P * (hlMax g v ^ (A / P)) ^ P := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le, ENNReal.mul_rpow_of_nonneg _ _ hP0.le]
            _ = (ENNReal.ofReal C₂ ^ P * N ^ (P - A)) * hlMax g v ^ A := by
              rw [h1, h2]
        have hIntP : ∫⁻ v : ℝ, riesz1D lam g v ^ P ≤
            ENNReal.ofReal C₂ ^ P * N ^ (P - A) * (ENNReal.ofReal KA * N ^ A) := by
          have hNA : ∫⁻ v : ℝ, g v ^ A = N ^ A := by
            dsimp only [N]
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hA0.ne', ENNReal.rpow_one]
          calc
            ∫⁻ v : ℝ, riesz1D lam g v ^ P
                ≤ ∫⁻ v : ℝ, (ENNReal.ofReal C₂ ^ P * N ^ (P - A)) * hlMax g v ^ A :=
              lintegral_mono hptP
            _ = (ENNReal.ofReal C₂ ^ P * N ^ (P - A)) * ∫⁻ v : ℝ, hlMax g v ^ A :=
              lintegral_const_mul _ ((measurable_hlMax g).pow_const A)
            _ ≤ (ENNReal.ofReal C₂ ^ P * N ^ (P - A)) *
                  (ENNReal.ofReal KA * ∫⁻ v : ℝ, g v ^ A) :=
              mul_le_mul' le_rfl (hlMax_strong_type hA1 hg)
            _ = ENNReal.ofReal C₂ ^ P * N ^ (P - A) * (ENNReal.ofReal KA * N ^ A) := by
              rw [hNA]
        have hPA_nn : 0 ≤ P - A := by
          dsimp only [A]
          have hlt : P / (P - 1) < P := by
            rw [div_lt_iff₀ hPm1]
            nlinarith
          linarith
        have hrearr : ENNReal.ofReal C₂ ^ P * N ^ (P - A) * (ENNReal.ofReal KA * N ^ A) =
            (ENNReal.ofReal C₂ ^ P * ENNReal.ofReal KA) * N ^ P := by
          have hNP : N ^ (P - A) * N ^ A = N ^ P := by
            rw [← ENNReal.rpow_add_of_nonneg (P - A) A hPA_nn hA0.le, sub_add_cancel]
          calc
            ENNReal.ofReal C₂ ^ P * N ^ (P - A) * (ENNReal.ofReal KA * N ^ A)
                = (ENNReal.ofReal C₂ ^ P * ENNReal.ofReal KA) * (N ^ (P - A) * N ^ A) := by ring
            _ = (ENNReal.ofReal C₂ ^ P * ENNReal.ofReal KA) * N ^ P := by rw [hNP]
        rw [hrearr] at hIntP
        calc
          (∫⁻ v : ℝ, riesz1D lam g v ^ P) ^ (1 / P)
              ≤ ((ENNReal.ofReal C₂ ^ P * ENNReal.ofReal KA) * N ^ P) ^ (1 / P) :=
            ENNReal.rpow_le_rpow hIntP (div_nonneg zero_le_one hP0.le)
          _ = ENNReal.ofReal C₂ * ENNReal.ofReal (KA ^ (1 / P)) * N := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hP0.le),
              ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hP0.le),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              mul_one_div_cancel hP0.ne', ENNReal.rpow_one, ENNReal.rpow_one,
              ENNReal.ofReal_rpow_of_pos hKA_pos]
          _ = ENNReal.ofReal K * N := by
            rw [← ENNReal.ofReal_mul hC2_pos.le]
      calc
        (∫⁻ v : ℝ, g v * riesz1D lam g v)
            ≤ N * (∫⁻ v : ℝ, riesz1D lam g v ^ P) ^ (1 / P) := hholder
        _ ≤ N * (ENNReal.ofReal K * N) := mul_le_mul' le_rfl hLp_riesz
        _ = ENNReal.ofReal K * N ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
          ring

end HedbergHLS

theorem OMA.solution : OMA.R_arxiv_2606_29993_R1.H1 := by
  intro p hp2 hptop a b
  have hP2 : 2 < p.toReal := by
    have hlt := (ENNReal.toReal_lt_toReal (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hptop).mpr hp2
    simpa using hlt
  let P : ℝ := p.toReal
  have hP0 : 0 < P := lt_trans two_pos hP2
  have hPm1 : 0 < P - 1 := by linarith
  have hp_eq : p = ENNReal.ofReal P := (ENNReal.ofReal_toReal hptop).symm
  have hb_ne_top : b ≠ ∞ := by
    dsimp only [b]
    rw [one_mul]
    exact ENNReal.div_ne_top hptop (by norm_num)
  have hb_toReal : b.toReal = P / 2 := by
    dsimp only [b, P]
    rw [one_mul, ENNReal.toReal_div, show ((1 : ℝ≥0∞) + 1) = 2 from one_add_one_eq_two,
      ENNReal.toReal_ofNat]
  have ha_eq : a = ENNReal.ofReal (P / (P - 1)) := by
    dsimp only [a]
    rw [one_mul, hp_eq, ← ENNReal.ofReal_inv_of_pos hP0, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (inv_nonneg.mpr hP0.le)]
    have h1sub : 0 < 1 - P⁻¹ := by
      have : P⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    rw [← ENNReal.ofReal_inv_of_pos h1sub]
    congr 1
    field_simp [hP0.ne', hPm1.ne']
  have ha_ne_top : a ≠ ∞ := by rw [ha_eq]; exact ENNReal.ofReal_ne_top
  have ha_toReal : a.toReal = P / (P - 1) := by
    rw [ha_eq, ENNReal.toReal_ofReal (div_nonneg hP0.le hPm1.le)]
  obtain ⟨K, hK_pos, hK⟩ := hls_1d hP2
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK_pos, fun f hf => ?_⟩
  let e : Space 1 ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he_mp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have he_symm_mp : MeasurePreserving e.symm volume volume := he_mp.symm
  let F : ℝ × ℝ → ℝ≥0∞ := fun p => f (e.symm p.1, e.symm p.2)
  have hF_meas : Measurable F :=
    hf.comp ((e.symm.measurable.comp measurable_fst).prodMk (e.symm.measurable.comp measurable_snd))
  have hvel_eq : ∀ z : ℝ × ℝ,
      velocityAverage f (z.1, e.symm z.2) = ∫⁻ v : ℝ, F (z.2 - z.1 * v, v) := by
    intro z
    dsimp only [velocityAverage, F]
    rw [← he_symm_mp.lintegral_comp_emb e.symm.measurableEmbedding]
    refine lintegral_congr (fun v => ?_)
    congr 1
  have hpos_eq : positiveLp p (velocityAverage f) volume =
      (∫⁻ z : ℝ × ℝ, (∫⁻ v : ℝ, F (z.2 - z.1 * v, v)) ^ P) ^ (1 / P) := by
    simp only [positiveLp, hptop, ↓reduceIte]
    congr 1
    let eprod : ℝ × ℝ ≃ᵐ ℝ × Space 1 := (MeasurableEquiv.refl ℝ).prodCongr e.symm
    have hmp_prod : MeasurePreserving eprod volume volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      exact (MeasurePreserving.id volume).prod he_symm_mp
    rw [← hmp_prod.lintegral_comp_emb eprod.measurableEmbedding]
    refine lintegral_congr (fun z => ?_)
    change velocityAverage f (z.1, e.symm z.2) ^ P = _
    rw [hvel_eq z]
  have hmix_eq : mixedNorm a b f =
      (∫⁻ v : ℝ, ((∫⁻ x : ℝ, F (x, v) ^ (P / 2)) ^ (1 / (P / 2))) ^ (P / (P - 1))) ^
        (1 / (P / (P - 1))) := by
    simp only [mixedNorm, positiveLp, ha_ne_top, hb_ne_top, ↓reduceIte, ha_toReal, hb_toReal]
    congr 1
    rw [← he_symm_mp.lintegral_comp_emb e.symm.measurableEmbedding]
    refine lintegral_congr (fun v => ?_)
    congr 2
    rw [← he_symm_mp.lintegral_comp_emb e.symm.measurableEmbedding]
  rw [hpos_eq, hmix_eq]
  let g : ℝ → ℝ≥0∞ := fun v => (∫⁻ x : ℝ, F (x, v) ^ (P / 2)) ^ (1 / (P / 2))
  have hg_meas : Measurable g :=
    ((hF_meas.pow_const (P / 2)).lintegral_prod_left').pow_const (1 / (P / 2))
  have hsq : ((∫⁻ z : ℝ × ℝ, (∫⁻ v : ℝ, F (z.2 - z.1 * v, v)) ^ P) ^ (1 / P)) ^ (2 : ℝ) ≤
      ENNReal.ofReal K * ((∫⁻ v : ℝ, g v ^ (P / (P - 1))) ^ (1 / (P / (P - 1)))) ^ (2 : ℝ) :=
    (velocityAverage_1d_sq_le hP2 hF_meas).trans (hK g hg_meas)
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hfinal := ENNReal.rpow_le_rpow hsq hhalf
  rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hhalf,
    ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos hK_pos, ← Real.sqrt_eq_rpow] at hfinal
  exact hfinal
