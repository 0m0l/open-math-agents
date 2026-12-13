import OMAStatements.S_mo_143567

open Filter Set
open scoped BigOperators NNReal ENNReal Topology Pointwise Matrix.Norms.Operator

namespace OMA.S_mo_143567

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem radiusFinite (X : Matrix ι ι ℂ) : spectralRadius ℂ X ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm X)

private theorem objectiveMono (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hxy : x ≤ y) :
    objective A x ≤ objective A y := by
  let X : Matrix ι ι ℝ := fun i j => x i * A i j
  let Y : Matrix ι ι ℝ := fun i j => y i * A i j
  let f : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  change (spectralRadius ℂ (f X)).toReal ≤ (spectralRadius ℂ (f Y)).toReal
  apply ENNReal.toReal_mono (radiusFinite _)
  have hp : ∀ n : ℕ, (∀ i j, 0 ≤ (X ^ n) i j) ∧ (∀ i j, (X ^ n) i j ≤ (Y ^ n) i j) := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro i j
        rw [pow_zero, Matrix.one_apply]
        split_ifs <;> positivity
      · simp
    | succ n ih =>
      simp only [pow_succ, Matrix.mul_apply]
      constructor
      · intro i j
        exact Finset.sum_nonneg fun k _ => mul_nonneg (ih.1 i k) (mul_nonneg (hx k) (hA k j))
      · intro i j
        refine Finset.sum_le_sum fun k _ => mul_le_mul (ih.2 i k) ?_ ?_ (le_trans (ih.1 i k) (ih.2 i k))
        · exact mul_le_mul_of_nonneg_right (hxy k) (hA k j)
        · exact mul_nonneg (hx k) (hA k j)
  apply le_of_tendsto_of_tendsto (spectrum.gelfand_formula (f X)) (spectrum.gelfand_formula (f Y))
  refine Eventually.of_forall fun n => ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr ?_) (by positivity)
  rw [← map_pow, ← map_pow, Matrix.linfty_opNNNorm_def, Matrix.linfty_opNNNorm_def]
  refine Finset.sup_le fun i hi => le_trans ?_ (Finset.le_sup
    (f := fun i => ∑ j, ‖f (Y ^ n) i j‖₊) hi)
  refine Finset.sum_le_sum fun j _ => ?_
  have hxl := (hp n).1 i j
  have hle := (hp n).2 i j
  change ‖((X ^ n) i j : ℂ)‖₊ ≤ ‖((Y ^ n) i j : ℂ)‖₊
  exact_mod_cast (show ‖((X ^ n) i j : ℂ)‖ ≤ ‖((Y ^ n) i j : ℂ)‖ by
    simpa only [Complex.norm_real, Real.norm_of_nonneg hxl, Real.norm_of_nonneg (hxl.trans hle)] using hle)

omit [Nonempty ι] in
private theorem objectiveScale (A : Matrix ι ι ℝ) (x : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    objective A (fun i => t * x i) = t * objective A x := by
  let u : ℂˣ := Units.mk0 (t : ℂ) (by exact_mod_cast ht.ne')
  have hweighted : weighted A (fun i => t * x i) = u • weighted A x := by
    ext i j
    simp [weighted, u, Units.smul_def, mul_assoc]
  rw [objective, hweighted, spectralRadius, spectrum.unit_smul_eq_smul]
  simp only [← Set.image_smul, iSup_image, Units.smul_def, smul_eq_mul, nnnorm_mul, ENNReal.coe_mul,
    ← ENNReal.mul_iSup, ENNReal.toReal_mul]
  change ‖(t : ℂ)‖ * (⨆ z ∈ spectrum ℂ (weighted A x), (‖z‖₊ : ℝ≥0∞)).toReal = _
  rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  rfl

private theorem hasMinimum (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    {b : ℝ} (hb : 0 < b) :
    ∃ d ∈ feasible b, IsMinOn (objective A) (feasible b) d := by
  let i₀ : ι := Classical.choice ‹Nonempty ι›
  have hne : (feasible b : Set (ι → ℝ)).Nonempty := by
    refine ⟨fun i => if i = i₀ then b else 0, ?_, ?_⟩
    · intro i
      change 0 ≤ if i = i₀ then b else 0
      split_ifs <;> positivity
    · simp
  have hclosed : IsClosed (feasible b : Set (ι → ℝ)) := by
    have hsum : Continuous (fun x : ι → ℝ => ∑ i, x i) :=
      continuous_finsetSum _ (fun i _ => continuous_apply i)
    exact isClosed_Ici.inter (isClosed_singleton.preimage hsum)
  have hsub : (feasible b : Set (ι → ℝ)) ⊆ Icc 0 (fun _ => b) := by
    intro x hx
    exact ⟨hx.1, fun i => (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans_eq hx.2⟩
  have hcompact := isCompact_Icc.of_isClosed_subset hclosed hsub
  refine LowerSemicontinuousOn.exists_isMinOn hne hcompact ?_
  -- Nearby nonnegative weights dominate any fixed contraction of the base point.
  intro x hx r hr
  have hx0 : 0 ≤ objective A x := ENNReal.toReal_nonneg
  by_cases hz : objective A x = 0
  · exact Eventually.of_forall fun y => (hr.trans_eq hz).trans_le ENNReal.toReal_nonneg
  have hp : 0 < objective A x := lt_of_le_of_ne hx0 (Ne.symm hz)
  have hrat : r / objective A x < 1 := (div_lt_iff₀ hp).mpr (by simpa using hr)
  obtain ⟨t, ht, ht1⟩ := exists_between (max_lt_iff.mpr ⟨zero_lt_one, hrat⟩)
  have ht0 : 0 < t := (le_max_left _ _).trans_lt ht
  have hval : r < t * objective A x := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt ht)
  have hy : ∀ᶠ y : ι → ℝ in 𝓝[feasible b] x, ∀ i, t * x i ≤ y i := by
    rw [eventually_all]
    intro i
    by_cases hi : 0 < x i
    · have hlt : t * x i < x i := by nlinarith
      have ho : IsOpen {y : ι → ℝ | t * x i < y i} := isOpen_Ioi.preimage (continuous_apply i)
      exact (eventually_nhdsWithin_of_eventually_nhds (ho.mem_nhds hlt)).mono fun y hy => le_of_lt hy
    · have he : x i = 0 := le_antisymm (le_of_not_gt hi) (hx.1 i)
      exact (show ∀ᶠ y in 𝓝[feasible b] x, y ∈ feasible b from self_mem_nhdsWithin).mono
        fun y hy => by simpa [he] using hy.1 i
  refine hy.mono fun y hy => hval.trans_le ?_
  rw [← objectiveScale A x ht0]
  exact objectiveMono A hA (fun i => mul_nonneg ht0.le (hx.1 i)) hy

omit [DecidableEq ι] [Nonempty ι] in
private theorem gridFeasible {m : ℕ} {b : ℝ} (hb : 0 < b) (k : GridIndex ι m) :
    gridPoint b k ∈ feasible b := by
  let s : ℝ := ∑ j, ((k.val j).val : ℝ)
  obtain ⟨i, hi⟩ := k.property
  have hs : 0 < s := (show 0 < ((k.val i).val : ℝ) by exact_mod_cast hi).trans_le
    (Finset.single_le_sum (f := fun j => ((k.val j).val : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i))
  constructor
  · intro i
    change 0 ≤ b * ((k.val i).val : ℝ) / s
    positivity
  · change ∑ i, b * ((k.val i).val : ℝ) / s = b
    rw [← Finset.sum_div, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ b hs.ne'

private theorem roundedGrid (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : Fintype.card ι < m)
    {d : ι → ℝ} (hd : d ∈ feasible b) :
    ∃ k : GridIndex ι m,
      objective A (gridPoint b k) ≤ ((m : ℝ) / ((m : ℝ) - Fintype.card ι)) * objective A d := by
  -- Rounding down loses less than one unit per coordinate before normalization.
  let u := fun i : ι => (m : ℝ) * d i / b
  have hu (i : ι) : 0 ≤ u i := div_nonneg (mul_nonneg (by positivity) (hd.1 i)) hb.le
  have hus : ∑ i, u i = (m : ℝ) := by
    dsimp [u]
    rw [← Finset.sum_div, ← Finset.mul_sum, hd.2, mul_div_cancel_right₀ _ hb.ne']
  let q := fun i : ι => ⌊u i⌋₊
  have hq (i : ι) : (q i : ℝ) ≤ u i := Nat.floor_le (hu i)
  have hqmax (i : ι) : q i ≤ m := by
    have hi : u i ≤ (m : ℝ) :=
      (Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ i)).trans_eq hus
    exact_mod_cast (hq i).trans hi
  let s : ℝ := ∑ i, (q i : ℝ)
  have hms : (m : ℝ) - (Fintype.card ι : ℝ) < s := by
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun (i : ι) _ => Nat.lt_floor_add_one (u i))
    change ∑ i, u i < ∑ i, ((q i : ℝ) + 1) at hlt
    rw [hus, Finset.sum_add_distrib] at hlt
    simpa [s, sub_lt_iff_lt_add] using hlt
  have hden : 0 < (m : ℝ) - (Fintype.card ι : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hm)
  have hs : 0 < s := hden.trans hms
  have hqpos : ∃ i, 0 < q i := by
    by_contra! h
    have hz (i : ι) : q i = 0 := Nat.eq_zero_of_le_zero (h i)
    simp [s, hz] at hs
  let k : GridIndex ι m := ⟨fun i => ⟨q i, Nat.lt_succ_of_le (hqmax i)⟩, hqpos⟩
  let c := (m : ℝ) / ((m : ℝ) - (Fintype.card ι : ℝ))
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from Nat.zero_le _ |>.trans_lt hm)
  have hc : 0 < c := div_pos hm0 hden
  refine ⟨k, ?_⟩
  change objective A (gridPoint b k) ≤ c * objective A d
  rw [← objectiveScale A d hc]
  refine objectiveMono A hA (gridFeasible hb k).1 fun i => ?_
  change b * (q i : ℝ) / s ≤ c * d i
  calc
    _ ≤ b * u i / s := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hq i) hb.le) hs.le
    _ = ((m : ℝ) / s) * d i := by
      dsimp [u]
      field_simp
    _ ≤ c * d i := by
      apply mul_le_mul_of_nonneg_right _ (hd.1 i)
      exact div_le_div_of_nonneg_left hm0.le hden hms.le

private theorem gridMinimum (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : Fintype.card ι < m) :
    ∃ k : GridIndex ι m,
      gridPoint b k ∈ feasible b ∧
      (∀ l : GridIndex ι m, objective A (gridPoint b k) ≤ objective A (gridPoint b l)) ∧
      ∀ d ∈ feasible b,
        objective A (gridPoint b k) ≤ ((m : ℝ) / ((m : ℝ) - Fintype.card ι)) * objective A d := by
  classical
  let _ : Fintype (GridIndex ι m) := Fintype.ofFinite _
  obtain ⟨d, hd, _⟩ := hasMinimum A hA hb
  obtain ⟨k, _⟩ := roundedGrid A hA hb hm hd
  let _ : Nonempty (GridIndex ι m) := ⟨k⟩
  obtain ⟨l, _, hl⟩ := Finset.exists_min_image Finset.univ
    (fun k : GridIndex ι m => objective A (gridPoint b k)) Finset.univ_nonempty
  have hmin (k : GridIndex ι m) := hl k (Finset.mem_univ k)
  refine ⟨l, gridFeasible hb l, hmin, fun d hd => ?_⟩
  obtain ⟨j, hj⟩ := roundedGrid A hA hb hm hd
  exact (hmin j).trans hj

private theorem diagonalObjective (d : Fin 2 → ℝ) (hd : ∀ i, 0 ≤ d i) :
    objective (1 : Matrix (Fin 2) (Fin 2) ℝ) d = max (d 0) (d 1) := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  have hw : weighted (1 : Matrix (Fin 2) (Fin 2) ℝ) d = D := by
    ext i j
    by_cases hij : i = j <;> simp [weighted, D, Matrix.one_apply, hij]
  change (spectralRadius ℂ (weighted (1 : Matrix (Fin 2) (Fin 2) ℝ) d)).toReal = _
  rw [hw]
  apply le_antisymm
  · have h := ENNReal.toReal_mono ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) D)
    change (spectralRadius ℂ D).toReal ≤ ‖D‖ at h
    refine h.trans ?_
    dsimp only [D]
    rw [Matrix.linfty_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (le_max_left _ _ |>.trans' (hd 0))).mpr fun i => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hd i)]
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have hl (i : Fin 2) : d i ≤ (spectralRadius ℂ D).toReal := by
      have he : (d i : ℂ) ∈ spectrum ℂ D := by
        rw [spectrum.mem_iff, Matrix.algebraMap_eq_diagonal]
        dsimp only [D]
        rw [Matrix.diagonal_sub,
          Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, Matrix.det_diagonal]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have h := ENNReal.toReal_mono (radiusFinite D)
        (le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ D) => (‖z‖₊ : ℝ≥0∞)) (d i : ℂ) he)
      change ‖(d i : ℂ)‖ ≤ (spectralRadius ℂ D).toReal at h
      simpa [Complex.norm_real, Real.norm_of_nonneg (hd i)] using h
    exact max_le (hl 0) (hl 1)

private theorem lineFeasible (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    equalWeightLine t ∈ feasible 2 := by
  constructor
  · intro i
    unfold equalWeightLine
    split_ifs <;> linarith [ht.1, ht.2]
  · rw [Fin.sum_univ_two]
    have hleft : equalWeightLine t 0 = 1 + t := if_pos rfl
    have hright : equalWeightLine t 1 = 1 - t := if_neg (by decide)
    rw [hleft, hright]
    ring

private theorem noGradient :
    ¬ DifferentiableAt ℝ
      (fun t => objective (1 : Matrix (Fin 2) (Fin 2) ℝ) (equalWeightLine t)) 0 := by
  intro h
  apply not_differentiableAt_abs_zero
  have he : (fun t => objective (1 : Matrix (Fin 2) (Fin 2) ℝ) (equalWeightLine t) - 1)
      =ᶠ[𝓝 (0 : ℝ)] abs := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with t ht
    have h0 := (lineFeasible t ⟨ht.1.le, ht.2.le⟩).1
    rw [diagonalObjective _ h0]
    have hleft : equalWeightLine t 0 = 1 + t := if_pos rfl
    have hright : equalWeightLine t 1 = 1 - t := if_neg (by decide)
    rw [hleft, hright]
    by_cases hs : 0 ≤ t
    · rw [max_eq_left (by linarith), abs_of_nonneg hs]
      ring
    · rw [max_eq_right (by linarith), abs_of_nonpos (le_of_not_ge hs)]
      ring
  exact (h.sub (differentiableAt_const (1 : ℝ))).congr_of_eventuallyEq he.symm

end

end OMA.S_mo_143567

theorem OMA.solution : type_of% @OMA.S_mo_143567.main := by
  refine ⟨⟨OMA.S_mo_143567.lineFeasible, OMA.S_mo_143567.noGradient⟩, ?_⟩
  intro ι _ _ _ A hA b hb
  exact ⟨OMA.S_mo_143567.hasMinimum A hA hb, fun m hm => OMA.S_mo_143567.gridMinimum A hA hb hm⟩
