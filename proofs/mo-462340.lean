import OMAStatements.S_mo_462340

namespace OMA.S_mo_462340

open Set MeasureTheory
open scoped ENNReal

noncomputable section

private theorem partial_potential (a : ℝ) (i : Fin 4) (q : Cover) :
    partialDeriv i (potential a) q =
      ![q 0 / 4, -(q 1 / 4), a / 4, 0] i := by
  fin_cases i <;> simp [partialDeriv, potential, Function.update, Fin.isValue]
  · have hh := (((((hasDerivAt_id (q 0)).pow 2).sub_const (q 1 ^ 2)).div_const 8).add_const
        (a * q 2 / 4)).deriv
    convert hh using 1 <;> simp [id, Pi.pow_apply] <;> ring
  · have hh := (((((hasDerivAt_id (q 1)).pow 2).const_sub (q 0 ^ 2)).div_const 8).add_const
        (a * q 2 / 4)).deriv
    convert hh using 1 <;> simp [id, Pi.pow_apply] <;> ring

private theorem partial_partial (a : ℝ) (i j : Fin 4) (q : Cover) :
    partialDeriv i (partialDeriv j (potential a)) q =
      (if i = 0 ∧ j = 0 then 1 / 4 else if i = 1 ∧ j = 1 then -(1 / 4) else 0) := by
  change deriv (fun t : ℝ => partialDeriv j (potential a) (Function.update q i t)) (q i) = _
  simp only [partial_potential]
  fin_cases i <;> fin_cases j <;> simp [Function.update, Fin.isValue]

private theorem harmonic (a : ℝ) (q : Cover) : laplacian (potential a) q = 0 := by
  norm_num [laplacian, Fin.sum_univ_four, partial_partial,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide]

private theorem hessian (a : ℝ) (q : Cover) : hessianSq (potential a) q = 1 / 8 := by
  norm_num [hessianSq, Fin.sum_univ_four, partial_partial,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide]

private def rad (a x y : ℝ) : ℝ := Real.sqrt (x ^ 2 + y ^ 2 + a ^ 2)

private theorem rad_sq (a x y : ℝ) : rad a x y ^ 2 = x ^ 2 + y ^ 2 + a ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem rad_pos {a : ℝ} (ha : 0 < a) (x y : ℝ) : 0 < rad a x y := by
  apply Real.sqrt_pos.2
  positivity

private theorem speed (a : ℝ) (q : Cover) :
    gradientLength (potential a) q = rad a (q 0) (q 1) / 4 := by
  simp [gradientLength, partial_potential, Fin.sum_univ_four, rad]
  rw [show (q 0 / 4) ^ 2 + (q 1 / 4) ^ 2 + (a / 4) ^ 2 =
      (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) / 16 by ring]
  rw [Real.sqrt_div (by positivity)]
  norm_num

private theorem slice_deriv (b x : ℝ) (hb : 0 < b) :
    HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + b))
      (x / Real.sqrt (x ^ 2 + b)) x := by
  have h₀ : HasDerivAt (fun t : ℝ => t ^ 2 + b) (2 * x) x := by
    simpa [Pi.pow_apply] using (((hasDerivAt_id x).pow 2).add_const b)
  have hh := h₀.sqrt (show x ^ 2 + b ≠ 0 by positivity)
  have hs : Real.sqrt (x ^ 2 + b) ≠ 0 := by positivity
  convert hh using 1
  field_simp

private theorem slice_second (b x : ℝ) (hb : 0 < b) :
    deriv (deriv (fun t : ℝ => Real.sqrt (t ^ 2 + b) / 4)) x =
      b / (4 * (Real.sqrt (x ^ 2 + b)) ^ 3) := by
  rw [show deriv (fun v : ℝ => Real.sqrt (v ^ 2 + b) / 4) =
      (fun t => t / Real.sqrt (t ^ 2 + b) / 4) from
    funext fun t => ((slice_deriv b t hb).div_const 4).deriv]
  have hs : Real.sqrt (x ^ 2 + b) ≠ 0 := by positivity
  have h := (((hasDerivAt_id x).div (slice_deriv b x hb) hs).div_const 4).deriv
  simp only [Pi.div_apply, id_eq] at h
  rw [h]
  field_simp
  nlinarith [Real.sq_sqrt (show 0 ≤ x ^ 2 + b by positivity)]

private theorem second_speed (a : ℝ) (ha : 0 < a) (q : Cover) :
    laplacian (gradientLength (potential a)) q =
      (q 0 ^ 2 + q 1 ^ 2 + 2 * a ^ 2) / (4 * (rad a (q 0) (q 1)) ^ 3) := by
  have first (t : ℝ) : partialDeriv 0 (gradientLength (potential a)) (Function.update q 0 t) =
      deriv (fun x : ℝ => Real.sqrt (x ^ 2 + (q 1 ^ 2 + a ^ 2)) / 4) t := by
    unfold partialDeriv
    simp only [speed, rad, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]
    congr 1
    funext x
    congr 2
    ring
  have second (t : ℝ) : partialDeriv 1 (gradientLength (potential a)) (Function.update q 1 t) =
      deriv (fun x : ℝ => Real.sqrt (x ^ 2 + (q 0 ^ 2 + a ^ 2)) / 4) t := by
    unfold partialDeriv
    simp only [speed, rad, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)]
    congr 1
    funext x
    congr 2
    ring
  have last₂ (r : Cover) : partialDeriv 2 (gradientLength (potential a)) r = 0 := by
    simp [partialDeriv, speed]
  have last₃ (r : Cover) : partialDeriv 3 (gradientLength (potential a)) r = 0 := by
    simp [partialDeriv, speed]
  simp only [laplacian, Fin.sum_univ_four]
  change deriv (fun t : ℝ => partialDeriv 0 _ (Function.update q 0 t)) (q 0) +
    deriv (fun t : ℝ => partialDeriv 1 _ (Function.update q 1 t)) (q 1) +
    deriv (fun t : ℝ => partialDeriv 2 _ (Function.update q 2 t)) (q 2) +
    deriv (fun t : ℝ => partialDeriv 3 _ (Function.update q 3 t)) (q 3) = _
  simp only [first, second, last₂, last₃, deriv_const, add_zero]
  rw [slice_second _ _ (by positivity), slice_second _ _ (by positivity)]
  have e₀ : Real.sqrt (q 0 ^ 2 + (q 1 ^ 2 + a ^ 2)) = rad a (q 0) (q 1) := by
    unfold rad
    congr 1
    ring
  have e₁ : Real.sqrt (q 1 ^ 2 + (q 0 ^ 2 + a ^ 2)) = rad a (q 0) (q 1) := by
    unfold rad
    congr 1
    ring
  rw [e₀, e₁]
  ring

private def box (x y z L : ℝ) : Set Cover :=
  Set.pi univ (fun i => Ico (![ -x, -y, -z, -L / 2] i) (![x, y, z, L / 2] i))

private theorem box_mem {x y z L : ℝ} {q : Cover} :
    q ∈ box x y z L ↔
      q 0 ∈ Ico (-x) x ∧ q 1 ∈ Ico (-y) y ∧
      q 2 ∈ Ico (-z) z ∧ q 3 ∈ Ico (-L / 2) (L / 2) := by
  simp [box, Fin.forall_fin_succ]

private theorem box_vol {x y z L : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (_hL : 0 ≤ L) :
    volume (box x y z L) = ENNReal.ofReal (8 * x * y * z * L) := by
  rw [box, volume_pi_pi, Fin.prod_univ_four]
  simp [Real.volume_Ico]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private theorem ball_meas (L R : ℝ) : MeasurableSet (cylinderBall L R) := by
  apply MeasurableSet.inter
  · exact measurableSet_Ico.preimage (measurable_pi_apply 3)
  · exact measurableSet_lt
      ((((measurable_pi_apply (0 : Fin 4)).pow_const 2).add
        ((measurable_pi_apply (1 : Fin 4)).pow_const 2)).add
        ((measurable_pi_apply (2 : Fin 4)).pow_const 2) |>.add
        ((measurable_pi_apply (3 : Fin 4)).pow_const 2)) measurable_const

private theorem outer {L : ℝ} : cylinderBall L 2 ⊆ box 2 2 2 L := by
  intro q hq
  rcases hq with ⟨h₃, hs⟩
  rw [box_mem]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, h₃⟩ <;>
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]

private theorem integral_upper {L : ℝ} (hL : 0 ≤ L) (f : Cover → ℝ≥0∞)
    (hf : ∀ q ∈ cylinderBall L 2, f q ≤ 1) :
    (∫⁻ q in cylinderBall L 2, f q) ≤ ENNReal.ofReal (64 * L) := by
  calc
    _ ≤ ∫⁻ _ in cylinderBall L 2, (1 : ℝ≥0∞) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (ball_meas L 2)] with q hq using hf q hq
    _ = volume (cylinderBall L 2) := by simp
    _ ≤ volume (box 2 2 2 L) := measure_mono outer
    _ = _ := by rw [box_vol (by norm_num) (by norm_num) (by norm_num) hL]; norm_num

private theorem integral_finite (p : ℕ) {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    (∫⁻ q in cylinderBall L 1,
      ENNReal.ofReal (laplacian (gradientLength (potential a)) q ^ p)) < ⊤ := by
  have hbound (q : Cover) :
      0 ≤ laplacian (gradientLength (potential a)) q ∧
        laplacian (gradientLength (potential a)) q ≤ 1 / (2 * a) := by
    rw [second_speed a ha]
    let r := rad a (q 0) (q 1)
    have hp : 0 < r := rad_pos ha _ _
    have hs : r ^ 2 = q 0 ^ 2 + q 1 ^ 2 + a ^ 2 := rad_sq _ _ _
    have hr : a ≤ r := by
      by_contra! hh
      nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < a + r by positivity),
        sq_nonneg (q 0), sq_nonneg (q 1)]
    change 0 ≤ _ / (4 * r ^ 3) ∧ _ / (4 * r ^ 3) ≤ _
    have hInv : 1 / (2 * r) ≤ 1 / (2 * a) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    refine ⟨by positivity, le_trans ?_ hInv⟩
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg (show 0 ≤ 2 * r by positivity) (show 0 ≤ q 0 ^ 2 + q 1 ^ 2 by positivity),
      congrArg (fun t : ℝ => 4 * r * t) hs]
  have hB : cylinderBall L 1 ⊆ cylinderBall L 2 := by
    intro q hq
    exact ⟨hq.1, lt_trans hq.2 (by norm_num)⟩
  calc
    _ ≤ ∫⁻ _ in cylinderBall L 1, ENNReal.ofReal ((1 / (2 * a)) ^ p) := by
      apply lintegral_mono
      intro q
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hbound q).1 (hbound q).2 p)
    _ = ENNReal.ofReal ((1 / (2 * a)) ^ p) * volume (cylinderBall L 1) := by simp
    _ ≤ ENNReal.ofReal ((1 / (2 * a)) ^ p) * volume (box 2 2 2 L) := by
      gcongr
      exact hB.trans outer
    _ < ⊤ := by
      rw [box_vol (by norm_num) (by norm_num) (by norm_num) hL]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private def strip (b L : ℝ) : Set Cover :=
  Set.pi univ (fun i => Ico (![b, -b, -(1 / 2), -L / 2] i) (![2 * b, b, 1 / 2, L / 2] i))

private theorem strip_mem {b L : ℝ} {q : Cover} :
    q ∈ strip b L ↔ q 0 ∈ Ico b (2 * b) ∧ q 1 ∈ Ico (-b) b ∧
      q 2 ∈ Ico (-(1 / 2)) (1 / 2) ∧ q 3 ∈ Ico (-L / 2) (L / 2) := by
  simp [strip, Fin.forall_fin_succ]

private theorem strip_meas (b L : ℝ) : MeasurableSet (strip b L) :=
  MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico

private theorem strip_vol {b L : ℝ} (hb : 0 ≤ b) :
    volume (strip b L) = ENNReal.ofReal (2 * b ^ 2 * L) := by
  rw [strip, volume_pi_pi, Fin.prod_univ_four]
  simp only [Real.volume_Ico]
  change ENNReal.ofReal (2 * b - b) * ENNReal.ofReal (b - -b) *
    ENNReal.ofReal ((1 / 2 : ℝ) - -(1 / 2)) * ENNReal.ofReal (L / 2 - -L / 2) = _
  have h₁ : 0 ≤ 2 * b - b := by linarith
  have h₂ : 0 ≤ (2 * b - b) * (b - -b) := mul_nonneg h₁ (by linarith)
  rw [show (1 / 2 : ℝ) - -(1 / 2) = 1 by norm_num, ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul h₂]
  congr 1
  ring

private theorem sq_bound {x b : ℝ} (hl : -b ≤ x) (hu : x ≤ b) : x ^ 2 ≤ b ^ 2 :=
  sq_le_sq.mpr ((abs_le.mpr ⟨hl, hu⟩).trans (le_abs_self b))

private theorem strip_in_ball {b L : ℝ} (hb : 0 < b) (hb' : b ≤ 1 / 32)
    (hL : 0 < L) (hL' : L ≤ 1 / 8) : strip b L ⊆ cylinderBall L 1 := by
  intro q hq
  obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, ⟨hz, hz'⟩, h₃⟩ := strip_mem.mp hq
  refine ⟨h₃, ?_⟩
  nlinarith [sq_bound (show -(2 * b) ≤ q 0 by linarith) hx'.le, sq_bound hy hy'.le,
    sq_bound hz hz'.le, sq_bound (show -(L / 2) ≤ q 3 by linarith [h₃.1]) h₃.2.le,
    mul_nonneg hb.le (show 0 ≤ 1 / 32 - b by linarith),
    mul_nonneg hL.le (show 0 ≤ 1 / 8 - L by linarith)]

private theorem strip_integral {p : ℕ} (hp : 2 ≤ p) {a b L : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb' : b ≤ 1 / 32) :
    ENNReal.ofReal (L / 72) ≤ ∫⁻ q in strip b L,
      ENNReal.ofReal (laplacian (gradientLength (potential a)) q ^ p) := by
  have hb := ha.trans_le hab
  have hlarge (q : Cover) (hq : q ∈ strip b L) :
      1 / (12 * b) ≤ laplacian (gradientLength (potential a)) q := by
    rw [second_speed a ha]
    obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, _⟩ := strip_mem.mp hq
    have hx₂ := sq_bound (show -(2 * b) ≤ q 0 by linarith) hx'.le
    have hy₂ := sq_bound hy hy'.le
    let r := rad a (q 0) (q 1)
    have hp : 0 < r := rad_pos ha _ _
    have hs : r ^ 2 = q 0 ^ 2 + q 1 ^ 2 + a ^ 2 := rad_sq _ _ _
    have hr : r ≤ 3 * b := by
      by_contra! hh
      nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < r + 3 * b by positivity),
        sq_bound (show -b ≤ a by linarith) hab, sq_nonneg b]
    change 1 / (12 * b) ≤ _ / (4 * r ^ 3)
    calc
      _ ≤ 1 / (4 * r) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have hm := mul_nonneg (show 0 ≤ 4 * r by positivity) (sq_nonneg a)
        nlinarith [congrArg (fun t : ℝ => 4 * r * t) hs]
  have hbase : 1 ≤ 1 / (12 * b) := (le_div_iff₀ (by positivity)).2 (by linarith)
  calc
    _ = ENNReal.ofReal ((1 / (12 * b)) ^ 2) * volume (strip b L) := by
      rw [strip_vol hb.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    _ = ∫⁻ _ in strip b L, ENNReal.ofReal ((1 / (12 * b)) ^ 2) := by simp
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (strip_meas b L)] with q hq
      apply ENNReal.ofReal_le_ofReal
      exact (pow_le_pow_left₀ (by positivity) (hlarge q hq) 2).trans
        (pow_le_pow_right₀ (hbase.trans (hlarge q hq)) hp)

private def scale (n : ℕ) : ℝ := (1 / 32) / 2 ^ n

private theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

private theorem scale_succ (n : ℕ) : 2 * scale (n + 1) = scale n := by
  unfold scale
  rw [pow_succ]
  ring

private theorem scale_anti : Antitone scale := by
  apply antitone_nat_of_succ_le
  intro n
  linarith [scale_succ n, scale_pos (n + 1)]

private theorem strips_disjoint (L : ℝ) :
    Pairwise (fun m n => Disjoint (strip (scale m) L) (strip (scale n) L)) := by
  intro i j hij
  suffices h : ∀ m n, m < n → Disjoint (strip (scale m) L) (strip (scale n) L) by
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact h i j h'
    · exact (h j i h').symm
  intro m n hmn
  rw [Set.disjoint_left]
  intro q hq hq'
  have h₀ := (strip_mem.mp hq).1.1
  have h₁ := (strip_mem.mp hq').1.2
  have h₂ := scale_anti (show m + 1 ≤ n by omega)
  linarith [scale_succ m]

private theorem counterexample : type_of% @OMA.S_mo_462340.main := by
  intro p hp ε hε
  let L : ℝ := min (ε / 128) (1 / 8)
  have hL : 0 < L := lt_min (by positivity) (by norm_num)
  have hL' : L ≤ 1 / 8 := min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_ge (72 / L)
  let a := scale N
  have ha : 0 < a := scale_pos N
  have hscale (n : ℕ) : scale n ≤ 1 / 32 := (scale_anti (Nat.zero_le n)).trans (by norm_num [scale])
  have ha₈ : a ≤ 1 / 8 := by linarith [hscale N]
  have hsmall : ENNReal.ofReal (64 * L) < ENNReal.ofReal ε := by
    have hh : L ≤ ε / 128 := min_le_left _ _
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
  have hspeed (q : Cover) (hq : q ∈ cylinderBall L 2) :
      0 < gradientLength (potential a) q ∧ gradientLength (potential a) q ≤ 1 := by
    rw [speed]
    have hr := rad_pos ha (q 0) (q 1)
    have hs := rad_sq a (q 0) (q 1)
    have hb := hq.2
    constructor
    · positivity
    · nlinarith [sq_nonneg (q 2), sq_nonneg (q 3),
        mul_nonneg ha.le (show 0 ≤ 1 / 8 - a by linarith)]
  refine ⟨L, a, hL, ha, harmonic a, hspeed, ?_, ?_, ?_, integral_finite p ha hL.le⟩
  · refine lt_of_le_of_lt (integral_upper hL.le _ fun q hq => ?_) hsmall
    rw [ENNReal.ofReal_le_one, abs_of_nonpos (by linarith [(hspeed q hq).2])]
    linarith [(hspeed q hq).1]
  · refine lt_of_le_of_lt (integral_upper hL.le _ fun q _ => ?_) hsmall
    rw [hessian, ENNReal.ofReal_le_one]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  -- Each disjoint dyadic strip contributes at least L/72, even when p = 2.
  let f (q : Cover) := ENNReal.ofReal (laplacian (gradientLength (potential a)) q ^ p)
  have hsub : (⋃ i ∈ (Finset.range N : Set ℕ), strip (scale i) L) ⊆ cylinderBall L 1 :=
    iUnion₂_subset fun i _ => strip_in_ball (scale_pos i) (hscale i) hL hL'
  calc
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((N : ℝ) * (L / 72)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [(div_le_iff₀ hL).1 hN])
    _ = ∑ i ∈ Finset.range N, ENNReal.ofReal (L / 72) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range N, ∫⁻ q in strip (scale i) L, f q := by
      exact Finset.sum_le_sum fun i hi =>
        strip_integral hp ha (scale_anti (Finset.mem_range.mp hi).le) (hscale i)
    _ = ∫⁻ q in ⋃ i ∈ (Finset.range N : Set ℕ), strip (scale i) L, f q := by
      symm
      exact lintegral_biUnion_finset (fun _ _ _ _ h => strips_disjoint L h)
        (fun i _ => strip_meas (scale i) L) _
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl

end
end OMA.S_mo_462340

theorem OMA.solution : type_of% @OMA.S_mo_462340.main := OMA.S_mo_462340.counterexample
