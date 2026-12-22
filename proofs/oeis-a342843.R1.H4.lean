import OMAReductions.R_oeis_a342843_R1

/-!
# Finite disk-packing lower bound

Averaging over one fundamental cell gives a translate of the triangular lattice
with at least `n` points in the area-`2 * sqrt 3 * n` disk. For density constant
`D = π / (2 * sqrt 3)`, scale the points by `sqrt D / (sqrt n + 1)`.
The resulting centers have room for disks of this same radius within the unit disk.

The hexagonal basis, covolume calculation and lattice averaging are adapted from
Google DeepMind's formal-papers (Apache-2.0):
https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Geometry/SpherePacking/PlanarHexCovering.lean
https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Geometry/SpherePacking/BlichfeldtCounting.lean
The count-as-integral identity also uses TauCeti (Apache-2.0):
https://github.com/TauCetiProject/TauCeti/blob/221e0a9364e3a5c7fdda1d66db1510f2f819262b/TauCeti/MeasureTheory/Integral/Lebesgue/Encard.lean
-/

-- Credit: @lastguru-net
open MeasureTheory OMA.S_oeis_a342843
open scoped ENNReal Pointwise

namespace A342843DiskPacking

private abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The triangular lattice with minimum distance two. -/
noncomputable def hexBasis : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (Pi.basisFun ℝ (Fin 2)).map
    { toFun := fun c ↦ WithLp.toLp 2 ![2 * c 0 + c 1, Real.sqrt 3 * c 1]
      invFun := fun x ↦ ![(x 0 - x 1 / Real.sqrt 3) / 2, x 1 / Real.sqrt 3]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun c ↦ by
        have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ h3]
      right_inv := fun x ↦ by
        have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        ext i; fin_cases i <;> simp [mul_div_cancel₀ _ h3]
        ring }

private theorem hexBasis_zero : hexBasis 0 = WithLp.toLp 2 ![2, 0] := by
  ext i; fin_cases i <;> simp [hexBasis]

private theorem hexBasis_one : hexBasis 1 = WithLp.toLp 2 ![1, Real.sqrt 3] := by
  ext i; fin_cases i <;> simp [hexBasis]

private theorem norm_sq_hexBasis_combo (p q : ℝ) :
    ‖p • hexBasis 0 + q • hexBasis 1‖ ^ 2 = 4 * (p ^ 2 + p * q + q ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hexBasis_zero, hexBasis_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private abbrev lattice : Submodule ℤ E := Submodule.span ℤ (Set.range hexBasis)

private theorem norm_ge_two {x : E} (hx : x ∈ lattice) (h0 : x ≠ 0) : 2 ≤ ‖x‖ := by
  obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  rw [Fin.sum_univ_two] at h0 ⊢
  have hn : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra! h
    simp [h.1, h.2] at h0
  have hi : 1 ≤ z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 := by
    have hp : 0 < z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 := by
      rcases hn with h | h <;>
        nlinarith [sq_pos_of_ne_zero h, sq_nonneg (z 0 + z 1), sq_nonneg (z 0),
          sq_nonneg (z 1)]
    omega
  have hr : (1 : ℝ) ≤ (z 0 : ℝ) ^ 2 + (z 0 : ℝ) * (z 1 : ℝ) + (z 1 : ℝ) ^ 2 := by
    exact_mod_cast hi
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
  have hs := norm_sq_hexBasis_combo (z 0) (z 1)
  nlinarith [norm_nonneg ((z 0 : ℝ) • hexBasis 0 + (z 1 : ℝ) • hexBasis 1)]

private theorem hexCovolume :
    volume (ZSpan.fundamentalDomain hexBasis) = ENNReal.ofReal (2 * Real.sqrt 3) := by
  let bPi : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) :=
    hexBasis.map (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ))
  have hpre : WithLp.toLp 2 ⁻¹' ZSpan.fundamentalDomain hexBasis =
      ZSpan.fundamentalDomain bPi := by
    ext c
    simp only [Set.mem_preimage, ZSpan.mem_fundamentalDomain, bPi, Module.Basis.map_repr,
      LinearEquiv.trans_apply, WithLp.linearEquiv_symm_apply]
    rfl
  have hvol : volume (ZSpan.fundamentalDomain hexBasis) =
      volume (ZSpan.fundamentalDomain bPi) := by
    rw [← hpre]
    exact ((PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      (ZSpan.fundamentalDomain_measurableSet hexBasis).nullMeasurableSet).symm
  rw [hvol, ZSpan.volume_fundamentalDomain bPi]
  have hdet : (Matrix.of bPi).det = 2 * Real.sqrt 3 := by
    rw [Matrix.det_fin_two]
    simp [bPi, hexBasis_zero, hexBasis_one]
  rw [hdet, abs_of_nonneg (by positivity)]

/-- Averaging the number of translated lattice points in a measurable set. -/
private theorem countIntegral {G : AddSubgroup E} [Countable G] {F Ω : Set E}
    (hF : IsAddFundamentalDomain G F volume) (hΩ : MeasurableSet Ω) :
    ∫⁻ b in F, (({g : G | (g : E) + b ∈ Ω}).encard : ℝ≥0∞) = volume Ω := by
  have hmeas (g : G) : MeasurableSet {b : E | (g : E) + b ∈ Ω} :=
    hΩ.preimage (measurable_const_vadd g)
  have hc (b : E) : (({g : G | (g : E) + b ∈ Ω}).encard : ℝ≥0∞) =
      ∑' g : G, {x : E | (g : E) + x ∈ Ω}.indicator (fun _ ↦ 1) b := by
    rw [← ENNReal.tsum_set_one, tsum_subtype _ (fun _ ↦ (1 : ℝ≥0∞))]
    exact tsum_congr fun _ ↦ by simp only [Set.indicator, Set.mem_ofPred_eq]
  simp_rw [hc]
  rw [lintegral_tsum fun g ↦ (measurable_const.indicator (hmeas g)).aemeasurable]
  simp_rw [lintegral_indicator_const (hmeas _), one_mul]
  have hset (g : G) : {b : E | (g : E) + b ∈ Ω} = (-g) +ᵥ Ω := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, AddSubgroup.vadd_def, vadd_eq_add,
      AddSubgroup.coe_neg]
    exact ⟨fun hb ↦ ⟨(g : E) + b, hb, neg_add_cancel_left (g : E) b⟩,
      fun ⟨x, hx, hxb⟩ ↦ hxb ▸ (add_neg_cancel_left (g : E) x).symm ▸ hx⟩
  have hterm (g : G) :
      (volume.restrict F) {b : E | (g : E) + b ∈ Ω} = volume (((-g) +ᵥ Ω) ∩ F) := by
    rw [Measure.restrict_apply (hmeas g), hset g]
  simp_rw [hterm]
  exact ((Equiv.neg G).tsum_eq (fun g : G ↦ volume ((g +ᵥ Ω) ∩ F))).trans
    (hF.measure_eq_tsum Ω).symm

/-- An area of at least `n` fundamental cells supplies `n` separated points. -/
private theorem separatedPoints {Ω : Set E} (hΩ : MeasurableSet Ω) {n : ℕ} (hn : 0 < n)
    (harea : (n : ℝ≥0∞) * ENNReal.ofReal (2 * Real.sqrt 3) ≤ volume Ω) :
    ∃ x : Fin n → E, (∀ i, x i ∈ Ω) ∧ (∀ i j, i ≠ j → 2 ≤ dist (x i) (x j)) := by
  classical
  let G := lattice.toAddSubgroup
  let F := ZSpan.fundamentalDomain hexBasis
  let : Countable G := inferInstanceAs (Countable lattice)
  have hF : IsAddFundamentalDomain G F volume := ZSpan.isAddFundamentalDomain' hexBasis volume
  have hvol : volume F = ENNReal.ofReal (2 * Real.sqrt 3) := hexCovolume
  let S (b : E) : Set G := {g | (g : E) + b ∈ Ω}
  have havg : ∫⁻ b in F, ((S b).encard : ℝ≥0∞) = volume Ω := countIntegral hF hΩ
  have hex : ∃ b ∈ F, (n : ℕ∞) ≤ (S b).encard := by
    by_contra! h
    have hae : ∀ᵐ b ∂volume.restrict F, ((S b).encard : ℝ≥0∞) ≤ ((n - 1 : ℕ) : ℝ≥0∞) := by
      refine (ae_restrict_mem₀ hF.nullMeasurableSet).mono fun b hb ↦ ?_
      have hlt : (S b).encard < (n : ℕ∞) := h b hb
      have hfin : (S b).Finite := Set.encard_lt_top_iff.mp (hlt.trans (ENat.natCast_lt_top n))
      rw [← hfin.cast_ncard_eq] at hlt ⊢
      exact_mod_cast Nat.le_sub_one_of_lt (by exact_mod_cast hlt : (S b).ncard < n)
    have hle : volume Ω ≤ ((n - 1 : ℕ) : ℝ≥0∞) * volume F := by
      rw [← havg]
      exact (lintegral_mono_ae hae).trans_eq (by rw [setLIntegral_const, mul_comm])
    have hlt : ((n - 1 : ℕ) : ℝ≥0∞) * volume F < (n : ℝ≥0∞) * volume F := by
      rw [hvol]
      apply ENNReal.mul_lt_mul_left (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top
      exact_mod_cast (show n - 1 < n by omega)
    rw [← hvol] at harea
    exact (harea.trans hle).not_gt hlt
  obtain ⟨b, _, hb⟩ := hex
  obtain ⟨T, hTS, hcard⟩ := Set.exists_subset_encard_eq hb
  have hT : T.Finite := Set.encard_lt_top_iff.mp (hcard ▸ ENat.natCast_lt_top n)
  let : Fintype T := hT.fintype
  let e : Fin n ≃ T := (Fintype.equivFinOfCardEq (by
    exact_mod_cast (ENat.card_eq_coe_fintype_card (α := T)).symm.trans hcard)).symm
  refine ⟨fun i ↦ ((e i : G) : E) + b, fun i ↦ hTS (e i).property, ?_⟩
  intro i j hij
  rw [dist_add_right, dist_eq_norm]
  exact norm_ge_two (lattice.sub_mem (e i : G).property (e j : G).property)
    (fun h ↦ hij (e.injective (Subtype.ext (Subtype.ext (sub_eq_zero.mp h)))))

private theorem pointDist (x y : E) :
    distSq (x 0, x 1) (y 0, y 1) = dist x y ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [distSq, PiLp.sub_apply, sq_abs]

/-- Pack using a translate of the triangular lattice in the eroded disk. -/
theorem diskLowerBound : OMA.R_oeis_a342843_R1.H4 := by
  intro n hn
  let D := Real.pi / (2 * Real.sqrt 3)
  let t := Real.sqrt n
  let d := Real.sqrt D
  let R := t / d
  let r := d / (t + 1)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := by positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hd : 0 < d := Real.sqrt_pos.2 hD
  have ht : 0 < t := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hd2 : d ^ 2 = D := Real.sq_sqrt hD.le
  have ht2 : t ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hR : 0 < R := div_pos ht hd
  have hr : 0 < r := div_pos hd (by positivity)
  have hD' : D = Real.sqrt 3 * Real.pi / 6 := by
    dsimp [D]
    field_simp
    nlinarith [congrArg (· * Real.pi) h3]
  have hdle : d ≤ 1 := by
    apply (Real.sqrt_le_one).2
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt 3)).2
    have hs : (1.6 : ℝ) ≤ Real.sqrt 3 := by nlinarith
    nlinarith [Real.pi_lt_d2]
  have hroom : r * R + r ≤ 1 := by
    calc
      r * R + r = (t + d) / (t + 1) := by dsimp [r, R]; field_simp
      _ ≤ 1 := (div_le_one (by positivity)).2 (add_le_add_right hdle t)
  have harea' : R ^ 2 * Real.pi = (n : ℝ) * (2 * Real.sqrt 3) := by
    dsimp [R]
    rw [div_pow, ht2, hd2]
    dsimp [D]
    field_simp
  have harea : (n : ℝ≥0∞) * ENNReal.ofReal (2 * Real.sqrt 3) ≤
      volume (Metric.closedBall (0 : E) R) := by
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_mul (sq_nonneg _), harea', ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp
  obtain ⟨x, hx, hsep⟩ := separatedPoints Metric.isClosed_closedBall.measurableSet hn harea
  let y (i : Fin n) : E := r • x i
  let c (i : Fin n) : Point := (y i 0, y i 1)
  have hy (i : Fin n) : ‖y i‖ ≤ r * R := by
    have hi : ‖x i‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx i
    simpa [y, norm_smul, abs_of_pos hr] using mul_le_mul_of_nonneg_left hi hr.le
  refine ⟨r, c, ⟨hr, ?_, ?_⟩, ?_⟩
  · intro i p hp
    let u : E := WithLp.toLp 2 ![p.1, p.2]
    have hdist : dist u (y i) ≤ r := by
      have hsq : dist u (y i) ^ 2 ≤ r ^ 2 := by simpa [← pointDist, u, c] using hp
      nlinarith [dist_nonneg (x := u) (y := y i)]
    have hu : ‖u‖ ≤ 1 := by
      have h := dist_triangle u (y i) (0 : E)
      rw [dist_zero_right, dist_zero_right] at h
      linarith [hy i]
    have hu2 : dist u (0 : E) ^ 2 ≤ 1 := by
      rw [dist_zero_right]
      nlinarith [norm_nonneg u]
    simpa [container, u] using (pointDist u (0 : E)).trans_le hu2
  · intro i j hij
    change 4 * r ^ 2 ≤ distSq (y i 0, y i 1) (y j 0, y j 1)
    rw [pointDist, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      mul_pow, ← dist_eq_norm]
    have h := hsep i j hij
    nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ dist (x i) (x j) ^ 2 - 4 by nlinarith)]
  · have hdensity : density n 0 r = (n : ℝ) * r ^ 2 := by
      simp [density, containerArea]
      field_simp [Real.pi_ne_zero]
    rw [hdensity, ← hD']
    change D / (1 + t⁻¹) ^ 2 ≤ (n : ℝ) * r ^ 2
    rw [← hd2, ← ht2]
    apply le_of_eq
    dsimp [r]
    have ht1 : t + 1 ≠ 0 := by positivity
    have htinv : 1 + t⁻¹ ≠ 0 := by positivity
    field_simp [ht.ne', ht1, htinv]

end A342843DiskPacking

theorem OMA.solution : OMA.R_oeis_a342843_R1.H4 :=
  A342843DiskPacking.diskLowerBound
