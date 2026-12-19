import OMAStatements.S_mo_457525

namespace OMA.S_mo_457525.Aux

open MeasureTheory ProbabilityTheory Real

noncomputable def toE {d : ℕ} (u : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (u i : ℝ))

lemma toE_apply {d : ℕ} (u : Fin d → ℤ) (i : Fin d) : toE u i = (u i : ℝ) := rfl

lemma toE_add {d : ℕ} (u v : Fin d → ℤ) : toE (u + v) = toE u + toE v := by
  ext i; simp [toE_apply]

lemma toE_ne_zero {d : ℕ} {u : Fin d → ℤ} (h : toE u ≠ 0) : u ≠ 0 := by
  rintro rfl; apply h; ext i; simp [toE_apply]

lemma dot_eq {d : ℕ} (u v : Fin d → ℤ) : dot u v = inner ℝ (toE u) (toE v) := by
  simp only [dot, PiLp.inner_apply, toE_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

lemma sqrt_dot {d : ℕ} (u : Fin d → ℤ) : Real.sqrt (dot u u) = ‖toE u‖ := by
  rw [dot_eq, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

lemma acute_eq {d : ℕ} (u v : Fin d → ℤ) : acuteAngle u v =
    arccos (|inner ℝ (toE u) (toE v)| / (‖toE u‖ * ‖toE v‖)) := by
  rw [acuteAngle, sqrt_dot, sqrt_dot, dot_eq]

section geom
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma cos_formula {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    inner ℝ x y / (‖x‖ * ‖y‖) = 1 - ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 / 2 := by
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right]
  simp only [norm_inv, norm_norm]
  field_simp
  ring

lemma angle_lt {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (h : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ η) :
    arccos (|inner ℝ x y| / (‖x‖ * ‖y‖)) < 2 * η := by
  have hc := cos_formula hx hy
  have hab : |inner ℝ x y| / (‖x‖ * ‖y‖) = |inner ℝ x y / (‖x‖ * ‖y‖)| := by
    rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖x‖ * ‖y‖)]
  rw [hab]
  have h1 := abs_real_inner_div_norm_mul_norm_le_one x y
  have hsq : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 ≤ η ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hge : 1 - η ^ 2 / 2 ≤ |inner ℝ x y / (‖x‖ * ‖y‖)| := by
    rw [hc]; exact le_trans (by linarith) (le_abs_self _)
  have hcb := Real.cos_bound (x := 2 * η) (by rw [abs_of_pos (by linarith)]; linarith)
  have hcos : Real.cos (2 * η) < 1 - η ^ 2 / 2 := by
    rw [abs_of_pos (by linarith : (0:ℝ) < 2 * η)] at hcb
    have := (abs_le.mp hcb).2
    have e : (2 * η) ^ 4 * (5 / 96) = (5 / 6) * η ^ 2 * η ^ 2 := by ring
    have hq : η ^ 2 ≤ 1 / 4 := by nlinarith
    have hp : 0 < η ^ 2 := by positivity
    nlinarith
  have hpi : 2 * η ≤ π := by linarith [Real.pi_gt_three]
  calc arccos |inner ℝ x y / (‖x‖ * ‖y‖)| < arccos (Real.cos (2 * η)) :=
        Real.arccos_lt_arccos (Real.neg_one_le_cos _) (by linarith) h1
    _ = 2 * η := Real.arccos_cos (by linarith) hpi

lemma perturb {x y : F} (hy : y ≠ 0) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / ‖y‖ := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  by_cases hx : x = 0
  · subst hx; simp [norm_smul, hy'.ne']
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have e : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = (‖x‖⁻¹ - ‖y‖⁻¹) • x + ‖y‖⁻¹ • (x - y) := by
    rw [sub_smul, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy')]
  have : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖x‖ = |‖y‖ - ‖x‖| / ‖y‖ := by
    rw [inv_sub_inv hx'.ne' hy'.ne', abs_div, abs_of_pos (mul_pos hx' hy')]
    field_simp
  rw [this]
  have h2 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
  have : |‖y‖ - ‖x‖| / ‖y‖ + ‖y‖⁻¹ * ‖x - y‖ = (|‖y‖ - ‖x‖| + ‖x - y‖) / ‖y‖ := by
    field_simp
  rw [this]
  gcongr
  linarith
end geom

noncomputable def cell {d : ℕ} (m : ℕ) (u : Fin d → ℤ) : Fin d → ℤ :=
  fun i => ⌊(m : ℝ) * (u i : ℝ) / ‖toE u‖⌋

lemma abs_coord_le {d : ℕ} (u : Fin d → ℤ) (i : Fin d) : |(u i : ℝ)| ≤ ‖toE u‖ := by
  have := PiLp.norm_apply_le (p := 2) (toE u) i
  simpa [toE_apply] using this

lemma cell_mem {d : ℕ} (m : ℕ) (u : Fin d → ℤ) :
    cell m u ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) m) := by
  rw [Fintype.mem_piFinset]
  intro i
  have hb : |(m : ℝ) * (u i : ℝ) / ‖toE u‖| ≤ m := by
    rcases eq_or_lt_of_le (norm_nonneg (toE u)) with h | h
    · rw [← h]; simp
    · rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos h, div_le_iff₀ h]
      exact mul_le_mul_of_nonneg_left (abs_coord_le u i) (Nat.cast_nonneg _)
  rw [abs_le] at hb
  simp only [Finset.mem_Icc, cell]
  constructor
  · apply Int.le_floor.mpr; push_cast; linarith
  · have := Int.floor_le ((m : ℝ) * (u i : ℝ) / ‖toE u‖)
    have : ((⌊(m : ℝ) * (u i : ℝ) / ‖toE u‖⌋ : ℤ) : ℝ) ≤ (m : ℤ) := by push_cast; linarith
    exact_mod_cast this

lemma cell_close {d : ℕ} {m : ℕ} (hm : 0 < m) {u v : Fin d → ℤ}
    (h : cell m u = cell m v) :
    ‖‖toE u‖⁻¹ • toE u - ‖toE v‖⁻¹ • toE v‖ ≤ d / m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hc : ∀ i, |(‖toE u‖⁻¹ • toE u - ‖toE v‖⁻¹ • toE v) i| ≤ 1 / m := by
    intro i
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h i)
    have e : (m : ℝ) * (u i : ℝ) / ‖toE u‖ - (m : ℝ) * (v i : ℝ) / ‖toE v‖ =
        m * ((‖toE u‖⁻¹ • toE u - ‖toE v‖⁻¹ • toE v) i) := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, toE_apply, smul_eq_mul]; ring
    rw [e, abs_mul, abs_of_pos hm'] at h1
    rw [le_div_iff₀ hm']; linarith
  have hsq : ‖‖toE u‖⁻¹ • toE u - ‖toE v‖⁻¹ • toE v‖ ^ 2 ≤ ((d:ℝ) / m) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i, ((‖toE u‖⁻¹ • toE u - ‖toE v‖⁻¹ • toE v) i) ^ 2
        ≤ ∑ _i : Fin d, (1 / (m:ℝ)) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
      _ = d * (1 / (m:ℝ)) ^ 2 := by simp
      _ ≤ ((d:ℝ) / m) ^ 2 := by
          rw [div_pow, div_pow, one_pow, mul_one_div]
          rcases Nat.eq_zero_or_pos d with hd | hd
          · subst hd; simp
          · have : (d:ℝ) ≤ (d:ℝ)^2 := by
              have : (1:ℝ) ≤ d := by exact_mod_cast hd
              nlinarith
            exact div_le_div_of_nonneg_right this (by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

lemma geom_main {d : ℕ} (hd : 0 < d) {m : ℕ} (hm : 4 * d ≤ m) (a b U V : Fin d → ℤ)
    {α R : ℝ} (ha : ‖toE a‖ ≤ α) (hb : ‖toE b‖ ≤ α) (hU : R ≤ ‖toE U‖) (hV : R ≤ ‖toE V‖)
    (hR : 0 < R) (hαR : 4 * α * m ≤ R) (hc : cell m U = cell m V) :
    a + U ≠ 0 ∧ b + V ≠ 0 ∧ acuteAngle (a + U) (b + V) < 4 * d / m := by
  have hm0 : 0 < m := by omega
  have hmR : (0:ℝ) < m := by exact_mod_cast hm0
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hm4 : (4:ℝ) * d ≤ m := by exact_mod_cast hm
  have hα0 : 0 ≤ α := (norm_nonneg _).trans ha
  have hαR' : α < R := by nlinarith
  have key : ∀ (a U : Fin d → ℤ), ‖toE a‖ ≤ α → R ≤ ‖toE U‖ →
      toE (a + U) ≠ 0 ∧ ‖‖toE (a + U)‖⁻¹ • toE (a + U) - ‖toE U‖⁻¹ • toE U‖ ≤ d / (2 * m) := by
    intro a U ha hU
    have hU0 : toE U ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR hU)
    rw [toE_add]
    refine ⟨?_, ?_⟩
    · intro h0
      have : ‖toE U‖ ≤ ‖toE a‖ := by
        have : toE U = -toE a := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm, h0]
        rw [this, norm_neg]
      linarith
    · refine (perturb hU0).trans ?_
      rw [add_sub_cancel_right]
      rw [div_le_div_iff₀ (lt_of_lt_of_le hR hU) (by positivity)]
      have : 2 * ‖toE a‖ * (2 * m) ≤ 4 * α * m := by nlinarith
      nlinarith
  obtain ⟨h1, h1'⟩ := key a U ha hU
  obtain ⟨h2, h2'⟩ := key b V hb hV
  have h3 := cell_close hm0 hc
  refine ⟨toE_ne_zero h1, toE_ne_zero h2, ?_⟩
  rw [acute_eq]
  have hη : ‖‖toE (a + U)‖⁻¹ • toE (a + U) - ‖toE (b + V)‖⁻¹ • toE (b + V)‖ ≤ 2 * d / m := by
    have e : ‖toE (a + U)‖⁻¹ • toE (a + U) - ‖toE (b + V)‖⁻¹ • toE (b + V) =
      (‖toE (a + U)‖⁻¹ • toE (a + U) - ‖toE U‖⁻¹ • toE U) +
      (‖toE U‖⁻¹ • toE U - ‖toE V‖⁻¹ • toE V) -
      (‖toE (b + V)‖⁻¹ • toE (b + V) - ‖toE V‖⁻¹ • toE V) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le (‖toE (a + U)‖⁻¹ • toE (a + U) - ‖toE U‖⁻¹ • toE U)
      (‖toE U‖⁻¹ • toE U - ‖toE V‖⁻¹ • toE V)
    rw [norm_sub_rev (‖toE (b + V)‖⁻¹ • toE (b + V))] at h2'
    have : (d:ℝ) / (2 * m) + d / m + d / (2 * m) = 2 * d / m := by field_simp; ring
    rw [norm_sub_rev] at h2'
    linarith
  have := angle_lt h1 h2 (by positivity) (by rw [div_le_iff₀ hmR]; linarith) hη
  have e2 : 2 * (2 * (d:ℝ) / m) = 4 * d / m := by ring
  linarith

section moments
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma intb {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (h : ∀ᵐ ω ∂μ, |g ω| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (by simpa [Real.norm_eq_abs] using h)

lemma moments {ι : Type*} [DecidableEq ι] (f : ι → Ω → ℝ) (hf : ∀ i, Measurable (f i))
    (hind : iIndepFun f μ) {B σ2 : ℝ} (hB0 : 0 ≤ B) (hB : ∀ i, ∀ᵐ ω ∂μ, |f i ω| ≤ B)
    (h0 : ∀ i, ∫ ω, f i ω ∂μ = 0) (h2 : ∀ i, ∫ ω, f i ω ^ 2 ∂μ = σ2) (S : Finset ι) :
    (∀ᵐ ω ∂μ, |(∑ j ∈ S, f j) ω| ≤ S.card * B) ∧ ∫ ω, (∑ j ∈ S, f j) ω ∂μ = 0 ∧
    ∫ ω, ((∑ j ∈ S, f j) ω) ^ 2 ∂μ = S.card * σ2 ∧
    ∫ ω, ((∑ j ∈ S, f j) ω) ^ 4 ∂μ ≤ 3 * S.card ^ 2 * B ^ 4 := by
  have hpowB : ∀ i (k : ℕ), ∀ᵐ ω ∂μ, |f i ω ^ k| ≤ B ^ k := by
    intro i k
    filter_upwards [hB i] with ω h
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h k
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨ihB, ih1, ih2, ih4⟩ := ih
    have hσB : σ2 ≤ B ^ 2 := by
      rw [← h2 i]
      calc ∫ ω, f i ω ^ 2 ∂μ ≤ ∫ _ω, B ^ 2 ∂μ := by
            apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
              (integrable_const _)
            filter_upwards [hpowB i 2] with ω h
            exact (le_abs_self _).trans h
        _ = B ^ 2 := by simp
    have hσ0 : 0 ≤ σ2 := by rw [← h2 i]; exact integral_nonneg fun _ => by positivity
    have h4 : ∫ ω, f i ω ^ 4 ∂μ ≤ B ^ 4 := by
      calc ∫ ω, f i ω ^ 4 ∂μ ≤ ∫ _ω, B ^ 4 ∂μ := by
            apply integral_mono_ae (intb ((hf i).pow_const 4) (hpowB i 4)) (integrable_const _)
            filter_upwards [hpowB i 4] with ω h
            exact (le_abs_self _).trans h
        _ = B ^ 4 := by simp
    set Z := ∑ j ∈ S, f j with hZ
    have hZm : Measurable Z := by
      have := Finset.measurable_sum S (fun j _ => hf j)
      convert this using 1; ext ω; simp [hZ]
    have hYm := hf i
    have hind' : IndepFun Z (f i) μ := hind.indepFun_finsetSum_of_notMem hf hi
    have hsum : (∑ j ∈ insert i S, f j) = fun ω => f i ω + Z ω := by
      rw [Finset.sum_insert hi]; rfl
    rw [hsum, Finset.card_insert_of_notMem hi]
    have hZpow : ∀ k : ℕ, ∀ᵐ ω ∂μ, |Z ω ^ k| ≤ (S.card * B) ^ k := by
      intro k
      filter_upwards [ihB] with ω h
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h k
    have hint : ∀ a b : ℕ, Integrable (fun ω => Z ω ^ a * f i ω ^ b) μ := by
      intro a b
      refine intb ((hZm.pow_const a).mul (hYm.pow_const b)) (C := (S.card * B) ^ a * B ^ b) ?_
      filter_upwards [hZpow a, hpowB i b] with ω h1 h2
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hprod : ∀ a b : ℕ, ∫ ω, Z ω ^ a * f i ω ^ b ∂μ =
        (∫ ω, Z ω ^ a ∂μ) * ∫ ω, f i ω ^ b ∂μ := by
      intro a b
      exact hind'.integral_fun_comp_mul_comp (f := fun x : ℝ => x ^ a) (g := fun x : ℝ => x ^ b)
        hZm.aemeasurable hYm.aemeasurable
        (measurable_id.pow_const a).aestronglyMeasurable
        (measurable_id.pow_const b).aestronglyMeasurable
    have e0 : ∀ g : Ω → ℝ, (fun ω => g ω ^ 0) = fun _ => 1 := fun g => by funext; simp
    have hZ0 : ∫ ω, Z ω ^ 0 ∂μ = 1 := by simp
    have hY0 : ∫ ω, f i ω ^ 0 ∂μ = 1 := by simp
    have hZ1 : ∫ ω, Z ω ^ 1 ∂μ = 0 := by simpa using ih1
    have hY1 : ∫ ω, f i ω ^ 1 ∂μ = 0 := by simpa using h0 i
    refine ⟨?_, ?_, ?_, ?_⟩
    · filter_upwards [ihB, hB i] with ω h1 h2
      calc |f i ω + Z ω| ≤ |f i ω| + |Z ω| := abs_add_le _ _
        _ ≤ ((S.card + 1 : ℕ) : ℝ) * B := by push_cast; linarith
    · rw [integral_add (intb hYm (hB i)) (intb hZm ihB), h0, ih1]; simp
    · have e : (fun ω => (f i ω + Z ω) ^ 2) = fun ω =>
          (Z ω ^ 2 * f i ω ^ 0 + 2 * (Z ω ^ 1 * f i ω ^ 1)) + Z ω ^ 0 * f i ω ^ 2 := by
        funext ω; ring
      have i1 : Integrable (fun ω => Z ω ^ 2 * f i ω ^ 0 + 2 * (Z ω ^ 1 * f i ω ^ 1)) μ :=
        (hint 2 0).add ((hint 1 1).const_mul 2)
      have i2 : Integrable (fun ω => 2 * (Z ω ^ 1 * f i ω ^ 1)) μ := (hint 1 1).const_mul 2
      rw [e, integral_add i1 (hint 0 2), integral_add (hint 2 0) i2, integral_const_mul,
        hprod, hprod, hprod, hZ1, hY0, hZ0, h2, ih2]
      push_cast; ring
    · have e : (fun ω => (f i ω + Z ω) ^ 4) = fun ω =>
          (((Z ω ^ 4 * f i ω ^ 0 + 4 * (Z ω ^ 3 * f i ω ^ 1)) + 6 * (Z ω ^ 2 * f i ω ^ 2))
            + 4 * (Z ω ^ 1 * f i ω ^ 3)) + Z ω ^ 0 * f i ω ^ 4 := by
        funext ω; ring
      have j1 : Integrable (fun ω => 4 * (Z ω ^ 3 * f i ω ^ 1)) μ := (hint 3 1).const_mul 4
      have j2 : Integrable (fun ω => 6 * (Z ω ^ 2 * f i ω ^ 2)) μ := (hint 2 2).const_mul 6
      have j3 : Integrable (fun ω => 4 * (Z ω ^ 1 * f i ω ^ 3)) μ := (hint 1 3).const_mul 4
      have k1 : Integrable (fun ω => Z ω ^ 4 * f i ω ^ 0 + 4 * (Z ω ^ 3 * f i ω ^ 1)) μ :=
        (hint 4 0).add j1
      have k2 : Integrable (fun ω => (Z ω ^ 4 * f i ω ^ 0 + 4 * (Z ω ^ 3 * f i ω ^ 1))
        + 6 * (Z ω ^ 2 * f i ω ^ 2)) μ := k1.add j2
      have k3 : Integrable (fun ω => ((Z ω ^ 4 * f i ω ^ 0 + 4 * (Z ω ^ 3 * f i ω ^ 1))
        + 6 * (Z ω ^ 2 * f i ω ^ 2)) + 4 * (Z ω ^ 1 * f i ω ^ 3)) μ := k2.add j3
      rw [e, integral_add k3 (hint 0 4), integral_add k2 j3, integral_add k1 j2,
        integral_add (hint 4 0) j1,
        integral_const_mul, integral_const_mul, integral_const_mul,
        hprod, hprod, hprod, hprod, hprod, hZ1, hY1, hY0, hZ0, h2, ih2]
      have := h4
      have hn : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
      have hB4 : σ2 * σ2 ≤ B ^ 4 := by nlinarith
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hB4 hn]

lemma pz {Z : Ω → ℝ} (hZ : Measurable Z) {C n σ2 B : ℝ} (hC : ∀ᵐ ω ∂μ, |Z ω| ≤ C)
    (h2 : ∫ ω, Z ω ^ 2 ∂μ = n * σ2) (h4 : ∫ ω, Z ω ^ 4 ∂μ ≤ 3 * n ^ 2 * B ^ 4)
    (hn : 0 < n) (hσ : 0 < σ2) (hB : 0 < B) :
    σ2 ^ 2 / (48 * B ^ 4) ≤ μ.real {ω | n * σ2 / 2 ≤ Z ω ^ 2} := by
  set A := {ω | n * σ2 / 2 ≤ Z ω ^ 2} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const (hZ.pow_const 2)
  set L := 12 * n * B ^ 4 / σ2 with hL
  have hL0 : 0 < L := by positivity
  have hpt : ∀ ω, Z ω ^ 2 ≤ n * σ2 / 2 + L * A.indicator 1 ω + Z ω ^ 4 / L := by
    intro ω
    have hz4 : 0 ≤ Z ω ^ 4 / L := by positivity
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h]
      simp only [Pi.one_apply, mul_one]
      by_cases h' : Z ω ^ 2 ≤ L
      · linarith [show 0 ≤ n * σ2 / 2 by positivity]
      · replace h' := lt_of_not_ge h'
        have : Z ω ^ 2 ≤ Z ω ^ 4 / L := by
          rw [le_div_iff₀ hL0]
          have : Z ω ^ 4 = Z ω ^ 2 * Z ω ^ 2 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left h'.le (by positivity)
        linarith [show 0 ≤ n * σ2 / 2 by positivity]
    · rw [Set.indicator_of_notMem h]
      have h' : Z ω ^ 2 < n * σ2 / 2 := by simpa [hA] using h
      linarith
  have hZ2i : Integrable (fun ω => Z ω ^ 2) μ := by
    refine intb (hZ.pow_const 2) (C := C ^ 2) ?_
    filter_upwards [hC] with ω h
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hZ4i : Integrable (fun ω => Z ω ^ 4) μ := by
    refine intb (hZ.pow_const 4) (C := C ^ 4) ?_
    filter_upwards [hC] with ω h
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 4
  have hIi : Integrable (fun ω => L * A.indicator 1 ω) μ :=
    ((integrable_const (1:ℝ)).indicator hAm).const_mul L
  have i1 : Integrable (fun ω => n * σ2 / 2 + L * A.indicator 1 ω) μ :=
    (integrable_const _).add hIi
  have i2 : Integrable (fun ω => n * σ2 / 2 + L * A.indicator 1 ω + Z ω ^ 4 / L) μ :=
    i1.add (hZ4i.div_const L)
  have hmono : ∫ ω, Z ω ^ 2 ∂μ ≤ ∫ ω, (n * σ2 / 2 + L * A.indicator 1 ω + Z ω ^ 4 / L) ∂μ :=
    integral_mono hZ2i i2 hpt
  rw [integral_add i1 (hZ4i.div_const L),
    integral_add (integrable_const _) hIi, integral_const_mul, integral_indicator_one hAm,
    integral_div, integral_const, h2] at hmono
  simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
  have hq : (∫ ω, Z ω ^ 4 ∂μ) / L ≤ n * σ2 / 4 := by
    rw [div_le_iff₀ hL0, hL]
    calc (∫ ω, Z ω ^ 4 ∂μ) ≤ 3 * n ^ 2 * B ^ 4 := h4
      _ = n * σ2 / 4 * (12 * n * B ^ 4 / σ2) := by field_simp; ring
  have hdv : ∫ a, Z a ^ 4 / L ∂μ = (∫ a, Z a ^ 4 ∂μ) / L := integral_div L _
  have hfin : n * σ2 / 4 ≤ L * μ.real A := by linarith
  rw [hL] at hfin
  rw [div_le_iff₀ (by positivity)]
  have : n * σ2 / 4 = (σ2 ^ 2 / (48 * B ^ 4)) * (12 * n * B ^ 4 / σ2) := by
    field_simp; ring
  rw [this] at hfin
  have h12 : 0 < 12 * n * B ^ 4 / σ2 := by positivity
  have := le_of_mul_le_mul_right (by linarith [hfin] : (σ2 ^ 2 / (48 * B ^ 4)) *
    (12 * n * B ^ 4 / σ2) ≤ μ.real A * (12 * n * B ^ 4 / σ2)) h12
  rw [div_le_iff₀ (by positivity)] at this
  exact this
end moments

section params

def T (k : ℕ) : ℕ := 2 ^ (k * k)

def cc (d : ℕ) : ℕ := 2 * 2 ^ d * (4 * d) ^ d

def mm (d k : ℕ) : ℕ := Nat.findGreatest (fun j => j ^ d ≤ cc d * (k + 1)) (cc d * (k + 1))

lemma mm_pow_le {d : ℕ} (hd : 0 < d) (k : ℕ) : mm d k ^ d ≤ cc d * (k + 1) := by
  have := Nat.findGreatest_spec (P := fun j => j ^ d ≤ cc d * (k + 1)) (m := 0)
    (n := cc d * (k + 1)) (Nat.zero_le _) (by simp [zero_pow hd.ne'])
  exact this

lemma lt_mm_succ_pow {d : ℕ} (hd : 0 < d) (k : ℕ) : cc d * (k + 1) < (mm d k + 1) ^ d := by
  by_cases h : mm d k + 1 ≤ cc d * (k + 1)
  · have := Nat.findGreatest_is_greatest (P := fun j => j ^ d ≤ cc d * (k + 1))
      (Nat.lt_succ_self _) h
    exact lt_of_not_ge this
  · push Not at h
    calc cc d * (k + 1) < mm d k + 1 := h
      _ ≤ (mm d k + 1) ^ d := Nat.le_self_pow hd.ne' _

lemma mm_ge {d : ℕ} (hd : 0 < d) (k : ℕ) : 8 * d ≤ mm d k := by
  have h1 := lt_mm_succ_pow hd k
  have h2 : (8 * d) ^ d < (mm d k + 1) ^ d := by
    calc (8 * d) ^ d = 2 ^ d * (4 * d) ^ d := by rw [← mul_pow]; ring_nf
      _ < cc d * (k + 1) := by
        unfold cc
        have : 0 < 2 ^ d * (4 * d) ^ d := by positivity
        nlinarith
      _ < _ := h1
  have := (Nat.pow_lt_pow_iff_left hd.ne').mp h2
  omega

lemma mm_le {d : ℕ} (hd : 0 < d) (k : ℕ) : mm d k ≤ cc d * (k + 1) :=
  (Nat.le_self_pow hd.ne' _).trans (mm_pow_le hd k)

lemma card_cells (d m : ℕ) :
    (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) m)).card = (2 * m + 1) ^ d := by
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  congr 1; omega

lemma log_T_le (k : ℕ) : Real.log ((T (k + 1) : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by
  set a := (k + 1) * (k + 1) with ha
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h1 : ((T (k + 1) : ℝ) + 2) ≤ 2 ^ (a + 1) := by
    unfold T
    have : (2:ℕ) ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
    have : (2:ℝ) ≤ 2 ^ a := by exact_mod_cast this
    rw [pow_succ]; push_cast; linarith
  calc Real.log ((T (k + 1) : ℝ) + 2) ≤ Real.log (2 ^ (a + 1)) :=
        Real.log_le_log (by positivity) h1
    _ = (a + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    _ ≤ (a + 1) * 1 := by
        gcongr; linarith [Real.log_two_lt_d9]
    _ ≤ 2 * ((k : ℝ) + 1) ^ 2 := by
        rw [ha]; push_cast; nlinarith

lemma rate_bound {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (4 * d : ℝ) / mm d k < angleRate d (T (k + 1)) := by
  set m := mm d k
  have hm8 := mm_ge hd k
  have hmpos : 0 < m := by omega
  have hmR : (0:ℝ) < m := by exact_mod_cast hmpos
  -- m^d > 2 (4d)^d (k+1)
  have hmd : 2 * (4 * d) ^ d * (k + 1) < m ^ d := by
    have h1 := lt_mm_succ_pow hd k
    have h2 : (m + 1) ^ d ≤ 2 ^ d * m ^ d := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d
    unfold cc at h1
    have h3 : 2 ^ d * (2 * (4 * d) ^ d * (k + 1)) < 2 ^ d * m ^ d := by
      calc 2 ^ d * (2 * (4 * d) ^ d * (k + 1)) = 2 * 2 ^ d * (4 * d) ^ d * (k + 1) := by ring
        _ < _ := lt_of_lt_of_le h1 h2
    exact Nat.lt_of_mul_lt_mul_left h3
  have hmdR : (2 * (4 * d : ℝ) ^ d * (k + 1)) < (m : ℝ) ^ d := by exact_mod_cast hmd
  set L := Real.log ((T (k + 1) : ℝ) + 2) with hL
  have hL0 : 0 < L := by
    apply Real.log_pos; have : (0:ℝ) ≤ T (k + 1) := Nat.cast_nonneg _
    linarith
  have hLb := log_T_le k
  set r := L ^ (-(1:ℝ) / (2 * (d:ℝ))) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hL0 _
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hr2 : r ^ (2 * d) = L⁻¹ := by
    rw [hr, ← Real.rpow_mul_natCast hL0.le]
    have : (-(1:ℝ) / (2 * (d:ℝ))) * ((2 * d : ℕ) : ℝ) = -1 := by
      push_cast; field_simp
    rw [this, Real.rpow_neg_one]
  show (4 * d : ℝ) / m < r
  have hA0 : 0 < (4 * d : ℝ) / m := by positivity
  rw [← pow_lt_pow_iff_left₀ hA0.le hr0.le (by omega : 2 * d ≠ 0), hr2, div_pow,
    div_lt_iff₀ (by positivity)]
  have hsq : (4 * (d:ℝ)) ^ (2 * d) * (2 * ((k:ℝ) + 1) ^ 2) * 2 ≤ ((m:ℝ) ^ d) ^ 2 := by
    have : ((2 * (4 * d : ℝ) ^ d * (k + 1))) ^ 2 ≤ ((m:ℝ) ^ d) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmdR.le 2
    calc (4 * (d:ℝ)) ^ (2 * d) * (2 * ((k:ℝ) + 1) ^ 2) * 2
        = ((2 * (4 * d : ℝ) ^ d * (k + 1))) ^ 2 := by ring
      _ ≤ _ := this
  rw [← pow_mul, mul_comm d 2] at hsq
  rw [inv_mul_eq_div, lt_div_iff₀ hL0]
  have : (4 * (d:ℝ)) ^ (2 * d) * L ≤ (4 * (d:ℝ)) ^ (2 * d) * (2 * ((k:ℝ) + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left hLb (by positivity)
  have hpos : 0 < (4 * (d:ℝ)) ^ (2 * d) * (2 * ((k:ℝ) + 1) ^ 2) := by positivity
  nlinarith

lemma T_succ (k : ℕ) : T (k + 1) = T k * 2 ^ (2 * k + 1) := by
  unfold T; rw [← pow_add]; congr 1; ring

lemma T_mono {k : ℕ} : T k < T (k + 1) := by
  rw [T_succ]
  have : 0 < T k := by unfold T; positivity
  have : 2 ≤ 2 ^ (2 * k + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith

lemma T_strictMono : StrictMono T := strictMono_nat_of_lt_succ fun _ => T_mono

lemma eventually_scale {d : ℕ} (hd : 0 < d) {σ2 : ℝ} (hσ : 0 < σ2) :
    ∀ᶠ k in Filter.atTop, 16 * ((T k : ℝ) * 2 ^ k) * (mm d k : ℝ) ^ 2 ≤
      ((T (k + 1) - T k : ℕ) : ℝ) * σ2 / 2 := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two : (1:ℝ) < 2)
  have hε : (0:ℝ) < σ2 / (256 * (cc d : ℝ) ^ 2 + 1) := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds hε), Filter.eventually_ge_atTop 1] with k hk hk1
  have hk1R : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hmle : (mm d k : ℝ) ≤ cc d * ((k:ℝ) + 1) := by exact_mod_cast mm_le hd k
  have hcast : ((T (k + 1) - T k : ℕ) : ℝ) = (T k : ℝ) * (2 ^ (2 * k + 1) - 1) := by
    rw [Nat.cast_sub T_mono.le, T_succ]; push_cast; ring
  rw [hcast]
  have hTk : (0:ℝ) < T k := by unfold T; positivity
  have h2k : (0:ℝ) < 2 ^ k := by positivity
  rw [div_lt_iff₀ (by positivity)] at hk
  have hm2 : (mm d k : ℝ) ^ 2 ≤ (cc d : ℝ) ^ 2 * 4 * (k:ℝ) ^ 2 := by
    have : (mm d k : ℝ) ^ 2 ≤ (cc d * ((k:ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hmle 2
    have hk4 : ((k:ℝ) + 1) ^ 2 ≤ 4 * (k:ℝ) ^ 2 := by nlinarith
    calc (mm d k : ℝ) ^ 2 ≤ (cc d * ((k:ℝ) + 1)) ^ 2 := this
      _ = (cc d : ℝ) ^ 2 * ((k:ℝ) + 1) ^ 2 := by ring
      _ ≤ (cc d : ℝ) ^ 2 * (4 * (k:ℝ) ^ 2) := mul_le_mul_of_nonneg_left hk4 (by positivity)
      _ = _ := by ring
  have e1 : (2:ℝ) ^ (2 * k + 1) = 2 * 2 ^ k * 2 ^ k := by rw [pow_succ, pow_mul']; ring
  rw [e1]
  -- need 16 * 2^k * m^2 ≤ (2 * 2^k * 2^k - 1) * σ2 / 2
  have hcc : (0:ℝ) ≤ cc d := Nat.cast_nonneg _
  have key : 16 * (mm d k : ℝ) ^ 2 * 2 ≤ σ2 * 2 ^ k / 2 := by
    have : 256 * (cc d : ℝ) ^ 2 * (k:ℝ) ^ 2 ≤ σ2 * 2 ^ k := by
      have := mul_le_mul_of_nonneg_left hk.le (by positivity : (0:ℝ) ≤ 256 * (cc d : ℝ) ^ 2)
      have hq : 256 * (cc d : ℝ) ^ 2 * (σ2 / (256 * (cc d : ℝ) ^ 2 + 1)) ≤ σ2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      have h2k' : (0:ℝ) ≤ 2 ^ k := h2k.le
      calc 256 * (cc d : ℝ) ^ 2 * (k:ℝ) ^ 2
          ≤ 256 * (cc d : ℝ) ^ 2 * (σ2 / (256 * (cc d : ℝ) ^ 2 + 1) * 2 ^ k) := this
        _ = (256 * (cc d : ℝ) ^ 2 * (σ2 / (256 * (cc d : ℝ) ^ 2 + 1))) * 2 ^ k := by ring
        _ ≤ σ2 * 2 ^ k := mul_le_mul_of_nonneg_right hq h2k'
    nlinarith
  have h1 : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have : 16 * ((T k : ℝ) * 2 ^ k) * (mm d k : ℝ) ^ 2 =
      (T k : ℝ) * 2 ^ k * (16 * (mm d k : ℝ) ^ 2) := by ring
  rw [this]
  have : (T k : ℝ) * (2 * 2 ^ k * 2 ^ k - 1) * σ2 / 2 ≥ (T k : ℝ) * 2 ^ k * (σ2 * 2 ^ k / 2 / 2)
    := by
    have : (2 * 2 ^ k * 2 ^ k - 1 : ℝ) ≥ 2 ^ k * 2 ^ k := by nlinarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ T k * σ2 / 2)
    nlinarith
  have : (T k : ℝ) * 2 ^ k * (16 * (mm d k : ℝ) ^ 2) ≤ (T k : ℝ) * 2 ^ k * (σ2 * 2 ^ k / 2 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

lemma tsum_infinite {f : ℕ → ENNReal} {C : ℝ} (hC : 0 < C)
    (h : ∀ k : ℕ, ENNReal.ofReal (C / ((k:ℝ) + 1)) ≤ f k) : ∑' k, f k = ⊤ := by
  by_contra hne
  have hs := ENNReal.summable_toReal hne
  have hs2 : Summable fun k : ℕ => C / ((k:ℝ) + 1) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
    have hfk : f k ≠ ⊤ := fun h' => hne (ENNReal.tsum_eq_top_of_eq_top ⟨k, h'⟩)
    exact (ENNReal.ofReal_le_iff_le_toReal hfk).mp (h k)
  have hs3 : Summable fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) := by
    have := hs2.div_const C
    refine this.congr fun k => ?_
    push_cast; field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hs3)

end params

section prob
variable {d : ℕ} {Ω : Type*}

def emb (w : Bool) : ℕ ↪ Bool × ℕ := ⟨fun j => (w, j), fun a b h => by simpa using h⟩

def blk (w : Bool) (k : ℕ) : Finset (Bool × ℕ) := (Finset.Ico (T k) (T (k + 1))).map (emb w)

def Ub (X : Bool × ℕ → Ω → Fin d → ℤ) (w : Bool) (k : ℕ) (ω : Ω) : Fin d → ℤ :=
  ∑ t ∈ blk w k, X t ω

lemma position_succ (X : Bool × ℕ → Ω → Fin d → ℤ) (w : Bool) (k : ℕ) (ω : Ω) :
    position X w ω (T (k + 1)) = position X w ω (T k) + Ub X w k ω := by
  unfold position Ub blk
  rw [Finset.sum_map]
  exact (Finset.sum_range_add_sum_Ico _ T_mono.le).symm

lemma position_eq (X : Bool × ℕ → Ω → Fin d → ℤ) (w : Bool) (n : ℕ) (ω : Ω) :
    position X w ω n = ∑ t ∈ (Finset.range n).map (emb w), X t ω := by
  unfold position; rw [Finset.sum_map]; rfl

def Sk (k : ℕ) : Set (Bool × ℕ) := ↑(blk false k) ∪ ↑(blk true k)

lemma mem_Sk {k : ℕ} {t : Bool × ℕ} (h : t ∈ Sk k) : T k ≤ t.2 ∧ t.2 < T (k + 1) := by
  rcases h with h | h <;>
  · simp only [blk, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_Ico, emb] at h
    obtain ⟨j, hj, rfl⟩ := h
    exact hj

lemma blk_sub_Sk (w : Bool) (k : ℕ) : (↑(blk w k) : Set (Bool × ℕ)) ⊆ Sk k := by
  cases w
  · exact Set.subset_union_left
  · exact Set.subset_union_right

lemma Sk_disj {k j : ℕ} (h : k ≠ j) : Disjoint (Sk k) (Sk j) := by
  rw [Set.disjoint_left]
  intro t h1 h2
  have a := mem_Sk h1; have b := mem_Sk h2
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := T_strictMono.monotone (show k + 1 ≤ j by omega); omega
  · have := T_strictMono.monotone (show j + 1 ≤ k by omega); omega

lemma blk_disj (k : ℕ) : Disjoint (↑(blk false k) : Set (Bool × ℕ)) ↑(blk true k) := by
  rw [Set.disjoint_left]
  intro t h1 h2
  simp only [blk, Finset.coe_map, Set.mem_image, Finset.mem_coe, emb] at h1 h2
  obtain ⟨_, _, rfl⟩ := h1
  obtain ⟨_, _, h⟩ := h2
  exact absurd (congrArg Prod.fst h) (by simp [emb])

abbrev Msig (X : Bool × ℕ → Ω → Fin d → ℤ) (S : Set (Bool × ℕ)) : MeasurableSpace Ω :=
  ⨆ t ∈ S, MeasurableSpace.comap (X t) inferInstance

lemma Msig_le [MeasurableSpace Ω] {X : Bool × ℕ → Ω → Fin d → ℤ} (hm : ∀ t, Measurable (X t)) (S : Set (Bool × ℕ)) :
    Msig X S ≤ ‹MeasurableSpace Ω› := iSup₂_le fun t _ => (hm t).comap_le

lemma Msig_mono (X : Bool × ℕ → Ω → Fin d → ℤ) {S S' : Set (Bool × ℕ)} (h : S ⊆ S') :
    Msig X S ≤ Msig X S' := biSup_mono fun _ ht => h ht

lemma meas_sum_sig (X : Bool × ℕ → Ω → Fin d → ℤ) {S : Set (Bool × ℕ)} (F : Finset (Bool × ℕ))
    (hF : ↑F ⊆ S) : Measurable[Msig X S] (fun ω => ∑ t ∈ F, X t ω) := by
  apply Finset.measurable_sum
  intro t ht
  exact (comap_measurable (X t)).mono
    (le_iSup₂ (f := fun t (_ : t ∈ S) => MeasurableSpace.comap (X t) inferInstance) t (hF ht))
    le_rfl

lemma measSet_sig (X : Bool × ℕ → Ω → Fin d → ℤ) {S : Set (Bool × ℕ)} (F1 F2 : Finset (Bool × ℕ))
    (h1 : ↑F1 ⊆ S) (h2 : ↑F2 ⊆ S) (P : (Fin d → ℤ) → (Fin d → ℤ) → Prop) :
    MeasurableSet[Msig X S] {ω | P (∑ t ∈ F1, X t ω) (∑ t ∈ F2, X t ω)} := by
  have hpair : Measurable[Msig X S] (fun ω => (∑ t ∈ F1, X t ω, ∑ t ∈ F2, X t ω)) :=
    (meas_sum_sig X F1 h1).prodMk (meas_sum_sig X F2 h2)
  exact hpair (Set.to_countable {p : (Fin d → ℤ) × (Fin d → ℤ) | P p.1 p.2}).measurableSet

lemma indep_sig [MeasurableSpace Ω] {μ : Measure Ω} {X : Bool × ℕ → Ω → Fin d → ℤ} (hm : ∀ t, Measurable (X t))
    (hind : iIndepFun X μ) {S S' : Set (Bool × ℕ)} (h : Disjoint S S') :
    Indep (Msig X S) (Msig X S') μ := by
  have hi := (iIndepFun_iff_iIndep _ _ _).mp hind
  exact indep_iSup_of_disjoint (fun t => (hm t).comap_le) hi h

lemma iIndepSet_blocks [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Bool × ℕ → Ω → Fin d → ℤ} (hm : ∀ t, Measurable (X t))
    (hind : iIndepFun X μ) (E : ℕ → Set Ω) (hE : ∀ k, MeasurableSet[Msig X (Sk k)] (E k)) :
    iIndepSet E μ := by
  have hE' : ∀ k, MeasurableSet (E k) := fun k => Msig_le hm _ _ (hE k)
  rw [iIndepSet_iff_meas_biInter hE']
  intro F
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.prod_insert ha, ← ih, Finset.set_biInter_insert]
    have hdisj : Disjoint (Sk a) (⋃ j ∈ F, Sk j) := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact Sk_disj (fun h => ha (h ▸ hj))
    have hI := indep_sig hm hind hdisj
    rw [Indep_iff] at hI
    apply hI _ _ (hE a)
    refine Finset.measurableSet_biInter F fun j hj => ?_
    exact Msig_mono X (Set.subset_biUnion_of_mem (u := Sk) hj) _ (hE j)

lemma map_sum_eq [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Bool × ℕ → Ω → Fin d → ℤ} (hm : ∀ t, Measurable (X t))
    (hind : iIndepFun X μ) {ν : Measure (Fin d → ℤ)} (hX : ∀ t, HasLaw (X t) ν μ) (n : ℕ) :
    ∀ F F' : Finset (Bool × ℕ), F.card = n → F'.card = n →
      μ.map (fun ω => ∑ t ∈ F, X t ω) = μ.map (fun ω => ∑ t ∈ F', X t ω) := by
  classical
  induction n with
  | zero =>
    intro F F' h h'
    rw [Finset.card_eq_zero.mp h, Finset.card_eq_zero.mp h']
  | succ n ih =>
    intro F F' h h'
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < F'.card)
    have split : ∀ (G : Finset (Bool × ℕ)) (b : Bool × ℕ), b ∈ G →
        μ.map (fun ω => ∑ t ∈ G, X t ω) =
          (μ.map (fun ω => ∑ t ∈ G.erase b, X t ω)) ∗ ν := by
      intro G b hb
      have e : (fun ω => ∑ t ∈ G, X t ω) = (fun ω => ∑ t ∈ G.erase b, X t ω) + X b := by
        funext ω; simp only [Pi.add_apply]; rw [Finset.sum_erase_add _ _ hb]
      have hI : IndepFun (fun ω => ∑ t ∈ G.erase b, X t ω) (X b) μ := by
        have := hind.indepFun_finsetSum_of_notMem hm (Finset.notMem_erase b G)
        convert this using 1
        funext ω; simp [Finset.sum_apply]
      rw [e, hI.map_add_eq_map_conv_map (Finset.measurable_sum _ fun t _ => hm t) (hm b),
        (hX b).map_eq]
    rw [split F a ha, split F' a' ha',
      ih _ _ (by rw [Finset.card_erase_of_mem ha]; omega)
        (by rw [Finset.card_erase_of_mem ha']; omega)]

lemma lb_cells [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → Fin d → ℤ} (hU : Measurable U) (hV : Measurable V)
    (hI : ∀ A B : Set (Fin d → ℤ), μ (U ⁻¹' A ∩ V ⁻¹' B) = μ (U ⁻¹' A) * μ (V ⁻¹' B))
    (hlaw : μ.map U = μ.map V) (Q : (Fin d → ℤ) → Prop) (m : ℕ) {c0 : ℝ} (hc0' : 0 ≤ c0)
    (hc0 : c0 ≤ μ.real {ω | Q (U ω)}) :
    c0 ^ 2 / ((2 * m + 1) ^ d : ℕ) ≤
      μ.real {ω | Q (U ω) ∧ Q (V ω) ∧ cell m (U ω) = cell m (V ω)} := by
  classical
  set cells := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) m)
  have hall : ∀ u, cell m u ∈ cells := cell_mem m
  let A : (Fin d → ℤ) → Set Ω := fun c => U ⁻¹' {u | Q u ∧ cell m u = c}
  let B : (Fin d → ℤ) → Set Ω := fun c => V ⁻¹' {u | Q u ∧ cell m u = c}
  have hmeasS : ∀ s : Set (Fin d → ℤ), MeasurableSet s := fun s => (Set.to_countable s).measurableSet
  have hAB : ∀ c, μ.real (B c) = μ.real (A c) := by
    intro c
    simp only [measureReal_def, A, B]
    rw [← Measure.map_apply hV (hmeasS _), ← hlaw, Measure.map_apply hU (hmeasS _)]
  have hAm : ∀ c, MeasurableSet (A c) := fun c => hU (hmeasS _)
  have hBm : ∀ c, MeasurableSet (B c) := fun c => hV (hmeasS _)
  have hprod : ∀ c, μ.real (A c ∩ B c) = μ.real (A c) * μ.real (B c) := by
    intro c
    simp only [measureReal_def]
    rw [show A c ∩ B c = U ⁻¹' {u | Q u ∧ cell m u = c} ∩ V ⁻¹' {u | Q u ∧ cell m u = c} from rfl,
      hI, ENNReal.toReal_mul]
  have hset1 : {ω | Q (U ω) ∧ Q (V ω) ∧ cell m (U ω) = cell m (V ω)} =
      ⋃ c ∈ cells, (A c ∩ B c) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, A, B,
      exists_prop]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨cell m (U ω), hall _, ⟨h1, rfl⟩, ⟨h2, h3.symm⟩⟩
    · rintro ⟨c, _, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨h1, h3, h2.trans h4.symm⟩
  have hset2 : {ω | Q (U ω)} = ⋃ c ∈ cells, A c := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, A, exists_prop]
    constructor
    · intro h; exact ⟨cell m (U ω), hall _, h, rfl⟩
    · rintro ⟨c, _, h, _⟩; exact h
  have hdisjA : Set.PairwiseDisjoint (↑cells) A := by
    intro c _ c' _ hcc
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hcc (h1.2.symm.trans h2.2)
  have hdisjAB : Set.PairwiseDisjoint (↑cells) (fun c => A c ∩ B c) := by
    intro c hc c' hc' hcc
    exact (hdisjA hc hc' hcc).mono Set.inter_subset_left Set.inter_subset_left
  have hsum1 : μ.real {ω | Q (U ω) ∧ Q (V ω) ∧ cell m (U ω) = cell m (V ω)} =
      ∑ c ∈ cells, μ.real (A c) ^ 2 := by
    rw [hset1, measureReal_biUnion_finset hdisjAB (fun c _ => (hAm c).inter (hBm c))
      (fun c _ => measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hprod, hAB, sq]
  have hsum2 : μ.real {ω | Q (U ω)} = ∑ c ∈ cells, μ.real (A c) := by
    rw [hset2, measureReal_biUnion_finset hdisjA (fun c _ => hAm c)
      (fun c _ => measure_ne_top _ _)]
  have hcs := sq_sum_le_card_mul_sum_sq (s := cells) (f := fun c => μ.real (A c))
  rw [← hsum2, card_cells] at hcs
  rw [hsum1, div_le_iff₀ (by positivity)]
  have : c0 ^ 2 ≤ (μ.real {ω | Q (U ω)}) ^ 2 := pow_le_pow_left₀ hc0' hc0 2
  push_cast at hcs ⊢
  linarith

end prob

theorem main_meas (d : ℕ) (hd : 0 < d) (ν : Measure (Fin d → ℤ)) [IsProbabilityMeasure ν]
    (hs : ∃ s : Finset (Fin d → ℤ), ν (s : Set (Fin d → ℤ))ᶜ = 0)
    (hc : ∀ i : Fin d, ∫ z, (z i : ℝ) ∂ν = 0) (hnz : 0 < ν {z | z ≠ 0})
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Bool × ℕ → Ω → Fin d → ℤ) (hX : ∀ t, HasLaw (X t) ν μ) (hm : ∀ t, Measurable (X t))
    (hind : iIndepFun X μ) :
    ∀ᵐ ω ∂μ, ∀ M : ℕ, ∃ N : ℕ, M < N ∧ ∃ n : ℕ, 0 < n ∧ n ≤ N ∧
        position X false ω n ≠ 0 ∧ position X true ω n ≠ 0 ∧
        acuteAngle (position X false ω n) (position X true ω n) < angleRate d N := by
  classical
  obtain ⟨s, hs⟩ := hs
  have hmeasS : ∀ s : Set (Fin d → ℤ), MeasurableSet s := fun s => (Set.to_countable s).measurableSet
  set B : ℝ := 1 + ∑ z ∈ s, ∑ i, |(z i : ℝ)| with hBdef
  have hB0 : 0 < B := by
    have : 0 ≤ ∑ z ∈ s, ∑ i, |(z i : ℝ)| := by positivity
    linarith
  have hzs : ∀ z ∈ s, ∀ i, |(z i : ℝ)| ≤ B := by
    intro z hz i
    have h1 : |(z i : ℝ)| ≤ ∑ i, |(z i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(z i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ i, |(z i : ℝ)| ≤ ∑ z ∈ s, ∑ i, |(z i : ℝ)| :=
      Finset.single_le_sum (f := fun z : Fin d → ℤ => ∑ i, |(z i : ℝ)|)
        (fun _ _ => by positivity) hz
    linarith
  have hνs : ∀ᵐ z ∂ν, z ∈ s := by
    rw [ae_iff]; exact hs
  have hXs : ∀ t, ∀ᵐ ω ∂μ, X t ω ∈ s := by
    intro t
    rw [ae_iff]
    have : {ω | ¬ X t ω ∈ s} = X t ⁻¹' (↑s)ᶜ := by ext; simp
    rw [this, ← Measure.map_apply (hm t) (hmeasS _), (hX t).map_eq, hs]
  -- coordinate functions
  let f : Fin d → Bool × ℕ → Ω → ℝ := fun i t ω => ((X t ω i : ℤ) : ℝ)
  have hfm : ∀ i t, Measurable (f i t) := fun i t =>
    (measurable_of_countable (fun z : Fin d → ℤ => ((z i : ℤ) : ℝ))).comp (hm t)
  have hfind : ∀ i, iIndepFun (f i) μ := fun i =>
    hind.comp (fun _ z => ((z i : ℤ) : ℝ)) (fun _ => measurable_of_countable _)
  have hfB : ∀ i t, ∀ᵐ ω ∂μ, |f i t ω| ≤ B := by
    intro i t
    filter_upwards [hXs t] with ω h
    exact hzs _ h i
  have hlawint : ∀ (g : (Fin d → ℤ) → ℝ) t, ∫ ω, g (X t ω) ∂μ = ∫ z, g z ∂ν := by
    intro g t
    exact (hX t).integral_comp (measurable_of_countable g).aestronglyMeasurable
  have hf0 : ∀ i t, ∫ ω, f i t ω ∂μ = 0 := by
    intro i t; rw [hlawint (fun z => ((z i : ℤ) : ℝ)) t, hc i]
  set σ : Fin d → ℝ := fun i => ∫ z, ((z i : ℤ) : ℝ) ^ 2 ∂ν with hσdef
  have hf2 : ∀ i t, ∫ ω, f i t ω ^ 2 ∂μ = σ i := by
    intro i t; exact hlawint (fun z => ((z i : ℤ) : ℝ) ^ 2) t
  have hσ0 : ∀ i, 0 ≤ σ i := fun i => integral_nonneg fun _ => by positivity
  -- a coordinate with positive variance
  obtain ⟨i0, hi0⟩ : ∃ i0, 0 < σ i0 := by
    have hU : {z : Fin d → ℤ | z ≠ 0} = ⋃ i, {z | z i ≠ 0} := by
      ext z; simp [funext_iff]
    rw [hU] at hnz
    obtain ⟨i, hi⟩ := exists_measure_pos_of_not_measure_iUnion_null hnz.ne'
    refine ⟨i, lt_of_le_of_ne (hσ0 i) fun h => ?_⟩
    have hint : Integrable (fun z : Fin d → ℤ => ((z i : ℤ) : ℝ) ^ 2) ν := by
      refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (B ^ 2) ?_
      filter_upwards [hνs] with z hz
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hzs z hz i) 2
    have := (integral_eq_zero_iff_of_nonneg (fun z => by positivity) hint).mp h.symm
    have h0 : ν {z | z i ≠ 0} = 0 := by
      have h' : ∀ᵐ z ∂ν, z i = 0 := by
        filter_upwards [this] with z hz
        simpa using hz
      rw [ae_iff] at h'; simpa using h'
    exact hi.ne' h0

  -- block quantities
  set σ0 := σ i0 with hσ0def
  let nb : ℕ → ℕ := fun k => T (k + 1) - T k
  have hcard : ∀ w k, (blk w k).card = nb k := by
    intro w k; simp [blk, nb]
  have hsumcoord : ∀ (F : Finset (Bool × ℕ)) i ω,
      (∑ t ∈ F, f i t) ω = (((∑ t ∈ F, X t ω) i : ℤ) : ℝ) := by
    intro F i ω; simp [Finset.sum_apply, f]
  have hmom := fun i F => moments (f i) (hfm i) (hfind i) hB0.le (hfB i) (hf0 i) (hf2 i) F
  have hUbm : ∀ w k, Measurable (Ub X w k) := fun w k =>
    Finset.measurable_sum _ (fun t _ => hm t)
  let Q : ℕ → (Fin d → ℤ) → Prop := fun k u => (nb k : ℝ) * σ0 / 2 ≤ ((u i0 : ℤ) : ℝ) ^ 2
  set c0 : ℝ := σ0 ^ 2 / (48 * B ^ 4) with hc0def
  have hc0 : 0 < c0 := by positivity
  have hPZ : ∀ k, c0 ≤ μ.real {ω | Q k (Ub X false k ω)} := by
    intro k
    obtain ⟨hb, _, h2, h4⟩ := hmom i0 (blk false k)
    rw [hcard] at hb h2 h4
    have hZ : ∀ ω, (∑ t ∈ blk false k, f i0 t) ω = ((Ub X false k ω i0 : ℤ) : ℝ) :=
      fun ω => hsumcoord _ _ _
    simp only [hZ] at hb h2 h4
    have hn : (0:ℝ) < nb k := by
      have := T_mono (k := k)
      have : 0 < nb k := by simp only [nb]; omega
      exact_mod_cast this
    exact pz (Z := fun ω => ((Ub X false k ω i0 : ℤ) : ℝ))
      ((measurable_of_countable (fun u : Fin d → ℤ => ((u i0 : ℤ) : ℝ))).comp (hUbm false k))
      hb h2 h4 hn hi0 hB0
  let G : ℕ → Set Ω := fun k => {ω | Q k (Ub X false k ω) ∧ Q k (Ub X true k ω) ∧
    cell (mm d k) (Ub X false k ω) = cell (mm d k) (Ub X true k ω)}
  have hGsig : ∀ k, MeasurableSet[Msig X (Sk k)] (G k) := fun k =>
    measSet_sig X (blk false k) (blk true k) (blk_sub_Sk false k) (blk_sub_Sk true k)
      (fun u v => Q k u ∧ Q k v ∧ cell (mm d k) u = cell (mm d k) v)
  have hGm : ∀ k, MeasurableSet (G k) := fun k => Msig_le hm _ _ (hGsig k)
  have hGlb : ∀ k, c0 ^ 2 / ((2 * mm d k + 1) ^ d : ℕ) ≤ μ.real (G k) := by
    intro k
    have hI : ∀ A B' : Set (Fin d → ℤ), μ (Ub X false k ⁻¹' A ∩ Ub X true k ⁻¹' B') =
        μ (Ub X false k ⁻¹' A) * μ (Ub X true k ⁻¹' B') := by
      intro A B'
      have hind2 := indep_sig hm hind (blk_disj k)
      rw [Indep_iff] at hind2
      exact hind2 _ _ (meas_sum_sig X (blk false k) subset_rfl (hmeasS A))
        (meas_sum_sig X (blk true k) subset_rfl (hmeasS B'))
    have hlaw : μ.map (Ub X false k) = μ.map (Ub X true k) :=
      map_sum_eq hm hind hX _ _ _ (hcard false k) (hcard true k)
    exact lb_cells (hUbm false k) (hUbm true k) hI hlaw (Q k) (mm d k) hc0.le (hPZ k)
  have hK : ∀ k, (2 * mm d k + 1) ^ d ≤ 3 ^ d * cc d * (k + 1) := by
    intro k
    have h1 := mm_ge hd k
    have h2 := mm_pow_le hd k
    calc (2 * mm d k + 1) ^ d ≤ (3 * mm d k) ^ d := Nat.pow_le_pow_left (by omega) d
      _ = 3 ^ d * mm d k ^ d := mul_pow _ _ _
      _ ≤ 3 ^ d * (cc d * (k + 1)) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  have hccpos : (0:ℝ) < cc d := by
    have : 0 < cc d := by unfold cc; positivity
    exact_mod_cast this
  set C : ℝ := c0 ^ 2 / (3 ^ d * cc d) with hCdef
  have hC : 0 < C := by positivity
  have hGlb2 : ∀ k : ℕ, ENNReal.ofReal (C / ((k:ℝ) + 1)) ≤ μ (G k) := by
    intro k
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (hGlb k)
    have hKR : (((2 * mm d k + 1) ^ d : ℕ) : ℝ) ≤ (3 ^ d * cc d * ((k:ℝ) + 1)) := by
      exact_mod_cast hK k
    rw [hCdef, div_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) hKR
  have hlimG : μ (Filter.limsup G Filter.atTop) = 1 :=
    measure_limsup_eq_one hGm (iIndepSet_blocks hm hind G hGsig) (tsum_infinite hC hGlb2)

  -- bad events
  let Badw : Bool → ℕ → Set Ω := fun w k =>
    {ω | (T k : ℝ) * 2 ^ k ≤ ‖toE (position X w ω (T k))‖ ^ 2}
  have hBadw : ∀ w k, μ.real (Badw w k) ≤ (∑ i, σ i) * (1 / 2) ^ k := by
    intro w k
    set F := (Finset.range (T k)).map (emb w) with hF
    have hFc : F.card = T k := by simp [hF]
    let g : Ω → ℝ := fun ω => ∑ i, ((position X w ω (T k) i : ℤ) : ℝ) ^ 2
    have hpc : ∀ i ω, ((position X w ω (T k) i : ℤ) : ℝ) = (∑ t ∈ F, f i t) ω := by
      intro i ω; rw [position_eq, hsumcoord]
    have hg : ∀ ω, ‖toE (position X w ω (T k))‖ ^ 2 = g ω := by
      intro ω; rw [EuclideanSpace.real_norm_sq_eq]; rfl
    have hgi : ∀ i, Integrable (fun ω => ((position X w ω (T k) i : ℤ) : ℝ) ^ 2) μ := by
      intro i
      simp only [hpc]
      obtain ⟨hb, _, _, _⟩ := hmom i F
      have hmeas : Measurable (∑ t ∈ F, f i t) := by
        have := Finset.measurable_sum F (fun t _ => hfm i t)
        convert this using 1; ext ω; simp [Finset.sum_apply]
      refine intb (hmeas.pow_const 2) (C := (F.card * B) ^ 2) ?_
      filter_upwards [hb] with ω h
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hint : ∫ ω, g ω ∂μ = T k * ∑ i, σ i := by
      simp only [g]
      rw [integral_finsetSum _ fun i _ => hgi i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hpc]
      rw [(hmom i F).2.2.1, hFc]
    have hgint : Integrable g μ := integrable_finsetSum _ fun i _ => hgi i
    have hmk := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall
      fun ω => (by positivity : (0:ℝ) ≤ g ω)) hgint ((T k : ℝ) * 2 ^ k)
    have hset : Badw w k = {ω | (T k : ℝ) * 2 ^ k ≤ g ω} := by
      ext ω; simp only [Badw, Set.mem_setOf_eq, hg]
    rw [hset]
    rw [hint] at hmk
    have hTk : (0:ℝ) < T k := by
      have : 0 < T k := by unfold T; positivity
      exact_mod_cast this
    have h2k : (0:ℝ) < 2 ^ k := by positivity
    have e : (∑ i, σ i) * (1 / 2) ^ k = (T k * ∑ i, σ i) / ((T k : ℝ) * 2 ^ k) := by
      field_simp
      rw [mul_assoc, ← mul_pow]; norm_num
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  let Bad : ℕ → Set Ω := fun k => Badw false k ∪ Badw true k
  have hBad : ∀ k, μ (Bad k) ≤ ENNReal.ofReal (2 * (∑ i, σ i) * (1 / 2) ^ k) := by
    intro k
    refine (measure_union_le _ _).trans ?_
    rw [← ofReal_measureReal (measure_ne_top μ (Badw false k)),
      ← ofReal_measureReal (measure_ne_top μ (Badw true k)),
      ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have := hBadw false k; have := hBadw true k
    linarith
  have hsumBad : ∑' k, μ (Bad k) ≠ ⊤ := by
    have hsg : Summable fun k : ℕ => 2 * (∑ i, σ i) * (1 / 2 : ℝ) ^ k :=
      summable_geometric_two.mul_left _
    have hnn : ∀ k : ℕ, 0 ≤ 2 * (∑ i, σ i) * (1 / 2 : ℝ) ^ k := fun k => by
      have : 0 ≤ ∑ i, σ i := Finset.sum_nonneg fun i _ => hσ0 i
      positivity
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hBad)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsg]
    exact ENNReal.ofReal_ne_top
  have hlimBad : μ (Filter.limsup Bad Filter.atTop) = 0 := measure_limsup_atTop_eq_zero hsumBad
  -- conclusion
  have hscale := eventually_scale (d := d) hd hi0
  have hae1 : ∀ᵐ ω ∂μ, ω ∈ Filter.limsup G Filter.atTop := by
    rw [ae_iff]
    have := (prob_compl_eq_zero_iff (MeasurableSet.measurableSet_limsup hGm)).mpr hlimG
    exact this
  have hae2 : ∀ᵐ ω ∂μ, ω ∉ Filter.limsup Bad Filter.atTop :=
    measure_eq_zero_iff_ae_notMem.mp hlimBad
  filter_upwards [hae1, hae2] with ω h1 h2 M
  rw [Filter.mem_limsup_iff_frequently_mem] at h1 h2
  rw [Filter.not_frequently] at h2
  obtain ⟨k, hkG, hkB, hks, hkM⟩ :=
    (h1.and_eventually (h2.and (hscale.and (Filter.eventually_ge_atTop M)))).exists

  have hm4 : 4 * d ≤ mm d k := by have := mm_ge hd k; omega
  set ρ : ℝ := (T k : ℝ) * 2 ^ k with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hnbpos : (0:ℝ) < nb k := by
    have := T_mono (k := k)
    have : 0 < nb k := by simp only [nb]; omega
    exact_mod_cast this
  set R : ℝ := Real.sqrt ((nb k : ℝ) * σ0 / 2) with hRdef
  obtain ⟨hQf, hQt, hcl⟩ := hkG
  have hnotbad : ω ∉ Badw false k ∧ ω ∉ Badw true k := by
    simpa [Bad, not_or] using hkB
  have hα : ∀ w, ω ∉ Badw w k → ‖toE (position X w ω (T k))‖ ≤ Real.sqrt ρ := by
    intro w h
    have : ‖toE (position X w ω (T k))‖ ^ 2 < ρ := lt_of_not_ge h
    rw [← Real.sqrt_sq (norm_nonneg (toE (position X w ω (T k))))]
    exact Real.sqrt_le_sqrt this.le
  have hRU : ∀ u : Fin d → ℤ, Q k u → R ≤ ‖toE u‖ := by
    intro u hu
    calc R ≤ Real.sqrt (((u i0 : ℤ) : ℝ) ^ 2) := Real.sqrt_le_sqrt hu
      _ = |((u i0 : ℤ) : ℝ)| := Real.sqrt_sq_eq_abs _
      _ ≤ _ := abs_coord_le u i0
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hαR : 4 * Real.sqrt ρ * (mm d k : ℝ) ≤ R := by
    have hsq : (4 * Real.sqrt ρ * (mm d k : ℝ)) ^ 2 ≤ (nb k : ℝ) * σ0 / 2 := by
      calc (4 * Real.sqrt ρ * (mm d k : ℝ)) ^ 2 = 16 * ρ * (mm d k : ℝ) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hρ0]; ring
        _ ≤ _ := hks
    rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 4 * Real.sqrt ρ * (mm d k : ℝ))]
    exact Real.sqrt_le_sqrt hsq
  obtain ⟨hne1, hne2, hang⟩ := geom_main hd hm4 _ _ _ _ (hα false hnotbad.1) (hα true hnotbad.2)
    (hRU _ hQf) (hRU _ hQt) hR hαR hcl
  refine ⟨T (k + 1), ?_, T (k + 1), by unfold T; positivity, le_rfl, ?_, ?_, ?_⟩
  · have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ 2 ^ ((k + 1) * (k + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    unfold T; omega
  · rw [position_succ]; exact hne1
  · rw [position_succ]; exact hne2
  · rw [position_succ, position_succ]; exact hang.trans (rate_bound hd k)

end OMA.S_mo_457525.Aux

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_457525.main := by
  intro d hd ν _ hs hc hnz Ω _ μ _ X hX hind
  let X' : Bool × ℕ → Ω → Fin d → ℤ := fun t => (hX t).aemeasurable.mk (X t)
  have hX'm : ∀ t, Measurable (X' t) := fun t => (hX t).aemeasurable.measurable_mk
  have heq : ∀ t, X t =ᵐ[μ] X' t := fun t => (hX t).aemeasurable.ae_eq_mk
  have hX' : ∀ t, HasLaw (X' t) ν μ := fun t => (hX t).congr (heq t).symm
  have hind' : iIndepFun X' μ := (iIndepFun_congr heq).mp hind
  have hmain := OMA.S_mo_457525.Aux.main_meas d hd ν hs hc hnz μ X' hX' hX'm hind'
  have hall : ∀ᵐ ω ∂μ, ∀ t, X t ω = X' t ω := ae_all_iff.mpr heq
  filter_upwards [hmain, hall] with ω h1 h2
  have : ∀ w n, OMA.S_mo_457525.position X w ω n = OMA.S_mo_457525.position X' w ω n := by
    intro w n; simp [OMA.S_mo_457525.position, h2]
  simpa only [this] using h1
