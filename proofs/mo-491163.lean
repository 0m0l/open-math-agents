import OMAStatements.S_mo_491163

-- Credit: @Aryan-Poonacha (#85812).
-- Source: https://mathoverflow.net/questions/491163

/-!
Proof. Let y be the sequence y_n = √2 / 2^n. It is square-summable and all its coordinates are
irrational. For t in [0, 1] let c_n(t) = max(0, min(1, 1 - (n+1) t)) and

  H(t, x)_n = y_n + c_n(t) (x_n - y_n).

- H(0, x) = x, because c_n(0) = 1, and H(1, x) = y, because c_n(1) = 0.
- H(t, x) stays in X: for t = 0 it is x; for t > 0 pick n with (n+1) t ≥ 1, then the coordinate n
  of H(t, x) is y_n, which is irrational.
- H is continuous: H(s, x') - H(t, x) = c(s) (x' - x) + (c(s) - c(t)) (x - y) coordinatewise. The
  first term has norm at most ‖x' - x‖ because 0 ≤ c_n ≤ 1. The square of the norm of the second is
  the sum of (c_n(s) - c_n(t))² (x_n - y_n)², which tends to 0 as s → t by dominated convergence
  for series (each term tends to 0 and is at most (x_n - y_n)²).

So H is a homotopy in X from the identity to the constant map y.
-/

open Filter Topology

abbrev RealSeq₂ := lp (fun _ : ℕ => ℝ) 2

theorem hp2 : 0 < (2 : ENNReal).toReal := by norm_num

/-- The coefficient `max 0 (min 1 (1 - (n + 1) t))`: it is `1` at `t = 0` and `0` once
`(n + 1) t ≥ 1`. -/
noncomputable def cf (n : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (1 - (n + 1) * t))

theorem cf_nonneg (n : ℕ) (t : ℝ) : 0 ≤ cf n t := le_max_left _ _

theorem cf_le_one (n : ℕ) (t : ℝ) : cf n t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cf_zero (n : ℕ) : cf n 0 = 1 := by simp [cf]

theorem cf_eq_zero {n : ℕ} {t : ℝ} (h : 1 ≤ (n + 1) * t) : cf n t = 0 := by
  unfold cf
  rw [max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

theorem cf_continuous (n : ℕ) : Continuous (cf n) := by
  unfold cf
  fun_prop

/-- Coordinatewise multiplication by a sequence bounded by `1`, as a map of `ℓ²`. -/
noncomputable def mulOp (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) (z : RealSeq₂) :
    RealSeq₂ :=
  ⟨fun n => w n * z n, (lp.memℓp z).mono' (fun n => by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw n))⟩

theorem mulOp_apply (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) (z : RealSeq₂) (n : ℕ) :
    mulOp w hw z n = w n * z n := rfl

theorem norm_mulOp_le (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) (z : RealSeq₂) :
    ‖mulOp w hw z‖ ≤ ‖z‖ :=
  lp.norm_mono (by norm_num) (fun n => by
    rw [mulOp_apply, norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw n))

theorem norm_sq_eq (f : RealSeq₂) : ‖f‖ ^ 2 = ∑' n, (f n) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum hp2 f
  simpa [ENNReal.toReal_ofNat, sq_abs] using h

theorem summable_sq (f : RealSeq₂) : Summable (fun n => (f n) ^ 2) := by
  have h := (lp.memℓp f).summable hp2
  simpa [ENNReal.toReal_ofNat, sq_abs] using h

theorem cf_abs (n : ℕ) (t : ℝ) : |cf n t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [cf_nonneg n t], cf_le_one n t⟩

theorem cf_sub_abs (n : ℕ) (s t : ℝ) : |cf n s - cf n t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [cf_nonneg n s, cf_le_one n t], by linarith [cf_nonneg n t, cf_le_one n s]⟩

/-- For fixed `z`, the map `s ↦ (cf · s - cf · t) z` tends to `0` in `ℓ²` as `s → t`. -/
theorem tendsto_diff (t : ℝ) (z : RealSeq₂) :
    Tendsto (fun s => ‖mulOp (fun n => cf n s - cf n t) (fun n => cf_sub_abs n s t) z‖)
      (𝓝 t) (𝓝 0) := by
  have h : Tendsto (fun s => ∑' n, ((cf n s - cf n t) * z n) ^ 2) (𝓝 t) (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun n => (z n) ^ 2) (summable_sq z)
      (fun n => ?_) (Eventually.of_forall fun s n => ?_)
    · have hc : Continuous fun s => ((cf n s - cf n t) * z n) ^ 2 := by
        have := cf_continuous n
        fun_prop
      exact hc.tendsto' t 0 (by simp)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      have h1 : (cf n s - cf n t) ^ 2 ≤ 1 := by
        have := cf_sub_abs n s t
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) this
      exact mul_le_of_le_one_left (sq_nonneg _) h1
  rw [tsum_zero] at h
  refine (show Tendsto (fun s => Real.sqrt (∑' n, ((cf n s - cf n t) * z n) ^ 2))
      (𝓝 t) (𝓝 0) by simpa using h.sqrt).congr fun s => ?_
  rw [← Real.sqrt_sq (norm_nonneg (mulOp (fun n => cf n s - cf n t)
    (fun n => cf_sub_abs n s t) z)), norm_sq_eq]
  rfl

theorem y_mem : Memℓp (fun n : ℕ => Real.sqrt 2 / ((2 ^ n : ℕ) : ℝ)) 2 := by
  -- Absolute summability already implies square summability.
  refine Memℓp.of_exponent_ge (q := 1) (memℓp_gen ?_) (by norm_num)
  have hs := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).mul_left (Real.sqrt 2)
  simpa [div_eq_mul_inv, inv_pow] using hs.norm

/-- The base point: the sequence `√2 / 2^n`, all of whose coordinates are irrational. -/
noncomputable def ybase : RealSeq₂ := ⟨_, y_mem⟩

theorem ybase_irr (n : ℕ) : Irrational (ybase n) :=
  irrational_sqrt_two.div_natCast (pow_ne_zero n (by norm_num))

/-- The homotopy: coordinate `n` moves from `x n` to `ybase n` and is frozen at `ybase n` once
`(n + 1) t ≥ 1`. -/
noncomputable def hom (t : ℝ) (x : RealSeq₂) : RealSeq₂ :=
  ybase + mulOp (fun n => cf n t) (fun n => cf_abs n t) (x - ybase)

theorem hom_apply (t : ℝ) (x : RealSeq₂) (n : ℕ) :
    hom t x n = ybase n + cf n t * (x n - ybase n) := by
  simp [hom, mulOp_apply]

theorem hom_zero (x : RealSeq₂) : hom 0 x = x := by
  ext n
  rw [hom_apply, cf_zero]
  ring

theorem hom_one (x : RealSeq₂) : hom 1 x = ybase := by
  ext n
  rw [hom_apply, cf_eq_zero (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)]
  ring

theorem hom_mem {t : ℝ} (ht : 0 ≤ t) {x : RealSeq₂} (hx : ∃ n, Irrational (x n)) :
    ∃ n, Irrational (hom t x n) := by
  rcases ht.eq_or_lt with h0 | hpos
  · rw [← h0, hom_zero]
    exact hx
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / t)
    refine ⟨n, ?_⟩
    have h1 : 1 ≤ ((n : ℝ) + 1) * t := by
      rw [div_lt_iff₀ hpos] at hn
      nlinarith
    rw [hom_apply, cf_eq_zero h1]
    simpa using ybase_irr n

theorem hom_sub (s t : ℝ) (x' x : RealSeq₂) :
    hom s x' - hom t x = mulOp (fun n => cf n s) (fun n => cf_abs n s) (x' - x) +
      mulOp (fun n => cf n s - cf n t) (fun n => cf_sub_abs n s t) (x - ybase) := by
  ext n
  simp only [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, hom_apply, mulOp_apply]
  ring

theorem hom_continuous : Continuous fun q : ℝ × RealSeq₂ => hom q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h1 : Tendsto (fun q : ℝ × RealSeq₂ => ‖q.2 - x‖) (𝓝 (t, x)) (𝓝 0) :=
    ((continuous_snd.sub continuous_const).norm).tendsto' (t, x) 0 (by simp)
  have h2 := (tendsto_diff t (x - ybase)).comp (continuous_fst.tendsto (t, x))
  refine squeeze_zero (fun q => norm_nonneg _) (fun q => ?_) (by simpa using h1.add h2)
  rw [hom_sub]
  exact (norm_add_le _ _).trans (add_le_add (norm_mulOp_le _ _ _) le_rfl)

theorem OMA.solution : type_of% @OMA.S_mo_491163.main := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨ybase, ⟨0, ybase_irr 0⟩⟩, ⟨{
    toFun := fun q => ⟨hom q.1 q.2, hom_mem q.1.2.1 q.2.2⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · exact Continuous.subtype_mk (hom_continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) _
  · intro x
    exact Subtype.ext (hom_zero x.1)
  · intro x
    exact Subtype.ext (hom_one x.1)
