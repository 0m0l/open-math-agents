import OMAStatements.S_mo_342371

open OMA.S_mo_342371 Polynomial MeasureTheory intervalIntegral

namespace OMA.P_mo_342371

private noncomputable def truncPos (d : ℕ) (c x : ℝ) : ℝ :=
  if x ≤ c then 0 else (x - c) ^ d

private noncomputable def truncNeg (d : ℕ) (c x : ℝ) : ℝ :=
  if x ≤ c then (c - x) ^ d else 0

private lemma truncNeg_eq_truncPos (d : ℕ) (hd : 1 ≤ d) (c x : ℝ) :
    truncNeg d c x = truncPos d (-c) (-x) := by
  unfold truncNeg truncPos
  by_cases h : x < c
  · have h1 : x ≤ c := le_of_lt h
    have h2 : ¬ (-x ≤ -c) := by linarith
    simp [h1, h2, sub_eq_add_neg, add_comm]
  · by_cases heq : x = c
    · subst heq
      have h0 : (0 : ℝ) ^ d = 0 := zero_pow (by omega)
      simp [h0]
    · have h1 : ¬ (x ≤ c) := by push Not; exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm heq)
      have h2 : -x ≤ -c := by linarith
      simp [h1, h2]

private lemma hasDerivAt_truncPos (n : ℕ) (c x : ℝ) :
    HasDerivAt (truncPos (n + 2) c) ((n + 2 : ℝ) * truncPos (n + 1) c x) x := by
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · have hev : truncPos (n + 2) c =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hlt] with y hy
      simp [truncPos, le_of_lt hy]
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    simpa [truncPos, le_of_lt hlt] using h0.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto]
    have hval : truncPos (n + 2) x x = 0 := by simp [truncPos]
    have hval' : truncPos (n + 1) x x = 0 := by simp [truncPos]
    rw [hval, hval', mul_zero]
    simp only [smul_eq_mul]
    have hbound : ∀ y : ℝ,
        ‖‖y - x‖⁻¹ * ‖truncPos (n + 2) x y - 0 - (y - x) * 0‖‖ ≤ |y - x| ^ (n + 1) := by
      intro y
      simp only [sub_zero, mul_zero, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      by_cases hy : y ≤ x
      · simp [truncPos, hy]
      · have hpos : 0 < y - x := sub_pos.mpr (lt_of_not_ge hy)
        have hne : y - x ≠ 0 := ne_of_gt hpos
        rw [truncPos, if_neg hy, abs_pow, abs_of_pos hpos,
          pow_succ', ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    refine squeeze_zero_norm hbound ?_
    have hcont : Filter.Tendsto (fun y : ℝ => |y - x| ^ (n + 1)) (nhds x) (nhds (|x - x| ^ (n + 1))) :=
      ((continuous_id.sub continuous_const).abs.pow (n + 1)).continuousAt.tendsto
    simpa [sub_self, zero_pow (Nat.succ_ne_zero n)] using hcont
  · have hev : truncPos (n + 2) c =ᶠ[nhds x] fun y => (y - c) ^ (n + 2) := by
      filter_upwards [eventually_gt_nhds hgt] with y hy
      simp [truncPos, not_le.mpr hy]
    have hpow : HasDerivAt (fun y : ℝ => (y - c) ^ (n + 2))
        ((n + 2 : ℝ) * truncPos (n + 1) c x) x := by
      refine (((hasDerivAt_id x).sub_const c).pow (n + 2)).congr_deriv ?_
      rw [truncPos, if_neg (not_le.mpr hgt)]
      simp only [id_eq]
      push_cast
      ring
    exact hpow.congr_of_eventuallyEq hev

private lemma contDiff_truncPos (n : ℕ) (c : ℝ) :
    ContDiff ℝ (n : WithTop ℕ∞) (truncPos (n + 1) c) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact Continuous.if_le continuous_const ((continuous_id.sub continuous_const).pow 1)
      continuous_id continuous_const (fun x hx => by simp [hx])
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_truncPos n c x).differentiableAt, ?_, ?_⟩
    · intro h
      exfalso
      exact (WithTop.coe_ne_top : ((n : ℕ∞) : WithTop ℕ∞) ≠ ⊤) h
    · have hderiv : deriv (truncPos (n + 2) c) = fun x => (n + 2 : ℝ) * truncPos (n + 1) c x := by
        ext x
        exact (hasDerivAt_truncPos n c x).deriv
      rw [hderiv]
      exact contDiff_const.mul ih

private lemma contDiff_truncNeg (n : ℕ) (c : ℝ) :
    ContDiff ℝ (n : WithTop ℕ∞) (truncNeg (n + 1) c) := by
  have heq : truncNeg (n + 1) c = fun x => truncPos (n + 1) (-c) (-x) := by
    ext x
    exact truncNeg_eq_truncPos (n + 1) (by omega) c x
  rw [heq]
  exact (contDiff_truncPos n (-c)).comp contDiff_neg

private lemma iteratedDeriv_const_sub_pow (r m : ℕ) (c : ℝ) :
    ∀ x : ℝ, iteratedDeriv r (fun y => (c - y) ^ m) x =
      (-1 : ℝ) ^ r * (m.descFactorial r : ℝ) * (c - x) ^ (m - r) := by
  induction r with
  | zero =>
    intro x; simp
  | succ r ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun y => (c - y) ^ m) =
        fun y => (-1 : ℝ) ^ r * (m.descFactorial r : ℝ) * (c - y) ^ (m - r) :=
      funext ih
    rw [hfun]
    have hd : HasDerivAt (fun y : ℝ => (-1 : ℝ) ^ r * (m.descFactorial r : ℝ) * (c - y) ^ (m - r))
        ((-1 : ℝ) ^ r * (m.descFactorial r : ℝ) *
          (((m - r : ℕ) : ℝ) * (c - x) ^ (m - r - 1) * (-1))) x := by
      have h1 : HasDerivAt (fun y : ℝ => c - y) (-1) x :=
        ((hasDerivAt_const x c).sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact (h1.pow (m - r)).const_mul _
    rw [hd.deriv]
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
    ring

private lemma contDiff_poly_eval (p : Polynomial ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ => p.eval x) := by
  have hsum : (fun x : ℝ => p.eval x) = fun x => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i := by
    ext x
    exact Polynomial.eval_eq_sum_range x
  rw [hsum]
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)

private lemma iteratedDeriv_poly_eval_zero (p : Polynomial ℝ) (j : ℕ) :
    iteratedDeriv j (fun x => p.eval x) 0 = (j.factorial : ℝ) * p.coeff j := by
  have hsum : (fun x : ℝ => p.eval x) = fun x => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i := by
    ext x
    exact Polynomial.eval_eq_sum_range x
  rw [hsum]
  have hlin : ∀ (s : Finset ℕ) (g : ℕ → ℝ → ℝ), (∀ i ∈ s, ContDiff ℝ ⊤ (g i)) →
      iteratedDeriv j (fun x => ∑ i ∈ s, g i x) 0 = ∑ i ∈ s, iteratedDeriv j (g i) 0 := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ihs =>
      have h1 : (fun x => ∑ i ∈ insert a s, g i x) =
          (fun x => g a x) + (fun x => ∑ i ∈ s, g i x) := by
        ext x; simp [Finset.sum_insert ha]
      rw [h1, iteratedDeriv_add ((hg a (Finset.mem_insert_self a s)).contDiffAt.of_le le_top)
        ((ContDiff.sum fun i hi => hg i (Finset.mem_insert_of_mem hi)).contDiffAt.of_le le_top),
        Finset.sum_insert ha, ihs (fun i hi => hg i (Finset.mem_insert_of_mem hi))]
  rw [hlin (Finset.range (p.natDegree + 1)) (fun i x => p.coeff i * x ^ i)
    (fun i _ => contDiff_const.mul (contDiff_id.pow i))]
  have hterm : ∀ i ∈ Finset.range (p.natDegree + 1),
      iteratedDeriv j (fun x : ℝ => p.coeff i * x ^ i) 0 =
        if i = j then (j.factorial : ℝ) * p.coeff j else 0 := by
    intro i _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    by_cases hij : i = j
    · subst hij; simp [Nat.descFactorial_self, mul_comm]
    · by_cases hlt : i < j
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, hij]
      · have hpos : 0 < i - j := by omega
        simp [zero_pow (Nat.pos_iff_ne_zero.mp hpos), hij]
  rw [Finset.sum_congr rfl hterm]
  by_cases hj : j ∈ Finset.range (p.natDegree + 1)
  · simp [hj]
  · simp only [Finset.sum_ite_eq', hj, if_false]
    have hlt : p.natDegree < j := by
      simp only [Finset.mem_range, not_lt] at hj
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

private lemma poly_sub_eq_C_mul_sub_pow {k : ℕ} (hk : 2 ≤ k) {a c b : ℝ}
    (ha0 : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb1 : b ≤ 1)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ((k - 2 : ℕ) : WithTop ℕ∞) g (Set.Icc (0 : ℝ) 1))
    {p₁ p₂ : Polynomial ℝ} (hp₁ : p₁.natDegree < k) (hp₂ : p₂.natDegree < k)
    (h1 : ∀ x ∈ Set.Icc a c, g x = p₁.eval x)
    (h2 : ∀ x ∈ Set.Icc c b, g x = p₂.eval x) :
    ∃ α : ℝ, p₂ - p₁ = Polynomial.C α * (Polynomial.X - Polynomial.C c) ^ (k - 1) := by
  have hc_mem : Set.Icc (0 : ℝ) 1 ∈ nhds c := Icc_mem_nhds (by linarith) (by linarith)
  have hcd : ContDiffAt ℝ ((k - 2 : ℕ) : WithTop ℕ∞) g c := hg.contDiffAt hc_mem
  have hderiv_eq : ∀ j : ℕ, j ≤ k - 2 →
      iteratedDeriv j (fun x => p₁.eval x) c = iteratedDeriv j (fun x => p₂.eval x) c := by
    intro j hj
    have hcont : ContinuousAt (iteratedDeriv j g) c := by
      have h1 : ContinuousOn (iteratedDerivWithin j g (Set.Ioo (0 : ℝ) 1)) (Set.Ioo 0 1) :=
        (hg.mono Set.Ioo_subset_Icc_self).continuousOn_iteratedDerivWithin (by exact_mod_cast hj)
          isOpen_Ioo.uniqueDiffOn
      have hc01 : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hca : ContinuousAt (iteratedDerivWithin j g (Set.Ioo (0 : ℝ) 1)) c :=
        h1.continuousAt (Ioo_mem_nhds hc01.1 hc01.2)
      have hev : iteratedDeriv j g =ᶠ[nhds c] iteratedDerivWithin j g (Set.Ioo (0 : ℝ) 1) := by
        filter_upwards [Ioo_mem_nhds hc01.1 hc01.2] with y hy
        exact (iteratedDerivWithin_of_isOpen isOpen_Ioo hy).symm
      exact hca.congr hev.symm
    have hleft : Filter.Tendsto (fun n : ℕ => c - (c - a) / (n + 2 : ℝ)) Filter.atTop (nhds c) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (c - a) / (n + 2 : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub h0
    have hright : Filter.Tendsto (fun n : ℕ => c + (b - c) / (n + 2 : ℝ)) Filter.atTop (nhds c) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (b - c) / (n + 2 : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add h0
    have hl_eq : ∀ n : ℕ,
        iteratedDeriv j g (c - (c - a) / (n + 2 : ℝ)) =
          iteratedDeriv j (fun x => p₁.eval x) (c - (c - a) / (n + 2 : ℝ)) := by
      intro n
      set x := c - (c - a) / (n + 2 : ℝ)
      have hx_in : x ∈ Set.Ioo a c := by
        have hden : (1 : ℝ) < (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hpos : 0 < c - a := sub_pos.mpr hac
        have hlt1 : (c - a) / (n + 2 : ℝ) < c - a := by
          rw [div_lt_iff₀ (by linarith)]
          nlinarith
        have hpos1 : 0 < (c - a) / (n + 2 : ℝ) := div_pos hpos (by linarith)
        exact ⟨by linarith, by linarith⟩
      refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
      filter_upwards [Ioo_mem_nhds hx_in.1 hx_in.2] with y hy
      exact h1 y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hr_eq : ∀ n : ℕ,
        iteratedDeriv j g (c + (b - c) / (n + 2 : ℝ)) =
          iteratedDeriv j (fun x => p₂.eval x) (c + (b - c) / (n + 2 : ℝ)) := by
      intro n
      set x := c + (b - c) / (n + 2 : ℝ)
      have hx_in : x ∈ Set.Ioo c b := by
        have hden : (1 : ℝ) < (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hpos : 0 < b - c := sub_pos.mpr hcb
        have hlt1 : (b - c) / (n + 2 : ℝ) < b - c := by
          rw [div_lt_iff₀ (by linarith)]
          nlinarith
        have hpos1 : 0 < (b - c) / (n + 2 : ℝ) := div_pos hpos (by linarith)
        exact ⟨by linarith, by linarith⟩
      refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
      filter_upwards [Ioo_mem_nhds hx_in.1 hx_in.2] with y hy
      exact h2 y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have ht1 : Filter.Tendsto (fun n : ℕ => iteratedDeriv j g (c - (c - a) / (n + 2 : ℝ)))
        Filter.atTop (nhds (iteratedDeriv j (fun x => p₁.eval x) c)) := by
      simp_rw [hl_eq]
      exact ((contDiff_poly_eval p₁).continuous_iteratedDeriv j le_top).continuousAt.tendsto.comp hleft
    have ht2 : Filter.Tendsto (fun n : ℕ => iteratedDeriv j g (c + (b - c) / (n + 2 : ℝ)))
        Filter.atTop (nhds (iteratedDeriv j (fun x => p₂.eval x) c)) := by
      simp_rw [hr_eq]
      exact ((contDiff_poly_eval p₂).continuous_iteratedDeriv j le_top).continuousAt.tendsto.comp hright
    have hg1 := hcont.tendsto.comp hleft
    have hg2 := hcont.tendsto.comp hright
    exact (tendsto_nhds_unique ht1 hg1).trans (tendsto_nhds_unique hg2 ht2)
  let q : Polynomial ℝ := (p₂ - p₁).comp (Polynomial.X + Polynomial.C c)
  have hq_deg : q.natDegree < k := by
    have hd1 : (p₂ - p₁).natDegree < k :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le p₂ p₁) (max_lt hp₂ hp₁)
    have hd2 : (Polynomial.X + Polynomial.C c : Polynomial ℝ).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_X_add_C c
    have hd3 := Polynomial.natDegree_comp_le (p := p₂ - p₁) (q := Polynomial.X + Polynomial.C c)
    nlinarith
  have hq_coeff : ∀ j : ℕ, j < k - 1 → q.coeff j = 0 := by
    intro j hj
    have hshift : ∀ r : ℕ, ∀ x : ℝ,
        iteratedDeriv r (fun y => q.eval y) x =
          iteratedDeriv r (fun y => (p₂ - p₁).eval y) (x + c) := by
      intro r
      induction r with
      | zero =>
        intro x
        simp [q, Polynomial.eval_comp]
      | succ r ihr =>
        intro x
        rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ihr]
        exact deriv_comp_add_const (iteratedDeriv r (fun y => (p₂ - p₁).eval y)) c x
    have h0 : iteratedDeriv j (fun y => q.eval y) 0 = 0 := by
      rw [hshift j 0, zero_add]
      have hsub : (fun y : ℝ => (p₂ - p₁).eval y) = (fun y => p₂.eval y) - (fun y => p₁.eval y) := by
        ext y; simp
      rw [hsub, iteratedDeriv_sub ((contDiff_poly_eval p₂).contDiffAt.of_le le_top)
        ((contDiff_poly_eval p₁).contDiffAt.of_le le_top),
        hderiv_eq j (by omega), sub_self]
    rw [iteratedDeriv_poly_eval_zero] at h0
    have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    exact (mul_eq_zero.mp h0).resolve_left hfac
  have hq_eq : q = Polynomial.C (q.coeff (k - 1)) * Polynomial.X ^ (k - 1) := by
    ext j
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hjk : j = k - 1
    · subst hjk; simp
    · simp only [hjk, if_false, mul_zero]
      by_cases hlt : j < k - 1
      · exact hq_coeff j hlt
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨q.coeff (k - 1), ?_⟩
  have hcomp := congrArg (fun P => P.comp (Polynomial.X - Polynomial.C c)) hq_eq
  simp only [q, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    sub_add_cancel, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.pow_comp] at hcomp
  exact hcomp

private noncomputable def splineBasis (k : ℕ) {m : ℕ} (t : Fin (m + 1) → ℝ) :
    Fin (k + (m - 1)) → ℝ → ℝ := fun u =>
  if h : u.1 < k then
    fun x => x ^ u.1
  else
    truncPos (k - 1) (t ⟨u.1 - k + 1, by omega⟩)

private lemma splineBasis_isSpline {k m : ℕ} (hk : 2 ≤ k) {t : Fin (m + 1) → ℝ}
    (ht : IsKnotPartition m t) (u : Fin (k + (m - 1))) :
    IsSpline k t (splineBasis k t u) := by
  unfold splineBasis
  split_ifs with h
  · refine ⟨(contDiff_id.pow u.1).contDiffOn.of_le le_top, fun j =>
      ⟨Polynomial.X ^ u.1, ?_, fun x _ => by simp⟩⟩
    rw [Polynomial.natDegree_X_pow]
    exact h
  · set idx : Fin (m + 1) := ⟨u.1 - k + 1, by omega⟩
    have hcd : ContDiff ℝ ((k - 2 : ℕ) : WithTop ℕ∞) (truncPos (k - 1) (t idx)) := by
      have hk1 : k - 2 + 1 = k - 1 := by omega
      rw [← hk1]
      exact contDiff_truncPos (k - 2) (t idx)
    refine ⟨hcd.contDiffOn, fun j => ?_⟩
    by_cases hj : j.succ ≤ idx
    · refine ⟨0, by simp; omega, fun x hx => ?_⟩
      have hle : x ≤ t idx := hx.2.trans (ht.2.1.monotone hj)
      simp [truncPos, hle]
    · have hlt : idx ≤ j.castSucc := by
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc]
        simp only [Fin.le_iff_val_le_val, Fin.val_succ, not_le] at hj
        omega
      refine ⟨(Polynomial.X - Polynomial.C (t idx)) ^ (k - 1), ?_, fun x hx => ?_⟩
      · rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        omega
      · have hge : t idx ≤ x := (ht.2.1.monotone hlt).trans hx.1
        by_cases heq : x = t idx
        · subst heq
          simp [truncPos, zero_pow (by omega : k - 1 ≠ 0)]
        · have hgt : ¬ (x ≤ t idx) := not_le.mpr (lt_of_le_of_ne hge (Ne.symm heq))
          simp [truncPos, hgt]

private lemma splineBasis_continuous {k m : ℕ} (hk : 2 ≤ k) (t : Fin (m + 1) → ℝ)
    (u : Fin (k + (m - 1))) : Continuous (splineBasis k t u) := by
  unfold splineBasis
  split_ifs with h
  · exact continuous_id.pow u.1
  · have hk1 : k - 2 + 1 = k - 1 := by omega
    rw [← hk1]
    exact (contDiff_truncPos (k - 2) _).continuous

private lemma splineBasis_abs_le_one {k m : ℕ} (hk : 2 ≤ k) {t : Fin (m + 1) → ℝ}
    (ht : IsKnotPartition m t) (u : Fin (k + (m - 1))) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |splineBasis k t u x| ≤ 1 := by
  unfold splineBasis
  split_ifs with h
  · rw [abs_pow, abs_of_nonneg hx.1]
    exact pow_le_one₀ hx.1 hx.2
  · unfold truncPos
    split_ifs with hle
    · simp
    · have ht0 : 0 ≤ t ⟨u.1 - k + 1, by omega⟩ := by
        rw [← ht.2.2.1]
        exact ht.2.1.monotone (Fin.zero_le _)
      have hsub0 : 0 ≤ x - t ⟨u.1 - k + 1, by omega⟩ := sub_nonneg.mpr (le_of_not_ge hle)
      have hsub1 : x - t ⟨u.1 - k + 1, by omega⟩ ≤ 1 := by linarith [hx.2]
      rw [abs_pow, abs_of_nonneg hsub0]
      exact pow_le_one₀ hsub0 hsub1

private lemma spline_eq_sum_basis {k m : ℕ} (hk : 2 ≤ k) {t : Fin (m + 1) → ℝ}
    (ht : IsKnotPartition m t) {s : ℝ → ℝ} (hs : IsSpline k t s) :
    ∃ c : Fin (k + (m - 1)) → ℝ,
      ∀ x ∈ Set.Icc (0 : ℝ) 1, s x = ∑ u, c u * splineBasis k t u x := by
  have hm : 0 < m := ht.1
  choose P hPdeg hPeq using hs.2
  have hstep : ∀ j : Fin m, (hj : j.1 + 1 < m) →
      ∃ α : ℝ, P ⟨j.1 + 1, hj⟩ - P j =
        Polynomial.C α * (Polynomial.X - Polynomial.C (t j.succ)) ^ (k - 1) := by
    intro j hj
    have ha0 : 0 ≤ t j.castSucc := ht.2.2.1 ▸ ht.2.1.monotone (Fin.zero_le _)
    have hac : t j.castSucc < t j.succ := ht.2.1 (by simp [Fin.lt_def])
    have hcb : t j.succ < t ⟨j.1 + 2, by omega⟩ := ht.2.1 (by simp [Fin.lt_def])
    have hb1 : t ⟨j.1 + 2, by omega⟩ ≤ 1 := ht.2.2.2 ▸ ht.2.1.monotone (Fin.le_last _)
    exact poly_sub_eq_C_mul_sub_pow hk ha0 hac hcb hb1 hs.1 (hPdeg j) (hPdeg ⟨j.1 + 1, hj⟩)
      (hPeq j) (hPeq ⟨j.1 + 1, hj⟩)
  choose α hα using hstep
  let c : Fin (k + (m - 1)) → ℝ := fun u =>
    if h : u.1 < k then
      (P ⟨0, hm⟩).coeff u.1
    else
      α ⟨u.1 - k, by have := u.2; omega⟩ (show u.1 - k + 1 < m by have := u.2; omega)
  refine ⟨c, ?_⟩
  have hpiece : ∀ (r : ℕ) (hr : r < m) (x : ℝ), x ∈ Set.Icc (t ⟨r, by omega⟩) (t ⟨r + 1, by omega⟩) →
      s x = ∑ u, c u * splineBasis k t u x := by
    intro r hr x hx
    have hpoly_diff : P ⟨r, hr⟩ = P ⟨0, hm⟩ +
        ∑ i ∈ Finset.range r,
          if hi : i + 1 < m then
            Polynomial.C (α ⟨i, by omega⟩ hi) * (Polynomial.X - Polynomial.C (t ⟨i + 1, by omega⟩)) ^ (k - 1)
          else 0 := by
      clear hx
      induction r with
      | zero => simp
      | succ r' ihr =>
        have hr' : r' < m := by omega
        rw [Finset.sum_range_succ, ← add_assoc, ← ihr hr', dif_pos hr]
        have hstep_r := hα ⟨r', hr'⟩ hr
        have h1 : P ⟨r' + 1, hr⟩ = P ⟨r', hr'⟩ + (P ⟨r' + 1, hr⟩ - P ⟨r', hr'⟩) := by ring
        rw [h1, hstep_r]
        rfl
    rw [hPeq ⟨r, hr⟩ x hx, hpoly_diff, Polynomial.eval_add, Polynomial.eval_finsetSum]
    have hp0 : (P ⟨0, hm⟩).eval x = ∑ i : Fin k, (P ⟨0, hm⟩).coeff i.1 * x ^ i.1 := by
      rw [Polynomial.eval_eq_sum_range' (hPdeg ⟨0, hm⟩), ← Fin.sum_univ_eq_sum_range]
    rw [hp0]
    have hsplit : (∑ u : Fin (k + (m - 1)), c u * splineBasis k t u x) =
        (∑ i : Fin k, c (Fin.castAdd (m - 1) i) * splineBasis k t (Fin.castAdd (m - 1) i) x) +
        (∑ j : Fin (m - 1), c (Fin.natAdd k j) * splineBasis k t (Fin.natAdd k j) x) :=
      Fin.sum_univ_add _
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [c, splineBasis, i.2]
    · have hsum_r : (∑ j : Fin (m - 1), c (Fin.natAdd k j) * splineBasis k t (Fin.natAdd k j) x) =
          ∑ i ∈ Finset.range (m - 1),
            if hi : i < m - 1 then
              c ⟨k + i, by omega⟩ * splineBasis k t ⟨k + i, by omega⟩ x
            else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => if hj : j < m - 1 then
          c ⟨k + j, by omega⟩ * splineBasis k t ⟨k + j, by omega⟩ x else 0)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : j.1 < m - 1 := j.2
        have hidx : Fin.natAdd k j = ⟨k + j.1, by omega⟩ := by ext; simp
        rw [dif_pos hj, hidx]
      rw [hsum_r]
      have hsub : Finset.range r ⊆ Finset.range (m - 1) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hir : i < r := Finset.mem_range.mp hi
        have him : i < m - 1 := by omega
        have hi1 : i + 1 < m := by omega
        simp only [dif_pos hi1, dif_pos him, c, splineBasis,
          show ¬ (k + i < k) by omega, dite_false, Nat.add_sub_cancel_left,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X]
        have hge : t ⟨i + 1, by omega⟩ ≤ x :=
          (ht.2.1.monotone (show (⟨i + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨r, by omega⟩ by
            simp [Fin.le_iff_val_le_val]; omega)).trans hx.1
        by_cases heq : x = t ⟨i + 1, by omega⟩
        · subst heq; simp [truncPos, zero_pow (by omega : k - 1 ≠ 0)]
        · have hgt : ¬ (x ≤ t ⟨i + 1, by omega⟩) := not_le.mpr (lt_of_le_of_ne hge (Ne.symm heq))
          simp [truncPos, hgt]
      · intro i hi hni
        have him : i < m - 1 := Finset.mem_range.mp hi
        have hir : r ≤ i := by simpa [Finset.mem_range] using hni
        have hle : x ≤ t ⟨i + 1, by omega⟩ :=
          hx.2.trans (ht.2.1.monotone (show (⟨r + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨i + 1, by omega⟩ by
            simp [Fin.le_iff_val_le_val]; omega))
        simp [dif_pos him, splineBasis, show ¬ (k + i < k) by omega, truncPos, hle]
  intro x hx
  have hex : ∃ r : Fin m, x ∈ Set.Icc (t r.castSucc) (t r.succ) := by
    by_contra hnone
    push Not at hnone
    have hlt_all : ∀ j : ℕ, (hj : j ≤ m) → t ⟨j, by omega⟩ < x := by
      intro j hj
      induction j with
      | zero =>
        by_contra hle
        push Not at hle
        have ht0_eq : t ⟨0, by omega⟩ = 0 := ht.2.2.1
        have hx0 : x = 0 := le_antisymm (by linarith) hx.1
        have hmem : x ∈ Set.Icc (t (⟨0, hm⟩ : Fin m).castSucc) (t (⟨0, hm⟩ : Fin m).succ) := by
          refine ⟨?_, ?_⟩
          · change t ⟨0, by omega⟩ ≤ x; linarith
          · rw [hx0]
            have h0le : (0 : Fin (m + 1)) ≤ (⟨0, hm⟩ : Fin m).succ := Fin.zero_le _
            have := ht.2.1.monotone h0le
            linarith [ht.2.2.1]
        exact hnone ⟨0, hm⟩ hmem
      | succ j ihj =>
        have hprev : t ⟨j, by omega⟩ < x := ihj (by omega)
        by_contra hle
        push Not at hle
        exact hnone ⟨j, by omega⟩ ⟨le_of_lt hprev, hle⟩
    have := hlt_all m (le_refl m)
    have hlast : t ⟨m, by omega⟩ = 1 := ht.2.2.2
    linarith [hx.2]
  obtain ⟨r, hr⟩ := hex
  exact hpiece r.1 r.2 x hr

private lemma splineBasis_linearIndependent {k m : ℕ} (hk : 2 ≤ k) {t : Fin (m + 1) → ℝ}
    (ht : IsKnotPartition m t) (c : Fin (k + (m - 1)) → ℝ)
    (h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ u, c u * splineBasis k t u x = 0) :
    c = 0 := by
  have hm : 0 < m := ht.1
  have hlow : ∀ i : Fin k, c (Fin.castAdd (m - 1) i) = 0 := by
    let p : Polynomial ℝ := ∑ i : Fin k, Polynomial.C (c (Fin.castAdd (m - 1) i)) * Polynomial.X ^ i.1
    have hp0 : ∀ x ∈ Set.Ioo (0 : ℝ) (t ⟨1, by omega⟩), p.eval x = 0 := by
      intro x hx
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_of_lt hx.1, (le_of_lt hx.2).trans (ht.2.2.2 ▸ ht.2.1.monotone (Fin.le_last _))⟩
      have hsum := h0 x hx01
      rw [Fin.sum_univ_add] at hsum
      have htail : ∑ j : Fin (m - 1),
          c (Fin.natAdd k j) * splineBasis k t (Fin.natAdd k j) x = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hle : x ≤ t ⟨j.1 + 1, by omega⟩ :=
          (le_of_lt hx.2).trans (ht.2.1.monotone (show (⟨1, by omega⟩ : Fin (m + 1)) ≤ ⟨j.1 + 1, by omega⟩ by
            simp [Fin.le_iff_val_le_val]))
        have hidx : (Fin.natAdd k j).1 = k + j.1 := Fin.val_natAdd k j
        simp [splineBasis, hidx, show ¬ (k + j.1 < k) by omega, truncPos, hle]
      rw [htail, add_zero] at hsum
      have hcast : ∀ i : Fin k, splineBasis k t (Fin.castAdd (m - 1) i) x = x ^ i.1 := by
        intro i
        simp [splineBasis, Fin.val_castAdd, i.2]
      simpa [p, hcast, Polynomial.eval_finsetSum] using hsum
    have ht1_pos : 0 < t ⟨1, by omega⟩ := by
      rw [← ht.2.2.1]
      exact ht.2.1 (by simp [Fin.lt_def])
    have hp_zero : p = 0 := by
      by_contra hne
      have hinf : (Set.Ioo (0 : ℝ) (t ⟨1, by omega⟩)).Infinite := Set.Ioo_infinite ht1_pos
      have hsub : Set.Ioo (0 : ℝ) (t ⟨1, by omega⟩) ⊆ (p.roots.toFinset : Set ℝ) := by
        intro x hx
        simp [Polynomial.mem_roots hne, hp0 x hx]
      exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)
    intro i
    have hc := congrArg (fun P => P.coeff i.1) hp_zero
    simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single i] at hc
    · simpa using hc
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hhigh : ∀ (j : ℕ) (hj : j < m - 1), c (Fin.natAdd k ⟨j, hj⟩) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      let x := t ⟨j + 2, by omega⟩
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨ht.2.2.1 ▸ ht.2.1.monotone (Fin.zero_le _), ht.2.2.2 ▸ ht.2.1.monotone (Fin.le_last _)⟩
      have hsum := h0 x hx01
      rw [Fin.sum_univ_add] at hsum
      have hfirst : ∑ i : Fin k, c (Fin.castAdd (m - 1) i) * splineBasis k t (Fin.castAdd (m - 1) i) x = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hlow i, zero_mul]
      rw [hfirst, zero_add] at hsum
      rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin (m - 1))] at hsum
      · have hgt : t ⟨j + 1, by omega⟩ < x := ht.2.1 (by simp [Fin.lt_def])
        have hidx : (Fin.natAdd k (⟨j, hj⟩ : Fin (m - 1))).1 = k + j := Fin.val_natAdd k _
        simp only [splineBasis, hidx, show ¬ (k + j < k) by omega, dite_false, Nat.add_sub_cancel_left,
          truncPos, if_neg (not_le.mpr hgt)] at hsum
        exact (mul_eq_zero.mp hsum).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt hgt)))
      · intro r _ hrj
        by_cases hlt : r.1 < j
        · rw [ih r.1 hlt (by omega), zero_mul]
        · have hle : x ≤ t ⟨r.1 + 1, by omega⟩ :=
            ht.2.1.monotone (show (⟨j + 2, by omega⟩ : Fin (m + 1)) ≤ ⟨r.1 + 1, by omega⟩ by
              have hne : r.1 ≠ j := fun h => hrj (Fin.ext h)
              simp [Fin.le_iff_val_le_val]; omega)
          have hidx : (Fin.natAdd k r).1 = k + r.1 := Fin.val_natAdd k r
          simp [splineBasis, hidx, show ¬ (k + r.1 < k) by omega, truncPos, hle]
      · intro hj'; exact absurd (Finset.mem_univ _) hj'
  ext u
  by_cases h : u.1 < k
  · have heq : Fin.castAdd (m - 1) (⟨u.1, h⟩ : Fin k) = u := by ext; simp
    simpa [heq] using hlow ⟨u.1, h⟩
  · have hlt : u.1 - k < m - 1 := by omega
    have heq : Fin.natAdd k (⟨u.1 - k, hlt⟩ : Fin (m - 1)) = u := by ext; simp; omega
    simpa [heq] using hhigh (u.1 - k) hlt

private lemma integral_sq_eq_zero_imp {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (h0 : ∫ x in (0 : ℝ)..1, (f x) ^ 2 = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < (f x) ^ 2 := sq_pos_of_ne_zero hne
  have hcont : ContinuousOn (fun y => (f y) ^ 2) (Set.Icc (0 : ℝ) 1) := hf.pow 2
  have hint := intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) hcont
    (fun y _ => sq_nonneg (f y)) ⟨x, hx, hpos⟩
  linarith

private lemma exists_base_proj {k N : ℕ} (hk : 2 ≤ k) (hN : 0 < N)
    {t₀ : Fin (N + 1) → ℝ} (ht₀ : IsKnotPartition N t₀) :
    ∃ (pCoeff : (ℝ → ℝ) → Fin (k + (N - 1)) → ℝ) (C_inv : ℝ),
      0 ≤ C_inv ∧
      (∀ (q : ℝ → ℝ) (B : ℝ),
        (∀ u, |∫ x in (0 : ℝ)..1, q x * splineBasis k t₀ u x| ≤ B) →
        0 ≤ B → ∀ u, |pCoeff q u| ≤ C_inv * B) ∧
      (∀ q : ℝ → ℝ, IsSpline k t₀ (fun x => ∑ u, pCoeff q u * splineBasis k t₀ u x)) ∧
      (∀ q : ℝ → ℝ, Continuous q → ∀ s : ℝ → ℝ, IsSpline k t₀ s →
        ∫ x in (0 : ℝ)..1, (q x - ∑ u, pCoeff q u * splineBasis k t₀ u x) * s x = 0) := by
  let M : ℕ := k + (N - 1)
  let b : Fin M → ℝ → ℝ := splineBasis k t₀
  have hb_cont : ∀ u : Fin M, Continuous (b u) := fun u => splineBasis_continuous hk t₀ u
  let G : Matrix (Fin M) (Fin M) ℝ := fun u v => ∫ x in (0 : ℝ)..1, b u x * b v x
  have hG_inj : Function.Injective (Matrix.toLin' G) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsq : ∫ x in (0 : ℝ)..1, (∑ u : Fin M, c u * b u x) ^ 2 = 0 := by
      have hexp : ∀ x : ℝ, (∑ u : Fin M, c u * b u x) ^ 2 =
          ∑ u : Fin M, ∑ v : Fin M, c u * c v * (b u x * b v x) := by
        intro x
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_finset_sum fun u _ =>
        (by fun_prop : Continuous fun x => ∑ v : Fin M, c u * c v * (b u x * b v x)).intervalIntegrable 0 1]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [intervalIntegral.integral_finset_sum fun v _ =>
        (by fun_prop : Continuous fun x => c u * c v * (b u x * b v x)).intervalIntegrable 0 1]
      have hterm : ∑ v : Fin M, ∫ x in (0 : ℝ)..1, c u * c v * (b u x * b v x) =
          c u * (G.mulVec c u) := by
        simp_rw [intervalIntegral.integral_const_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by simp only [G]; ring
      rw [hterm]
      have hcu : G.mulVec c u = 0 := congrFun hc u
      rw [hcu, mul_zero]
    have hcont_sum : Continuous (fun x => ∑ u : Fin M, c u * b u x) :=
      continuous_finsetSum _ fun u _ => continuous_const.mul (hb_cont u)
    exact splineBasis_linearIndependent hk ht₀ c (integral_sq_eq_zero_imp hcont_sum.continuousOn hsq)
  have hG_bij : Function.Bijective (Matrix.toLin' G) :=
    ⟨hG_inj, LinearMap.injective_iff_surjective.mp hG_inj⟩
  let G_equiv : (Fin M → ℝ) ≃ₗ[ℝ] (Fin M → ℝ) := LinearEquiv.ofBijective (Matrix.toLin' G) hG_bij
  let Ginv : Matrix (Fin M) (Fin M) ℝ := LinearMap.toMatrix' G_equiv.symm.toLinearMap
  have hGinv_apply : ∀ w : Fin M → ℝ, G_equiv.symm w = Ginv.mulVec w := fun w => by
    have := LinearMap.toMatrix'_mulVec G_equiv.symm.toLinearMap w
    exact this.symm
  let C_inv : ℝ := ∑ u : Fin M, ∑ v : Fin M, |Ginv u v|
  have hC_inv_nonneg : 0 ≤ C_inv :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => abs_nonneg _
  have hGinv_bound : ∀ (w : Fin M → ℝ) (B : ℝ), (∀ v, |w v| ≤ B) → 0 ≤ B →
      ∀ u, |G_equiv.symm w u| ≤ C_inv * B := by
    intro w B hw hB u
    rw [hGinv_apply, Matrix.mulVec, dotProduct]
    calc |∑ v : Fin M, Ginv u v * w v|
        ≤ ∑ v : Fin M, |Ginv u v * w v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v : Fin M, |Ginv u v| * B := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hw v) (abs_nonneg _)
      _ = (∑ v : Fin M, |Ginv u v|) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ C_inv * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB
          exact Finset.single_le_sum (f := fun u' => ∑ v : Fin M, |Ginv u' v|)
            (fun u' _ => Finset.sum_nonneg fun v _ => abs_nonneg _)
            (Finset.mem_univ u)
  let rhs : (ℝ → ℝ) → (Fin M → ℝ) := fun q u => ∫ x in (0 : ℝ)..1, q x * b u x
  let pCoeff : (ℝ → ℝ) → (Fin M → ℝ) := fun q => G_equiv.symm (rhs q)
  let proj₀ : (ℝ → ℝ) → (ℝ → ℝ) := fun q x => ∑ u : Fin M, pCoeff q u * b u x
  have hproj₀_orth : ∀ (q : ℝ → ℝ), Continuous q → ∀ u : Fin M,
      ∫ x in (0 : ℝ)..1, (q x - proj₀ q x) * b u x = 0 := by
    intro q hq u
    have hsub : (fun x => (q x - proj₀ q x) * b u x) =
        fun x => q x * b u x - ∑ v : Fin M, pCoeff q v * (b v x * b u x) := by
      ext x
      simp only [proj₀, sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun v _ => by ring
    have hint1 : IntervalIntegrable (fun x => q x * b u x) volume 0 1 :=
      (by fun_prop : Continuous fun x => q x * b u x).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun x => ∑ v : Fin M, pCoeff q v * (b v x * b u x)) volume 0 1 :=
      (by fun_prop : Continuous fun x => ∑ v : Fin M, pCoeff q v * (b v x * b u x)).intervalIntegrable 0 1
    rw [hsub, intervalIntegral.integral_sub hint1 hint2]
    rw [intervalIntegral.integral_finset_sum fun v _ =>
      (by fun_prop : Continuous fun x => pCoeff q v * (b v x * b u x)).intervalIntegrable 0 1]
    have hsum : ∑ v : Fin M, ∫ x in (0 : ℝ)..1, pCoeff q v * (b v x * b u x) =
        (Matrix.toLin' G (pCoeff q)) u := by
      simp_rw [intervalIntegral.integral_const_mul, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hsym : ∫ x in (0 : ℝ)..1, b v x * b u x = G u v := by
        simp only [G]
        congr 1; ext x; ring
      rw [hsym, mul_comm]
    rw [hsum, show Matrix.toLin' G (pCoeff q) = rhs q from G_equiv.apply_symm_apply (rhs q)]
    exact sub_self (rhs q u)
  have hproj₀_orth_spline : ∀ (q : ℝ → ℝ), Continuous q → ∀ s : ℝ → ℝ, IsSpline k t₀ s →
      ∫ x in (0 : ℝ)..1, (q x - proj₀ q x) * s x = 0 := by
    intro q hq s hs
    obtain ⟨cs, hcs⟩ := spline_eq_sum_basis hk ht₀ hs
    have hcongr : ∫ x in (0 : ℝ)..1, (q x - proj₀ q x) * s x =
        ∫ x in (0 : ℝ)..1, ∑ u : Fin M, cs u * ((q x - proj₀ q x) * b u x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      rw [hcs x hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    have hcont_diff : Continuous (fun x => q x - proj₀ q x) :=
      hq.sub (continuous_finsetSum _ fun v _ => continuous_const.mul (hb_cont v))
    rw [hcongr, intervalIntegral.integral_finset_sum fun u _ =>
      (by fun_prop : Continuous fun x => cs u * ((q x - proj₀ q x) * b u x)).intervalIntegrable 0 1]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [intervalIntegral.integral_const_mul, hproj₀_orth q hq u, mul_zero]
  have hproj₀_spline : ∀ q : ℝ → ℝ, IsSpline k t₀ (proj₀ q) := by
    intro q
    have hcd : ContDiffOn ℝ ((k - 2 : ℕ) : WithTop ℕ∞) (proj₀ q) (Set.Icc (0 : ℝ) 1) :=
      ContDiffOn.sum fun u _ => contDiffOn_const.mul (splineBasis_isSpline hk ht₀ u).1
    refine ⟨hcd, fun j => ?_⟩
    choose Pu hPudeg hPueq using fun u : Fin M => (splineBasis_isSpline hk ht₀ u).2 j
    refine ⟨∑ u : Fin M, Polynomial.C (pCoeff q u) * Pu u, ?_, fun x hx => ?_⟩
    · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      change Finset.univ.sup (fun u => (Polynomial.C (pCoeff q u) * Pu u).natDegree) < k
      rw [Finset.sup_lt_iff (by omega : 0 < k)]
      intro u _
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (hPudeg u)
    · simp only [proj₀, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      refine Finset.sum_congr rfl fun u _ => by
        dsimp only [b]
        rw [hPueq u x hx]
  exact ⟨pCoeff, C_inv, hC_inv_nonneg, fun q B hq hB => hGinv_bound (rhs q) B hq hB,
    hproj₀_spline, hproj₀_orth_spline⟩

private lemma blowup_for_mesh {k r : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k - 1)
    {h : ℝ} (hh : 0 < h) :
    ∃ (f : ℝ → ℝ) (B_r B_k : ℝ),
      ContDiff ℝ ⊤ f ∧ 0 ≤ B_r ∧ 0 ≤ B_k ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv r f y| ≤ B_r) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv k f y| ≤ B_k) ∧
      ∀ M_bound : ℝ,
        ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (g : ℝ → ℝ) (j : Fin m) (x : ℝ),
          IsKnotPartition m t ∧ HasMeshSize t h ∧ IsL2SplineProj k t f g ∧
          x ∈ Set.Ioo (t j.castSucc) (t j.succ) ∧
          M_bound < |iteratedDeriv r g x| ∧
          M_bound < |iteratedDeriv r (fun z => f z - g z) x| := by
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / h)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have : (0 : ℝ) < 1 / h := by positivity
    linarith
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have h1N_le_h : 1 / (N : ℝ) ≤ h := by
    rw [div_le_iff₀ hN_real]
    have := (div_lt_iff₀ hh).mp hN_gt
    linarith
  let t₀ : Fin (N + 1) → ℝ := fun j => (j.1 : ℝ) / (N : ℝ)
  have ht₀ : IsKnotPartition N t₀ := by
    refine ⟨hN_pos, fun a b hab => ?_, by simp [t₀], by simp [t₀, div_self (ne_of_gt hN_real)]⟩
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hN_real
  let M : ℕ := k + (N - 1)
  let b : Fin M → ℝ → ℝ := splineBasis k t₀
  have hb_cont : ∀ u : Fin M, Continuous (b u) := fun u => splineBasis_continuous hk t₀ u
  obtain ⟨pCoeff, C_inv, hC_inv_nonneg, hGinv_bound', hproj₀_spline, hproj₀_orth_spline⟩ :=
    exists_base_proj hk hN_pos ht₀
  let rhs : (ℝ → ℝ) → (Fin M → ℝ) := fun q u => ∫ x in (0 : ℝ)..1, q x * b u x
  let proj₀ : (ℝ → ℝ) → (ℝ → ℝ) := fun q x => ∑ u : Fin M, pCoeff q u * b u x
  have hGinv_bound : ∀ (q : ℝ → ℝ) (B : ℝ), (∀ u, |rhs q u| ≤ B) → 0 ≤ B →
      ∀ u, |pCoeff q u| ≤ C_inv * B := fun q B hq hB => hGinv_bound' q B hq hB
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * C_inv)
  let n : ℕ := max k n₀
  have hnk : k ≤ n := le_max_left _ _
  have hn_gt : 2 * C_inv < (n : ℝ) := lt_of_lt_of_le hn₀ (Nat.cast_le.mpr (le_max_right _ _))
  let f : ℝ → ℝ := fun x => (1 - x) ^ n
  have hf_smooth : ContDiff ℝ ⊤ f := (contDiff_const.sub contDiff_id).pow n
  have hf_deriv : ∀ m' : ℕ, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv m' f y| ≤ (n.descFactorial m' : ℝ) := by
    intro m' y hy
    rw [iteratedDeriv_const_sub_pow m' n 1 y, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_of_nonneg (sub_nonneg.mpr hy.2)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (sub_nonneg.mpr hy.2) (by linarith [hy.1]))
  let g₀ : ℝ → ℝ := proj₀ f
  have hfg₀_at0 : (1 : ℝ) / 2 ≤ f 0 - g₀ 0 := by
    have hf0 : f 0 = 1 := by simp [f]
    have hg0_eq : g₀ 0 = pCoeff f ⟨0, by omega⟩ := by
      simp only [g₀, proj₀]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin M)]
      · simp [b, splineBasis, show (0 : ℕ) < k by omega]
      · intro u _ hu0
        have hu_pos : 0 < u.1 := Nat.pos_of_ne_zero fun h => hu0 (Fin.ext h)
        by_cases huk : u.1 < k
        · simp [b, splineBasis, huk, zero_pow (Nat.pos_iff_ne_zero.mp hu_pos)]
        · have ht_nonneg : 0 ≤ t₀ ⟨u.1 - k + 1, by omega⟩ := by
            simp [t₀]; positivity
          simp [b, splineBasis, huk, truncPos, ht_nonneg]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs_f : ∀ u : Fin M, |rhs f u| ≤ 1 / ((n : ℝ) + 1) := by
      intro u
      calc |∫ x in (0 : ℝ)..1, f x * b u x|
          ≤ ∫ x in (0 : ℝ)..1, |f x * b u x| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ x in (0 : ℝ)..1, (1 - x) ^ n := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              ((hf_smooth.continuous.mul (hb_cont u)).abs.intervalIntegrable 0 1)
              (hf_smooth.continuous.intervalIntegrable 0 1) fun x hx => ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) n)]
            exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hx.2) n)
              (splineBasis_abs_le_one hk ht₀ u hx)
        _ = 1 / ((n : ℝ) + 1) := by
            rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ n) (1 : ℝ)]
            simp [integral_pow]
    have hg0_abs : |g₀ 0| ≤ 1 / 2 := by
      rw [hg0_eq]
      have hbnd := hGinv_bound f (1 / ((n : ℝ) + 1)) hrhs_f (by positivity) ⟨0, by omega⟩
      have hle : C_inv * (1 / ((n : ℝ) + 1)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith
      exact hbnd.trans hle
    linarith [le_abs_self (g₀ 0)]
  refine ⟨f, (n.descFactorial r : ℝ), (n.descFactorial k : ℝ),
    hf_smooth, Nat.cast_nonneg _, Nat.cast_nonneg _, hf_deriv r, hf_deriv k, ?_⟩
  have hfg₀_cont : Continuous (fun x => f x - g₀ x) :=
    hf_smooth.continuous.sub (continuous_finset_sum _ fun u _ => continuous_const.mul (hb_cont u))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hfg₀_cont.continuousAt (x := 0)) (1 / 4) (by norm_num)
  have hproj₀_deriv_bound : ∀ (q : ℝ → ℝ) (B : ℝ), (∀ u, |pCoeff q u| ≤ B) → 0 ≤ B →
      ∀ x ∈ Set.Ioo (0 : ℝ) (t₀ ⟨1, by omega⟩),
        |iteratedDeriv r (proj₀ q) x| ≤ (k : ℝ) * (k.factorial : ℝ) * B := by
    intro q B hB hB0 x hx
    have hev : proj₀ q =ᶠ[nhds x] fun y => ∑ i : Fin k, pCoeff q (Fin.castAdd (N - 1) i) * y ^ i.1 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      simp only [proj₀]
      rw [Fin.sum_univ_add]
      have htail : ∑ j : Fin (N - 1), pCoeff q (Fin.natAdd k j) * b (Fin.natAdd k j) y = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hle : y ≤ t₀ ⟨j.1 + 1, by omega⟩ :=
          (le_of_lt hy.2).trans (ht₀.2.1.monotone (show (⟨1, by omega⟩ : Fin (N + 1)) ≤ ⟨j.1 + 1, by omega⟩ by
            simp [Fin.le_iff_val_le_val]))
        have hidx : (Fin.natAdd k j).1 = k + j.1 := Fin.val_natAdd k j
        simp [b, splineBasis, hidx, show ¬ (k + j.1 < k) by omega, truncPos, hle]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [b, splineBasis, Fin.val_castAdd, i.2]
    rw [hev.iteratedDeriv_eq r]
    have hlin : ∀ (s : Finset (Fin k)) (g : Fin k → ℝ → ℝ), (∀ i ∈ s, ContDiff ℝ ⊤ (g i)) →
        iteratedDeriv r (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, iteratedDeriv r (g i) x := by
      intro s g hg
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        have h1 : (fun y => ∑ i ∈ insert a s, g i y) =
            (fun y => g a y) + (fun y => ∑ i ∈ s, g i y) := by
          ext y; simp [Finset.sum_insert ha]
        rw [h1, iteratedDeriv_add ((hg a (Finset.mem_insert_self a s)).contDiffAt.of_le le_top)
          ((ContDiff.sum fun i hi => hg i (Finset.mem_insert_of_mem hi)).contDiffAt.of_le le_top),
          Finset.sum_insert ha, ihs (fun i hi => hg i (Finset.mem_insert_of_mem hi))]
    rw [hlin Finset.univ (fun i y => pCoeff q (Fin.castAdd (N - 1) i) * y ^ i.1)
      (fun i _ => contDiff_const.mul (contDiff_id.pow i.1))]
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_of_lt hx.1, (le_of_lt hx.2).trans (ht₀.2.2.2 ▸ ht₀.2.1.monotone (Fin.le_last _))⟩
    calc |∑ i : Fin k, iteratedDeriv r (fun y => pCoeff q (Fin.castAdd (N - 1) i) * y ^ i.1) x|
        ≤ ∑ i : Fin k, |iteratedDeriv r (fun y => pCoeff q (Fin.castAdd (N - 1) i) * y ^ i.1) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (k.factorial : ℝ) * B := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow, abs_mul, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (i.1.descFactorial r)), abs_pow,
            abs_of_nonneg hx01.1]
          have hpow1 : x ^ (i.1 - r) ≤ 1 := pow_le_one₀ hx01.1 hx01.2
          have hdesc : (i.1.descFactorial r : ℝ) ≤ (k.factorial : ℝ) := by
            have hle_fac : ∀ a b : ℕ, a.descFactorial b ≤ a.factorial := by
              intro a
              induction a with
              | zero =>
                intro b
                cases b <;> simp
              | succ a iha =>
                intro b
                cases b with
                | zero => exact Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
                | succ b =>
                  rw [Nat.succ_descFactorial_succ, Nat.factorial_succ]
                  exact Nat.mul_le_mul_left (a + 1) (iha b)
            exact_mod_cast (hle_fac i.1 r).trans (Nat.factorial_le (le_of_lt i.2))
          calc |pCoeff q (Fin.castAdd (N - 1) i)| * ((i.1.descFactorial r : ℝ) * x ^ (i.1 - r))
              ≤ B * ((k.factorial : ℝ) * 1) :=
                mul_le_mul (hB _) (mul_le_mul hdesc hpow1 (pow_nonneg hx01.1 _) (Nat.cast_nonneg _))
                  (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx01.1 _)) hB0
            _ = (k.factorial : ℝ) * B := by ring
      _ = (k : ℝ) * (k.factorial : ℝ) * B := by simp [mul_assoc]
  let B₀ : ℝ := ∑ u : Fin M, |pCoeff f u|
  have hB₀_nonneg : 0 ≤ B₀ := Finset.sum_nonneg fun u _ => abs_nonneg _
  have hB₀ : ∀ u, |pCoeff f u| ≤ B₀ := fun u =>
    Finset.single_le_sum (f := fun v => |pCoeff f v|) (fun v _ => abs_nonneg _) (Finset.mem_univ u)
  let c_lead : ℝ := ((2 * (k : ℝ) - 1) / (4 * (k : ℝ))) *
    (((k - 1).descFactorial r : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 - r)))
  have hc_lead_pos : 0 < c_lead := by
    have h1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h2 : (0 : ℝ) < (k : ℝ) := by positivity
    have h3 : (0 : ℝ) < ((k - 1).descFactorial r : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hrk)
    have h4 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k - 1 - r) := by positivity
    exact mul_pos (div_pos h1 (by positivity)) (mul_pos h3 h4)
  let C_num : ℝ := 1 + C_inv * (M : ℝ)
  have hC_num_pos : 0 < C_num := by positivity
  let C_err : ℝ := (k : ℝ) * (k.factorial : ℝ) * B₀ + (n.descFactorial r : ℝ) +
    (2 * (2 * (k : ℝ) - 1) * C_num / (k : ℝ)) * ((k : ℝ) * (k.factorial : ℝ) * (C_inv / (k : ℝ)))
  intro M_bound
  let ε_cap : ℝ := min (min (t₀ ⟨1, by omega⟩ / 2) (min δ₁ 1))
    (min (1 / (2 * (2 * (k : ℝ) - 1) * (C_inv * (M : ℝ) + 1)))
      (c_lead / (|M_bound| + C_err + 1)))
  have hε_cap_pos : 0 < ε_cap := by
    have ht1_pos : 0 < t₀ ⟨1, by omega⟩ := by
      simp [t₀]; positivity
    have h2k1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hden1 : 0 < 2 * (2 * (k : ℝ) - 1) * (C_inv * (M : ℝ) + 1) := by positivity
    have hden2 : 0 < |M_bound| + C_err + 1 := by
      have hCerr_nn : 0 ≤ C_err := by
        dsimp only [C_err]
        have : 0 ≤ 2 * (k : ℝ) - 1 := le_of_lt h2k1
        positivity
      linarith [abs_nonneg M_bound]
    exact lt_min (lt_min (half_pos ht1_pos) (lt_min hδ₁_pos one_pos))
      (lt_min (div_pos one_pos hden1) (div_pos hc_lead_pos hden2))
  let ε : ℝ := ε_cap / 2
  have hε_pos : 0 < ε := half_pos hε_cap_pos
  have hε_lt_cap : ε < ε_cap := half_lt_self hε_cap_pos
  have hε_lt_t1 : ε < t₀ ⟨1, by omega⟩ := by
    have : ε_cap ≤ t₀ ⟨1, by omega⟩ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have ht1_pos : 0 < t₀ ⟨1, by omega⟩ := by simp [t₀]; positivity
    linarith
  have hε_lt_δ1 : ε < δ₁ :=
    lt_of_lt_of_le hε_lt_cap ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_le_1 : ε ≤ 1 :=
    le_of_lt (lt_of_lt_of_le hε_lt_cap ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let tε : Fin (N + 2) → ℝ := fun j =>
    if hj : j.1 = 0 then 0
    else if hj1 : j.1 = 1 then ε
    else t₀ ⟨j.1 - 1, by omega⟩
  have htε : IsKnotPartition (N + 1) tε := by
    refine ⟨Nat.succ_pos N, ?_, by simp [tε], ?_⟩
    · intro a b hab
      change a.1 < b.1 at hab
      simp only [tε]
      split_ifs with ha0 ha1 hb0 hb1
      · omega
      · exact hε_pos
      · have h1 : (⟨1, by omega⟩ : Fin (N + 1)) ≤ ⟨b.1 - 1, by omega⟩ := by
          simp [Fin.le_iff_val_le_val]; omega
        exact hε_pos.trans (hε_lt_t1.trans_le (ht₀.2.1.monotone h1))
      · omega
      · omega
      · have h1 : (⟨1, by omega⟩ : Fin (N + 1)) ≤ ⟨b.1 - 1, by omega⟩ := by
          simp [Fin.le_iff_val_le_val]; omega
        exact hε_lt_t1.trans_le (ht₀.2.1.monotone h1)
      · omega
      · omega
      · exact ht₀.2.1 (by simp [Fin.lt_def]; omega)
    · simp only [tε, Fin.val_last]
      rw [dif_neg (by omega), dif_neg (by omega)]
      have hlast : (⟨N + 1 - 1, by omega⟩ : Fin (N + 1)) = Fin.last N :=
        Fin.ext (by simp)
      rw [hlast]
      exact ht₀.2.2.2
  have htε_mesh : HasMeshSize tε h := by
    intro j
    by_cases hj0 : j.1 = 0
    · have hlo : tε j.castSucc = 0 := by simp only [tε, Fin.val_castSucc, hj0, dif_pos]
      have hhi : tε j.succ = ε := by
        simp only [tε, Fin.val_succ, hj0, zero_add, dif_neg (by omega : (1 : ℕ) ≠ 0), dif_pos]
      have ht1 : t₀ ⟨1, by omega⟩ = 1 / (N : ℝ) := by simp [t₀]
      rw [hlo, hhi, sub_zero]
      linarith only [hε_lt_t1, ht1, h1N_le_h]
    · by_cases hj1 : j.1 = 1
      · have hlo : tε j.castSucc = ε := by
          simp only [tε, Fin.val_castSucc, hj1, dif_neg (by omega : (1 : ℕ) ≠ 0), dif_pos]
        have hhi : tε j.succ = t₀ ⟨1, by omega⟩ := by
          simp only [tε, Fin.val_succ, hj1, dif_neg (by omega : (1 + 1 : ℕ) ≠ 0),
            dif_neg (by omega : (1 + 1 : ℕ) ≠ 1)]
        have ht1 : t₀ ⟨1, by omega⟩ = 1 / (N : ℝ) := by simp [t₀]
        rw [hlo, hhi, ht1]
        linarith only [hε_pos, h1N_le_h]
      · have hlo : tε j.castSucc = t₀ ⟨j.1 - 1, by omega⟩ := by
          simp only [tε, Fin.val_castSucc, dif_neg hj0, dif_neg hj1]
        have hhi : tε j.succ = t₀ ⟨j.1, by omega⟩ := by
          simp only [tε, Fin.val_succ, dif_neg (by omega : j.1 + 1 ≠ 0),
            dif_neg (by omega : j.1 + 1 ≠ 1), Nat.add_sub_cancel]
        rw [hlo, hhi]
        have hsub : t₀ ⟨j.1, by omega⟩ - t₀ ⟨j.1 - 1, by omega⟩ = 1 / (N : ℝ) := by
          simp only [t₀]
          have hcast : (j.1 : ℝ) - ((j.1 - 1 : ℕ) : ℝ) = 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ j.1), Nat.cast_one]; ring
          rw [← sub_div, hcast]
        linarith only [hsub, h1N_le_h]
  let ψ : ℝ → ℝ := truncNeg (k - 1) ε
  have hψ_cont : Continuous ψ := by
    have hk1 : k - 2 + 1 = k - 1 := by omega
    rw [show ψ = truncNeg (k - 2 + 1) ε by rw [hk1]]
    exact (contDiff_truncNeg (k - 2) ε).continuous
  have hψ_spline : IsSpline k tε ψ := by
    have hk1 : k - 2 + 1 = k - 1 := by omega
    have hcd : ContDiff ℝ ((k - 2 : ℕ) : WithTop ℕ∞) ψ := by
      rw [show ψ = truncNeg (k - 2 + 1) ε by rw [hk1]]
      exact contDiff_truncNeg (k - 2) ε
    refine ⟨hcd.contDiffOn, fun j => ?_⟩
    by_cases hj : j.1 = 0
    · refine ⟨(Polynomial.C ε - Polynomial.X) ^ (k - 1), ?_, fun x hx => ?_⟩
      · have hd1 : (Polynomial.C ε - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        have hd2 := Polynomial.natDegree_pow_le (p := Polynomial.C ε - Polynomial.X) (n := k - 1)
        have hd3 : (k - 1) * (Polynomial.C ε - Polynomial.X : Polynomial ℝ).natDegree ≤ k - 1 := by
          simpa using Nat.mul_le_mul_left (k - 1) hd1
        omega
      · have hle : x ≤ ε := by
          have := hx.2
          simp only [tε, Fin.val_succ, hj, zero_add, dif_neg (by omega : (1 : ℕ) ≠ 0), dif_pos rfl] at this
          exact this
        simp [ψ, truncNeg, hle]
    · refine ⟨0, by simp; omega, fun x hx => ?_⟩
      have hge : ε ≤ x := by
        have h1 : ε ≤ tε j.castSucc := by
          have hle_idx : (⟨1, by omega⟩ : Fin (N + 2)) ≤ j.castSucc := by
            simp [Fin.le_iff_val_le_val]; omega
          have := htε.2.1.monotone hle_idx
          simpa [tε] using this
        exact h1.trans hx.1
      by_cases heq : x = ε
      · subst heq; simp [ψ, truncNeg, zero_pow (by omega : k - 1 ≠ 0)]
      · simp [ψ, truncNeg, not_le.mpr (lt_of_le_of_ne hge (Ne.symm heq))]
  have hspline_sub : ∀ s : ℝ → ℝ, IsSpline k t₀ s → IsSpline k tε s := by
    intro s hs
    refine ⟨hs.1, fun j => ?_⟩
    by_cases hj : j.1 ≤ 1
    · obtain ⟨p, hpdeg, hpeq⟩ := hs.2 ⟨0, ht₀.1⟩
      refine ⟨p, hpdeg, fun x hx => hpeq x ⟨?_, ?_⟩⟩
      · have h0 : 0 ≤ tε j.castSucc := htε.2.2.1 ▸ htε.2.1.monotone (Fin.zero_le _)
        have ht00 : t₀ (⟨0, ht₀.1⟩ : Fin N).castSucc = 0 := by
          have hidx : (⟨0, ht₀.1⟩ : Fin N).castSucc = 0 := by ext; simp
          rw [hidx]; exact ht₀.2.2.1
        linarith [hx.1]
      · have hle_t1 : tε j.succ ≤ t₀ ⟨1, by omega⟩ := by
          by_cases hj0 : j.1 = 0
          · have : tε j.succ = ε := by simp [tε, hj0]
            rw [this]; exact le_of_lt hε_lt_t1
          · have hj1 : j.1 = 1 := by omega
            have : tε j.succ = t₀ ⟨1, by omega⟩ := by simp [tε, hj1]
            rw [this]
        exact hx.2.trans hle_t1
    · obtain ⟨p, hpdeg, hpeq⟩ := hs.2 ⟨j.1 - 1, by omega⟩
      refine ⟨p, hpdeg, fun x hx => hpeq x ?_⟩
      have hlo : tε j.castSucc = t₀ ⟨j.1 - 1, by omega⟩ := by
        simp only [tε, Fin.val_castSucc, dif_neg (by omega : j.1 ≠ 0), dif_neg (by omega : j.1 ≠ 1)]
      have hhi : tε j.succ = t₀ ⟨j.1, by omega⟩ := by
        simp only [tε, Fin.val_succ, dif_neg (by omega : j.1 + 1 ≠ 0), dif_neg (by omega : j.1 + 1 ≠ 1),
          Nat.add_sub_cancel]
      have hsucc_eq : (⟨j.1 - 1, by omega⟩ : Fin N).succ = ⟨j.1, by omega⟩ := by ext; simp; omega
      rw [hlo, hhi] at hx
      rw [hsucc_eq]
      exact hx
  have hψ_zero_on : ∀ x ∈ Set.Icc ε 1, ψ x = 0 := by
    intro x hx
    by_cases heq : x = ε
    · subst heq; simp [ψ, truncNeg, zero_pow (by omega : k - 1 ≠ 0)]
    · simp [ψ, truncNeg, not_le.mpr (lt_of_le_of_ne hx.1 (Ne.symm heq))]
  have hψ_sq : ∫ x in (0 : ℝ)..1, ψ x * ψ x = ε ^ (2 * k - 1) / (2 * (k : ℝ) - 1) := by
    have h1 : IntervalIntegrable (fun x => ψ x * ψ x) volume 0 ε :=
      (by fun_prop : Continuous fun x => ψ x * ψ x).intervalIntegrable 0 ε
    have h2 : IntervalIntegrable (fun x => ψ x * ψ x) volume ε 1 :=
      (by fun_prop : Continuous fun x => ψ x * ψ x).intervalIntegrable ε 1
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hright : ∫ x in ε..1, ψ x * ψ x = 0 := by
      have : ∫ x in ε..1, ψ x * ψ x = ∫ _x in ε..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hε_le_1] at hx
        simp [hψ_zero_on x hx]
      rw [this, intervalIntegral.integral_zero]
    rw [hright, add_zero]
    have hleft : ∫ x in (0 : ℝ)..ε, ψ x * ψ x = ∫ x in (0 : ℝ)..ε, (ε - x) ^ (2 * k - 2) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (le_of_lt hε_pos)] at hx
      simp only [ψ, truncNeg, if_pos hx.2, ← pow_add]
      congr 1; omega
    rw [hleft, intervalIntegral.integral_comp_sub_left (fun x => x ^ (2 * k - 2)) ε]
    simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have h1' : 2 * k - 2 + 1 = 2 * k - 1 := by omega
    rw [h1']
    congr 1
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hrhs_ψ : ∀ u : Fin M, |rhs ψ u| ≤ ε ^ k / (k : ℝ) := by
    intro u
    calc |∫ x in (0 : ℝ)..1, ψ x * b u x|
        ≤ ∫ x in (0 : ℝ)..1, |ψ x * b u x| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ x in (0 : ℝ)..1, ψ x := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            ((by fun_prop : Continuous fun x => |ψ x * b u x|).intervalIntegrable 0 1)
            (hψ_cont.intervalIntegrable 0 1) fun x hx => ?_
          have hψ_nn : 0 ≤ ψ x := by
            unfold ψ truncNeg
            split_ifs with hle
            · exact pow_nonneg (sub_nonneg.mpr hle) _
            · exact le_refl 0
          rw [abs_mul, abs_of_nonneg hψ_nn]
          exact mul_le_of_le_one_right hψ_nn (splineBasis_abs_le_one hk ht₀ u hx)
      _ = ε ^ k / (k : ℝ) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hψ_cont.intervalIntegrable 0 ε) (hψ_cont.intervalIntegrable ε 1)]
          have hright : ∫ x in ε..1, ψ x = 0 := by
            have : ∫ x in ε..1, ψ x = ∫ _x in ε..1, (0 : ℝ) := by
              refine intervalIntegral.integral_congr fun x hx => ?_
              rw [Set.uIcc_of_le hε_le_1] at hx
              exact hψ_zero_on x hx
            rw [this, intervalIntegral.integral_zero]
          rw [hright, add_zero]
          have hleft : ∫ x in (0 : ℝ)..ε, ψ x = ∫ x in (0 : ℝ)..ε, (ε - x) ^ (k - 1) := by
            refine intervalIntegral.integral_congr fun x hx => ?_
            rw [Set.uIcc_of_le (le_of_lt hε_pos)] at hx
            simp [ψ, truncNeg, hx.2]
          rw [hleft, intervalIntegral.integral_comp_sub_left (fun x => x ^ (k - 1)) ε]
          simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
          have h1' : k - 1 + 1 = k := by omega
          rw [h1']
          congr 1
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          ring
  have hpCoeff_ψ : ∀ u : Fin M, |pCoeff ψ u| ≤ C_inv * (ε ^ k / (k : ℝ)) :=
    hGinv_bound ψ (ε ^ k / (k : ℝ)) hrhs_ψ (by positivity)
  have hproj_ψ_sq : ∫ x in (0 : ℝ)..1, proj₀ ψ x * ψ x ≤ C_inv * (M : ℝ) * (ε ^ k / (k : ℝ)) ^ 2 := by
    have hexp : ∫ x in (0 : ℝ)..1, proj₀ ψ x * ψ x = ∑ u : Fin M, pCoeff ψ u * rhs ψ u := by
      have h1 : (fun x => proj₀ ψ x * ψ x) = fun x => ∑ u : Fin M, pCoeff ψ u * (ψ x * b u x) := by
        ext x; simp only [proj₀, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h1, intervalIntegral.integral_finset_sum fun u _ =>
        (by fun_prop : Continuous fun x => pCoeff ψ u * (ψ x * b u x)).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun u _ => intervalIntegral.integral_const_mul _ _
    rw [hexp]
    calc ∑ u : Fin M, pCoeff ψ u * rhs ψ u
        ≤ ∑ u : Fin M, |pCoeff ψ u * rhs ψ u| := Finset.sum_le_sum fun u _ => le_abs_self _
      _ ≤ ∑ _u : Fin M, C_inv * (ε ^ k / (k : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [abs_mul, sq, ← mul_assoc]
          exact mul_le_mul (hpCoeff_ψ u) (hrhs_ψ u) (abs_nonneg _) (by positivity)
      _ = C_inv * (M : ℝ) * (ε ^ k / (k : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hproj_ψ_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, proj₀ ψ x * ψ x := by
    have heq : ∫ x in (0 : ℝ)..1, proj₀ ψ x * ψ x = ∫ x in (0 : ℝ)..1, (proj₀ ψ x) ^ 2 := by
      have horth := hproj₀_orth_spline ψ hψ_cont (proj₀ ψ) (hproj₀_spline ψ)
      have hsub : (fun x => (ψ x - proj₀ ψ x) * proj₀ ψ x) =
          fun x => proj₀ ψ x * ψ x - (proj₀ ψ x) ^ 2 := by ext x; ring
      have hcont_pψ : Continuous (proj₀ ψ) :=
        continuous_finsetSum _ fun u _ => continuous_const.mul (hb_cont u)
      rw [hsub, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x => proj₀ ψ x * ψ x).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun x => (proj₀ ψ x) ^ 2).intervalIntegrable 0 1)] at horth
      linarith only [horth]
    rw [heq]
    exact intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _
  let denom : ℝ := ∫ x in (0 : ℝ)..1, (ψ x - proj₀ ψ x) * ψ x
  have hdenom_eq : denom = ε ^ (2 * k - 1) / (2 * (k : ℝ) - 1) - ∫ x in (0 : ℝ)..1, proj₀ ψ x * ψ x := by
    have hsub : (fun x => (ψ x - proj₀ ψ x) * ψ x) = fun x => ψ x * ψ x - proj₀ ψ x * ψ x := by
      ext x; ring
    have hcont_pψ : Continuous (proj₀ ψ) :=
      continuous_finsetSum _ fun u _ => continuous_const.mul (hb_cont u)
    dsimp only [denom]
    rw [hsub, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x => ψ x * ψ x).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun x => proj₀ ψ x * ψ x).intervalIntegrable 0 1), hψ_sq]
  have hdenom_upper : denom ≤ ε ^ (2 * k - 1) / (2 * (k : ℝ) - 1) := by
    linarith only [hdenom_eq, hproj_ψ_nonneg]
  have hdenom_lower : ε ^ (2 * k - 1) / (2 * (2 * (k : ℝ) - 1)) ≤ denom := by
    have h2k1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith only [this]
    have hε_small : ε ≤ 1 / (2 * (2 * (k : ℝ) - 1) * (C_inv * (M : ℝ) + 1)) :=
      le_of_lt (lt_of_lt_of_le hε_lt_cap ((min_le_right _ _).trans (min_le_left _ _)))
    have hε_pow : (ε ^ k) ^ 2 = ε ^ (2 * k - 1) * ε := by
      rw [← pow_mul, ← pow_succ]
      congr 1; omega
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hterm_le : C_inv * (M : ℝ) * (ε ^ k / (k : ℝ)) ^ 2 ≤
        ε ^ (2 * k - 1) / (2 * (2 * (k : ℝ) - 1)) := by
      rw [div_pow, hε_pow]
      have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_ge1]
      have hε_nn : 0 ≤ ε ^ (2 * k - 1) * ε :=
        mul_nonneg (pow_nonneg (le_of_lt hε_pos) _) (le_of_lt hε_pos)
      have hCM_nn : 0 ≤ C_inv * (M : ℝ) := mul_nonneg hC_inv_nonneg (Nat.cast_nonneg _)
      have hdiv_le : ε ^ (2 * k - 1) * ε / (k : ℝ) ^ 2 ≤ ε ^ (2 * k - 1) * ε :=
        div_le_self hε_nn hk2_ge1
      have h1 : C_inv * (M : ℝ) * (ε ^ (2 * k - 1) * ε / (k : ℝ) ^ 2) ≤
          (C_inv * (M : ℝ) + 1) * (ε ^ (2 * k - 1) * ε) := by
        have hstep : C_inv * (M : ℝ) * (ε ^ (2 * k - 1) * ε / (k : ℝ) ^ 2) ≤
            C_inv * (M : ℝ) * (ε ^ (2 * k - 1) * ε) :=
          mul_le_mul_of_nonneg_left hdiv_le hCM_nn
        linarith only [hstep, hε_nn]
      have h2k_pos : 0 < 2 * (2 * (k : ℝ) - 1) := mul_pos two_pos h2k1
      have hCM1_pos : 0 < C_inv * (M : ℝ) + 1 := by linarith only [hCM_nn]
      have h2 : (C_inv * (M : ℝ) + 1) * ε ≤ 1 / (2 * (2 * (k : ℝ) - 1)) := by
        rw [le_div_iff₀ h2k_pos]
        have hmul := (le_div_iff₀ (mul_pos h2k_pos hCM1_pos)).mp hε_small
        linarith only [hmul]
      calc C_inv * (M : ℝ) * (ε ^ (2 * k - 1) * ε / (k : ℝ) ^ 2)
          ≤ (C_inv * (M : ℝ) + 1) * (ε ^ (2 * k - 1) * ε) := h1
        _ = ε ^ (2 * k - 1) * ((C_inv * (M : ℝ) + 1) * ε) := by ring
        _ ≤ ε ^ (2 * k - 1) * (1 / (2 * (2 * (k : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (le_of_lt hε_pos) _)
        _ = ε ^ (2 * k - 1) / (2 * (2 * (k : ℝ) - 1)) := by ring
    have hsplit : ε ^ (2 * k - 1) / (2 * (k : ℝ) - 1) - ε ^ (2 * k - 1) / (2 * (2 * (k : ℝ) - 1)) =
        ε ^ (2 * k - 1) / (2 * (2 * (k : ℝ) - 1)) := by
      field_simp [ne_of_gt h2k1]
      ring
    linarith only [hdenom_eq, hproj_ψ_sq, hterm_le, hsplit]
  have hdenom_pos : 0 < denom := by
    have h2k1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith only [this]
    exact lt_of_lt_of_le (div_pos (pow_pos hε_pos _) (mul_pos two_pos h2k1)) hdenom_lower
  let num : ℝ := ∫ x in (0 : ℝ)..1, (f x - g₀ x) * ψ x
  have hnum_lower : (1 / 4 : ℝ) * (ε ^ k / (k : ℝ)) ≤ num := by
    have hfg_quarter : ∀ x ∈ Set.Icc (0 : ℝ) ε, (1 / 4 : ℝ) ≤ f x - g₀ x := by
      intro x hx
      have hdist : dist x 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
        exact lt_of_le_of_lt hx.2 hε_lt_δ1
      have hclose := hδ₁ hdist
      rw [Real.dist_eq] at hclose
      linarith only [hfg₀_at0, (abs_lt.mp hclose).1]
    have hright : ∫ x in ε..1, (f x - g₀ x) * ψ x = 0 := by
      have : ∫ x in ε..1, (f x - g₀ x) * ψ x = ∫ _x in ε..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hε_le_1] at hx
        simp [hψ_zero_on x hx]
      rw [this, intervalIntegral.integral_zero]
    have hnum_eq : num = ∫ x in (0 : ℝ)..ε, (f x - g₀ x) * (ε - x) ^ (k - 1) := by
      dsimp only [num]
      have hmul_cont : Continuous (fun x => (f x - g₀ x) * ψ x) := Continuous.mul hfg₀_cont hψ_cont
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hmul_cont.intervalIntegrable 0 ε) (hmul_cont.intervalIntegrable ε 1), hright, add_zero]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (le_of_lt hε_pos)] at hx
      simp [ψ, truncNeg, hx.2]
    rw [hnum_eq]
    calc (1 / 4 : ℝ) * (ε ^ k / (k : ℝ))
        = ∫ x in (0 : ℝ)..ε, (1 / 4 : ℝ) * (ε - x) ^ (k - 1) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_left (fun x => x ^ (k - 1)) ε]
          simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
          have h1 : k - 1 + 1 = k := by omega
          rw [h1]
          congr 2
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          ring
      _ ≤ ∫ x in (0 : ℝ)..ε, (f x - g₀ x) * (ε - x) ^ (k - 1) := by
          have hc1 : Continuous (fun x : ℝ => (1 / 4 : ℝ) * (ε - x) ^ (k - 1)) :=
            Continuous.mul continuous_const ((continuous_const.sub continuous_id).pow (k - 1))
          have hc2 : Continuous (fun x : ℝ => (f x - g₀ x) * (ε - x) ^ (k - 1)) :=
            Continuous.mul hfg₀_cont ((continuous_const.sub continuous_id).pow (k - 1))
          refine intervalIntegral.integral_mono_on (le_of_lt hε_pos)
            (hc1.intervalIntegrable 0 ε) (hc2.intervalIntegrable 0 ε)
            fun x hx => mul_le_mul_of_nonneg_right (hfg_quarter x hx) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  have hnum_upper : num ≤ C_num * (ε ^ k / (k : ℝ)) := by
    have hfg_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - g₀ x| ≤ C_num := by
      intro x hx
      have hf_le : |f x| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) n)]
        exact pow_le_one₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1])
      have hrhs_f1 : ∀ u : Fin M, |rhs f u| ≤ 1 := by
        intro u
        calc |∫ y in (0 : ℝ)..1, f y * b u y|
            ≤ ∫ y in (0 : ℝ)..1, |f y * b u y| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ _y in (0 : ℝ)..1, (1 : ℝ) := by
              refine intervalIntegral.integral_mono_on (by norm_num)
                ((hf_smooth.continuous.mul (hb_cont u)).abs.intervalIntegrable 0 1)
                (continuous_const.intervalIntegrable 0 1) fun y hy => ?_
              rw [abs_mul]
              have hfy : |f y| ≤ 1 := by
                rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hy.2) n)]
                exact pow_le_one₀ (sub_nonneg.mpr hy.2) (by linarith [hy.1])
              exact mul_le_one₀ hfy (abs_nonneg _) (splineBasis_abs_le_one hk ht₀ u hy)
          _ = 1 := by simp
      have hg0_le : |g₀ x| ≤ C_inv * (M : ℝ) := by
        calc |∑ u : Fin M, pCoeff f u * b u x|
            ≤ ∑ u : Fin M, |pCoeff f u * b u x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _u : Fin M, C_inv := by
              refine Finset.sum_le_sum fun u _ => ?_
              rw [abs_mul]
              calc |pCoeff f u| * |b u x|
                  ≤ (C_inv * 1) * 1 := mul_le_mul (hGinv_bound f 1 hrhs_f1 zero_le_one u)
                    (splineBasis_abs_le_one hk ht₀ u hx) (abs_nonneg _) (by positivity)
                _ = C_inv := by ring
          _ = C_inv * (M : ℝ) := by simp [mul_comm]
      calc |f x - g₀ x| ≤ |f x| + |g₀ x| := abs_sub _ _
        _ ≤ 1 + C_inv * (M : ℝ) := add_le_add hf_le hg0_le
    calc num ≤ |num| := le_abs_self _
      _ ≤ ∫ x in (0 : ℝ)..1, |(f x - g₀ x) * ψ x| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ x in (0 : ℝ)..1, C_num * ψ x := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            ((hfg₀_cont.mul hψ_cont).abs.intervalIntegrable 0 1)
            ((continuous_const.mul hψ_cont).intervalIntegrable 0 1) fun x hx => ?_
          have hψ_nn : 0 ≤ ψ x := by
            unfold ψ truncNeg
            split_ifs with hle
            · exact pow_nonneg (sub_nonneg.mpr hle) _
            · exact le_refl 0
          rw [abs_mul, abs_of_nonneg hψ_nn]
          exact mul_le_mul_of_nonneg_right (hfg_bound x hx) hψ_nn
      _ = C_num * (ε ^ k / (k : ℝ)) := by
          rw [intervalIntegral.integral_const_mul]
          congr 1
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hψ_cont.intervalIntegrable 0 ε) (hψ_cont.intervalIntegrable ε 1)]
          have hright : ∫ x in ε..1, ψ x = 0 := by
            have : ∫ x in ε..1, ψ x = ∫ _x in ε..1, (0 : ℝ) := by
              refine intervalIntegral.integral_congr fun x hx => ?_
              rw [Set.uIcc_of_le hε_le_1] at hx
              exact hψ_zero_on x hx
            rw [this, intervalIntegral.integral_zero]
          rw [hright, add_zero]
          have hleft : ∫ x in (0 : ℝ)..ε, ψ x = ∫ x in (0 : ℝ)..ε, (ε - x) ^ (k - 1) := by
            refine intervalIntegral.integral_congr fun x hx => ?_
            rw [Set.uIcc_of_le (le_of_lt hε_pos)] at hx
            simp [ψ, truncNeg, hx.2]
          rw [hleft, intervalIntegral.integral_comp_sub_left (fun x => x ^ (k - 1)) ε]
          simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
          have h1 : k - 1 + 1 = k := by omega
          rw [h1]
          congr 1
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          ring
  let α : ℝ := num / denom
  have hα_lower : ((2 * (k : ℝ) - 1) / (4 * (k : ℝ))) * (ε ^ (k - 1))⁻¹ ≤ α := by
    have h2k1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith only [this]
    have hpow : ε ^ (2 * k - 1) = ε ^ k * ε ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    have hnum_nn : 0 ≤ num := le_trans
      (mul_nonneg (by norm_num) (div_nonneg (pow_nonneg (le_of_lt hε_pos) _) (Nat.cast_nonneg _)))
      hnum_lower
    calc ((2 * (k : ℝ) - 1) / (4 * (k : ℝ))) * (ε ^ (k - 1))⁻¹
        = ((1 / 4 : ℝ) * (ε ^ k / (k : ℝ))) / (ε ^ (2 * k - 1) / (2 * (k : ℝ) - 1)) := by
          rw [hpow]; field_simp [ne_of_gt hε_pos, ne_of_gt h2k1]
      _ ≤ num / denom :=
          div_le_div₀ hnum_nn hnum_lower hdenom_pos hdenom_upper
  have hα_upper : α ≤ (2 * (2 * (k : ℝ) - 1) * C_num / (k : ℝ)) * (ε ^ (k - 1))⁻¹ := by
    have h2k1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith only [this]
    have hpow : ε ^ (2 * k - 1) = ε ^ k * ε ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    have htop_nn : 0 ≤ C_num * (ε ^ k / (k : ℝ)) :=
      mul_nonneg (le_of_lt hC_num_pos) (div_nonneg (pow_nonneg (le_of_lt hε_pos) _) (Nat.cast_nonneg _))
    have hbot_pos : 0 < ε ^ (2 * k - 1) / (2 * (2 * (k : ℝ) - 1)) :=
      div_pos (pow_pos hε_pos _) (mul_pos two_pos h2k1)
    calc num / denom
        ≤ (C_num * (ε ^ k / (k : ℝ))) / (ε ^ (2 * k - 1) / (2 * (2 * (k : ℝ) - 1))) :=
          div_le_div₀ htop_nn hnum_upper hbot_pos hdenom_lower
      _ = (2 * (2 * (k : ℝ) - 1) * C_num / (k : ℝ)) * (ε ^ (k - 1))⁻¹ := by
          rw [hpow]; field_simp [ne_of_gt hε_pos, ne_of_gt h2k1]
  have hα_nonneg : 0 ≤ α := div_nonneg
    (le_trans (mul_nonneg (by norm_num) (div_nonneg (pow_nonneg (le_of_lt hε_pos) _) (Nat.cast_nonneg _))) hnum_lower)
    (le_of_lt hdenom_pos)
  let gε : ℝ → ℝ := fun x => g₀ x + α * (ψ x - proj₀ ψ x)
  have hgε_spline : IsSpline k tε gε := by
    have hg0_s := hspline_sub g₀ (hproj₀_spline f)
    have hpψ_s := hspline_sub (proj₀ ψ) (hproj₀_spline ψ)
    refine ⟨hg0_s.1.add (contDiffOn_const.mul (hψ_spline.1.sub hpψ_s.1)), fun j => ?_⟩
    obtain ⟨p1, hp1d, hp1e⟩ := hg0_s.2 j
    obtain ⟨p2, hp2d, hp2e⟩ := hψ_spline.2 j
    obtain ⟨p3, hp3d, hp3e⟩ := hpψ_s.2 j
    refine ⟨p1 + Polynomial.C α * (p2 - p3), ?_, fun x hx => ?_⟩
    · refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt hp1d ?_)
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
        (lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hp2d hp3d))
    · simp [gε, hp1e x hx, hp2e x hx, hp3e x hx]
  have hgε_proj : IsL2SplineProj k tε f gε := by
    refine ⟨hgε_spline, fun s hs => ?_⟩
    obtain ⟨p0, hp0d, hp0e⟩ := hs.2 ⟨0, Nat.succ_pos N⟩
    obtain ⟨p1, hp1d, hp1e⟩ := hs.2 ⟨1, by omega⟩
    have hglue := poly_sub_eq_C_mul_sub_pow hk (le_refl 0) hε_pos hε_lt_t1
      (ht₀.2.2.2 ▸ ht₀.2.1.monotone (Fin.le_last _)) hs.1 hp0d hp1d
      (fun x hx => hp0e x (by simpa [tε] using hx))
      (fun x hx => hp1e x (by
        have h1 : tε (⟨1, by omega⟩ : Fin (N + 1)).castSucc = ε := by simp [tε]
        have h2 : tε (⟨1, by omega⟩ : Fin (N + 1)).succ = t₀ ⟨1, by omega⟩ := by simp [tε]
        rw [h1, h2]; exact hx))
    obtain ⟨γ, hγ⟩ := hglue
    let β : ℝ := -((-1 : ℝ) ^ (k - 1) * γ)
    let s₀ : ℝ → ℝ := fun x => s x - β * ψ x
    have hs₀_spline : IsSpline k t₀ s₀ := by
      refine ⟨hs.1.sub (contDiffOn_const.mul hψ_spline.1), fun j => ?_⟩
      by_cases hj : j.1 = 0
      · refine ⟨p1, hp1d, fun x hx => ?_⟩
        have hj0 : j.castSucc = 0 := Fin.ext (by simp [hj])
        have hj1 : j.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hj])
        have hx0 : 0 ≤ x := by have := hx.1; rw [hj0, ht₀.2.2.1] at this; exact this
        have hxt1 : x ≤ t₀ ⟨1, by omega⟩ := by have := hx.2; rw [hj1] at this; exact this
        by_cases hxε : x ≤ ε
        · have hsx : s x = p0.eval x := hp0e x ⟨by simpa [tε] using hx0, by simpa [tε] using hxε⟩
          have hdiff : p1.eval x - p0.eval x = γ * (x - ε) ^ (k - 1) := by
            have := congrArg (fun P => P.eval x) hγ
            simpa using this
          have hpow_neg : (ε - x) ^ (k - 1) = (-1 : ℝ) ^ (k - 1) * (x - ε) ^ (k - 1) := by
            rw [← mul_pow]; congr 1; ring
          have hneg1 : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1) = 1 := by
            rw [← mul_pow]; norm_num
          simp only [s₀, hsx, ψ, truncNeg, if_pos hxε, β, hpow_neg]
          calc p0.eval x - -((-1 : ℝ) ^ (k - 1) * γ) * ((-1 : ℝ) ^ (k - 1) * (x - ε) ^ (k - 1))
              = p0.eval x + ((-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1)) * (γ * (x - ε) ^ (k - 1)) := by ring
            _ = p0.eval x + 1 * (p1.eval x - p0.eval x) := by rw [hneg1, ← hdiff]
            _ = p1.eval x := by ring
        · have hsx : s x = p1.eval x := hp1e x ⟨by simpa [tε] using le_of_not_ge hxε,
            by
              have h2 : tε (⟨1, by omega⟩ : Fin (N + 1)).succ = t₀ ⟨1, by omega⟩ := by simp [tε]
              rw [h2]; exact hxt1⟩
          simp [s₀, hsx, ψ, truncNeg, hxε]
      · obtain ⟨pj, hpjd, hpje⟩ := hs.2 ⟨j.1 + 1, by omega⟩
        refine ⟨pj, hpjd, fun x hx => ?_⟩
        have hge : t₀ ⟨1, by omega⟩ ≤ x :=
          (ht₀.2.1.monotone (show (⟨1, by omega⟩ : Fin (N + 1)) ≤ j.castSucc by
            simp [Fin.le_iff_val_le_val]; omega)).trans hx.1
        have hgt : ¬ (x ≤ ε) := not_le.mpr (lt_of_lt_of_le hε_lt_t1 hge)
        have hsx : s x = pj.eval x := hpje x ⟨by
          simp only [tε, Fin.val_castSucc, dif_neg (by omega : j.1 + 1 ≠ 0),
            dif_neg (by omega : j.1 + 1 ≠ 1)]
          exact hx.1, by
          simp only [tε, Fin.val_succ, dif_neg (by omega : j.1 + 2 ≠ 0),
            dif_neg (by omega : j.1 + 2 ≠ 1)]
          have hidx : (⟨j.1 + 2 - 1, by omega⟩ : Fin (N + 1)) = j.succ := Fin.ext (by simp)
          rw [hidx]; exact hx.2⟩
        simp [s₀, hsx, ψ, truncNeg, hgt]
    have hpψ_cont : Continuous (proj₀ ψ) :=
      continuous_finsetSum _ fun u _ => continuous_const.mul (hb_cont u)
    have hfg_cont : Continuous (fun x => f x - gε x) :=
      hf_smooth.continuous.sub ((continuous_finsetSum _ fun u _ => continuous_const.mul (hb_cont u)).add
        (continuous_const.mul (hψ_cont.sub hpψ_cont)))
    have hs₀_cont : ContinuousOn s₀ (Set.Icc (0 : ℝ) 1) := hs₀_spline.1.continuousOn
    have hsplit_int : ∫ x in (0 : ℝ)..1, (f x - gε x) * s x =
        (∫ x in (0 : ℝ)..1, (f x - gε x) * s₀ x) + β * (∫ x in (0 : ℝ)..1, (f x - gε x) * ψ x) := by
      have heq : (fun x => (f x - gε x) * s x) =
          fun x => (f x - gε x) * s₀ x + β * ((f x - gε x) * ψ x) := by
        ext x; simp only [s₀]; ring
      have hc1 : ContinuousOn (fun x => (f x - gε x) * s₀ x) (Set.Icc (0 : ℝ) 1) :=
        ContinuousOn.mul hfg_cont.continuousOn hs₀_cont
      have hc2 : Continuous (fun x => β * ((f x - gε x) * ψ x)) :=
        Continuous.mul continuous_const (Continuous.mul hfg_cont hψ_cont)
      rw [heq, intervalIntegral.integral_add
        (hc1.intervalIntegrable_of_Icc (by norm_num))
        (hc2.intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul]
    rw [hsplit_int]
    have horth_s0 : ∫ x in (0 : ℝ)..1, (f x - gε x) * s₀ x = 0 := by
      have heq : (fun x => (f x - gε x) * s₀ x) =
          fun x => (f x - g₀ x) * s₀ x - α * ((ψ x - proj₀ ψ x) * s₀ x) := by
        ext x; simp only [gε]; ring
      have hc1 : ContinuousOn (fun x => (f x - g₀ x) * s₀ x) (Set.Icc (0 : ℝ) 1) :=
        ContinuousOn.mul hfg₀_cont.continuousOn hs₀_cont
      have hc2 : ContinuousOn (fun x => α * ((ψ x - proj₀ ψ x) * s₀ x)) (Set.Icc (0 : ℝ) 1) :=
        ContinuousOn.mul continuousOn_const
          (ContinuousOn.mul (Continuous.sub hψ_cont hpψ_cont).continuousOn hs₀_cont)
      rw [heq, intervalIntegral.integral_sub
        (hc1.intervalIntegrable_of_Icc (by norm_num))
        (hc2.intervalIntegrable_of_Icc (by norm_num)),
        intervalIntegral.integral_const_mul,
        hproj₀_orth_spline f hf_smooth.continuous s₀ hs₀_spline,
        hproj₀_orth_spline ψ hψ_cont s₀ hs₀_spline]
      ring
    have horth_ψ : ∫ x in (0 : ℝ)..1, (f x - gε x) * ψ x = 0 := by
      have heq : (fun x => (f x - gε x) * ψ x) =
          fun x => (f x - g₀ x) * ψ x - α * ((ψ x - proj₀ ψ x) * ψ x) := by
        ext x; simp only [gε]; ring
      have hc1 : Continuous (fun x => (f x - g₀ x) * ψ x) := Continuous.mul hfg₀_cont hψ_cont
      have hc2 : Continuous (fun x => α * ((ψ x - proj₀ ψ x) * ψ x)) :=
        Continuous.mul continuous_const (Continuous.mul (Continuous.sub hψ_cont hpψ_cont) hψ_cont)
      rw [heq, intervalIntegral.integral_sub
        (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul]
      change num - (num / denom) * denom = 0
      rw [div_mul_cancel₀ _ (ne_of_gt hdenom_pos), sub_self]
    rw [horth_s0, horth_ψ, mul_zero, add_zero]
  let x₀ : ℝ := ε / 2
  have hx₀_mem : x₀ ∈ Set.Ioo (tε (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)).castSucc)
      (tε (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)).succ) := by
    simp only [tε, Fin.val_castSucc, Fin.val_succ, dif_pos rfl, dif_neg (by omega : (1 : ℕ) ≠ 0),
      dif_pos rfl]
    exact ⟨half_pos hε_pos, half_lt_self hε_pos⟩
  have hx₀_t1 : x₀ ∈ Set.Ioo (0 : ℝ) (t₀ ⟨1, by omega⟩) :=
    ⟨half_pos hε_pos, (half_lt_self hε_pos).trans hε_lt_t1⟩
  have hcd_proj : ∀ q : ℝ → ℝ, ContDiffAt ℝ ⊤ (proj₀ q) x₀ := by
    intro q
    have hev : proj₀ q =ᶠ[nhds x₀] fun y => ∑ i : Fin k, pCoeff q (Fin.castAdd (N - 1) i) * y ^ i.1 := by
      filter_upwards [Ioo_mem_nhds hx₀_t1.1 hx₀_t1.2] with y hy
      simp only [proj₀]
      rw [Fin.sum_univ_add]
      have htail : ∑ j : Fin (N - 1), pCoeff q (Fin.natAdd k j) * b (Fin.natAdd k j) y = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hle : y ≤ t₀ ⟨j.1 + 1, by omega⟩ :=
          (le_of_lt hy.2).trans (ht₀.2.1.monotone (show (⟨1, by omega⟩ : Fin (N + 1)) ≤ ⟨j.1 + 1, by omega⟩ by
            simp [Fin.le_iff_val_le_val]))
        have hidx : (Fin.natAdd k j).1 = k + j.1 := Fin.val_natAdd k j
        simp [b, splineBasis, hidx, show ¬ (k + j.1 < k) by omega, truncPos, hle]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [b, splineBasis, Fin.val_castAdd, i.2]
    exact (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i.1)).contDiffAt.congr_of_eventuallyEq hev
  have hcd_ψ : ContDiffAt ℝ ⊤ ψ x₀ := by
    have hev : ψ =ᶠ[nhds x₀] fun y => (ε - y) ^ (k - 1) := by
      filter_upwards [eventually_lt_nhds (half_lt_self hε_pos)] with y hy
      simp [ψ, truncNeg, le_of_lt hy]
    exact ((contDiff_const.sub contDiff_id).pow (k - 1)).contDiffAt.congr_of_eventuallyEq hev
  have hderiv_ψ : iteratedDeriv r ψ x₀ =
      (-1 : ℝ) ^ r * ((k - 1).descFactorial r : ℝ) * (ε / 2) ^ (k - 1 - r) := by
    have hev : ψ =ᶠ[nhds x₀] fun y => (ε - y) ^ (k - 1) := by
      filter_upwards [eventually_lt_nhds (half_lt_self hε_pos)] with y hy
      simp [ψ, truncNeg, le_of_lt hy]
    rw [hev.iteratedDeriv_eq r, iteratedDeriv_const_sub_pow]
    have hsub : ε - x₀ = ε / 2 := by dsimp only [x₀]; ring
    rw [hsub]
  have hderiv_gε : iteratedDeriv r gε x₀ =
      iteratedDeriv r g₀ x₀ + α * (iteratedDeriv r ψ x₀ - iteratedDeriv r (proj₀ ψ) x₀) := by
    have hcd2 : ContDiffAt ℝ ⊤ (fun y => α * (ψ - proj₀ ψ) y) x₀ :=
      contDiffAt_const.mul (hcd_ψ.sub (hcd_proj ψ))
    have h1 : iteratedDeriv r gε x₀ =
        iteratedDeriv r g₀ x₀ + iteratedDeriv r (fun y => α * (ψ - proj₀ ψ) y) x₀ :=
      iteratedDeriv_add ((hcd_proj f).of_le le_top) (hcd2.of_le le_top)
    rw [h1, iteratedDeriv_const_mul_field, iteratedDeriv_sub (hcd_ψ.of_le le_top) ((hcd_proj ψ).of_le le_top)]
  have hmain_term : c_lead / ε ^ r ≤ |α * iteratedDeriv r ψ x₀| := by
    rw [hderiv_ψ, abs_mul, abs_of_nonneg hα_nonneg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((k - 1).descFactorial r)), abs_pow,
      abs_of_nonneg (le_of_lt (half_pos hε_pos))]
    have hpow_half : (ε / 2) ^ (k - 1 - r) = (1 / 2 : ℝ) ^ (k - 1 - r) * ε ^ (k - 1 - r) := by
      rw [← mul_pow]; congr 1; ring
    rw [hpow_half]
    have hpow_cancel : (ε ^ (k - 1))⁻¹ * ε ^ (k - 1 - r) = (ε ^ r)⁻¹ := by
      have hpow_k : ε ^ (k - 1) = ε ^ (k - 1 - r) * ε ^ r := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_k]
      field_simp [ne_of_gt hε_pos]
    have hfac_nn : 0 ≤ ((k - 1).descFactorial r : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 - r) * ε ^ (k - 1 - r)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (le_of_lt hε_pos) _))
    calc c_lead / ε ^ r
        = ((2 * (k : ℝ) - 1) / (4 * (k : ℝ))) * (ε ^ (k - 1))⁻¹ *
            (((k - 1).descFactorial r : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 - r) * ε ^ (k - 1 - r))) := by
          dsimp only [c_lead]
          rw [div_eq_mul_inv, ← hpow_cancel]; ring
      _ ≤ α * (((k - 1).descFactorial r : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 - r) * ε ^ (k - 1 - r))) :=
          mul_le_mul_of_nonneg_right hα_lower hfac_nn
  have hrem_g0 : |iteratedDeriv r g₀ x₀| ≤ (k : ℝ) * (k.factorial : ℝ) * B₀ :=
    hproj₀_deriv_bound f B₀ hB₀ hB₀_nonneg x₀ hx₀_t1
  have h2k1_nn : 0 ≤ 2 * (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith only [this]
  have hfac_coeff_nn : 0 ≤ (2 * (2 * (k : ℝ) - 1) * C_num / (k : ℝ)) *
      ((k : ℝ) * (k.factorial : ℝ) * (C_inv / (k : ℝ))) :=
    mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2k1_nn) (le_of_lt hC_num_pos)) (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (div_nonneg hC_inv_nonneg (Nat.cast_nonneg _)))
  have hrem_pψ : |α * iteratedDeriv r (proj₀ ψ) x₀| ≤
      (2 * (2 * (k : ℝ) - 1) * C_num / (k : ℝ)) * ((k : ℝ) * (k.factorial : ℝ) * (C_inv / (k : ℝ))) := by
    rw [abs_mul, abs_of_nonneg hα_nonneg]
    have hBψ_nn : 0 ≤ C_inv * (ε ^ k / (k : ℝ)) :=
      mul_nonneg hC_inv_nonneg (div_nonneg (pow_nonneg (le_of_lt hε_pos) _) (Nat.cast_nonneg _))
    have hp1 := hproj₀_deriv_bound ψ (C_inv * (ε ^ k / (k : ℝ))) hpCoeff_ψ hBψ_nn x₀ hx₀_t1
    have hpow : (ε ^ (k - 1))⁻¹ * ε ^ k = ε := by
      have hpow_k : ε ^ k = ε ^ (k - 1) * ε := by
        rw [← pow_succ]; congr 1; omega
      rw [hpow_k]
      field_simp [ne_of_gt hε_pos]
    have hα_hi_nn : 0 ≤ (2 * (2 * (k : ℝ) - 1) * C_num / (k : ℝ)) * (ε ^ (k - 1))⁻¹ :=
      mul_nonneg
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2k1_nn) (le_of_lt hC_num_pos)) (Nat.cast_nonneg _))
        (inv_nonneg.mpr (pow_nonneg (le_of_lt hε_pos) _))
    calc α * |iteratedDeriv r (proj₀ ψ) x₀|
        ≤ ((2 * (2 * (k : ℝ) - 1) * C_num / (k : ℝ)) * (ε ^ (k - 1))⁻¹) *
            ((k : ℝ) * (k.factorial : ℝ) * (C_inv * (ε ^ k / (k : ℝ)))) :=
          mul_le_mul hα_upper hp1 (abs_nonneg _) hα_hi_nn
      _ = ((2 * (2 * (k : ℝ) - 1) * C_num / (k : ℝ)) * ((k : ℝ) * (k.factorial : ℝ) * (C_inv / (k : ℝ)))) *
            ((ε ^ (k - 1))⁻¹ * ε ^ k) := by ring
      _ ≤ ((2 * (2 * (k : ℝ) - 1) * C_num / (k : ℝ)) * ((k : ℝ) * (k.factorial : ℝ) * (C_inv / (k : ℝ)))) * 1 := by
          rw [hpow]
          exact mul_le_mul_of_nonneg_left hε_le_1 hfac_coeff_nn
      _ = _ := mul_one _
  have hrem_f : |iteratedDeriv r f x₀| ≤ (n.descFactorial r : ℝ) :=
    hf_deriv r x₀ ⟨le_of_lt hx₀_t1.1, (le_of_lt hx₀_t1.2).trans (ht₀.2.2.2 ▸ ht₀.2.1.monotone (Fin.le_last _))⟩
  have hbig : |M_bound| + C_err < c_lead / ε ^ r := by
    have hε_r_le : ε ^ r ≤ ε := by
      have h1 : ε ^ r ≤ ε ^ 1 := pow_le_pow_of_le_one (le_of_lt hε_pos) hε_le_1 hr1
      simpa using h1
    have hε_lt : ε < c_lead / (|M_bound| + C_err + 1) :=
      lt_of_lt_of_le hε_lt_cap ((min_le_right _ _).trans (min_le_right _ _))
    have hCerr_nn : 0 ≤ C_err := by
      dsimp only [C_err]
      have h1 : 0 ≤ (k : ℝ) * (k.factorial : ℝ) * B₀ :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB₀_nonneg
      have h2 : 0 ≤ (n.descFactorial r : ℝ) := Nat.cast_nonneg _
      linarith only [h1, h2, hfac_coeff_nn]
    have hpos_den : 0 < |M_bound| + C_err + 1 := by
      linarith only [abs_nonneg M_bound, hCerr_nn]
    have h1 : |M_bound| + C_err + 1 < c_lead / ε := by
      rw [lt_div_iff₀ hε_pos]
      have hmul := (lt_div_iff₀ hpos_den).mp hε_lt
      linarith only [hmul]
    have h2 : c_lead / ε ≤ c_lead / ε ^ r :=
      div_le_div_of_nonneg_left (le_of_lt hc_lead_pos) (pow_pos hε_pos r) hε_r_le
    linarith only [h1, h2]
  have hderiv_fg : iteratedDeriv r (fun z => f z - gε z) x₀ =
      iteratedDeriv r f x₀ - iteratedDeriv r gε x₀ := by
    have hcd_gε : ContDiffAt ℝ ⊤ gε x₀ :=
      (hcd_proj f).add (contDiffAt_const.mul (hcd_ψ.sub (hcd_proj ψ)))
    exact iteratedDeriv_sub (hf_smooth.contDiffAt.of_le le_top) (hcd_gε.of_le le_top)
  have hgε_gt : M_bound < |iteratedDeriv r gε x₀| := by
    rw [hderiv_gε]
    have htri : |α * iteratedDeriv r ψ x₀| ≤
        |iteratedDeriv r g₀ x₀ + α * (iteratedDeriv r ψ x₀ - iteratedDeriv r (proj₀ ψ) x₀)| +
        |iteratedDeriv r g₀ x₀| + |α * iteratedDeriv r (proj₀ ψ) x₀| := by
      have hdecomp : α * iteratedDeriv r ψ x₀ =
          (iteratedDeriv r g₀ x₀ + α * (iteratedDeriv r ψ x₀ - iteratedDeriv r (proj₀ ψ) x₀)) -
          iteratedDeriv r g₀ x₀ + α * iteratedDeriv r (proj₀ ψ) x₀ := by ring
      calc |α * iteratedDeriv r ψ x₀|
          = |(iteratedDeriv r g₀ x₀ + α * (iteratedDeriv r ψ x₀ - iteratedDeriv r (proj₀ ψ) x₀)) -
              iteratedDeriv r g₀ x₀ + α * iteratedDeriv r (proj₀ ψ) x₀| := by rw [← hdecomp]
        _ ≤ |(iteratedDeriv r g₀ x₀ + α * (iteratedDeriv r ψ x₀ - iteratedDeriv r (proj₀ ψ) x₀)) -
              iteratedDeriv r g₀ x₀| + |α * iteratedDeriv r (proj₀ ψ) x₀| := abs_add_le _ _
        _ ≤ |iteratedDeriv r g₀ x₀ + α * (iteratedDeriv r ψ x₀ - iteratedDeriv r (proj₀ ψ) x₀)| +
              |iteratedDeriv r g₀ x₀| + |α * iteratedDeriv r (proj₀ ψ) x₀| := by
            linarith only [abs_sub (iteratedDeriv r g₀ x₀ + α * (iteratedDeriv r ψ x₀ - iteratedDeriv r (proj₀ ψ) x₀))
              (iteratedDeriv r g₀ x₀)]
    have hCerr : |iteratedDeriv r g₀ x₀| + |α * iteratedDeriv r (proj₀ ψ) x₀| ≤ C_err := by
      dsimp only [C_err]
      linarith only [hrem_g0, hrem_pψ, Nat.cast_nonneg (α := ℝ) (n.descFactorial r)]
    linarith only [le_abs_self M_bound, hbig, hmain_term, htri, hCerr]
  have hfgε_gt : M_bound < |iteratedDeriv r (fun z => f z - gε z) x₀| := by
    rw [hderiv_fg]
    have htri : |iteratedDeriv r gε x₀| ≤
        |iteratedDeriv r f x₀ - iteratedDeriv r gε x₀| + |iteratedDeriv r f x₀| := by
      have h1 := abs_sub (iteratedDeriv r f x₀) (iteratedDeriv r f x₀ - iteratedDeriv r gε x₀)
      have heq : iteratedDeriv r f x₀ - (iteratedDeriv r f x₀ - iteratedDeriv r gε x₀) =
          iteratedDeriv r gε x₀ := by ring
      rw [heq] at h1
      linarith only [h1]
    have htri2 : |α * iteratedDeriv r ψ x₀| ≤
        |iteratedDeriv r gε x₀| + |iteratedDeriv r g₀ x₀| + |α * iteratedDeriv r (proj₀ ψ) x₀| := by
      rw [hderiv_gε]
      have hdecomp : α * iteratedDeriv r ψ x₀ =
          (iteratedDeriv r g₀ x₀ + α * (iteratedDeriv r ψ x₀ - iteratedDeriv r (proj₀ ψ) x₀)) -
          iteratedDeriv r g₀ x₀ + α * iteratedDeriv r (proj₀ ψ) x₀ := by ring
      calc |α * iteratedDeriv r ψ x₀|
          = |(iteratedDeriv r g₀ x₀ + α * (iteratedDeriv r ψ x₀ - iteratedDeriv r (proj₀ ψ) x₀)) -
              iteratedDeriv r g₀ x₀ + α * iteratedDeriv r (proj₀ ψ) x₀| := by rw [← hdecomp]
        _ ≤ |(iteratedDeriv r g₀ x₀ + α * (iteratedDeriv r ψ x₀ - iteratedDeriv r (proj₀ ψ) x₀)) -
              iteratedDeriv r g₀ x₀| + |α * iteratedDeriv r (proj₀ ψ) x₀| := abs_add_le _ _
        _ ≤ |iteratedDeriv r g₀ x₀ + α * (iteratedDeriv r ψ x₀ - iteratedDeriv r (proj₀ ψ) x₀)| +
              |iteratedDeriv r g₀ x₀| + |α * iteratedDeriv r (proj₀ ψ) x₀| := by
            linarith only [abs_sub (iteratedDeriv r g₀ x₀ + α * (iteratedDeriv r ψ x₀ - iteratedDeriv r (proj₀ ψ) x₀))
              (iteratedDeriv r g₀ x₀)]
    dsimp only [C_err] at hbig
    linarith only [le_abs_self M_bound, hbig, hmain_term, htri, htri2, hrem_g0, hrem_pψ, hrem_f]
  exact ⟨N + 1, tε, gε, ⟨0, Nat.succ_pos N⟩, x₀, htε, htε_mesh, hgε_proj, hx₀_mem, hgε_gt, hfgε_gt⟩

end OMA.P_mo_342371

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342371.main) := by
  rintro ⟨k, r, hk, hr1, hrk, hbound | hrate⟩
  · obtain ⟨C, hC⟩ := hbound
    obtain ⟨f, B_r, _, hf, hBr0, _, hBr, _, hblow⟩ :=
      OMA.P_mo_342371.blowup_for_mesh hk hr1 hrk one_pos
    obtain ⟨m, t, g, j, x, ht, _, hproj, hx, hgt, _⟩ := hblow (C * B_r)
    have hle := hC m t ht f g hf hproj B_r hBr0 hBr j x hx
    linarith
  · obtain ⟨ω, δ, hδ, hω⟩ := hrate
    let h : ℝ := min δ 1
    have hh_pos : 0 < h := lt_min hδ one_pos
    have hh_le : h ≤ δ := min_le_left δ 1
    obtain ⟨f, _, B_k, hf, _, hBk0, _, hBk, hblow⟩ :=
      OMA.P_mo_342371.blowup_for_mesh hk hr1 hrk hh_pos
    obtain ⟨m, t, g, j, x, ht, hmesh, hproj, hx, _, hgt⟩ := hblow (ω h * B_k)
    have hle := hω h hh_pos hh_le m t ht hmesh f g hf hproj B_k hBk0 hBk j x hx
    linarith
