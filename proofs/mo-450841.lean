import OMAStatements.S_mo_450841
import Mathlib

open Real MeasureTheory OMA.S_mo_450841
open scoped Matrix

private lemma psd_zero_implies_mulVec_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hpsd : M.PosSemidef) (w : Fin n → ℝ) (hw : dotProduct w (M.mulVec w) = 0) :
    M.mulVec w = 0 := by
  have hsym : M.IsHermitian := hpsd.1
  have hnn : ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (M.mulVec x) := by
    intro x
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
  have hcross_zero : ∀ u : Fin n → ℝ, dotProduct u (M.mulVec w) = 0 := by
    intro u
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * dotProduct u (M.mulVec w) +
        t ^ 2 * dotProduct u (M.mulVec u) := by
      intro t
      have h0 : 0 ≤ dotProduct (w + t • u) (M.mulVec (w + t • u)) := hnn (w + t • u)
      have hsym_eq : dotProduct w (M.mulVec u) = dotProduct u (M.mulVec w) := by
        have hMT : ∀ i j, M j i = M i j := fun i j => by
          have := congr_fun (congr_fun hsym i) j
          simpa [Matrix.conjTranspose_apply] using this
        calc dotProduct w (M.mulVec u)
            = ∑ i, ∑ j, w i * (M i j * u j) := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
          _ = ∑ j, ∑ i, u j * (M j i * w i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              rw [hMT i j]; ring
          _ = dotProduct u (M.mulVec w) := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      have hexp : dotProduct (w + t • u) (M.mulVec (w + t • u)) =
          dotProduct w (M.mulVec w) + 2 * t * dotProduct u (M.mulVec w) +
          t ^ 2 * dotProduct u (M.mulVec u) := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [hsym_eq]; ring
      linarith [h0, hexp, hw]
    by_contra hne
    set a := dotProduct u (M.mulVec w)
    set b := dotProduct u (M.mulVec u)
    have hb_nn : 0 ≤ b := hnn u
    have hneg := hquad (-a / (b + 1))
    have hbp : 0 < b + 1 := by linarith
    have hsq : 0 < a ^ 2 := sq_pos_of_ne_zero hne
    have hcalc : 2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b =
        -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by field_simp [hbp.ne']; ring
    rw [hcalc] at hneg
    have hpos : 0 < a ^ 2 * (b + 2) / (b + 1) ^ 2 := by positivity
    rw [neg_div] at hneg; linarith
  have hself := hcross_zero (M.mulVec w)
  have hsum : ∑ i : Fin n, (M.mulVec w i) ^ 2 = 0 := by
    rw [dotProduct] at hself
    convert hself using 1
    exact Finset.sum_congr rfl fun i _ => by ring
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (M.mulVec w j))).mp hsum i
    (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hi

private lemma ibp_periodic_sq (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hper : ∀ x : ℝ, g (x + 2 * Real.pi) = g x) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), g x * deriv (deriv g) x =
      -(∫ x in (0 : ℝ)..(2 * Real.pi), (deriv g x) ^ 2) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hd_diff : Differentiable ℝ (deriv g) :=
    (contDiff_succ_iff_deriv.mp hg).2.2.differentiable one_ne_zero
  have hg_diff : Differentiable ℝ g := hg1.differentiable one_ne_zero
  have hd_cont : Continuous (deriv g) := hg1.continuous_deriv le_rfl
  have hdd_cont : Continuous (deriv (deriv g)) :=
    (contDiff_succ_iff_deriv.mp hg).2.2.continuous_deriv le_rfl
  have hg_cont : Continuous g := hg.continuous
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t => g t * deriv g t) ((deriv g x) ^ 2 + g x * deriv (deriv g) x) x := by
    intro x
    exact ((hg_diff x).hasDerivAt.fun_mul (hd_diff x).hasDerivAt).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (((hd_cont.pow 2).add (hg_cont.mul hdd_cont)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  have hdp : deriv g (2 * Real.pi) = deriv g 0 := by
    have h1 : HasDerivAt (fun t => g (t + 2 * Real.pi)) (deriv g (0 + 2 * Real.pi)) 0 := by
      have h0 : HasDerivAt g (deriv g (0 + 2 * Real.pi)) (0 + 2 * Real.pi) :=
        (hg_diff (0 + 2 * Real.pi)).hasDerivAt
      have h1 : HasDerivAt (fun t : ℝ => t + 2 * Real.pi) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).add_const (2 * Real.pi)
      have hc := h0.comp (0 : ℝ) h1
      simpa [Function.comp_def] using hc
    have h2 : (fun t => g (t + 2 * Real.pi)) = g := funext hper
    rw [h2] at h1
    simpa [zero_add] using h1.unique (hg_diff 0).hasDerivAt
  have hbd : g (2 * Real.pi) * deriv g (2 * Real.pi) - g 0 * deriv g 0 = 0 := by
    have h0 : g (2 * Real.pi) = g 0 := by simpa using hper 0
    rw [h0, hdp, sub_self]
  rw [hbd] at hftc
  have hadd : ∫ x in (0 : ℝ)..(2 * Real.pi), ((deriv g x) ^ 2 + g x * deriv (deriv g) x) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), (deriv g x) ^ 2) +
      (∫ x in (0 : ℝ)..(2 * Real.pi), g x * deriv (deriv g) x) :=
    intervalIntegral.integral_add
      (f := fun x => (deriv g x) ^ 2) (g := fun x => g x * deriv (deriv g) x)
      ((hd_cont.pow 2).intervalIntegrable 0 (2 * Real.pi))
      ((hg_cont.mul hdd_cont).intervalIntegrable 0 (2 * Real.pi))
  linarith

private lemma zero_of_nonneg_double_integral (F : ℝ × ℝ → ℝ) (hcont : Continuous F)
    (hnn : ∀ p, 0 ≤ F p)
    (hint : (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), F (x, y)) = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi), F (x, y) = 0 := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let G : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..(2 * Real.pi), F (x, y)
  have hG_cont : Continuous G := by
    have hi : ∀ x : ℝ, G x = ∫ y in (0 : ℝ)..(2 * Real.pi), F (x, y) := fun _ => rfl
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun x y => F (x, y)) hcont 0 (2 * Real.pi)
  have hG_nn : ∀ x : ℝ, 0 ≤ G x :=
    fun x => intervalIntegral.integral_nonneg hpi fun y _ => hnn (x, y)
  have hzero_1d : ∀ (g : ℝ → ℝ), Continuous g → (∀ z, 0 ≤ g z) →
      (∫ z in (0 : ℝ)..(2 * Real.pi), g z) = 0 →
      ∀ z ∈ Set.Icc (0 : ℝ) (2 * Real.pi), g z = 0 := by
    intro g hgc hgnn hgi z hz
    by_contra hne
    have hpos : 0 < g z := lt_of_le_of_ne (hgnn z) (Ne.symm hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hgc.continuousAt.eventually (lt_mem_nhds (by linarith : g z / 2 < g z)))
    let a := max 0 (z - δ / 2)
    let b := min (2 * Real.pi) (z + δ / 2)
    have hab : a < b := by
      dsimp only [a, b]
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨by linarith [Real.pi_pos], by linarith [hz.2]⟩,
             ⟨by linarith [hz.1], by linarith⟩⟩
    have hge : (b - a) * (g z / 2) ≤ ∫ w in a..b, g w := by
      have := intervalIntegral.integral_mono_on (μ := volume) hab.le
        (continuous_const.intervalIntegrable a b) (hgc.intervalIntegrable a b)
        (fun w hw => by
          have hd : dist w z < δ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [le_trans (le_max_right 0 (z - δ / 2)) hw.1,
                                       le_trans hw.2 (min_le_right (2 * Real.pi) (z + δ / 2))]
          exact (hball hd).le)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using this
    have hsplit : ∫ w in (0 : ℝ)..(2 * Real.pi), g w =
        (∫ w in (0 : ℝ)..a, g w) + (∫ w in a..b, g w) +
        (∫ w in b..(2 * Real.pi), g w) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hgc.intervalIntegrable 0 a) (hgc.intervalIntegrable a b),
        intervalIntegral.integral_add_adjacent_intervals
        (hgc.intervalIntegrable 0 b) (hgc.intervalIntegrable b (2 * Real.pi))]
    have h1 : 0 ≤ ∫ w in (0 : ℝ)..a, g w :=
      intervalIntegral.integral_nonneg (le_max_left _ _) fun w _ => hgnn w
    have h3 : 0 ≤ ∫ w in b..(2 * Real.pi), g w :=
      intervalIntegral.integral_nonneg (min_le_left _ _) fun w _ => hgnn w
    linarith [mul_pos (sub_pos.mpr hab) (by linarith : 0 < g z / 2)]
  intro x hx y hy
  have hGx := hzero_1d G hG_cont hG_nn hint x hx
  exact hzero_1d (fun z => F (x, z))
    (hcont.comp (continuous_const.prodMk continuous_id)) (fun z => hnn (x, z)) hGx y hy

private lemma periodic_int_mul (f : ℝ → ℝ) (hf : ∀ t, f (t + 2 * Real.pi) = f t)
    (k : ℤ) (s : ℝ) : f (s + (k : ℝ) * (2 * Real.pi)) = f s := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : s + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (s + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [h1, hf, ih]
  | pred n ih =>
    have h1 : (s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
        s + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [← hf, h1, ih]

private lemma swap_double_Icc (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), F (x, y)) =
    ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), F (x, y) := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp_rw [intervalIntegral.integral_of_le hpi]
  have hi : Integrable (Function.uncurry fun x y => F (x, y))
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
       (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    rw [Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hi

theorem OMA.solution : type_of% @OMA.S_mo_450841.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Constant metric has zero Ricci curvature
    intro n g i j
    dsimp only
    simp only [deriv_const', sub_self, zero_add]
    have hj0 : ∀ a b c : Fin n, j a b c = 0 := fun _ _ _ => by simp [j, i]
    simp [hj0]
  · -- (2) Bochner integral rigidity
    intro n Ric B gradSq hpsd hgnn hsum hspan
    have hnn : ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (Ric.mulVec x) := fun x => by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
    have hg0 : ∀ a, gradSq a = 0 := fun a => by linarith [hgnn a, hnn (B a), hsum a]
    refine ⟨hg0, ?_⟩
    have hmul0 : ∀ a, Ric.mulVec (B a) = 0 := fun a =>
      psd_zero_implies_mulVec_zero Ric hpsd (B a) (by linarith [hg0 a, hsum a])
    have hmul_all : ∀ v : Fin n → ℝ, Ric.mulVec v = 0 := by
      intro v
      obtain ⟨c, rfl⟩ := hspan v
      rw [Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun a _ => by rw [Matrix.mulVec_smul, hmul0 a, smul_zero]
    ext i j
    have := congr_fun (hmul_all (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using this
  · -- (3) Conformal 2-torus rigidity
    intro u hu hpx hpy hK
    have hlap : ∀ p : ℝ × ℝ, lap2 u p = 0 := by
      intro p
      have h := hK p
      unfold confGaussCurv at h
      exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (Real.exp_ne_zero _))
    have hux_cont : Continuous (fun p : ℝ × ℝ => deriv (fun s => u (s, p.2)) p.1) := by
      have h1 : ∀ p : ℝ × ℝ, deriv (fun s => u (s, p.2)) p.1 = fderiv ℝ u p (1, 0) := by
        intro p
        exact ((hu.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
      simp_rw [h1]
      exact (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have huy_cont : Continuous (fun p : ℝ × ℝ => deriv (fun s => u (p.1, s)) p.2) := by
      have h1 : ∀ p : ℝ × ℝ, deriv (fun s => u (p.1, s)) p.2 = fderiv ℝ u p (0, 1) := by
        intro p
        exact ((hu.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
      simp_rw [h1]
      exact (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have huxx_cont : Continuous (fun p : ℝ × ℝ =>
        deriv (fun t => deriv (fun s => u (s, p.2)) t) p.1) := by
      have hdf : ContDiff ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ u p (1, 0)) :=
        ((contDiff_succ_iff_fderiv.mp hu).2.2).clm_apply contDiff_const
      have h1 : ∀ p : ℝ × ℝ,
          deriv (fun t => deriv (fun s => u (s, p.2)) t) p.1 =
          fderiv ℝ (fun q => fderiv ℝ u q (1, 0)) p (1, 0) := by
        intro p
        have heq : (fun t => deriv (fun s => u (s, p.2)) t) =
            fun t => fderiv ℝ u (t, p.2) (1, 0) := funext fun t =>
          ((hu.differentiable (by norm_num) (t, p.2)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t p.2))).deriv
        rw [heq]
        exact ((hdf.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
      simp_rw [h1]
      exact (hdf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have huyy_cont : Continuous (fun p : ℝ × ℝ =>
        deriv (fun t => deriv (fun s => u (p.1, s)) t) p.2) := by
      have hdf : ContDiff ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ u p (0, 1)) :=
        ((contDiff_succ_iff_fderiv.mp hu).2.2).clm_apply contDiff_const
      have h1 : ∀ p : ℝ × ℝ,
          deriv (fun t => deriv (fun s => u (p.1, s)) t) p.2 =
          fderiv ℝ (fun q => fderiv ℝ u q (0, 1)) p (0, 1) := by
        intro p
        have heq : (fun t => deriv (fun s => u (p.1, s)) t) =
            fun t => fderiv ℝ u (p.1, t) (0, 1) := funext fun t =>
          ((hu.differentiable (by norm_num) (p.1, t)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_const t p.1).prodMk (hasDerivAt_id t))).deriv
        rw [heq]
        exact ((hdf.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
      simp_rw [h1]
      exact (hdf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hint_x : ∀ y : ℝ,
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          u (x, y) * deriv (fun t => deriv (fun s => u (s, y)) t) x =
        -(∫ x in (0 : ℝ)..(2 * Real.pi), (deriv (fun s => u (s, y)) x) ^ 2) :=
      fun y => ibp_periodic_sq (fun x => u (x, y))
        (hu.comp (contDiff_id.prodMk contDiff_const)) (fun x => hpx x y)
    have hint_y : ∀ x : ℝ,
        ∫ y in (0 : ℝ)..(2 * Real.pi),
          u (x, y) * deriv (fun t => deriv (fun s => u (x, s)) t) y =
        -(∫ y in (0 : ℝ)..(2 * Real.pi), (deriv (fun s => u (x, s)) y) ^ 2) :=
      fun x => ibp_periodic_sq (fun y => u (x, y))
        (hu.comp (contDiff_const.prodMk contDiff_id)) (fun y => hpy x y)
    have hdouble :
        (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          (deriv (fun s => u (s, y)) x) ^ 2 + (deriv (fun s => u (x, s)) y) ^ 2) = 0 := by
      have hzero :
          (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
            u (x, y) * (deriv (fun t => deriv (fun s => u (s, y)) t) x +
                        deriv (fun t => deriv (fun s => u (x, s)) t) y)) = 0 := by
        have hz : ∀ x y, u (x, y) *
            (deriv (fun t => deriv (fun s => u (s, y)) t) x +
             deriv (fun t => deriv (fun s => u (x, s)) t) y) = 0 :=
          fun x y => by
            change u (x, y) * lap2 u (x, y) = 0
            rw [hlap (x, y), mul_zero]
        simp_rw [hz]; simp
      have hsplit1 :
          (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
            u (x, y) * (deriv (fun t => deriv (fun s => u (s, y)) t) x +
                        deriv (fun t => deriv (fun s => u (x, s)) t) y)) =
          (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
            u (x, y) * deriv (fun t => deriv (fun s => u (s, y)) t) x) +
          (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
            u (x, y) * deriv (fun t => deriv (fun s => u (x, s)) t) y) := by
        simp_rw [mul_add]
        have hi : ∀ x : ℝ,
            (∫ y in (0 : ℝ)..(2 * Real.pi),
              u (x, y) * deriv (fun t => deriv (fun s => u (s, y)) t) x +
              u (x, y) * deriv (fun t => deriv (fun s => u (x, s)) t) y) =
            (∫ y in (0 : ℝ)..(2 * Real.pi),
              u (x, y) * deriv (fun t => deriv (fun s => u (s, y)) t) x) +
            (∫ y in (0 : ℝ)..(2 * Real.pi),
              u (x, y) * deriv (fun t => deriv (fun s => u (x, s)) t) y) :=
          fun x => intervalIntegral.integral_add
            (((hu.continuous.mul huxx_cont).comp
              (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))
            (((hu.continuous.mul huyy_cont).comp
              (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))
        simp_rw [hi]
        exact intervalIntegral.integral_add
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (μ := (volume : Measure ℝ)) (f := fun x y => u (x, y) * deriv (fun t => deriv (fun s => u (s, y)) t) x)
            (hu.continuous.mul huxx_cont) 0 (2 * Real.pi)).intervalIntegrable 0 (2 * Real.pi))
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (μ := (volume : Measure ℝ)) (f := fun x y => u (x, y) * deriv (fun t => deriv (fun s => u (x, s)) t) y)
            (hu.continuous.mul huyy_cont) 0 (2 * Real.pi)).intervalIntegrable 0 (2 * Real.pi))
      have hterm1 :
          (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
            u (x, y) * deriv (fun t => deriv (fun s => u (s, y)) t) x) =
          -(∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
            (deriv (fun s => u (s, y)) x) ^ 2) := by
        rw [swap_double_Icc (fun p => u p * deriv (fun t => deriv (fun s => u (s, p.2)) t) p.1)
          (hu.continuous.mul huxx_cont)]
        simp_rw [hint_x, intervalIntegral.integral_neg]
        congr 1
        exact (swap_double_Icc (fun p => (deriv (fun s => u (s, p.2)) p.1) ^ 2)
          (hux_cont.pow 2)).symm
      have hterm2 :
          (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
            u (x, y) * deriv (fun t => deriv (fun s => u (x, s)) t) y) =
          -(∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
            (deriv (fun s => u (x, s)) y) ^ 2) := by
        simp_rw [hint_y, intervalIntegral.integral_neg]
      have hsplit2 :
          (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
            (deriv (fun s => u (s, y)) x) ^ 2 + (deriv (fun s => u (x, s)) y) ^ 2) =
          (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
            (deriv (fun s => u (s, y)) x) ^ 2) +
          (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
            (deriv (fun s => u (x, s)) y) ^ 2) := by
        have hi : ∀ x : ℝ,
            (∫ y in (0 : ℝ)..(2 * Real.pi),
              (deriv (fun s => u (s, y)) x) ^ 2 + (deriv (fun s => u (x, s)) y) ^ 2) =
            (∫ y in (0 : ℝ)..(2 * Real.pi), (deriv (fun s => u (s, y)) x) ^ 2) +
            (∫ y in (0 : ℝ)..(2 * Real.pi), (deriv (fun s => u (x, s)) y) ^ 2) :=
          fun x => intervalIntegral.integral_add
            (((hux_cont.pow 2).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))
            (((huy_cont.pow 2).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))
        simp_rw [hi]
        exact intervalIntegral.integral_add
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (μ := (volume : Measure ℝ)) (f := fun x y => (deriv (fun s => u (s, y)) x) ^ 2)
            (show Continuous (fun p : ℝ × ℝ => (deriv (fun s => u (s, p.2)) p.1) ^ 2) from
              hux_cont.pow 2) 0 (2 * Real.pi)).intervalIntegrable 0 (2 * Real.pi))
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (μ := (volume : Measure ℝ)) (f := fun x y => (deriv (fun s => u (x, s)) y) ^ 2)
            (show Continuous (fun p : ℝ × ℝ => (deriv (fun s => u (p.1, s)) p.2) ^ 2) from
              huy_cont.pow 2) 0 (2 * Real.pi)).intervalIntegrable 0 (2 * Real.pi))
      linarith
    have hgrad_icc := zero_of_nonneg_double_integral
      (fun p => (deriv (fun s => u (s, p.2)) p.1) ^ 2 + (deriv (fun s => u (p.1, s)) p.2) ^ 2)
      ((hux_cont.pow 2).add (huy_cont.pow 2))
      (fun p => add_nonneg (sq_nonneg _) (sq_nonneg _)) hdouble
    have hreduce : ∀ x y : ℝ,
        ∃ rx ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∃ ry ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∀ a b : ℝ, u (x + a, y + b) = u (rx + a, ry + b) := by
      intro x y
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      let mx : ℤ := ⌊x / (2 * Real.pi)⌋
      let my : ℤ := ⌊y / (2 * Real.pi)⌋
      refine ⟨x - mx * (2 * Real.pi),
        ⟨by nlinarith [(le_div_iff₀ h2pi).mp (Int.floor_le (x / (2 * Real.pi)))],
         by nlinarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))]⟩,
        y - my * (2 * Real.pi),
        ⟨by nlinarith [(le_div_iff₀ h2pi).mp (Int.floor_le (y / (2 * Real.pi)))],
         by nlinarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (y / (2 * Real.pi)))]⟩,
        fun a b => ?_⟩
      have hx' : x + a = (x - mx * (2 * Real.pi) + a) + (mx : ℝ) * (2 * Real.pi) := by ring
      have hy' : y + b = (y - my * (2 * Real.pi) + b) + (my : ℝ) * (2 * Real.pi) := by ring
      rw [hx', periodic_int_mul (fun t => u (t, y + b)) (fun t => hpx t (y + b)) mx,
          hy', periodic_int_mul (fun t => u (x - mx * (2 * Real.pi) + a, t))
            (fun t => hpy _ t) my]
    have hux_zero : ∀ x y : ℝ, deriv (fun s => u (s, y)) x = 0 := by
      intro x y
      obtain ⟨rx, hrx, ry, hry, heq⟩ := hreduce x y
      have hfun : (fun a => u (x + a, y)) = (fun a => u (rx + a, ry)) :=
        funext fun a => by simpa using heq a 0
      have hd1 : HasDerivAt (fun a => u (x + a, y)) (deriv (fun s => u (s, y)) x) 0 := by
        have h0 : HasDerivAt (fun s : ℝ => u (s, y)) (deriv (fun s => u (s, y)) x) (x + 0) := by
          have hd : DifferentiableAt ℝ (fun s : ℝ => u (s, y)) x :=
            (hu.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
          simpa using hd.hasDerivAt
        have h1 : HasDerivAt (fun a : ℝ => x + a) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add x
        simpa [Function.comp_def] using h0.comp (0 : ℝ) h1
      have hd2 : HasDerivAt (fun a => u (rx + a, ry)) (deriv (fun s => u (s, ry)) rx) 0 := by
        have h0 : HasDerivAt (fun s : ℝ => u (s, ry)) (deriv (fun s => u (s, ry)) rx) (rx + 0) := by
          have hd : DifferentiableAt ℝ (fun s : ℝ => u (s, ry)) rx :=
            (hu.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) rx
          simpa using hd.hasDerivAt
        have h1 : HasDerivAt (fun a : ℝ => rx + a) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add rx
        simpa [Function.comp_def] using h0.comp (0 : ℝ) h1
      rw [hfun] at hd1
      have heq_d := hd1.unique hd2
      have h0 := hgrad_icc rx hrx ry hry
      rw [heq_d]
      exact sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (deriv (fun s => u (s, ry)) rx),
                   sq_nonneg (deriv (fun s => u (rx, s)) ry)])
    have huy_zero : ∀ x y : ℝ, deriv (fun s => u (x, s)) y = 0 := by
      intro x y
      obtain ⟨rx, hrx, ry, hry, heq⟩ := hreduce x y
      have hfun : (fun b => u (x, y + b)) = (fun b => u (rx, ry + b)) :=
        funext fun b => by simpa using heq 0 b
      have hd1 : HasDerivAt (fun b => u (x, y + b)) (deriv (fun s => u (x, s)) y) 0 := by
        have h0 : HasDerivAt (fun s : ℝ => u (x, s)) (deriv (fun s => u (x, s)) y) (y + 0) := by
          have hd : DifferentiableAt ℝ (fun s : ℝ => u (x, s)) y :=
            (hu.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) y
          simpa using hd.hasDerivAt
        have h1 : HasDerivAt (fun b : ℝ => y + b) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add y
        simpa [Function.comp_def] using h0.comp (0 : ℝ) h1
      have hd2 : HasDerivAt (fun b => u (rx, ry + b)) (deriv (fun s => u (rx, s)) ry) 0 := by
        have h0 : HasDerivAt (fun s : ℝ => u (rx, s)) (deriv (fun s => u (rx, s)) ry) (ry + 0) := by
          have hd : DifferentiableAt ℝ (fun s : ℝ => u (rx, s)) ry :=
            (hu.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) ry
          simpa using hd.hasDerivAt
        have h1 : HasDerivAt (fun b : ℝ => ry + b) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add ry
        simpa [Function.comp_def] using h0.comp (0 : ℝ) h1
      rw [hfun] at hd1
      have heq_d := hd1.unique hd2
      have h0 := hgrad_icc rx hrx ry hry
      rw [heq_d]
      exact sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (deriv (fun s => u (s, ry)) rx),
                   sq_nonneg (deriv (fun s => u (rx, s)) ry)])
    intro p q
    exact (is_const_of_deriv_eq_zero
        ((hu.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num))
        (fun x => hux_zero x p.2) p.1 q.1).trans
      (is_const_of_deriv_eq_zero
        ((hu.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num))
        (fun y => huy_zero q.1 y) p.2 q.2)
  · -- (4) Splitting rank bound via volume packing
    intro n k d v hkd _hli ⟨δ, hδ, hsep⟩
    have hnk : n ≤ k := by
      by_contra hlt
      push Not at hlt
      set R : ℝ := ∑ i : Fin n, ‖v i‖
      have hR_nn : 0 ≤ R := Finset.sum_nonneg fun i _ => norm_nonneg _
      obtain ⟨M, hM⟩ := exists_nat_gt (((2 * R + δ) / δ) ^ k)
      have hM_pos : 0 < M := by
        by_contra h0
        push Not at h0
        have : M = 0 := Nat.eq_zero_of_le_zero h0
        subst this
        have : 0 < ((2 * R + δ) / δ) ^ k := by positivity
        linarith
      let S : Finset (Fin n → Fin M) := Finset.univ
      let pt : (Fin n → Fin M) → (Fin k → ℝ) := fun c => ∑ i : Fin n, ((c i).val : ℝ) • v i
      have hdisj : Set.PairwiseDisjoint (S : Set (Fin n → Fin M))
          (fun c => Metric.ball (pt c) (δ / 2)) := by
        intro c _ c' _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro y hy hy'
        rw [Metric.mem_ball] at hy hy'
        have hcd : (fun i : Fin n => ((c i).val : ℤ) - ((c' i).val : ℤ)) ≠ 0 := by
          intro h0
          apply hne
          ext i
          have hi : ((c i).val : ℤ) - ((c' i).val : ℤ) = 0 := congr_fun h0 i
          exact_mod_cast sub_eq_zero.mp hi
        have hdiff : pt c - pt c' =
            ∑ i : Fin n, ((((c i).val : ℤ) - ((c' i).val : ℤ) : ℤ) : ℝ) • v i := by
          dsimp only [pt]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast; rw [sub_smul]
        have hge : δ ≤ dist (pt c) (pt c') := by
          rw [dist_eq_norm, hdiff]; exact hsep _ hcd
        have hlt2 : dist (pt c) (pt c') < δ := by
          calc dist (pt c) (pt c') ≤ dist (pt c) y + dist y (pt c') := dist_triangle _ _ _
            _ = dist y (pt c) + dist y (pt c') := by rw [dist_comm (pt c) y]
            _ < δ / 2 + δ / 2 := add_lt_add hy hy'
            _ = δ := add_halves δ
        linarith
      let B : Set (Fin k → ℝ) := Metric.ball 0 ((M : ℝ) * R + δ / 2)
      have hsub : ⋃ c ∈ S, Metric.ball (pt c) (δ / 2) ⊆ B := by
        intro y hy
        simp only [Set.mem_iUnion, Metric.mem_ball] at hy
        obtain ⟨c, _, hc⟩ := hy
        change dist y 0 < (M : ℝ) * R + δ / 2
        rw [dist_zero_right]
        have hpt_norm : ‖pt c‖ ≤ (M : ℝ) * R := by
          calc ‖∑ i : Fin n, ((c i).val : ℝ) • v i‖
              ≤ ∑ i : Fin n, ‖((c i).val : ℝ) • v i‖ := norm_sum_le _ _
            _ = ∑ i : Fin n, ((c i).val : ℝ) * ‖v i‖ :=
                Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
            _ ≤ ∑ i : Fin n, (M : ℝ) * ‖v i‖ :=
                Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (c i).isLt.le) (norm_nonneg _)
            _ = (M : ℝ) * R := by rw [← Finset.mul_sum]
        calc ‖y‖ = ‖(y - pt c) + pt c‖ := by abel_nf
          _ ≤ ‖y - pt c‖ + ‖pt c‖ := norm_add_le _ _
          _ < δ / 2 + (M : ℝ) * R := add_lt_add_of_lt_of_le (by simpa [dist_eq_norm] using hc) hpt_norm
          _ = (M : ℝ) * R + δ / 2 := add_comm _ _
      have hvol_le : ∑ c ∈ S, volume (Metric.ball (pt c) (δ / 2)) ≤ volume B := by
        rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)]
        exact MeasureTheory.measure_mono hsub
      have hball_vol : ∀ (x : Fin k → ℝ) (r : ℝ), 0 < r →
          volume (Metric.ball x r) = ENNReal.ofReal ((2 * r) ^ k) := by
        intro x r hr
        rw [Real.volume_pi_ball x hr]
        simp [ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r)]
      rw [hball_vol 0 ((M : ℝ) * R + δ / 2) (by positivity)] at hvol_le
      have hsum_vol : ∑ c ∈ S, volume (Metric.ball (pt c) (δ / 2)) =
          ENNReal.ofReal ((M : ℝ) ^ n * δ ^ k) := by
        simp_rw [hball_vol _ (δ / 2) (by positivity)]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; ring
      rw [hsum_vol] at hvol_le
      have hreal : (M : ℝ) ^ n * δ ^ k ≤ (2 * ((M : ℝ) * R + δ / 2)) ^ k :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
      have hM_r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      have hup : (2 * ((M : ℝ) * R + δ / 2)) ^ k ≤ (M : ℝ) ^ k * (2 * R + δ) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith) k
      have hlow : (M : ℝ) ^ k * ((M : ℝ) * δ ^ k) ≤ (M : ℝ) ^ n * δ ^ k := by
        calc (M : ℝ) ^ k * ((M : ℝ) * δ ^ k) = (M : ℝ) ^ (k + 1) * δ ^ k := by ring
          _ ≤ (M : ℝ) ^ n * δ ^ k :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM_r hlt) (by positivity)
      have hstrict : (2 * R + δ) ^ k < (M : ℝ) * δ ^ k := by
        have h1 : ((2 * R + δ) / δ) ^ k < (M : ℝ) := hM
        rwa [div_pow, div_lt_iff₀ (by positivity)] at h1
      linarith [mul_lt_mul_of_pos_left hstrict (by positivity : 0 < (M : ℝ) ^ k)]
    omega
  · -- (5) Dimension-2 Gauss–Bonnet sign argument
    intro K hcont hsign hint
    rcases hsign with hnn | hnp
    · exact zero_of_nonneg_double_integral K hcont hnn hint
    · have h0 := zero_of_nonneg_double_integral (fun p => -K p) hcont.neg
        (fun p => neg_nonneg.mpr (hnp p)) (by
          simp_rw [intervalIntegral.integral_neg]
          linarith)
      intro x hx y hy
      linarith [h0 x hx y hy]
