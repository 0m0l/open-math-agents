import OMAStatements.S_mo_380973

open Filter MeasureTheory Set GaussianFourier
open scoped Topology

namespace OMA.P_mo_380973

open OMA.S_mo_380973 (LatticeMatrix latticePoint instantonPhase gaussianKernel gaussianTerm diracWeight)

private noncomputable def entrySize (M : LatticeMatrix) : ℝ :=
  |(M 0 0 : ℝ)| + |(M 1 0 : ℝ)| + |(M 0 1 : ℝ)| + |(M 1 1 : ℝ)|

private theorem latticePoint_re (ρ : ℂ) (x y : ℤ) :
    (latticePoint ρ x y).re = (x : ℝ) + ρ.re * (y : ℝ) := by
  simp [latticePoint, Complex.mul_re]

private theorem latticePoint_im (ρ : ℂ) (x y : ℤ) :
    (latticePoint ρ x y).im = ρ.im * (y : ℝ) := by
  simp [latticePoint, Complex.mul_im]

private theorem determinant_im (M : LatticeMatrix) (ρ : ℂ) :
    (latticePoint ρ (M 0 1) (M 1 1) *
      (starRingEnd ℂ) (latticePoint ρ (M 0 0) (M 1 0))).im = ρ.im * (M.det : ℝ) := by
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, latticePoint_re,
    latticePoint_im, latticePoint_re, latticePoint_im, Matrix.det_fin_two]
  push_cast
  ring

private theorem latticePoint_zero {ρ : ℂ} (hρ : 0 < ρ.im) {x y : ℤ}
    (h : latticePoint ρ x y = 0) : x = 0 ∧ y = 0 := by
  have hIm : ρ.im * (y : ℝ) = 0 := by rw [← latticePoint_im, h, Complex.zero_im]
  have hy : y = 0 := by exact_mod_cast (mul_eq_zero.mp hIm).resolve_left hρ.ne'
  have hRe : (x : ℝ) + ρ.re * (y : ℝ) = 0 := by rw [← latticePoint_re, h, Complex.zero_re]
  have hx : (x : ℝ) = 0 := by simpa [hy] using hRe
  exact ⟨by exact_mod_cast hx, hy⟩

private theorem abs_int_at_least_one {n : ℤ} (hn : n ≠ 0) : (1 : ℝ) ≤ |(n : ℝ)| := by
  have h : (1 : ℤ) ≤ |n| := by
    by_cases hsign : 0 ≤ n
    · rw [abs_of_nonneg hsign]; omega
    · rw [abs_of_neg (lt_of_not_ge hsign)]; omega
  exact_mod_cast h

private theorem latticePoint_lower {ρ : ℂ} (hρ : 0 < ρ.im) {x y : ℤ}
    (h : latticePoint ρ x y ≠ 0) :
    min 1 ρ.im ≤ ‖latticePoint ρ x y‖ := by
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by intro hx; exact h (by simp [latticePoint, hx, hy])
    have hr := Complex.abs_re_le_norm (latticePoint ρ x y)
    rw [latticePoint_re, hy] at hr
    simp only [Int.cast_zero, mul_zero, add_zero] at hr
    rw [hy]
    exact (min_le_left _ _).trans ((abs_int_at_least_one hx).trans hr)
  · have hi := Complex.abs_im_le_norm (latticePoint ρ x y)
    rw [latticePoint_im, abs_mul, abs_of_pos hρ] at hi
    exact (min_le_right _ _).trans
      ((le_mul_of_one_le_right hρ.le (abs_int_at_least_one hy)).trans hi)

private theorem second_column_nonzero {ρ : ℂ} (hρ : 0 < ρ.im) {M : LatticeMatrix}
    (hM : M ≠ 0) (hb : latticePoint ρ (M 0 0) (M 1 0) = 0) :
    latticePoint ρ (M 0 1) (M 1 1) ≠ 0 := by
  intro ha
  obtain ⟨h00, h10⟩ := latticePoint_zero hρ hb
  obtain ⟨h01, h11⟩ := latticePoint_zero hρ ha
  apply hM
  ext i j
  fin_cases i <;> fin_cases j <;> simpa

private theorem determinant_eq_zero_of_first_column_zero {ρ : ℂ} (hρ : 0 < ρ.im)
    {M : LatticeMatrix} (hb : latticePoint ρ (M 0 0) (M 1 0) = 0) : M.det = 0 := by
  obtain ⟨h00, h10⟩ := latticePoint_zero hρ hb
  simp [Matrix.det_fin_two, h00, h10]

private theorem column_entry_bound {ρ : ℂ} (hρ : 0 < ρ.im) (x y : ℤ) :
    |(x : ℝ)| + |(y : ℝ)| ≤ (1 + (1 + |ρ.re|) / ρ.im) * ‖latticePoint ρ x y‖ := by
  let z := latticePoint ρ x y
  have hy : |(y : ℝ)| ≤ ‖z‖ / ρ.im := by
    apply (le_div_iff₀ hρ).mpr
    have hi := Complex.abs_im_le_norm z
    rw [show z.im = ρ.im * (y : ℝ) from latticePoint_im ρ x y,
      abs_mul, abs_of_pos hρ] at hi
    simpa only [mul_comm] using hi
  have hx : |(x : ℝ)| ≤ ‖z‖ + |ρ.re| * |(y : ℝ)| := by
    have heq : (x : ℝ) = z.re - ρ.re * (y : ℝ) := by
      rw [show z.re = (x : ℝ) + ρ.re * (y : ℝ) from latticePoint_re ρ x y]
      ring
    rw [heq]
    exact (abs_sub _ _).trans (by rw [abs_mul]; gcongr; exact Complex.abs_re_le_norm z)
  calc
    _ ≤ ‖z‖ + (1 + |ρ.re|) * |(y : ℝ)| := by linarith
    _ ≤ ‖z‖ + (1 + |ρ.re|) * (‖z‖ / ρ.im) := by gcongr
    _ = _ := by change _ = (1 + (1 + |ρ.re|) / ρ.im) * ‖z‖; ring

-- On a compact part of the upper half-plane, the degree and the Gaussian residual
-- together control the size of the integer entries.
private theorem lattice_coercivity {ρ : ℂ} (hρ : 0 < ρ.im) {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R) :
    ∃ D > (0 : ℝ), ∀ (M : LatticeMatrix) (τ : ℂ), ε ≤ τ.im → ‖τ‖ ≤ R →
      entrySize M ≤ D * (1 + |(M.det : ℝ)| +
        ‖latticePoint ρ (M 0 1) (M 1 1) - τ * latticePoint ρ (M 0 0) (M 1 0)‖ ^ 2) := by
  let L := 1 + (1 + |ρ.re|) / ρ.im
  let K := 1 + (ρ.im + 1) / ε
  let D := L * (1 + (R + 1) * K)
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro M τ hτ hτR
  let a := latticePoint ρ (M 0 1) (M 1 1)
  let b := latticePoint ρ (M 0 0) (M 1 0)
  let x := a - τ * b
  let T := 1 + |(M.det : ℝ)| + ‖x‖ ^ 2
  have hT : 1 ≤ T := by dsimp [T]; linarith [abs_nonneg (M.det : ℝ), sq_nonneg ‖x‖]
  have hxT : ‖x‖ ≤ T := by
    have hx : 0 ≤ (‖x‖ - 1) ^ 2 := sq_nonneg _
    have habs : 0 ≤ |(M.det : ℝ)| := abs_nonneg _
    dsimp [T]
    nlinarith [norm_nonneg x]
  have hdT : |(M.det : ℝ)| ≤ T := by dsimp [T]; nlinarith [sq_nonneg ‖x‖]
  have hprod : τ.im * ‖b‖ ^ 2 = ρ.im * (M.det : ℝ) - (x * (starRingEnd ℂ) b).im := by
    let v : ℝ := ‖b‖ ^ 2
    have heq : τ * b * (starRingEnd ℂ) b = τ * (v : ℂ) := by
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hdet : (a * (starRingEnd ℂ) b).im = ρ.im * (M.det : ℝ) := determinant_im M ρ
    rw [show x = a - τ * b from rfl, sub_mul, Complex.sub_im, hdet, heq,
      Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
    dsimp [v]
    ring
  have hB : ‖b‖ ≤ K * T := by
    by_cases hb : 1 ≤ ‖b‖
    · have hdet : ρ.im * (M.det : ℝ) ≤ ρ.im * |(M.det : ℝ)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hρ.le
      have him : -(x * (starRingEnd ℂ) b).im ≤ ‖x‖ * ‖b‖ := by
        simpa only [norm_mul, Complex.norm_conj] using
          (neg_le_abs _).trans (Complex.abs_im_le_norm (x * (starRingEnd ℂ) b))
      have h₀ : ε * ‖b‖ ^ 2 ≤ ρ.im * |(M.det : ℝ)| + ‖x‖ * ‖b‖ := by
        calc
          _ ≤ τ.im * ‖b‖ ^ 2 := by gcongr
          _ ≤ _ := by rw [hprod]; linarith only [hdet, him]
      have h₁ : ε * ‖b‖ ≤ ρ.im * |(M.det : ℝ)| + ‖x‖ := by
        have hb' : 0 < ‖b‖ := zero_lt_one.trans_le hb
        apply (mul_le_mul_iff_of_pos_right hb').mp
        have hmult := le_mul_of_one_le_right (mul_nonneg hρ.le (abs_nonneg (M.det : ℝ))) hb
        nlinarith only [h₀, hmult]
      have h₂ : ρ.im * |(M.det : ℝ)| + ‖x‖ ≤ (ρ.im + 1) * T := by
        have hm := mul_le_mul_of_nonneg_left hdT hρ.le
        linarith only [hm, hxT]
      calc
        _ ≤ ((ρ.im + 1) * T) / ε := by
          apply (le_div_iff₀ hε).mpr
          simpa only [mul_comm ε] using h₁.trans h₂
        _ = ((ρ.im + 1) / ε) * T := by ring
        _ ≤ K * T := by
          dsimp [K]
          nlinarith only [hT]
    · have hKT : 1 ≤ K * T := by
        have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
        exact hK1.trans (le_mul_of_one_le_right hK.le hT)
      exact (le_of_not_ge hb).trans hKT
  have ha : ‖a‖ ≤ ‖x‖ + R * ‖b‖ := by
    have heq : a = x + τ * b := by dsimp [x]; abel
    calc
      _ = ‖x + τ * b‖ := congrArg norm heq
      _ ≤ ‖x‖ + ‖τ * b‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul]; gcongr
  have hentry_b : |(M 0 0 : ℝ)| + |(M 1 0 : ℝ)| ≤ L * ‖b‖ :=
    column_entry_bound hρ _ _
  have hentry_a : |(M 0 1 : ℝ)| + |(M 1 1 : ℝ)| ≤ L * ‖a‖ :=
    column_entry_bound hρ _ _
  calc
    entrySize M ≤ L * (‖a‖ + ‖b‖) := by unfold entrySize; linarith
    _ ≤ D * T := by
      unfold D
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hL.le
      have hRb : R * ‖b‖ ≤ R * (K * T) := mul_le_mul_of_nonneg_left hB hR.le
      nlinarith only [ha, hRb, hB, hxT]

private theorem summable_entrySize {c : ℝ} (hc : 0 < c) :
    Summable (fun M : LatticeMatrix => Real.exp (-c * entrySize M)) := by
  let g (z : ℤ) := Real.exp (-c * |(z : ℝ)|)
  have hg : Summable g := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hs := Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hc)
    simpa [g, mul_comm, abs_of_nonneg] using And.intro hs hs
  have h0 : 0 ≤ g := fun _ => Real.exp_nonneg _
  have h2 := hg.mul_of_nonneg hg h0 h0
  have h2' : 0 ≤ (fun p : ℤ × ℤ => g p.1 * g p.2) := fun _ => mul_nonneg (h0 _) (h0 _)
  let coords (M : LatticeMatrix) : (ℤ × ℤ) × (ℤ × ℤ) :=
    ((M 0 0, M 1 0), (M 0 1, M 1 1))
  have hcoords : Function.Injective coords := by
    intro M N h
    have h00 := congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.1) h
    have h10 := congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.2) h
    have h01 := congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2.1) h
    have h11 := congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2.2) h
    ext i j
    fin_cases i <;> fin_cases j <;> assumption
  have heq : (fun M : LatticeMatrix => Real.exp (-c * entrySize M)) =
      (fun p : (ℤ × ℤ) × (ℤ × ℤ) => (g p.1.1 * g p.1.2) * (g p.2.1 * g p.2.2)) ∘ coords := by
    funext M
    simp only [coords, Function.comp_apply, g, ← Real.exp_add, entrySize]
    congr 1
    ring
  rw [heq]
  exact (h2.mul_of_nonneg h2 h2' h2').comp_injective hcoords

private theorem gaussian_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℂ => Real.exp (-b * ‖z‖ ^ 2)) := by
  have h := (integrable_cexp_neg_mul_sq_norm_add
    (V := ℂ) (b := (b : ℂ)) (by simpa using hb) 0 0).norm
  apply h.congr
  filter_upwards with z
  simp [Complex.norm_exp, ← Complex.ofReal_pow]

private theorem gaussian_mass {b : ℝ} (hb : 0 < b) :
    (∫ z : ℂ, Real.exp (-b * ‖z‖ ^ 2)) = Real.pi / b := by
  rw [integral_rexp_neg_mul_sq_norm hb, Complex.finrank_real_complex]
  norm_num

-- Rescale the Gaussian in two dimensions and dominate the new integrand uniformly.
private theorem matrixGaussianLimitCore (p : ℂ) (c : ℝ) (hc : 0 < c)
    (f : ℂ → ℝ) (hf : Continuous f)
    (hupper : tsupport f ⊆ {z : ℂ | 0 < z.im})
    (C M : ℝ) (hC : 0 ≤ C) (hM : 0 < M)
    (hCbound : ∀ z, ‖f z‖ ≤ C)
    (hMbound : ∀ z, f z ≠ 0 → z.im ≤ M) :
    Tendsto (fun A : ℝ => A * ∫ z : ℂ,
      Real.exp (-Real.pi * c * (A * ‖z - p‖ ^ 2) / z.im) * f z)
      atTop (𝓝 (p.im / c * f p)) := by
  let q (A : ℝ) (z : ℂ) := p + (Real.sqrt A)⁻¹ • z
  let K (A : ℝ) (z : ℂ) := Real.exp (-Real.pi * c * (A * ‖z - p‖ ^ 2) / z.im) * f z
  let G (A : ℝ) (z : ℂ) := Real.exp (-Real.pi * c * ‖z‖ ^ 2 / (q A z).im) * f (q A z)
  let b : ℝ := Real.pi * c / M
  let b₀ : ℝ := if 0 < p.im then Real.pi * c / p.im else b
  have hb : 0 < b := div_pos (mul_pos Real.pi_pos hc) hM
  have hb₀ : 0 < b₀ := by
    unfold b₀
    split_ifs with hp
    · exact div_pos (mul_pos Real.pi_pos hc) hp
    · exact hb
  have hsupp : ∀ z, f z ≠ 0 → 0 < z.im := fun z hz => hupper (subset_tsupport f hz)
  have hchange : ∀ᶠ A : ℝ in atTop, A * (∫ z, K A z) = ∫ z, G A z := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    calc
      A * (∫ z, K A z) = ∫ z, K A (q A z) := by
        change _ = ∫ z, (fun w => K A (p + w)) ((Real.sqrt A)⁻¹ • z)
        rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun w => K A (p + w))
          (Real.sqrt_nonneg A), Complex.finrank_real_complex, Real.sq_sqrt hA.le,
          integral_add_left_eq_self, smul_eq_mul]
      _ = ∫ z, G A z := by
        apply integral_congr_ae
        filter_upwards with z
        have hq : q A z - p = (Real.sqrt A)⁻¹ • z := by simp [q, add_comm p]
        have hscale : A * ‖(Real.sqrt A)⁻¹ • z‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg A)),
            mul_pow, inv_pow, Real.sq_sqrt hA.le]
          field_simp
        simp only [K, G, hq, hscale]
  have hdom := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
      (F := G) (f := fun z : ℂ => Real.exp (-b₀ * ‖z‖ ^ 2) * f p) (μ := volume)
      (fun z => C * Real.exp (-b * ‖z‖ ^ 2))
  have hlim : Tendsto (fun A => ∫ z, G A z) atTop
      (𝓝 (∫ z : ℂ, Real.exp (-b₀ * ‖z‖ ^ 2) * f p)) := by
    apply hdom
    · apply Eventually.of_forall
      intro A
      have hq : Continuous (q A) := by unfold q; fun_prop
      have hm : Measurable (G A) := by unfold G; fun_prop
      exact hm.aestronglyMeasurable
    · apply Eventually.of_forall
      intro A
      filter_upwards with z
      by_cases hz : f (q A z) = 0
      · simp [G, hz, mul_nonneg hC (Real.exp_nonneg _)]
      have hexp : Real.exp (-Real.pi * c * ‖z‖ ^ 2 / (q A z).im) ≤
          Real.exp (-b * ‖z‖ ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hden := hMbound _ hz
        have hpos := hsupp _ hz
        have hnonneg : 0 ≤ Real.pi * c * ‖z‖ ^ 2 := by positivity
        calc
          -Real.pi * c * ‖z‖ ^ 2 / (q A z).im ≤ -(Real.pi * c * ‖z‖ ^ 2 / M) := by
            rw [neg_mul, neg_mul, neg_div]
            exact neg_le_neg (div_le_div_of_nonneg_left hnonneg hpos hden)
          _ = -b * ‖z‖ ^ 2 := by dsimp [b]; ring
      simpa [G, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), mul_comm C]
        using mul_le_mul hexp (hCbound _) (norm_nonneg _) (Real.exp_nonneg _)
    · exact (gaussian_integrable hb).const_mul C
    · filter_upwards with z
      have hq : Tendsto (fun A => q A z) atTop (𝓝 p) := by
        have hs : Tendsto (fun A : ℝ => (Real.sqrt A)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
        have hz : Tendsto (fun _ : ℝ => z) atTop (𝓝 z) := tendsto_const_nhds
        have hp' : Tendsto (fun _ : ℝ => p) atTop (𝓝 p) := tendsto_const_nhds
        simpa only [q, zero_smul, add_zero] using hp'.add (hs.smul hz)
      by_cases hp : 0 < p.im
      · have him := Complex.continuous_im.continuousAt.tendsto.comp hq
        have hdiv := tendsto_const_nhds.div him hp.ne'
          (a := -Real.pi * c * ‖z‖ ^ 2)
        have ht := (Real.continuous_exp.continuousAt.tendsto.comp hdiv).mul
          (hf.continuousAt.tendsto.comp hq)
        have heq : -Real.pi * c * ‖z‖ ^ 2 / p.im = -b₀ * ‖z‖ ^ 2 := by
          simp only [b₀, if_pos hp]
          ring
        simpa only [G, heq, Function.comp_apply, Pi.div_apply] using ht
      · have hnotmem : p ∉ tsupport f := fun h => hp (hupper h)
        have hneigh : (tsupport f)ᶜ ∈ 𝓝 p :=
          (isClosed_tsupport f).isOpen_compl.mem_nhds hnotmem
        have hz : ∀ᶠ A in atTop, q A z ∈ (tsupport f)ᶜ := hq hneigh
        have hzero : ∀ w ∉ tsupport f, f w = 0 := fun w hw =>
          not_ne_iff.mp (fun hn => hw (subset_tsupport f hn))
        have hG : ∀ᶠ A in atTop, G A z = 0 := hz.mono fun A hA => by
          simp [G, hzero _ hA]
        rw [hzero _ hnotmem, mul_zero]
        exact tendsto_const_nhds.congr' (hG.mono fun _ h => h.symm)
  have hmass : (∫ z : ℂ, Real.exp (-b₀ * ‖z‖ ^ 2) * f p) = p.im / c * f p := by
    rw [integral_mul_const, gaussian_mass hb₀]
    by_cases hp : 0 < p.im
    · simp only [b₀, if_pos hp]
      field_simp [Real.pi_ne_zero, hc.ne', hp.ne']
    · have hzero : f p = 0 := not_ne_iff.mp (fun hn => hp (hsupp p hn))
      simp [hzero]
  rw [hmass] at hlim
  exact hlim.congr' (hchange.mono fun _ h => h.symm)

private theorem matrixGaussianLimit (M : LatticeMatrix) (ρ : ℂ)
    (hb : latticePoint ρ (M 0 0) (M 1 0) ≠ 0) (hρ : 0 < ρ.im) (f : ℂ → ℝ) (hf : Continuous f)
    (hcompact : HasCompactSupport f) (hupper : tsupport f ⊆ {z : ℂ | 0 < z.im}) :
    let a : ℂ := latticePoint ρ (M 0 1) (M 1 1)
    let b : ℂ := latticePoint ρ (M 0 0) (M 1 0)
    let p := a / b
    Tendsto (fun A : ℝ => A * ∫ τ in {τ : ℂ | 0 < τ.im}, Real.exp
      (-Real.pi * A / (τ.im * ρ.im) * ‖a - τ * b‖ ^ 2) * f τ)
      atTop (𝓝 (if 0 < M.det then p.im ^ 2 / (M.det : ℝ) * f p else 0)) := by
  dsimp only
  let a : ℂ := latticePoint ρ (M 0 1) (M 1 1)
  let b : ℂ := latticePoint ρ (M 0 0) (M 1 0)
  let p := a / b
  change Tendsto (fun A : ℝ => A * ∫ τ in {τ : ℂ | 0 < τ.im}, Real.exp
      (-Real.pi * A / (τ.im * ρ.im) * ‖a - τ * b‖ ^ 2) * f τ)
      atTop (𝓝 (if 0 < M.det then p.im ^ 2 / (M.det : ℝ) * f p else 0))
  have him_num : a.im * b.re - a.re * b.im = ρ.im * (M.det : ℝ) := by
    rw [← determinant_im M ρ]
    change _ = (a * (starRingEnd ℂ) b).im
    rw [Complex.mul_im, Complex.conj_im, Complex.conj_re]
    ring
  change b ≠ 0 at hb
  have hnorm : 0 < ‖b‖ ^ 2 := by positivity
  have hp_eq : p.im = ρ.im * (M.det : ℝ) / ‖b‖ ^ 2 := by
    rw [Complex.div_im, ← sub_div, him_num, Complex.normSq_eq_norm_sq]
  let c := ‖b‖ ^ 2 / ρ.im
  have hc : 0 < c := div_pos hnorm hρ
  obtain ⟨C, hC⟩ := hcompact.isCompact.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨R, hR⟩ := hcompact.isCompact.exists_bound_of_continuousOn
    (continuous_id.continuousOn (s := tsupport f))
  have hlim := matrixGaussianLimitCore p c hc f hf hupper (max C 0) (max R 1)
      (le_max_right _ _) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (fun z => by
        by_cases hz : f z = 0
        · rw [hz, norm_zero]; exact le_max_right _ _
        · exact (hC z (subset_tsupport f hz)).trans (le_max_left _ _))
      (fun z hz => (le_abs_self _).trans
        ((Complex.abs_im_le_norm z).trans ((hR z (subset_tsupport f hz)).trans (le_max_left _ _))))
  have hmass : p.im / c * f p =
      (if 0 < M.det then p.im ^ 2 / (M.det : ℝ) * f p else 0) := by
    split_ifs with hpos
    · congr 1
      rw [hp_eq]
      dsimp [c]
      have hdet : (0 : ℝ) < M.det := by exact_mod_cast hpos
      field_simp [hρ.ne', hdet.ne', hnorm.ne']
    · have hnonpos : (M.det : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hpos
      have hp : p.im ≤ 0 := by
        rw [hp_eq]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hρ.le hnonpos) hnorm.le
      have hzero : f p = 0 := not_ne_iff.mp (fun hn =>
        (not_lt_of_ge hp) (hupper (subset_tsupport f hn)))
      simp [hzero]
  rw [hmass] at hlim
  apply hlim.congr
  intro A
  congr 1
  rw [← integral_indicator (show MeasurableSet {τ : ℂ | 0 < τ.im} from
    measurableSet_lt measurable_const Complex.continuous_im.measurable)]
  apply integral_congr_ae
  filter_upwards with τ
  by_cases hτ : 0 < τ.im
  · rw [Set.indicator_of_mem (show τ ∈ {τ : ℂ | 0 < τ.im} from hτ)]
    have ha : p * b = a := div_mul_cancel₀ _ hb
    have hprod : a - τ * b = -((τ - p) * b) := by rw [← ha, sub_mul, neg_sub]
    rw [hprod, norm_neg, norm_mul, mul_pow]
    congr 2
    dsimp [c]
    ring
  · rw [Set.indicator_of_notMem (show τ ∉ {τ : ℂ | 0 < τ.im} from hτ)]
    have hzero : f τ = 0 := not_ne_iff.mp (fun hn => hτ (hupper (subset_tsupport f hn)))
    simp [hzero]

private noncomputable def gaussianTest (ρ : ℂ) (f : ℂ → ℝ) (A : ℝ)
    (M : LatticeMatrix) (τ : ℂ) : ℝ :=
  gaussianKernel ρ A M τ * f τ

private noncomputable def weightedGaussian (ρ t : ℂ) (f : ℂ → ℝ) (A : ℝ)
    (M : LatticeMatrix) (τ : ℂ) : ℂ :=
  (A : ℂ) * instantonPhase t M * (gaussianTest ρ f A M τ : ℂ)

private theorem norm_instantonPhase (t : ℂ) (M : LatticeMatrix) :
    ‖instantonPhase t M‖ = Real.exp (-(2 * Real.pi * t.im) * |(M.det : ℝ)|) := by
  rw [instantonPhase, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private theorem support_bounds {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hu : tsupport f ⊆ {τ : ℂ | 0 < τ.im}) :
    ∃ C ≥ (0 : ℝ), ∃ R > (0 : ℝ), ∃ ε > (0 : ℝ),
      (∀ τ, ‖f τ‖ ≤ C) ∧ (∀ τ, f τ ≠ 0 → ‖τ‖ ≤ R ∧ ε ≤ τ.im) := by
  obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨R, hR⟩ := hc.isCompact.exists_bound_of_continuousOn
    (continuous_id.continuousOn (s := tsupport f))
  refine ⟨max C 0, le_max_right _ _, max R 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  have hfbound : ∀ τ, ‖f τ‖ ≤ max C 0 := by
    intro τ
    by_cases hz : f τ = 0
    · simp [hz]
    · exact (hC τ (subset_tsupport f hz)).trans (le_max_left _ _)
  rcases (tsupport f).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, zero_lt_one, hfbound, fun τ h => ?_⟩
    have hm := subset_tsupport f h
    simp [hemp] at hm
  · obtain ⟨τ₀, hτ₀, hmin⟩ :=
      hc.isCompact.exists_isMinOn hne Complex.continuous_im.continuousOn
    refine ⟨τ₀.im, hu hτ₀, hfbound, fun τ hz => ?_⟩
    have hmem := subset_tsupport f hz
    exact ⟨(hR τ hmem).trans (le_max_left _ _), hmin hmem⟩

private theorem bound_weightedGaussian {ρ t : ℂ} (hρ : 0 < ρ.im) (ht : 0 < t.im)
    {f : ℂ → ℝ} {C R ε : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hε : 0 < ε)
    (hfbound : ∀ τ, ‖f τ‖ ≤ C)
    (hsupport : ∀ τ, f τ ≠ 0 → ‖τ‖ ≤ R ∧ ε ≤ τ.im) :
    ∃ γ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B ≥ (0 : ℝ),
      ∀ A ≥ (1 : ℝ), ∀ (M : LatticeMatrix) (τ : ℂ),
        ‖weightedGaussian ρ t f A M τ‖ ≤
          (B * A * Real.exp (-c * entrySize M)) * Real.exp (-γ * A *
            ‖latticePoint ρ (M 0 1) (M 1 1) - τ * latticePoint ρ (M 0 0) (M 1 0)‖ ^ 2) := by
  obtain ⟨D, hD, hcoerce⟩ := lattice_coercivity hρ hε hR
  let γ := Real.pi / (2 * R * ρ.im)
  let k := 2 * Real.pi * t.im
  let α := min γ k
  let c := α / D
  let B := C * Real.exp α
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hα : 0 < α := lt_min hγ hk
  have hc : 0 < c := div_pos hα hD
  have hB : 0 ≤ B := mul_nonneg hC (Real.exp_nonneg _)
  refine ⟨γ, hγ, c, hc, B, hB, fun A hA M τ => ?_⟩
  let x := latticePoint ρ (M 0 1) (M 1 1) - τ * latticePoint ρ (M 0 0) (M 1 0)
  let d := |(M.det : ℝ)|
  let w := Real.pi * A / (τ.im * ρ.im)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hright : 0 ≤ (B * A * Real.exp (-c * entrySize M)) *
      Real.exp (-γ * A * ‖x‖ ^ 2) := by positivity
  by_cases hfτ : f τ = 0
  · simpa [weightedGaussian, gaussianTest, hfτ] using hright
  have ⟨hτR, hτε⟩ := hsupport τ hfτ
  have hy : 0 < τ.im := hε.trans_le hτε
  have hτR' : τ.im ≤ R := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hτR)
  have hw : 2 * γ * A ≤ w := by
    dsimp [γ, w]
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ Real.pi * A by positivity)
      (mul_pos hy hρ) (mul_le_mul_of_nonneg_right hτR' hρ.le)
    have heq : 2 * (Real.pi / (2 * R * ρ.im)) * A = Real.pi * A / (R * ρ.im) := by
      ring
    rwa [heq]
  have hentry : c * entrySize M ≤ α * (1 + d + ‖x‖ ^ 2) := by
    calc
      _ ≤ c * (D * (1 + d + ‖x‖ ^ 2)) := mul_le_mul_of_nonneg_left
        (hcoerce M τ hτε hτR) hc.le
      _ = _ := by dsimp [c]; field_simp
  have hαk : α * d ≤ k * d := mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
  have hαγ : α * ‖x‖ ^ 2 ≤ (γ * A) * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans
      (le_mul_of_one_le_right hγ.le hA)) (sq_nonneg _)
  have hw' : (2 * γ * A) * ‖x‖ ^ 2 ≤ w * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  have hexp : Real.exp (-k * d + -w * ‖x‖ ^ 2) ≤
      Real.exp (α + -c * entrySize M + -γ * A * ‖x‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    linarith only [hentry, hαk, hαγ, hw']
  have hnorm : ‖weightedGaussian ρ t f A M τ‖ =
      A * ‖f τ‖ * Real.exp (-k * d + -w * ‖x‖ ^ 2) := by
    simp only [weightedGaussian, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA₀,
      norm_instantonPhase, gaussianTest, gaussianKernel, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_add]
    dsimp [x, w, k, d]
    ring_nf
  rw [hnorm]
  calc
    _ ≤ A * C * Real.exp (α + -c * entrySize M + -γ * A * ‖x‖ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hfbound τ) hA₀) hexp
        (Real.exp_nonneg _) (mul_nonneg hA₀ hC)
    _ = _ := by dsimp [B]; simp only [Real.exp_add]; ring

private theorem shifted_gaussian {a b : ℂ} (hb : b ≠ 0) {γ A : ℝ}
    (hγ : 0 < γ) (hA : 0 < A) :
    Integrable (fun τ : ℂ => Real.exp (-γ * A * ‖a - τ * b‖ ^ 2)) ∧
    (∫ τ : ℂ, Real.exp (-γ * A * ‖a - τ * b‖ ^ 2)) = Real.pi / (γ * A * ‖b‖ ^ 2) := by
  let p := a / b
  let s := γ * A * ‖b‖ ^ 2
  have hs : 0 < s := by dsimp [s]; positivity
  have heq : (fun τ : ℂ => Real.exp (-γ * A * ‖a - τ * b‖ ^ 2)) =
      fun τ => (fun z : ℂ => Real.exp (-s * ‖z‖ ^ 2)) (-p + τ) := by
    funext τ
    have ha : p * b = a := div_mul_cancel₀ _ hb
    have hp : a - τ * b = -((-p + τ) * b) := by rw [add_mul, neg_mul, ← ha]; abel
    rw [hp, norm_neg, norm_mul, mul_pow]
    congr 1
    dsimp [s]
    ring
  rw [heq]
  refine ⟨(gaussian_integrable hs).comp_add_left _, ?_⟩
  exact (integral_add_left_eq_self
    (fun z : ℂ => Real.exp (-s * ‖z‖ ^ 2)) (-p)).trans (gaussian_mass hs)

private theorem compact_constant_gaussian {ρ t : ℂ} {f : ℂ → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) {A B c γ : ℝ} {M : LatticeMatrix}
    (hb : latticePoint ρ (M 0 0) (M 1 0) = 0)
    (hbound : ∀ τ : ℂ, ‖weightedGaussian ρ t f A M τ‖ ≤
      (B * A * Real.exp (-c * entrySize M)) * Real.exp (-γ * A *
        ‖latticePoint ρ (M 0 1) (M 1 1) - τ * latticePoint ρ (M 0 0) (M 1 0)‖ ^ 2)) :
    IntegrableOn (weightedGaussian ρ t f A M) {τ : ℂ | 0 < τ.im} ∧
      (∫ τ in {τ : ℂ | 0 < τ.im}, ‖weightedGaussian ρ t f A M τ‖) ≤
        (volume : Measure ℂ).real (tsupport f) *
        ((B * A * Real.exp (-c * entrySize M)) * Real.exp (-γ * A *
          ‖latticePoint ρ (M 0 1) (M 1 1)‖ ^ 2)) := by
  let u := (B * A * Real.exp (-c * entrySize M)) *
    Real.exp (-γ * A * ‖latticePoint ρ (M 0 1) (M 1 1)‖ ^ 2)
  let g := (tsupport f).indicator (fun _ : ℂ => u)
  have hK := (isClosed_tsupport f).measurableSet
  have hg : Integrable g := IntegrableOn.integrable_indicator
    (integrableOn_const hc.isCompact.measure_lt_top.ne) hK
  have hF : Measurable (weightedGaussian ρ t f A M) := by
    unfold weightedGaussian gaussianTest gaussianKernel
    fun_prop
  have hle : ∀ τ, ‖weightedGaussian ρ t f A M τ‖ ≤ g τ := by
    intro τ
    by_cases hτ : τ ∈ tsupport f
    · change _ ≤ (tsupport f).indicator _ τ
      rw [indicator_of_mem hτ]
      simpa [hb, u] using hbound τ
    · have hz : f τ = 0 := not_ne_iff.mp (fun hn => hτ (subset_tsupport f hn))
      simp [g, hτ, weightedGaussian, gaussianTest, hz]
  have hFi : Integrable (weightedGaussian ρ t f A M) :=
    hg.mono' hF.aestronglyMeasurable (Eventually.of_forall hle)
  refine ⟨hFi.integrableOn, ?_⟩
  calc
    _ ≤ ∫ τ in {τ : ℂ | 0 < τ.im}, g τ :=
      integral_mono hFi.norm.integrableOn hg.integrableOn hle
    _ ≤ ∫ τ, g τ := setIntegral_le_integral hg
      (Eventually.of_forall fun τ => (norm_nonneg _).trans (hle τ))
    _ = _ := by
      rw [show g = (tsupport f).indicator (fun _ => u) from rfl, integral_indicator hK,
        setIntegral_const, smul_eq_mul]

-- A summable majorant independent of A, including matrices with a zero first column.
private theorem summable_integral_bound {ρ t : ℂ} (hρ : 0 < ρ.im) (ht : 0 < t.im)
    {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hu : tsupport f ⊆ {τ : ℂ | 0 < τ.im}) :
    ∃ W : LatticeMatrix → ℝ, Summable W ∧
      ∀ A ≥ (1 : ℝ), ∀ M : LatticeMatrix, M ≠ 0 →
        IntegrableOn (weightedGaussian ρ t f A M) {τ : ℂ | 0 < τ.im} ∧
        (∫ τ in {τ : ℂ | 0 < τ.im}, ‖weightedGaussian ρ t f A M τ‖) ≤ W M := by
  obtain ⟨C, hC, R, hR, ε, hε, hfbound, hsupport⟩ := support_bounds hf hc hu
  obtain ⟨γ, hγ, c, hc', B, hB, hbound⟩ :=
    bound_weightedGaussian hρ ht hC hR hε hfbound hsupport
  let δ := min 1 ρ.im
  let V := (volume : Measure ℂ).real (tsupport f)
  have hδ : 0 < δ := lt_min zero_lt_one hρ
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨fun M => (B * ((Real.pi + V) / (γ * δ ^ 2))) * Real.exp (-c * entrySize M),
    (summable_entrySize hc').mul_left _, ?_⟩
  intro A hA M hM
  let a := latticePoint ρ (M 0 1) (M 1 1)
  let b := latticePoint ρ (M 0 0) (M 1 0)
  let w := B * A * Real.exp (-c * entrySize M)
  let g (τ : ℂ) := w * Real.exp (-γ * A * ‖a - τ * b‖ ^ 2)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  by_cases hb₀ : b = 0
  · have ha₀ : a ≠ 0 := second_column_nonzero hρ hM hb₀
    have ha : δ ≤ ‖a‖ := latticePoint_lower hρ ha₀
    have hmain := compact_constant_gaussian hf hc (A := A) (B := B) (c := c) (γ := γ)
      (M := M) (t := t) hb₀ (hbound A hA M)
    refine ⟨hmain.1, hmain.2.trans ?_⟩
    have hdecay : 0 < γ * ‖a‖ ^ 2 := by positivity
    have hAexp : A * Real.exp (-γ * A * ‖a‖ ^ 2) ≤ 1 / (γ * δ ^ 2) := by
      have hγδ : γ * δ ^ 2 ≤ γ * ‖a‖ ^ 2 := by gcongr
      have hone : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hexp := (Real.mul_exp_neg_le_exp_neg_one ((γ * ‖a‖ ^ 2) * A)).trans hone
      have heq : -(γ * ‖a‖ ^ 2 * A) = -γ * A * ‖a‖ ^ 2 := by ring
      rw [heq] at hexp
      calc
        _ ≤ 1 / (γ * ‖a‖ ^ 2) := by
          apply (le_div_iff₀ hdecay).mpr
          calc
            _ = (γ * ‖a‖ ^ 2 * A) * Real.exp (-γ * A * ‖a‖ ^ 2) := by ring
            _ ≤ 1 := hexp
            _ = _ := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (by positivity) hγδ
    calc
      V * (w * Real.exp (-γ * A * ‖a‖ ^ 2)) =
          (B * Real.exp (-c * entrySize M)) * V * (A * Real.exp (-γ * A * ‖a‖ ^ 2)) := by
        dsimp [w]
        ring
      _ ≤ (B * Real.exp (-c * entrySize M)) * V * (1 / (γ * δ ^ 2)) :=
        mul_le_mul_of_nonneg_left hAexp (by positivity)
      _ = (B * Real.exp (-c * entrySize M)) * (V / (γ * δ ^ 2)) := by ring
      _ ≤ (B * Real.exp (-c * entrySize M)) * ((Real.pi + V) / (γ * δ ^ 2)) := by
        gcongr
        linarith [Real.pi_pos]
      _ = _ := by ring
  have hb : δ ≤ ‖b‖ := latticePoint_lower hρ hb₀
  obtain ⟨hgint, hgmass⟩ := shifted_gaussian (a := a) hb₀ hγ hA₀
  have hg : Integrable g := hgint.const_mul w
  have hgpos : ∀ τ, 0 ≤ g τ := by intro τ; dsimp [g, w]; positivity
  have hF : Measurable (weightedGaussian ρ t f A M) := by
    unfold weightedGaussian gaussianTest gaussianKernel
    fun_prop
  have hFi : Integrable (weightedGaussian ρ t f A M) :=
    hg.mono' hF.aestronglyMeasurable (Eventually.of_forall (hbound A hA M))
  refine ⟨hFi.integrableOn, ?_⟩
  calc
    _ ≤ ∫ τ in {τ : ℂ | 0 < τ.im}, g τ :=
      integral_mono hFi.norm.integrableOn hg.integrableOn (hbound A hA M)
    _ ≤ ∫ τ, g τ :=
      integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hgpos) hg
    _ = (B * Real.exp (-c * entrySize M)) * (Real.pi / (γ * ‖b‖ ^ 2)) := by
      dsimp [g]
      rw [integral_const_mul, hgmass]
      dsimp [w]
      field_simp [hA₀.ne', hγ.ne', (norm_pos_iff.mpr hb₀).ne']
    _ ≤ _ := by
      have hs : Real.pi / (γ * ‖b‖ ^ 2) ≤ Real.pi / (γ * δ ^ 2) := by
        apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        gcongr
      calc
        _ ≤ (B * Real.exp (-c * entrySize M)) * (Real.pi / (γ * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ (B * Real.exp (-c * entrySize M)) * ((Real.pi + V) / (γ * δ ^ 2)) := by
          gcongr
          exact le_add_of_nonneg_right hV
        _ = _ := by ring

private theorem weighted_pairing_limit {ρ t : ℂ} (hρ : 0 < ρ.im) (ht : 0 < t.im) {M : LatticeMatrix}
    (hM : M ≠ 0) {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hu : tsupport f ⊆ {τ : ℂ | 0 < τ.im}) :
    Tendsto (fun A : ℝ => ∫ τ in {τ : ℂ | 0 < τ.im}, weightedGaussian ρ t f A M τ)
      atTop (𝓝 (instantonPhase t M * (diracWeight ρ f M : ℂ))) := by
  by_cases hb : latticePoint ρ (M 0 0) (M 1 0) = 0
  · have hdet := determinant_eq_zero_of_first_column_zero hρ hb
    have hdirac : diracWeight ρ f M = 0 := by simp [diracWeight, hdet]
    rw [hdirac, Complex.ofReal_zero, mul_zero]
    obtain ⟨C, hC, R, hR, ε, hε, hfbound, hsupport⟩ := support_bounds hf hc hu
    obtain ⟨γ, hγ, c, hc', B, hB, hbound⟩ :=
      bound_weightedGaussian hρ ht hC hR hε hfbound hsupport
    let a := latticePoint ρ (M 0 1) (M 1 1)
    let V := (volume : Measure ℂ).real (tsupport f)
    have ha : a ≠ 0 := second_column_nonzero hρ hM hb
    let decay := γ * ‖a‖ ^ 2
    have hdecay : 0 < decay := by dsimp [decay]; positivity
    have hlim : Tendsto (fun A : ℝ => A * Real.exp (-decay * A)) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 decay hdecay
    refine squeeze_zero_norm' (a := fun A =>
      (V * B * Real.exp (-c * entrySize M)) * (A * Real.exp (-decay * A))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with A hA
      have hm := (compact_constant_gaussian hf hc hb (hbound A hA M)).2
      refine (norm_integral_le_integral_norm _).trans (hm.trans ?_)
      apply le_of_eq
      dsimp [decay]
      rw [show -γ * A * ‖a‖ ^ 2 = -(γ * ‖a‖ ^ 2) * A by ring]
      ring
    · simpa only [mul_zero] using hlim.const_mul (V * B * Real.exp (-c * entrySize M))
  have hlim := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (matrixGaussianLimit M ρ hb hρ f hf hc hu)
  have hlim' := tendsto_const_nhds.mul hlim (a := instantonPhase t M)
  refine hlim'.congr ?_
  intro A
  change instantonPhase t M * ((A * ∫ τ in {τ : ℂ | 0 < τ.im},
    gaussianTest ρ f A M τ : ℝ) : ℂ) = _
  simp only [weightedGaussian, integral_const_mul, integral_complex_ofReal, Complex.ofReal_mul]
  ring

private theorem lattice_limit {ρ t : ℂ} (hρ : 0 < ρ.im) (ht : 0 < t.im)
    (S : Set LatticeMatrix) (hS : ∀ M ∈ S, M ≠ 0)
    {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hu : tsupport f ⊆ {τ : ℂ | 0 < τ.im}) :
    Tendsto (fun A : ℝ => ∫ τ in {τ : ℂ | 0 < τ.im},
      ∑' M : S, weightedGaussian ρ t f A M τ)
      atTop (𝓝 (∑' M : S, instantonPhase t M * (diracWeight ρ f M : ℂ))) := by
  obtain ⟨W, hW, hbound⟩ := summable_integral_bound hρ ht hf hc hu
  have hterm (M : S) := weighted_pairing_limit (t := t) hρ ht (hS M M.property) hf hc hu
  have habs : ∀ᶠ A : ℝ in atTop, ∀ M : S,
      ‖∫ τ in {τ : ℂ | 0 < τ.im}, weightedGaussian ρ t f A M τ‖ ≤ W M := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with A hA M
    exact (norm_integral_le_integral_norm _).trans (hbound A hA M (hS M M.property)).2
  have hsum := tendsto_tsum_of_dominated_convergence (hW.subtype S) hterm habs
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with A hA
  have hsum' := (hW.subtype S).of_nonneg_of_le
    (g := fun M : S => ∫ τ in {τ : ℂ | 0 < τ.im}, ‖weightedGaussian ρ t f A M τ‖)
    (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun M => (hbound A hA M (hS M M.property)).2)
  have : Countable (Subtype S) :=
    Function.Injective.countable (β := Fin 2 → Fin 2 → ℤ)
      (f := fun M : S => M.val) (fun _ _ h => Subtype.ext h)
  exact integral_tsum_of_summable_integral_norm
    (fun M : S => (hbound A hA M (hS M M.property)).1) hsum'

end OMA.P_mo_380973

open OMA.S_mo_380973 in
theorem OMA.solution : type_of% @OMA.S_mo_380973.main := by
  intro ρ t hρ ht S hS f hf hc hu
  refine (OMA.P_mo_380973.lattice_limit hρ ht S
    (fun M hM hn => hS (hn ▸ hM)) hf hc hu).congr ?_
  intro A
  apply integral_congr_ae
  filter_upwards with τ
  rw [← tsum_mul_right]
  apply tsum_congr
  intro M
  simp only [OMA.P_mo_380973.weightedGaussian, OMA.P_mo_380973.gaussianTest,
    gaussianTerm, Complex.ofReal_mul, mul_assoc]
