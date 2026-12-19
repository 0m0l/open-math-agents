import OMAStatements.S_mo_139806

/-!
Disproof of mo-139806: for no weight, no k, p, q is the x-derivative surjective
from W^{k,p} onto W^{k-1,q}. The function g(x,y) = 1_{y>0} y^(k-1) lies in W^{k-1,q}(omega),
but g = dv/dx with v in W^{k,p} would force a Dirac mass in y to be an L1_loc function.
-/

open OMA.S_mo_139806 MeasureTheory Filter Topology Set

namespace OMA.P139806

lemma test_pdx {φ : ℝ × ℝ → ℝ} (h : IsTestFunction φ) : IsTestFunction (pdx φ) := by
  refine ⟨?_, h.2.fderiv_apply (𝕜 := ℝ) _⟩
  have := h.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact this.clm_apply contDiff_const

lemma test_pdy {φ : ℝ × ℝ → ℝ} (h : IsTestFunction φ) : IsTestFunction (pdy φ) := by
  refine ⟨?_, h.2.fderiv_apply (𝕜 := ℝ) _⟩
  have := h.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact this.clm_apply contDiff_const

lemma test_iter_pdx {φ : ℝ × ℝ → ℝ} (h : IsTestFunction φ) (n : ℕ) :
    IsTestFunction (pdx^[n] φ) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply']; exact test_pdx ih

lemma test_iter_pdy {φ : ℝ × ℝ → ℝ} (h : IsTestFunction φ) (n : ℕ) :
    IsTestFunction (pdy^[n] φ) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply']; exact test_pdy ih

lemma test_mixedDeriv {φ : ℝ × ℝ → ℝ} (h : IsTestFunction φ) (i j : ℕ) :
    IsTestFunction (mixedDeriv i j φ) :=
  test_iter_pdx (test_iter_pdy h j) i

lemma pdx_eq {φ : ℝ × ℝ → ℝ} (h : Differentiable ℝ φ) (z : ℝ × ℝ) :
    pdx φ z = deriv (fun t => φ (t, z.2)) z.1 := by
  have h1 : HasDerivAt (fun t : ℝ => (t, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have h2 := (h z).hasFDerivAt.comp_hasDerivAt (x := z.1) (f := fun t : ℝ => (t, z.2)) h1
  exact (h2.deriv).symm

lemma pdy_eq {φ : ℝ × ℝ → ℝ} (h : Differentiable ℝ φ) (z : ℝ × ℝ) :
    pdy φ z = deriv (fun t => φ (z.1, t)) z.2 := by
  have h1 : HasDerivAt (fun t : ℝ => (z.1, t)) ((0 : ℝ), (1 : ℝ)) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have h2 := (h z).hasFDerivAt.comp_hasDerivAt (x := z.2) (f := fun t : ℝ => (z.1, t)) h1
  exact (h2.deriv).symm

lemma test_diff {φ : ℝ × ℝ → ℝ} (h : IsTestFunction φ) : Differentiable ℝ φ :=
  h.1.differentiable (by simp)

lemma iter_pdy_eq {φ : ℝ × ℝ → ℝ} (h : IsTestFunction φ) (n : ℕ) (z : ℝ × ℝ) :
    (pdy^[n] φ) z = deriv^[n] (fun t => φ (z.1, t)) z.2 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', pdy_eq (test_diff (test_iter_pdy h n)),
      Function.iterate_succ_apply']
    congr 1
    funext t
    exact ih (z.1, t)

/-- sections of test functions are test functions on ℝ -/
lemma sec_y {φ : ℝ × ℝ → ℝ} (h : IsTestFunction φ) (x : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => φ (x, t)) ∧ HasCompactSupport (fun t => φ (x, t)) := by
  refine ⟨h.1.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  refine h.2.comp_isClosedEmbedding ⟨isEmbedding_prodMkRight x, ?_⟩
  have : range (Prod.mk x : ℝ → ℝ × ℝ) = {x} ×ˢ univ := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [this]; exact isClosed_singleton.prod isClosed_univ

lemma sec_x {φ : ℝ × ℝ → ℝ} (h : IsTestFunction φ) (y : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => φ (t, y)) ∧ HasCompactSupport (fun t => φ (t, y)) := by
  refine ⟨h.1.comp (contDiff_id.prodMk contDiff_const), ?_⟩
  refine h.2.comp_isClosedEmbedding ⟨isEmbedding_prodMkLeft y, ?_⟩
  have : range (fun t : ℝ => (t, y)) = univ ×ˢ {y} := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [this]; exact isClosed_univ.prod isClosed_singleton


lemma cs_tendsto_top {f : ℝ → ℝ} (hf : HasCompactSupport f) : Tendsto f atTop (𝓝 0) :=
  hf.is_zero_at_infty.mono_left atTop_le_cocompact

lemma cs_tendsto_bot {f : ℝ → ℝ} (hf : HasCompactSupport f) : Tendsto f atBot (𝓝 0) :=
  hf.is_zero_at_infty.mono_left atBot_le_cocompact

lemma integral_deriv_zero {f : ℝ → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) f) (h2 : HasCompactSupport f) :
    ∫ x, deriv f x = 0 := by
  have hd : Differentiable ℝ f := h1.differentiable (by simp)
  have hc : Continuous (deriv f) := h1.continuous_deriv (by simp)
  have := integral_of_hasDerivAt_of_tendsto (f := f) (f' := deriv f) (m := 0) (n := 0)
    (fun x => (hd x).hasDerivAt) (hc.integrable_of_hasCompactSupport h2.deriv)
    (cs_tendsto_bot h2) (cs_tendsto_top h2)
  simpa using this

lemma L1 (n : ℕ) {χ : ℝ → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) χ) (h2 : HasCompactSupport χ) :
    ∫ y in Ioi (0 : ℝ), y ^ n * deriv χ y =
      -((0 : ℝ) ^ n * χ 0) - n * ∫ y in Ioi (0 : ℝ), y ^ (n - 1) * χ y := by
  have hd : Differentiable ℝ χ := h1.differentiable (by simp)
  have hc : Continuous (deriv χ) := h1.continuous_deriv (by simp)
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y : ℝ => y ^ n) ((n : ℝ) * x ^ (n - 1)) x :=
    fun x _ => by simpa using hasDerivAt_pow n x
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt χ (deriv χ x) x := fun x _ => (hd x).hasDerivAt
  have i1 : IntegrableOn ((fun y : ℝ => y ^ n) * deriv χ) (Ioi 0) := by
    refine Integrable.integrableOn ?_
    exact ((continuous_pow n).mul hc).integrable_of_hasCompactSupport h2.deriv.mul_left
  have i2 : IntegrableOn ((fun y : ℝ => (n : ℝ) * y ^ (n - 1)) * χ) (Ioi 0) := by
    refine Integrable.integrableOn ?_
    exact ((continuous_const.mul (continuous_pow (n - 1))).mul h1.continuous
      ).integrable_of_hasCompactSupport h2.mul_left
  have t0 : Tendsto ((fun y : ℝ => y ^ n) * χ) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ n * χ 0)) := by
    have := ((continuous_pow n).mul h1.continuous).tendsto (0 : ℝ)
    exact this.mono_left nhdsWithin_le_nhds
  have t1 : Tendsto ((fun y : ℝ => y ^ n) * χ) atTop (𝓝 0) := cs_tendsto_top h2.mul_left
  have := integral_Ioi_mul_deriv_eq_deriv_mul hu hv i1 i2 t0 t1
  rw [this]
  have e : ∫ x in Ioi (0 : ℝ), (n : ℝ) * x ^ (n - 1) * χ x
      = n * ∫ x in Ioi (0 : ℝ), x ^ (n - 1) * χ x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e]; ring

lemma L2 (j : ℕ) : ∀ (m : ℕ), j ≤ m → ∀ {ψ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    ∫ y in Ioi (0 : ℝ), y ^ m * deriv^[j] ψ y =
      (-1) ^ j * (m.descFactorial j : ℝ) * ∫ y in Ioi (0 : ℝ), y ^ (m - j) * ψ y := by
  induction j with
  | zero => intro m _ ψ _ _; simp
  | succ j ih =>
    intro m hm ψ h1 h2
    have hm1 : 1 ≤ m := by omega
    have hs1 : ContDiff ℝ (⊤ : ℕ∞) (deriv^[j] ψ) := h1.iterate_deriv j
    have hs2 : HasCompactSupport (deriv^[j] ψ) := by
      clear ih hs1
      induction j with
      | zero => simpa using h2
      | succ j ih2 => rw [Function.iterate_succ_apply']; exact (ih2 (by omega)).deriv
    rw [Function.iterate_succ_apply', L1 m hs1 hs2, ih (m - 1) (by omega) h1 h2]
    have h0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
    rw [h0]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.succ_descFactorial_succ, Nat.cast_mul, pow_succ,
      show m' + 1 - (j + 1) = m' - j by omega]
    push_cast
    ring

lemma cs_iter_deriv {ψ : ℝ → ℝ} (h2 : HasCompactSupport ψ) (j : ℕ) :
    HasCompactSupport (deriv^[j] ψ) := by
  induction j with
  | zero => simpa using h2
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.deriv

lemma int_prod {F : ℝ × ℝ → ℝ} (hF : Integrable F) : ∫ z, F z = ∫ x, ∫ y, F (x, y) := by
  rw [Measure.volume_eq_prod] at hF ⊢; exact integral_prod F hF

lemma int_prod_symm {F : ℝ × ℝ → ℝ} (hF : Integrable F) : ∫ z, F z = ∫ y, ∫ x, F (x, y) := by
  rw [Measure.volume_eq_prod] at hF ⊢; exact integral_prod_symm F hF

lemma mset : MeasurableSet {z : ℝ × ℝ | 0 < z.2} := measurableSet_lt measurable_const measurable_snd

noncomputable def ind (c : ℝ) (n : ℕ) : ℝ × ℝ → ℝ := {z : ℝ × ℝ | 0 < z.2}.indicator (fun z => c * z.2 ^ n)

lemma ind_apply (c : ℝ) (n : ℕ) (z : ℝ × ℝ) : ind c n z = if 0 < z.2 then c * z.2 ^ n else 0 := by
  simp [ind, Set.indicator]

lemma ind_locInt (c : ℝ) (n : ℕ) : LocallyIntegrable (ind c n) :=
  (Continuous.locallyIntegrable (by fun_prop)).indicator mset

lemma integrable_mul_test {f φ : ℝ × ℝ → ℝ} (hf : LocallyIntegrable f) (hφ : IsTestFunction φ) :
    Integrable (fun z => f z * φ z) := by
  have := hf.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2
  simpa [smul_eq_mul] using this

lemma ind_inner (c : ℝ) (n : ℕ) (F : ℝ × ℝ → ℝ) (x : ℝ) :
    ∫ y, ind c n (x, y) * F (x, y) = c * ∫ y in Ioi (0 : ℝ), y ^ n * F (x, y) := by
  rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  congr 1; funext y
  by_cases hy : 0 < y <;> simp [ind_apply, hy, Set.indicator, mul_assoc]

/-- the weak derivatives of `ind 1 m` -/
lemma weak_ind (m i j : ℕ) (hij : i + j ≤ m) :
    HasWeakDeriv i j (ind 1 m) (if i = 0 then ind (m.descFactorial j) (m - j) else 0) := by
  refine ⟨ind_locInt 1 m, ?_, ?_⟩
  · split_ifs
    · exact ind_locInt _ _
    · exact locallyIntegrable_zero
  intro φ hφ
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [if_true, zero_add]
    have hD : mixedDeriv 0 j φ = pdy^[j] φ := rfl
    rw [hD, int_prod (integrable_mul_test (ind_locInt 1 m) (test_iter_pdy hφ j)),
      int_prod (integrable_mul_test (ind_locInt _ _) hφ)]
    rw [← integral_const_mul]
    congr 1; funext x
    rw [ind_inner, ind_inner]
    have hs := sec_y hφ x
    have e : ∀ y, (pdy^[j] φ) (x, y) = deriv^[j] (fun t => φ (x, t)) y :=
      fun y => iter_pdy_eq hφ j (x, y)
    simp only [e]
    rw [L2 j m (by omega) hs.1 hs.2]
    ring
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_one_ne_zero, if_false]
    set ψ := pdx^[i'] (pdy^[j] φ) with hψ
    have hψt : IsTestFunction ψ := test_iter_pdx (test_iter_pdy hφ j) i'
    have hD : mixedDeriv (i' + 1) j φ = pdx ψ := by
      simp only [mixedDeriv, Function.iterate_succ_apply', hψ]
    rw [hD, int_prod_symm (integrable_mul_test (ind_locInt 1 m) (test_pdx hψt))]
    have : ∀ y, ∫ x, ind 1 m (x, y) * pdx ψ (x, y) = 0 := by
      intro y
      have e : ∀ x, ind 1 m (x, y) = ind 1 m (0, y) := fun x => by simp [ind_apply]
      simp only [e, pdx_eq (test_diff hψt)]
      rw [integral_const_mul]
      have hs := sec_x hψt y
      rw [integral_deriv_zero hs.1 hs.2, mul_zero]
    simp [this]

lemma weak00_ae {f g : ℝ × ℝ → ℝ} (h : HasWeakDeriv 0 0 f g) : f =ᵐ[volume] g := by
  refine ae_eq_of_integral_contDiff_smul_eq h.1 h.2.1 ?_
  intro φ h1 h2
  have := h.2.2 φ ⟨h1, h2⟩
  simp only [mixedDeriv, Function.iterate_zero, id, pow_zero, one_mul, add_zero] at this
  simpa [smul_eq_mul, mul_comm] using this

lemma ind_weighted_le (c : ℝ) (n p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (ω : ℝ × ℝ → ℝ)
    (hω : ∀ z, 0 ≤ ω z) (hE : weightedInt p ω (fun z => Real.exp z.2) < ⊤) :
    weightedInt q ω (ind c n) < ⊤ := by
  set C : ℝ := |c| ^ q * ((n * q).factorial : ℝ)
  have hpt : ∀ z, ENNReal.ofReal (|ind c n z| ^ q * ω z) ≤
      ENNReal.ofReal C * ENNReal.ofReal (|Real.exp z.2| ^ p * ω z) := by
    intro z
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [ind_apply]
    split_ifs with hz
    · rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hω z)
      have h1 := Real.pow_div_factorial_le_exp z.2 hz.le (n * q)
      have h2 : Real.exp z.2 ≤ Real.exp z.2 ^ p :=
        le_self_pow₀ (Real.one_le_exp hz.le) (by omega)
      rw [abs_mul, mul_pow, abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos hz n), ← pow_mul]
      have hf : (0 : ℝ) < ((n * q).factorial : ℝ) := by positivity
      rw [div_le_iff₀ hf] at h1
      simp only [C, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    · simp only [abs_zero, zero_pow (by omega : q ≠ 0), zero_mul]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hω z))
  unfold weightedInt at hE ⊢
  calc ∫⁻ z, ENNReal.ofReal (|ind c n z| ^ q * ω z)
      ≤ ∫⁻ z, ENNReal.ofReal C * ENNReal.ofReal (|Real.exp z.2| ^ p * ω z) := lintegral_mono hpt
    _ = ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (|Real.exp z.2| ^ p * ω z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE

lemma ind_memW (m p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (ω : ℝ × ℝ → ℝ)
    (hω : ∀ z, 0 ≤ ω z) (hE : weightedInt p ω (fun z => Real.exp z.2) < ⊤) :
    MemW m q ω (ind 1 m) := by
  intro i j hij
  refine ⟨_, weak_ind m i j hij, ?_⟩
  split_ifs
  · exact ind_weighted_le _ _ p q hp hq ω hω hE
  · simp [weightedInt, zero_pow (by omega : q ≠ 0)]

/-- product test functions -/
def P (a b : ℝ → ℝ) : ℝ × ℝ → ℝ := fun z => a z.1 * b z.2

lemma test_P {a b : ℝ → ℝ} (ha1 : ContDiff ℝ (⊤ : ℕ∞) a) (ha2 : HasCompactSupport a)
    (hb1 : ContDiff ℝ (⊤ : ℕ∞) b) (hb2 : HasCompactSupport b) : IsTestFunction (P a b) := by
  refine ⟨(ha1.comp contDiff_fst).mul (hb1.comp contDiff_snd), ?_⟩
  refine IsCompact.of_isClosed_subset (ha2.prod hb2) (isClosed_tsupport _) ?_
  apply closure_minimal _ ((isClosed_tsupport a).prod (isClosed_tsupport b))
  intro z hz
  simp only [Function.mem_support, P, ne_eq, mul_eq_zero, not_or] at hz
  exact ⟨subset_tsupport _ hz.1, subset_tsupport _ hz.2⟩

lemma pdx_P {a b : ℝ → ℝ} (ha1 : ContDiff ℝ (⊤ : ℕ∞) a) (ha2 : HasCompactSupport a)
    (hb1 : ContDiff ℝ (⊤ : ℕ∞) b) (hb2 : HasCompactSupport b) : pdx (P a b) = P (deriv a) b := by
  funext z
  rw [pdx_eq (test_diff (test_P ha1 ha2 hb1 hb2))]
  simp only [P]
  exact deriv_mul_const ((ha1.differentiable (by simp)) z.1) (b z.2)

lemma pdy_P {a b : ℝ → ℝ} (ha1 : ContDiff ℝ (⊤ : ℕ∞) a) (ha2 : HasCompactSupport a)
    (hb1 : ContDiff ℝ (⊤ : ℕ∞) b) (hb2 : HasCompactSupport b) : pdy (P a b) = P a (deriv b) := by
  funext z
  rw [pdy_eq (test_diff (test_P ha1 ha2 hb1 hb2))]
  simp only [P]
  exact deriv_const_mul _ ((hb1.differentiable (by simp)) z.2)

lemma iter_pdy_P {a b : ℝ → ℝ} (ha1 : ContDiff ℝ (⊤ : ℕ∞) a) (ha2 : HasCompactSupport a)
    (hb1 : ContDiff ℝ (⊤ : ℕ∞) b) (hb2 : HasCompactSupport b) (n : ℕ) :
    pdy^[n] (P a b) = P a (deriv^[n] b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pdy_P ha1 ha2 (hb1.iterate_deriv n) (cs_iter_deriv hb2 n),
      Function.iterate_succ_apply']

lemma key (m : ℕ) {v w : ℝ × ℝ → ℝ} (hvg : HasWeakDeriv 1 0 v (ind 1 m))
    (hvw : HasWeakDeriv 0 (m + 1) v w) {a b : ℝ → ℝ}
    (ha1 : ContDiff ℝ (⊤ : ℕ∞) a) (ha2 : HasCompactSupport a)
    (hb1 : ContDiff ℝ (⊤ : ℕ∞) b) (hb2 : HasCompactSupport b) :
    (m.factorial : ℝ) * (∫ x, a x) * b 0 = -∫ z, w z * P (deriv a) b z := by
  have hbk1 := hb1.iterate_deriv (m + 1)
  have hbk2 := cs_iter_deriv hb2 (m + 1)
  have ha'1 : ContDiff ℝ (⊤ : ℕ∞) (deriv a) := by
    simpa using ha1.iterate_deriv 1
  have ha'2 : HasCompactSupport (deriv a) := ha2.deriv
  have E1 := hvg.2.2 _ (test_P ha1 ha2 hbk1 hbk2)
  have E2 := hvw.2.2 _ (test_P ha'1 ha'2 hb1 hb2)
  have hD1 : mixedDeriv 1 0 (P a (deriv^[m + 1] b)) = P (deriv a) (deriv^[m + 1] b) :=
    pdx_P ha1 ha2 hbk1 hbk2
  have hD2 : mixedDeriv 0 (m + 1) (P (deriv a) b) = P (deriv a) (deriv^[m + 1] b) :=
    iter_pdy_P ha'1 ha'2 hb1 hb2 (m + 1)
  rw [hD1] at E1
  rw [hD2, E1] at E2
  -- compute ∫ ind * P a bk
  have E3 : ∫ z, ind 1 m z * P a (deriv^[m + 1] b) z
      = (∫ x, a x) * ∫ y in Ioi (0 : ℝ), y ^ m * deriv^[m + 1] b y := by
    have e : (fun z : ℝ × ℝ => ind 1 m z * P a (deriv^[m + 1] b) z)
        = fun z => a z.1 * ((Ioi (0 : ℝ)).indicator (fun y => y ^ m * deriv^[m + 1] b y) z.2) := by
      funext z
      by_cases hz : 0 < z.2 <;> simp [ind_apply, P, hz, Set.indicator]; ring
    rw [e, Measure.volume_eq_prod, integral_prod_mul, integral_indicator measurableSet_Ioi]
  have E4 : ∫ y in Ioi (0 : ℝ), y ^ m * deriv^[m + 1] b y = (-1) ^ m * (m.factorial : ℝ) * (-b 0) := by
    have hdb1 : ContDiff ℝ (⊤ : ℕ∞) (deriv b) := by simpa using hb1.iterate_deriv 1
    rw [Function.iterate_succ_apply, L2 m m le_rfl hdb1 hb2.deriv, Nat.descFactorial_self,
      Nat.sub_self]
    have := L1 0 hb1 hb2
    simp only [pow_zero, one_mul, CharP.cast_eq_zero, zero_mul, sub_zero] at this
    simp only [pow_zero, one_mul]
    rw [this]
  rw [E3, E4] at E2
  have hsq : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  have : (m.factorial : ℝ) * (∫ x, a x) * b 0 * ((-1) ^ m * (-1) ^ m)
      = -(∫ z, w z * P (deriv a) b z) * ((-1) ^ m * (-1) ^ m) := by
    simp only [zero_add, pow_succ] at E2
    linear_combination (-1) ^ m * E2
  rw [hsq, mul_one, mul_one] at this
  exact this

lemma ae_snd_ne : ∀ᵐ z : ℝ × ℝ, z.2 ≠ 0 := by
  rw [ae_iff]
  have : {z : ℝ × ℝ | ¬ z.2 ≠ 0} = univ ×ˢ {0} := by
    ext z; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

lemma contra (m : ℕ) (w : ℝ × ℝ → ℝ) (hw : LocallyIntegrable w)
    (K : ∀ a b : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) a → HasCompactSupport a →
      ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b →
      (m.factorial : ℝ) * (∫ x, a x) * b 0 = -∫ z, w z * P (deriv a) b z) : False := by
  let A : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let B : ℕ → ContDiffBump (0 : ℝ) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      apply one_div_lt_one_div_of_lt (by positivity); linarith⟩
  have hA1 : ContDiff ℝ (⊤ : ℕ∞) (A : ℝ → ℝ) := A.contDiff
  have hA2 : HasCompactSupport (A : ℝ → ℝ) := A.hasCompactSupport
  have hA'1 : ContDiff ℝ (⊤ : ℕ∞) (deriv (A : ℝ → ℝ)) := by simpa using hA1.iterate_deriv 1
  have hA'2 : HasCompactSupport (deriv (A : ℝ → ℝ)) := hA2.deriv
  have hB1 : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (B n : ℝ → ℝ) := fun n => (B n).contDiff
  have hB2 : ∀ n, HasCompactSupport (B n : ℝ → ℝ) := fun n => (B n).hasCompactSupport
  have hB0 : ∀ n, (B n : ℝ → ℝ) 0 = 1 := fun n =>
    (B n).one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hIpos : 0 < ∫ x, (A : ℝ → ℝ) x := A.integral_pos
  set F : ℕ → ℝ × ℝ → ℝ := fun n z => w z * P (deriv (A : ℝ → ℝ)) (B n) z with hF
  have hval : ∀ n, ∫ z, F n z = -((m.factorial : ℝ) * ∫ x, (A : ℝ → ℝ) x) := by
    intro n
    have := K _ _ hA1 hA2 (hB1 n) (hB2 n)
    rw [hB0, mul_one] at this
    simp only [hF]; linarith
  -- |B n y| ≤ |A y|
  have hBA : ∀ n y, |(B n : ℝ → ℝ) y| ≤ |(A : ℝ → ℝ) y| := by
    intro n y
    by_cases h : (B n : ℝ → ℝ) y = 0
    · rw [h, abs_zero]; exact abs_nonneg _
    · have hy : y ∈ Function.support (B n : ℝ → ℝ) := h
      rw [(B n).support_eq] at hy
      have hy1 : y ∈ Metric.closedBall (0 : ℝ) A.rIn := by
        simp only [Metric.mem_ball, Metric.mem_closedBall] at hy ⊢
        have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        show dist y 0 ≤ 1
        linarith [hy]
      rw [A.one_of_mem_closedBall hy1, abs_one, abs_of_nonneg (B n).nonneg]
      exact (B n).le_one
  have hlim : Tendsto (fun n => ∫ z, F n z) atTop (𝓝 (∫ z : ℝ × ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => ‖w z * P (deriv (A : ℝ → ℝ)) A z‖) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact (integrable_mul_test hw (test_P hA'1 hA'2 (hB1 n) (hB2 n))).aestronglyMeasurable
    · exact (integrable_mul_test hw (test_P hA'1 hA'2 hA1 hA2)).norm
    · refine Eventually.of_forall (fun z => ?_)
      simp only [hF, P]
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
      simpa only [Real.norm_eq_abs] using hBA n z.2
    · filter_upwards [ae_snd_ne] with z hz
      have hz' : 0 < |z.2| := abs_pos.mpr hz
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hz'
      apply tendsto_const_nhds.congr'
      rw [EventuallyEq, eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      have hb : (B n : ℝ → ℝ) z.2 = 0 := by
        apply Function.notMem_support.mp
        rw [(B n).support_eq]
        simp only [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
        show 1 / ((n : ℝ) + 1) ≤ |z.2|
        have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.add_le_add_right hn 1
        linarith
      simp [hF, P, hb]
  simp only [hval, integral_zero] at hlim
  have := tendsto_nhds_unique tendsto_const_nhds hlim
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  nlinarith

end OMA.P139806

open OMA.P139806 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139806.main) := by
  rintro ⟨ω, k, p, q, hω, hk, hp, hq, ⟨-, -, -, hE, -⟩, -, hsurj⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨g₀, hg₀, hg₀int⟩ := hE 0 0 (by omega)
  have hE' : weightedInt p ω (fun z => Real.exp z.2) < ⊤ := by
    have hae := weak00_ae hg₀
    unfold weightedInt at hg₀int ⊢
    have e : ∫⁻ z, ENNReal.ofReal (|Real.exp z.2| ^ p * ω z)
        = ∫⁻ z, ENNReal.ofReal (|g₀ z| ^ p * ω z) :=
      lintegral_congr_ae (hae.mono fun z hz => by simp only at hz ⊢; rw [hz])
    rw [e]; exact hg₀int
  have hg : MemW (m + 1 - 1) q ω (ind 1 m) := by
    simpa using ind_memW m p q hp hq ω hω hE'
  obtain ⟨v, hv, hvg⟩ := hsurj _ hg
  obtain ⟨w, hw, -⟩ := hv 0 (m + 1) (by omega)
  exact contra m w hw.2.1 (fun a b ha1 ha2 hb1 hb2 => key m hvg hw ha1 ha2 hb1 hb2)

