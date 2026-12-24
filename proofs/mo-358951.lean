import OMAStatements.S_mo_358951
import Mathlib

-- Problem: Are there extensions of Hilb's and Laplace's formulas to Jacobi polynomials with $\alpha,\beta\le-1$?
-- Upstream: formal-conjectures statements/mo-358951.lean:0 (declaration OMA.S_mo_358951.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/00dec7925a275adcd74d2cafa41a045bc2d685db/proofs/mo-116682.lean#L552-L573 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/00dec7925a275adcd74d2cafa41a045bc2d685db/statements/mo-116682.lean

section

namespace OMA.S_mo_116682

open Filter Set

open scoped BigOperators Topology

noncomputable def besselJ (ν x : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m * (x / 2) ^ (2 * (m : ℝ) + ν) /
    ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1))

end OMA.S_mo_116682

end

open Filter Set MeasureTheory

open scoped BigOperators Topology

namespace MO116682Proof

open OMA.S_mo_116682

noncomputable def invGamma (s : ℝ) : ℝ := (Real.Gamma s)⁻¹

lemma invGamma_eq_complex_re (s : ℝ) :
    invGamma s = ((Complex.Gamma (s : ℂ))⁻¹).re := by
  unfold invGamma
  rw [Complex.Gamma_ofReal]
  have h : ((Real.Gamma s : ℂ)⁻¹) = (((Real.Gamma s)⁻¹ : ℝ) : ℂ) := by
    simp
  rw [h, Complex.ofReal_re]

lemma hasDerivAt_comp_real {g f : ℝ → ℝ} {g' f' x : ℝ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun t => f (g t)) (f' * g') x :=
  hf.comp x hg

lemma contDiff_invGamma : ContDiff ℝ 2 invGamma := by
  have hc : ContDiff ℝ (2 : ℕ∞) (fun x : ℝ => ((Complex.Gamma (x : ℂ))⁻¹).re) :=
    (Complex.differentiable_one_div_Gamma.contDiff (n := (2 : ℕ∞))).real_of_complex
  have hfun : (fun x : ℝ => ((Complex.Gamma (x : ℂ))⁻¹).re) = invGamma :=
    funext fun x => (invGamma_eq_complex_re x).symm
  rwa [hfun] at hc

lemma differentiable_invGamma : Differentiable ℝ invGamma :=
  contDiff_invGamma.differentiable (by decide)

lemma continuous_invGamma : Continuous invGamma :=
  differentiable_invGamma.continuous

lemma continuous_deriv_invGamma : Continuous (deriv invGamma) :=
  contDiff_invGamma.continuous_deriv (by decide)

lemma invGamma_eq_mul_add_one (s : ℝ) : invGamma s = s * invGamma (s + 1) := by
  have hc := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s : ℂ)
  have hre := congrArg Complex.re hc
  have h1 : ((Complex.Gamma (s : ℂ))⁻¹).re = invGamma s := (invGamma_eq_complex_re s).symm
  have h2 : ((s : ℂ) * (Complex.Gamma ((s : ℂ) + 1))⁻¹).re = s * invGamma (s + 1) := by
    have hs1 : ((s : ℂ) + 1) = (((s + 1 : ℝ) : ℂ)) := by push_cast; rfl
    rw [hs1, Complex.Gamma_ofReal]
    have hinv : ((Real.Gamma (s + 1) : ℂ)⁻¹) = (((Real.Gamma (s + 1))⁻¹ : ℝ) : ℂ) := by simp
    rw [hinv, ← Complex.ofReal_mul, Complex.ofReal_re]
    rfl
  rw [h1, h2] at hre
  exact hre

lemma hasDerivAt_invGamma_add_one (s : ℝ) :
    HasDerivAt (fun t : ℝ => invGamma (t + 1)) (deriv invGamma (s + 1)) s := by
  have h1 : HasDerivAt invGamma (deriv invGamma (s + 1)) (s + 1) :=
    (differentiable_invGamma (s + 1)).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => t + 1) 1 s := (hasDerivAt_id s).add_const 1
  exact (hasDerivAt_comp_real h2 h1).congr_deriv (by ring)

lemma deriv_invGamma_eq (s : ℝ) :
    deriv invGamma s = invGamma (s + 1) + s * deriv invGamma (s + 1) := by
  have hL : HasDerivAt invGamma (deriv invGamma s) s := (differentiable_invGamma s).hasDerivAt
  have hL' : HasDerivAt (fun t : ℝ => t * invGamma (t + 1)) (deriv invGamma s) s :=
    hL.congr_of_eventuallyEq (Eventually.of_forall fun t => (invGamma_eq_mul_add_one t).symm)
  have hR : HasDerivAt (fun t : ℝ => t * invGamma (t + 1))
      (1 * invGamma (s + 1) + s * deriv invGamma (s + 1)) s :=
    (hasDerivAt_id s).mul (hasDerivAt_invGamma_add_one s)
  simpa using hL'.unique hR

lemma invGamma_bounds_Ici_one :
    ∃ M0 M1 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧
      ∀ t : ℝ, 1 ≤ t → |invGamma t| ≤ M0 ∧ |deriv invGamma t| ≤ M1 + t * M0 := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_invGamma.continuousOn (s := Set.Icc (1 : ℝ) 2))
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_deriv_invGamma.continuousOn (s := Set.Icc (1 : ℝ) 2))
  have hM0_nn : 0 ≤ max M0 0 := le_max_right _ _
  have hM1_nn : 0 ≤ max M1 0 := le_max_right _ _
  refine ⟨max M0 0, max M1 0, hM0_nn, hM1_nn, ?_⟩
  have hbase : ∀ n : ℕ, ∀ r ∈ Set.Icc (1 : ℝ) 2,
      |invGamma (r + (n : ℝ))| ≤ max M0 0 ∧
      |deriv invGamma (r + (n : ℝ))| ≤ max M1 0 + (n : ℝ) * max M0 0 := by
    intro n
    induction n with
    | zero =>
      intro r hr
      simp only [Nat.cast_zero, add_zero, zero_mul]
      exact ⟨le_trans (by simpa [Real.norm_eq_abs] using hM0 r hr) (le_max_left _ _),
        le_trans (by simpa [Real.norm_eq_abs] using hM1 r hr) (le_max_left _ _)⟩
    | succ n ih =>
      intro r hr
      obtain ⟨h0, h1⟩ := ih r hr
      set u : ℝ := r + (n : ℝ)
      have hu1 : 1 ≤ u := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith [hr.1]
      have hu_pos : 0 < u := by linarith
      have hstep : r + ((n + 1 : ℕ) : ℝ) = u + 1 := by push_cast; ring
      rw [hstep]
      have hinv_eq : invGamma (u + 1) = invGamma u / u := by
        have h := invGamma_eq_mul_add_one u
        field_simp [hu_pos.ne']
        linarith
      have hder_eq : deriv invGamma (u + 1) = (deriv invGamma u - invGamma (u + 1)) / u := by
        have h := deriv_invGamma_eq u
        field_simp [hu_pos.ne']
        linarith
      have h0' : |invGamma (u + 1)| ≤ max M0 0 := by
        rw [hinv_eq, abs_div, abs_of_pos hu_pos]
        calc |invGamma u| / u ≤ |invGamma u| / 1 := by
              exact div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hu1
          _ = |invGamma u| := div_one _
          _ ≤ max M0 0 := h0
      have h1' : |deriv invGamma (u + 1)| ≤ max M1 0 + ((n + 1 : ℕ) : ℝ) * max M0 0 := by
        rw [hder_eq, abs_div, abs_of_pos hu_pos]
        calc |deriv invGamma u - invGamma (u + 1)| / u
            ≤ |deriv invGamma u - invGamma (u + 1)| / 1 := by
              exact div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hu1
          _ = |deriv invGamma u - invGamma (u + 1)| := div_one _
          _ ≤ |deriv invGamma u| + |invGamma (u + 1)| := abs_sub _ _
          _ ≤ (max M1 0 + (n : ℝ) * max M0 0) + max M0 0 := add_le_add h1 h0'
          _ = max M1 0 + ((n + 1 : ℕ) : ℝ) * max M0 0 := by push_cast; ring
      exact ⟨h0', h1'⟩
  intro t ht
  set n : ℕ := Nat.floor (t - 1)
  have hn_le : (n : ℝ) ≤ t - 1 := Nat.floor_le (by linarith)
  have hlt : t - 1 < (n : ℝ) + 1 := Nat.lt_floor_add_one (t - 1)
  set r : ℝ := t - (n : ℝ)
  have hr : r ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have htr : r + (n : ℝ) = t := by ring
  obtain ⟨h0, h1⟩ := hbase n r hr
  rw [htr] at h0 h1
  refine ⟨h0, le_trans h1 ?_⟩
  have hn_le_t : (n : ℝ) ≤ t := by linarith
  nlinarith

lemma invGamma_bounds_shift (ν : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ m : ℕ, ∀ μ ∈ Set.Icc (ν - 1 / 2) (ν + 1 / 2),
        |invGamma ((m : ℝ) + μ + 1)| ≤ B ∧
        |deriv invGamma ((m : ℝ) + μ + 1)| ≤ B * ((m : ℝ) + 1) := by
  obtain ⟨M0, M1, hM0, hM1, hIci⟩ := invGamma_bounds_Ici_one
  set K : ℕ := Nat.ceil (|ν| + 1)
  have hK : |ν| + 1 ≤ (K : ℝ) := Nat.le_ceil _
  set L : ℝ := ν - 1 / 2 + 1
  set U : ℝ := (K : ℝ) + ν + 3 / 2
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_invGamma.continuousOn (s := Set.Icc L U))
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_deriv_invGamma.continuousOn (s := Set.Icc L U))
  set B : ℝ := max (max M0 (M1 + (|ν| + 3 / 2) * M0)) (max (max C0 0) (max C1 0))
  have hB_nn : 0 ≤ B := le_trans (le_trans hM0 (le_max_left _ _)) (le_max_left _ _)
  refine ⟨B, hB_nn, fun m μ hμ => ?_⟩
  have hμ_abs : |μ| ≤ |ν| + 1 / 2 := by
    rw [abs_le]
    have h1 := neg_abs_le ν
    have h2 := le_abs_self ν
    constructor <;> linarith [hμ.1, hμ.2]
  by_cases hmK : K ≤ m
  · have ht1 : 1 ≤ (m : ℝ) + μ + 1 := by
      have hmK' : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmK
      have h3 := neg_abs_le μ
      linarith [hK, hμ_abs]
    obtain ⟨h0, h1⟩ := hIci ((m : ℝ) + μ + 1) ht1
    have hM0_le : M0 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
    have hM1_le : M1 + (|ν| + 3 / 2) * M0 ≤ B :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have ht_le : (m : ℝ) + μ + 1 ≤ (|ν| + 3 / 2) * ((m : ℝ) + 1) := by
      have hμ_le : μ ≤ |ν| + 1 / 2 := le_trans (le_abs_self μ) hμ_abs
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hν_nn : (0 : ℝ) ≤ |ν| := abs_nonneg ν
      nlinarith
    refine ⟨le_trans h0 hM0_le, ?_⟩
    calc |deriv invGamma ((m : ℝ) + μ + 1)|
        ≤ M1 + ((m : ℝ) + μ + 1) * M0 := h1
      _ ≤ M1 * ((m : ℝ) + 1) + ((|ν| + 3 / 2) * ((m : ℝ) + 1)) * M0 := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          nlinarith
      _ = (M1 + (|ν| + 3 / 2) * M0) * ((m : ℝ) + 1) := by ring
      _ ≤ B * ((m : ℝ) + 1) := by
          exact mul_le_mul_of_nonneg_right hM1_le (by positivity)
  · have hm_lt : (m : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_of_not_ge hmK)
    have hmem : (m : ℝ) + μ + 1 ∈ Set.Icc L U := by
      dsimp only [L, U]
      constructor
      · have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith [hμ.1]
      · linarith [hμ.2]
    have h0 : |invGamma ((m : ℝ) + μ + 1)| ≤ C0 := by
      simpa [Real.norm_eq_abs] using hC0 _ hmem
    have h1 : |deriv invGamma ((m : ℝ) + μ + 1)| ≤ C1 := by
      simpa [Real.norm_eq_abs] using hC1 _ hmem
    have hC0_le : max C0 0 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
    have hC1_le : max C1 0 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨le_trans (le_trans h0 (le_max_left _ _)) hC0_le, ?_⟩
    calc |deriv invGamma ((m : ℝ) + μ + 1)|
        ≤ max C1 0 := le_trans h1 (le_max_left _ _)
      _ ≤ B := hC1_le
      _ ≤ B * ((m : ℝ) + 1) := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          nlinarith

noncomputable def powSer (c : ℕ → ℝ) (y : ℝ) : ℝ := ∑' m : ℕ, c m * y ^ m

def shiftDeriv (c : ℕ → ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) * c (m + 1)

def HasFactBound (c : ℕ → ℝ) : Prop :=
  ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ m : ℕ, |c m| ≤ C * K ^ m / (m.factorial : ℝ)

lemma hasFactBound_shiftDeriv {c : ℕ → ℝ} (hc : HasFactBound c) :
    HasFactBound (shiftDeriv c) := by
  rcases hc with ⟨C, K, hC, hK, hbd⟩
  refine ⟨C * K, K, mul_nonneg hC hK, hK, fun m => ?_⟩
  unfold shiftDeriv
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
  calc ((m : ℝ) + 1) * |c (m + 1)|
      ≤ ((m : ℝ) + 1) * (C * K ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (hbd (m + 1)) (by positivity)
    _ = C * K * K ^ m / (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hm1, hmf]
        ring

lemma summable_powSer_abs {c : ℕ → ℝ} (hc : HasFactBound c) (y : ℝ) :
    Summable fun m : ℕ => |c m * y ^ m| := by
  rcases hc with ⟨C, K, hC, hK, hbd⟩
  have hsum : Summable fun m : ℕ => C * ((K * |y|) ^ m / (m.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (K * |y|)).mul_left C
  refine hsum.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_)
  rw [abs_mul, abs_pow]
  calc |c m| * |y| ^ m
      ≤ (C * K ^ m / (m.factorial : ℝ)) * |y| ^ m := by
        exact mul_le_mul_of_nonneg_right (hbd m) (pow_nonneg (abs_nonneg _) _)
    _ = C * ((K * |y|) ^ m / (m.factorial : ℝ)) := by
        rw [mul_pow]; ring

lemma summable_powSer {c : ℕ → ℝ} (hc : HasFactBound c) (y : ℝ) :
    Summable fun m : ℕ => c m * y ^ m :=
  (summable_powSer_abs hc y).of_abs

lemma hasDerivAt_powSer {c : ℕ → ℝ} (hc : HasFactBound c) (y : ℝ) :
    HasDerivAt (powSer c) (powSer (shiftDeriv c) y) y := by
  set R : ℝ := |y| + 1
  have hR : 0 < R := by positivity
  have hy_mem : y ∈ Set.Ioo (-R) R := by
    have := neg_abs_le y
    have := le_abs_self y
    exact ⟨by linarith, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, by linarith⟩
  rcases hc with ⟨C, K, hC, hK, hbd⟩
  have hu : Summable (fun m : ℕ => C * K * ((K * R) ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (K * R)).mul_left (C * K)
  set u : ℕ → ℝ := fun m => match m with
    | 0 => 0
    | k + 1 => C * K * ((K * R) ^ k / (k.factorial : ℝ))
  have hu' : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact hu
  have hderiv : HasDerivAt (fun z => ∑' m : ℕ, c m * z ^ m)
      (∑' m : ℕ, c m * ((m : ℝ) * y ^ (m - 1))) y := by
    refine hasDerivAt_tsum_of_isPreconnected (F := ℝ) (t := Set.Ioo (-R) R)
      (g := fun m z => c m * z ^ m) (g' := fun m z => c m * ((m : ℝ) * z ^ (m - 1)))
      (y₀ := 0) hu' isOpen_Ioo isPreconnected_Ioo
      (fun m z _ => ?_) (fun m z hz => ?_) h0_mem ?_ hy_mem
    · exact ((hasDerivAt_pow m z).const_mul (c m)).congr_deriv (by ring)
    · cases m with
      | zero => simp [u]
      | succ k =>
        simp only [u, Real.norm_eq_abs, Nat.add_sub_cancel, abs_mul, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        have hz_le : |z| ≤ R := by
          rw [abs_le]
          exact ⟨le_of_lt hz.1, le_of_lt hz.2⟩
        calc |c (k + 1)| * (((k + 1 : ℕ) : ℝ) * |z| ^ k)
            ≤ (C * K ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ)) *
                (((k + 1 : ℕ) : ℝ) * R ^ k) := by
              gcongr
              exact hbd (k + 1)
          _ = C * K * ((K * R) ^ k / (k.factorial : ℝ)) := by
              rw [Nat.factorial_succ, mul_pow]
              push_cast
              have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
              have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              field_simp [hk1, hkf]
              ring
    · exact summable_powSer ⟨C, K, hC, hK, hbd⟩ 0
  have htsum_eq : (∑' m : ℕ, c m * ((m : ℝ) * y ^ (m - 1))) = powSer (shiftDeriv c) y := by
    have hsum1 : Summable fun m : ℕ => c m * ((m : ℝ) * y ^ (m - 1)) := by
      refine Summable.of_norm_bounded hu' (fun m => ?_)
      cases m with
      | zero => simp [u]
      | succ k =>
        simp only [u, Real.norm_eq_abs, Nat.add_sub_cancel, abs_mul, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        have hy_le : |y| ≤ R := by linarith
        calc |c (k + 1)| * (((k + 1 : ℕ) : ℝ) * |y| ^ k)
            ≤ (C * K ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ)) *
                (((k + 1 : ℕ) : ℝ) * R ^ k) := by
              gcongr
              exact hbd (k + 1)
          _ = C * K * ((K * R) ^ k / (k.factorial : ℝ)) := by
              rw [Nat.factorial_succ, mul_pow]
              push_cast
              have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
              have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              field_simp [hk1, hkf]
              ring
    rw [hsum1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    unfold powSer shiftDeriv
    congr 1
    ext m
    push_cast
    ring
  rw [htsum_eq] at hderiv
  exact hderiv

lemma powSer_bessel_identity {c : ℕ → ℝ} (hc : HasFactBound c) (ν y : ℝ) :
    y * powSer (shiftDeriv (shiftDeriv c)) y + (ν + 1) * powSer (shiftDeriv c) y + powSer c y =
      ∑' m : ℕ, ((((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * c (m + 1)) + c m) * y ^ m := by
  have hc1 := hasFactBound_shiftDeriv hc
  have hc2 := hasFactBound_shiftDeriv hc1
  have hs0 : Summable fun m : ℕ => c m * y ^ m := summable_powSer hc y
  have hs1 : Summable fun m : ℕ => (ν + 1) * (shiftDeriv c m * y ^ m) :=
    (summable_powSer hc1 y).mul_left (ν + 1)
  have hs2_raw : Summable fun m : ℕ => y * (shiftDeriv (shiftDeriv c) m * y ^ m) :=
    (summable_powSer hc2 y).mul_left y
  have hs2 : Summable fun m : ℕ => (m : ℝ) * shiftDeriv c m * y ^ m := by
    rw [← summable_nat_add_iff 1]
    refine hs2_raw.congr (fun m => ?_)
    unfold shiftDeriv
    push_cast
    ring
  have hy_eq : y * powSer (shiftDeriv (shiftDeriv c)) y =
      ∑' m : ℕ, (m : ℝ) * shiftDeriv c m * y ^ m := by
    unfold powSer
    rw [← tsum_mul_left, hs2.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    congr 1
    ext m
    unfold shiftDeriv
    push_cast
    ring
  rw [hy_eq]
  unfold powSer
  rw [← tsum_mul_left, ← hs2.tsum_add hs1, ← (hs2.add hs1).tsum_add hs0]
  congr 1
  ext m
  unfold shiftDeriv
  ring

lemma bessel_op_of_powSer {c : ℕ → ℝ} (hc : HasFactBound c) (ν : ℝ) :
    let u : ℝ → ℝ := fun x => (x / 2) ^ ν * powSer c ((x / 2) ^ 2)
    let u' : ℝ → ℝ := fun x =>
      (1 / 2) * (ν * (x / 2) ^ (ν - 1) * powSer c ((x / 2) ^ 2) +
        2 * (x / 2) ^ (ν + 1) * powSer (shiftDeriv c) ((x / 2) ^ 2))
    let u'' : ℝ → ℝ := fun x =>
      (1 / 4) * (ν * (ν - 1) * (x / 2) ^ (ν - 2) * powSer c ((x / 2) ^ 2) +
        2 * (2 * ν + 1) * (x / 2) ^ ν * powSer (shiftDeriv c) ((x / 2) ^ 2) +
        4 * (x / 2) ^ (ν + 2) * powSer (shiftDeriv (shiftDeriv c)) ((x / 2) ^ 2))
    (∀ x, 0 < x → HasDerivAt u (u' x) x) ∧
    (∀ x, 0 < x → HasDerivAt u' (u'' x) x) ∧
    (∀ x, 0 < x →
      x ^ 2 * u'' x + x * u' x + (x ^ 2 - ν ^ 2) * u x =
        4 * (x / 2) ^ (ν + 2) *
          ∑' m : ℕ, ((((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * c (m + 1)) + c m) *
            ((x / 2) ^ 2) ^ m) := by
  have hc1 := hasFactBound_shiftDeriv hc
  have hhalf : ∀ x : ℝ, HasDerivAt (fun z => z / 2) (1 / 2) x := fun x =>
    ((hasDerivAt_id x).div_const (2 : ℝ)).congr_deriv (by ring)
  have hsq : ∀ x : ℝ, HasDerivAt (fun z => (z / 2) ^ 2) (x / 2) x := fun x =>
    ((hhalf x).pow 2).congr_deriv (by ring)
  have hrpow : ∀ (α x : ℝ), 0 < x →
      HasDerivAt (fun z => (z / 2) ^ α) ((1 / 2) * α * (x / 2) ^ (α - 1)) x := by
    intro α x hx
    have hx2 : 0 < x / 2 := by positivity
    exact (hasDerivAt_comp_real (hhalf x)
      (Real.hasDerivAt_rpow_const (Or.inl hx2.ne') (p := α))).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hx2 : 0 < x / 2 := by positivity
    have h1 := hrpow ν x hx
    have h2 := hasDerivAt_comp_real (hsq x) (hasDerivAt_powSer hc ((x / 2) ^ 2))
    refine (h1.mul h2).congr_deriv ?_
    have hp : (x / 2) ^ ν * (x / 2) = (x / 2) ^ (ν + 1) := by
      rw [Real.rpow_add hx2, Real.rpow_one]
    calc (1 / 2) * ν * (x / 2) ^ (ν - 1) * powSer c ((x / 2) ^ 2) +
          (x / 2) ^ ν * (powSer (shiftDeriv c) ((x / 2) ^ 2) * (x / 2))
        = (1 / 2) * (ν * (x / 2) ^ (ν - 1) * powSer c ((x / 2) ^ 2) +
            2 * ((x / 2) ^ ν * (x / 2)) * powSer (shiftDeriv c) ((x / 2) ^ 2)) := by ring
      _ = (1 / 2) * (ν * (x / 2) ^ (ν - 1) * powSer c ((x / 2) ^ 2) +
            2 * (x / 2) ^ (ν + 1) * powSer (shiftDeriv c) ((x / 2) ^ 2)) := by rw [hp]
  · intro x hx
    have hx2 : 0 < x / 2 := by positivity
    have ha1 := (hrpow (ν - 1) x hx).const_mul ν
    have ha2 := hasDerivAt_comp_real (hsq x) (hasDerivAt_powSer hc ((x / 2) ^ 2))
    have hb1 := (hrpow (ν + 1) x hx).const_mul 2
    have hb2 := hasDerivAt_comp_real (hsq x) (hasDerivAt_powSer hc1 ((x / 2) ^ 2))
    refine (((ha1.mul ha2).add (hb1.mul hb2)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have hp1 : (x / 2) ^ (ν - 1) * (x / 2) = (x / 2) ^ ν := by
      rw [← Real.rpow_add_one hx2.ne']; ring_nf
    have hp2 : (x / 2) ^ (ν + 1) * (x / 2) = (x / 2) ^ (ν + 2) := by
      rw [← Real.rpow_add_one hx2.ne']; ring_nf
    have hp3 : (x / 2) ^ (ν - 1 - 1) = (x / 2) ^ (ν - 2) := by ring_nf
    have hp4 : (x / 2) ^ (ν + 1 - 1) = (x / 2) ^ ν := by ring_nf
    rw [hp3, hp4]
    calc (1 / 2) * (ν * ((1 / 2) * (ν - 1) * (x / 2) ^ (ν - 2)) * powSer c ((x / 2) ^ 2) +
            ν * (x / 2) ^ (ν - 1) * (powSer (shiftDeriv c) ((x / 2) ^ 2) * (x / 2)) +
            (2 * ((1 / 2) * (ν + 1) * (x / 2) ^ ν) * powSer (shiftDeriv c) ((x / 2) ^ 2) +
              2 * (x / 2) ^ (ν + 1) *
                (powSer (shiftDeriv (shiftDeriv c)) ((x / 2) ^ 2) * (x / 2))))
        = (1 / 4) * (ν * (ν - 1) * (x / 2) ^ (ν - 2) * powSer c ((x / 2) ^ 2) +
          2 * ν * ((x / 2) ^ (ν - 1) * (x / 2)) * powSer (shiftDeriv c) ((x / 2) ^ 2) +
          2 * (ν + 1) * (x / 2) ^ ν * powSer (shiftDeriv c) ((x / 2) ^ 2) +
          4 * ((x / 2) ^ (ν + 1) * (x / 2)) * powSer (shiftDeriv (shiftDeriv c)) ((x / 2) ^ 2)) := by ring
      _ = (1 / 4) * (ν * (ν - 1) * (x / 2) ^ (ν - 2) * powSer c ((x / 2) ^ 2) +
          2 * (2 * ν + 1) * (x / 2) ^ ν * powSer (shiftDeriv c) ((x / 2) ^ 2) +
          4 * (x / 2) ^ (ν + 2) * powSer (shiftDeriv (shiftDeriv c)) ((x / 2) ^ 2)) := by
            rw [hp1, hp2]; ring
  · intro x hx
    have hx2 : 0 < x / 2 := by positivity
    have hxt : x = 2 * (x / 2) := by ring
    have ht_m2 : (x / 2) ^ 2 * (x / 2) ^ (ν - 2) = (x / 2) ^ ν := by
      calc (x / 2) ^ 2 * (x / 2) ^ (ν - 2)
          = (x / 2) ^ (2 : ℝ) * (x / 2) ^ (ν - 2) := by norm_cast
        _ = (x / 2) ^ (2 + (ν - 2)) := (Real.rpow_add hx2 2 (ν - 2)).symm
        _ = (x / 2) ^ ν := by ring_nf
    have ht_m1 : (x / 2) * (x / 2) ^ (ν - 1) = (x / 2) ^ ν := by
      calc (x / 2) * (x / 2) ^ (ν - 1)
          = (x / 2) ^ (1 : ℝ) * (x / 2) ^ (ν - 1) := by rw [Real.rpow_one]
        _ = (x / 2) ^ (1 + (ν - 1)) := (Real.rpow_add hx2 1 (ν - 1)).symm
        _ = (x / 2) ^ ν := by ring_nf
    have ht_p1 : (x / 2) * (x / 2) ^ (ν + 1) = (x / 2) ^ (ν + 2) := by
      calc (x / 2) * (x / 2) ^ (ν + 1)
          = (x / 2) ^ (1 : ℝ) * (x / 2) ^ (ν + 1) := by rw [Real.rpow_one]
        _ = (x / 2) ^ (1 + (ν + 1)) := (Real.rpow_add hx2 1 (ν + 1)).symm
        _ = (x / 2) ^ (ν + 2) := by ring_nf
    have ht_p2 : (x / 2) ^ 2 * (x / 2) ^ ν = (x / 2) ^ (ν + 2) := by
      calc (x / 2) ^ 2 * (x / 2) ^ ν
          = (x / 2) ^ (2 : ℝ) * (x / 2) ^ ν := by norm_cast
        _ = (x / 2) ^ (2 + ν) := (Real.rpow_add hx2 2 ν).symm
        _ = (x / 2) ^ (ν + 2) := by ring_nf
    rw [← powSer_bessel_identity hc ν ((x / 2) ^ 2)]
    dsimp only
    set t : ℝ := x / 2
    have hx2t : x = 2 * t := hxt
    rw [hx2t]
    calc (2 * t) ^ 2 * ((1 / 4) * (ν * (ν - 1) * t ^ (ν - 2) * powSer c (t ^ 2) +
            2 * (2 * ν + 1) * t ^ ν * powSer (shiftDeriv c) (t ^ 2) +
            4 * t ^ (ν + 2) * powSer (shiftDeriv (shiftDeriv c)) (t ^ 2))) +
          (2 * t) * ((1 / 2) * (ν * t ^ (ν - 1) * powSer c (t ^ 2) +
            2 * t ^ (ν + 1) * powSer (shiftDeriv c) (t ^ 2))) +
          ((2 * t) ^ 2 - ν ^ 2) * (t ^ ν * powSer c (t ^ 2))
        = (ν * (ν - 1) * (t ^ 2 * t ^ (ν - 2)) + ν * (t * t ^ (ν - 1)) - ν ^ 2 * t ^ ν +
            4 * (t ^ 2 * t ^ ν)) * powSer c (t ^ 2) +
          (2 * (2 * ν + 1) * (t ^ 2 * t ^ ν) + 2 * (t * t ^ (ν + 1))) *
            powSer (shiftDeriv c) (t ^ 2) +
          4 * t ^ (ν + 2) * (t ^ 2 * powSer (shiftDeriv (shiftDeriv c)) (t ^ 2)) := by ring
      _ = 4 * t ^ (ν + 2) *
            (t ^ 2 * powSer (shiftDeriv (shiftDeriv c)) (t ^ 2) +
              (ν + 1) * powSer (shiftDeriv c) (t ^ 2) + powSer c (t ^ 2)) := by
          rw [ht_m2, ht_m1, ht_p1, ht_p2]; ring

noncomputable def jCoeff (ν : ℝ) (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * invGamma ((m : ℝ) + ν + 1) / (m.factorial : ℝ)

lemma hasFactBound_jCoeff (ν : ℝ) : HasFactBound (jCoeff ν) := by
  obtain ⟨B, hB, hbd⟩ := invGamma_bounds_shift ν
  refine ⟨B, 1, hB, zero_le_one, fun m => ?_⟩
  unfold jCoeff
  rw [one_pow, mul_one, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (m.factorial : ℝ))]
  have hmem : ν ∈ Set.Icc (ν - 1 / 2) (ν + 1 / 2) := ⟨by linarith, by linarith⟩
  exact div_le_div_of_nonneg_right (hbd m ν hmem).1 (by positivity)

lemma besselJ_eq_powSer (ν x : ℝ) (hx : 0 < x) :
    besselJ ν x = (x / 2) ^ ν * powSer (jCoeff ν) ((x / 2) ^ 2) := by
  unfold besselJ powSer jCoeff invGamma
  rw [← tsum_mul_left]
  congr 1
  ext m
  have hx2 : 0 < x / 2 := by positivity
  have hpow : (x / 2) ^ (2 * (m : ℝ) + ν) = (x / 2) ^ ν * ((x / 2) ^ 2) ^ m := by
    rw [add_comm, Real.rpow_add hx2, ← pow_mul, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [hpow]
  ring

lemma jCoeff_recurrence (ν : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * jCoeff ν (m + 1) + jCoeff ν m = 0 := by
  unfold jCoeff
  have hinv := invGamma_eq_mul_add_one ((m : ℝ) + ν + 1)
  have harg : ((m + 1 : ℕ) : ℝ) + ν + 1 = (m : ℝ) + ν + 1 + 1 := by push_cast; ring
  rw [harg, Nat.factorial_succ, pow_succ, hinv]
  push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm1, hmf]
  ring

lemma besselJ_ode (ν : ℝ) :
    ∃ J' J'' : ℝ → ℝ,
      (∀ x, 0 < x → HasDerivAt (besselJ ν) (J' x) x) ∧
      (∀ x, 0 < x → HasDerivAt J' (J'' x) x) ∧
      (∀ x, 0 < x → x ^ 2 * J'' x + x * J' x + (x ^ 2 - ν ^ 2) * besselJ ν x = 0) := by
  have h := bessel_op_of_powSer (hasFactBound_jCoeff ν) ν
  dsimp only at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨_, _, ?_, h2, ?_⟩
  · intro x hx
    have hev : (fun z => (z / 2) ^ ν * powSer (jCoeff ν) ((z / 2) ^ 2)) =ᶠ[𝓝 x] besselJ ν := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      exact (besselJ_eq_powSer ν z hz).symm
    exact (h1 x hx).congr_of_eventuallyEq hev.symm
  · intro x hx
    rw [besselJ_eq_powSer ν x hx]
    have hx3 := h3 x hx
    have hzero : (∑' m : ℕ, ((((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * jCoeff ν (m + 1)) +
        jCoeff ν m) * ((x / 2) ^ 2) ^ m) = 0 := by
      simp [jCoeff_recurrence]
    rw [hzero, mul_zero] at hx3
    exact hx3

end MO116682Proof

end

namespace Sz
open Set

/-- complex phase vector -/
noncomputable def ZZ (N : ℝ) (w p : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((w x : ℂ) + Complex.I * (p x : ℂ) / (N : ℂ)) * Complex.exp (Complex.I * (N : ℂ) * (x : ℂ))

lemma norm_expI (N x : ℝ) : ‖Complex.exp (Complex.I * (N : ℂ) * (x : ℂ))‖ = 1 := by
  have : Complex.I * (N : ℂ) * (x : ℂ) = ((N * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma hasDerivAt_ZZ {N : ℝ} (hN : 0 < N) {w p : ℝ → ℝ} {d x : ℝ}
    (hw : HasDerivAt w (p x) x) (hp : HasDerivAt p d x) :
    HasDerivAt (ZZ N w p)
      ((Complex.I / (N : ℂ)) * ((d + N ^ 2 * w x : ℝ) : ℂ) *
        Complex.exp (Complex.I * (N : ℂ) * (x : ℂ))) x := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : HasDerivAt (fun y : ℝ => (w y : ℂ)) (p x : ℂ) x := hw.ofReal_comp
  have h2 : HasDerivAt (fun y : ℝ => (p y : ℂ)) (d : ℂ) x := hp.ofReal_comp
  have h3 : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
  have h4 : HasDerivAt (fun y : ℝ => Complex.I * (N : ℂ) * (y : ℂ)) (Complex.I * (N : ℂ)) x := by
    simpa using h3.const_mul (Complex.I * (N : ℂ))
  have h5 := h4.cexp
  have h6 : HasDerivAt (fun y : ℝ => (w y : ℂ) + Complex.I * (p y : ℂ) / (N : ℂ))
      ((p x : ℂ) + Complex.I * (d : ℂ) / (N : ℂ)) x := by
    exact h1.add ((h2.const_mul Complex.I).div_const _)
  refine (h6.mul h5).congr_deriv ?_
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

lemma norm_ZZ (N : ℝ) (w p : ℝ → ℝ) (x : ℝ) :
    ‖ZZ N w p x‖ = ‖((w x : ℂ) + Complex.I * (p x : ℂ) / (N : ℂ))‖ := by
  unfold ZZ
  rw [norm_mul, norm_expI, mul_one]

lemma abs_le_norm_ZZ (N : ℝ) (w p : ℝ → ℝ) (x : ℝ) : |w x| ≤ ‖ZZ N w p x‖ := by
  rw [norm_ZZ]
  have h : ((w x : ℂ) + Complex.I * (p x : ℂ) / (N : ℂ)).re = w x := by
    have : (w x : ℂ) + Complex.I * (p x : ℂ) / (N : ℂ) =
        (w x : ℂ) + ((p x / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]; simp
  calc |w x| = |((w x : ℂ) + Complex.I * (p x : ℂ) / (N : ℂ)).re| := by rw [h]
    _ ≤ _ := Complex.abs_re_le_norm _

lemma norm_ZZ_le {N : ℝ} (hN : 0 < N) (w p : ℝ → ℝ) (x : ℝ) :
    ‖ZZ N w p x‖ ≤ |w x| + |p x| / N := by
  rw [norm_ZZ]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hN]

lemma ZZ_re (N : ℝ) (w p : ℝ → ℝ) (x : ℝ) :
    w x = (ZZ N w p x * Complex.exp (-(Complex.I * (N : ℂ) * (x : ℂ)))).re := by
  unfold ZZ
  rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have : (w x : ℂ) + Complex.I * (p x : ℂ) / (N : ℂ) =
        (w x : ℂ) + ((p x / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this]; simp

lemma norm_ZZ_deriv {N : ℝ} (hN : 0 < N) (r x : ℝ) :
    ‖(Complex.I / (N : ℂ)) * ((r : ℝ) : ℂ) *
        Complex.exp (Complex.I * (N : ℂ) * (x : ℂ))‖ = |r| / N := by
  rw [norm_mul, norm_expI, mul_one, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hN]
  ring

/-- Gronwall type energy bound for a perturbed oscillator. -/
lemma energy_bound {a b N K M : ℝ} (ha : 0 < a) (hN : 0 < N) (hK : 0 ≤ K) (hM : 0 < M)
    {w p d : ℝ → ℝ}
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (p x) x) (hp : ∀ x ∈ Icc a b, HasDerivAt p (d x) x)
    (hd : ∀ x ∈ Icc a b, |d x + N ^ 2 * w x| ≤ K / x ^ 2 * |w x| + M) :
    ∀ x ∈ Icc a b, |w x| ≤
      Real.exp (K / (N * a)) * (|w a| + |p a| / N + 2 * M / N * (x - a)) := by
  have hcont : ContinuousOn (ZZ N w p) (Icc a b) := fun x hx =>
    (hasDerivAt_ZZ hN (hw x hx) (hp x hx)).continuousAt.continuousWithinAt
  set E0 : ℝ := |w a| + |p a| / N with hE0
  have hE0n : 0 ≤ E0 := by positivity
  let B : ℝ → ℝ := fun x => Real.exp (K / (N * a) - K / (N * x)) * (E0 + 2 * M / N * (x - a))
  let B' : ℝ → ℝ := fun x => Real.exp (K / (N * a) - K / (N * x)) * (K / (N * x ^ 2)) *
      (E0 + 2 * M / N * (x - a)) + Real.exp (K / (N * a) - K / (N * x)) * (2 * M / N)
  have hB : ∀ x ∈ Icc a b, HasDerivAt B (B' x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 : HasDerivAt (fun y : ℝ => K / (N * a) - K / (N * y)) (K / (N * x ^ 2)) x := by
      have h2 : HasDerivAt (fun y : ℝ => N * y) N x := by
        simpa using (hasDerivAt_id x).const_mul N
      have h3 := ((h2.fun_inv (by positivity : N * x ≠ 0)).const_mul K).const_sub (K / (N * a))
      refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
      · field_simp
      · exact Filter.Eventually.of_forall fun y => by simp [div_eq_mul_inv]
    have h4 : HasDerivAt (fun y : ℝ => E0 + 2 * M / N * (y - a)) (2 * M / N) x := by
      simpa using (((hasDerivAt_id x).sub_const a).const_mul (2 * M / N)).const_add E0
    exact h1.exp.mul h4
  have key := image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := ZZ N w p) hcont
    (fun x hx => (hasDerivAt_ZZ hN (hw x ⟨hx.1, hx.2.le⟩) (hp x ⟨hx.1, hx.2.le⟩)).hasDerivWithinAt)
    (B := B) (B' := B') (by
      simp only [B, sub_self, Real.exp_zero, one_mul, mul_zero, add_zero]
      exact norm_ZZ_le hN w p a)
    (fun x hx => (hB x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hB x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
    (by
      intro x hx hxB
      have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
      rw [norm_ZZ_deriv hN]
      have h1 := hd x ⟨hx.1, hx.2.le⟩
      have h2 : |w x| ≤ B x := hxB ▸ abs_le_norm_ZZ N w p x
      have hexp : 1 ≤ Real.exp (K / (N * a) - K / (N * x)) := by
        apply Real.one_le_exp
        rw [sub_nonneg]
        apply div_le_div_of_nonneg_left hK (by positivity)
        exact mul_le_mul_of_nonneg_left hx.1 hN.le
      have h3 : B' x = K / x ^ 2 * B x / N +
          Real.exp (K / (N * a) - K / (N * x)) * (2 * M / N) := by
        simp only [B, B']
        field_simp
      rw [h3]
      have h4 : |d x + N ^ 2 * w x| / N ≤ K / x ^ 2 * B x / N + M / N := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hN.le
        refine h1.trans ?_
        gcongr
      have h5 : M / N < Real.exp (K / (N * a) - K / (N * x)) * (2 * M / N) := by
        have : 0 < M / N := by positivity
        calc M / N < 1 * (2 * M / N) := by rw [one_mul, mul_div_assoc]; linarith
          _ ≤ _ := by gcongr
      linarith)
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  refine (abs_le_norm_ZZ N w p x).trans ((key hx).trans ?_)
  simp only [B]
  have : 0 ≤ x - a := by linarith [hx.1]
  gcongr
  have : 0 ≤ K / (N * x) := by positivity
  linarith

/-- phase vector variation when the defect is bounded -/
lemma ZZ_sub_le {a b N D : ℝ} (hN : 0 < N) {w p d : ℝ → ℝ}
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (p x) x) (hp : ∀ x ∈ Icc a b, HasDerivAt p (d x) x)
    (hd : ∀ x ∈ Icc a b, |d x + N ^ 2 * w x| ≤ D) :
    ∀ x ∈ Icc a b, ‖ZZ N w p x - ZZ N w p a‖ ≤ D / N * (x - a) := by
  apply norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun x => (Complex.I / (N : ℂ)) * ((d x + N ^ 2 * w x : ℝ) : ℂ) *
        Complex.exp (Complex.I * (N : ℂ) * (x : ℂ)))
  · intro x hx
    exact (hasDerivAt_ZZ hN (hw x hx) (hp x hx)).hasDerivWithinAt
  · intro x hx
    rw [norm_ZZ_deriv hN]
    exact div_le_div_of_nonneg_right (hd x ⟨hx.1, hx.2.le⟩) hN.le

/-- phase vector variation when the defect decays like the inverse square -/
lemma ZZ_sub_le_inv {a b N D : ℝ} (ha : 0 < a) (hN : 0 < N) {w p d : ℝ → ℝ}
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (p x) x) (hp : ∀ x ∈ Icc a b, HasDerivAt p (d x) x)
    (hd : ∀ x ∈ Icc a b, |d x + N ^ 2 * w x| ≤ D / x ^ 2) :
    ∀ x ∈ Icc a b, ‖ZZ N w p x - ZZ N w p a‖ ≤ D / N * (1 / a - 1 / x) := by
  intro x hx
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := a) (b := b)
    (f := fun x => ZZ N w p x - ZZ N w p a)
    (f' := fun x => (Complex.I / (N : ℂ)) * ((d x + N ^ 2 * w x : ℝ) : ℂ) *
        Complex.exp (Complex.I * (N : ℂ) * (x : ℂ)))
    (B := fun x => D / N * (1 / a - 1 / x)) (B' := fun x => D / N * (1 / x ^ 2)) ?_ ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy
    exact ((hasDerivAt_ZZ hN (hw y hy) (hp y hy)).sub_const _).continuousAt.continuousWithinAt
  · intro y hy
    exact ((hasDerivAt_ZZ hN (hw y ⟨hy.1, hy.2.le⟩) (hp y ⟨hy.1, hy.2.le⟩)).sub_const _).hasDerivWithinAt
  · simp
  · intro y hy
    have hy0 : y ≠ 0 := (lt_of_lt_of_le ha hy.1).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  · intro y hy
    have hy0 : y ≠ 0 := (lt_of_lt_of_le ha hy.1).ne'
    have h := (((hasDerivAt_inv hy0).const_sub (1 / a)).const_mul (D / N)).hasDerivWithinAt (s := Ici y)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_ ?_
    · field_simp
    · exact Filter.Eventually.of_forall fun z => by simp
    · simp
  · intro y hy
    rw [norm_ZZ_deriv hN]
    have := div_le_div_of_nonneg_right (hd y ⟨hy.1, hy.2.le⟩) hN.le
    refine this.trans (le_of_eq ?_)
    ring

end Sz

namespace Sz
open Real

/-- normalized Gamma ratio -/
noncomputable def rG (α : ℝ) (n : ℕ) : ℝ := Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)

noncomputable def RG (α : ℝ) (n : ℕ) : ℝ := rG α n / (n : ℝ) ^ α

lemma Gamma_add_le {x s : ℝ} (hx : 0 < x) (h0 : 0 < s) (h1 : s < 1) :
    Real.Gamma (x + s) ≤ x ^ s * Real.Gamma x := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx (by linarith : 0 < x + 1)
    (by linarith : 0 < 1 - s) h0 (by ring)
  have hG := Real.Gamma_pos_of_pos hx
  have e : (1 - s) * x + s * (x + 1) = x + s := by ring
  rw [e, Real.Gamma_add_one hx.ne', Real.mul_rpow hx.le hG.le] at h
  refine h.trans (le_of_eq ?_)
  have : Real.Gamma x ^ (1 - s) * Real.Gamma x ^ s = Real.Gamma x := by
    rw [← Real.rpow_add hG]; simp
  linear_combination x ^ s * this

lemma RG_base {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) {n : ℕ} (hn : 1 ≤ n) :
    |RG s n - 1| ≤ 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by positivity
  rcases h0.eq_or_lt with h | h
  · subst h
    unfold RG rG
    rw [add_zero, Real.Gamma_nat_eq_factorial, Real.rpow_zero, div_self hf.ne']
    simp
  have hp : (0 : ℝ) < (n : ℝ) ^ s := by positivity
  have up : Real.Gamma ((n : ℝ) + s + 1) ≤ ((n : ℝ) + 1) ^ s * n.factorial := by
    have := Gamma_add_le (by linarith : (0 : ℝ) < (n : ℝ) + 1) h h1
    rw [Real.Gamma_nat_eq_factorial] at this
    have e : (n : ℝ) + s + 1 = (n : ℝ) + 1 + s := by ring
    rwa [e]
  have lo : (n : ℝ) ^ s * n.factorial ≤ Real.Gamma ((n : ℝ) + s + 1) := by
    have hns : 0 < (n : ℝ) + s := by linarith
    have h2 := Gamma_add_le hns (by linarith : 0 < 1 - s) (by linarith : 1 - s < 1)
    have e : (n : ℝ) + s + (1 - s) = (n : ℝ) + 1 := by ring
    rw [e, Real.Gamma_nat_eq_factorial] at h2
    rw [Real.Gamma_add_one hns.ne']
    have e2 : ((n : ℝ) + s) = ((n : ℝ) + s) ^ s * ((n : ℝ) + s) ^ (1 - s) := by
      rw [← Real.rpow_add hns]; simp
    calc (n : ℝ) ^ s * n.factorial ≤ ((n : ℝ) + s) ^ s *
          (((n : ℝ) + s) ^ (1 - s) * Real.Gamma ((n : ℝ) + s)) := by
          apply mul_le_mul _ h2 hf.le (by positivity)
          exact Real.rpow_le_rpow hn0.le (by linarith) h.le
      _ = _ := by rw [← mul_assoc, ← e2]
  unfold RG rG
  rw [div_div]
  have h3 : 1 ≤ Real.Gamma ((n : ℝ) + s + 1) / (n.factorial * (n : ℝ) ^ s) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h4 : Real.Gamma ((n : ℝ) + s + 1) / (n.factorial * (n : ℝ) ^ s) ≤ 1 + 1 / n := by
    rw [div_le_iff₀ (by positivity)]
    refine up.trans ?_
    have h5 : ((n : ℝ) + 1) ^ s ≤ (1 + 1 / n) * (n : ℝ) ^ s := by
      have h6 : (n : ℝ) + 1 = (1 + 1 / n) * n := by field_simp
      rw [h6, Real.mul_rpow (by positivity) hn0.le]
      gcongr
      calc (1 + 1 / (n : ℝ)) ^ s ≤ (1 + 1 / (n : ℝ)) ^ (1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le _ h1.le
            have : 0 < 1 / (n : ℝ) := by positivity
            linarith
        _ = _ := Real.rpow_one _
    calc _ ≤ ((1 + 1 / n) * (n : ℝ) ^ s) * n.factorial := by gcongr
      _ = _ := by ring
  rw [abs_of_nonneg (by linarith)]
  linarith

def RGb (α : ℝ) : Prop := ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → |RG α n - 1| ≤ C / n

lemma RGb_succ {α : ℝ} (h : RGb α) : RGb (α + 1) := by
  obtain ⟨C, n₀, hC, hn₀, h⟩ := h
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (|α| + 1)
  refine ⟨(1 + |α + 1|) * C + |α + 1| + 1, max n₀ n₁, by positivity, le_max_of_le_left hn₀, ?_⟩
  intro n hn
  have h1 := h n (le_trans (le_max_left _ _) hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn₀.trans (le_trans (le_max_left _ _) hn)
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : (n₁ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hpos : 0 < (n : ℝ) + α + 1 := by linarith [neg_abs_le α]
  have e : RG (α + 1) n = (1 + (α + 1) / n) * RG α n := by
    unfold RG rG
    have e1 : (n : ℝ) + (α + 1) + 1 = ((n : ℝ) + α + 1) + 1 := by ring
    rw [e1, Real.Gamma_add_one hpos.ne', Real.rpow_add_one hn0.ne']
    have : (n : ℝ) ^ α ≠ 0 := by positivity
    field_simp
    ring
  have e2 : RG (α + 1) n - 1 = (1 + (α + 1) / n) * (RG α n - 1) + (α + 1) / n := by rw [e]; ring
  rw [e2]
  have h3 : |(α + 1) / (n : ℝ)| = |α + 1| / n := by rw [abs_div, abs_of_pos hn0]
  have h4 : |α + 1| / (n : ℝ) ≤ |α + 1| := div_le_self (abs_nonneg _) hn1
  calc _ ≤ |1 + (α + 1) / (n : ℝ)| * |RG α n - 1| + |(α + 1) / (n : ℝ)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
    _ ≤ (1 + |α + 1|) * (C / n) + |α + 1| / n := by
        have h5 : |1 + (α + 1) / (n : ℝ)| ≤ 1 + |α + 1| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_one, h3]; linarith
        rw [h3]
        gcongr
    _ ≤ ((1 + |α + 1|) * C + |α + 1| + 1) / n := by
        rw [← mul_div_assoc, ← add_div]
        apply div_le_div_of_nonneg_right _ hn0.le
        linarith

lemma RGb_pred {α : ℝ} (h : RGb α) : RGb (α - 1) := by
  obtain ⟨C, n₀, hC, hn₀, h⟩ := h
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 * |α| + 1)
  refine ⟨2 * C + 2 * |α|, max n₀ n₁, by positivity, le_max_of_le_left hn₀, ?_⟩
  intro n hn
  have h1 := h n (le_trans (le_max_left _ _) hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn₀.trans (le_trans (le_max_left _ _) hn)
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : (n₁ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hpos : (n : ℝ) / 2 ≤ (n : ℝ) + α := by linarith [neg_abs_le α]
  have hpos' : 0 < (n : ℝ) + α := by linarith
  have e : RG (α - 1) n = n / (n + α) * RG α n := by
    unfold RG rG
    have e1 : (n : ℝ) + (α - 1) + 1 = (n : ℝ) + α := by ring
    rw [e1, Real.Gamma_add_one hpos'.ne', Real.rpow_sub_one hn0.ne']
    have : (n : ℝ) ^ α ≠ 0 := by positivity
    field_simp
  have e2 : RG (α - 1) n - 1 = n / (n + α) * (RG α n - 1) - α / (n + α) := by
    rw [e]; field_simp; ring
  rw [e2]
  have h3 : (n : ℝ) / (n + α) ≤ 2 := by rw [div_le_iff₀ hpos']; linarith
  have h3' : 0 ≤ (n : ℝ) / (n + α) := by positivity
  have h4 : |α / ((n : ℝ) + α)| ≤ 2 * |α| / n := by
    rw [abs_div, abs_of_pos hpos', div_le_div_iff₀ hpos' hn0]
    nlinarith [abs_nonneg α]
  calc _ ≤ |(n : ℝ) / (n + α)| * |RG α n - 1| + |α / ((n : ℝ) + α)| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
    _ ≤ 2 * (C / n) + 2 * |α| / n := by
        rw [abs_of_nonneg h3']
        gcongr
    _ = _ := by ring

lemma RGb_all (α : ℝ) : RGb α := by
  have key : ∀ k : ℤ, RGb (Int.fract α + k) := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      refine ⟨1, 1, one_pos, le_rfl, fun n hn => ?_⟩
      simpa using RG_base (Int.fract_nonneg α) (Int.fract_lt_one α) hn
    | succ k ih =>
      have := RGb_succ ih
      convert this using 1
      push_cast; ring
    | pred k ih =>
      have := RGb_pred ih
      convert this using 1
      push_cast; ring
  have := key ⌊α⌋
  rwa [Int.fract_add_floor] at this

lemma RG_pos {α : ℝ} {n : ℕ} (hn : 1 ≤ n) (h : 0 < (n : ℝ) + α + 1) : 0 < RG α n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold RG rG
  have := Real.Gamma_pos_of_pos h
  positivity

lemma RG_tendsto (α : ℝ) : Filter.Tendsto (RG α) Filter.atTop (nhds 1) := by
  obtain ⟨C, n₀, hC, hn₀, h⟩ := RGb_all α
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => dist_nonneg)
    (Filter.eventually_atTop.mpr ⟨n₀, fun n hn => ?_⟩) (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [Real.dist_eq]; exact h n hn

lemma central_eq (m : ℕ) (hm : 1 ≤ m) :
    ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2 * 2 ^ (2 * m)) =
      RG (-(1 / 2)) m * (m : ℝ) ^ (-(1 / 2 : ℝ)) / √π := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Real.Gamma_mul_Gamma_add_half ((m : ℝ) + 1 / 2)
  have e1 : (m : ℝ) + 1 / 2 + 1 / 2 = m + 1 := by ring
  have e2 : 2 * ((m : ℝ) + 1 / 2) = ((2 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e3 : 1 - (((2 * m : ℕ) : ℝ) + 1) = -((2 * m : ℕ) : ℝ) := by ring
  rw [e1, e2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, e3,
    Real.rpow_neg (by norm_num), Real.rpow_natCast] at h
  unfold RG rG
  have e4 : (m : ℝ) + -(1 / 2) + 1 = m + 1 / 2 := by ring
  rw [e4]
  have hp : (0 : ℝ) < (m : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hpi : 0 < √π := by positivity
  have hf : (0 : ℝ) < m.factorial := by positivity
  field_simp
  have h2 : (0 : ℝ) < 2 ^ (2 * m) := by positivity
  field_simp at h
  linarith

end Sz

namespace Sz
open Finset OMA.S_mo_358951

lemma realChoose_zero (x : ℝ) : realChoose x 0 = 1 := by simp [realChoose]

lemma realChoose_succ (x : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * realChoose x (k + 1) = (x - k) * realChoose x k := by
  unfold realChoose
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  have h : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma ringChoose_succ (x : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose x (k + 1) = (x - k) * Ring.choose x k := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose x (k + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose x k
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, h2] at h1
  have h : (k.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((Polynomial.X - (k : Polynomial ℤ)).smeval x : ℝ) = x - k := by
    rw [Polynomial.smeval_sub, Polynomial.smeval_X, pow_one, Polynomial.smeval_natCast]
    simp
  rw [h3, nsmul_eq_mul, nsmul_eq_mul, Nat.factorial_succ] at h1
  push_cast at h1
  apply mul_left_cancel₀ h
  linarith

lemma realChoose_eq (x : ℝ) (k : ℕ) : realChoose x k = Ring.choose x k := by
  induction k with
  | zero => simp [realChoose]
  | succ k ih =>
    have h1 := realChoose_succ x k
    have h2 := ringChoose_succ x k
    rw [ih, ← h2] at h1
    exact mul_left_cancel₀ (by positivity) h1

lemma realChoose_vandermonde (x y : ℝ) (j : ℕ) :
    ∑ i ∈ range (j + 1), realChoose x i * realChoose y (j - i) = realChoose (x + y) j := by
  rw [realChoose_eq, Ring.add_choose_eq j (Commute.all x y),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Ring.choose x a * Ring.choose y b)]
  exact Finset.sum_congr rfl fun i _ => by rw [realChoose_eq, realChoose_eq]

lemma realChoose_trinomial (x : ℝ) (p q : ℕ) :
    realChoose x (p + q) * ((p + q).choose q : ℝ) = realChoose x p * realChoose (x - p) q := by
  unfold realChoose
  rw [Finset.prod_range_add]
  have h := Nat.add_choose_mul_factorial_mul_factorial p q
  have h' : (((p + q).choose p : ℕ) : ℝ) * p.factorial * q.factorial = (p + q).factorial := by
    rw [← Nat.choose_symm_add] at h
    exact_mod_cast h
  have hs : (p + q).choose q = (p + q).choose p := by
    rw [Nat.choose_symm_add]
  rw [hs]
  have h1 : (p.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (q.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((p + q).factorial : ℝ) ≠ 0 := by positivity
  have h4 : ∏ i ∈ range q, (x - ((p + i : ℕ) : ℝ)) = ∏ i ∈ range q, (x - (p : ℝ) - (i : ℝ)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    push_cast; ring
  rw [h4]
  field_simp
  rw [← h']
  ring

/-- reflected form of the Jacobi sum -/
lemma jacobi_reflect (α β : ℝ) (n : ℕ) (x : ℝ) :
    jacobi α β n x = ∑ i ∈ range (n + 1),
      realChoose ((n : ℝ) + α) (n - i) * realChoose ((n : ℝ) + β) i *
        ((x - 1) / 2) ^ i * ((x + 1) / 2) ^ (n - i) := by
  unfold jacobi
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2]

lemma jacobi_neg (α β : ℝ) (n : ℕ) (x : ℝ) :
    jacobi α β n (-x) = (-1) ^ n * jacobi β α n x := by
  rw [jacobi_reflect, jacobi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  have h1 : (-x - 1) / 2 = (-1) * ((x + 1) / 2) := by ring
  have h2 : (-x + 1) / 2 = (-1) * ((x - 1) / 2) := by ring
  have h3 : (-1 : ℝ) ^ n = (-1) ^ i * (-1) ^ (n - i) := by
    rw [← pow_add]; congr 1; omega
  rw [h1, h2, mul_pow, mul_pow, h3]
  ring

/-- expansion in powers of `s` -/
lemma jacobi_expand (α β : ℝ) (n : ℕ) (s : ℝ) :
    jacobi α β n (1 - 2 * s) = ∑ j ∈ range (n + 1),
      realChoose ((n : ℝ) + α) (n - j) * realChoose ((n : ℝ) + α + β + j) j * (-s) ^ j := by
  rw [jacobi_reflect]
  have h1 : (1 - 2 * s - 1) / 2 = -s := by ring
  have h2 : (1 - 2 * s + 1) / 2 = -s + 1 := by ring
  rw [h1, h2]
  let f : ℕ → ℕ → ℝ := fun i l => realChoose ((n : ℝ) + α) (n - i) * realChoose ((n : ℝ) + β) i *
        (-s) ^ i * ((-s) ^ l * ((n - i).choose l : ℝ))
  have h3 : ∀ i ∈ range (n + 1), realChoose ((n : ℝ) + α) (n - i) * realChoose ((n : ℝ) + β) i *
        (-s) ^ i * (-s + 1) ^ (n - i) = ∑ l ∈ range (n + 1 - i), f i l := by
    intro i hi
    have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    have h4 : n + 1 - i = n - i + 1 := by omega
    rw [add_pow, Finset.mul_sum, h4]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [f, one_pow, mul_one]
  rw [Finset.sum_congr rfl h3, ← Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  have h5 : ∀ i ∈ range (j + 1), f i (j - i) =
      realChoose ((n : ℝ) + α) (n - j) * (-s) ^ j *
        (realChoose ((n : ℝ) + β) i * realChoose ((j : ℝ) + α) (j - i)) := by
    intro i hi
    have hi' : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
    have h6 := realChoose_trinomial ((n : ℝ) + α) (n - j) (j - i)
    have h7 : n - j + (j - i) = n - i := by omega
    have h8 : (n : ℝ) + α - ((n - j : ℕ) : ℝ) = (j : ℝ) + α := by
      rw [Nat.cast_sub hj']; ring
    rw [h7, h8] at h6
    have h9 : (-s) ^ j = (-s) ^ i * (-s) ^ (j - i) := by rw [← pow_add]; congr 1; omega
    simp only [f]
    rw [h9]
    linear_combination (realChoose ((n : ℝ) + β) i * (-s) ^ i * (-s) ^ (j - i)) * h6
  rw [Finset.sum_congr rfl h5, ← Finset.mul_sum, realChoose_vandermonde]
  have h10 : (n : ℝ) + β + ((j : ℝ) + α) = (n : ℝ) + α + β + j := by ring
  rw [h10]
  ring

lemma coeff_one_sub_X_pow (d j : ℕ) :
    (((1 : Polynomial ℝ) - Polynomial.X) ^ d).coeff j = (-1) ^ j * (d.choose j : ℝ) := by
  have h : ((1 : Polynomial ℝ) - Polynomial.X) ^ d =
      Polynomial.C ((-1 : ℝ) ^ d) * (Polynomial.X + Polynomial.C (-1 : ℝ)) ^ d := by
    rw [Polynomial.C_pow, ← mul_pow]
    congr 1
    simp
    ring
  rw [h, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  by_cases hj : j ≤ d
  · have h2 : (-1 : ℝ) ^ d * (-1) ^ (d - j) = (-1) ^ j := by
      have h3 : (-1 : ℝ) ^ d = (-1) ^ j * (-1) ^ (d - j) := by rw [← pow_add]; congr 1; omega
      rw [h3, mul_assoc, ← mul_pow]; norm_num
    rw [← mul_assoc, h2]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma symm_sum_nat (d m : ℕ) :
    ∑ k ∈ range (2 * m + 1), (d.choose k : ℝ) * (d.choose (2 * m - k) : ℝ) * (-1) ^ (2 * m - k) =
      (-1) ^ m * (d.choose m : ℝ) := by
  have h1 : ((1 : Polynomial ℝ) + Polynomial.X) ^ d * (1 - Polynomial.X) ^ d =
      Polynomial.expand ℝ 2 ((1 - Polynomial.X) ^ d) := by
    rw [map_pow, map_sub, map_one, Polynomial.expand_X, ← mul_pow]
    congr 1; ring
  have h2 := congrArg (fun p : Polynomial ℝ => p.coeff (2 * m)) h1
  rw [mul_comm 2 m, Polynomial.coeff_expand_mul (by norm_num), coeff_one_sub_X_pow,
    Polynomial.coeff_mul] at h2
  rw [← h2, mul_comm m 2]
  refine Eq.trans ?_ (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (((1 : Polynomial ℝ) + Polynomial.X) ^ d).coeff a *
        (((1 : Polynomial ℝ) - Polynomial.X) ^ d).coeff b) (2 * m)).symm
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_one_sub_X_pow, Polynomial.coeff_one_add_X_pow]
  ring

noncomputable def chP (k : ℕ) : Polynomial ℝ :=
  Polynomial.C ((k.factorial : ℝ)⁻¹) * ∏ j ∈ range k, (Polynomial.X - Polynomial.C (j : ℝ))

lemma eval_chP (k : ℕ) (x : ℝ) : (chP k).eval x = realChoose x k := by
  unfold chP realChoose
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [div_eq_inv_mul]

lemma realChoose_nat (d k : ℕ) : realChoose (d : ℝ) k = (d.choose k : ℝ) := by
  rw [realChoose_eq, Ring.choose_natCast]

/-- value at the midpoint in the symmetric case, as a sum -/
lemma symm_sum (x : ℝ) (m : ℕ) :
    ∑ k ∈ range (2 * m + 1), realChoose x k * realChoose x (2 * m - k) * (-1) ^ (2 * m - k) =
      (-1) ^ m * realChoose x m := by
  let P : Polynomial ℝ := ∑ k ∈ range (2 * m + 1),
      chP k * chP (2 * m - k) * Polynomial.C ((-1) ^ (2 * m - k)) - Polynomial.C ((-1) ^ m) * chP m
  have hP : ∀ y : ℝ, P.eval y = ∑ k ∈ range (2 * m + 1),
      realChoose y k * realChoose y (2 * m - k) * (-1) ^ (2 * m - k) -
      (-1) ^ m * realChoose y m := by
    intro y
    simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, eval_chP]
  have h0 : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ)))
    rintro _ ⟨d, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    rw [hP]
    simp only [realChoose_nat]
    rw [symm_sum_nat, sub_self]
  have := hP x
  rw [h0, Polynomial.eval_zero] at this
  linarith

lemma jacobi_zero_symm (α : ℝ) (m : ℕ) :
    jacobi α α (2 * m) 0 = (1 / 2) ^ (2 * m) * ((-1) ^ m * realChoose (((2 * m : ℕ) : ℝ) + α) m) := by
  rw [← symm_sum, Finset.mul_sum]
  unfold jacobi
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ 2 * m := by simpa [Nat.lt_succ_iff] using hk
  have h1 : ((0 : ℝ) - 1) / 2 = (-1) * (1 / 2) := by ring
  have h2 : ((0 : ℝ) + 1) / 2 = 1 / 2 := by ring
  have h3 : (1 / 2 : ℝ) ^ (2 * m) = (1 / 2) ^ (2 * m - k) * (1 / 2) ^ k := by
    rw [← pow_add]; congr 1; omega
  rw [h1, h2, mul_pow, h3]
  ring

end Sz

namespace Sz
open Finset OMA.S_mo_358951 MO116682Proof

lemma gamma_prod {x : ℝ} (hx : 0 < x + 1) (k : ℕ) :
    ∏ i ∈ range k, (x - (i : ℝ)) = Real.Gamma (x + 1) * invGamma (x + 1 - k) := by
  induction k with
  | zero =>
    have : Real.Gamma (x + 1) ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
    simp [invGamma, this]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have h := invGamma_eq_mul_add_one (x + 1 - ((k + 1 : ℕ) : ℝ))
    have h2 : x + 1 - ((k + 1 : ℕ) : ℝ) + 1 = x + 1 - k := by push_cast; ring
    rw [h2] at h
    rw [h]; push_cast; ring

/-- normalized power series coefficients of the Jacobi polynomial -/
noncomputable def ac (α β : ℝ) (n j : ℕ) : ℝ :=
  jCoeff α j * ∏ i ∈ range j, ((waveNumber α β n) ^ 2 - ((α + β + 1) / 2 + i) ^ 2)

lemma ac_rec (α β : ℝ) (n j : ℕ) :
    ((j : ℝ) + 1) * ((j : ℝ) + 1 + α) * ac α β n (j + 1) =
      -((waveNumber α β n) ^ 2 - ((α + β + 1) / 2 + j) ^ 2) * ac α β n j := by
  unfold ac
  rw [Finset.prod_range_succ]
  have h := jCoeff_recurrence α j
  linear_combination (∏ i ∈ range j, ((waveNumber α β n) ^ 2 - ((α + β + 1) / 2 + i) ^ 2)) *
    ((waveNumber α β n) ^ 2 - ((α + β + 1) / 2 + j) ^ 2) * h

lemma ac_eq_zero (α β : ℝ) {n j : ℕ} (h : n < j) : ac α β n j = 0 := by
  unfold ac
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr h), mul_zero]
  unfold waveNumber; ring

lemma hasFactBound_ac (α β : ℝ) (n : ℕ) : HasFactBound (ac α β n) := by
  refine ⟨∑ j ∈ range (n + 1), |ac α β n j| * j.factorial, 1, by positivity, zero_le_one, ?_⟩
  intro m
  have hm : (0 : ℝ) < m.factorial := by positivity
  rw [one_pow, mul_one, le_div_iff₀ hm]
  by_cases h : m ≤ n
  · exact Finset.single_le_sum (f := fun j => |ac α β n j| * (j.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
  · rw [ac_eq_zero α β (by omega)]
    simp only [abs_zero, zero_mul]
    positivity

lemma coeff_match (α β : ℝ) {n j : ℕ} (hn : 0 < (n : ℝ) + α + 1) (hj : j ≤ n) :
    realChoose ((n : ℝ) + α) (n - j) * realChoose ((n : ℝ) + α + β + j) j * (-1) ^ j =
      Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ) * ac α β n j := by
  unfold realChoose ac jCoeff
  rw [gamma_prod hn]
  have h1 : (n : ℝ) + α + 1 - ((n - j : ℕ) : ℝ) = (j : ℝ) + α + 1 := by
    rw [Nat.cast_sub hj]; ring
  have h2 : ∏ i ∈ range j, ((waveNumber α β n) ^ 2 - ((α + β + 1) / 2 + i) ^ 2) =
      (∏ i ∈ range j, ((n : ℝ) - i)) * ∏ i ∈ range j, ((n : ℝ) + α + β + j - i) := by
    rw [← Finset.prod_range_reflect (fun i : ℕ => (n : ℝ) + α + β + j - i), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < j := Finset.mem_range.mp hi
    have h3 : ((j - 1 - i : ℕ) : ℝ) = (j : ℝ) - 1 - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [h3]
    unfold waveNumber
    ring
  have h4 : ((n - j).factorial : ℝ) * ∏ i ∈ range j, ((n : ℝ) - i) = n.factorial := by
    have h5 := Nat.factorial_mul_descFactorial hj
    have h6 : (n.descFactorial j : ℝ) = ∏ i ∈ range j, ((n : ℝ) - i) := by
      rw [Nat.descFactorial_eq_prod_range]
      push_cast
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i < j := Finset.mem_range.mp hi
      rw [Nat.cast_sub (by omega)]
    rw [← h6]; exact_mod_cast h5
  rw [h1, h2]
  have h7 : ((n - j).factorial : ℝ) ≠ 0 := by positivity
  have h8 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h9 : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [← h4]
  ring

lemma jacobi_eq_powSer (α β : ℝ) {n : ℕ} (hn : 0 < (n : ℝ) + α + 1) (s : ℝ) :
    jacobi α β n (1 - 2 * s) =
      Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ) * powSer (ac α β n) s := by
  rw [jacobi_expand]
  unfold powSer
  rw [tsum_eq_sum (s := range (n + 1)) (fun j hj => by
    rw [ac_eq_zero α β (by simpa using hj), zero_mul]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  have h := coeff_match α β hn hj'
  rw [neg_pow]
  linear_combination s ^ j * h

lemma hasFactBound_mul_nat {c : ℕ → ℝ} (hc : HasFactBound c) :
    HasFactBound (fun m => (m : ℝ) * c m) := by
  obtain ⟨C, K, hC, hK, h⟩ := hc
  refine ⟨C, 2 * K, hC, by positivity, fun m => ?_⟩
  have h2 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  rw [abs_mul, Nat.abs_cast, mul_pow]
  calc (m : ℝ) * |c m| ≤ 2 ^ m * (C * K ^ m / (m.factorial : ℝ)) := by
        gcongr; exact h m
    _ = _ := by ring

lemma powSer_mul_nat {c : ℕ → ℝ} (hc : HasFactBound c) (s : ℝ) :
    powSer (fun m => (m : ℝ) * c m) s = s * powSer (shiftDeriv c) s := by
  have h := summable_powSer (hasFactBound_mul_nat hc) s
  unfold powSer
  rw [h.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  refine tsum_congr fun m => ?_
  unfold shiftDeriv
  push_cast; ring

/-- hypergeometric equation -/
lemma ac_ode (α β : ℝ) (n : ℕ) (s : ℝ) :
    s * (1 - s) * powSer (shiftDeriv (shiftDeriv (ac α β n))) s +
      ((α + 1) - (α + β + 2) * s) * powSer (shiftDeriv (ac α β n)) s +
      (n : ℝ) * ((n : ℝ) + (α + β + 1)) * powSer (ac α β n) s = 0 := by
  set c := ac α β n with hcdef
  have hc : HasFactBound c := hasFactBound_ac α β n
  have hc1 := hasFactBound_shiftDeriv hc
  have he := hasFactBound_mul_nat hc
  have he2 := hasFactBound_mul_nat he
  have h1 : ∀ x, powSer (fun m => (m : ℝ) * c m) x = x * powSer (shiftDeriv c) x :=
    fun x => powSer_mul_nat hc x
  have h2 : powSer (shiftDeriv (fun m => (m : ℝ) * c m)) s =
      powSer (shiftDeriv c) s + s * powSer (shiftDeriv (shiftDeriv c)) s := by
    have d1 := hasDerivAt_powSer he s
    have d2 := (hasDerivAt_id s).mul (hasDerivAt_powSer hc1 s)
    have d3 : HasDerivAt (powSer (fun m => (m : ℝ) * c m))
        (1 * powSer (shiftDeriv c) s + s * powSer (shiftDeriv (shiftDeriv c)) s) s := by
      refine d2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      simp [h1 x]
    simpa using d1.unique d3
  have h3 := powSer_mul_nat he s
  rw [h2] at h3
  have h4 := powSer_bessel_identity hc α s
  have h5 : (∑' m : ℕ, ((((m : ℝ) + 1) * ((m : ℝ) + 1 + α) * c (m + 1)) + c m) * s ^ m) =
      (1 - (n : ℝ) * ((n : ℝ) + (α + β + 1))) * powSer c s +
        powSer (fun m => (m : ℝ) * ((m : ℝ) * c m)) s +
        (α + β + 1) * powSer (fun m => (m : ℝ) * c m) s := by
    have s0 := summable_powSer hc s
    have s1 := summable_powSer he s
    have s2 := summable_powSer he2 s
    unfold powSer
    rw [← tsum_mul_left, ← tsum_mul_left, ← (s0.mul_left _).tsum_add s2,
      ← ((s0.mul_left _).add s2).tsum_add (s1.mul_left _)]
    refine tsum_congr fun m => ?_
    rw [hcdef, ac_rec]
    unfold waveNumber
    ring
  rw [h5, h3, h1 s] at h4
  linear_combination h4

/-- normalized Liouville transform of the Jacobi polynomial -/
noncomputable def uJ (α β : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  Real.sin (θ / 2) ^ (α + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2) *
    powSer (ac α β n) (Real.sin (θ / 2) ^ 2)

noncomputable def rhoJ (α β θ : ℝ) : ℝ :=
  (α + 1 / 2) * Real.cos (θ / 2) / (2 * Real.sin (θ / 2)) -
    (β + 1 / 2) * Real.sin (θ / 2) / (2 * Real.cos (θ / 2))

noncomputable def pJ (α β : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  Real.sin (θ / 2) ^ (α + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2) *
    (rhoJ α β θ * powSer (ac α β n) (Real.sin (θ / 2) ^ 2) +
      Real.sin (θ / 2) * Real.cos (θ / 2) *
        powSer (shiftDeriv (ac α β n)) (Real.sin (θ / 2) ^ 2))

noncomputable def qJ (α β θ : ℝ) : ℝ :=
  (1 / 4 - α ^ 2) / (4 * Real.sin (θ / 2) ^ 2) + (1 / 4 - β ^ 2) / (4 * Real.cos (θ / 2) ^ 2)

lemma half_sin_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) : 0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

lemma half_cos_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) : 0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

lemma hasDerivAt_half_sin (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (θ / 2) / 2) θ := by
  have h := ((hasDerivAt_id θ).div_const 2).sin
  refine h.congr_deriv ?_
  simp; ring

lemma hasDerivAt_half_cos (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (θ / 2) / 2) θ := by
  have h := ((hasDerivAt_id θ).div_const 2).cos
  refine h.congr_deriv ?_
  simp; ring

lemma hasDerivAt_weight (a b : ℝ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) :
    HasDerivAt (fun t : ℝ => Real.sin (t / 2) ^ a * Real.cos (t / 2) ^ b)
      (Real.sin (θ / 2) ^ a * Real.cos (θ / 2) ^ b *
        (a * Real.cos (θ / 2) / (2 * Real.sin (θ / 2)) -
          b * Real.sin (θ / 2) / (2 * Real.cos (θ / 2)))) θ := by
  have hs := half_sin_pos h0 h1
  have hc := half_cos_pos h0 h1
  have h := ((hasDerivAt_half_sin θ).rpow_const (p := a) (Or.inl hs.ne')).mul
    ((hasDerivAt_half_cos θ).rpow_const (p := b) (Or.inl hc.ne'))
  refine h.congr_deriv ?_
  rw [Real.rpow_sub_one hs.ne', Real.rpow_sub_one hc.ne']
  field_simp
  ring

lemma hasDerivAt_powSer_sin {c : ℕ → ℝ} (hc : HasFactBound c) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => powSer c (Real.sin (t / 2) ^ 2))
      (Real.sin (θ / 2) * Real.cos (θ / 2) * powSer (shiftDeriv c) (Real.sin (θ / 2) ^ 2)) θ := by
  have h1 := (hasDerivAt_half_sin θ).pow 2
  have h2 := (hasDerivAt_powSer hc (Real.sin (θ / 2) ^ 2)).comp θ h1
  refine h2.congr_deriv ?_
  simp; ring

lemma hasDerivAt_uJ (α β : ℝ) (n : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) :
    HasDerivAt (uJ α β n) (pJ α β n θ) θ := by
  have h := (hasDerivAt_weight (α + 1 / 2) (β + 1 / 2) h0 h1).mul
    (hasDerivAt_powSer_sin (hasFactBound_ac α β n) θ)
  refine h.congr_deriv ?_
  unfold pJ rhoJ
  ring

lemma hasDerivAt_rhoJ (α β : ℝ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) :
    HasDerivAt (rhoJ α β) (-(α + 1 / 2) / (4 * Real.sin (θ / 2) ^ 2) -
      (β + 1 / 2) / (4 * Real.cos (θ / 2) ^ 2)) θ := by
  have hs := half_sin_pos h0 h1
  have hc := half_cos_pos h0 h1
  have hS := hasDerivAt_half_sin θ
  have hC := hasDerivAt_half_cos θ
  have h := ((hC.const_mul (α + 1 / 2)).div (hS.const_mul 2) (by positivity)).sub
    ((hS.const_mul (β + 1 / 2)).div (hC.const_mul 2) (by positivity))
  refine h.congr_deriv ?_
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  set S := Real.sin (θ / 2)
  set C := Real.cos (θ / 2)
  have e1 : ((α + 1 / 2) * (-S / 2) * (2 * S) - (α + 1 / 2) * C * (2 * (C / 2))) / (2 * S) ^ 2 =
      -(α + 1 / 2) * (S ^ 2 + C ^ 2) / (4 * S ^ 2) := by
    field_simp; ring
  have e2 : ((β + 1 / 2) * (C / 2) * (2 * C) - (β + 1 / 2) * S * (2 * (-S / 2))) / (2 * C) ^ 2 =
      (β + 1 / 2) * (S ^ 2 + C ^ 2) / (4 * C ^ 2) := by
    field_simp; ring
  rw [e1, e2, h2]
  ring

lemma hasDerivAt_pJ (α β : ℝ) (n : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) :
    HasDerivAt (pJ α β n) (-((waveNumber α β n) ^ 2 + qJ α β θ) * uJ α β n θ) θ := by
  have hs := half_sin_pos h0 h1
  have hc := half_cos_pos h0 h1
  have hS := hasDerivAt_half_sin θ
  have hC := hasDerivAt_half_cos θ
  have hac := hasFactBound_ac α β n
  have hF := hasDerivAt_powSer_sin hac θ
  have hF1 := hasDerivAt_powSer_sin (hasFactBound_shiftDeriv hac) θ
  have h := (hasDerivAt_weight (α + 1 / 2) (β + 1 / 2) h0 h1).mul
    (((hasDerivAt_rhoJ α β h0 h1).mul hF).add ((hS.mul hC).mul hF1))
  refine h.congr_deriv ?_
  have hode := ac_ode α β n (Real.sin (θ / 2) ^ 2)
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  unfold uJ qJ rhoJ waveNumber
  simp only [Pi.mul_apply, Pi.add_apply]
  set S := Real.sin (θ / 2)
  set C := Real.cos (θ / 2)
  set F := powSer (ac α β n) (S ^ 2)
  set F1 := powSer (shiftDeriv (ac α β n)) (S ^ 2)
  set F2 := powSer (shiftDeriv (shiftDeriv (ac α β n))) (S ^ 2)
  set X := S ^ (α + 1 / 2) * C ^ (β + 1 / 2)
  have hC2 : 1 - S ^ 2 = C ^ 2 := by linarith
  rw [hC2] at hode
  have key : ((α + 1 / 2) * C / (2 * S) - (β + 1 / 2) * S / (2 * C)) ^ 2 +
      (-(α + 1 / 2) / (4 * S ^ 2) - (β + 1 / 2) / (4 * C ^ 2)) =
      -(((n : ℝ) + (α + β + 1) / 2) ^ 2 + ((1 / 4 - α ^ 2) / (4 * S ^ 2) +
        (1 / 4 - β ^ 2) / (4 * C ^ 2))) + (n : ℝ) * ((n : ℝ) + (α + β + 1)) := by
    have e1 : ((α + 1 / 2) * C / (2 * S) - (β + 1 / 2) * S / (2 * C)) ^ 2 =
        (α + 1 / 2) ^ 2 * (1 - S ^ 2) / (4 * S ^ 2) + (β + 1 / 2) ^ 2 * (1 - C ^ 2) / (4 * C ^ 2)
          - (α + 1 / 2) * (β + 1 / 2) / 2 := by
      rw [hC2, show 1 - C ^ 2 = S ^ 2 by linarith]
      field_simp; ring
    rw [e1]
    field_simp
    ring
  have key2 : ((α + 1 / 2) * C / (2 * S) - (β + 1 / 2) * S / (2 * C)) * (S * C) * 2 +
      (C ^ 2 - S ^ 2) / 2 = (α + 1) - (α + β + 2) * S ^ 2 := by
    have e1 : ((α + 1 / 2) * C / (2 * S) - (β + 1 / 2) * S / (2 * C)) * (S * C) * 2 =
        (α + 1 / 2) * C ^ 2 - (β + 1 / 2) * S ^ 2 := by
      field_simp
    rw [e1, ← hC2]; ring
  linear_combination X * F * key + X * F1 * key2 + X * hode

end Sz

namespace Sz
open Set Filter Topology

lemma energy_bound0 {a b N K : ℝ} (ha : 0 < a) (hN : 0 < N) (hK : 0 ≤ K)
    {w p d : ℝ → ℝ}
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (p x) x) (hp : ∀ x ∈ Icc a b, HasDerivAt p (d x) x)
    (hd : ∀ x ∈ Icc a b, |d x + N ^ 2 * w x| ≤ K / x ^ 2 * |w x|) :
    ∀ x ∈ Icc a b, |w x| ≤ Real.exp (K / (N * a)) * (|w a| + |p a| / N) := by
  intro x hx
  have h1 : Tendsto (fun M : ℝ => Real.exp (K / (N * a)) * (|w a| + |p a| / N + 2 * M / N * (x - a)))
      (𝓝[>] 0) (𝓝 (Real.exp (K / (N * a)) * (|w a| + |p a| / N + 2 * 0 / N * (x - a)))) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    apply Continuous.tendsto
    fun_prop
  have h2 : |w x| ≤ Real.exp (K / (N * a)) * (|w a| + |p a| / N + 2 * 0 / N * (x - a)) := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with M hM
    exact energy_bound ha hN hK hM hw hp (fun y hy => (hd y hy).trans (by linarith [mem_Ioi.mp hM])) x hx
  simpa using h2

noncomputable def JT (α z : ℝ) : ℝ := z ^ (1 / 2 : ℝ) * OMA.S_mo_358951.besselJ α z

lemma besselJ_same : OMA.S_mo_358951.besselJ = OMA.S_mo_116682.besselJ := rfl

lemma JT_ode (α : ℝ) : ∃ p : ℝ → ℝ, (∀ z, 0 < z → HasDerivAt (JT α) (p z) z) ∧
    (∀ z, 0 < z → HasDerivAt p (-(1 + (1 / 4 - α ^ 2) / z ^ 2) * JT α z) z) := by
  obtain ⟨J1, J2, h1, h2, h3⟩ := MO116682Proof.besselJ_ode α
  rw [← besselJ_same] at h1 h3
  refine ⟨fun z => (1 / 2 : ℝ) * z ^ (-(1 / 2) : ℝ) * OMA.S_mo_358951.besselJ α z +
    z ^ (1 / 2 : ℝ) * J1 z, ?_, ?_⟩
  · intro z hz
    have h4 := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hz.ne')).mul (h1 z hz)
    refine h4.congr_deriv ?_
    norm_num
  · intro z hz
    have h4 := (((Real.hasDerivAt_rpow_const (p := (-(1 / 2) : ℝ)) (Or.inl hz.ne')).const_mul
      (1 / 2 : ℝ)).mul (h1 z hz)).add
      ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hz.ne')).mul (h2 z hz))
    refine h4.congr_deriv ?_
    have h5 := h3 z hz
    have e1 : z ^ ((1 / 2 : ℝ) - 1) = z ^ (1 / 2 : ℝ) / z := Real.rpow_sub_one hz.ne' _
    have e2 : z ^ (-(1 / 2) : ℝ) = z ^ (1 / 2 : ℝ) / z := by
      rw [← e1]; norm_num
    have e3 : z ^ (-(1 / 2 : ℝ) - 1) = z ^ (1 / 2 : ℝ) / z / z := by
      rw [Real.rpow_sub_one hz.ne', e2]
    unfold JT
    rw [e1, e2, e3]
    have h6 : J2 z = (-(z * J1 z) - (z ^ 2 - α ^ 2) * OMA.S_mo_358951.besselJ α z) / z ^ 2 := by
      field_simp; linarith
    rw [h6]
    field_simp
    ring

lemma JT_asymp1 (α : ℝ) : ∃ (L : ℂ) (C : ℝ), 0 < C ∧ ∀ z : ℝ, 1 ≤ z → |JT α z| ≤ C ∧
    |JT α z - (L * Complex.exp (-(Complex.I * (z : ℂ)))).re| ≤ C / z := by
  obtain ⟨p, hp1, hp2⟩ := JT_ode α
  set K : ℝ := |1 / 4 - α ^ 2| with hK
  have hK0 : 0 ≤ K := abs_nonneg _
  have hdef : ∀ z : ℝ, 0 < z → |-(1 + (1 / 4 - α ^ 2) / z ^ 2) * JT α z + (1 : ℝ) ^ 2 * JT α z| ≤
      K / z ^ 2 * |JT α z| := by
    intro z hz
    have e : -(1 + (1 / 4 - α ^ 2) / z ^ 2) * JT α z + (1 : ℝ) ^ 2 * JT α z =
      -((1 / 4 - α ^ 2) / z ^ 2 * JT α z) := by ring
    rw [e, abs_neg, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < z ^ 2)]
  set W : ℝ := Real.exp (K / (1 * 1)) * (|JT α 1| + |p 1| / 1) with hW
  have hW0 : 0 ≤ W := by positivity
  have hbd : ∀ z : ℝ, 1 ≤ z → |JT α z| ≤ W := by
    intro z hz
    exact energy_bound0 (a := 1) (b := z) (N := 1) one_pos one_pos hK0
      (fun x hx => hp1 x (by linarith [hx.1])) (fun x hx => hp2 x (by linarith [hx.1]))
      (fun x hx => hdef x (by linarith [hx.1])) z ⟨hz, le_rfl⟩
  have hdiff : ∀ y z : ℝ, 1 ≤ y → y ≤ z → ‖ZZ 1 (JT α) p z - ZZ 1 (JT α) p y‖ ≤ K * W / y := by
    intro y z hy hyz
    have hy0 : 0 < y := by linarith
    have hz0 : 0 < z := by linarith
    have := ZZ_sub_le_inv (a := y) (b := z) (N := 1) (D := K * W) hy0 one_pos
      (w := JT α) (p := p) (d := fun z => -(1 + (1 / 4 - α ^ 2) / z ^ 2) * JT α z)
      (fun x hx => hp1 x (by linarith [hx.1])) (fun x hx => hp2 x (by linarith [hx.1]))
      (fun x hx => by
        have hx1 : 1 ≤ x := by linarith [hx.1]
        refine (hdef x (by linarith)).trans ?_
        rw [div_mul_eq_mul_div]
        gcongr
        exact hbd x hx1) z ⟨hyz, le_rfl⟩
    refine this.trans ?_
    have h1 : 0 ≤ 1 / z := by positivity
    have h2 : 0 ≤ K * W := by positivity
    calc K * W / 1 * (1 / y - 1 / z) ≤ K * W / 1 * (1 / y) := by gcongr; linarith
      _ = _ := by ring
  have hcau : CauchySeq (fun n : ℕ => ZZ 1 (JT α) p ((n : ℝ) + 1)) := by
    apply cauchySeq_of_le_tendsto_0 (fun n : ℕ => 2 * (K * W) / ((n : ℝ) + 1))
    · intro n m M hn hm
      have hn' : (M : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have : (M : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hm' : (M : ℝ) + 1 ≤ (m : ℝ) + 1 := by
        have : (M : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by
        have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        linarith
      have a1 := hdiff _ _ hM1 hn'
      have a2 := hdiff _ _ hM1 hm'
      rw [← dist_eq_norm] at a1 a2
      calc _ ≤ _ := dist_triangle_right _ _ (ZZ 1 (JT α) p ((M : ℝ) + 1))
        _ ≤ K * W / ((M : ℝ) + 1) + K * W / ((M : ℝ) + 1) := add_le_add a1 a2
        _ = _ := by ring
    · have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h := this.const_mul (2 * (K * W))
      rw [mul_zero] at h
      refine h.congr fun n => ?_
      ring
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  have hlim : ∀ y : ℝ, 1 ≤ y → ‖L - ZZ 1 (JT α) p y‖ ≤ K * W / y := by
    intro y hy
    refine le_of_tendsto ((hL.sub_const _).norm) ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge y
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    exact hdiff _ _ hy (by linarith)
  refine ⟨L, K * W + W + 1, by positivity, fun z hz => ⟨?_, ?_⟩⟩
  · have := hbd z hz
    have : 0 ≤ K * W := by positivity
    linarith [hbd z hz]
  · have hz0 : 0 < z := by linarith
    have e := ZZ_re 1 (JT α) p z
    have e2 : Complex.I * ((1 : ℝ) : ℂ) * (z : ℂ) = Complex.I * (z : ℂ) := by simp
    rw [e2] at e
    have e3 : JT α z - (L * Complex.exp (-(Complex.I * (z : ℂ)))).re =
        ((ZZ 1 (JT α) p z - L) * Complex.exp (-(Complex.I * (z : ℂ)))).re := by
      rw [sub_mul, Complex.sub_re, ← e]
    rw [e3]
    refine (Complex.abs_re_le_norm _).trans ?_
    have e4 : ‖Complex.exp (-(Complex.I * (z : ℂ)))‖ = 1 := by
      have : -(Complex.I * (z : ℂ)) = Complex.I * ((-1 : ℝ) : ℂ) * (z : ℂ) := by push_cast; ring
      rw [this, norm_expI]
    rw [norm_mul, e4, mul_one, norm_sub_rev]
    refine (hlim z hz).trans ?_
    gcongr
    linarith

lemma JT_asymp (α : ℝ) : ∃ L : ℂ, ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, c ≤ z → |JT α z| ≤ C ∧
    |JT α z - (L * Complex.exp (-(Complex.I * (z : ℂ)))).re| ≤ C / z := by
  obtain ⟨L, C, hC, h⟩ := JT_asymp1 α
  refine ⟨L, fun c hc => ?_⟩
  obtain ⟨p, hp1, -⟩ := JT_ode α
  have hcont : ContinuousOn (JT α) (Icc c 1) := fun x hx =>
    (hp1 x (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨C + |B| + ‖L‖, by positivity, fun z hz => ?_⟩
  have hz0 : 0 < z := by linarith
  by_cases h1 : 1 ≤ z
  · obtain ⟨h2, h3⟩ := h z h1
    have : 0 ≤ |B| + ‖L‖ := by positivity
    refine ⟨by linarith, h3.trans ?_⟩
    gcongr
    linarith
  · push Not at h1
    have h2 := hB z ⟨hz, h1.le⟩
    rw [Real.norm_eq_abs] at h2
    have h3 : |JT α z| ≤ |B| := h2.trans (le_abs_self B)
    refine ⟨by linarith [norm_nonneg L], ?_⟩
    have e4 : ‖Complex.exp (-(Complex.I * (z : ℂ)))‖ = 1 := by
      have : -(Complex.I * (z : ℂ)) = Complex.I * ((-1 : ℝ) : ℂ) * (z : ℂ) := by push_cast; ring
      rw [this, norm_expI]
    have h4 : |(L * Complex.exp (-(Complex.I * (z : ℂ)))).re| ≤ ‖L‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, e4, mul_one]
    calc _ ≤ |JT α z| + |(L * Complex.exp (-(Complex.I * (z : ℂ)))).re| := abs_sub _ _
      _ ≤ C + |B| + ‖L‖ := by linarith
      _ ≤ _ := by
        rw [le_div_iff₀ hz0]
        have : 0 ≤ C + |B| + ‖L‖ := by positivity
        nlinarith

end Sz

namespace Sz
open Finset OMA.S_mo_358951 MO116682Proof

/-- normalized Bessel main term -/
noncomputable def gB (α N θ : ℝ) : ℝ :=
  (θ / 2) ^ (α + 1 / 2) * powSer (jCoeff α) ((N * θ / 2) ^ 2)

lemma gB_eq_JT (α : ℝ) {N θ : ℝ} (hN : 0 < N) (hθ : 0 < θ) :
    gB α N θ = N ^ (-α - 1 / 2) * (2 : ℝ) ^ (-(1 / 2) : ℝ) * JT α (N * θ) := by
  unfold gB JT
  rw [besselJ_same, besselJ_eq_powSer α (N * θ) (by positivity)]
  have e1 : N * θ / 2 = N * (θ / 2) := by ring
  have e2 : (N * θ) ^ (1 / 2 : ℝ) = N ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * (θ / 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow hN.le (by norm_num), ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  rw [e2, e1, Real.mul_rpow hN.le (by positivity : (0:ℝ) ≤ θ / 2),
    Real.rpow_add (by positivity : (0:ℝ) < θ / 2)]
  have e3 : N ^ (-α - 1 / 2) * N ^ (1 / 2 : ℝ) * N ^ α = 1 := by
    rw [← Real.rpow_add hN, ← Real.rpow_add hN]
    ring_nf; simp
  have e4 : (2 : ℝ) ^ (-(1 / 2) : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  set P := powSer (jCoeff α) ((N * (θ / 2)) ^ 2)
  set X := (θ / 2) ^ α
  set Y := (θ / 2) ^ (1 / 2 : ℝ)
  calc X * Y * P = (N ^ (-α - 1 / 2) * N ^ (1 / 2 : ℝ) * N ^ α) *
        ((2 : ℝ) ^ (-(1 / 2) : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) * (X * Y * P) := by rw [e3, e4]; ring
    _ = _ := by ring

lemma prod_comp {x : ℕ → ℝ} {y M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hx : ∀ i, |x i| ≤ M)
    (hy : |y| ≤ M) (hxy : ∀ i : ℕ, |x i - y| ≤ δ * ((i : ℝ) + 1) ^ 2) (j : ℕ) :
    |∏ i ∈ range j, x i| ≤ M ^ j ∧ |∏ i ∈ range j, x i - y ^ j| ≤ δ * (j : ℝ) ^ 3 * M ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    have hM0 : 0 ≤ M := by linarith
    have hMj : 0 ≤ M ^ j := by positivity
    rw [Finset.prod_range_succ]
    refine ⟨?_, ?_⟩
    · rw [abs_mul, pow_succ]
      exact mul_le_mul h1 (hx j) (abs_nonneg _) hMj
    · have e : (∏ i ∈ range j, x i) * x j - y ^ (j + 1) =
        (∏ i ∈ range j, x i) * (x j - y) + (∏ i ∈ range j, x i - y ^ j) * y := by ring
      rw [e]
      calc _ ≤ |∏ i ∈ range j, x i| * |x j - y| + |∏ i ∈ range j, x i - y ^ j| * |y| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
        _ ≤ M ^ j * (δ * ((j : ℝ) + 1) ^ 2) + (δ * (j : ℝ) ^ 3 * M ^ j) * M := by
            have := hxy j
            gcongr
        _ ≤ (M ^ j * (δ * ((j : ℝ) + 1) ^ 2)) * M + (δ * (j : ℝ) ^ 3 * M ^ j) * M := by
            have : 0 ≤ M ^ j * (δ * ((j : ℝ) + 1) ^ 2) := by positivity
            nlinarith
        _ = δ * (((j : ℝ) + 1) ^ 2 + (j : ℝ) ^ 3) * M ^ (j + 1) := by rw [pow_succ]; ring
        _ ≤ _ := by
            push_cast
            have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
            gcongr
            nlinarith

lemma series_comp (α : ℝ) {M : ℝ} (hM : 1 ≤ M) : ∃ S : ℝ, 0 < S ∧ ∀ (x : ℕ → ℝ) (y δ : ℝ), 0 ≤ δ →
    (∀ i, |x i| ≤ M) → |y| ≤ M → (∀ i : ℕ, |x i - y| ≤ δ * ((i : ℝ) + 1) ^ 2) →
    |(∑' j : ℕ, jCoeff α j * ∏ i ∈ range j, x i) - powSer (jCoeff α) y| ≤ δ * S ∧
    |∑' j : ℕ, jCoeff α j * ∏ i ∈ range j, x i| ≤ S := by
  have h0 := hasFactBound_jCoeff α
  have h3 := hasFactBound_mul_nat (hasFactBound_mul_nat (hasFactBound_mul_nat h0))
  have s0 := summable_powSer_abs h0 M
  have s3 := summable_powSer_abs h3 M
  have hM0 : 0 ≤ M := by linarith
  refine ⟨(∑' m : ℕ, |jCoeff α m * M ^ m|) +
    (∑' m : ℕ, |(m : ℝ) * ((m : ℝ) * ((m : ℝ) * jCoeff α m)) * M ^ m|) + 1, ?_, ?_⟩
  · have a : 0 ≤ ∑' m : ℕ, |jCoeff α m * M ^ m| := tsum_nonneg fun m => abs_nonneg _
    have b : 0 ≤ ∑' m : ℕ, |(m : ℝ) * ((m : ℝ) * ((m : ℝ) * jCoeff α m)) * M ^ m| :=
    tsum_nonneg fun m => abs_nonneg _
    linarith
  intro x y δ hδ hx hy hxy
  have a : 0 ≤ ∑' m : ℕ, |jCoeff α m * M ^ m| := tsum_nonneg fun m => abs_nonneg _
  have b : 0 ≤ ∑' m : ℕ, |(m : ℝ) * ((m : ℝ) * ((m : ℝ) * jCoeff α m)) * M ^ m| :=
    tsum_nonneg fun m => abs_nonneg _
  have hp := prod_comp hM hδ hx hy hxy
  have b1 : ∀ j : ℕ, ‖jCoeff α j * ∏ i ∈ range j, x i‖ ≤ |jCoeff α j * M ^ j| := by
    intro j
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ M ^ j)]
    exact mul_le_mul_of_nonneg_left (hp j).1 (abs_nonneg _)
  have sx : Summable fun j : ℕ => jCoeff α j * ∏ i ∈ range j, x i := s0.of_norm_bounded b1
  have sy : Summable fun j : ℕ => jCoeff α j * y ^ j := summable_powSer h0 y
  refine ⟨?_, ?_⟩
  · unfold powSer
    rw [← sx.tsum_sub sy]
    have b2 : ∀ j : ℕ, ‖jCoeff α j * ∏ i ∈ range j, x i - jCoeff α j * y ^ j‖ ≤
        δ * |(j : ℝ) * ((j : ℝ) * ((j : ℝ) * jCoeff α j)) * M ^ j| := by
      intro j
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, Nat.abs_cast,
        abs_of_nonneg (by positivity : 0 ≤ M ^ j)]
      calc _ ≤ |jCoeff α j| * (δ * (j : ℝ) ^ 3 * M ^ j) :=
            mul_le_mul_of_nonneg_left (hp j).2 (abs_nonneg _)
        _ = _ := by ring
    refine (tsum_of_norm_bounded (s3.mul_left δ).hasSum b2).trans ?_
    rw [tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ hδ
    linarith
  · refine (tsum_of_norm_bounded s0.hasSum b1).trans ?_
    linarith

lemma pow_near_one (e : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 / 2 ≤ y → y ≤ 1 → |y ^ e - 1| ≤ C * (1 - y) := by
  have hcont : ContinuousOn (fun y : ℝ => e * y ^ (e - 1)) (Set.Icc (1 / 2) 1) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hy0.ne'))).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨|B| + 1, by positivity, fun y h1 h2 => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun y : ℝ => y ^ e)
    (f' := fun y : ℝ => e * y ^ (e - 1)) (s := Set.Icc (1 / 2) 1) (C := |B| + 1)
    (fun z hz => (Real.hasDerivAt_rpow_const (Or.inl (by
      have := hz.1; intro h0; rw [h0] at this; norm_num at this))).hasDerivWithinAt)
    (fun z hz => (hB z hz).trans (by linarith [le_abs_self B])) (convex_Icc _ _)
    (Set.right_mem_Icc.mpr (by norm_num) : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1)
    (⟨h1, h2⟩ : y ∈ Set.Icc (1 / 2 : ℝ) 1)
  simp only [Real.one_rpow, Real.norm_eq_abs] at h
  rw [abs_sub_comm y 1, abs_of_nonneg (by linarith : 0 ≤ 1 - y)] at h
  exact h

lemma sin_sq_near {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    x ^ 2 - x ^ 4 / 2 ≤ Real.sin x ^ 2 ∧ Real.sin x ^ 2 ≤ x ^ 2 := by
  have h2 : x - x ^ 3 / 4 < Real.sin x := by
    have := Real.sin_gt_sub_cube h0
    have h3 : 0 < x ^ 3 := by positivity
    linarith
  have h3 := (Real.sin_lt h0).le
  have h4 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith [Real.pi_gt_three])
  constructor
  · have h5 : 0 ≤ x - x ^ 3 / 4 := by nlinarith [pow_pos h0 3, mul_pos h0 h0]
    have h6 : (x - x ^ 3 / 4) ^ 2 ≤ Real.sin x ^ 2 := pow_le_pow_left₀ h5 h2.le 2
    nlinarith [sq_nonneg (x ^ 3)]
  · exact pow_le_pow_left₀ h4 h3 2

lemma weight_near (a b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
    |Real.sin x ^ a * Real.cos x ^ b - x ^ a| ≤ C * x ^ 2 * x ^ a := by
  obtain ⟨Ca, hCa, ha⟩ := pow_near_one a
  obtain ⟨Cb, hCb, hb⟩ := pow_near_one b
  refine ⟨Ca * (1 + Cb) + Cb, by positivity, fun x h0 h1 => ?_⟩
  have h2 : x - x ^ 3 / 4 < Real.sin x := by
    have := Real.sin_gt_sub_cube h0
    have h3 : 0 < x ^ 3 := by positivity
    linarith
  have h3 := (Real.sin_lt h0).le
  have h4 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith [Real.pi_gt_three])
  have h5 := Real.one_sub_sq_div_two_le_cos (x := x)
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  set y := Real.sin x / x with hy
  have hsy : Real.sin x = y * x := by rw [hy]; field_simp
  have y1 : 1 - x ^ 2 ≤ y := by
    rw [hy, le_div_iff₀ h0]; nlinarith [pow_pos h0 3]
  have y1' : 1 - x ^ 2 / 4 ≤ y := by
    rw [hy, le_div_iff₀ h0]; nlinarith [pow_pos h0 3]
  have y2 : y ≤ 1 := by rw [hy, div_le_one h0]; exact h3
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have ea := ha y (by linarith) y2
  have eb := hb (Real.cos x) (by linarith) (Real.cos_le_one x)
  have hxa : 0 < x ^ a := by positivity
  rw [hsy, Real.mul_rpow y0 h0.le]
  have e : y ^ a * x ^ a * Real.cos x ^ b - x ^ a =
      ((y ^ a - 1) * (Real.cos x ^ b - 1 + 1) + (Real.cos x ^ b - 1)) * x ^ a := by ring
  rw [e, abs_mul, abs_of_pos hxa]
  apply mul_le_mul_of_nonneg_right _ hxa.le
  have c1 : |Real.cos x ^ b - 1| ≤ Cb * x ^ 2 := by
    refine eb.trans ?_
    gcongr; nlinarith
  have c2 : |y ^ a - 1| ≤ Ca * x ^ 2 := by
    refine ea.trans ?_
    gcongr; linarith
  calc _ ≤ |y ^ a - 1| * |Real.cos x ^ b - 1 + 1| + |Real.cos x ^ b - 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
    _ ≤ (Ca * x ^ 2) * (1 + Cb) + Cb * x ^ 2 := by
        have : |Real.cos x ^ b - 1 + 1| ≤ 1 + Cb := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_one]; nlinarith
        gcongr
    _ = _ := by ring

lemma N_facts (α β : ℝ) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
    (n : ℝ) / 2 ≤ waveNumber α β n ∧ waveNumber α β n ≤ 2 * n := by
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 * |(α + β + 1) / 2| + 1)
  refine ⟨max 1 n₁, le_max_left _ _, fun n hn => ?_⟩
  have h2 : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  unfold waveNumber
  constructor <;> linarith [neg_abs_le ((α + β + 1) / 2), le_abs_self ((α + β + 1) / 2)]

lemma powSer_ac_eq (α β : ℝ) (n : ℕ) (s : ℝ) :
    powSer (ac α β n) s = ∑' j : ℕ, jCoeff α j * ∏ i ∈ range j,
      (if i < n then s * ((waveNumber α β n) ^ 2 - ((α + β + 1) / 2 + i) ^ 2) else 0) := by
  unfold powSer
  refine tsum_congr fun j => ?_
  by_cases hj : j ≤ n
  · unfold ac
    have : ∏ i ∈ range j, (if i < n then s * ((waveNumber α β n) ^ 2 - ((α + β + 1) / 2 + i) ^ 2) else 0)
        = s ^ j * ∏ i ∈ range j, ((waveNumber α β n) ^ 2 - ((α + β + 1) / 2 + i) ^ 2) := by
      have e : s ^ j = ∏ _i ∈ range j, s := by simp
      rw [e, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [if_pos (by have := Finset.mem_range.mp hi; omega)]
    rw [this]; ring
  · rw [ac_eq_zero α β (by omega), Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : n < j)) (by simp)]
    ring

set_option maxHeartbeats 1600000 in
lemma small_window (α β : ℝ) {c : ℝ} (hc : 0 < c) : ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 1 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n → ∀ θ : ℝ, 0 < θ → θ ≤ c / n →
      |uJ α β n θ - gB α (waveNumber α β n) θ| ≤ C * θ ^ (α + 5 / 2) := by
  set A : ℝ := (α + β + 1) / 2 with hA
  obtain ⟨n₁, hn₁, hN⟩ := N_facts α β
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt c
  set M : ℝ := 1 + c ^ 2 * (4 + (|A| + 1) ^ 2) with hM
  have hM1 : 1 ≤ M := by rw [hM]; have : 0 ≤ c ^ 2 * (4 + (|A| + 1) ^ 2) := by positivity
                         linarith
  obtain ⟨S, hS, hser⟩ := series_comp α hM1
  obtain ⟨Cw, hCw, hw⟩ := weight_near (α + 1 / 2) (β + 1 / 2)
  set D : ℝ := c ^ 2 + (|A| + 1) ^ 2 + 4 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨(Cw + D) * S * (2 : ℝ) ^ (-(α + 5 / 2)), max n₁ n₂, by positivity,
    le_max_of_le_left hn₁, ?_⟩
  intro n hn θ hθ hθc
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn₁.trans ((le_max_left _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hN1, hN2⟩ := hN n ((le_max_left _ _).trans hn)
  have hcn : c < n := by
    have : (n₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    linarith
  set N := waveNumber α β n with hNdef
  have hNpos : 0 < N := by linarith
  set x : ℝ := θ / 2 with hx
  have hx0 : 0 < x := by positivity
  have hnθ : θ * n ≤ c := by rwa [le_div_iff₀ hn0] at hθc
  have hx1 : x ≤ 1 := by
    have : θ ≤ 1 := by
      by_contra h
      push Not at h
      nlinarith
    linarith
  have hnx : n * x ≤ c / 2 := by rw [hx]; linarith
  have hnx2 : (n : ℝ) ^ 2 * x ^ 2 ≤ c ^ 2 / 4 := by
    have := pow_le_pow_left₀ (by positivity) hnx 2
    calc _ = (n * x) ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hNx2 : N ^ 2 * x ^ 2 ≤ c ^ 2 := by
    have : N ^ 2 ≤ (2 * n) ^ 2 := pow_le_pow_left₀ hNpos.le hN2 2
    calc N ^ 2 * x ^ 2 ≤ (2 * n) ^ 2 * x ^ 2 := by gcongr
      _ = 4 * ((n : ℝ) ^ 2 * x ^ 2) := by ring
      _ ≤ _ := by linarith
  obtain ⟨hs1, hs2⟩ := sin_sq_near hx0 hx1
  have hs0 : 0 ≤ Real.sin x ^ 2 := sq_nonneg _
  have hAi : ∀ i : ℕ, (A + i) ^ 2 ≤ (|A| + 1) ^ 2 * ((i : ℝ) + 1) ^ 2 := by
    intro i
    rw [← mul_pow, ← sq_abs (A + i)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    calc |A + i| ≤ |A| + i := by refine (abs_add_le _ _).trans ?_; rw [Nat.abs_cast]
      _ ≤ _ := by nlinarith [abs_nonneg A, mul_nonneg (abs_nonneg A) hi]
  set X : ℕ → ℝ := fun i => if i < n then Real.sin x ^ 2 * (N ^ 2 - (A + i) ^ 2) else 0 with hX
  have hy : |(N * θ / 2) ^ 2| ≤ M := by
    have e : (N * θ / 2) ^ 2 = N ^ 2 * x ^ 2 := by rw [hx]; ring
    rw [abs_of_nonneg (sq_nonneg _), e, hM]
    nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (|A| + 1)), sq_nonneg c]
  have hX1 : ∀ i, |X i| ≤ M := by
    intro i
    simp only [hX]
    split_ifs with hi
    · have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      have h1 := hAi i
      have h2 : ((i : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hi' 2
      rw [abs_mul, abs_of_nonneg hs0]
      calc _ ≤ x ^ 2 * (N ^ 2 + (|A| + 1) ^ 2 * (n : ℝ) ^ 2) := by
            apply mul_le_mul hs2 _ (abs_nonneg _) (sq_nonneg _)
            refine (abs_sub _ _).trans ?_
            rw [abs_of_nonneg (sq_nonneg N), abs_of_nonneg (sq_nonneg (A + i))]
            have : (|A| + 1) ^ 2 * ((i : ℝ) + 1) ^ 2 ≤ (|A| + 1) ^ 2 * (n : ℝ) ^ 2 := by gcongr
            linarith
        _ = N ^ 2 * x ^ 2 + (|A| + 1) ^ 2 * ((n : ℝ) ^ 2 * x ^ 2) := by ring
        _ ≤ c ^ 2 + (|A| + 1) ^ 2 * (c ^ 2 / 4) := by gcongr
        _ ≤ M := by
            rw [hM]
            nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (|A| + 1)), sq_nonneg c]
    · rw [abs_zero]; linarith
  have hXy : ∀ i : ℕ, |X i - (N * θ / 2) ^ 2| ≤ (x ^ 2 * D) * ((i : ℝ) + 1) ^ 2 := by
    intro i
    have e : (N * θ / 2) ^ 2 = N ^ 2 * x ^ 2 := by rw [hx]; ring
    have hi1 : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 2 := by
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      nlinarith
    rw [e]
    simp only [hX]
    split_ifs with hi
    · have e2 : Real.sin x ^ 2 * (N ^ 2 - (A + i) ^ 2) - N ^ 2 * x ^ 2 =
        -(N ^ 2 * (x ^ 2 - Real.sin x ^ 2) + Real.sin x ^ 2 * (A + i) ^ 2) := by ring
      have p1 : 0 ≤ x ^ 2 - Real.sin x ^ 2 := by linarith
      rw [e2, abs_neg, abs_of_nonneg (by positivity)]
      calc _ ≤ N ^ 2 * (x ^ 4 / 2) + x ^ 2 * ((|A| + 1) ^ 2 * ((i : ℝ) + 1) ^ 2) := by
            have := hAi i
            gcongr
            linarith
        _ = (N ^ 2 * x ^ 2) * x ^ 2 / 2 + x ^ 2 * ((|A| + 1) ^ 2 * ((i : ℝ) + 1) ^ 2) := by ring
        _ ≤ c ^ 2 * x ^ 2 * ((i : ℝ) + 1) ^ 2 + x ^ 2 * ((|A| + 1) ^ 2 * ((i : ℝ) + 1) ^ 2) := by
            have q1 : (N ^ 2 * x ^ 2) * x ^ 2 ≤ c ^ 2 * x ^ 2 := by gcongr
            have q2 : 0 ≤ c ^ 2 * x ^ 2 := by positivity
            have q4 : c ^ 2 * x ^ 2 * 1 ≤ c ^ 2 * x ^ 2 * ((i : ℝ) + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left hi1 q2
            linarith
        _ ≤ _ := by
            have q3 : 0 ≤ x ^ 2 * ((i : ℝ) + 1) ^ 2 := by positivity
            have q5 : x ^ 2 * D * ((i : ℝ) + 1) ^ 2 = c ^ 2 * x ^ 2 * ((i : ℝ) + 1) ^ 2 +
              x ^ 2 * ((|A| + 1) ^ 2 * ((i : ℝ) + 1) ^ 2) + 4 * (x ^ 2 * ((i : ℝ) + 1) ^ 2) := by
              rw [hD]; ring
            rw [q5]; linarith
    · push Not at hi
      have hi' : (n : ℝ) ≤ (i : ℝ) + 1 := by
        have : (n : ℝ) ≤ i := by exact_mod_cast hi
        linarith
      rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      calc N ^ 2 * x ^ 2 ≤ (2 * n) ^ 2 * x ^ 2 := by gcongr
        _ ≤ (2 * ((i : ℝ) + 1)) ^ 2 * x ^ 2 := by gcongr
        _ = (x ^ 2 * 4) * ((i : ℝ) + 1) ^ 2 := by ring
        _ ≤ _ := by
            gcongr
            rw [hD]; nlinarith [sq_nonneg c, sq_nonneg (|A| + 1)]
  obtain ⟨r1, r2⟩ := hser X ((N * θ / 2) ^ 2) (x ^ 2 * D) (by positivity) hX1 hy hXy
  have hF : powSer (ac α β n) (Real.sin x ^ 2) = ∑' j : ℕ, jCoeff α j * ∏ i ∈ range j, X i :=
    powSer_ac_eq α β n _
  rw [← hF] at r1 r2
  have hwx := hw x hx0 hx1
  have hxa : 0 < x ^ (α + 1 / 2) := by positivity
  have e : uJ α β n θ - gB α N θ =
      (Real.sin x ^ (α + 1 / 2) * Real.cos x ^ (β + 1 / 2) - x ^ (α + 1 / 2)) *
        powSer (ac α β n) (Real.sin x ^ 2) +
      x ^ (α + 1 / 2) * (powSer (ac α β n) (Real.sin x ^ 2) - powSer (jCoeff α) ((N * θ / 2) ^ 2)) := by
    unfold uJ gB; ring
  rw [e]
  have e3 : θ ^ (α + 5 / 2) = 2 ^ (α + 5 / 2) * (x ^ (α + 1 / 2) * x ^ 2) := by
    have h1 : θ = 2 * x := by rw [hx]; ring
    rw [h1, Real.mul_rpow (by norm_num) hx0.le]
    congr 1
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx0]
    congr 1; push_cast; ring
  calc _ ≤ |Real.sin x ^ (α + 1 / 2) * Real.cos x ^ (β + 1 / 2) - x ^ (α + 1 / 2)| *
        |powSer (ac α β n) (Real.sin x ^ 2)| +
      x ^ (α + 1 / 2) * |powSer (ac α β n) (Real.sin x ^ 2) - powSer (jCoeff α) ((N * θ / 2) ^ 2)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hxa]
    _ ≤ (Cw * x ^ 2 * x ^ (α + 1 / 2)) * S + x ^ (α + 1 / 2) * (x ^ 2 * D * S) := by gcongr
    _ = (Cw + D) * S * (x ^ (α + 1 / 2) * x ^ 2) := by ring
    _ = _ := by
        rw [e3, Real.rpow_neg (by norm_num)]
        have : (2 : ℝ) ^ (α + 5 / 2) ≠ 0 := by positivity
        field_simp

end Sz

namespace Sz
open Finset OMA.S_mo_358951 MO116682Proof

lemma gB_ode (α : ℝ) {N : ℝ} (hN : 0 < N) : ∃ p : ℝ → ℝ,
    (∀ θ, 0 < θ → HasDerivAt (gB α N) (p θ) θ) ∧
    (∀ θ, 0 < θ → HasDerivAt p (-(N ^ 2 + (1 / 4 - α ^ 2) / θ ^ 2) * gB α N θ) θ) := by
  obtain ⟨p, h1, h2⟩ := JT_ode α
  set κ : ℝ := N ^ (-α - 1 / 2) * (2 : ℝ) ^ (-(1 / 2) : ℝ) with hκ
  have hl : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => N * t) N θ := fun θ => by
    simpa using (hasDerivAt_id θ).const_mul N
  refine ⟨fun θ => κ * (p (N * θ) * N), ?_, ?_⟩
  · intro θ hθ
    have h3 := ((h1 (N * θ) (by positivity)).comp θ (hl θ)).const_mul κ
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hθ] with t ht
    exact gB_eq_JT α hN ht
  · intro θ hθ
    have h3 := (((h2 (N * θ) (by positivity)).comp θ (hl θ)).mul_const N).const_mul κ
    refine h3.congr_deriv ?_
    rw [gB_eq_JT α hN hθ, ← hκ]
    field_simp

lemma gB_bound (α : ℝ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ N θ : ℝ, 0 < N → 0 < θ → c ≤ N * θ →
    |gB α N θ| ≤ C * N ^ (-α - 1 / 2) := by
  obtain ⟨L, h⟩ := JT_asymp α
  obtain ⟨C, hC, h⟩ := h c hc
  refine ⟨C, hC, fun N θ hN hθ hNθ => ?_⟩
  rw [gB_eq_JT α hN hθ, abs_mul, abs_of_pos (by positivity)]
  have h1 := (h _ hNθ).1
  have h2 : (2 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have h3 : 0 < N ^ (-α - 1 / 2) := by positivity
  calc _ ≤ N ^ (-α - 1 / 2) * 1 * C := by gcongr
    _ = _ := by ring

lemma half_sin_lower {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi) : θ / 4 ≤ Real.sin (θ / 2) := by
  have h := Real.mul_le_sin (x := θ / 2) (by positivity) (by linarith)
  refine le_trans ?_ h
  have : 2 / Real.pi * (θ / 2) = θ / Real.pi := by ring
  rw [this]
  exact div_le_div_of_nonneg_left h0.le Real.pi_pos Real.pi_le_four

lemma half_cos_lower {θ ε : ℝ} (h0 : 0 < θ) (hε : 0 < ε) (h1 : θ ≤ Real.pi - ε) :
    Real.sin (ε / 2) ≤ Real.cos (θ / 2) ∧ 0 < Real.sin (ε / 2) := by
  refine ⟨?_, Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
  rw [← Real.cos_pi_div_two_sub]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

lemma q_bounds (α β : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi - ε →
    |qJ α β θ| ≤ K / θ ^ 2 ∧ |qJ α β θ - (1 / 4 - α ^ 2) / θ ^ 2| ≤ K := by
  set σ : ℝ := Real.sin (ε / 2) with hσ
  refine ⟨4 * |1 / 4 - α ^ 2| + 4 * |1 / 4 - β ^ 2| / σ ^ 2 + 1, by positivity, fun θ h0 h1 => ?_⟩
  obtain ⟨hc1, hσ0⟩ := half_cos_lower h0 hε h1
  rw [← hσ] at hc1 hσ0
  have hπ : θ ≤ Real.pi := by linarith
  have hs1 := half_sin_lower h0 hπ
  have hs2 : Real.sin (θ / 2) < θ / 2 := Real.sin_lt (by positivity)
  have hs3 := Real.sin_gt_sub_cube (x := θ / 2) (by positivity)
  set S := Real.sin (θ / 2) with hS
  set C := Real.cos (θ / 2) with hC
  have hS0 : 0 < S := by linarith
  have hC0 : 0 < C := by linarith
  have hθ4 : θ ≤ 4 := hπ.trans Real.pi_le_four
  have hθ2 : θ ^ 2 ≤ 16 := by nlinarith
  have hT1 : θ ^ 2 / 4 ≤ 4 * S ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hs1 2
    nlinarith
  have hT2 : 4 * S ^ 2 ≤ θ ^ 2 := by
    have := pow_le_pow_left₀ hS0.le hs2.le 2
    nlinarith
  have hT3 : θ ^ 2 - 4 * S ^ 2 ≤ θ ^ 4 / 12 := by
    have h5 : 0 ≤ θ / 2 - (θ / 2) ^ 3 / 6 := by
      have : (θ / 2) ^ 2 ≤ 6 := by nlinarith
      nlinarith
    have := pow_le_pow_left₀ h5 hs3.le 2
    nlinarith [sq_nonneg (θ ^ 3)]
  have i1 : 1 / (4 * S ^ 2) ≤ 4 / θ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have i2 : 0 ≤ 1 / (4 * S ^ 2) - 1 / θ ^ 2 := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) hT2
  have i3 : 1 / (4 * S ^ 2) - 1 / θ ^ 2 ≤ 1 := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_one (by positivity)]
    have : θ ^ 2 / 4 * θ ^ 2 ≤ 4 * S ^ 2 * θ ^ 2 := by gcongr
    nlinarith [pow_pos h0 4]
  have i4 : 1 / (4 * C ^ 2) ≤ 1 / (4 * σ ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have := pow_le_pow_left₀ hσ0.le hc1 2
    linarith
  have i4' : 0 ≤ 1 / (4 * C ^ 2) := by positivity
  have e1 : qJ α β θ = (1 / 4 - α ^ 2) * (1 / (4 * S ^ 2)) + (1 / 4 - β ^ 2) * (1 / (4 * C ^ 2)) := by
    unfold qJ; ring
  constructor
  · rw [e1]
    calc _ ≤ |1 / 4 - α ^ 2| * (1 / (4 * S ^ 2)) + |1 / 4 - β ^ 2| * (1 / (4 * C ^ 2)) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg i4', abs_of_pos (by positivity : 0 < 1 / (4 * S ^ 2))]
      _ ≤ |1 / 4 - α ^ 2| * (4 / θ ^ 2) + |1 / 4 - β ^ 2| * (1 / (4 * σ ^ 2) * (16 / θ ^ 2)) := by
          have : 1 ≤ 16 / θ ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
          have h6 : 1 / (4 * C ^ 2) ≤ 1 / (4 * σ ^ 2) * (16 / θ ^ 2) :=
            i4.trans (le_mul_of_one_le_right (by positivity) this)
          gcongr
      _ = (4 * |1 / 4 - α ^ 2| + 4 * |1 / 4 - β ^ 2| / σ ^ 2) / θ ^ 2 := by
          field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have e2 : qJ α β θ - (1 / 4 - α ^ 2) / θ ^ 2 =
        (1 / 4 - α ^ 2) * (1 / (4 * S ^ 2) - 1 / θ ^ 2) + (1 / 4 - β ^ 2) * (1 / (4 * C ^ 2)) := by
      rw [e1]; ring
    rw [e2]
    calc _ ≤ |1 / 4 - α ^ 2| * (1 / (4 * S ^ 2) - 1 / θ ^ 2) + |1 / 4 - β ^ 2| * (1 / (4 * C ^ 2)) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg i4', abs_of_nonneg i2]
      _ ≤ |1 / 4 - α ^ 2| * 1 + |1 / 4 - β ^ 2| * (1 / (4 * σ ^ 2)) := by gcongr
      _ ≤ _ := by
          have a1 : 0 ≤ |1 / 4 - α ^ 2| := abs_nonneg _
          have a2 : 0 ≤ |1 / 4 - β ^ 2| / σ ^ 2 := by positivity
          have a3 : |1 / 4 - β ^ 2| * (1 / (4 * σ ^ 2)) = (|1 / 4 - β ^ 2| / σ ^ 2) / 4 := by
            field_simp
          have a4 : 4 * |1 / 4 - β ^ 2| / σ ^ 2 = 4 * (|1 / 4 - β ^ 2| / σ ^ 2) := by ring
          rw [a3, a4]; linarith

lemma rpow_between {a t b : ℝ} (e : ℝ) (ha : 0 < a) (h1 : a ≤ t) (h2 : t ≤ b) :
    t ^ e ≤ a ^ e + b ^ e := by
  have ht : 0 < t := by linarith
  have hb : 0 < b := by linarith
  have pa : 0 < a ^ e := by positivity
  have pb : 0 < b ^ e := by positivity
  rcases le_total 0 e with h | h
  · have := Real.rpow_le_rpow ht.le h2 h
    linarith
  · have := Real.rpow_le_rpow_of_nonpos ha h1 h
    linarith

lemma rpow_scale {a b m t : ℝ} (e : ℝ) (ha : 0 < a) (hm : 0 < m) (h1 : a * m ≤ t) (h2 : t ≤ b * m) :
    t ^ e ≤ (a ^ e + b ^ e) * m ^ e := by
  have h := rpow_between e (by positivity) h1 h2
  have hb : 0 < b := by
    have : 0 < b * m := by nlinarith [mul_pos ha hm]
    exact (pos_iff_pos_of_mul_pos this).mpr hm
  rw [Real.mul_rpow ha.le hm.le, Real.mul_rpow hb.le hm.le] at h
  linarith

set_option maxHeartbeats 1600000 in
lemma large_window (α β : ℝ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 1 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n → ∀ θ : ℝ, c / n ≤ θ → θ ≤ Real.pi - ε →
      |uJ α β n θ - gB α (waveNumber α β n) θ| ≤ C * θ * (n : ℝ) ^ (-α - 3 / 2) := by
  obtain ⟨n₁, hn₁, hNf⟩ := N_facts α β
  obtain ⟨Cs, n₂, hCs, hn₂, hsw⟩ := small_window α β hc
  obtain ⟨Cg, hCg, hg⟩ := gB_bound α (by positivity : 0 < c / 4)
  obtain ⟨K, hK, hq⟩ := q_bounds α β hε
  set E1 : ℝ := (c / 2) ^ (α + 5 / 2) + c ^ (α + 5 / 2) with hE1
  set E2 : ℝ := (1 / 2) ^ (-α - 3 / 2) + 2 ^ (-α - 3 / 2) with hE2
  have hE1p : 0 < E1 := by positivity
  have hE2p : 0 < E2 := by positivity
  refine ⟨Real.exp (4 * K / c) * (Cs * E1 * (1 + 8 / c) / c + 2 * K * Cg * E2), max n₁ n₂,
    by positivity, le_max_of_le_left hn₁, ?_⟩
  intro n hn θ hθ1 hθ2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn₁.trans ((le_max_left _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hN1, hN2⟩ := hNf n ((le_max_left _ _).trans hn)
  have hsw := hsw n ((le_max_right _ _).trans hn)
  set N := waveNumber α β n with hNdef
  have hN : 0 < N := by linarith
  obtain ⟨pg, hpg1, hpg2⟩ := gB_ode α hN
  set w : ℝ → ℝ := fun t => uJ α β n t - gB α N t with hw
  set p : ℝ → ℝ := fun t => pJ α β n t - pg t with hp
  set d : ℝ → ℝ := fun t => -(N ^ 2 + qJ α β t) * uJ α β n t -
    -(N ^ 2 + (1 / 4 - α ^ 2) / t ^ 2) * gB α N t with hd
  have hπ : Real.pi - ε < Real.pi := by linarith
  have dw : ∀ t, 0 < t → t < Real.pi → HasDerivAt w (p t) t := fun t h0 h1 =>
    (hasDerivAt_uJ α β n h0 h1).sub (hpg1 t h0)
  have dp : ∀ t, 0 < t → t < Real.pi → HasDerivAt p (d t) t := fun t h0 h1 =>
    (hasDerivAt_pJ α β n h0 h1).sub (hpg2 t h0)
  set a : ℝ := c / (2 * n) with ha
  set b : ℝ := c / n with hb
  have ha0 : 0 < a := by positivity
  have hab : b = 2 * a := by rw [ha, hb]; field_simp
  have han : a * n = c / 2 := by rw [ha]; field_simp
  have hbn : b * n = c := by rw [hb]; field_simp
  have hab' : a < b := by linarith
  have hθ0 : 0 < θ := by linarith
  set W : ℝ := Cs * E1 * (n : ℝ) ^ (-(α + 5 / 2)) with hW
  have hWp : 0 < W := by positivity
  have hwb : ∀ t, a ≤ t → t ≤ b → |w t| ≤ W := by
    intro t h1 h2
    have ht0 : 0 < t := by linarith
    refine (hsw t ht0 h2).trans ?_
    rw [hW, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hCs.le
    have h3 := rpow_scale (a := c / 2) (b := c) (m := (n : ℝ)⁻¹) (t := t) (α + 5 / 2) (by positivity)
      (by positivity) (by rw [← han]; field_simp; exact h1) (by rw [← hbn]; field_simp; exact h2)
    rwa [Real.inv_rpow hn0.le, ← Real.rpow_neg hn0.le] at h3
  obtain ⟨ξ, hξ, hξp⟩ := exists_hasDerivAt_eq_slope w p hab'
    (fun t ht => (dw t (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt)
    (fun t ht => dw t (by linarith [ht.1]) (by linarith [ht.2]))
  have hξ0 : 0 < ξ := by linarith [hξ.1]
  have hpξ : |p ξ| / N ≤ 8 / c * W := by
    rw [hξp, abs_div, abs_of_pos (by linarith : 0 < b - a)]
    have h1 : |w b - w a| ≤ 2 * W := by
      refine (abs_sub _ _).trans ?_
      have := hwb a le_rfl hab'.le
      have := hwb b hab'.le le_rfl
      linarith
    have h2 : b - a = a := by linarith
    rw [h2, div_div, div_le_iff₀ (by positivity)]
    have h3 : c / 4 ≤ a * N := by
      calc c / 4 = a * (n / 2) := by rw [ha]; field_simp; ring
        _ ≤ _ := by gcongr
    calc _ ≤ 2 * W := h1
      _ = 8 / c * W * (c / 4) := by field_simp; ring
      _ ≤ _ := by gcongr
  have hNt : ∀ t, a ≤ t → c / 4 ≤ N * t := by
    intro t ht
    calc c / 4 = (n / 2) * a := by rw [ha]; field_simp; ring
      _ ≤ _ := by gcongr
  set G : ℝ := Cg * N ^ (-α - 1 / 2) with hG
  have hGp : 0 < G := by positivity
  have hdef : ∀ t ∈ Set.Icc ξ θ, |d t + N ^ 2 * w t| ≤ K / t ^ 2 * |w t| + K * G := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    obtain ⟨q1, q2⟩ := hq t ht0 (ht.2.trans hθ2)
    have g1 := hg N t hN ht0 (hNt t (by linarith [ht.1, hξ.1]))
    have e : d t + N ^ 2 * w t = -(qJ α β t * w t) -
        (qJ α β t - (1 / 4 - α ^ 2) / t ^ 2) * gB α N t := by
      simp only [hd, hw]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul]
    gcongr
  have hen := energy_bound hξ0 hN hK.le (by positivity : 0 < K * G) (w := w) (p := p) (d := d)
    (fun t ht => dw t (by linarith [ht.1]) (by linarith [ht.2]))
    (fun t ht => dp t (by linarith [ht.1]) (by linarith [ht.2])) hdef θ ⟨by linarith [hξ.2], le_rfl⟩
  have x1 : Real.exp (K / (N * ξ)) ≤ Real.exp (4 * K / c) := by
    apply Real.exp_le_exp.mpr
    have := hNt ξ hξ.1.le
    calc K / (N * ξ) ≤ K / (c / 4) := by gcongr
      _ = _ := by field_simp
  have hWθ : W ≤ Cs * E1 / c * θ * (n : ℝ) ^ (-α - 3 / 2) := by
    have h1 : (n : ℝ) ^ (-(α + 5 / 2)) = (n : ℝ) ^ (-α - 3 / 2) / n := by
      rw [← Real.rpow_sub_one hn0.ne']; congr 1; ring
    have h2 : 1 / (n : ℝ) ≤ θ / c := by
      rw [div_le_div_iff₀ hn0 hc]
      have : c / n * n ≤ θ * n := by gcongr
      rw [div_mul_cancel₀ _ hn0.ne'] at this
      linarith
    calc W = Cs * E1 * (n : ℝ) ^ (-α - 3 / 2) * (1 / n) := by rw [hW, h1]; ring
      _ ≤ Cs * E1 * (n : ℝ) ^ (-α - 3 / 2) * (θ / c) := by gcongr
      _ = _ := by ring
  have hGθ : 2 * (K * G) / N * (θ - ξ) ≤ 2 * K * Cg * E2 * θ * (n : ℝ) ^ (-α - 3 / 2) := by
    have h1 : N ^ (-α - 1 / 2) / N = N ^ (-α - 3 / 2) := by
      rw [← Real.rpow_sub_one hN.ne']; congr 1; ring
    have h2 : N ^ (-α - 3 / 2) ≤ E2 * (n : ℝ) ^ (-α - 3 / 2) :=
      rpow_scale _ (by norm_num) hn0 (by linarith) hN2
    calc _ = 2 * K * Cg * (N ^ (-α - 1 / 2) / N) * (θ - ξ) := by rw [hG]; ring
      _ ≤ 2 * K * Cg * (E2 * (n : ℝ) ^ (-α - 3 / 2)) * θ := by
          rw [h1]
          have : 0 ≤ θ - ξ := by linarith [hξ.2]
          gcongr
          linarith
      _ = _ := by ring
  have hwξ := hwb ξ hξ.1.le hξ.2.le
  have h0 : 0 ≤ 2 * (K * G) / N * (θ - ξ) := by
    have : 0 ≤ θ - ξ := by linarith [hξ.2]
    positivity
  calc _ ≤ _ := hen
    _ ≤ Real.exp (4 * K / c) * (W + 8 / c * W + 2 * (K * G) / N * (θ - ξ)) := by gcongr
    _ = Real.exp (4 * K / c) * (W * (1 + 8 / c) + 2 * (K * G) / N * (θ - ξ)) := by ring
    _ ≤ Real.exp (4 * K / c) * ((Cs * E1 / c * θ * (n : ℝ) ^ (-α - 3 / 2)) * (1 + 8 / c) +
          2 * K * Cg * E2 * θ * (n : ℝ) ^ (-α - 3 / 2)) := by gcongr
    _ = _ := by ring

lemma hilb_eq (α β : ℝ) {n : ℕ} {θ : ℝ} (hn : 0 < (n : ℝ) + α + 1) (hN : 0 < waveNumber α β n)
    (h0 : 0 < θ) (h1 : θ < Real.pi) :
    hilbError α β n θ = rG α n * Real.sqrt (2 / Real.sin θ) *
      (uJ α β n θ - gB α (waveNumber α β n) θ) := by
  have hs := half_sin_pos h0 h1
  have hc := half_cos_pos h0 h1
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [this, Real.cos_two_mul, Real.cos_sq']
    ring
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [this, Real.sin_two_mul]
  unfold hilbError
  simp only
  rw [hcos, jacobi_eq_powSer α β hn, besselJ_same, besselJ_eq_powSer α _ (by positivity)]
  set N := waveNumber α β n
  have e1 : Real.sqrt (θ / Real.sin θ) = Real.sqrt (2 / Real.sin θ) * (θ / 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  have e2 : Real.sqrt (2 / Real.sin θ) *
      (Real.sin (θ / 2) ^ (1 / 2 : ℝ) * Real.cos (θ / 2) ^ (1 / 2 : ℝ)) = 1 := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hs.le, ← Real.sqrt_mul (by positivity),
      hsin]
    have : 2 / (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) * (Real.sin (θ / 2) * Real.cos (θ / 2)) = 1 := by
      field_simp
    rw [this, Real.sqrt_one]
  have e3 : N ^ (-α) * (N * θ / 2) ^ α = (θ / 2) ^ α := by
    have : N * θ / 2 = N * (θ / 2) := by ring
    rw [this, Real.mul_rpow hN.le (by positivity), ← mul_assoc, ← Real.rpow_add hN]
    simp
  rw [e1]
  unfold uJ gB rG
  rw [Real.rpow_add hs, Real.rpow_add hc, Real.rpow_add (by positivity : 0 < θ / 2)]
  set F := powSer (ac α β n) (Real.sin (θ / 2) ^ 2)
  set P := powSer (jCoeff α) ((N * θ / 2) ^ 2)
  linear_combination (-(Real.sin (θ / 2) ^ α * Real.cos (θ / 2) ^ β *
      (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * F)) * e2 -
    (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * Real.sqrt (2 / Real.sin θ) *
      (θ / 2) ^ (1 / 2 : ℝ) * P * e3

lemma rG_bound (α : ℝ) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → 0 < (n : ℝ) + α + 1 ∧ 0 < rG α n ∧
    rG α n ≤ 2 * (n : ℝ) ^ α := by
  obtain ⟨C, n₁, hC, hn₁, h⟩ := RGb_all α
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (C + |α|)
  refine ⟨max n₁ n₂, le_max_of_le_left hn₁, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn₁.trans ((le_max_left _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : (n₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hpos : 0 < (n : ℝ) + α + 1 := by linarith [neg_abs_le α]
  have h1 := h n ((le_max_left _ _).trans hn)
  have h2 : C / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; linarith [abs_nonneg α]
  have hp : (0 : ℝ) < (n : ℝ) ^ α := by positivity
  have h3 : rG α n = RG α n * (n : ℝ) ^ α := by unfold RG; field_simp
  refine ⟨hpos, ?_, ?_⟩
  · unfold rG
    have := Real.Gamma_pos_of_pos hpos
    positivity
  · rw [h3]
    have := (abs_le.mp (h1.trans h2)).2
    gcongr
    linarith

theorem hilb_all (α β c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
        0 < waveNumber α β n ∧
        (∀ θ : ℝ, c / (n : ℝ) ≤ θ → θ ≤ Real.pi - ε →
          |hilbError α β n θ| ≤ C * θ ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
        (∀ θ : ℝ, 0 < θ → θ ≤ c / (n : ℝ) →
          |hilbError α β n θ| ≤ C * θ ^ (α + 2) * (n : ℝ) ^ α) := by
  obtain ⟨n₁, hn₁, hNf⟩ := N_facts α β
  obtain ⟨Cs, n₂, hCs, hn₂, hsw⟩ := small_window α β hc
  obtain ⟨Cl, n₃, hCl, hn₃, hlw⟩ := large_window α β hc hε
  obtain ⟨n₄, hn₄, hr⟩ := rG_bound α
  obtain ⟨n₅, hn₅⟩ := exists_nat_gt c
  set σ : ℝ := |Real.sin (ε / 2)| with hσ
  refine ⟨2 * Real.sqrt (4 / σ) * Cl + 8 * Cs, max (max n₁ n₂) (max (max n₃ n₄) n₅), by positivity,
    by simp only [lt_max_iff]; left; left; omega, ?_⟩
  intro n hn
  have m1 : n₁ ≤ n := by simp only [max_le_iff] at hn; tauto
  have m2 : n₂ ≤ n := by simp only [max_le_iff] at hn; tauto
  have m3 : n₃ ≤ n := by simp only [max_le_iff] at hn; tauto
  have m4 : n₄ ≤ n := by simp only [max_le_iff] at hn; tauto
  have m5 : n₅ ≤ n := by simp only [max_le_iff] at hn; tauto
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn₁.trans m1
  have hn0 : (0 : ℝ) < n := by linarith
  have hcn : c / n < 1 := by
    rw [div_lt_one hn0]
    have : (n₅ : ℝ) ≤ n := by exact_mod_cast m5
    linarith
  have hN : 0 < waveNumber α β n := by have := (hNf n m1).1; linarith
  obtain ⟨hpos, hr0, hr1⟩ := hr n m4
  have key : ∀ θ : ℝ, 0 < θ → θ < Real.pi → Real.sqrt (2 / Real.sin θ) =
      Real.sqrt (2 * θ / Real.sin θ) * θ ^ (-(1 / 2) : ℝ) := by
    intro θ h0 h1
    have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 h1
    rw [Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  refine ⟨hN, ?_, ?_⟩
  · intro θ h1 h2
    have h0 : 0 < θ := lt_of_lt_of_le (by positivity) h1
    have hπ : θ < Real.pi := by linarith
    have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    obtain ⟨c1, c2⟩ := half_cos_lower h0 hε h2
    have hσ' : σ = Real.sin (ε / 2) := abs_of_pos c2
    have hσ0 : 0 < σ := by rw [hσ']; exact c2
    have s1 := half_sin_lower h0 hπ.le
    have q1 : 2 * θ / Real.sin θ ≤ 4 / σ := by
      have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have : θ = 2 * (θ / 2) := by ring
        conv_lhs => rw [this, Real.sin_two_mul]
      rw [div_le_div_iff₀ hsθ hσ0, hsin]
      have : θ / 4 * σ ≤ Real.sin (θ / 2) * Real.cos (θ / 2) := by
        rw [hσ']
        exact mul_le_mul s1 c1 c2.le (by linarith)
      linarith
    rw [hilb_eq α β hpos hN h0 hπ, abs_mul, abs_mul, abs_of_pos hr0, abs_of_nonneg (Real.sqrt_nonneg _),
      key θ h0 hπ]
    have h3 := hlw n m3 θ h1 h2
    have e1 : θ ^ (-(1 / 2) : ℝ) * θ = θ ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add_one h0.ne']; norm_num
    have e2 : (n : ℝ) ^ α * (n : ℝ) ^ (-α - 3 / 2) = (n : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    calc _ ≤ 2 * (n : ℝ) ^ α * (Real.sqrt (4 / σ) * θ ^ (-(1 / 2) : ℝ)) *
          (Cl * θ * (n : ℝ) ^ (-α - 3 / 2)) := by gcongr
      _ = 2 * Real.sqrt (4 / σ) * Cl * (θ ^ (-(1 / 2) : ℝ) * θ) *
          ((n : ℝ) ^ α * (n : ℝ) ^ (-α - 3 / 2)) := by ring
      _ = 2 * Real.sqrt (4 / σ) * Cl * θ ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2) : ℝ) := by rw [e1, e2]
      _ ≤ _ := by gcongr; linarith
  · intro θ h0 h2
    have hθ1 : θ < 1 := by linarith
    have hπ : θ < Real.pi := by linarith [Real.pi_gt_three]
    have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    have q1 : 2 * θ / Real.sin θ ≤ 4 ^ 2 := by
      have := Real.sin_gt_sub_cube h0
      rw [div_le_iff₀ hsθ]
      nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]
    have q2 : Real.sqrt (2 * θ / Real.sin θ) ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; exact q1
    rw [hilb_eq α β hpos hN h0 hπ, abs_mul, abs_mul, abs_of_pos hr0, abs_of_nonneg (Real.sqrt_nonneg _),
      key θ h0 hπ]
    have h3 := hsw n m2 θ h0 h2
    have e1 : θ ^ (-(1 / 2) : ℝ) * θ ^ (α + 5 / 2) = θ ^ (α + 2) := by
      rw [← Real.rpow_add h0]; congr 1; ring
    have p1 : 0 ≤ 2 * Real.sqrt (4 / σ) * Cl := by positivity
    calc _ ≤ 2 * (n : ℝ) ^ α * (4 * θ ^ (-(1 / 2) : ℝ)) * (Cs * θ ^ (α + 5 / 2)) := by gcongr
      _ = 8 * Cs * (θ ^ (-(1 / 2) : ℝ) * θ ^ (α + 5 / 2)) * (n : ℝ) ^ α := by ring
      _ = 8 * Cs * θ ^ (α + 2) * (n : ℝ) ^ α := by rw [e1]
      _ ≤ _ := by gcongr; linarith

end Sz

namespace Sz
open Finset OMA.S_mo_358951 MO116682Proof

lemma phase_choice (Λ : ℂ) {N : ℝ} (hN : 0 < N) (h : 2 * Real.pi ≤ N * (Real.pi / 2 - 1)) :
    ∃ θ : ℝ, 1 ≤ θ ∧ θ ≤ Real.pi / 2 ∧
      (Λ * Complex.exp (-(Complex.I * (N : ℂ) * (θ : ℂ)))).re = ‖Λ‖ := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (Complex.arg Λ) N
  simp only [zsmul_eq_mul, Set.mem_Ico] at hk
  set φ : ℝ := Complex.arg Λ + (k : ℝ) * (2 * Real.pi) with hφ
  refine ⟨φ / N, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hN]; linarith [hk.1]
  · rw [div_le_iff₀ hN]; nlinarith [hk.2]
  · have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have e1 : Complex.I * (N : ℂ) * ((φ / N : ℝ) : ℂ) = (φ : ℂ) * Complex.I := by
      push_cast; field_simp
    rw [e1]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I Λ]
    rw [mul_assoc, ← Complex.exp_add]
    have e2 : (Complex.arg Λ : ℂ) * Complex.I + -((φ : ℂ) * Complex.I) =
        ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [hφ]; push_cast; ring
    rw [e2, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.ofReal_re]

lemma uJ_symm (α : ℝ) (m : ℕ) (hn : 0 < ((2 * m : ℕ) : ℝ) + α + 1) (θ : ℝ) :
    uJ α α (2 * m) (Real.pi - θ) = uJ α α (2 * m) θ := by
  have e1 : Real.sin ((Real.pi - θ) / 2) = Real.cos (θ / 2) := by
    rw [← Real.sin_pi_div_two_sub]; congr 1; ring
  have e2 : Real.cos ((Real.pi - θ) / 2) = Real.sin (θ / 2) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; ring
  have hr : Real.Gamma (((2 * m : ℕ) : ℝ) + α + 1) / ((2 * m).factorial : ℝ) ≠ 0 := by
    have := Real.Gamma_pos_of_pos hn
    positivity
  have h1 := jacobi_eq_powSer α α hn (Real.cos (θ / 2) ^ 2)
  have h2 := jacobi_eq_powSer α α hn (Real.sin (θ / 2) ^ 2)
  have e3 : 1 - 2 * Real.cos (θ / 2) ^ 2 = -(1 - 2 * Real.sin (θ / 2) ^ 2) := by
    rw [Real.cos_sq']; ring
  rw [e3, jacobi_neg, pow_mul, neg_one_sq, one_pow, one_mul, h2] at h1
  have h3 := mul_left_cancel₀ hr h1
  unfold uJ
  rw [e1, e2, h3]
  ring

lemma pJ_mid (α : ℝ) (m : ℕ) (hn : 0 < ((2 * m : ℕ) : ℝ) + α + 1) :
    pJ α α (2 * m) (Real.pi / 2) = 0 := by
  have hπ := Real.pi_pos
  have h1 := hasDerivAt_uJ α α (2 * m) (θ := Real.pi / 2) (by linarith) (by linarith)
  have h2 : HasDerivAt (fun t : ℝ => Real.pi - t) (-1) (Real.pi / 2) := by
    simpa using (hasDerivAt_id (Real.pi / 2)).const_sub Real.pi
  have h3 : HasDerivAt (uJ α α (2 * m)) (pJ α α (2 * m) (Real.pi / 2)) (Real.pi - Real.pi / 2) := by
    have : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [this]; exact h1
  have h4 := h3.comp (Real.pi / 2) h2
  have h5 : (uJ α α (2 * m)) ∘ (fun t : ℝ => Real.pi - t) = uJ α α (2 * m) := by
    funext t; exact uJ_symm α m hn t
  rw [h5] at h4
  have := h1.unique h4
  linarith

lemma uJ_mid (α : ℝ) {m : ℕ} (hm : 1 ≤ m) (hn : 0 < (m : ℝ) + α + 1) :
    (-1) ^ m * uJ α α (2 * m) (Real.pi / 2) =
      (1 / 2 : ℝ) ^ (α + 1 / 2) * (RG (-(1 / 2)) m / (RG α m) / √Real.pi * (m : ℝ) ^ (-(α + 1 / 2))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn2 : 0 < ((2 * m : ℕ) : ℝ) + α + 1 := by push_cast; linarith
  have e0 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have hsc : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
    have h1 := Real.sin_two_mul (Real.pi / 4)
    have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h2, Real.sin_pi_div_two] at h1
    linarith
  have hs2 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    have h : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    rw [← h] at hsc
    rw [sq]; exact hsc
  have h1 := jacobi_eq_powSer α α hn2 (1 / 2)
  have e1 : (1 : ℝ) - 2 * (1 / 2) = 0 := by norm_num
  rw [e1, jacobi_zero_symm] at h1
  unfold realChoose at h1
  rw [gamma_prod hn2] at h1
  have e2 : ((2 * m : ℕ) : ℝ) + α + 1 - m = m + α + 1 := by push_cast; ring
  rw [e2] at h1
  have hG := Real.Gamma_pos_of_pos hn2
  have hG2 := Real.Gamma_pos_of_pos hn
  unfold uJ
  have hs0 : 0 ≤ Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hc0 : 0 ≤ Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  rw [e0, hs2, ← Real.mul_rpow hs0 hc0, hsc]
  have hcen := central_eq m hm
  have e3 : (m : ℝ) ^ (-(α + 1 / 2)) = (m : ℝ) ^ (-(1 / 2) : ℝ) / (m : ℝ) ^ α := by
    rw [← Real.rpow_sub hm0]; congr 1; ring
  have hma : (0 : ℝ) < (m : ℝ) ^ α := by positivity
  have hRG : RG α m * (m : ℝ) ^ α = Real.Gamma ((m : ℝ) + α + 1) / m.factorial := by
    unfold RG rG; field_simp
  have hRGp : 0 < RG α m := RG_pos hm hn
  have e4 : RG (-(1 / 2)) m / RG α m / √Real.pi * (m : ℝ) ^ (-(α + 1 / 2)) =
      (RG (-(1 / 2)) m * (m : ℝ) ^ (-(1 / 2 : ℝ)) / √Real.pi) / (RG α m * (m : ℝ) ^ α) := by
    rw [e3]; field_simp
  rw [e4, ← hcen, hRG]
  have hsign : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  set F := powSer (ac α α (2 * m)) (1 / 2)
  have h2 : F = (-1) ^ m * (((2 * m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2 * 2 ^ (2 * m)) /
      (Real.Gamma ((m : ℝ) + α + 1) / m.factorial)) := by
    have hf2 : (0 : ℝ) < (2 * m).factorial := by positivity
    have hf : (0 : ℝ) < m.factorial := by positivity
    unfold invGamma at h1
    rw [one_div, inv_pow] at h1
    have hr : Real.Gamma (((2 * m : ℕ) : ℝ) + α + 1) / ((2 * m).factorial : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hr
    rw [← h1]
    field_simp
  rw [h2]
  linear_combination ((1 / 2 : ℝ) ^ (α + 1 / 2) *
    (((2 * m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2 * 2 ^ (2 * m)) /
      (Real.Gamma ((m : ℝ) + α + 1) / m.factorial))) * hsign

/-- rescaled midpoint value -/
noncomputable def Vm (α : ℝ) (m : ℕ) : ℝ :=
  (waveNumber α α (2 * m)) ^ (α + 1 / 2) * uJ α α (2 * m) (Real.pi / 2)

lemma Vm_tendsto (α : ℝ) : Filter.Tendsto (fun m : ℕ => (-1) ^ m * Vm α m) Filter.atTop
    (nhds (1 / √Real.pi)) := by
  have h1 : Filter.Tendsto (fun m : ℕ => (1 + (α + 1 / 2) / 2 / (m : ℝ)) ^ (α + 1 / 2) *
      (RG (-(1 / 2)) m / RG α m / √Real.pi)) Filter.atTop (nhds (1 / √Real.pi)) := by
    have a1 : Filter.Tendsto (fun m : ℕ => 1 + (α + 1 / 2) / 2 / (m : ℝ)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat ((α + 1 / 2) / 2)).const_add 1
    have a2 := a1.rpow_const (p := α + 1 / 2) (Or.inl one_ne_zero)
    have a3 := ((RG_tendsto (-(1 / 2))).div (RG_tendsto α) one_ne_zero).div_const (√Real.pi)
    have a4 := a2.mul a3
    simpa using a4
  refine h1.congr' ?_
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (|α| + 1)
  filter_upwards [Filter.eventually_ge_atTop (max 1 n₁)] with m hm
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm2 : (n₁ : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  have hpos : 0 < (m : ℝ) + α + 1 := by linarith [neg_abs_le α]
  unfold Vm
  have e1 : (-1) ^ m * ((waveNumber α α (2 * m)) ^ (α + 1 / 2) * uJ α α (2 * m) (Real.pi / 2)) =
      (waveNumber α α (2 * m)) ^ (α + 1 / 2) * ((-1) ^ m * uJ α α (2 * m) (Real.pi / 2)) := by ring
  rw [e1, uJ_mid α hm1 hpos]
  have hNp : 0 < 1 + (α + 1 / 2) / 2 / (m : ℝ) := by
    have : -1 < (α + 1 / 2) / 2 / (m : ℝ) := by
      rw [lt_div_iff₀ hm0]; linarith [neg_abs_le α]
    linarith
  have e2 : waveNumber α α (2 * m) = 2 * m * (1 + (α + 1 / 2) / 2 / (m : ℝ)) := by
    unfold waveNumber; push_cast; field_simp; ring
  rw [e2, Real.mul_rpow (by positivity) hNp.le, Real.mul_rpow (by norm_num) hm0.le]
  have e3 : (2 : ℝ) ^ (α + 1 / 2) * (1 / 2 : ℝ) ^ (α + 1 / 2) = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have e4 : (m : ℝ) ^ (α + 1 / 2) * (m : ℝ) ^ (-(α + 1 / 2)) = 1 := by
    rw [← Real.rpow_add hm0]; simp
  set P := (1 + (α + 1 / 2) / 2 / (m : ℝ)) ^ (α + 1 / 2)
  set Q := RG (-(1 / 2)) m / RG α m / √Real.pi
  linear_combination (-(P * Q)) * e3 - (P * Q) * (2 : ℝ) ^ (α + 1 / 2) * (1 / 2 : ℝ) ^ (α + 1 / 2) * e4

set_option maxHeartbeats 1600000 in
lemma phase_bound (α : ℝ) (L : ℂ)
    (hL : ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, c ≤ z → |JT α z| ≤ C ∧
      |JT α z - (L * Complex.exp (-(Complex.I * (z : ℂ)))).re| ≤ C / z) :
    ∃ (C : ℝ) (m₀ : ℕ), 0 < C ∧ 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ θ : ℝ, 1 ≤ θ → θ ≤ Real.pi / 2 →
      |(((((2 : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * L - (Vm α m : ℂ) *
        Complex.exp (Complex.I * (waveNumber α α (2 * m) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * (waveNumber α α (2 * m) : ℂ) * (θ : ℂ)))).re| ≤ C / m := by
  obtain ⟨C1, hC1, hJ⟩ := hL (1 / 4) (by norm_num)
  obtain ⟨n₁, hn₁, hNf⟩ := N_facts α α
  obtain ⟨Cl, n₂, hCl, hn₂, hlw⟩ := large_window α α one_pos one_pos
  obtain ⟨Cg, hCg, hg⟩ := gB_bound α (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨K, hK, hq⟩ := q_bounds α α one_pos
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt (|α| + 1)
  set a : ℝ := α + 1 / 2 with ha
  set E : ℝ := (1 / 2) ^ a + 2 ^ a with hE
  have hEp : 0 < E := by positivity
  set B0 : ℝ := Cg + 2 * Cl * E with hB0
  have hB0p : 0 < B0 := by positivity
  refine ⟨C1 + 2 * Cl * E + K * B0, max (max n₁ n₂) n₃, by positivity,
    le_max_of_le_left (le_max_of_le_left hn₁), ?_⟩
  intro m hm θ hθ1 hθ2
  have m1 : n₁ ≤ 2 * m := by simp only [max_le_iff] at hm; omega
  have m2 : n₂ ≤ 2 * m := by simp only [max_le_iff] at hm; omega
  have m3 : n₃ ≤ m := by simp only [max_le_iff] at hm; omega
  have m4 : 1 ≤ m := by simp only [max_le_iff] at hm; omega
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast m4
  have hm0 : (0 : ℝ) < m := by linarith
  have hm3 : (n₃ : ℝ) ≤ m := by exact_mod_cast m3
  have hpi1 := Real.pi_gt_three
  have hpi2 := Real.pi_le_four
  obtain ⟨hN1, hN2⟩ := hNf (2 * m) m1
  have hlw := hlw (2 * m) m2
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * m := by push_cast; ring
  rw [hcast] at hN1 hN2 hlw
  have hpos : 0 < ((2 * m : ℕ) : ℝ) + α + 1 := by rw [hcast]; linarith [neg_abs_le α]
  have hpmid := pJ_mid α m hpos
  have hVdef : Vm α m = (waveNumber α α (2 * m)) ^ a * uJ α α (2 * m) (Real.pi / 2) := rfl
  set N := waveNumber α α (2 * m) with hNdef
  have hNm : (m : ℝ) ≤ N := by linarith
  have hN : 0 < N := by linarith
  have hNa : 0 < N ^ a := by positivity
  have hNa' : N ^ a * N ^ (-a) = 1 := by rw [← Real.rpow_add hN]; simp
  have hsc : N ^ a * (2 * (m : ℝ)) ^ (-α - 3 / 2) ≤ E / m := by
    have h1 : N ^ a ≤ E * (2 * (m : ℝ)) ^ a :=
      rpow_scale a (by norm_num) (by positivity) (by linarith) hN2
    have h2 : (2 * (m : ℝ)) ^ a * (2 * (m : ℝ)) ^ (-α - 3 / 2) = (2 * (m : ℝ))⁻¹ := by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_neg_one]; congr 1; rw [ha]; ring
    calc _ ≤ E * (2 * (m : ℝ)) ^ a * (2 * (m : ℝ)) ^ (-α - 3 / 2) := by gcongr
      _ = E * (2 * (m : ℝ))⁻¹ := by rw [mul_assoc, h2]
      _ ≤ E * (m : ℝ)⁻¹ := by gcongr; linarith
      _ = _ := by ring
  have hdiff : ∀ t : ℝ, 1 ≤ t → t ≤ Real.pi / 2 →
      N ^ a * |uJ α α (2 * m) t - gB α N t| ≤ 2 * Cl * E / m := by
    intro t h1 h2
    have h3 := hlw t (by
      rw [div_le_iff₀ (by positivity)]; nlinarith) (by linarith)
    calc _ ≤ N ^ a * (Cl * t * (2 * (m : ℝ)) ^ (-α - 3 / 2)) := by gcongr
      _ = Cl * t * (N ^ a * (2 * (m : ℝ)) ^ (-α - 3 / 2)) := by ring
      _ ≤ Cl * 2 * (E / m) := by gcongr; linarith
      _ = _ := by ring
  have hu : ∀ t : ℝ, 1 ≤ t → t ≤ Real.pi / 2 → |uJ α α (2 * m) t| ≤ N ^ (-a) * B0 := by
    intro t h1 h2
    have h3 := hdiff t h1 h2
    have h4 := hg N t hN (by linarith) (by nlinarith)
    have h5 : (-α - 1 / 2 : ℝ) = -a := by rw [ha]; ring
    rw [h5] at h4
    have h6 : 2 * Cl * E / m ≤ 2 * Cl * E := div_le_self (by positivity) hm1
    have h7 : |uJ α α (2 * m) t - gB α N t| ≤ N ^ (-a) * (2 * Cl * E) := by
      calc _ = N ^ (-a) * (N ^ a * |uJ α α (2 * m) t - gB α N t|) := by
            rw [← mul_assoc, mul_comm (N ^ (-a)), hNa', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (h3.trans h6) (by positivity)
    calc _ = |(uJ α α (2 * m) t - gB α N t) + gB α N t| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ N ^ (-a) * (2 * Cl * E) + Cg * N ^ (-a) := add_le_add h7 h4
      _ = _ := by rw [hB0]; ring
  have hZ := ZZ_sub_le (a := θ) (b := Real.pi / 2) (N := N) (D := K * (N ^ (-a) * B0)) hN
    (w := uJ α α (2 * m)) (p := pJ α α (2 * m))
    (d := fun t => -(N ^ 2 + qJ α α t) * uJ α α (2 * m) t)
    (fun t ht => hasDerivAt_uJ α α (2 * m) (by linarith [ht.1]) (by linarith [ht.2]))
    (fun t ht => hasDerivAt_pJ α α (2 * m) (by linarith [ht.1]) (by linarith [ht.2]))
    (fun t ht => by
      have t1 : 1 ≤ t := by linarith [ht.1]
      have e : -(N ^ 2 + qJ α α t) * uJ α α (2 * m) t + N ^ 2 * uJ α α (2 * m) t =
        -(qJ α α t * uJ α α (2 * m) t) := by ring
      rw [e, abs_neg, abs_mul]
      have q1 := (hq t (by linarith) (by linarith [ht.2])).1
      have q2 : K / t ^ 2 ≤ K := div_le_self hK.le (by nlinarith)
      exact mul_le_mul (q1.trans q2) (hu t t1 ht.2) (abs_nonneg _) hK.le)
    (Real.pi / 2) ⟨hθ2, le_rfl⟩
  have hZmid : ZZ N (uJ α α (2 * m)) (pJ α α (2 * m)) (Real.pi / 2) =
      (uJ α α (2 * m) (Real.pi / 2) : ℂ) *
        Complex.exp (Complex.I * (N : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) := by
    unfold ZZ
    rw [hpmid]; simp
  set T : ℂ := Complex.exp (-(Complex.I * (N : ℂ) * (θ : ℂ))) with hT
  have hTn : ‖T‖ = 1 := by
    have : -(Complex.I * (N : ℂ) * (θ : ℂ)) = Complex.I * ((-N : ℝ) : ℂ) * (θ : ℂ) := by push_cast; ring
    rw [hT, this, norm_expI]
  have hure : uJ α α (2 * m) θ = (ZZ N (uJ α α (2 * m)) (pJ α α (2 * m)) θ * T).re :=
    ZZ_re N _ _ θ
  set Zm := ZZ N (uJ α α (2 * m)) (pJ α α (2 * m)) (Real.pi / 2) with hZm
  set Zθ := ZZ N (uJ α α (2 * m)) (pJ α α (2 * m)) θ with hZθ
  -- three comparisons
  have t3 : |N ^ a * uJ α α (2 * m) θ - N ^ a * (Zm * T).re| ≤ K * B0 / m := by
    rw [← mul_sub, abs_mul, abs_of_pos hNa, hure, ← Complex.sub_re, ← sub_mul]
    have h1 : |((Zθ - Zm) * T).re| ≤ K * (N ^ (-a) * B0) / N * (Real.pi / 2 - θ) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, hTn, mul_one, norm_sub_rev]
      exact hZ
    have h2 : Real.pi / 2 - θ ≤ 1 := by linarith
    calc _ ≤ N ^ a * (K * (N ^ (-a) * B0) / N * (Real.pi / 2 - θ)) := by gcongr
      _ ≤ N ^ a * (K * (N ^ (-a) * B0) / N * 1) := by gcongr
      _ = (N ^ a * N ^ (-a)) * (K * B0 / N) := by ring
      _ = K * B0 / N := by rw [hNa', one_mul]
      _ ≤ _ := by gcongr
  have t2 : |N ^ a * uJ α α (2 * m) θ - N ^ a * gB α N θ| ≤ 2 * Cl * E / m := by
    rw [← mul_sub, abs_mul, abs_of_pos hNa]
    exact hdiff θ hθ1 hθ2
  set κ : ℝ := (2 : ℝ) ^ (-(1 / 2) : ℝ) with hκ
  have hκ1 : κ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hκ0 : 0 < κ := by positivity
  have t1 : |N ^ a * gB α N θ - ((κ : ℂ) * L * T).re| ≤ C1 / m := by
    rw [gB_eq_JT α hN (by linarith)]
    have h5 : (-α - 1 / 2 : ℝ) = -a := by rw [ha]; ring
    rw [h5, ← hκ]
    have h6 := (hJ (N * θ) (by nlinarith)).2
    have h7 : Complex.exp (-(Complex.I * ((N * θ : ℝ) : ℂ))) = T := by
      rw [hT]; congr 1; push_cast; ring
    rw [h7] at h6
    have h8 : ((κ : ℂ) * L * T).re = κ * (L * T).re := by
      rw [mul_assoc, Complex.re_ofReal_mul]
    have h9 : N ^ a * (N ^ (-a) * κ * JT α (N * θ)) - ((κ : ℂ) * L * T).re =
        κ * (JT α (N * θ) - (L * T).re) := by
      rw [h8]; linear_combination κ * JT α (N * θ) * hNa'
    rw [h9, abs_mul, abs_of_pos hκ0]
    calc _ ≤ 1 * (C1 / (N * θ)) := by gcongr
      _ = C1 / (N * θ) := one_mul _
      _ ≤ C1 / m := by gcongr; nlinarith
  have e : ((κ : ℂ) * L - (Vm α m : ℂ) *
        Complex.exp (Complex.I * (N : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))) * T =
      (κ : ℂ) * L * T - ((N ^ a : ℝ) : ℂ) * (Zm * T) := by
    rw [hZmid, hVdef]; push_cast; ring
  rw [e, Complex.sub_re, Complex.re_ofReal_mul]
  have fin : ((κ : ℂ) * L * T).re - N ^ a * (Zm * T).re =
      -(N ^ a * gB α N θ - ((κ : ℂ) * L * T).re) -
      (N ^ a * uJ α α (2 * m) θ - N ^ a * gB α N θ) +
      (N ^ a * uJ α α (2 * m) θ - N ^ a * (Zm * T).re) := by ring
  rw [fin]
  calc _ ≤ C1 / m + 2 * Cl * E / m + K * B0 / m := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ t2)) t3)
        rw [abs_neg]; exact t1
    _ = _ := by ring

lemma L_value (α : ℝ) (L : ℂ)
    (hL : ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, c ≤ z → |JT α z| ≤ C ∧
      |JT α z - (L * Complex.exp (-(Complex.I * (z : ℂ)))).re| ≤ C / z) :
    (((2 : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * L =
      ((1 / √Real.pi : ℝ) : ℂ) * Complex.exp (((α + 1 / 2) * (Real.pi / 2) : ℝ) * Complex.I) := by
  obtain ⟨C, m₀, hC, hm₀, h⟩ := phase_bound α L hL
  set κ : ℝ := (2 : ℝ) ^ (-(1 / 2) : ℝ) with hκ
  have hexp : ∀ m : ℕ, (Vm α m : ℂ) *
        Complex.exp (Complex.I * (waveNumber α α (2 * m) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) =
      (((-1) ^ m * Vm α m : ℝ) : ℂ) * Complex.exp (((α + 1 / 2) * (Real.pi / 2) : ℝ) * Complex.I) := by
    intro m
    have e1 : Complex.I * (waveNumber α α (2 * m) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
        (m : ℂ) * ((Real.pi : ℂ) * Complex.I) + ((α + 1 / 2) * (Real.pi / 2) : ℝ) * Complex.I := by
      unfold waveNumber; push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    push_cast; ring
  set e0 : ℂ := Complex.exp (((α + 1 / 2) * (Real.pi / 2) : ℝ) * Complex.I) with he0
  have h1 : Filter.Tendsto (fun m : ℕ => (κ : ℂ) * L - (((-1) ^ m * Vm α m : ℝ) : ℂ) * e0)
      Filter.atTop (nhds ((κ : ℂ) * L - ((1 / √Real.pi : ℝ) : ℂ) * e0)) := by
    have := (Complex.continuous_ofReal.tendsto _).comp (Vm_tendsto α)
    exact (this.mul_const e0).const_sub _
  have h2 : Filter.Tendsto (fun m : ℕ => (κ : ℂ) * L - (((-1) ^ m * Vm α m : ℝ) : ℂ) * e0)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨n₁, hn₁, hNf⟩ := N_facts α α
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (2 * Real.pi / (Real.pi / 2 - 1))
    have hπ : 0 < Real.pi / 2 - 1 := by linarith [Real.pi_gt_three]
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨max (max n₁ n₂) m₀, fun m hm => ?_⟩)
      (tendsto_const_div_atTop_nhds_zero_nat C)
    have m1 : n₁ ≤ 2 * m := by simp only [max_le_iff] at hm; omega
    have m2 : n₂ ≤ m := by simp only [max_le_iff] at hm; omega
    have m3 : m₀ ≤ m := by simp only [max_le_iff] at hm; omega
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm₀.trans m3
    have hm2 : (n₂ : ℝ) ≤ m := by exact_mod_cast m2
    have hNm : (m : ℝ) ≤ waveNumber α α (2 * m) := by
      have := (hNf (2 * m) m1).1
      push_cast at this; linarith
    have hN : 0 < waveNumber α α (2 * m) := by linarith
    have h3 : 2 * Real.pi ≤ waveNumber α α (2 * m) * (Real.pi / 2 - 1) := by
      rw [← div_le_iff₀ hπ]; linarith
    obtain ⟨θ, t1, t2, t3⟩ := phase_choice ((κ : ℂ) * L - (((-1) ^ m * Vm α m : ℝ) : ℂ) * e0) hN h3
    have h4 := h m m3 θ t1 t2
    rw [hexp m, t3, abs_of_nonneg (norm_nonneg _)] at h4
    exact h4
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)

/-- Bessel asymptotics for every real order -/
theorem JT_cos (α : ℝ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, c ≤ z → |JT α z| ≤ C ∧
    |(2 : ℝ) ^ (-(1 / 2) : ℝ) * JT α z -
      1 / √Real.pi * Real.cos (z - (α + 1 / 2) * Real.pi / 2)| ≤ C / z := by
  obtain ⟨L, hL⟩ := JT_asymp α
  have hv := L_value α L hL
  obtain ⟨C, hC, h⟩ := hL c hc
  refine ⟨C, hC, fun z hz => ⟨(h z hz).1, ?_⟩⟩
  set κ : ℝ := (2 : ℝ) ^ (-(1 / 2) : ℝ) with hκ
  have hκ1 : κ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hκ0 : 0 < κ := by positivity
  have hz0 : 0 < z := by linarith
  have e1 : κ * (L * Complex.exp (-(Complex.I * (z : ℂ)))).re =
      1 / √Real.pi * Real.cos (z - (α + 1 / 2) * Real.pi / 2) := by
    rw [← Complex.re_ofReal_mul, ← mul_assoc, hv, mul_assoc, ← Complex.exp_add,
      Complex.re_ofReal_mul]
    congr 1
    have e2 : (((α + 1 / 2) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I + -(Complex.I * (z : ℂ)) =
        ((-(z - (α + 1 / 2) * Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e2, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [← e1, ← mul_sub, abs_mul, abs_of_pos hκ0]
  have := (h z hz).2
  calc _ ≤ 1 * (C / z) := by gcongr
    _ = _ := one_mul _

end Sz

namespace Sz
open Finset OMA.S_mo_358951 MO116682Proof

lemma ratio_near (a A : ℝ) : ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
    0 < (n : ℝ) + A ∧ |((n : ℝ) / (n + A)) ^ a - 1| ≤ C / n := by
  obtain ⟨C1, hC1, h1⟩ := pow_near_one a
  obtain ⟨C2, hC2, h2⟩ := pow_near_one (-a)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 * |A| + 1)
  refine ⟨(C1 + C2) * |A| + 1, max 1 n₁, by positivity, le_max_left _ _, fun n hn => ?_⟩
  have hn1 : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hA0 := abs_nonneg A
  have hn0 : (0 : ℝ) < n := by linarith
  have hpos : 0 < (n : ℝ) + A := by linarith [neg_abs_le A]
  refine ⟨hpos, ?_⟩
  rcases le_total 0 A with hA | hA
  · have hAe : |A| = A := abs_of_nonneg hA
    have y1 : 1 / 2 ≤ (n : ℝ) / (n + A) := by rw [le_div_iff₀ hpos]; linarith
    have y2 : (n : ℝ) / (n + A) ≤ 1 := by rw [div_le_one hpos]; linarith
    refine (h1 _ y1 y2).trans ?_
    have e : 1 - (n : ℝ) / (n + A) = A / (n + A) := by field_simp; ring
    have e2 : A / ((n : ℝ) + A) ≤ A / n := div_le_div_of_nonneg_left hA hn0 (by linarith)
    calc _ ≤ C1 * (A / n) := by rw [e]; gcongr
      _ = C1 * A / n := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hn0.le
        rw [hAe]; nlinarith
  · have hAe : |A| = -A := abs_of_nonpos hA
    have y1 : 1 / 2 ≤ ((n : ℝ) + A) / n := by rw [le_div_iff₀ hn0]; linarith
    have y2 : ((n : ℝ) + A) / n ≤ 1 := by rw [div_le_one hn0]; linarith
    have e0 : ((n : ℝ) / (n + A)) ^ a = (((n : ℝ) + A) / n) ^ (-a) := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    rw [e0]
    refine (h2 _ y1 y2).trans ?_
    have e : 1 - ((n : ℝ) + A) / n = -A / n := by field_simp; ring
    calc _ = C2 * -A / n := by rw [e]; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hn0.le
        rw [hAe]; nlinarith

lemma lam_near (α β : ℝ) : ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
    |RG α n * ((n : ℝ) / waveNumber α β n) ^ (α + 1 / 2) - 1| ≤ C / n := by
  obtain ⟨C1, n₁, hC1, hn₁, h1⟩ := RGb_all α
  obtain ⟨C2, n₂, hC2, hn₂, h2⟩ := ratio_near (α + 1 / 2) ((α + β + 1) / 2)
  refine ⟨C1 * (1 + C2) + C2, max n₁ n₂, by positivity, le_max_of_le_left hn₁, fun n hn => ?_⟩
  have g1 := h1 n ((le_max_left _ _).trans hn)
  have g2 := (h2 n ((le_max_right _ _).trans hn)).2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn₁.trans ((le_max_left _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by linarith
  unfold waveNumber
  set q := ((n : ℝ) / (n + (α + β + 1) / 2)) ^ (α + 1 / 2)
  have g3 : |q| ≤ 1 + C2 := by
    have : C2 / (n : ℝ) ≤ C2 := div_le_self hC2.le hn1
    calc |q| = |(q - 1) + 1| := by rw [sub_add_cancel]
      _ ≤ |q - 1| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_one]; linarith
  have e : RG α n * q - 1 = (RG α n - 1) * q + (q - 1) := by ring
  rw [e]
  calc _ ≤ |RG α n - 1| * |q| + |q - 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
    _ ≤ C1 / n * (1 + C2) + C2 / n := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
lemma laplace_left (α β : ℝ) {c : ℝ} (hc : 0 < c) : ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 1 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n → ∀ θ : ℝ, c / n ≤ θ → θ ≤ Real.pi / 2 →
      |laplaceError α β n θ| ≤
        C * (n : ℝ) ^ (-(1 / 2 : ℝ)) * laplaceAmplitude α β θ / ((n : ℝ) * Real.sin θ) := by
  obtain ⟨n₁, hn₁, hNf⟩ := N_facts α β
  obtain ⟨Cl, n₂, hCl, hn₂, hlw⟩ := large_window α β hc one_pos
  obtain ⟨n₃, hn₃, hr⟩ := rG_bound α
  obtain ⟨Cm, n₄, hCm, hn₄, hlam⟩ := lam_near α β
  obtain ⟨CJ, hCJ, hJ⟩ := JT_cos α (by positivity : 0 < c / 2)
  set P : ℝ := Real.pi ^ (-(1 / 2) : ℝ) with hP
  have hπ0 := Real.pi_pos
  have hPp : 0 < P := by positivity
  have hP2 : 1 / √Real.pi = P := by
    rw [hP, Real.rpow_neg hπ0.le, ← Real.sqrt_eq_rpow, one_div]
  have hP1 : P ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  refine ⟨(4 * Cl + 2 * (1 + Cm) * CJ + Cm) / P, max (max n₁ n₂) (max n₃ n₄), by positivity,
    le_max_of_le_left (le_max_of_le_left hn₁), ?_⟩
  intro n hn θ h1 h2
  have m1 : n₁ ≤ n := by simp only [max_le_iff] at hn; omega
  have m2 : n₂ ≤ n := by simp only [max_le_iff] at hn; omega
  have m3 : n₃ ≤ n := by simp only [max_le_iff] at hn; omega
  have m4 : n₄ ≤ n := by simp only [max_le_iff] at hn; omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn₁.trans m1
  have hn0 : (0 : ℝ) < n := by linarith
  have hpi1 := Real.pi_gt_three
  have hpi2 := Real.pi_le_four
  obtain ⟨hN1, hN2⟩ := hNf n m1
  obtain ⟨hpos, hr0, hr1⟩ := hr n m3
  have hu := hlw n m2 θ h1 (by linarith)
  have hlam := hlam n m4
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) h1
  have hθπ : θ < Real.pi := by linarith
  have hs := half_sin_pos hθ0 hθπ
  have hcs := half_cos_pos hθ0 hθπ
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hsθ1 : Real.sin θ ≤ θ := (Real.sin_lt hθ0).le
  have hsθ2 : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [this, Real.cos_two_mul, Real.cos_sq']
    ring
  set N := waveNumber α β n with hNdef
  have hN : 0 < N := by linarith
  have hcθ : c ≤ θ * n := by rwa [div_le_iff₀ hn0] at h1
  have hNθ : c / 2 ≤ N * θ := by nlinarith
  have hJz := (hJ (N * θ) hNθ).2
  rw [hP2] at hJz
  set cs := Real.cos (N * θ - (α + 1 / 2) * Real.pi / 2) with hcs'
  have hcs1 : |cs| ≤ 1 := Real.abs_cos_le_one _
  set κ : ℝ := (2 : ℝ) ^ (-(1 / 2) : ℝ) with hκ
  set lam := RG α n * ((n : ℝ) / N) ^ (α + 1 / 2) with hlamdef
  set h : ℝ := (n : ℝ) ^ (-(1 / 2) : ℝ) with hh
  have hhp : 0 < h := by positivity
  set X : ℝ := Real.sin (θ / 2) ^ (α + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2) with hX
  have hXp : 0 < X := by positivity
  have hamp : laplaceAmplitude α β θ = P / X := by
    unfold laplaceAmplitude
    have e1 : (-α - 1 / 2 : ℝ) = -(α + 1 / 2) := by ring
    have e2 : (-β - 1 / 2 : ℝ) = -(β + 1 / 2) := by ring
    rw [e1, e2, Real.rpow_neg hs.le, Real.rpow_neg hcs.le, hX]
    field_simp
    exact hP.symm
  -- main term
  have hg : rG α n * gB α N θ = h * lam * (κ * JT α (N * θ)) := by
    rw [gB_eq_JT α hN hθ0]
    have e1 : (-α - 1 / 2 : ℝ) = -(α + 1 / 2) := by ring
    have e2 : rG α n = RG α n * (n : ℝ) ^ α := by unfold RG; field_simp
    have e3 : (n : ℝ) ^ (α + 1 / 2) * h = (n : ℝ) ^ α := by
      rw [hh, ← Real.rpow_add hn0]; congr 1; ring
    rw [e1, e2, hlamdef, Real.div_rpow hn0.le hN.le, Real.rpow_neg hN.le, ← e3]
    ring
  have b1 : |rG α n * (uJ α β n θ - gB α N θ)| ≤ h * (4 * Cl / n) := by
    rw [abs_mul, abs_of_pos hr0]
    have e2 : (n : ℝ) ^ α * (n : ℝ) ^ (-α - 3 / 2) = h / n := by
      rw [hh, ← Real.rpow_add hn0, ← Real.rpow_sub_one hn0.ne']; congr 1; ring
    calc _ ≤ 2 * (n : ℝ) ^ α * (Cl * θ * (n : ℝ) ^ (-α - 3 / 2)) := by gcongr
      _ = 2 * Cl * θ * ((n : ℝ) ^ α * (n : ℝ) ^ (-α - 3 / 2)) := by ring
      _ = 2 * Cl * θ * (h / n) := by rw [e2]
      _ ≤ 2 * Cl * 2 * (h / n) := by gcongr; linarith
      _ = _ := by ring
  have hlam1 : |lam| ≤ 1 + Cm := by
    have : Cm / (n : ℝ) ≤ Cm := div_le_self hCm.le hn1
    calc |lam| = |(lam - 1) + 1| := by rw [sub_add_cancel]
      _ ≤ |lam - 1| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_one]; linarith
  have b2 : |rG α n * gB α N θ - h * P * cs| ≤ h * ((1 + Cm) * (CJ / (N * θ)) + Cm / n) := by
    have e : rG α n * gB α N θ - h * P * cs =
        h * (lam * (κ * JT α (N * θ) - P * cs) + (lam - 1) * (P * cs)) := by rw [hg]; ring
    rw [e, abs_mul, abs_of_pos hhp]
    apply mul_le_mul_of_nonneg_left _ hhp.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul lam, abs_mul (lam - 1)]
    have hPc : |P * cs| ≤ 1 := by
      rw [abs_mul, abs_of_pos hPp]
      calc P * |cs| ≤ 1 * 1 := by gcongr
        _ = 1 := by norm_num
    calc _ ≤ (1 + Cm) * (CJ / (N * θ)) + Cm / n * 1 := by gcongr
      _ = _ := by ring
  have herr : laplaceError α β n θ = (rG α n * uJ α β n θ - h * P * cs) / X := by
    unfold laplaceError
    rw [hamp, hcos, jacobi_eq_powSer α β hpos]
    unfold uJ
    rw [← hX, ← hNdef, ← hcs', ← hh]
    unfold rG
    field_simp
  have b3 : |rG α n * uJ α β n θ - h * P * cs| ≤
      h * ((4 * Cl + 2 * (1 + Cm) * CJ + Cm) / (n * Real.sin θ)) := by
    have e : rG α n * uJ α β n θ - h * P * cs =
      rG α n * (uJ α β n θ - gB α N θ) + (rG α n * gB α N θ - h * P * cs) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hhp.le
    have i1 : 1 / (n : ℝ) ≤ 1 / (n * Real.sin θ) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have i2 : 1 / (N * θ) ≤ 2 * (1 / (n * Real.sin θ)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul hN1 hsθ1 hsθ.le hN.le]
    calc _ = 4 * Cl * (1 / n) + ((1 + Cm) * CJ * (1 / (N * θ)) + Cm * (1 / n)) := by ring
      _ ≤ 4 * Cl * (1 / (n * Real.sin θ)) + ((1 + Cm) * CJ * (2 * (1 / (n * Real.sin θ))) +
          Cm * (1 / (n * Real.sin θ))) := by gcongr
      _ = _ := by ring
  rw [herr, abs_div, abs_of_pos hXp, hamp, div_le_iff₀ hXp]
  refine b3.trans (le_of_eq ?_)
  field_simp

lemma laplace_reflect (α β : ℝ) (n : ℕ) (φ : ℝ) :
    laplaceError α β n (Real.pi - φ) = (-1) ^ n * laplaceError β α n φ ∧
      laplaceAmplitude α β (Real.pi - φ) = laplaceAmplitude β α φ := by
  have e1 : Real.sin ((Real.pi - φ) / 2) = Real.cos (φ / 2) := by
    rw [← Real.sin_pi_div_two_sub]; congr 1; ring
  have e2 : Real.cos ((Real.pi - φ) / 2) = Real.sin (φ / 2) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; ring
  have h2 : laplaceAmplitude α β (Real.pi - φ) = laplaceAmplitude β α φ := by
    unfold laplaceAmplitude
    rw [e1, e2]; ring
  refine ⟨?_, h2⟩
  unfold laplaceError
  rw [h2, Real.cos_pi_sub, jacobi_neg]
  have e3 : waveNumber α β n * (Real.pi - φ) - (α + 1 / 2) * Real.pi / 2 =
      (n : ℝ) * Real.pi - (waveNumber β α n * φ - (β + 1 / 2) * Real.pi / 2) := by
    unfold waveNumber; ring
  rw [e3, Real.cos_nat_mul_pi_sub]
  ring

theorem laplace_all (α β c : ℝ) (hc : 0 < c) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ θ : ℝ,
        c / (n : ℝ) ≤ θ → θ ≤ Real.pi - c / (n : ℝ) →
        |laplaceError α β n θ| ≤
          C * (n : ℝ) ^ (-(1 / 2 : ℝ)) * laplaceAmplitude α β θ /
            ((n : ℝ) * Real.sin θ) := by
  obtain ⟨C1, n₁, hC1, hn₁, h1⟩ := laplace_left α β hc
  obtain ⟨C2, n₂, hC2, hn₂, h2⟩ := laplace_left β α hc
  refine ⟨C1 + C2, max n₁ n₂, by positivity, lt_max_of_lt_left hn₁, fun n hn θ t1 t2 => ?_⟩
  have m1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have m2 : n₂ ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn₁).trans_le m1
  have hcn : 0 < c / n := by positivity
  have hθ0 : 0 < θ := by linarith
  have hθπ : θ < Real.pi := by linarith
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hs := half_sin_pos hθ0 hθπ
  have hcs := half_cos_pos hθ0 hθπ
  have hamp : 0 < laplaceAmplitude α β θ := by
    unfold laplaceAmplitude
    have := Real.pi_pos
    positivity
  have mono : ∀ C : ℝ, C ≤ C1 + C2 →
      C * (n : ℝ) ^ (-(1 / 2 : ℝ)) * laplaceAmplitude α β θ / ((n : ℝ) * Real.sin θ) ≤
      (C1 + C2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * laplaceAmplitude α β θ / ((n : ℝ) * Real.sin θ) := by
    intro C hC
    gcongr
  rcases le_total θ (Real.pi / 2) with h | h
  · exact (h1 n m1 θ t1 h).trans (mono C1 (by linarith))
  · refine le_trans ?_ (mono C2 (by linarith))
    have h3 := h2 n m2 (Real.pi - θ) (by linarith) (by linarith)
    obtain ⟨r1, r2⟩ := laplace_reflect α β n (Real.pi - θ)
    rw [sub_sub_cancel] at r1 r2
    rw [r1, r2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rwa [Real.sin_pi_sub] at h3

end Sz

theorem OMA.solution : type_of% @OMA.S_mo_358951.main := by
  intro α β _ _
  exact ⟨fun c ε hc hε => Sz.hilb_all α β c ε hc hε, fun c hc => Sz.laplace_all α β c hc⟩
