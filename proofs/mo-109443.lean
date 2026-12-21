import OMAStatements.S_mo_109443
import Mathlib
-- Credit: @pankajarm
/-
mo-109443: full proof.
Conjuncts 1,2: ratio tests. Conjunct 3, q>1: moment expansion of the Fourier integral
(sphere moments via the Gaussian Fourier transform). q=1: same expansion for |x| < Re z,
binomial series + Legendre duplication = Poisson kernel, identity theorem in z.
q<1: Gaussian subordination exp(-w rho^q) = (1/pi) int psi(u)/(u+rho^2) du, the latter being a
Stieltjes/Cauchy identity proved by a rectangle contour in log coordinates
(Complex.integral_boundary_rect_eq_zero_of_differentiableOn); then Fubini, Gaussian Fourier
transform, termwise Gamma integrals, identity theorem in z.
Conjuncts 4,5: Fubini + dominated convergence.
-/
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace SchwartzMap FourierTransform Interval

lemma x3_gamma_shift (x s : ℝ) (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.Gamma (x + s) ≤ Real.Gamma x * x ^ s := by
  rcases hs0.eq_or_lt with h | h
  · subst h; simp
  rcases hs1.eq_or_lt with h' | h'
  · subst h'; rw [Real.Gamma_add_one hx.ne', Real.rpow_one]; ring_nf; rfl
  have key := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := x) (t := x + 1)
    (a := 1 - s) (b := s) hx (by linarith) (by linarith) h (by ring)
  have e : (1 - s) * x + s * (x + 1) = x + s := by ring
  rw [e, Real.Gamma_add_one hx.ne', Real.mul_rpow hx.le (Real.Gamma_pos_of_pos hx).le] at key
  have hG := Real.Gamma_pos_of_pos hx
  calc Real.Gamma (x + s) ≤ _ := key
    _ = Real.Gamma x ^ ((1 - s) + s) * x ^ s := by
        rw [Real.rpow_add hG]; ring
    _ = _ := by simp

lemma x3_gamma_shift2 (x s : ℝ) (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 2) :
    Real.Gamma (x + s) ≤ Real.Gamma x * (x + 1) ^ s := by
  rcases le_or_gt s 1 with h | h
  · calc Real.Gamma (x + s) ≤ Real.Gamma x * x ^ s := x3_gamma_shift x s hx hs0 h
      _ ≤ _ := by
        have := Real.Gamma_pos_of_pos hx
        gcongr
        linarith
  · have h1 := x3_gamma_shift (x + 1) (s - 1) (by linarith) (by linarith) (by linarith)
    have e : x + 1 + (s - 1) = x + s := by ring
    rw [e, Real.Gamma_add_one hx.ne'] at h1
    have hG := Real.Gamma_pos_of_pos hx
    calc Real.Gamma (x + s) ≤ x * Real.Gamma x * (x + 1) ^ (s - 1) := h1
      _ ≤ (x + 1) * Real.Gamma x * (x + 1) ^ (s - 1) := by gcongr; linarith
      _ = Real.Gamma x * ((x + 1) ^ (1:ℝ) * (x + 1) ^ (s - 1)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add (by linarith)]; ring_nf

lemma x3_summable_ratio {f : ℕ → ℂ} {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ k, ‖f (k+1)‖ ≤ g k * ‖f k‖) : Summable f := by
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  filter_upwards [hg.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with k hk
  calc ‖f (k+1)‖ ≤ g k * ‖f k‖ := h k
    _ ≤ 1/2 * ‖f k‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)

lemma x3_summable_ratio_real {f : ℕ → ℝ} {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ k, ‖f (k+1)‖ ≤ g k * ‖f k‖) : Summable f := by
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  filter_upwards [hg.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with k hk
  calc ‖f (k+1)‖ ≤ g k * ‖f k‖ := h k
    _ ≤ 1/2 * ‖f k‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)

/-- (k+1)^(e) → 0 for e < 0 -/
lemma x3_tend_pow (e C : ℝ) (he : e < 0) :
    Tendsto (fun k : ℕ => C * ((k:ℝ) + 1) ^ e) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => ((k:ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_neg_atTop (y := -e) (by linarith)).comp h1
  simpa using h2.const_mul C

namespace OMA.S_mo_109443

lemma x3_above_summable (n : ℕ) (hn : 0 < n) (q : ℝ) (hq : 1 < q) (z : ℂ) (hz : 0 < z.re)
    (r : ℝ) : Summable (fun k => radialTermAbove n q z r k) := by
  set w := ‖z‖ with hwdef
  have hw : 0 < w := norm_pos_iff.2 (fun h => by simp [h] at hz)
  have hq0 : 0 < q := by linarith
  set s : ℝ := 2 / q with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hs2 : s ≤ 2 := by rw [hsdef, div_le_iff₀ hq0]; linarith
  have hs2' : s < 2 := by rw [hsdef, div_lt_iff₀ hq0]; linarith
  set c : ℝ := 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) with hc
  set A : ℕ → ℝ := fun k => ((n:ℝ) + 2*k)/q with hA
  have hApos : ∀ k, 0 < A k := fun k => by
    simp only [hA]; have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hB : ∀ k : ℕ, 0 < (n:ℝ)/2 + k := fun k => by positivity
  set N : ℕ → ℝ := fun k => |c| * (r^2/4)^k * Real.Gamma (A k) /
      ((k.factorial:ℝ) * Real.Gamma ((n:ℝ)/2 + k)) * w ^ (-(A k)) with hN
  have hnorm : ∀ k, ‖radialTermAbove n q z r k‖ = N k := by
    intro k
    simp only [radialTermAbove, hN]
    rw [norm_mul, Complex.norm_real,
      show -(((((n:ℝ) + 2 * (k:ℝ)) / q : ℝ)) : ℂ) = ((-(((n:ℝ) + 2 * (k:ℝ)) / q) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_cpow_real, Real.norm_eq_abs]
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.Gamma_pos_of_pos (hApos k)),
      abs_of_pos (Real.Gamma_pos_of_pos (hB k)), Nat.abs_cast]
    rw [show |-r ^ 2 / 4| = r ^ 2 / 4 by
      rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg r)]; norm_num]
  have hNnn : ∀ k, 0 ≤ N k := fun k => by
    simp only [hN]
    have := Real.Gamma_pos_of_pos (hApos k)
    have := Real.Gamma_pos_of_pos (hB k)
    positivity
  set C : ℝ := (r^2/4) * w ^ (-s) * ((n:ℝ) + 2) ^ s * 2 with hC
  apply x3_summable_ratio (g := fun k => C * ((k:ℝ)+1)^(s-2)) (x3_tend_pow _ _ (by linarith))
  intro k
  rw [hnorm, hnorm]
  have hAk : A (k+1) = A k + s := by simp only [hA, hsdef]; push_cast; ring
  have hG1 := x3_gamma_shift2 (A k) s (hApos k) hs0 hs2
  have hGA := Real.Gamma_pos_of_pos (hApos k)
  have hGB := Real.Gamma_pos_of_pos (hB k)
  have hfac : ((k+1).factorial : ℝ) = ((k:ℝ)+1) * k.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hGB1 : Real.Gamma ((n:ℝ)/2 + ((k+1 : ℕ) : ℝ)) = ((n:ℝ)/2 + k) * Real.Gamma ((n:ℝ)/2 + k) := by
    rw [show (n:ℝ)/2 + ((k+1 : ℕ) : ℝ) = ((n:ℝ)/2 + k) + 1 by push_cast; ring,
      Real.Gamma_add_one (hB k).ne']
  have hw1 : w ^ (-(A (k+1))) = w ^ (-(A k)) * w ^ (-s) := by
    rw [hAk, neg_add, Real.rpow_add hw]
  -- exact identity
  have hid : N (k+1) = N k * ((r^2/4) * w ^ (-s) * (Real.Gamma (A k + s) / Real.Gamma (A k)) /
      (((k:ℝ)+1) * ((n:ℝ)/2 + k))) := by
    simp only [hN]
    rw [hw1, hfac, hGB1, hAk, pow_succ]
    have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
    have hkf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    field_simp
  rw [hid]
  rw [mul_comm (C * _)]
  apply mul_le_mul_of_nonneg_left _ (hNnn k)
  -- bound the ratio
  have hratio : Real.Gamma (A k + s) / Real.Gamma (A k) ≤ (A k + 1) ^ s := by
    rw [div_le_iff₀ hGA]; linarith [hG1]
  have hAk1 : A k + 1 ≤ ((n:ℝ)+2) * ((k:ℝ)+1) := by
    simp only [hA]
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have : ((n:ℝ) + 2 * k) / q ≤ (n:ℝ) + 2 * k := by
      rw [div_le_iff₀ hq0]; nlinarith
    nlinarith
  have hpow : (A k + 1) ^ s ≤ ((n:ℝ)+2) ^ s * ((k:ℝ)+1) ^ s := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by linarith [hApos k]) hAk1 hs0
  have hden : ((k:ℝ)+1) ^ (2:ℝ) / 2 ≤ ((k:ℝ)+1) * ((n:ℝ)/2 + k) := by
    rw [Real.rpow_two]
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hpre : 0 ≤ (r^2/4) * w ^ (-s) := by positivity
  calc (r^2/4) * w ^ (-s) * (Real.Gamma (A k + s) / Real.Gamma (A k)) /
        (((k:ℝ)+1) * ((n:ℝ)/2 + k))
      ≤ (r^2/4) * w ^ (-s) * (((n:ℝ)+2) ^ s * ((k:ℝ)+1) ^ s) / (((k:ℝ)+1) ^ (2:ℝ) / 2) := by
        apply div_le_div₀ (by positivity) _ (by positivity) hden
        exact mul_le_mul_of_nonneg_left (hratio.trans hpow) hpre
    _ = C * ((k:ℝ)+1)^(s-2) := by
        rw [hC, Real.rpow_sub hk1]
        field_simp

lemma x3_below_summable (n : ℕ) (hn : 0 < n) (q : ℝ) (hq0 : 0 < q) (hq : q < 1) (z : ℂ)
    (r : ℝ) (hr : 0 < r) : Summable (fun k : ℕ => radialTermBelow n q z r (k + 1)) := by
  set w := ‖z‖ with hwdef
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  set B : ℕ → ℝ := fun m => q * (m:ℝ) / 2 with hBdef
  have hB0 : ∀ m, 0 ≤ B m := fun m => by simp only [hBdef]; positivity
  set U : ℕ → ℝ := fun m => Real.Gamma (1 + B m) * Real.Gamma ((n:ℝ)/2 + B m) * 4 ^ (B m) /
      (Real.pi ^ ((n : ℝ) / 2 + 1) * (m.factorial : ℝ) * r ^ ((n : ℝ) + 2 * B m)) * w ^ m with hU
  have hG1 : ∀ m, 0 < Real.Gamma (1 + B m) := fun m => Real.Gamma_pos_of_pos (by linarith [hB0 m])
  have hG2 : ∀ m, 0 < Real.Gamma ((n:ℝ)/2 + B m) :=
    fun m => Real.Gamma_pos_of_pos (by linarith [hB0 m])
  have hUnn : ∀ m, 0 ≤ U m := fun m => by
    simp only [hU]; have := hG1 m; have := hG2 m; positivity
  have hle : ∀ m, ‖radialTermBelow n q z r m‖ ≤ U m := by
    intro m
    simp only [radialTermBelow, hU]
    rw [norm_mul, Complex.norm_real, norm_pow, norm_neg, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [neg_mul, neg_mul, neg_mul, neg_div, abs_neg, abs_div, abs_mul, abs_mul, abs_mul]
    have hG1' := hG1 m; have hG2' := hG2 m
    simp only [hBdef] at hG1' hG2'
    rw [abs_of_pos hG1', abs_of_pos hG2', abs_of_pos (by positivity : (0:ℝ) < 4 ^ (q * (m:ℝ) / 2)),
      abs_of_pos (by positivity : (0:ℝ) < Real.pi ^ ((n : ℝ) / 2 + 1) * (m.factorial : ℝ) *
        r ^ ((n : ℝ) + 2 * (q * (m:ℝ) / 2)))]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := Real.abs_sin_le_one (Real.pi * (q * (m:ℝ) / 2))
    calc |Real.sin (Real.pi * (q * ↑m / 2))| * Real.Gamma (1 + q * ↑m / 2) *
          Real.Gamma (↑n / 2 + q * ↑m / 2) * 4 ^ (q * ↑m / 2)
        ≤ 1 * Real.Gamma (1 + q * ↑m / 2) * Real.Gamma (↑n / 2 + q * ↑m / 2) * 4 ^ (q * ↑m / 2) := by
          gcongr
      _ = _ := by ring
  have hUs : Summable U := by
    set h : ℝ := q / 2 with hh
    have hh0 : 0 ≤ h := by positivity
    have hh1 : h ≤ 1 := by rw [hh]; linarith
    set C : ℝ := 4 ^ h * r ^ (-(2*h)) * w * ((n:ℝ)/2 + 1) ^ h with hC
    apply x3_summable_ratio_real (g := fun k => C * ((k:ℝ)+1)^(q-1)) (x3_tend_pow _ _ (by linarith))
    intro m
    rw [Real.norm_of_nonneg (hUnn _), Real.norm_of_nonneg (hUnn _)]
    have hBm : B (m+1) = B m + h := by simp only [hBdef, hh]; push_cast; ring
    have hga := x3_gamma_shift (1 + B m) h (by linarith [hB0 m]) hh0 hh1
    have hgb := x3_gamma_shift ((n:ℝ)/2 + B m) h (by linarith [hB0 m]) hh0 hh1
    have hfac : ((m+1).factorial : ℝ) = ((m:ℝ)+1) * m.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hm1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
    have hmf : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hid : U (m+1) = U m * ((Real.Gamma (1 + B m + h) / Real.Gamma (1 + B m)) *
        (Real.Gamma ((n:ℝ)/2 + B m + h) / Real.Gamma ((n:ℝ)/2 + B m)) * 4 ^ h * r ^ (-(2*h)) * w /
        ((m:ℝ)+1)) := by
      simp only [hU]
      rw [hBm, hfac, Real.rpow_add (by norm_num : (0:ℝ) < 4),
        show (n:ℝ) + 2 * (B m + h) = ((n:ℝ) + 2 * B m) + 2 * h by ring,
        Real.rpow_add hr, Real.rpow_neg hr.le, pow_succ, ← add_assoc, ← add_assoc]
      have := hG1 m; have := hG2 m
      have : 0 < r ^ (2*h) := by positivity
      have : 0 < r ^ ((n:ℝ) + 2 * B m) := by positivity
      have h2' : Real.Gamma (((n:ℝ) + B m * 2) / 2) ≠ 0 := by
        rw [show ((n:ℝ) + B m * 2)/2 = n/2 + B m by ring]; exact (hG2 m).ne'
      field_simp
    rw [hid, mul_comm (C * _)]
    apply mul_le_mul_of_nonneg_left _ (hUnn m)
    have hr1 : Real.Gamma (1 + B m + h) / Real.Gamma (1 + B m) ≤ ((m:ℝ)+1) ^ h := by
      rw [div_le_iff₀ (hG1 m)]
      refine hga.trans ?_
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (hG1 m).le
      apply Real.rpow_le_rpow (by linarith [hB0 m]) _ hh0
      simp only [hBdef]
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hr2 : Real.Gamma ((n:ℝ)/2 + B m + h) / Real.Gamma ((n:ℝ)/2 + B m) ≤
        ((n:ℝ)/2 + 1) ^ h * ((m:ℝ)+1) ^ h := by
      rw [div_le_iff₀ (hG2 m)]
      refine hgb.trans ?_
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (hG2 m).le
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      apply Real.rpow_le_rpow (by linarith [hB0 m]) _ hh0
      simp only [hBdef]
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hpre : 0 ≤ 4 ^ h * r ^ (-(2*h)) * w := by positivity
    calc (Real.Gamma (1 + B m + h) / Real.Gamma (1 + B m)) *
        (Real.Gamma ((n:ℝ)/2 + B m + h) / Real.Gamma ((n:ℝ)/2 + B m)) * 4 ^ h * r ^ (-(2*h)) * w /
        ((m:ℝ)+1)
        ≤ (((m:ℝ)+1) ^ h) * (((n:ℝ)/2 + 1) ^ h * ((m:ℝ)+1) ^ h) * 4 ^ h * r ^ (-(2*h)) * w /
          ((m:ℝ)+1) := by
          gcongr
      _ = C * ((m:ℝ)+1)^(q-1) := by
          rw [hC, Real.rpow_sub hm1, Real.rpow_one,
            show q = h + h by rw [hh]; ring, Real.rpow_add hm1]
          field_simp
  have hUs' : Summable (fun k : ℕ => U (k+1)) := (summable_nat_add_iff 1).2 hUs
  exact Summable.of_norm_bounded hUs' (fun k => hle (k+1))

end OMA.S_mo_109443


lemma x4_coeff_unique (a b : ℕ → ℂ) (ha : ∀ r : NNReal, Summable (fun m => ‖a m‖ * (r:ℝ) ^ m))
    (hb : ∀ r : NNReal, Summable (fun m => ‖b m‖ * (r:ℝ) ^ m))
    (h : ∀ c : ℂ, ∑' m, a m * c ^ m = ∑' m, b m * c ^ m) : a = b := by
  have key : ∀ (d : ℕ → ℂ), (∀ r : NNReal, Summable (fun m => ‖d m‖ * (r:ℝ) ^ m)) →
      HasFPowerSeriesOnBall (fun c : ℂ => ∑' m, d m * c ^ m)
        (FormalMultilinearSeries.ofScalars ℂ d) 0 ⊤ := by
    intro d hd
    refine ⟨?_, by simp, ?_⟩
    · rw [FormalMultilinearSeries.radius_eq_top_of_summable_norm]
      intro r
      simpa [FormalMultilinearSeries.ofScalars_norm] using hd r
    · intro y _
      simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      apply Summable.hasSum
      apply Summable.of_norm
      have := hd ‖y‖₊
      simpa [norm_mul, norm_pow] using this
  have h1 := (key a ha).hasFPowerSeriesAt
  have h2 := (key b hb).hasFPowerSeriesAt
  rw [show (fun c : ℂ => ∑' m, a m * c ^ m) = (fun c : ℂ => ∑' m, b m * c ^ m) from funext h] at h1
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (h1.eq_formalMultilinearSeries h2)

namespace OMA.S_mo_109443

/-- polar coordinates for a homogeneous function times a radial profile -/
lemma x4_polar {n : ℕ} (hn : 0 < n) (h : Space n → ℂ) (d : ℕ)
    (hh : ∀ ρ : ℝ, 0 < ρ → ∀ ω, h (ρ • ω) = (ρ ^ d : ℝ) * h ω) (f : ℝ → ℂ) :
    ∫ x : Space n, h x * f ‖x‖ =
      (∫ ω : Metric.sphere (0 : Space n) 1, h ω ∂(volume.toSphere)) *
        ∫ y in Ioi (0:ℝ), ((y ^ (d + (n - 1)) : ℝ) : ℂ) * f y := by
  have : Nontrivial (Space n) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  have hdim : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  calc ∫ x : Space n, h x * f ‖x‖
      = ∫ x : ({(0)}ᶜ : Set (Space n)), h (x : Space n) * f ‖(x : Space n)‖
          ∂(volume.comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x => h x * f ‖x‖),
          restrict_compl_singleton]
    _ = ∫ p, h (p.2.1 • p.1.1) * f p.2.1 ∂(volume.toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (Space n) - 1))) := by
        rw [← (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (Space n))).integral_comp
          (Homeomorph.measurableEmbedding _)]
        congr 1
        ext ⟨x, hx⟩
        have hx' : x ≠ 0 := hx
        simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx'), one_smul]
    _ = ∫ p : (Metric.sphere (0 : Space n) 1) × Ioi (0:ℝ),
          h p.1.1 * (((p.2.1 ^ d : ℝ) : ℂ) * f p.2.1) ∂(volume.toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (Space n) - 1))) := by
        congr 1; ext p
        rw [hh _ p.2.2]; ring
    _ = (∫ ω : Metric.sphere (0 : Space n) 1, h ω ∂(volume.toSphere)) *
          ∫ y : Ioi (0:ℝ), (((y.1 ^ d : ℝ) : ℂ) * f y.1) ∂(Measure.volumeIoiPow (n - 1)) := by
        rw [integral_prod_mul (fun ω : Metric.sphere (0 : Space n) 1 => h ω.1)
          (fun y : Ioi (0:ℝ) => (((y.1 ^ d : ℝ) : ℂ) * f y.1)), hdim]
    _ = _ := by
        congr 1
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul,
          integral_subtype_comap measurableSet_Ioi
            (fun a => Real.toNNReal (a ^ (n - 1)) • (((a ^ d : ℝ) : ℂ) * f a)),
          setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
        · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), pow_add]
          simp only [Complex.real_smul]; push_cast; ring
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal

end OMA.S_mo_109443


lemma x4_int_rpow_exp (a b : ℝ) (ha : -1 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ a * Real.exp (-b * t)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) ha one_pos hb
  refine this.congr_fun (fun t _ => by simp [Real.rpow_one]) measurableSet_Ioi

lemma x4_norm_term (s t : ℝ) (z : ℂ) :
    ‖((t ^ s : ℝ) : ℂ) * Complex.exp (-z * t)‖ = |t ^ s| * Real.exp (-z.re * t) := by
  rw [norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs]
  congr 2
  simp

lemma x4_gamma_cscale (s : ℝ) (hs : 0 < s) (z : ℂ) (hz : 0 < z.re) :
    ∫ t in Ioi (0:ℝ), ((t ^ (s - 1) : ℝ) : ℂ) * Complex.exp (-z * t) =
      (Real.Gamma s : ℂ) * z ^ (-(s : ℂ)) := by
  set U : Set ℂ := {w | 0 < w.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdiffL : DifferentiableOn ℂ
      (fun w : ℂ => ∫ t in Ioi (0:ℝ), ((t ^ (s - 1) : ℝ) : ℂ) * Complex.exp (-w * t)) U := by
    intro w0 hw0
    have hw0' : 0 < w0.re := hw0
    apply DifferentiableAt.differentiableWithinAt
    set d := w0.re / 2 with hd
    have hdpos : 0 < d := by positivity
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0:ℝ))) (x₀ := w0) (s := Metric.ball w0 d)
      (F := fun w t => ((t ^ (s - 1) : ℝ) : ℂ) * Complex.exp (-w * t))
      (F' := fun w t => ((t ^ (s - 1) : ℝ) : ℂ) * (-(t:ℂ) * Complex.exp (-w * t)))
      (bound := fun t => t ^ s * Real.exp (-d * t))
      (Metric.ball_mem_nhds _ hdpos)
      (Eventually.of_forall (fun w => (by fun_prop : Measurable fun t : ℝ =>
          ((t ^ (s - 1) : ℝ) : ℂ) * Complex.exp (-w * t)).aestronglyMeasurable))
      ?_ ?_ ?_ (x4_int_rpow_exp s d (by linarith) hdpos) ?_
    · exact key.2.differentiableAt
    · refine Integrable.mono' (x4_int_rpow_exp (s - 1) w0.re (by linarith) hw0') ?_ ?_
      · exact (by fun_prop : Measurable fun t : ℝ =>
          ((t ^ (s - 1) : ℝ) : ℂ) * Complex.exp (-w0 * t)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [x4_norm_term, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    · exact (by fun_prop : Measurable fun t : ℝ =>
          ((t ^ (s - 1) : ℝ) : ℂ) * (-(t:ℂ) * Complex.exp (-w0 * t))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro w hw
      have ht' : (0:ℝ) < t := ht
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hre : d < w.re := by
        have := Complex.abs_re_le_norm (w - w0)
        rw [Complex.sub_re] at this
        have := (abs_lt.1 (this.trans_lt hw)).1
        linarith
      rw [show ((t ^ (s - 1) : ℝ) : ℂ) * (-(t:ℂ) * Complex.exp (-w * t)) =
          -(((t ^ s : ℝ) : ℂ) * Complex.exp (-w * t)) by
        rw [show s = (s - 1) + 1 by ring, Real.rpow_add ht', Real.rpow_one]
        push_cast; ring_nf]
      rw [norm_neg, x4_norm_term, abs_of_pos (Real.rpow_pos_of_pos ht' _)]
      gcongr
    · filter_upwards with t
      intro w _
      have h1 : HasDerivAt (fun y : ℂ => -y * (t:ℂ)) (-(t:ℂ)) w := by
        simpa using ((hasDerivAt_id w).neg.mul_const (t:ℂ))
      exact (h1.cexp.const_mul ((t ^ (s - 1) : ℝ) : ℂ)).congr_deriv (by ring)
  have hdiffR : DifferentiableOn ℂ (fun w : ℂ => (Real.Gamma s : ℂ) * w ^ (-(s : ℂ))) U := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.const_mul
    exact (differentiableAt_id).cpow (differentiableAt_const _) (Or.inl hw)
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have heq := (hdiffL.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
    (hdiffR.analyticOnNhd hUo) hpre (show (1:ℂ) ∈ U by simp [hU]) ?_
  · exact heq hz
  -- real points
  have hreal : ∀ r : ℝ, 0 < r →
      ∫ t in Ioi (0:ℝ), ((t ^ (s - 1) : ℝ) : ℂ) * Complex.exp (-(r:ℂ) * t) =
        (Real.Gamma s : ℂ) * (r:ℂ) ^ (-(s : ℂ)) := by
    intro r hr
    have := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (s:ℂ)) (r := r) (by simpa using hs) hr
    rw [show (∫ t in Ioi (0:ℝ), ((t ^ (s - 1) : ℝ) : ℂ) * Complex.exp (-(r:ℂ) * t)) =
        ∫ t in Ioi (0:ℝ), (t:ℂ) ^ ((s:ℂ) - 1) * Complex.exp (-((r:ℂ) * t)) from
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => by
        rw [Complex.ofReal_cpow (le_of_lt ht)]; push_cast; ring_nf)]
    rw [this, Complex.Gamma_ofReal, mul_comm, one_div, Complex.inv_cpow _ _
      (by rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_ne_zero.symm),
      Complex.cpow_neg]
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [mem_compl_iff, mem_singleton_iff]
      exact_mod_cast (ne_of_gt hx)
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hreal x (lt_trans one_pos hx)

lemma x4_radial_int (a q : ℝ) (ha : 0 < a) (hq : 0 < q) (z : ℂ) (hz : 0 < z.re) :
    ∫ y in Ioi (0:ℝ), ((y ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-z * ((y ^ q : ℝ) : ℂ)) =
      ((Real.Gamma (a / q) / q : ℝ) : ℂ) * z ^ (-((a / q : ℝ) : ℂ)) := by
  have h := integral_comp_rpow_Ioi
    (fun u : ℝ => ((1 / q : ℝ) : ℂ) * (((u ^ (a / q - 1) : ℝ) : ℂ) * Complex.exp (-z * u)))
    hq.ne'
  rw [integral_const_mul, x4_gamma_cscale (a / q) (by positivity) z hz] at h
  rw [← show ((1 / q : ℝ) : ℂ) * ((Real.Gamma (a / q) : ℂ) * z ^ (-((a / q : ℝ) : ℂ))) =
      ((Real.Gamma (a / q) / q : ℝ) : ℂ) * z ^ (-((a / q : ℝ) : ℂ)) by push_cast; ring, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  have hy' : (0:ℝ) < y := hy
  simp only [Complex.real_smul, abs_of_pos hq]
  rw [← Real.rpow_mul hy'.le, show q * (a / q - 1) = a - q by field_simp]
  have : y ^ (a - 1) = y ^ (q - 1) * y ^ (a - q) := by
    rw [← Real.rpow_add hy']; ring_nf
  rw [this]
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp

namespace OMA.S_mo_109443

lemma x4_cexp_tsum (w : ℂ) : Complex.exp w = ∑' m : ℕ, w ^ m / (m.factorial : ℂ) := by
  rw [Complex.exp_eq_exp_ℂ, ← (NormedSpace.expSeries_div_hasSum_exp w).tsum_eq]

noncomputable def x4S (n m : ℕ) (x : Space n) : ℂ :=
  ∫ ω : Metric.sphere (0 : Space n) 1, ((⟪x, ω.1⟫_ℝ : ℝ) : ℂ) ^ m ∂(volume.toSphere)

lemma x4_moment {n : ℕ} (hn : 0 < n) (m : ℕ) (x : Space n) (g : ℝ → ℂ) :
    ∫ ξ : Space n, ((⟪x, ξ⟫_ℝ : ℝ) : ℂ) ^ m * g ‖ξ‖ =
      x4S n m x * ∫ y in Ioi (0:ℝ), ((y ^ (m + (n - 1)) : ℝ) : ℂ) * g y := by
  rw [x4_polar hn (fun ξ => ((⟪x, ξ⟫_ℝ : ℝ) : ℂ) ^ m) m ?_ g]
  · rfl
  · intro ρ _ ω
    rw [inner_smul_right]; push_cast; ring

/-- real radial integral -/
lemma x4_radial_real (m n : ℕ) (hn : 0 < n) (b q : ℝ) (hb : 0 < b) (hq : 0 < q) :
    IntegrableOn (fun y : ℝ => y ^ (n - 1) • (y ^ m * Real.exp (-b * y ^ q))) (Ioi 0) ∧
    ∫ y in Ioi (0:ℝ), y ^ (n - 1) • (y ^ m * Real.exp (-b * y ^ q)) =
      b ^ (-(((m:ℝ) + n) / q)) * Real.Gamma (((m:ℝ) + n) / q) / q := by
  have hs : (-1:ℝ) < (m:ℝ) + n - 1 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have heq : EqOn (fun y : ℝ => y ^ (n - 1) • (y ^ m * Real.exp (-b * y ^ q)))
      (fun y : ℝ => y ^ ((m:ℝ) + n - 1) * Real.exp (-b * y ^ q)) (Ioi 0) := by
    intro y hy
    have hy' : (0:ℝ) < y := hy
    simp only [smul_eq_mul]
    rw [show (m:ℝ) + n - 1 = ((m + (n - 1) : ℕ) : ℝ) by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_natCast, pow_add]
    ring
  refine ⟨(integrableOn_rpow_mul_exp_neg_mul_rpow hs hq hb).congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_rpow_mul_exp_neg_mul_rpow hq hs hb]
  ring_nf

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x4_T_summable (n : ℕ) (hn : 0 < n) (K b q : ℝ) (hK : 0 ≤ K) (hb : 0 < b) (hq : 1 < q) :
    Summable (fun m : ℕ => K ^ m / (m.factorial : ℝ) *
      (b ^ (-(((m:ℝ) + n) / q)) * Real.Gamma (((m:ℝ) + n) / q) / q)) := by
  have hq0 : 0 < q := by linarith
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  set s : ℝ := 1 / q with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hq0]; linarith
  have hs1' : s < 1 := by rw [hs, div_lt_one hq0]; linarith
  set A : ℕ → ℝ := fun m => ((m:ℝ) + n) / q with hA
  have hApos : ∀ m, 0 < A m := fun m => by simp only [hA]; positivity
  set T : ℕ → ℝ := fun m => K ^ m / (m.factorial : ℝ) * (b ^ (-(A m)) * Real.Gamma (A m) / q)
    with hT
  have hTnn : ∀ m, 0 ≤ T m := fun m => by
    simp only [hT]; have := Real.Gamma_pos_of_pos (hApos m); positivity
  show Summable T
  set C : ℝ := K * b ^ (-s) * (n:ℝ) ^ s with hC
  apply x3_summable_ratio_real (g := fun k => C * ((k:ℝ)+1)^(s-1)) (x3_tend_pow _ _ (by linarith))
  intro m
  rw [Real.norm_of_nonneg (hTnn _), Real.norm_of_nonneg (hTnn _)]
  have hAm : A (m+1) = A m + s := by simp only [hA, hs]; push_cast; ring
  have hG := x3_gamma_shift (A m) s (hApos m) hs0 hs1
  have hGA := Real.Gamma_pos_of_pos (hApos m)
  have hfac : ((m+1).factorial : ℝ) = ((m:ℝ)+1) * m.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hm1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have hmf : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hid : T (m+1) = T m * (K * b ^ (-s) * (Real.Gamma (A m + s) / Real.Gamma (A m)) /
      ((m:ℝ)+1)) := by
    simp only [hT]
    rw [hAm, hfac, pow_succ, neg_add, Real.rpow_add hb]
    field_simp
  rw [hid, mul_comm (C * _)]
  apply mul_le_mul_of_nonneg_left _ (hTnn m)
  have hratio : Real.Gamma (A m + s) / Real.Gamma (A m) ≤ (n:ℝ) ^ s * ((m:ℝ)+1) ^ s := by
    rw [div_le_iff₀ hGA]
    refine hG.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hGA.le
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (hApos m).le _ hs0
    simp only [hA]
    rw [div_le_iff₀ hq0]
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have h3 : 0 ≤ (n:ℝ) * ((m:ℝ) + 1) * (q - 1) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hpre : 0 ≤ K * b ^ (-s) := by positivity
  calc K * b ^ (-s) * (Real.Gamma (A m + s) / Real.Gamma (A m)) / ((m:ℝ)+1)
      ≤ K * b ^ (-s) * ((n:ℝ) ^ s * ((m:ℝ)+1) ^ s) / ((m:ℝ)+1) := by gcongr
    _ = C * ((m:ℝ)+1)^(s-1) := by
        rw [hC, Real.rpow_sub hm1, Real.rpow_one]; field_simp

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x4_cont_g {n : ℕ} (q : ℝ) (hq : 0 < q) (z : ℂ) :
    Continuous (fun ξ : Space n => Complex.exp (-z * ((‖ξ‖ ^ q : ℝ) : ℂ))) := by
  have : Continuous (fun ξ : Space n => ‖ξ‖ ^ q) :=
    (Real.continuous_rpow_const hq.le).comp continuous_norm
  fun_prop

lemma x4_norm_g (q y : ℝ) (z : ℂ) :
    ‖Complex.exp (-z * ((y ^ q : ℝ) : ℂ))‖ = Real.exp (-z.re * y ^ q) := by
  rw [Complex.norm_exp]; congr 1; simp

lemma x4_bound_int {n : ℕ} (hn : 0 < n) (m : ℕ) (b q : ℝ) (hb : 0 < b) (hq : 0 < q) :
    Integrable (fun ξ : Space n => ‖ξ‖ ^ m * Real.exp (-b * ‖ξ‖ ^ q)) ∧
    ∫ ξ : Space n, ‖ξ‖ ^ m * Real.exp (-b * ‖ξ‖ ^ q) =
      n * (volume (Metric.ball (0 : Space n) 1)).toReal *
        (b ^ (-(((m:ℝ) + n) / q)) * Real.Gamma (((m:ℝ) + n) / q) / q) := by
  have : Nontrivial (Space n) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  have hdim : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  obtain ⟨h1, h2⟩ := x4_radial_real m n hn b q hb hq
  constructor
  · have := (integrable_fun_norm_addHaar (volume : Measure (Space n))
      (f := fun y : ℝ => y ^ m * Real.exp (-b * y ^ q))).2 (by rw [hdim]; exact h1)
    exact this
  · rw [integral_fun_norm_addHaar (volume : Measure (Space n))
      (fun y : ℝ => y ^ m * Real.exp (-b * y ^ q)), hdim, h2]
    simp [Measure.real, nsmul_eq_mul, smul_eq_mul]
    ring

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x4_expand {n : ℕ} (hn : 0 < n) (q : ℝ) (hq : 1 < q) (z : ℂ) (hz : 0 < z.re) (c : ℂ)
    (x : Space n) :
    ∫ ξ : Space n, Complex.exp (c * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) * Complex.exp (-z * ((‖ξ‖ ^ q : ℝ) : ℂ)) =
      ∑' m : ℕ, c ^ m / (m.factorial : ℂ) * (x4S n m x *
        (((Real.Gamma (((m:ℝ) + n) / q) / q : ℝ) : ℂ) * z ^ (-((((m:ℝ) + n) / q : ℝ) : ℂ)))) := by
  have hq0 : 0 < q := by linarith
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  set b := z.re with hbdef
  set V : ℝ := (volume (Metric.ball (0 : Space n) 1)).toReal with hV
  set F : ℕ → Space n → ℂ := fun m ξ => c ^ m / (m.factorial : ℂ) *
    (((⟪x, ξ⟫_ℝ : ℝ) : ℂ) ^ m * Complex.exp (-z * ((‖ξ‖ ^ q : ℝ) : ℂ))) with hF
  have hsum : ∀ ξ : Space n, Complex.exp (c * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
      Complex.exp (-z * ((‖ξ‖ ^ q : ℝ) : ℂ)) = ∑' m, F m ξ := by
    intro ξ
    rw [x4_cexp_tsum, ← tsum_mul_right]
    congr 1; ext m
    simp only [hF]; rw [mul_pow]; ring
  have hFcont : ∀ m, Continuous (F m) := by
    intro m
    have := x4_cont_g (n := n) q hq0 z
    simp only [hF]
    have hi : Continuous (fun ξ : Space n => ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)
    fun_prop
  have hFle : ∀ m ξ, ‖F m ξ‖ ≤ ‖c‖ ^ m / (m.factorial : ℝ) * ‖x‖ ^ m *
      (‖ξ‖ ^ m * Real.exp (-b * ‖ξ‖ ^ q)) := by
    intro m ξ
    simp only [hF]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, x4_norm_g,
      Complex.norm_natCast, Real.norm_eq_abs]
    have h1 : |⟪x, ξ⟫_ℝ| ^ m ≤ (‖x‖ * ‖ξ‖) ^ m :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) m
    rw [mul_pow] at h1
    have : 0 ≤ ‖c‖ ^ m / (m.factorial : ℝ) := by positivity
    calc ‖c‖ ^ m / (m.factorial : ℝ) * (|⟪x, ξ⟫_ℝ| ^ m * Real.exp (-z.re * ‖ξ‖ ^ q))
        ≤ ‖c‖ ^ m / (m.factorial : ℝ) * ((‖x‖ ^ m * ‖ξ‖ ^ m) * Real.exp (-z.re * ‖ξ‖ ^ q)) := by
          gcongr
      _ = _ := by rw [hbdef]; ring
  have hFint : ∀ m, Integrable (F m) := by
    intro m
    refine Integrable.mono' (((x4_bound_int hn m b q hz hq0).1).const_mul
      (‖c‖ ^ m / (m.factorial : ℝ) * ‖x‖ ^ m)) (hFcont m).aestronglyMeasurable ?_
    exact Eventually.of_forall (hFle m)
  have hFsum : Summable (fun m => ∫ ξ, ‖F m ξ‖) := by
    have hT := x4_T_summable n hn (‖c‖ * ‖x‖) b q (by positivity) hz hq
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg (fun ξ => norm_nonneg _)) ?_
      (hT.mul_left (n * V))
    intro m
    calc ∫ ξ, ‖F m ξ‖ ≤ ∫ ξ, ‖c‖ ^ m / (m.factorial : ℝ) * ‖x‖ ^ m *
          (‖ξ‖ ^ m * Real.exp (-b * ‖ξ‖ ^ q)) :=
          integral_mono (hFint m).norm (((x4_bound_int hn m b q hz hq0).1).const_mul _) (hFle m)
      _ = _ := by
          rw [integral_const_mul, (x4_bound_int hn m b q hz hq0).2, mul_pow]
          ring
  rw [show (fun ξ : Space n => Complex.exp (c * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
      Complex.exp (-z * ((‖ξ‖ ^ q : ℝ) : ℂ))) = fun ξ => ∑' m, F m ξ from funext hsum,
    ← integral_tsum_of_summable_integral_norm hFint hFsum]
  congr 1; ext m
  simp only [hF]
  rw [integral_const_mul, x4_moment hn m x (fun y => Complex.exp (-z * ((y ^ q : ℝ) : ℂ)))]
  congr 2
  rw [← x4_radial_int ((m:ℝ) + n) q (by positivity) hq0 z hz]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  have hy' : (0:ℝ) < y := hy
  congr 2
  rw [show (m:ℝ) + n - 1 = ((m + (n - 1) : ℕ) : ℝ) by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_natCast]

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x4_S_norm_le {n : ℕ} (m : ℕ) (x : Space n) :
    ‖x4S n m x‖ ≤ ‖x‖ ^ m * (volume.toSphere : Measure (Metric.sphere (0 : Space n) 1)).real univ := by
  apply norm_integral_le_of_norm_le_const
  filter_upwards with ω
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  have := abs_real_inner_le_norm x ω.1
  have hω : ‖ω.1‖ = 1 := by simpa using ω.2
  rw [hω, mul_one] at this; exact this

/-- the even/odd coefficient sequence of `π^{n/2} exp(c² r²/4)` -/
noncomputable def x4B (n : ℕ) (r : ℝ) (m : ℕ) : ℂ :=
  if Even m then ((Real.pi ^ ((n:ℝ) / 2) * (r ^ 2 / 4) ^ (m / 2) / ((m / 2).factorial : ℝ) : ℝ) : ℂ)
  else 0

lemma x4B_hasSum (n : ℕ) (r : ℝ) (c : ℂ) :
    HasSum (fun m => x4B n r m * c ^ m)
      (((Real.pi ^ ((n:ℝ) / 2) : ℝ) : ℂ) * Complex.exp (c ^ 2 * (r:ℂ) ^ 2 / 4)) := by
  rw [← add_zero (((Real.pi ^ ((n:ℝ) / 2) : ℝ) : ℂ) * Complex.exp (c ^ 2 * (r:ℂ) ^ 2 / 4))]
  apply HasSum.even_add_odd
  · have := (NormedSpace.expSeries_div_hasSum_exp (c ^ 2 * (r:ℂ) ^ 2 / 4)).mul_left
      (((Real.pi ^ ((n:ℝ) / 2) : ℝ) : ℂ))
    rw [← Complex.exp_eq_exp_ℂ] at this
    have e : (fun k => x4B n r (2 * k) * c ^ (2 * k)) = fun i =>
        (((Real.pi ^ ((n:ℝ) / 2) : ℝ) : ℂ)) * ((c ^ 2 * (r:ℂ) ^ 2 / 4) ^ i / (i.factorial : ℂ)) := by
      funext k
      simp only [x4B, even_two_mul, if_true, Nat.mul_div_cancel_left k two_pos]
      push_cast
      rw [pow_mul]; ring
    rw [e]; exact this
  · convert hasSum_zero with k
    simp [x4B, Nat.not_even_two_mul_add_one]

lemma x4B_summable (n : ℕ) (r : ℝ) (R : NNReal) :
    Summable (fun m => ‖x4B n r m‖ * (R:ℝ) ^ m) := by
  apply Summable.even_add_odd
  · have := (Real.summable_pow_div_factorial ((R:ℝ) ^ 2 * (r ^ 2 / 4))).mul_left
      (Real.pi ^ ((n:ℝ) / 2))
    have e : (fun k => ‖x4B n r (2 * k)‖ * (R:ℝ) ^ (2 * k)) = fun i =>
        Real.pi ^ ((n:ℝ) / 2) * (((R:ℝ) ^ 2 * (r ^ 2 / 4)) ^ i / (i.factorial : ℝ)) := by
      funext k
      simp only [x4B, even_two_mul, if_true, Nat.mul_div_cancel_left k two_pos, Complex.norm_real,
        Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity), pow_mul, mul_pow]; ring
    rw [e]; exact this
  · convert summable_zero with k
    simp [x4B, Nat.not_even_two_mul_add_one]

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x4_S_eq {n : ℕ} (hn : 0 < n) (x : Space n) :
    (fun m : ℕ => x4S n m x * ((Real.Gamma (((m:ℝ) + n) / 2) / 2 : ℝ) : ℂ) / (m.factorial : ℂ)) =
      x4B n ‖x‖ := by
  set σ := (volume.toSphere : Measure (Metric.sphere (0 : Space n) 1)).real univ with hσ
  have hσ0 : 0 ≤ σ := measureReal_nonneg
  apply x4_coeff_unique
  · intro R
    have hT := (x4_T_summable n hn ((R:ℝ) * ‖x‖) 1 2 (by positivity) one_pos one_lt_two).mul_left σ
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hT
    have hG : 0 < Real.Gamma (((m:ℝ) + n) / 2) := Real.Gamma_pos_of_pos (by positivity)
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_pos (by positivity), Real.one_rpow, one_mul, mul_pow]
    have := x4_S_norm_le m x
    have hf : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    calc ‖x4S n m x‖ * (Real.Gamma ((↑m + ↑n) / 2) / 2) / ↑m.factorial * ↑R ^ m
        ≤ (‖x‖ ^ m * σ) * (Real.Gamma ((↑m + ↑n) / 2) / 2) / ↑m.factorial * ↑R ^ m := by
          gcongr
      _ = _ := by ring
  · exact x4B_summable n ‖x‖
  · intro c
    rw [(x4B_hasSum n ‖x‖ c).tsum_eq]
    have hexp := x4_expand hn 2 one_lt_two 1 (by simp) c x
    have hgauss := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Space n)
      (b := 1) (by simp) c x
    have e1 : (fun ξ : Space n => Complex.exp (c * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
        Complex.exp (-1 * ((‖ξ‖ ^ (2:ℝ) : ℝ) : ℂ))) =
        fun ξ => Complex.exp (-1 * (‖ξ‖ : ℂ) ^ 2 + c * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) := by
      funext ξ
      rw [← Complex.exp_add, Real.rpow_two]; push_cast; ring_nf
    rw [e1, hgauss] at hexp
    rw [show (fun m : ℕ => x4S n m x * ((Real.Gamma (((m:ℝ) + n) / 2) / 2 : ℝ) : ℂ) /
        (m.factorial : ℂ) * c ^ m) = fun m : ℕ => c ^ m / (m.factorial : ℂ) * (x4S n m x *
        (((Real.Gamma (((m:ℝ) + n) / 2) / 2 : ℝ) : ℂ) * (1:ℂ) ^ (-((((m:ℝ) + n) / 2 : ℝ) : ℂ))))
        by funext m; rw [Complex.one_cpow]; ring]
    rw [← hexp, finrank_euclideanSpace_fin, div_one, Complex.ofReal_cpow Real.pi_pos.le]
    push_cast; ring_nf

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x4_S_even {n : ℕ} (hn : 0 < n) (x : Space n) (k : ℕ) :
    x4S n (2 * k) x = ((Real.pi ^ ((n:ℝ) / 2) * (‖x‖ ^ 2 / 4) ^ k / (k.factorial : ℝ) *
      ((2 * k).factorial : ℝ) / (Real.Gamma ((n:ℝ) / 2 + k) / 2) : ℝ) : ℂ) := by
  have h := congrFun (x4_S_eq hn x) (2 * k)
  simp only [x4B, even_two_mul, if_true, Nat.mul_div_cancel_left k two_pos] at h
  have hG : 0 < Real.Gamma ((n:ℝ) / 2 + k) := Real.Gamma_pos_of_pos (by positivity)
  have e : ((((2 * k : ℕ) : ℝ) + n) / 2) = (n:ℝ) / 2 + k := by push_cast; ring
  rw [e] at h
  have hf : ((2 * k).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hG' : ((Real.Gamma ((n:ℝ) / 2 + k) / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.Gamma ((n:ℝ) / 2 + k) / 2 ≠ 0)
  rw [div_eq_iff hf, ← eq_div_iff hG'] at h
  rw [h]; push_cast; ring

lemma x4_S_odd {n : ℕ} (hn : 0 < n) (x : Space n) (k : ℕ) :
    x4S n (2 * k + 1) x = 0 := by
  have h := congrFun (x4_S_eq hn x) (2 * k + 1)
  simp only [x4B, Nat.not_even_two_mul_add_one, if_false] at h
  have hG : 0 < Real.Gamma ((((2 * k + 1 : ℕ) : ℝ) + n) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hf : ((2 * k + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hG' : ((Real.Gamma ((((2 * k + 1 : ℕ) : ℝ) + n) / 2) / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.Gamma ((((2 * k + 1 : ℕ) : ℝ) + n) / 2) / 2 ≠ 0)
  rw [div_eq_zero_iff] at h
  rcases h with h | h
  · exact (mul_eq_zero.1 h).resolve_right hG'
  · exact absurd h hf

lemma x4_conj3_above {n : ℕ} (hn : 0 < n) (q : ℝ) (hq : 1 < q) (z : ℂ) (hz : 0 < z.re)
    (x : Space n) :
    ∑' k, radialTermAbove n q z ‖x‖ k =
      (1 / (2 * Real.pi) ^ n : ℝ) * ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ := by
  have hq0 : 0 < q := by linarith
  have hexp := x4_expand hn q hq z hz Complex.I x
  have e0 : (fun ξ : Space n => inversePhase x ξ * dampedMultiplier q z ξ) =
      fun ξ => Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
        Complex.exp (-z * ((‖ξ‖ ^ q : ℝ) : ℂ)) := rfl
  rw [e0, hexp]
  set G : ℕ → ℂ := fun m => Complex.I ^ m / (m.factorial : ℂ) * (x4S n m x *
        (((Real.Gamma (((m:ℝ) + n) / q) / q : ℝ) : ℂ) * z ^ (-((((m:ℝ) + n) / q : ℝ) : ℂ))))
    with hGdef
  have hH : HasSum (fun m => ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) * G m)
      (∑' k, radialTermAbove n q z ‖x‖ k) := by
    rw [← add_zero (∑' k, radialTermAbove n q z ‖x‖ k)]
    apply HasSum.even_add_odd
    · have hs := (x3_above_summable n hn q hq z hz ‖x‖).hasSum
      convert hs using 1
      funext k
      simp only [hGdef, radialTermAbove]
      rw [x4_S_even hn x k]
      have hA : (((2 * k : ℕ) : ℝ) + n) / q = ((n:ℝ) + 2 * (k:ℝ)) / q := by push_cast; ring
      rw [hA, pow_mul, Complex.I_sq]
      have hG : 0 < Real.Gamma ((n:ℝ) / 2 + k) := Real.Gamma_pos_of_pos (by positivity)
      have hP : Real.pi ^ n = Real.pi ^ ((n:ℝ) / 2) * Real.pi ^ ((n:ℝ) / 2) := by
        rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_natCast]; ring_nf
      have hP0 : 0 < Real.pi ^ ((n:ℝ) / 2) := by positivity
      have hf : (0:ℝ) < (2 * k).factorial := by exact_mod_cast Nat.factorial_pos _
      have hk : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
      rw [show ((2 * k).factorial : ℂ) = (((2 * k).factorial : ℝ) : ℂ) by push_cast; rfl,
        show ((-1 : ℂ)) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [show ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) * ((((-1:ℝ) ^ k : ℝ) : ℂ) /
          (((2 * k).factorial : ℝ) : ℂ)) = ((1 / (2 * Real.pi) ^ n * ((-1:ℝ) ^ k /
          ((2 * k).factorial : ℝ)) : ℝ) : ℂ) by push_cast; ring]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      rw [mul_pow, hP, show (-‖x‖ ^ 2 / 4) ^ k = (-1:ℝ) ^ k * (‖x‖ ^ 2 / 4) ^ k by
        rw [← mul_pow]; ring_nf]
      field_simp
    · convert hasSum_zero with k
      simp [hGdef, x4_S_odd hn x k]
  rw [← hH.tsum_eq, tsum_mul_left]

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x4_phihat {n : ℕ} (φ : 𝓢(Space n, ℂ)) (ξ : Space n) :
    ∫ x : Space n, inversePhase x ξ * φ x = 𝓕 φ ((-(1 / (2 * Real.pi))) • ξ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  congr 1; ext x
  simp only [inversePhase, smul_eq_mul, inner_smul_right, real_inner_comm ξ x]
  congr 2
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp

lemma x4_phihat_int {n : ℕ} (φ : 𝓢(Space n, ℂ)) :
    Integrable (fun ξ : Space n => ∫ x : Space n, inversePhase x ξ * φ x) := by
  simp_rw [x4_phihat]
  exact (𝓕 φ).integrable.comp_smul (by
    have := Real.pi_pos
    have : 0 < 1 / (2 * Real.pi) := by positivity
    linarith)

lemma x4_cont_phase {n : ℕ} : Continuous (fun p : Space n × Space n => inversePhase p.1 p.2) := by
  unfold inversePhase
  have : Continuous (fun p : Space n × Space n => ⟪p.1, p.2⟫_ℝ) :=
    continuous_fst.inner continuous_snd
  fun_prop

lemma x4_norm_phase {n : ℕ} (x ξ : Space n) : ‖inversePhase x ξ‖ = 1 := by
  unfold inversePhase
  rw [Complex.norm_exp]; simp

lemma x4_norm_damped {n : ℕ} (q : ℝ) (z : ℂ) (ξ : Space n) :
    ‖dampedMultiplier q z ξ‖ = Real.exp (-z.re * ‖ξ‖ ^ q) := by
  unfold dampedMultiplier; exact x4_norm_g q ‖ξ‖ z

/-- Fubini step for conjunct 4 -/
lemma x4_fubini {n : ℕ} (hn : 0 < n) (q : ℝ) (hq : 0 < q) (z : ℂ) (hz : 0 < z.re)
    (φ : 𝓢(Space n, ℂ)) :
    ∫ x : Space n, ((1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ) * φ x =
      (1 / (2 * Real.pi) ^ n : ℝ) * ∫ ξ : Space n,
        dampedMultiplier q z ξ * ∫ x : Space n, inversePhase x ξ * φ x := by
  simp_rw [mul_assoc, integral_const_mul]
  congr 1
  simp_rw [← integral_mul_const]
  have hm : Integrable (fun ξ : Space n => dampedMultiplier q z ξ) := by
    refine Integrable.mono' (by simpa using (x4_bound_int hn 0 z.re q hz hq).1)
      (x4_cont_g (n := n) q hq z).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [x4_norm_damped, neg_mul]
  have hint : Integrable (Function.uncurry fun (x ξ : Space n) =>
      inversePhase x ξ * dampedMultiplier q z ξ * φ x) (volume.prod volume) := by
    refine Integrable.mono' ((φ.integrable.norm).mul_prod hm.norm) ?_ (Eventually.of_forall ?_)
    · apply Continuous.aestronglyMeasurable
      have h1 := x4_cont_phase (n := n)
      have h2 : Continuous (fun p : Space n × Space n => dampedMultiplier q z p.2) :=
        (x4_cont_g (n := n) q hq z).comp continuous_snd
      have h3 : Continuous (fun p : Space n × Space n => φ p.1) := φ.continuous.comp continuous_fst
      exact (h1.mul h2).mul h3
    · intro p
      simp only [Function.uncurry, norm_mul, x4_norm_phase, one_mul]
      rw [mul_comm]
  rw [integral_integral_swap hint]
  congr 1; ext ξ
  rw [← integral_const_mul]
  congr 1; ext x; ring

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x4_ae_ne_zero {n : ℕ} (hn : 0 < n) : ∀ᵐ x : Space n, x ≠ 0 := by
  have : Nontrivial (Space n) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  rw [ae_iff]
  simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
  exact measure_singleton (μ := (volume : Measure (Space n))) 0

/-- conjunct 4, assuming conjunct 3 off the origin -/
lemma x4_conj4 {n : ℕ} (hn : 0 < n) (q : ℝ) (hq : 0 < q)
    (h3 : ∀ z : ℂ, 0 < z.re → ∀ x : Space n, x ≠ 0 →
      explicitKernel n q z ‖x‖ = (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ)
    (t : ℝ) (φ : 𝓢(Space n, ℂ)) :
    Tendsto (fun ε : ℝ => ∫ x : Space n,
      explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x)
      (𝓝[Ioi 0] 0) (𝓝 (boundaryPair q t φ)) := by
  set Φ : Space n → ℂ := fun ξ => ∫ x : Space n, inversePhase x ξ * φ x with hΦ
  have hfun : ∀ᶠ ε : ℝ in 𝓝[Ioi (0:ℝ)] 0, (∫ x : Space n,
      explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x) =
      (1 / (2 * Real.pi) ^ n : ℝ) * ∫ ξ : Space n,
        dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) ξ * Φ ξ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hre : 0 < ((ε : ℂ) - Complex.I * (t : ℂ)).re := by simpa using hε
    rw [← x4_fubini hn q hq _ hre φ]
    apply integral_congr_ae
    filter_upwards [x4_ae_ne_zero hn] with x hx
    rw [h3 _ hre x hx]
  refine Tendsto.congr' (EventuallyEq.symm hfun) ?_
  unfold boundaryPair
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖Φ ξ‖)
  · filter_upwards with ε
    apply Continuous.aestronglyMeasurable
    have hΦc : Continuous Φ := by
      have : Φ = fun ξ => 𝓕 φ ((-(1 / (2 * Real.pi))) • ξ) := funext (x4_phihat φ)
      rw [this]; exact (𝓕 φ).continuous.comp (continuous_const_smul _)
    exact (x4_cont_g (n := n) q hq _).mul hΦc
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards with ξ
    rw [norm_mul, x4_norm_damped]
    have : ((ε : ℂ) - Complex.I * (t : ℂ)).re = ε := by simp
    rw [this]
    have hε' : (0:ℝ) < ε := hε
    calc Real.exp (-ε * ‖ξ‖ ^ q) * ‖Φ ξ‖ ≤ 1 * ‖Φ ξ‖ := by
          gcongr
          rw [Real.exp_le_one_iff]
          have : 0 ≤ ‖ξ‖ ^ q := by positivity
          nlinarith
      _ = ‖Φ ξ‖ := one_mul _
  · exact (x4_phihat_int φ).norm
  · filter_upwards with ξ
    apply Tendsto.mul_const
    unfold dampedMultiplier
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    have : Continuous (fun ε : ℝ => Complex.exp (-((ε : ℂ) - Complex.I * (t : ℂ)) *
        ((‖ξ‖ ^ q : ℝ) : ℂ))) := by fun_prop
    convert this.tendsto 0 using 2
    simp

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x4_above_norm (n : ℕ) (q : ℝ) (z : ℂ) (r : ℝ) (k : ℕ) :
    ‖radialTermAbove n q z r k‖ =
      |2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) * (-r ^ 2 / 4) ^ k *
        Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q) /
        ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k))| *
      ‖z‖ ^ (-(((n : ℝ) + 2 * (k : ℝ)) / q)) := by
  simp only [radialTermAbove]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show -(((((n:ℝ) + 2 * (k:ℝ)) / q : ℝ)) : ℂ) = ((-(((n:ℝ) + 2 * (k:ℝ)) / q) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_cpow_real]

lemma x4_above_le (n : ℕ) (q : ℝ) (hq : 0 < q) (z : ℂ) (r R w0 : ℝ) (hr : |r| ≤ R)
    (hw0 : 0 < w0) (hz : w0 ≤ ‖z‖) (k : ℕ) :
    ‖radialTermAbove n q z r k‖ ≤ ‖radialTermAbove n q (w0 : ℂ) R k‖ := by
  rw [x4_above_norm, x4_above_norm, Complex.norm_real, Real.norm_of_nonneg hw0.le]
  have ha : 0 ≤ ((n : ℝ) + 2 * (k : ℝ)) / q := by positivity
  apply mul_le_mul _ (Real.rpow_le_rpow_of_nonpos hw0 hz (by linarith)) (by positivity)
    (abs_nonneg _)
  have h1 : |-r ^ 2 / 4| ≤ |-R ^ 2 / 4| := by
    rw [abs_div, abs_div, abs_neg, abs_neg, abs_of_nonneg (sq_nonneg r),
      abs_of_nonneg (sq_nonneg R)]
    have : r ^ 2 ≤ R ^ 2 := by
      calc r ^ 2 = |r| ^ 2 := (sq_abs r).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg r) hr 2
    linarith
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 k
  rw [← abs_pow, ← abs_pow] at h2
  have key : ∀ (A G D u v : ℝ), |u| ≤ |v| → |A * u * G / D| ≤ |A * v * G / D| := by
    intro A G D u v huv
    simp only [abs_div, abs_mul]
    gcongr
  exact key _ _ _ _ _ h2

lemma x4_above_summable' {n : ℕ} (hn : 0 < n) (q : ℝ) (hq : 1 < q) (z : ℂ) (hz : z ≠ 0)
    (r : ℝ) : Summable (fun k => radialTermAbove n q z r k) := by
  have hw : 0 < ‖z‖ := norm_pos_iff.2 hz
  exact Summable.of_norm_bounded
    (x3_above_summable n hn q hq ((‖z‖ : ℝ) : ℂ) (by simpa using hw) |r|).norm
    (fun k => x4_above_le n q (by linarith) z r |r| ‖z‖ le_rfl hw le_rfl k)

lemma x4_above_cont (n : ℕ) (q : ℝ) (z : ℂ) (k : ℕ) :
    Continuous (fun r : ℝ => radialTermAbove n q z r k) := by
  simp only [radialTermAbove]
  fun_prop

/-- conjunct 5 for `q > 1`, given conjunct 4 -/
lemma x4_conj5_above {n : ℕ} (hn : 0 < n) (q : ℝ) (hq : 1 < q) (t : ℝ) (ht : t ≠ 0)
    (φ : 𝓢(Space n, ℂ)) (hφ : HasCompactSupport φ)
    (h4 : Tendsto (fun ε : ℝ => ∫ x : Space n,
          explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x)
          (𝓝[Ioi 0] 0) (𝓝 (boundaryPair q t φ))) :
    boundaryPair q t φ = ∫ x : Space n,
      explicitKernel n q (-Complex.I * (t : ℂ)) ‖x‖ * φ x := by
  have hq0 : 0 < q := by linarith
  have hK : ∀ z r, explicitKernel n q z r = ∑' k, radialTermAbove n q z r k := by
    intro z r
    simp only [explicitKernel, if_neg (not_lt.2 hq.le), if_neg hq.ne']
  have htpos : 0 < |t| := abs_pos.2 ht
  have hnorm : ∀ ε : ℝ, |t| ≤ ‖(ε : ℂ) - Complex.I * (t : ℂ)‖ := by
    intro ε
    have := Complex.abs_im_le_norm ((ε : ℂ) - Complex.I * (t : ℂ))
    simpa using this
  obtain ⟨R, hR⟩ := hφ.isCompact.isBounded.subset_closedBall 0
  have hBs : Summable (fun k => ‖radialTermAbove n q ((|t| : ℝ) : ℂ) R k‖) :=
    (x3_above_summable n hn q hq ((|t| : ℝ) : ℂ) (by simpa using htpos) R).norm
  set M := ∑' k, ‖radialTermAbove n q ((|t| : ℝ) : ℂ) R k‖ with hM
  have hKle : ∀ z : ℂ, |t| ≤ ‖z‖ → ∀ x : Space n, φ x ≠ 0 →
      ‖explicitKernel n q z ‖x‖‖ ≤ M := by
    intro z hz x hx
    have hxR : ‖x‖ ≤ R := by
      have := hR (subset_tsupport _ hx)
      simpa using this
    have hle := fun k => x4_above_le n q hq0 z ‖x‖ R |t| (by rw [abs_norm]; exact hxR) htpos hz k
    rw [hK]
    exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hBs)).trans
      ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hBs).tsum_le_tsum hle hBs)
  have hmeas : ∀ z : ℂ, z ≠ 0 →
      AEStronglyMeasurable (fun x : Space n => explicitKernel n q z ‖x‖ * φ x) := by
    intro z hz0
    apply AEStronglyMeasurable.mul _ φ.continuous.aestronglyMeasurable
    simp_rw [hK]
    apply aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun N (x : Space n) => ∑ k ∈ Finset.range N, radialTermAbove n q z ‖x‖ k)
    · intro N
      apply Continuous.aestronglyMeasurable
      exact continuous_finsetSum _ (fun k _ => (x4_above_cont n q z k).comp continuous_norm)
    · filter_upwards with x
      exact (x4_above_summable' hn q hq z hz0 ‖x‖).hasSum.tendsto_sum_nat
  have hz0 : ∀ ε : ℝ, (ε : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
    intro ε h
    have := hnorm ε
    rw [h, norm_zero] at this
    linarith
  have hslit : -Complex.I * (t : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right; simpa using ht
  have H : Tendsto (fun ε : ℝ => ∫ x : Space n,
      explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x) (𝓝[Ioi 0] 0)
      (𝓝 (∫ x : Space n, explicitKernel n q (-Complex.I * (t : ℂ)) ‖x‖ * φ x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => M * ‖φ x‖)
    · exact Eventually.of_forall (fun ε => hmeas _ (hz0 ε))
    · filter_upwards with ε
      filter_upwards with x
      rw [norm_mul]
      by_cases hx : φ x = 0
      · simp [hx]
      · exact mul_le_mul_of_nonneg_right (hKle _ (hnorm ε) x hx) (norm_nonneg _)
    · exact φ.integrable.norm.const_mul M
    · filter_upwards with x
      apply Tendsto.mul_const
      simp_rw [hK]
      have hbs := (x3_above_summable n hn q hq ((|t| : ℝ) : ℂ) (by simpa using htpos) ‖x‖).norm
      apply tendsto_tsum_of_dominated_convergence hbs
      · intro k
        have hc : ContinuousAt (fun z : ℂ => radialTermAbove n q z ‖x‖ k)
            (-Complex.I * (t : ℂ)) := by
          simp only [radialTermAbove]
          exact continuousAt_const.mul (continuousAt_cpow_const (Complex.mem_slitPlane_iff.1 hslit))
        have hl : Tendsto (fun ε : ℝ => (ε : ℂ) - Complex.I * (t : ℂ)) (𝓝[Ioi 0] 0)
            (𝓝 (-Complex.I * (t : ℂ))) := by
          apply Tendsto.mono_left _ nhdsWithin_le_nhds
          have : Continuous (fun ε : ℝ => (ε : ℂ) - Complex.I * (t : ℂ)) := by fun_prop
          convert this.tendsto 0 using 2
          simp
        exact hc.tendsto.comp hl
      · filter_upwards with ε
        intro k
        exact x4_above_le n q hq0 _ ‖x‖ ‖x‖ |t| (by rw [abs_norm]) htpos (hnorm ε) k
  exact tendsto_nhds_unique h4 H

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x4_below_norm (n : ℕ) (q : ℝ) (z : ℂ) (r : ℝ) (k : ℕ) :
    ‖radialTermBelow n q z r k‖ =
      |-Real.sin (Real.pi * (q * (k : ℝ) / 2)) * Real.Gamma (1 + q * (k : ℝ) / 2) *
        Real.Gamma ((n : ℝ) / 2 + q * (k : ℝ) / 2) * 4 ^ (q * (k : ℝ) / 2) /
        (Real.pi ^ ((n : ℝ) / 2 + 1) * (k.factorial : ℝ) *
          r ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2)))| * ‖z‖ ^ k := by
  simp only [radialTermBelow]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_neg]

lemma x4_below_le (n : ℕ) (q : ℝ) (hq : 0 < q) (z : ℂ) (r δ W : ℝ) (hδ : 0 < δ) (hr : δ ≤ r)
    (hz : ‖z‖ ≤ W) (k : ℕ) :
    ‖radialTermBelow n q z r k‖ ≤ ‖radialTermBelow n q (W : ℂ) δ k‖ := by
  have hW : 0 ≤ W := (norm_nonneg z).trans hz
  rw [x4_below_norm, x4_below_norm, Complex.norm_real, Real.norm_of_nonneg hW]
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) hz k) (by positivity) (abs_nonneg _)
  have he : 0 ≤ (n : ℝ) + 2 * (q * (k : ℝ) / 2) := by positivity
  have hrp : δ ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2)) ≤ r ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2)) :=
    Real.rpow_le_rpow hδ.le hr he
  have hδp : 0 < δ ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2)) := by positivity
  rw [abs_div, abs_div]
  apply div_le_div_of_nonneg_left (abs_nonneg _)
  · rw [abs_pos]; positivity
  · have hr0 : 0 < r := lt_of_lt_of_le hδ hr
    rw [abs_of_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hr0 _)),
      abs_of_pos (mul_pos (by positivity) hδp)]
    gcongr

lemma x4_below_meas (n : ℕ) (q : ℝ) (z : ℂ) (k : ℕ) :
    Measurable (fun r : ℝ => radialTermBelow n q z r k) := by
  simp only [radialTermBelow]
  fun_prop

/-- conjunct 5 for `q < 1`, given conjunct 4 -/
lemma x4_conj5_below {n : ℕ} (hn : 0 < n) (q : ℝ) (hq0 : 0 < q) (hq : q < 1) (t : ℝ)
    (ht : t ≠ 0) (φ : 𝓢(Space n, ℂ)) (hφ0 : 0 ∉ tsupport φ)
    (h4 : Tendsto (fun ε : ℝ => ∫ x : Space n,
          explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x)
          (𝓝[Ioi 0] 0) (𝓝 (boundaryPair q t φ))) :
    boundaryPair q t φ = ∫ x : Space n,
      explicitKernel n q (-Complex.I * (t : ℂ)) ‖x‖ * φ x := by
  have hK : ∀ z r, explicitKernel n q z r = ∑' k, radialTermBelow n q z r (k + 1) := by
    intro z r
    simp only [explicitKernel, if_pos hq]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isClosed_tsupport φ).isOpen_compl 0 hφ0
  have hxδ : ∀ x : Space n, φ x ≠ 0 → δ ≤ ‖x‖ := by
    intro x hx
    by_contra h
    push Not at h
    exact hball (by simpa using h) (subset_tsupport _ hx)
  set W : ℝ := |t| + 1 with hW
  have hWpos : 0 < W := by positivity
  have hBs : Summable (fun k => ‖radialTermBelow n q (W : ℂ) δ (k + 1)‖) :=
    (x3_below_summable n hn q hq0 hq (W : ℂ) δ hδ).norm
  set M := ∑' k, ‖radialTermBelow n q (W : ℂ) δ (k + 1)‖ with hM
  have hnormle : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ‖(ε : ℂ) - Complex.I * (t : ℂ)‖ ≤ W := by
    have : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ε < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [this, self_mem_nhdsWithin] with ε h1 h0
    have h0' : (0:ℝ) < ε := h0
    calc ‖(ε : ℂ) - Complex.I * (t : ℂ)‖ ≤ ‖(ε : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_sub_le _ _
      _ = |ε| + |t| := by simp
      _ ≤ W := by rw [abs_of_pos h0']; linarith
  have hKle : ∀ z : ℂ, ‖z‖ ≤ W → ∀ x : Space n, φ x ≠ 0 →
      ‖explicitKernel n q z ‖x‖‖ ≤ M := by
    intro z hz x hx
    have hle := fun k => x4_below_le n q hq0 z ‖x‖ δ W hδ (hxδ x hx) hz (k + 1)
    rw [hK]
    exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hBs)).trans
      ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hBs).tsum_le_tsum hle hBs)
  have hmeas : ∀ z : ℂ,
      AEStronglyMeasurable (fun x : Space n => explicitKernel n q z ‖x‖ * φ x) := by
    intro z
    apply AEStronglyMeasurable.mul _ φ.continuous.aestronglyMeasurable
    simp_rw [hK]
    apply aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun N (x : Space n) => ∑ k ∈ Finset.range N, radialTermBelow n q z ‖x‖ (k + 1))
    · intro N
      apply Measurable.aestronglyMeasurable
      exact Finset.measurable_sum _ (fun k _ => (x4_below_meas n q z (k + 1)).comp measurable_norm)
    · filter_upwards [x4_ae_ne_zero hn] with x hx
      exact (x3_below_summable n hn q hq0 hq z ‖x‖ (norm_pos_iff.2 hx)).hasSum.tendsto_sum_nat
  have H : Tendsto (fun ε : ℝ => ∫ x : Space n,
      explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x) (𝓝[Ioi 0] 0)
      (𝓝 (∫ x : Space n, explicitKernel n q (-Complex.I * (t : ℂ)) ‖x‖ * φ x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => M * ‖φ x‖)
    · exact Eventually.of_forall (fun ε => hmeas _)
    · filter_upwards [hnormle] with ε hε
      filter_upwards with x
      rw [norm_mul]
      by_cases hx : φ x = 0
      · simp [hx]
      · exact mul_le_mul_of_nonneg_right (hKle _ hε x hx) (norm_nonneg _)
    · exact φ.integrable.norm.const_mul M
    · filter_upwards with x
      by_cases hx : φ x = 0
      · simp only [hx, mul_zero]; exact tendsto_const_nhds
      apply Tendsto.mul_const
      simp_rw [hK]
      have hbs := (x3_below_summable n hn q hq0 hq (W : ℂ) δ hδ).norm
      apply tendsto_tsum_of_dominated_convergence hbs
      · intro k
        have hc : Continuous (fun z : ℂ => radialTermBelow n q z ‖x‖ (k + 1)) := by
          simp only [radialTermBelow]
          fun_prop
        have hl : Tendsto (fun ε : ℝ => (ε : ℂ) - Complex.I * (t : ℂ)) (𝓝[Ioi 0] 0)
            (𝓝 (-Complex.I * (t : ℂ))) := by
          apply Tendsto.mono_left _ nhdsWithin_le_nhds
          have : Continuous (fun ε : ℝ => (ε : ℂ) - Complex.I * (t : ℂ)) := by fun_prop
          convert this.tendsto 0 using 2
          simp
        exact hc.continuousAt.tendsto.comp hl
      · filter_upwards [hnormle] with ε hε
        intro k
        exact x4_below_le n q hq0 _ ‖x‖ δ W hδ (hxδ x hx) hε (k + 1)
  exact tendsto_nhds_unique h4 H

end OMA.S_mo_109443

namespace OMA.S_mo_109443

/-- REDUCTION: the full statement follows from conjunct 3 at `q = 1` and at `q < 1`. -/
lemma x4_reduction
    (H1 : ∀ n : ℕ, 0 < n → ∀ z : ℂ, 0 < z.re → ∀ x : Space n,
      poissonKernel n z ‖x‖ = (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 1 z ξ)
    (H2 : ∀ n : ℕ, 0 < n → ∀ q : ℝ, 0 < q → q < 1 → ∀ z : ℂ, 0 < z.re → ∀ x : Space n, x ≠ 0 →
      ∑' k : ℕ, radialTermBelow n q z ‖x‖ (k + 1) = (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ) :
    ∀ (n : ℕ), 0 < n → ∀ α : ℝ, 0 < α →
      let q := 2 * α
      (∀ z : ℂ, 0 < z.re → ∀ x : Space n, q < 1 → x ≠ 0 →
        Summable (fun k : ℕ => radialTermBelow n q z ‖x‖ (k + 1))) ∧
      (∀ z : ℂ, 0 < z.re → ∀ x : Space n, 1 < q →
        Summable (fun k : ℕ => radialTermAbove n q z ‖x‖ k)) ∧
      (∀ z : ℂ, 0 < z.re → ∀ x : Space n, (1 ≤ q ∨ x ≠ 0) →
        explicitKernel n q z ‖x‖ =
          (1 / (2 * Real.pi) ^ n : ℝ) *
            ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ) ∧
      (∀ (t : ℝ) (φ : 𝓢(Space n, ℂ)),
        Tendsto (fun ε : ℝ => ∫ x : Space n,
          explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x)
          (𝓝[Ioi 0] 0) (𝓝 (boundaryPair q t φ))) ∧
      (∀ (t : ℝ), t ≠ 0 → ∀ (φ : 𝓢(Space n, ℂ)), HasCompactSupport φ →
        q ≠ 1 → (q < 1 → 0 ∉ tsupport φ) →
          boundaryPair q t φ = ∫ x : Space n,
            explicitKernel n q (-Complex.I * (t : ℂ)) ‖x‖ * φ x) := by
  intro n hn α hα q
  have hq0 : 0 < q := by simp only [q]; linarith
  have c3 : ∀ z : ℂ, 0 < z.re → ∀ x : Space n, (1 ≤ q ∨ x ≠ 0) →
      explicitKernel n q z ‖x‖ = (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ := by
    intro z hz x hx
    rcases lt_trichotomy q 1 with h | h | h
    · have hx' : x ≠ 0 := hx.resolve_left (not_le.2 h)
      simp only [explicitKernel, if_pos h]
      exact H2 n hn q hq0 h z hz x hx'
    · simp only [explicitKernel, h, lt_irrefl, if_false, if_true]
      exact H1 n hn z hz x
    · simp only [explicitKernel, if_neg (not_lt.2 h.le), if_neg h.ne']
      exact x4_conj3_above hn q h z hz x
  have c4 : ∀ (t : ℝ) (φ : 𝓢(Space n, ℂ)),
      Tendsto (fun ε : ℝ => ∫ x : Space n,
        explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x)
        (𝓝[Ioi 0] 0) (𝓝 (boundaryPair q t φ)) :=
    fun t φ => x4_conj4 hn q hq0 (fun z hz x hx => c3 z hz x (Or.inr hx)) t φ
  refine ⟨?_, ?_, c3, c4, ?_⟩
  · intro z _ x hq hx
    exact x3_below_summable n hn q hq0 hq z ‖x‖ (norm_pos_iff.2 hx)
  · intro z hz x hq
    exact x3_above_summable n hn q hq z hz ‖x‖
  · intro t ht φ hφ hq1 hq0φ
    rcases lt_or_gt_of_ne hq1 with h | h
    · exact x4_conj5_below hn q hq0 h t ht φ (hq0φ h) (c4 t φ)
    · exact x4_conj5_above hn q h t ht φ hφ (c4 t φ)

end OMA.S_mo_109443
namespace OMA.S_mo_109443

lemma x5_choose_succ (b : ℝ) (m : ℕ) :
    Ring.choose b (m + 1) = Ring.choose b m * (b - m) / (m + 1) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    Nat.factorial_succ]
  simp only [smul_eq_mul, pow_one, nsmul_eq_mul]
  push_cast
  have h1 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma x5_chooseNeg (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Ring.choose (-a) k * (-1) ^ k * (k.factorial : ℝ) * Real.Gamma a = Real.Gamma (k + a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [x5_choose_succ, Nat.factorial_succ]
    have : ((k + 1 : ℕ) : ℝ) + a = (k + a) + 1 := by push_cast; ring
    rw [this, Real.Gamma_add_one (by positivity), ← ih]
    push_cast
    have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- `Σ Γ(k+a)/k! (-w)^k = Γ(a)(1+w)^{-a}` -/
lemma x5_binom (a : ℝ) (ha : 0 < a) (w : ℝ) (hw : |w| < 1) :
    HasSum (fun k : ℕ => Real.Gamma (k + a) / (k.factorial : ℝ) * (-w) ^ k)
      (Real.Gamma a * (1 + w) ^ (-a)) := by
  have H := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -a)).hasSum
    (y := w) (by simpa [edist_dist, Real.dist_eq] using hw)
  simp only [zero_add, binomialSeries_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul] at H
  have H2 := H.mul_left (Real.Gamma a)
  have e : (fun k : ℕ => Real.Gamma (k + a) / (k.factorial : ℝ) * (-w) ^ k) =
      fun k => Real.Gamma a * (Ring.choose (-a) k * w ^ k) := by
    funext k
    rw [← x5_chooseNeg a ha k]
    have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have h1 : ((-1:ℝ) ^ k) * ((-1) ^ k) = 1 := by rw [← mul_pow]; norm_num
    rw [neg_pow w]
    calc Ring.choose (-a) k * (-1) ^ k * ↑k.factorial * Real.Gamma a / ↑k.factorial *
          ((-1) ^ k * w ^ k)
        = Real.Gamma a * (Ring.choose (-a) k * w ^ k) * ((-1:ℝ) ^ k * (-1) ^ k) := by
          field_simp
      _ = _ := by rw [h1, mul_one]
  rw [e]; exact H2

lemma x5_poisson_series (n : ℕ) (hn : 0 < n) (s r : ℝ) (hs : 0 < s) (hr : 0 ≤ r) (hrs : r < s) :
    HasSum (fun k => radialTermAbove n 1 (s : ℂ) r k) (poissonKernel n (s : ℂ) r) := by
  set a : ℝ := ((n:ℝ) + 1) / 2 with ha_def
  have ha : 0 < a := by positivity
  set w : ℝ := r ^ 2 / s ^ 2 with hw_def
  have hw0 : 0 ≤ w := by positivity
  have hw : |w| < 1 := by
    rw [abs_of_nonneg hw0, hw_def, div_lt_one (by positivity)]
    nlinarith
  have hB := (x5_binom a ha w hw).mul_left (Real.pi ^ (-a) * s ^ (-(n:ℝ)))
  have hPQ : Real.pi ^ a = Real.pi ^ ((n:ℝ) / 2) * √Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos, ha_def]; ring_nf
  have hP0 : 0 < Real.pi ^ ((n:ℝ) / 2) := by positivity
  have hQ0 : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hval : Real.pi ^ (-a) * s ^ (-(n:ℝ)) * (Real.Gamma a * (1 + w) ^ (-a)) =
      Real.Gamma a / Real.pi ^ a * s / (s ^ 2 + r ^ 2) ^ a := by
    have e1 : s ^ 2 + r ^ 2 = s ^ 2 * (1 + w) := by rw [hw_def]; field_simp
    have e2 : (s ^ 2) ^ a = s ^ n * s := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, ha_def,
        show (((2:ℕ):ℝ)) * (((n:ℝ) + 1) / 2) = (n:ℝ) + 1 by push_cast; ring,
        Real.rpow_add hs, Real.rpow_natCast, Real.rpow_one]
    rw [e1, Real.mul_rpow (by positivity) (by positivity), e2,
      Real.rpow_neg (by positivity : (0:ℝ) ≤ 1 + w), Real.rpow_neg hs.le,
      Real.rpow_neg Real.pi_pos.le, Real.rpow_natCast]
    have : 0 < (1 + w) ^ a := by positivity
    field_simp
  have hterm : ∀ k : ℕ, radialTermAbove n 1 (s : ℂ) r k =
      ((Real.pi ^ (-a) * s ^ (-(n:ℝ)) *
        (Real.Gamma (k + a) / (k.factorial : ℝ) * (-w) ^ k) : ℝ) : ℂ) := by
    intro k
    simp only [radialTermAbove]
    rw [show -(((((n:ℝ) + 2 * (k:ℝ)) / 1 : ℝ)) : ℂ) = ((-(((n:ℝ) + 2 * (k:ℝ)) / 1) : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_cpow hs.le, ← Complex.ofReal_mul]
    congr 1
    set t : ℝ := (n:ℝ) / 2 + k with ht
    have ht0 : 0 < t := by positivity
    have hdup := Real.Gamma_mul_Gamma_add_half t
    have e3 : 2 * t = ((n:ℝ) + 2 * (k:ℝ)) / 1 := by rw [ht]; ring
    have e4 : t + 1 / 2 = (k:ℝ) + a := by rw [ht, ha_def]; ring
    rw [e3, e4] at hdup
    have hE : (2:ℝ) ^ (1 - ((n:ℝ) + 2 * (k:ℝ)) / 1) * (2 ^ n * 4 ^ k) = 2 := by
      rw [show (4:ℝ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num, ← pow_add,
        ← Real.rpow_natCast, ← Real.rpow_add two_pos]
      push_cast; ring_nf; norm_num
    have hS : s ^ (-(((n:ℝ) + 2 * (k:ℝ)) / 1)) * (s ^ 2) ^ k = s ^ (-(n:ℝ)) := by
      rw [div_one, neg_add, Real.rpow_add hs, ← pow_mul,
        show (2 * (k:ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hs.le
          ((2 * k : ℕ) : ℝ), Real.rpow_natCast]
      have : 0 < s ^ (2 * k) := by positivity
      field_simp
    have hGt : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht0
    have hG2 : Real.Gamma (((n:ℝ) + 2 * (k:ℝ)) / 1) = Real.Gamma t * Real.Gamma ((k:ℝ) + a) /
        ((2:ℝ) ^ (1 - ((n:ℝ) + 2 * (k:ℝ)) / 1) * √Real.pi) := by
      rw [hdup]; field_simp
    rw [hG2, Real.rpow_neg Real.pi_pos.le, hPQ]
    have hE0 : 0 < (2:ℝ) ^ (1 - ((n:ℝ) + 2 * (k:ℝ)) / 1) := by positivity
    have hs0 : s ^ (-(((n:ℝ) + 2 * (k:ℝ)) / 1)) = s ^ (-(n:ℝ)) / (s ^ 2) ^ k := by
      rw [← hS]; field_simp
    rw [hs0, hw_def]
    have hkf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [neg_pow (r ^ 2 / s ^ 2), div_pow (-r ^ 2), neg_pow (r ^ 2)]
    generalize (2:ℝ) ^ (1 - ((n:ℝ) + 2 * (k:ℝ)) / 1) = E at hE hE0 ⊢
    generalize (4:ℝ) ^ k = F at hE ⊢
    have hF : F = 2 / (E * 2 ^ n) := by
      rw [eq_div_iff (by positivity)]; linear_combination hE
    rw [hF]
    have hs' : s ≠ 0 := hs.ne'
    have hss : s ^ (k * 2) * s⁻¹ ^ (k * 2) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hs', one_pow]
    field_simp
    ring_nf
    rw [mul_assoc, hss, mul_one]

  have hP : poissonKernel n (s : ℂ) r =
      ((Real.Gamma a / Real.pi ^ a * s / (s ^ 2 + r ^ 2) ^ a : ℝ) : ℂ) := by
    simp only [poissonKernel]
    rw [show (s:ℂ) ^ 2 + ((r ^ 2 : ℝ) : ℂ) = ((s ^ 2 + r ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity)]
    push_cast; ring
  rw [funext hterm, hP, Complex.hasSum_ofReal, ← hval]
  exact hB

end OMA.S_mo_109443
namespace OMA.S_mo_109443

lemma x5_T1_summable (n : ℕ) (hn : 0 < n) (K b : ℝ) (hK : 0 ≤ K) (hb : 0 < b) (hKb : K < b) :
    Summable (fun m : ℕ => K ^ m / (m.factorial : ℝ) *
      (b ^ (-(((m:ℝ) + n) / 1)) * Real.Gamma (((m:ℝ) + n) / 1) / 1)) := by
  rcases hK.eq_or_lt with h | hK0
  · subst h
    apply summable_of_ne_finset_zero (s := {0})
    intro m hm
    have : m ≠ 0 := by simpa using hm
    simp [zero_pow this]
  set f : ℕ → ℝ := fun m => K ^ m / (m.factorial : ℝ) *
      (b ^ (-(((m:ℝ) + n) / 1)) * Real.Gamma (((m:ℝ) + n) / 1) / 1) with hf
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hpos : ∀ m, 0 < f m := by
    intro m
    simp only [hf]
    have : 0 < Real.Gamma (((m:ℝ) + n) / 1) := Real.Gamma_pos_of_pos (by positivity)
    have : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    positivity
  have hrec : ∀ m : ℕ, f (m + 1) = f m * (K / b * (1 + ((n:ℝ) - 1) / ((m:ℝ) + 1))) := by
    intro m
    simp only [hf, div_one]
    have hmn : 0 < (m:ℝ) + n := by positivity
    rw [show ((m + 1 : ℕ) : ℝ) + n = ((m:ℝ) + n) + 1 by push_cast; ring,
      Real.Gamma_add_one hmn.ne', neg_add, Real.rpow_add hb, Real.rpow_neg_one, pow_succ,
      Nat.factorial_succ]
    have : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    push_cast
    field_simp
    ring
  apply summable_of_ratio_test_tendsto_lt_one (l := K / b) ((div_lt_one hb).2 hKb)
    (Eventually.of_forall fun m => (hpos m).ne')
  have e : (fun m => ‖f (m + 1)‖ / ‖f m‖) = fun m : ℕ => K / b * (1 + ((n:ℝ) - 1) / ((m:ℝ) + 1)) := by
    funext m
    rw [Real.norm_of_nonneg (hpos _).le, Real.norm_of_nonneg (hpos _).le, hrec,
      mul_div_cancel_left₀ _ (hpos m).ne']
  rw [e]
  have h0 : Tendsto (fun m : ℕ => ((n:ℝ) - 1) / ((m:ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat ((n:ℝ) - 1)).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  simpa using (h0.const_add 1).const_mul (K / b)

lemma x5_expand1 {n : ℕ} (hn : 0 < n) (q : ℝ) (hq : q = 1) (z : ℂ) (hz : 0 < z.re) (c : ℂ)
    (x : Space n) (hcx : ‖c‖ * ‖x‖ < z.re) :
    ∫ ξ : Space n, Complex.exp (c * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) * Complex.exp (-z * ((‖ξ‖ ^ q : ℝ) : ℂ)) =
      ∑' m : ℕ, c ^ m / (m.factorial : ℂ) * (x4S n m x *
        (((Real.Gamma (((m:ℝ) + n) / q) / q : ℝ) : ℂ) * z ^ (-((((m:ℝ) + n) / q : ℝ) : ℂ)))) := by
  have hq0 : 0 < q := by rw [hq]; norm_num
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  set b := z.re with hbdef
  set V : ℝ := (volume (Metric.ball (0 : Space n) 1)).toReal with hV
  set F : ℕ → Space n → ℂ := fun m ξ => c ^ m / (m.factorial : ℂ) *
    (((⟪x, ξ⟫_ℝ : ℝ) : ℂ) ^ m * Complex.exp (-z * ((‖ξ‖ ^ q : ℝ) : ℂ))) with hF
  have hsum : ∀ ξ : Space n, Complex.exp (c * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
      Complex.exp (-z * ((‖ξ‖ ^ q : ℝ) : ℂ)) = ∑' m, F m ξ := by
    intro ξ
    rw [x4_cexp_tsum, ← tsum_mul_right]
    congr 1; ext m
    simp only [hF]; rw [mul_pow]; ring
  have hFcont : ∀ m, Continuous (F m) := by
    intro m
    have := x4_cont_g (n := n) q hq0 z
    simp only [hF]
    have hi : Continuous (fun ξ : Space n => ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)
    fun_prop
  have hFle : ∀ m ξ, ‖F m ξ‖ ≤ ‖c‖ ^ m / (m.factorial : ℝ) * ‖x‖ ^ m *
      (‖ξ‖ ^ m * Real.exp (-b * ‖ξ‖ ^ q)) := by
    intro m ξ
    simp only [hF]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, x4_norm_g,
      Complex.norm_natCast, Real.norm_eq_abs]
    have h1 : |⟪x, ξ⟫_ℝ| ^ m ≤ (‖x‖ * ‖ξ‖) ^ m :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) m
    rw [mul_pow] at h1
    have : 0 ≤ ‖c‖ ^ m / (m.factorial : ℝ) := by positivity
    calc ‖c‖ ^ m / (m.factorial : ℝ) * (|⟪x, ξ⟫_ℝ| ^ m * Real.exp (-z.re * ‖ξ‖ ^ q))
        ≤ ‖c‖ ^ m / (m.factorial : ℝ) * ((‖x‖ ^ m * ‖ξ‖ ^ m) * Real.exp (-z.re * ‖ξ‖ ^ q)) := by
          gcongr
      _ = _ := by rw [hbdef]; ring
  have hFint : ∀ m, Integrable (F m) := by
    intro m
    refine Integrable.mono' (((x4_bound_int hn m b q hz hq0).1).const_mul
      (‖c‖ ^ m / (m.factorial : ℝ) * ‖x‖ ^ m)) (hFcont m).aestronglyMeasurable ?_
    exact Eventually.of_forall (hFle m)
  have hFsum : Summable (fun m => ∫ ξ, ‖F m ξ‖) := by
    have hT := hq ▸ x5_T1_summable n hn (‖c‖ * ‖x‖) b (by positivity) hz hcx
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg (fun ξ => norm_nonneg _)) ?_
      (hT.mul_left (n * V))
    intro m
    calc ∫ ξ, ‖F m ξ‖ ≤ ∫ ξ, ‖c‖ ^ m / (m.factorial : ℝ) * ‖x‖ ^ m *
          (‖ξ‖ ^ m * Real.exp (-b * ‖ξ‖ ^ q)) :=
          integral_mono (hFint m).norm (((x4_bound_int hn m b q hz hq0).1).const_mul _) (hFle m)
      _ = _ := by
          rw [integral_const_mul, (x4_bound_int hn m b q hz hq0).2, mul_pow]
          ring
  rw [show (fun ξ : Space n => Complex.exp (c * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
      Complex.exp (-z * ((‖ξ‖ ^ q : ℝ) : ℂ))) = fun ξ => ∑' m, F m ξ from funext hsum,
    ← integral_tsum_of_summable_integral_norm hFint hFsum]
  congr 1; ext m
  simp only [hF]
  rw [integral_const_mul, x4_moment hn m x (fun y => Complex.exp (-z * ((y ^ q : ℝ) : ℂ)))]
  congr 2
  rw [← x4_radial_int ((m:ℝ) + n) q (by positivity) hq0 z hz]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  have hy' : (0:ℝ) < y := hy
  congr 2
  rw [show (m:ℝ) + n - 1 = ((m + (n - 1) : ℕ) : ℝ) by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_natCast]

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x5_conj3_one_real {n : ℕ} (hn : 0 < n) (x : Space n) (s : ℝ) (hs : ‖x‖ < s) :
    poissonKernel n (s : ℂ) ‖x‖ =
      (1 / (2 * Real.pi) ^ n : ℝ) * ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 1 (s : ℂ) ξ := by
  have hs0 : 0 < s := (norm_nonneg x).trans_lt hs
  have hz : 0 < (s : ℂ).re := by simpa using hs0
  have hP := x5_poisson_series n hn s ‖x‖ hs0 (norm_nonneg _) hs
  rw [← hP.tsum_eq]
  have hexp := x5_expand1 hn 1 rfl (s : ℂ) hz Complex.I x (by simpa using hs)
  have e0 : (fun ξ : Space n => inversePhase x ξ * dampedMultiplier 1 (s : ℂ) ξ) =
      fun ξ => Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
        Complex.exp (-(s : ℂ) * ((‖ξ‖ ^ (1:ℝ) : ℝ) : ℂ)) := rfl
  rw [e0, hexp]
  set z : ℂ := (s : ℂ) with hzdef
  set G : ℕ → ℂ := fun m => Complex.I ^ m / (m.factorial : ℂ) * (x4S n m x *
        (((Real.Gamma (((m:ℝ) + n) / 1) / 1 : ℝ) : ℂ) * z ^ (-((((m:ℝ) + n) / 1 : ℝ) : ℂ))))
    with hGdef
  have hH : HasSum (fun m => ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) * G m)
      (∑' k, radialTermAbove n 1 z ‖x‖ k) := by
    rw [← add_zero (∑' k, radialTermAbove n 1 z ‖x‖ k)]
    apply HasSum.even_add_odd
    · have hs := hP.summable.hasSum
      convert hs using 1
      funext k
      simp only [hGdef, radialTermAbove]
      rw [x4_S_even hn x k]
      have hA : (((2 * k : ℕ) : ℝ) + n) / 1 = ((n:ℝ) + 2 * (k:ℝ)) / 1 := by push_cast; ring
      rw [hA, pow_mul, Complex.I_sq]
      have hG : 0 < Real.Gamma ((n:ℝ) / 2 + k) := Real.Gamma_pos_of_pos (by positivity)
      have hP : Real.pi ^ n = Real.pi ^ ((n:ℝ) / 2) * Real.pi ^ ((n:ℝ) / 2) := by
        rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_natCast]; ring_nf
      have hP0 : 0 < Real.pi ^ ((n:ℝ) / 2) := by positivity
      have hf : (0:ℝ) < (2 * k).factorial := by exact_mod_cast Nat.factorial_pos _
      have hk : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
      rw [show ((2 * k).factorial : ℂ) = (((2 * k).factorial : ℝ) : ℂ) by push_cast; rfl,
        show ((-1 : ℂ)) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [show ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) * ((((-1:ℝ) ^ k : ℝ) : ℂ) /
          (((2 * k).factorial : ℝ) : ℂ)) = ((1 / (2 * Real.pi) ^ n * ((-1:ℝ) ^ k /
          ((2 * k).factorial : ℝ)) : ℝ) : ℂ) by push_cast; ring]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      rw [mul_pow, hP, show (-‖x‖ ^ 2 / 4) ^ k = (-1:ℝ) ^ k * (‖x‖ ^ 2 / 4) ^ k by
        rw [← mul_pow]; ring_nf]
      field_simp
    · convert hasSum_zero with k
      simp [hGdef, x4_S_odd hn x k]
  rw [← hH.tsum_eq, tsum_mul_left]

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x5_slit (z : ℂ) (hz : 0 < z.re) (r : ℝ) : z ^ 2 + ((r ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hy : z.im = 0
  · left
    simp only [Complex.add_re, Complex.ofReal_re, sq, Complex.mul_re, hy]
    nlinarith
  · right
    simp only [Complex.add_im, Complex.ofReal_im, sq, Complex.mul_im]
    intro h
    apply hy
    have : 2 * z.re * z.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact h1

lemma x5_poisson_diff (n : ℕ) (r : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ => poissonKernel n z r) {w : ℂ | 0 < w.re} := by
  intro w hw
  have hw' : 0 < w.re := hw
  apply DifferentiableAt.differentiableWithinAt
  simp only [poissonKernel]
  have hs := x5_slit w hw' r
  apply DifferentiableAt.div
  · fun_prop
  · exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z ^ 2 + ((r ^ 2 : ℝ) : ℂ)) w).cpow
      (differentiableAt_const _) hs
  · rw [Ne, Complex.cpow_eq_zero_iff]
    push Not
    intro h
    exact absurd h (Complex.slitPlane_ne_zero hs)

lemma x5_ft_diff {n : ℕ} (hn : 0 < n) (x : Space n) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 1 z ξ)
      {w : ℂ | 0 < w.re} := by
  intro w0 hw0
  have hw0' : 0 < w0.re := hw0
  apply DifferentiableAt.differentiableWithinAt
  set d := w0.re / 2 with hd
  have hdpos : 0 < d := by positivity
  have hcont : ∀ w : ℂ, Continuous (fun ξ : Space n => inversePhase x ξ * dampedMultiplier 1 w ξ) := by
    intro w
    have h1 := x4_cont_g (n := n) 1 one_pos w
    have h2 : Continuous (fun ξ : Space n => inversePhase x ξ) := by
      simp only [inversePhase]
      have : Continuous (fun ξ : Space n => ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)
      fun_prop
    exact h2.mul h1
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (Space n))) (x₀ := w0) (s := Metric.ball w0 d)
    (F := fun w ξ => inversePhase x ξ * dampedMultiplier 1 w ξ)
    (F' := fun w ξ => inversePhase x ξ * (-((‖ξ‖ ^ (1:ℝ) : ℝ) : ℂ) * dampedMultiplier 1 w ξ))
    (bound := fun ξ => ‖ξ‖ ^ 1 * Real.exp (-d * ‖ξ‖ ^ (1:ℝ)))
    (Metric.ball_mem_nhds _ hdpos)
    (Eventually.of_forall (fun w => (hcont w).aestronglyMeasurable))
    ?_ ?_ ?_ (x4_bound_int hn 1 d 1 hdpos one_pos).1 ?_
  · exact key.2.differentiableAt
  · refine Integrable.mono' (by simpa using (x4_bound_int hn 0 w0.re 1 hw0' one_pos).1)
      (hcont w0).aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [norm_mul, x4_norm_phase, one_mul]
    simp only [dampedMultiplier]
    rw [x4_norm_g, Real.rpow_one]
    simp
  · have h1 := x4_cont_g (n := n) 1 one_pos w0
    have h2 : Continuous (fun ξ : Space n => inversePhase x ξ) := by
      simp only [inversePhase]
      have : Continuous (fun ξ : Space n => ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)
      fun_prop
    have h3 : Continuous (fun ξ : Space n => ((‖ξ‖ ^ (1:ℝ) : ℝ) : ℂ)) := by
      simp only [Real.rpow_one]; fun_prop
    exact (h2.mul (h3.neg.mul h1)).aestronglyMeasurable
  · filter_upwards with ξ
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre : d < w.re := by
      have := Complex.abs_re_le_norm (w - w0)
      rw [Complex.sub_re] at this
      have := (abs_lt.1 (this.trans_lt hw)).1
      linarith
    rw [norm_mul, x4_norm_phase, one_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [dampedMultiplier]
    rw [x4_norm_g, pow_one, Real.rpow_one]
    gcongr
  · filter_upwards with ξ
    intro w _
    simp only [dampedMultiplier]
    have h1 : HasDerivAt (fun y : ℂ => -y * (((‖ξ‖ ^ (1:ℝ) : ℝ)) : ℂ))
        (-(((‖ξ‖ ^ (1:ℝ) : ℝ)) : ℂ)) w := by
      simpa using ((hasDerivAt_id w).neg.mul_const ((((‖ξ‖ ^ (1:ℝ) : ℝ)) : ℂ)))
    exact (h1.cexp.const_mul (inversePhase x ξ)).congr_deriv (by ring)

lemma x5_H1 (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : 0 < z.re) (x : Space n) :
    poissonKernel n z ‖x‖ = (1 / (2 * Real.pi) ^ n : ℝ) *
      ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 1 z ξ := by
  set U : Set ℂ := {w | 0 < w.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdiffR : DifferentiableOn ℂ (fun w : ℂ => ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
      ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 1 w ξ) U :=
    (x5_ft_diff hn x).const_mul _
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  set z0 : ℂ := ((‖x‖ + 1 : ℝ) : ℂ) with hz0
  have hz0U : z0 ∈ U := by
    simp only [hU, hz0, Set.mem_setOf_eq, Complex.ofReal_re]; positivity
  have heq := ((x5_poisson_diff n ‖x‖).analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
    (hdiffR.analyticOnNhd hUo) hpre hz0U ?_
  · exact heq hz
  have ht : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[>] (‖x‖ + 1)) (𝓝[≠] z0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_ofReal.tendsto' _ _ (by simp [hz0])).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [mem_compl_iff, mem_singleton_iff, hz0]
      intro h
      have := Complex.ofReal_injective h
      linarith [show ‖x‖ + 1 < y from hy]
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : ‖x‖ + 1 < y := hy
  exact x5_conj3_one_real hn x y (by linarith)

end OMA.S_mo_109443

namespace OMA.S_mo_109443

noncomputable def x6A (z α : ℝ) (s : ℂ) : ℂ := Complex.exp (-(z:ℂ) * Complex.exp ((α:ℂ) * s))

noncomputable def x6psi (z α u : ℝ) : ℝ :=
  Real.exp (-z * u ^ α * Real.cos (Real.pi * α)) * Real.sin (z * u ^ α * Real.sin (Real.pi * α))

noncomputable def x6Phi (z α lam : ℝ) (s : ℂ) : ℂ :=
  dslope (x6A z α) (Real.log lam : ℂ) s / dslope Complex.exp (Real.log lam : ℂ) s * Complex.exp s

noncomputable def x6G (z α lam : ℝ) (s : ℂ) : ℂ :=
  (x6A z α s - x6A z α (Real.log lam : ℂ)) * Complex.exp s / (Complex.exp s - lam)

lemma x6_normA (z α : ℝ) (s : ℂ) :
    ‖x6A z α s‖ = Real.exp (-z * (Real.exp (α * s.re) * Real.cos (α * s.im))) := by
  simp only [x6A, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.exp_re, Complex.mul_im]

lemma x6_cos_ge (α y : ℝ) (hα0 : 0 < α) (hα : α < 1 / 2) (hy : |y| ≤ Real.pi) :
    Real.cos (Real.pi * α) ≤ Real.cos (α * y) := by
  rw [← Real.cos_abs (α * y)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [Real.pi_pos])
  rw [abs_mul, abs_of_pos hα0]
  nlinarith

lemma x6_cpos (α : ℝ) (hα0 : 0 < α) (hα : α < 1 / 2) : 0 < Real.cos (Real.pi * α) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

lemma x6_normA_le (z α : ℝ) (hz : 0 < z) (hα0 : 0 < α) (hα : α < 1 / 2) (s : ℂ)
    (hs : |s.im| ≤ Real.pi) :
    ‖x6A z α s‖ ≤ Real.exp (-z * Real.cos (Real.pi * α) * Real.exp (α * s.re)) := by
  rw [x6_normA]
  apply Real.exp_le_exp.2
  have h1 := x6_cos_ge α s.im hα0 hα hs
  have h2 : 0 < Real.exp (α * s.re) := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt (mul_pos hz h2))]

lemma x6_normA_le_one (z α : ℝ) (hz : 0 < z) (hα0 : 0 < α) (hα : α < 1 / 2) (s : ℂ)
    (hs : |s.im| ≤ Real.pi) : ‖x6A z α s‖ ≤ 1 := by
  refine (x6_normA_le z α hz hα0 hα s hs).trans ?_
  rw [Real.exp_le_one_iff]
  have := x6_cpos α hα0 hα
  have h2 : 0 < Real.exp (α * s.re) := Real.exp_pos _
  have : 0 < z * Real.cos (Real.pi * α) * Real.exp (α * s.re) := by positivity
  linarith

lemma x6_exp_log (lam : ℝ) (hl : 0 < lam) : Complex.exp (Real.log lam : ℂ) = lam := by
  rw [← Complex.ofReal_exp, Real.exp_log hl]

lemma x6_Phi_eq (z α lam : ℝ) (hl : 0 < lam) (s : ℂ) (hs : s ≠ (Real.log lam : ℂ)) :
    x6Phi z α lam s = x6G z α lam s := by
  simp only [x6Phi, x6G, dslope_of_ne _ hs, slope_def_field]
  have hd : s - ↑(Real.log lam) ≠ 0 := sub_ne_zero.2 hs
  rw [x6_exp_log lam hl]
  by_cases h : Complex.exp s - lam = 0
  · simp [h]
  · field_simp

lemma x6_dslope_exp_ne (lam : ℝ) (hl : 0 < lam) (s : ℂ) (hs : |s.im| ≤ Real.pi) :
    dslope Complex.exp (Real.log lam : ℂ) s ≠ 0 := by
  by_cases h : s = ↑(Real.log lam)
  · subst h; rw [dslope_same, Complex.deriv_exp]; exact Complex.exp_ne_zero _
  · rw [dslope_of_ne _ h, slope_def_field]
    apply div_ne_zero _ (sub_ne_zero.2 h)
    intro he
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int] at he
    obtain ⟨m, hm⟩ := he
    have him := congrArg Complex.im hm
    simp at him
    have hm0 : m = 0 := by
      rw [him] at hs
      by_contra hm0
      have h1 : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos] at hs
      norm_num at hs
      nlinarith [Real.pi_pos]
    subst hm0
    simp at hm
    exact h hm

lemma x6_Phi_diff (z α lam : ℝ) (hl : 0 < lam) (R : ℝ) :
    DifferentiableOn ℂ (x6Phi z α lam) ([[(-R), R]] ×ℂ [[(-Real.pi), Real.pi]]) := by
  have hA : DifferentiableOn ℂ (dslope (x6A z α) (Real.log lam : ℂ)) univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).2 (by
      unfold x6A
      exact (by fun_prop : Differentiable ℂ fun s : ℂ =>
        Complex.exp (-(z:ℂ) * Complex.exp ((α:ℂ) * s))).differentiableOn)
  have hE : DifferentiableOn ℂ (dslope Complex.exp (Real.log lam : ℂ)) univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).2 Complex.differentiable_exp.differentiableOn
  intro s hs
  have him : |s.im| ≤ Real.pi := by
    have := hs.2
    simp only [Set.mem_preimage, Set.uIcc_of_le (neg_le_self Real.pi_pos.le)] at this
    exact abs_le.2 this
  apply DifferentiableAt.differentiableWithinAt
  unfold x6Phi
  exact ((hA.differentiableAt Filter.univ_mem).div (hE.differentiableAt Filter.univ_mem)
    (x6_dslope_exp_ne lam hl s him)).mul Complex.differentiable_exp.differentiableAt

lemma x6_A_line (z α x c : ℝ) :
    x6A z α ((x : ℂ) + (c : ℂ) * Complex.I) =
      (Real.exp (-z * Real.exp (α * x) * Real.cos (α * c)) : ℂ) *
        ((Real.cos (z * Real.exp (α * x) * Real.sin (α * c)) : ℂ) -
          (Real.sin (z * Real.exp (α * x) * Real.sin (α * c)) : ℂ) * Complex.I) := by
  have h1 : (α:ℂ) * ((x:ℂ) + (c:ℂ) * Complex.I) = ((α*x:ℝ):ℂ) + ((α*c:ℝ):ℂ) * Complex.I := by
    push_cast; ring
  have h2 : Complex.exp (((α*x:ℝ):ℂ) + ((α*c:ℝ):ℂ) * Complex.I) = ((Real.exp (α*x) : ℝ):ℂ) *
      (((Real.cos (α*c)):ℝ) + ((Real.sin (α*c)):ℝ) * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have h3 : -(z:ℂ) * (((Real.exp (α*x) : ℝ):ℂ) *
      (((Real.cos (α*c)):ℝ) + ((Real.sin (α*c)):ℝ) * Complex.I)) =
      ((-z * Real.exp (α * x) * Real.cos (α * c) : ℝ) : ℂ) +
        ((-(z * Real.exp (α * x) * Real.sin (α * c)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [x6A, h1, h2, h3, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

lemma x6_exp_line (x : ℝ) : Complex.exp ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) = -(Real.exp x : ℂ) ∧
    Complex.exp ((x : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I) = -(Real.exp x : ℂ) := by
  constructor
  · rw [Complex.exp_add, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
      Complex.ofReal_exp]; simp
  · rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_exp]; simp

lemma x6_horiz (z α lam : ℝ) (hl : 0 < lam) (x : ℝ) :
    x6Phi z α lam ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) -
      x6Phi z α lam ((x : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I) =
      2 * Complex.I * ((x6psi z α (Real.exp x) * Real.exp x / (Real.exp x + lam) : ℝ) : ℂ) := by
  have hne : ∀ c : ℝ, c ≠ 0 → (x : ℂ) + (c : ℂ) * Complex.I ≠ (Real.log lam : ℂ) := by
    intro c hc h
    have := congrArg Complex.im h
    simp at this
    exact hc this
  rw [x6_Phi_eq z α lam hl _ (hne _ (by simp [Real.pi_ne_zero])),
    x6_Phi_eq z α lam hl _ (hne _ Real.pi_ne_zero)]
  simp only [x6G]
  rw [(x6_exp_line x).1, (x6_exp_line x).2, x6_A_line, x6_A_line]
  have hden : (-(Real.exp x : ℂ) - lam) ≠ 0 := by
    rw [show (-(Real.exp x : ℂ) - lam) = ((-(Real.exp x + lam) : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (by have := Real.exp_pos x; linarith : -(Real.exp x + lam) ≠ 0)
  have hden' : ((Real.exp x + lam : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by have := Real.exp_pos x; linarith : (Real.exp x + lam) ≠ 0)
  simp only [x6psi]
  rw [← Real.exp_mul, mul_comm x α, mul_comm Real.pi α]
  simp only [mul_neg, Real.cos_neg, Real.sin_neg]
  push_cast
  rw [show (-Complex.exp (x:ℂ) - (lam:ℂ)) = -(Complex.exp (x:ℂ) + lam) by ring, div_neg,
    div_neg]
  ring

lemma x6_ne_s0 (lam : ℝ) (hl : 0 < lam) (s : ℂ) (h : Real.exp s.re ≠ lam) :
    s ≠ (Real.log lam : ℂ) := by
  intro hs
  apply h
  rw [hs, Complex.ofReal_re, Real.exp_log hl]

lemma x6_right_bound (z α lam : ℝ) (hz : 0 < z) (hα0 : 0 < α) (hα : α < 1 / 2) (hl : 0 < lam)
    (R : ℝ) (hR : 2 * lam ≤ Real.exp R) (y : ℝ) (hy : |y| ≤ Real.pi) :
    ‖x6Phi z α lam ((R : ℂ) + (y : ℂ) * Complex.I) + x6A z α (Real.log lam : ℂ)‖ ≤
      2 * (Real.exp (-z * Real.cos (Real.pi * α) * Real.exp (α * R)) +
        ‖x6A z α (Real.log lam : ℂ)‖ * lam * Real.exp (-R)) := by
  set s : ℂ := (R : ℂ) + (y : ℂ) * Complex.I with hs
  have hsre : s.re = R := by simp [hs]
  have hsim : s.im = y := by simp [hs]
  have heR := Real.exp_pos R
  rw [x6_Phi_eq z α lam hl s (x6_ne_s0 lam hl s (by rw [hsre]; linarith))]
  set A0 := x6A z α (Real.log lam : ℂ)
  have hes : ‖Complex.exp s‖ = Real.exp R := by rw [Complex.norm_exp, hsre]
  have hD : Real.exp R / 2 ≤ ‖Complex.exp s - lam‖ := by
    have := norm_sub_norm_le (Complex.exp s) (lam : ℂ)
    rw [hes, Complex.norm_real, Real.norm_of_nonneg hl.le] at this
    linarith
  have hDpos : 0 < ‖Complex.exp s - lam‖ := lt_of_lt_of_le (by positivity) hD
  have hD0 : Complex.exp s - lam ≠ 0 := norm_pos_iff.1 hDpos
  have heq : x6G z α lam s + A0 = (x6A z α s * Complex.exp s - A0 * lam) / (Complex.exp s - lam) := by
    simp only [x6G]
    field_simp
    ring
  rw [heq, norm_div]
  have hN : ‖x6A z α s * Complex.exp s - A0 * lam‖ ≤ ‖x6A z α s‖ * Real.exp R + ‖A0‖ * lam := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hes, Complex.norm_real, Real.norm_of_nonneg hl.le]
  have hAs := x6_normA_le z α hz hα0 hα s (by rw [hsim]; exact hy)
  rw [hsre] at hAs
  rw [div_le_iff₀ hDpos]
  calc ‖x6A z α s * Complex.exp s - A0 * lam‖ ≤ ‖x6A z α s‖ * Real.exp R + ‖A0‖ * lam := hN
    _ ≤ Real.exp (-z * Real.cos (Real.pi * α) * Real.exp (α * R)) * Real.exp R + ‖A0‖ * lam := by
        gcongr
    _ = 2 * (Real.exp (-z * Real.cos (Real.pi * α) * Real.exp (α * R)) +
          ‖A0‖ * lam * Real.exp (-R)) * (Real.exp R / 2) := by
        rw [Real.exp_neg]; field_simp
    _ ≤ _ := by gcongr

lemma x6_left_bound (z α lam : ℝ) (hz : 0 < z) (hα0 : 0 < α) (hα : α < 1 / 2) (hl : 0 < lam)
    (R : ℝ) (hR : 2 * Real.exp (-R) ≤ lam) (y : ℝ) (hy : |y| ≤ Real.pi) :
    ‖x6Phi z α lam (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      2 * (1 + ‖x6A z α (Real.log lam : ℂ)‖) * Real.exp (-R) / lam := by
  set s : ℂ := ((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I with hs
  have hsre : s.re = -R := by simp [hs]
  have hsim : s.im = y := by simp [hs]
  have heR := Real.exp_pos (-R)
  rw [x6_Phi_eq z α lam hl s (x6_ne_s0 lam hl s (by rw [hsre]; linarith))]
  set A0 := x6A z α (Real.log lam : ℂ)
  have hes : ‖Complex.exp s‖ = Real.exp (-R) := by rw [Complex.norm_exp, hsre]
  have hD : lam / 2 ≤ ‖Complex.exp s - lam‖ := by
    have := norm_sub_norm_le (lam : ℂ) (Complex.exp s)
    rw [hes, Complex.norm_real, Real.norm_of_nonneg hl.le, norm_sub_rev] at this
    linarith
  have hDpos : 0 < ‖Complex.exp s - lam‖ := lt_of_lt_of_le (by positivity) hD
  simp only [x6G]
  rw [norm_div, norm_mul, hes, div_le_iff₀ hDpos]
  have hAs := x6_normA_le_one z α hz hα0 hα s (by rw [hsim]; exact hy)
  have hN : ‖x6A z α s - A0‖ ≤ 1 + ‖A0‖ := (norm_sub_le _ _).trans (by linarith)
  calc ‖x6A z α s - A0‖ * Real.exp (-R) ≤ (1 + ‖A0‖) * Real.exp (-R) := by gcongr
    _ = 2 * (1 + ‖A0‖) * Real.exp (-R) / lam * (lam / 2) := by field_simp
    _ ≤ _ := by gcongr

lemma x6_contOn (z α lam : ℝ) (hl : 0 < lam) (R c : ℝ) (hc : c ∈ [[(-R), R]]) :
    ContinuousOn (fun y : ℝ => x6Phi z α lam ((c : ℂ) + (y : ℂ) * Complex.I))
      [[(-Real.pi), Real.pi]] := by
  refine (x6_Phi_diff z α lam hl R).continuousOn.comp (by fun_prop) ?_
  intro y hy
  exact Complex.mem_reProdIm.2 ⟨by simpa using hc, by simpa using hy⟩

lemma x6_contOn_h (z α lam : ℝ) (hl : 0 < lam) (R c : ℝ) (hc : c ∈ [[(-Real.pi), Real.pi]]) :
    ContinuousOn (fun x : ℝ => x6Phi z α lam ((x : ℂ) + (c : ℂ) * Complex.I)) [[(-R), R]] := by
  refine (x6_Phi_diff z α lam hl R).continuousOn.comp (by fun_prop) ?_
  intro x hx
  exact Complex.mem_reProdIm.2 ⟨by simpa using hx, by simpa using hc⟩

lemma x6_f_cont (z α lam : ℝ) (hα0 : 0 < α) (hl : 0 < lam) :
    Continuous (fun u : ℝ => x6psi z α u / (|u| + lam)) := by
  unfold x6psi
  have := Real.continuous_rpow_const hα0.le
  exact Continuous.div (by fun_prop) (by fun_prop) (fun u => by positivity)

lemma x6_f_bound (z α lam : ℝ) (hz : 0 < z) (hα0 : 0 < α) (hα : α < 1 / 2) (hl : 0 < lam)
    (u : ℝ) (hu : 0 < u) :
    ‖x6psi z α u / (|u| + lam)‖ ≤ Real.exp (-(z * Real.cos (Real.pi * α)) * u ^ α) / lam := by
  have hc := x6_cpos α hα0 hα
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < |u| + lam)]
  apply div_le_div₀ (by positivity) _ hl (by linarith [abs_nonneg u])
  unfold x6psi
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-z * u ^ α * Real.cos (Real.pi * α)) *
        |Real.sin (z * u ^ α * Real.sin (Real.pi * α))|
      ≤ Real.exp (-z * u ^ α * Real.cos (Real.pi * α)) * 1 := by
        gcongr; exact Real.abs_sin_le_one _
    _ = _ := by rw [mul_one]; congr 1; ring

lemma x6_f_int (z α lam : ℝ) (hz : 0 < z) (hα0 : 0 < α) (hα : α < 1 / 2) (hl : 0 < lam) :
    IntegrableOn (fun u : ℝ => x6psi z α u / (|u| + lam)) (Ioi 0) := by
  have hc := x6_cpos α hα0 hα
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := α)
    (b := z * Real.cos (Real.pi * α)) (by norm_num) hα0 (by positivity)
  refine Integrable.mono' (h.div_const lam) (x6_f_cont z α lam hα0 hl).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.rpow_zero, one_mul]
  exact x6_f_bound z α lam hz hα0 hα hl u hu

lemma x6_A0 (z α lam : ℝ) (hl : 0 < lam) :
    x6A z α (Real.log lam : ℂ) = (Real.exp (-z * lam ^ α) : ℂ) := by
  simp only [x6A]
  rw [Real.rpow_def_of_pos hl, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 2
  rw [mul_comm α]

lemma x6_stieltjes (z α lam : ℝ) (hz : 0 < z) (hα0 : 0 < α) (hα : α < 1 / 2) (hl : 0 < lam) :
    Real.exp (-z * lam ^ α) = (1 / Real.pi) * ∫ u in Ioi 0, x6psi z α u / (u + lam) := by
  set f : ℝ → ℝ := fun u => x6psi z α u / (|u| + lam) with hf
  set A0 := x6A z α (Real.log lam : ℂ) with hA0
  have hfc := x6_f_cont z α lam hα0 hl
  have hfi := x6_f_int z α lam hz hα0 hα hl
  set Linf := ∫ u in Ioi 0, f u with hLinf
  have hpi_mem : Real.pi ∈ [[(-Real.pi), Real.pi]] := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; constructor <;> linarith [Real.pi_pos]
  have hmpi_mem : -Real.pi ∈ [[(-Real.pi), Real.pi]] := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; constructor <;> linarith [Real.pi_pos]
  have hH : ∀ R : ℝ,
      (∫ x in (-R)..R, x6Phi z α lam ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)) -
        (∫ x in (-R)..R, x6Phi z α lam ((x : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I)) =
      2 * Complex.I * ((∫ u in Real.exp (-R)..Real.exp R, f u : ℝ) : ℂ) := by
    intro R
    rw [← intervalIntegral.integral_sub
      (x6_contOn_h z α lam hl R (-Real.pi) hmpi_mem).intervalIntegrable
      (x6_contOn_h z α lam hl R Real.pi hpi_mem).intervalIntegrable]
    simp_rw [x6_horiz z α lam hl]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    congr 2
    have := intervalIntegral.integral_comp_mul_deriv (a := -R) (b := R) (f := Real.exp)
      (f' := Real.exp) (g := f) (fun x _ => Real.hasDerivAt_exp x)
      Real.continuous_exp.continuousOn hfc
    rw [← this]
    congr 1
    funext x
    simp only [hf, Function.comp_apply, abs_of_pos (Real.exp_pos x)]
    ring
  have hrect : ∀ R : ℝ,
      2 * Complex.I * ((∫ u in Real.exp (-R)..Real.exp R, f u : ℝ) : ℂ) +
        Complex.I • (∫ y in (-Real.pi)..Real.pi, x6Phi z α lam ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y in (-Real.pi)..Real.pi,
          x6Phi z α lam (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro R
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (x6Phi z α lam)
      (⟨-R, -Real.pi⟩ : ℂ) ⟨R, Real.pi⟩ (x6_Phi_diff z α lam hl R)
    simp only at h
    rw [hH R] at h
    exact h
  -- horizontal limit
  have hL : Tendsto (fun R : ℝ => ∫ u in Real.exp (-R)..Real.exp R, f u) atTop (𝓝 Linf) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 hfi Real.tendsto_exp_atTop
    have h2 : Tendsto (fun R : ℝ => ∫ u in (0:ℝ)..Real.exp (-R), f u) atTop (𝓝 0) := by
      have he : Tendsto (fun R : ℝ => Real.exp (-R)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
      apply squeeze_zero_norm (a := fun R => (1 / lam) * |Real.exp (-R) - 0|)
      · intro R
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro u hu
        rw [Set.uIoc_of_le (Real.exp_pos _).le] at hu
        refine (x6_f_bound z α lam hz hα0 hα hl u hu.1).trans ?_
        have hc := x6_cpos α hα0 hα
        have h0 : 0 ≤ z * Real.cos (Real.pi * α) * u ^ α := by
          have : 0 ≤ u ^ α := Real.rpow_nonneg hu.1.le _
          positivity
        have : Real.exp (-(z * Real.cos (Real.pi * α)) * u ^ α) ≤ 1 := by
          rw [Real.exp_le_one_iff]; linarith
        have : Real.exp (-(z * Real.cos (Real.pi * α) * u ^ α)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; linarith
        rw [div_le_iff₀ hl]; field_simp; linarith
      · have := (he.sub_const 0).abs.const_mul (1 / lam)
        simpa using this
    have h3 := h1.sub h2
    rw [sub_zero] at h3
    refine h3.congr (fun R => ?_)
    rw [intervalIntegral.integral_interval_sub_left (hfc.intervalIntegrable _ _)
      (hfc.intervalIntegrable _ _)]
  -- right side
  have hβ : Tendsto (fun R : ℝ => 2 * (Real.exp (-z * Real.cos (Real.pi * α) * Real.exp (α * R)) +
      ‖A0‖ * lam * Real.exp (-R))) atTop (𝓝 0) := by
    have hc := x6_cpos α hα0 hα
    have e1 : Tendsto (fun R : ℝ => Real.exp (α * R)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hα0)
    have e2 : Tendsto (fun R : ℝ => Real.exp (-z * Real.cos (Real.pi * α) * Real.exp (α * R)))
        atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (e1.const_mul_atTop (by positivity : 0 < z * Real.cos (Real.pi * α)))
      refine this.congr (fun R => ?_)
      simp only [Function.comp_apply]; congr 1; ring
    have e3 := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (‖A0‖ * lam))
    have := ((e2.add e3).const_mul 2)
    simpa using this
  have hRight : Tendsto (fun R : ℝ =>
      ∫ y in (-Real.pi)..Real.pi, x6Phi z α lam ((R : ℂ) + (y : ℂ) * Complex.I)) atTop
      (𝓝 (-(((Real.pi - -Real.pi : ℝ)) : ℂ) * A0)) := by
    have hev : ∀ᶠ R : ℝ in atTop, 2 * lam ≤ Real.exp R :=
      Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2 * lam))
    have hsq : Tendsto (fun R : ℝ => ∫ y in (-Real.pi)..Real.pi,
        (x6Phi z α lam ((R : ℂ) + (y : ℂ) * Complex.I) + A0)) atTop (𝓝 0) := by
      apply squeeze_zero_norm' (a := fun R => 2 * (Real.exp (-z * Real.cos (Real.pi * α) *
        Real.exp (α * R)) + ‖A0‖ * lam * Real.exp (-R)) * |Real.pi - -Real.pi|)
      · filter_upwards [hev] with R hR
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro y hy
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hy
        exact x6_right_bound z α lam hz hα0 hα hl R hR y (abs_le.2 ⟨hy.1.le, hy.2⟩)
      · simpa using hβ.mul_const |Real.pi - -Real.pi|
    have hsplit : ∀ R : ℝ, ∫ y in (-Real.pi)..Real.pi,
        (x6Phi z α lam ((R : ℂ) + (y : ℂ) * Complex.I) + A0) =
        (∫ y in (-Real.pi)..Real.pi, x6Phi z α lam ((R : ℂ) + (y : ℂ) * Complex.I)) +
          ((Real.pi - -Real.pi : ℝ) : ℂ) * A0 := by
      intro R
      have hR : R ∈ [[(-R), R]] := by
        rcases le_total 0 R with h | h
        · rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith
        · rw [Set.uIcc_of_ge (by linarith)]; constructor <;> linarith
      rw [intervalIntegral.integral_add (x6_contOn z α lam hl R R hR).intervalIntegrable
        intervalIntegrable_const, intervalIntegral.integral_const, Complex.real_smul]
    have := (hsq.sub_const (((Real.pi - -Real.pi : ℝ) : ℂ) * A0))
    simp_rw [hsplit, add_sub_cancel_right] at this
    convert this using 2
    ring
  -- left side
  have hLeft : Tendsto (fun R : ℝ => ∫ y in (-Real.pi)..Real.pi,
      x6Phi z α lam (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    have hev : ∀ᶠ R : ℝ in atTop, 2 * Real.exp (-R) ≤ lam := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (by positivity : 0 < lam / 2))
      filter_upwards [this] with R hR; linarith
    apply squeeze_zero_norm' (a := fun R => 2 * (1 + ‖A0‖) * Real.exp (-R) / lam *
      |Real.pi - -Real.pi|)
    · filter_upwards [hev] with R hR
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hy
      exact x6_left_bound z α lam hz hα0 hα hl R hR y (abs_le.2 ⟨hy.1.le, hy.2⟩)
    · have := ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * (1 + ‖A0‖))).div_const lam).mul_const
        |Real.pi - -Real.pi|
      simpa using this
  have hlim := ((((Complex.continuous_ofReal.tendsto _).comp hL).const_mul (2 * Complex.I)).add
    (hRight.const_smul Complex.I)).sub (hLeft.const_smul Complex.I)
  have hzero : (2 * Complex.I * (Linf : ℂ) + Complex.I • (-(((Real.pi - -Real.pi : ℝ)) : ℂ) * A0)) -
      Complex.I • (0:ℂ) = 0 := by
    refine tendsto_nhds_unique hlim ?_
    refine tendsto_const_nhds.congr (fun R => ?_)
    exact (hrect R).symm
  rw [hA0, x6_A0 z α lam hl] at hzero
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hfin : ((Real.exp (-z * lam ^ α) : ℝ) : ℂ) = ((1 / Real.pi * Linf : ℝ) : ℂ) := by
    simp only [smul_eq_mul, mul_zero, sub_zero] at hzero
    generalize ((Real.exp (-z * lam ^ α) : ℝ) : ℂ) = E at hzero ⊢
    rw [show ((Real.pi - -Real.pi : ℝ) : ℂ) = 2 * (Real.pi:ℂ) by push_cast; ring] at hzero
    have h2 : E * Real.pi = Linf := by
      linear_combination (Complex.I / 2) * hzero + (E * Real.pi - Linf) * Complex.I_sq
    push_cast
    rw [← h2]
    field_simp
  have := Complex.ofReal_injective hfin
  rw [this, hLinf]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  simp only [hf, abs_of_pos (show (0:ℝ) < u from hu)]

end OMA.S_mo_109443

namespace OMA.S_mo_109443

/-- the product measure on `(0,∞)²` -/
noncomputable abbrev x7mu : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))

lemma x7_ae_pos : ∀ᵐ p ∂x7mu, 0 < p.1 ∧ 0 < p.2 := by
  rw [x7mu, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
  exact hp

lemma x7_psi_cont (w α : ℝ) (hα0 : 0 < α) : Continuous (fun u : ℝ => x6psi w α u) := by
  unfold x6psi
  have := Real.continuous_rpow_const hα0.le
  fun_prop

lemma x7_psi_bound (w α : ℝ) (hw : 0 < w) (hα0 : 0 < α) (hα : α < 1 / 2) (u : ℝ) (hu : 0 ≤ u) :
    |x6psi w α u| ≤ w * Real.sin (Real.pi * α) * (u ^ α *
      Real.exp (-(w * Real.cos (Real.pi * α)) * u ^ α)) := by
  have hs : 0 ≤ Real.sin (Real.pi * α) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [Real.pi_pos])
  have hua : 0 ≤ u ^ α := Real.rpow_nonneg hu _
  unfold x6psi
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |Real.sin (w * u ^ α * Real.sin (Real.pi * α))| ≤ w * u ^ α * Real.sin (Real.pi * α) := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_of_nonneg (by positivity)]
  calc Real.exp (-w * u ^ α * Real.cos (Real.pi * α)) * |Real.sin (w * u ^ α * Real.sin (Real.pi * α))|
      ≤ Real.exp (-w * u ^ α * Real.cos (Real.pi * α)) * (w * u ^ α * Real.sin (Real.pi * α)) := by
        gcongr
    _ = _ := by
        rw [show -w * u ^ α * Real.cos (Real.pi * α) = -(w * Real.cos (Real.pi * α)) * u ^ α by ring]
        ring

lemma x7_exp_int (u : ℝ) (hu : 0 < u) : ∫ t in Ioi (0:ℝ), Real.exp (-(t * u)) = 1 / u := by
  have := integral_exp_mul_Ioi (a := -u) (by linarith) 0
  rw [show (fun t : ℝ => Real.exp (-(t * u))) = fun t => Real.exp (-u * t) by
    funext t; ring_nf, this]
  simp

lemma x7_exp_integrable (u : ℝ) (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => Real.exp (-(t * u))) (Ioi 0) := by
  have := integrableOn_exp_mul_Ioi (a := -u) (by linarith) 0
  refine this.congr_fun (fun t _ => by ring_nf) measurableSet_Ioi

lemma x7_psi_div_int (w α : ℝ) (hw : 0 < w) (hα0 : 0 < α) (hα : α < 1 / 2) :
    IntegrableOn (fun u : ℝ => |x6psi w α u| / u) (Ioi 0) := by
  have hc := x6_cpos α hα0 hα
  have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := α - 1) (p := α)
    (b := w * Real.cos (Real.pi * α)) (by linarith) hα0 (by positivity)).const_mul
    (w * Real.sin (Real.pi * α))
  refine Integrable.mono' h ?_ ?_
  · exact (((x7_psi_cont w α hα0).abs).measurable.div measurable_id).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0:ℝ) < u := hu
    rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos hu', div_le_iff₀ hu']
    refine (x7_psi_bound w α hw hα0 hα u hu'.le).trans (le_of_eq ?_)
    rw [Real.rpow_sub hu', Real.rpow_one]
    field_simp

lemma x7_K_meas (w α : ℝ) (hα0 : 0 < α) :
    Continuous (fun p : ℝ × ℝ => x6psi w α p.1 * Real.exp (-(p.2 * p.1))) := by
  have := x7_psi_cont w α hα0
  fun_prop

lemma x7_K_int (w α : ℝ) (hw : 0 < w) (hα0 : 0 < α) (hα : α < 1 / 2) :
    Integrable (fun p : ℝ × ℝ => x6psi w α p.1 * Real.exp (-(p.2 * p.1))) x7mu := by
  rw [integrable_prod_iff (x7_K_meas w α hα0).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (x7_exp_integrable u hu).const_mul _
  · refine (x7_psi_div_int w α hw hα0 hα).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0:ℝ) < u := hu
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [integral_const_mul, x7_exp_int u hu']
    ring

lemma x7_L1 (w α lam : ℝ) (hw : 0 < w) (hα0 : 0 < α) (hα : α < 1 / 2) (hl : 0 < lam) :
    ∫ p, x6psi w α p.1 * Real.exp (-(p.2 * p.1)) * Real.exp (-(p.2 * lam)) ∂x7mu =
      Real.pi * Real.exp (-w * lam ^ α) := by
  have hint : Integrable (fun p : ℝ × ℝ =>
      x6psi w α p.1 * Real.exp (-(p.2 * p.1)) * Real.exp (-(p.2 * lam))) x7mu := by
    refine (x7_K_int w α hw hα0 hα).mono ?_ ?_
    · have := x7_psi_cont w α hα0
      exact (by fun_prop : Continuous (fun p : ℝ × ℝ =>
        x6psi w α p.1 * Real.exp (-(p.2 * p.1)) * Real.exp (-(p.2 * lam)))).aestronglyMeasurable
    · filter_upwards [x7_ae_pos] with p hp
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos (-(p.2 * lam)))]
      have : Real.exp (-(p.2 * lam)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [hp.2]
      calc |x6psi w α p.1| * |Real.exp (-(p.2 * p.1))| * Real.exp (-(p.2 * lam))
          ≤ |x6psi w α p.1| * |Real.exp (-(p.2 * p.1))| * 1 := by gcongr
        _ = _ := by ring
  rw [integral_prod _ hint, x6_stieltjes w α lam hw hα0 hα hl]
  rw [show (Real.pi * ((1 / Real.pi) * ∫ u in Ioi 0, x6psi w α u / (u + lam))) =
      ∫ u in Ioi 0, x6psi w α u / (u + lam) by field_simp]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have hu' : (0:ℝ) < u := hu
  simp only
  rw [show (fun t : ℝ => x6psi w α u * Real.exp (-(t * u)) * Real.exp (-(t * lam))) =
      fun t => x6psi w α u * Real.exp (-(t * (u + lam))) by
    funext t; rw [mul_assoc, ← Real.exp_add]; ring_nf]
  rw [integral_const_mul, x7_exp_int (u + lam) (by linarith)]
  ring

end OMA.S_mo_109443

namespace OMA.S_mo_109443

noncomputable def x7Gs (n : ℕ) (r s : ℝ) : ℝ := (Real.pi / s) ^ ((n:ℝ) / 2) * Real.exp (-r ^ 2 / (4 * s))

lemma x7_gauss {n : ℕ} (x : Space n) (s : ℝ) (hs : 0 < s) :
    ∫ ξ : Space n, inversePhase x ξ * ((Real.exp (-s * ‖ξ‖ ^ 2) : ℝ) : ℂ) = ((x7Gs n ‖x‖ s : ℝ) : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Space n) (b := (s:ℂ))
    (by simpa using hs) Complex.I x
  have e : (fun ξ : Space n => inversePhase x ξ * ((Real.exp (-s * ‖ξ‖ ^ 2) : ℝ) : ℂ)) =
      fun ξ => Complex.exp (-(s:ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) := by
    funext ξ
    rw [inversePhase, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast; ring_nf
  rw [e, h, finrank_euclideanSpace_fin, Complex.I_sq, x7Gs]
  rw [show ((Real.pi : ℂ) / (s : ℂ)) = ((Real.pi / s : ℝ) : ℂ) by push_cast; ring,
    show ((n : ℂ) / 2) = (((n:ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity)]
  push_cast
  ring_nf

lemma x7_gauss_int {n : ℕ} (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun ξ : Space n => Real.exp (-ε * ‖ξ‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space n) (b := (ε:ℂ))
    (by simpa using hε) 0 0).norm
  refine h.congr (Eventually.of_forall (fun ξ => ?_))
  simp only [Complex.norm_exp, zero_mul, add_zero]
  congr 1
  simp [sq]

lemma x7_damped_eq {n : ℕ} (w α : ℝ) (ξ : Space n) :
    dampedMultiplier (2 * α) (w : ℂ) ξ = ((Real.exp (-w * (‖ξ‖ ^ 2) ^ α) : ℝ) : ℂ) := by
  rw [dampedMultiplier, Complex.ofReal_exp]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  push_cast; ring

lemma x7_L3 {n : ℕ} (hn : 0 < n) (x : Space n) (w α : ℝ) (hw : 0 < w) (hα0 : 0 < α)
    (hα : α < 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∫ ξ : Space n, inversePhase x ξ * ((Real.exp (-ε * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        dampedMultiplier (2 * α) (w : ℂ) ξ =
      ((1 / Real.pi * ∫ p, x6psi w α p.1 * Real.exp (-(p.2 * p.1)) * x7Gs n ‖x‖ (ε + p.2)
        ∂x7mu : ℝ) : ℂ) := by
  set K : ℝ × ℝ → ℝ := fun p => x6psi w α p.1 * Real.exp (-(p.2 * p.1)) with hK
  set f : Space n → ℝ × ℝ → ℂ := fun ξ p => inversePhase x ξ *
    ((Real.exp (-ε * ‖ξ‖ ^ 2) * (K p * Real.exp (-(p.2 * ‖ξ‖ ^ 2))) : ℝ) : ℂ) with hf
  have hKi := x7_K_int w α hw hα0 hα
  have hphase : Continuous (fun ξ : Space n => inversePhase x ξ) := by
    simp only [inversePhase]
    have : Continuous (fun ξ : Space n => ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)
    fun_prop
  have hpsi := x7_psi_cont w α hα0
  have hint : Integrable (Function.uncurry f) ((volume : Measure (Space n)).prod x7mu) := by
    refine ((x7_gauss_int (n := n) ε hε).mul_prod hKi.norm).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      simp only [Function.uncurry_def, hf, hK]
      fun_prop
    · have hm : MeasurableSet {z : Space n × (ℝ × ℝ) | 0 < z.2.2} :=
        measurableSet_lt measurable_const (measurable_snd.snd)
      have : ∀ᵐ z ∂((volume : Measure (Space n)).prod x7mu), 0 < z.2.2 := by
        rw [Measure.ae_prod_iff_ae_ae hm]
        filter_upwards with ξ
        filter_upwards [x7_ae_pos] with p hp
        exact hp.2
      filter_upwards [this] with z hz
      simp only [Function.uncurry_def, hf, norm_mul, x4_norm_phase, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      rw [abs_of_pos (Real.exp_pos (-ε * ‖z.1‖ ^ 2)),
        abs_of_pos (Real.exp_pos (-(z.2.2 * ‖z.1‖ ^ 2)))]
      have : Real.exp (-(z.2.2 * ‖z.1‖ ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have := sq_nonneg ‖z.1‖; nlinarith
      calc Real.exp (-ε * ‖z.1‖ ^ 2) * (|K z.2| * Real.exp (-(z.2.2 * ‖z.1‖ ^ 2)))
          ≤ Real.exp (-ε * ‖z.1‖ ^ 2) * (|K z.2| * 1) := by gcongr
        _ = _ := by simp [hK, abs_mul]
  have hswap := integral_integral_swap hint
  -- left side
  have hL : ∀ ξ : Space n, ξ ≠ 0 → ∫ p, f ξ p ∂x7mu = Real.pi * (inversePhase x ξ *
      ((Real.exp (-ε * ‖ξ‖ ^ 2) : ℝ) : ℂ) * dampedMultiplier (2 * α) (w : ℂ) ξ) := by
    intro ξ hξ
    simp only [hf]
    rw [integral_const_mul, integral_complex_ofReal, integral_const_mul, x7_L1 w α (‖ξ‖ ^ 2) hw hα0 hα
      (by positivity), x7_damped_eq]
    push_cast; ring
  have hR : ∀ᵐ p ∂x7mu, ∫ ξ, f ξ p = ((K p * x7Gs n ‖x‖ (ε + p.2) : ℝ) : ℂ) := by
    filter_upwards [x7_ae_pos] with p hp
    simp only [hf]
    rw [Complex.ofReal_mul, ← x7_gauss x (ε + p.2) (by linarith [hp.2]), ← integral_const_mul]
    congr 1; funext ξ
    rw [show -(ε + p.2) * ‖ξ‖ ^ 2 = -ε * ‖ξ‖ ^ 2 + -(p.2 * ‖ξ‖ ^ 2) by ring, Real.exp_add]
    push_cast; ring
  have hLae : (fun ξ : Space n => ∫ p, f ξ p ∂x7mu) =ᵐ[volume] fun ξ => (Real.pi : ℂ) *
      (inversePhase x ξ * ((Real.exp (-ε * ‖ξ‖ ^ 2) : ℝ) : ℂ) * dampedMultiplier (2 * α) (w : ℂ) ξ) := by
    filter_upwards [x4_ae_ne_zero hn] with ξ hξ
    exact hL ξ hξ
  rw [integral_congr_ae hLae, integral_congr_ae hR, integral_const_mul, integral_complex_ofReal] at hswap
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.ofReal_mul, ← hswap]
  push_cast
  field_simp

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x7_G_le (n : ℕ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    0 ≤ x7Gs n r s ∧ x7Gs n r s ≤ Real.pi ^ ((n:ℝ) / 2) * (1 + n.factorial / (r ^ 2 / 4) ^ n) := by
  unfold x7Gs
  refine ⟨by positivity, ?_⟩
  set v := 1 / s with hv
  have hv0 : 0 < v := by positivity
  set c := r ^ 2 / 4 with hc
  have hc0 : 0 < c := by positivity
  have e1 : (Real.pi / s) ^ ((n:ℝ) / 2) = Real.pi ^ ((n:ℝ) / 2) * v ^ ((n:ℝ) / 2) := by
    rw [hv, div_eq_mul_one_div Real.pi s, Real.mul_rpow Real.pi_pos.le (by positivity)]
  have e2 : -r ^ 2 / (4 * s) = -(c * v) := by rw [hc, hv]; field_simp
  rw [e1, e2]
  have hP := Real.pi_pos
  have hvn : v ^ ((n:ℝ) / 2) ≤ 1 + v ^ n := by
    rcases le_total v 1 with h | h
    · have : v ^ ((n:ℝ) / 2) ≤ 1 := Real.rpow_le_one hv0.le h (by positivity)
      have : 0 ≤ v ^ n := by positivity
      linarith
    · have : v ^ ((n:ℝ) / 2) ≤ v ^ (n:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      rw [Real.rpow_natCast] at this
      linarith
  have hexp : v ^ n * Real.exp (-(c * v)) ≤ n.factorial / c ^ n := by
    have h := Real.pow_div_factorial_le_exp (x := c * v) (by positivity) n
    have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [Real.exp_neg, mul_pow] at *
    rw [div_le_iff₀ hf] at h
    rw [le_div_iff₀ (by positivity)]
    have he := Real.exp_pos (c * v)
    calc v ^ n * (Real.exp (c * v))⁻¹ * c ^ n = c ^ n * v ^ n * (Real.exp (c * v))⁻¹ := by ring
      _ ≤ Real.exp (c * v) * n.factorial * (Real.exp (c * v))⁻¹ := by gcongr
      _ = n.factorial := by field_simp
  have hE : Real.exp (-(c * v)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have hPn : 0 < Real.pi ^ ((n:ℝ) / 2) := by positivity
  calc Real.pi ^ ((n:ℝ) / 2) * v ^ ((n:ℝ) / 2) * Real.exp (-(c * v))
      ≤ Real.pi ^ ((n:ℝ) / 2) * (1 + v ^ n) * Real.exp (-(c * v)) := by gcongr
    _ = Real.pi ^ ((n:ℝ) / 2) * (Real.exp (-(c * v)) + v ^ n * Real.exp (-(c * v))) := by ring
    _ ≤ Real.pi ^ ((n:ℝ) / 2) * (1 + n.factorial / c ^ n) := by gcongr

lemma x7_G_cont (n : ℕ) (r s : ℝ) (hs : 0 < s) : ContinuousAt (fun s => x7Gs n r s) s := by
  unfold x7Gs
  apply ContinuousAt.mul
  · apply ContinuousAt.rpow_const
    · exact continuousAt_const.div continuousAt_id hs.ne'
    · left; exact (div_pos Real.pi_pos hs).ne'
  · apply Real.continuous_exp.continuousAt.comp
    exact continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity)

lemma x7_L4 {n : ℕ} (hn : 0 < n) (x : Space n) (hx : x ≠ 0) (w α : ℝ) (hw : 0 < w)
    (hα0 : 0 < α) (hα : α < 1 / 2) :
    ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier (2 * α) (w : ℂ) ξ =
      ((1 / Real.pi * ∫ p, x6psi w α p.1 * Real.exp (-(p.2 * p.1)) * x7Gs n ‖x‖ p.2
        ∂x7mu : ℝ) : ℂ) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  set M := Real.pi ^ ((n:ℝ) / 2) * (1 + n.factorial / (‖x‖ ^ 2 / 4) ^ n) with hM
  have hKi := x7_K_int w α hw hα0 hα
  have hphase : Continuous (fun ξ : Space n => inversePhase x ξ) := by
    simp only [inversePhase]
    have : Continuous (fun ξ : Space n => ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)
    fun_prop
  have hdc : Continuous (fun ξ : Space n => dampedMultiplier (2 * α) (w : ℂ) ξ) := by
    simp only [dampedMultiplier]; exact x4_cont_g (2 * α) (by linarith) (w : ℂ)
  -- limit (a)
  have hA : Tendsto (fun ε : ℝ => ∫ ξ : Space n, inversePhase x ξ *
      ((Real.exp (-ε * ‖ξ‖ ^ 2) : ℝ) : ℂ) * dampedMultiplier (2 * α) (w : ℂ) ξ) (𝓝[>] 0)
      (𝓝 (∫ ξ : Space n, inversePhase x ξ * dampedMultiplier (2 * α) (w : ℂ) ξ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun ξ : Space n => ‖ξ‖ ^ 0 * Real.exp (-w * ‖ξ‖ ^ (2 * α)))
    · filter_upwards with ε
      exact (by fun_prop : Continuous (fun ξ : Space n => inversePhase x ξ *
        ((Real.exp (-ε * ‖ξ‖ ^ 2) : ℝ) : ℂ) * dampedMultiplier (2 * α) (w : ℂ) ξ)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards with ξ
      have hε' : (0:ℝ) < ε := hε
      rw [norm_mul, norm_mul, x4_norm_phase, x4_norm_damped, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), pow_zero, one_mul, one_mul]
      have : Real.exp (-ε * ‖ξ‖ ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have := sq_nonneg ‖ξ‖; nlinarith
      simp only [Complex.ofReal_re]
      calc Real.exp (-ε * ‖ξ‖ ^ 2) * Real.exp (-w * ‖ξ‖ ^ (2 * α))
          ≤ 1 * Real.exp (-w * ‖ξ‖ ^ (2 * α)) := by gcongr
        _ = _ := one_mul _
    · exact (x4_bound_int hn 0 w (2 * α) hw (by linarith)).1
    · filter_upwards with ξ
      have hc : Continuous (fun ε : ℝ => inversePhase x ξ *
          ((Real.exp (-ε * ‖ξ‖ ^ 2) : ℝ) : ℂ) * dampedMultiplier (2 * α) (w : ℂ) ξ) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using this
  -- limit (b)
  have hB : Tendsto (fun ε : ℝ => ∫ p, x6psi w α p.1 * Real.exp (-(p.2 * p.1)) *
      x7Gs n ‖x‖ (ε + p.2) ∂x7mu) (𝓝[>] 0)
      (𝓝 (∫ p, x6psi w α p.1 * Real.exp (-(p.2 * p.1)) * x7Gs n ‖x‖ p.2 ∂x7mu)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ × ℝ => ‖x6psi w α p.1 * Real.exp (-(p.2 * p.1))‖ * M)
    · filter_upwards with ε
      apply AEStronglyMeasurable.mul hKi.aestronglyMeasurable
      have : Measurable (fun s : ℝ => x7Gs n ‖x‖ s) := by unfold x7Gs; fun_prop
      exact (this.comp (measurable_const.add measurable_snd)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [x7_ae_pos] with p hp
      have hε' : (0:ℝ) < ε := hε
      rw [norm_mul]
      have h := x7_G_le n ‖x‖ (ε + p.2) hr (by linarith [hp.2])
      rw [Real.norm_of_nonneg h.1]
      exact mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)
    · exact hKi.norm.mul_const M
    · filter_upwards [x7_ae_pos] with p hp
      apply Tendsto.const_mul
      have h1 : Tendsto (fun ε : ℝ => ε + p.2) (𝓝[>] 0) (𝓝 p.2) := by
        have : Tendsto (fun ε : ℝ => ε + p.2) (𝓝 0) (𝓝 (0 + p.2)) :=
          tendsto_id.add tendsto_const_nhds
        rw [zero_add] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact (x7_G_cont n ‖x‖ p.2 hp.2).tendsto.comp h1
  have hB' := ((Complex.continuous_ofReal.tendsto _).comp (hB.const_mul (1 / Real.pi)))
  refine tendsto_nhds_unique hA (hB'.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp_apply]
  exact (x7_L3 hn x w α hw hα0 hα ε hε).symm

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x7_T_pt (n : ℕ) (r β x : ℝ) (hx : 0 < x) :
    (|(-1:ℝ)| * x ^ ((-1:ℝ) - 1)) • ((x ^ (-1:ℝ)) ^ (-(β + 1)) * x7Gs n r (x ^ (-1:ℝ))) =
      Real.pi ^ ((n:ℝ) / 2) * (x ^ (β + (n:ℝ) / 2 - 1) * Real.exp (-(r ^ 2 / 4) * x)) := by
  unfold x7Gs
  rw [smul_eq_mul, abs_neg, abs_one, one_mul, Real.rpow_neg_one, Real.inv_rpow hx.le,
    ← Real.rpow_neg hx.le, neg_neg, div_inv_eq_mul, Real.mul_rpow Real.pi_pos.le hx.le]
  have e : -r ^ 2 / (4 * x⁻¹) = -(r ^ 2 / 4) * x := by field_simp
  rw [e]
  have h2 : x ^ ((-1:ℝ) - 1) * x ^ (β + 1) * x ^ ((n:ℝ) / 2) = x ^ (β + (n:ℝ) / 2 - 1) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]; ring_nf
  rw [← h2]; ring

lemma x7_T (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r) (β : ℝ) (hβ : 0 ≤ β) :
    IntegrableOn (fun t : ℝ => t ^ (-(β + 1)) * x7Gs n r t) (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), t ^ (-(β + 1)) * x7Gs n r t =
      Real.pi ^ ((n:ℝ) / 2) * ((1 / (r ^ 2 / 4)) ^ (β + (n:ℝ) / 2) * Real.Gamma (β + (n:ℝ) / 2)) := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have ha : 0 < β + (n:ℝ) / 2 := by positivity
  have hc : 0 < r ^ 2 / 4 := by positivity
  have hh : IntegrableOn (fun x : ℝ => Real.pi ^ ((n:ℝ) / 2) *
      (x ^ (β + (n:ℝ) / 2 - 1) * Real.exp (-(r ^ 2 / 4) * x))) (Ioi 0) :=
    (x4_int_rpow_exp _ _ (by linarith) hc).const_mul _
  constructor
  · rw [← integrableOn_Ioi_comp_rpow_iff _ (by norm_num : (-1:ℝ) ≠ 0)]
    exact hh.congr_fun (fun x hx => (x7_T_pt n r β x hx).symm) measurableSet_Ioi
  · rw [← integral_comp_rpow_Ioi _ (by norm_num : (-1:ℝ) ≠ 0),
      setIntegral_congr_fun measurableSet_Ioi (fun x hx => x7_T_pt n r β x hx),
      integral_const_mul]
    congr 1
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hc
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [neg_mul]

lemma x7_inner (β t : ℝ) (hβ : 0 ≤ β) (ht : 0 < t) :
    ∫ u in Ioi (0:ℝ), u ^ β * Real.exp (-(t * u)) = Real.Gamma (β + 1) * t ^ (-(β + 1)) := by
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := β + 1) (by linarith) ht
  rw [add_sub_cancel_right] at this
  rw [this, one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
  ring

lemma x7_mom (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r) (β : ℝ) (hβ : 0 ≤ β) :
    Integrable (fun p : ℝ × ℝ => p.1 ^ β * Real.exp (-(p.2 * p.1)) * x7Gs n r p.2) x7mu ∧
    ∫ p, p.1 ^ β * Real.exp (-(p.2 * p.1)) * x7Gs n r p.2 ∂x7mu =
      Real.Gamma (β + 1) * (Real.pi ^ ((n:ℝ) / 2) *
        ((1 / (r ^ 2 / 4)) ^ (β + (n:ℝ) / 2) * Real.Gamma (β + (n:ℝ) / 2))) := by
  obtain ⟨hTi, hTv⟩ := x7_T n hn r hr β hβ
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 ^ β * Real.exp (-(p.2 * p.1)) *
      x7Gs n r p.2) x7mu := by
    apply Measurable.aestronglyMeasurable
    unfold x7Gs
    fun_prop
  have hinner : ∀ t : ℝ, 0 < t → ∫ u in Ioi (0:ℝ), u ^ β * Real.exp (-(t * u)) * x7Gs n r t =
      x7Gs n r t * Real.Gamma (β + 1) * t ^ (-(β + 1)) := by
    intro t ht
    rw [integral_mul_const, x7_inner β t hβ ht]; ring
  have hint : Integrable (fun p : ℝ × ℝ => p.1 ^ β * Real.exp (-(p.2 * p.1)) * x7Gs n r p.2) x7mu := by
    rw [integrable_prod_iff' hmeas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : (0:ℝ) < t := ht
      have := (x4_int_rpow_exp β t (by linarith) ht').mul_const (x7Gs n r t)
      refine this.congr (Eventually.of_forall fun u => ?_)
      simp only [neg_mul]
    · refine (hTi.const_mul (Real.Gamma (β + 1))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : (0:ℝ) < t := ht
      rw [← setIntegral_congr_fun measurableSet_Ioi (fun u hu => by
        rw [Real.norm_of_nonneg (by
          have hu' : (0:ℝ) < u := hu
          have := (x7_G_le n r t hr ht').1
          positivity)]), hinner t ht']
      ring
  refine ⟨hint, ?_⟩
  rw [integral_prod_symm _ hint, ← hTv, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  rw [hinner t ht]; ring

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x7_psi_series (w α u : ℝ) (hu : 0 ≤ u) :
    HasSum (fun k : ℕ => -((-w) ^ k * Real.sin (Real.pi * α * k) / (k.factorial : ℝ)) *
      u ^ (α * k)) (x6psi w α u) := by
  set c : ℝ := w * u ^ α with hc
  set θ : ℝ := Real.pi * α with hθ
  set Z : ℂ := -(c : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hZ
  have h := NormedSpace.expSeries_div_hasSum_exp Z
  rw [← Complex.exp_eq_exp_ℂ] at h
  have h2 := (Complex.imCLM.hasSum h).neg
  have hterm : ∀ k : ℕ, Z ^ k / (k.factorial : ℂ) =
      (((-c) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * Complex.exp (((k * θ : ℝ) : ℂ) * Complex.I) := by
    intro k
    rw [hZ, mul_pow, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  have hexpZ : Z = ((-c * Real.cos θ : ℝ) : ℂ) + ((-c * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [hZ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have himZ : (Complex.exp Z).im = -x6psi w α u := by
    rw [Complex.exp_im, hexpZ]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero, mul_one, zero_add, add_zero]
    unfold x6psi
    rw [show -c * Real.sin θ = -(w * u ^ α * Real.sin (Real.pi * α)) by rw [hc, hθ]; ring,
      Real.sin_neg, hc, hθ]
    ring_nf
  simp only [Complex.imCLM_apply, himZ, neg_neg] at h2
  have e : (fun k : ℕ => -((-w) ^ k * Real.sin (Real.pi * α * k) / (k.factorial : ℝ)) *
      u ^ (α * k)) = fun k : ℕ => -(Z ^ k / (k.factorial : ℂ)).im := by
    funext k
    rw [hterm, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, hc, neg_pow (w * u ^ α),
      mul_pow, ← Real.rpow_mul_natCast hu, hθ, neg_pow w]
    ring_nf
  rw [e]
  exact h2

lemma x7_sum (n : ℕ) (hn : 0 < n) (w C α : ℝ) (hw : 0 ≤ w) (hC : 0 < C) (hα0 : 0 < α)
    (hα : α < 1 / 2) :
    Summable (fun k : ℕ => w ^ k / (k.factorial : ℝ) * (Real.Gamma (α * k + 1) *
      (C ^ (α * k + (n:ℝ) / 2) * Real.Gamma (α * k + (n:ℝ) / 2)))) := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  set T : ℕ → ℝ := fun k => w ^ k / (k.factorial : ℝ) * (Real.Gamma (α * k + 1) *
      (C ^ (α * k + (n:ℝ) / 2) * Real.Gamma (α * k + (n:ℝ) / 2))) with hT
  have hA : ∀ k : ℕ, 0 < α * k + 1 := fun k => by positivity
  have hB : ∀ k : ℕ, 0 < α * k + (n:ℝ) / 2 := fun k => by positivity
  have hTnn : ∀ k, 0 ≤ T k := fun k => by
    simp only [hT]
    have := Real.Gamma_pos_of_pos (hA k)
    have := Real.Gamma_pos_of_pos (hB k)
    positivity
  set D : ℝ := w * C ^ α * ((n:ℝ) / 2 + 1) ^ α with hD
  apply x3_summable_ratio_real (g := fun k => D * ((k:ℝ) + 1) ^ (2 * α - 1))
    (x3_tend_pow _ _ (by linarith))
  intro k
  rw [Real.norm_of_nonneg (hTnn _), Real.norm_of_nonneg (hTnn _)]
  have hGA := Real.Gamma_pos_of_pos (hA k)
  have hGB := Real.Gamma_pos_of_pos (hB k)
  have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hkf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have eA : α * ((k + 1 : ℕ) : ℝ) + 1 = (α * k + 1) + α := by push_cast; ring
  have eB : α * ((k + 1 : ℕ) : ℝ) + (n:ℝ) / 2 = (α * k + (n:ℝ) / 2) + α := by push_cast; ring
  have hfac : ((k+1).factorial : ℝ) = ((k:ℝ)+1) * k.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hid : T (k + 1) = T k * (w * C ^ α * (Real.Gamma ((α * k + 1) + α) / Real.Gamma (α * k + 1)) *
      (Real.Gamma ((α * k + (n:ℝ) / 2) + α) / Real.Gamma (α * k + (n:ℝ) / 2)) / ((k:ℝ) + 1)) := by
    simp only [hT]
    rw [eA, eB, hfac, pow_succ, Real.rpow_add hC]
    field_simp
  rw [hid, mul_comm (D * _)]
  apply mul_le_mul_of_nonneg_left _ (hTnn k)
  have g1 := x3_gamma_shift (α * k + 1) α (hA k) hα0.le (by linarith)
  have g2 := x3_gamma_shift (α * k + (n:ℝ) / 2) α (hB k) hα0.le (by linarith)
  have r1 : Real.Gamma ((α * k + 1) + α) / Real.Gamma (α * k + 1) ≤ ((k:ℝ) + 1) ^ α := by
    rw [div_le_iff₀ hGA]
    refine g1.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hGA.le
    apply Real.rpow_le_rpow (hA k).le _ hα0.le
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have r2 : Real.Gamma ((α * k + (n:ℝ) / 2) + α) / Real.Gamma (α * k + (n:ℝ) / 2) ≤
      ((n:ℝ) / 2 + 1) ^ α * ((k:ℝ) + 1) ^ α := by
    rw [div_le_iff₀ hGB, ← Real.mul_rpow (by positivity) (by positivity)]
    refine g2.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hGB.le
    apply Real.rpow_le_rpow (hB k).le _ hα0.le
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hpre : 0 ≤ w * C ^ α := by positivity
  have hr1 : 0 ≤ Real.Gamma ((α * k + 1) + α) / Real.Gamma (α * k + 1) := by
    have := Real.Gamma_pos_of_pos (by linarith [hA k] : 0 < (α * k + 1) + α); positivity
  calc w * C ^ α * (Real.Gamma ((α * k + 1) + α) / Real.Gamma (α * k + 1)) *
        (Real.Gamma ((α * k + (n:ℝ) / 2) + α) / Real.Gamma (α * k + (n:ℝ) / 2)) / ((k:ℝ) + 1)
      ≤ w * C ^ α * ((k:ℝ) + 1) ^ α * (((n:ℝ) / 2 + 1) ^ α * ((k:ℝ) + 1) ^ α) / ((k:ℝ) + 1) := by
        gcongr
    _ = D * ((k:ℝ) + 1) ^ (2 * α - 1) := by
        rw [hD, Real.rpow_sub hk1, Real.rpow_one, show 2 * α = α + α by ring, Real.rpow_add hk1]
        field_simp

end OMA.S_mo_109443

namespace OMA.S_mo_109443

noncomputable def x7a (w α : ℝ) (k : ℕ) : ℝ := -((-w) ^ k * Real.sin (Real.pi * α * k) / (k.factorial : ℝ))

noncomputable def x7J (n : ℕ) (r α : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (α * k + 1) * (Real.pi ^ ((n:ℝ) / 2) *
    ((1 / (r ^ 2 / 4)) ^ (α * k + (n:ℝ) / 2) * Real.Gamma (α * k + (n:ℝ) / 2)))

lemma x7_L5 {n : ℕ} (hn : 0 < n) (r : ℝ) (hr : 0 < r) (w α : ℝ) (hw : 0 < w)
    (hα0 : 0 < α) (hα : α < 1 / 2) :
    HasSum (fun k => x7a w α k * x7J n r α k)
      (∫ p, x6psi w α p.1 * Real.exp (-(p.2 * p.1)) * x7Gs n r p.2 ∂x7mu) := by
  have hβ : ∀ k : ℕ, 0 ≤ α * k := fun k => by positivity
  set F : ℕ → ℝ × ℝ → ℝ := fun k p => x7a w α k *
    (p.1 ^ (α * k) * Real.exp (-(p.2 * p.1)) * x7Gs n r p.2) with hF
  have hFi : ∀ k, Integrable (F k) x7mu := fun k =>
    (x7_mom n hn r hr (α * k) (hβ k)).1.const_mul _
  have hFv : ∀ k, ∫ p, F k p ∂x7mu = x7a w α k * x7J n r α k := by
    intro k
    simp only [hF]
    rw [integral_const_mul, (x7_mom n hn r hr (α * k) (hβ k)).2, x7J]
  have hFn : ∀ k, ∫ p, ‖F k p‖ ∂x7mu = |x7a w α k| * x7J n r α k := by
    intro k
    rw [integral_congr_ae (g := fun p => |x7a w α k| * (p.1 ^ (α * k) * Real.exp (-(p.2 * p.1)) *
      x7Gs n r p.2)) ?_, integral_const_mul, (x7_mom n hn r hr (α * k) (hβ k)).2, x7J]
    filter_upwards [x7_ae_pos] with p hp
    have := (x7_G_le n r p.2 hr hp.2).1
    have := Real.rpow_nonneg hp.1.le (α * k)
    simp only [hF, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (by positivity : 0 ≤ p.1 ^ (α * k)), abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (x7_G_le n r p.2 hr hp.2).1]
  have hsum : Summable (fun k => ∫ p, ‖F k p‖ ∂x7mu) := by
    simp_rw [hFn]
    have hS := (x7_sum n hn w (1 / (r ^ 2 / 4)) α hw.le (by positivity) hα0 hα).mul_left
      (Real.pi ^ ((n:ℝ) / 2))
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hS
    · have : 0 ≤ x7J n r α k := by
        unfold x7J
        have := Real.Gamma_pos_of_pos (by positivity : 0 < α * k + 1)
        have := Real.Gamma_pos_of_pos (by have : (0:ℝ) < n := by exact_mod_cast hn
                                          positivity : 0 < α * k + (n:ℝ) / 2)
        positivity
      positivity
    · have ha : |x7a w α k| ≤ w ^ k / (k.factorial : ℝ) := by
        unfold x7a
        rw [abs_neg, abs_div, abs_mul, Nat.abs_cast, abs_pow, abs_neg, abs_of_pos hw]
        have := Real.abs_sin_le_one (Real.pi * α * k)
        have : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
        gcongr
        calc w ^ k * |Real.sin (Real.pi * α * k)| ≤ w ^ k * 1 := by gcongr
          _ = w ^ k := mul_one _
      have hJ : 0 ≤ x7J n r α k := by
        unfold x7J
        have := Real.Gamma_pos_of_pos (by positivity : 0 < α * k + 1)
        have := Real.Gamma_pos_of_pos (by have : (0:ℝ) < n := by exact_mod_cast hn
                                          positivity : 0 < α * k + (n:ℝ) / 2)
        positivity
      calc |x7a w α k| * x7J n r α k ≤ w ^ k / (k.factorial : ℝ) * x7J n r α k := by gcongr
        _ = _ := by unfold x7J; ring
  have hpt : ∀ᵐ p ∂x7mu, HasSum (fun k => F k p)
      (x6psi w α p.1 * Real.exp (-(p.2 * p.1)) * x7Gs n r p.2) := by
    filter_upwards [x7_ae_pos] with p hp
    have := (x7_psi_series w α p.1 hp.1.le).mul_right (Real.exp (-(p.2 * p.1)) * x7Gs n r p.2)
    have e1 : (fun k => F k p) = fun i : ℕ => -((-w) ^ i * Real.sin (Real.pi * α * i) /
        (i.factorial : ℝ)) * p.1 ^ (α * i) * (Real.exp (-(p.2 * p.1)) * x7Gs n r p.2) := by
      funext k; simp only [hF, x7a]; ring
    rw [e1, show x6psi w α p.1 * Real.exp (-(p.2 * p.1)) * x7Gs n r p.2 =
      x6psi w α p.1 * (Real.exp (-(p.2 * p.1)) * x7Gs n r p.2) by ring]
    exact this
  have key := integral_tsum_of_summable_integral_norm hFi hsum
  rw [integral_congr_ae (hpt.mono fun p hp => hp.tsum_eq.symm), ← key]
  simp_rw [← hFv]
  exact (hsum.of_norm_bounded (fun k => norm_integral_le_integral_norm _)).hasSum

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x7_const (n : ℕ) (r b : ℝ) (hr : 0 < r) :
    (1 / (r ^ 2 / 4)) ^ (b + (n:ℝ) / 2) = 4 ^ b * 2 ^ n / r ^ ((n:ℝ) + 2 * b) := by
  rw [show 1 / (r ^ 2 / 4) = 4 / r ^ 2 by field_simp, Real.div_rpow (by norm_num) (by positivity),
    Real.rpow_add (by norm_num : (0:ℝ) < 4)]
  have h4 : (4:ℝ) ^ ((n:ℝ) / 2) = 2 ^ n := by
    rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2:ℝ) * ((n:ℝ) / 2) = n by ring, Real.rpow_natCast]
  have hr2 : (r ^ 2) ^ (b + (n:ℝ) / 2) = r ^ ((n:ℝ) + 2 * b) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; push_cast; ring_nf
  rw [h4, hr2]

lemma x7_term {n : ℕ} (r α w : ℝ) (hr : 0 < r) (m : ℕ) :
    radialTermBelow n (2 * α) (w : ℂ) r m =
      ((1 / (2 * Real.pi) ^ n * (1 / Real.pi) * (x7a w α m * x7J n r α m) : ℝ) : ℂ) := by
  simp only [radialTermBelow]
  rw [show (-(w : ℂ)) ^ m = (((-w) ^ m : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul]
  congr 1
  simp only [x7a, x7J]
  have hb : 2 * α * (m:ℝ) / 2 = α * m := by ring
  rw [hb, x7_const n r (α * m) hr]
  rw [show Real.pi * (α * m) = Real.pi * α * m by ring, show 1 + α * m = α * m + 1 by ring,
    show (n:ℝ) / 2 + α * m = α * m + (n:ℝ) / 2 by ring]
  have hP : Real.pi ^ ((n:ℝ) / 2 + 1) = Real.pi ^ ((n:ℝ) / 2) * Real.pi := by
    rw [Real.rpow_add Real.pi_pos, Real.rpow_one]
  have hPn : Real.pi ^ n = Real.pi ^ ((n:ℝ) / 2) * Real.pi ^ ((n:ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_natCast]; ring_nf
  rw [hP, mul_pow, hPn]
  have h1 : 0 < Real.pi ^ ((n:ℝ) / 2) := by positivity
  have h2 : 0 < r ^ ((n:ℝ) + 2 * (α * m)) := by positivity
  have h3 : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h4 : (0:ℝ) < 2 ^ n := by positivity
  have h5 := Real.pi_pos
  field_simp

lemma x7_H2_real {n : ℕ} (hn : 0 < n) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (w : ℝ) (hw : 0 < w)
    (x : Space n) (hx : x ≠ 0) :
    HasSum (fun k => radialTermBelow n q (w : ℂ) ‖x‖ (k + 1))
      ((1 / (2 * Real.pi) ^ n : ℝ) * ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q w ξ) := by
  obtain ⟨α, rfl⟩ : ∃ α, q = 2 * α := ⟨q / 2, by ring⟩
  have hα0 : 0 < α := by linarith
  have hα : α < 1 / 2 := by linarith
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [x7_L4 hn x hx w α hw hα0 hα]
  have h5 := x7_L5 hn ‖x‖ hr w α hw hα0 hα
  have h6 := (hasSum_nat_add_iff' 1).mpr h5
  have h0 : x7a w α 0 = 0 := by simp [x7a]
  simp only [Finset.range_one, Finset.sum_singleton, h0, zero_mul, sub_zero] at h6
  have h7 := Complex.hasSum_ofReal.2 (h6.mul_left (1 / (2 * Real.pi) ^ n * (1 / Real.pi)))
  convert h7 using 1
  · funext k
    rw [x7_term ‖x‖ α w hr (k + 1)]
  · push_cast; ring

end OMA.S_mo_109443

namespace OMA.S_mo_109443

lemma x7_ft_diff {n : ℕ} (hn : 0 < n) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (x : Space n) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ)
      {w : ℂ | 0 < w.re} := by
  intro w0 hw0
  have hw0' : 0 < w0.re := hw0
  apply DifferentiableAt.differentiableWithinAt
  set d := w0.re / 2 with hd
  have hdpos : 0 < d := by positivity
  have h2 : Continuous (fun ξ : Space n => inversePhase x ξ) := by
    simp only [inversePhase]
    have : Continuous (fun ξ : Space n => ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)
    fun_prop
  have hcont : ∀ w : ℂ, Continuous (fun ξ : Space n => inversePhase x ξ * dampedMultiplier q w ξ) := by
    intro w
    exact h2.mul (x4_cont_g (n := n) q hq0 w)
  have hb := ((x4_bound_int hn 0 d q hdpos hq0).1.add (x4_bound_int hn 1 d q hdpos hq0).1)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (Space n))) (x₀ := w0) (s := Metric.ball w0 d)
    (F := fun w ξ => inversePhase x ξ * dampedMultiplier q w ξ)
    (F' := fun w ξ => inversePhase x ξ * (-((‖ξ‖ ^ q : ℝ) : ℂ) * dampedMultiplier q w ξ))
    (bound := fun ξ => ‖ξ‖ ^ 0 * Real.exp (-d * ‖ξ‖ ^ q) + ‖ξ‖ ^ 1 * Real.exp (-d * ‖ξ‖ ^ q))
    (Metric.ball_mem_nhds _ hdpos)
    (Eventually.of_forall (fun w => (hcont w).aestronglyMeasurable))
    ?_ ?_ ?_ hb ?_
  · exact key.2.differentiableAt
  · refine Integrable.mono' (by simpa using (x4_bound_int hn 0 w0.re q hw0' hq0).1)
      (hcont w0).aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [norm_mul, x4_norm_phase, one_mul, x4_norm_damped]
    simp
  · have h1 := x4_cont_g (n := n) q hq0 w0
    have h3 : Continuous (fun ξ : Space n => ((‖ξ‖ ^ q : ℝ) : ℂ)) := by
      have := (Real.continuous_rpow_const hq0.le).comp (continuous_norm (E := Space n))
      exact Complex.continuous_ofReal.comp this
    exact (h2.mul (h3.neg.mul h1)).aestronglyMeasurable
  · filter_upwards with ξ
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre : d < w.re := by
      have := Complex.abs_re_le_norm (w - w0)
      rw [Complex.sub_re] at this
      have := (abs_lt.1 (this.trans_lt hw)).1
      linarith
    rw [norm_mul, x4_norm_phase, one_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), x4_norm_damped]
    have hE : Real.exp (-w.re * ‖ξ‖ ^ q) ≤ Real.exp (-d * ‖ξ‖ ^ q) := by
      have : 0 ≤ ‖ξ‖ ^ q := by positivity
      gcongr
    have hpow : ‖ξ‖ ^ q ≤ ‖ξ‖ ^ 0 + ‖ξ‖ ^ 1 := by
      rcases le_total ‖ξ‖ 1 with h | h
      · have := Real.rpow_le_one (norm_nonneg ξ) h hq0.le
        simp; linarith [norm_nonneg ξ]
      · have := Real.rpow_le_rpow_of_exponent_le h hq1
        rw [Real.rpow_one] at this
        simp; linarith
    calc ‖ξ‖ ^ q * Real.exp (-w.re * ‖ξ‖ ^ q) ≤ (‖ξ‖ ^ 0 + ‖ξ‖ ^ 1) * Real.exp (-d * ‖ξ‖ ^ q) := by
          gcongr
      _ = _ := by ring
  · filter_upwards with ξ
    intro w _
    simp only [dampedMultiplier]
    have h1 : HasDerivAt (fun y : ℂ => -y * (((‖ξ‖ ^ q : ℝ)) : ℂ))
        (-(((‖ξ‖ ^ q : ℝ)) : ℂ)) w := by
      simpa using ((hasDerivAt_id w).neg.mul_const ((((‖ξ‖ ^ q : ℝ)) : ℂ)))
    exact (h1.cexp.const_mul (inversePhase x ξ)).congr_deriv (by ring)

lemma x7_H2 (n : ℕ) (hn : 0 < n) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) (hz : 0 < z.re)
    (x : Space n) (hx : x ≠ 0) :
    ∑' k : ℕ, radialTermBelow n q z ‖x‖ (k + 1) = (1 / (2 * Real.pi) ^ n : ℝ) *
      ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  set W : ℝ := ‖z‖ + 1 with hW
  have hW0 : 0 < W := by positivity
  set U : Set ℂ := {w : ℂ | 0 < w.re} ∩ Metric.ball 0 W with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_ball 0 W)).isPreconnected
  have hzU : z ∈ U := ⟨hz, by simp [hW]⟩
  have hL : DifferentiableOn ℂ (fun w : ℂ => ∑' k : ℕ, radialTermBelow n q w ‖x‖ (k + 1)) U := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (x3_below_summable n hn q hq0 hq1 (W : ℂ) ‖x‖ hr).norm
    · intro k
      simp only [radialTermBelow]
      fun_prop
    · exact hUo
    · intro k w hw
      have : ‖w‖ ≤ W := by
        have := hw.2; rw [Metric.mem_ball, dist_zero_right] at this; exact this.le
      exact x4_below_le n q hq0 w ‖x‖ ‖x‖ W hr le_rfl this (k + 1)
  have hR : DifferentiableOn ℂ (fun w : ℂ => ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
      ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q w ξ) U :=
    ((x7_ft_diff hn q hq0 hq1.le x).const_mul _).mono Set.inter_subset_left
  set w0 : ℝ := W / 2 with hw0
  have hw0U : (w0 : ℂ) ∈ U := by
    refine ⟨by simp [hw0]; positivity, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  have heq := (hL.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
    (hR.analyticOnNhd hUo) hUc hw0U ?_
  · exact heq hzU
  have ht : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[>] w0) (𝓝[≠] (w0 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_ofReal.tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      have := Complex.ofReal_injective h
      linarith [show w0 < y from hy]
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : w0 < y := hy
  exact (x7_H2_real hn q hq0 hq1 y (by linarith) x hx).tsum_eq

end OMA.S_mo_109443

namespace OMA.S_mo_109443

theorem x7_full : type_of% @OMA.S_mo_109443.main :=
  x4_reduction x5_H1 (fun n hn q hq0 hq1 z hz x hx => x7_H2 n hn q hq0 hq1 z hz x hx)

end OMA.S_mo_109443

theorem OMA.solution : type_of% @OMA.S_mo_109443.main := OMA.S_mo_109443.x7_full
