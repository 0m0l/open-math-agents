import OMAReductions.R_mse_1264972_R1_H2_R1

-- Step mse-1264972.R1.H2.R1.H1: hypothesis H1 of reduction mse-1264972.R1.H2.R1
-- Credit: @dywsy21
-- H1 := ∀ x : ℝ, Irrational x → IsAlgebraic ℚ x →   Transcendental ℚ (Real.cos (Real.pi * x))

/-!
Gelfond–Schneider for the cosine, by Gelfond's auxiliary function method.

Suppose the cosine is algebraic. Then exp(2πix) and x belong to one number
field. Use the number field Siegel lemma to construct a nonzero family of
algebraic integers c(j,k) for which the entire function

  F(z) = ∑ c(j,k) exp(2πi(j+kx)z)      (0 ≤ j,k < L)

vanishes to order M at 0,...,T-1. Two Vandermonde systems guarantee a first
integer n with a nonzero derivative of order m < M. Clearing denominators
in F^(m)(n)/(2πi)^m gives a nonzero algebraic integer v.

Set L = T^3, M = L*T, W = T^(L*n). For large T the house of v is at most
W^23. Removing the zeros and applying Cauchy's estimate gives
‖v‖ * 2^(M*n) ≤ W^25 at the chosen embedding. The field norm now implies
2^(M*n) ≤ W^(25 + 23*(d-1)), where d is the degree of the fixed field.
Choosing T before constructing F so that 2^T > T^(25 + 23*(d-1))
contradicts this inequality for every n ≥ T.
-/

namespace GS

open NumberField

private lemma exp_algebraic_of_cos {x : ℝ}
    (hc : IsAlgebraic ℚ (Real.cos (Real.pi * x))) :
    IsAlgebraic ℚ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) := by
  have hs : IsAlgebraic ℚ (Real.sin (Real.pi * x)) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [show Real.sin (Real.pi * x) ^ 2 = 1 - Real.cos (Real.pi * x) ^ 2 from
      eq_sub_iff_add_eq.mpr (Real.sin_sq_add_cos_sq _)]
    exact isAlgebraic_one.sub (hc.pow 2)
  have hI : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact isAlgebraic_one.neg
  have he : IsAlgebraic ℚ (Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact (hc.algebraMap (A := ℂ)).add ((hs.algebraMap (A := ℂ)).mul hI)
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      ((Real.pi * x : ℝ) : ℂ) * Complex.I + ((Real.pi * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_add]
  exact he.mul he

private lemma clear_den {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (y : K) :
    ∃ (A : ℕ) (a : 𝓞 K), 0 < A ∧ σ (a : K) = (A : ℂ) * σ y := by
  have hy : IsAlgebraic ℤ y := (IsFractionRing.isAlgebraic_iff ℤ _ _).mpr (.of_finite ℚ y)
  obtain ⟨A, a, hA, ha⟩ := hy.exists_nsmul_eq (𝓞 K)
  refine ⟨A, a, Nat.pos_of_ne_zero hA, ?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap, ← ha, nsmul_eq_mul, map_mul, map_natCast]

/-- Adjoin both algebraic numbers and clear the two denominators separately. -/
theorem setup {x : ℝ} (hx : IsAlgebraic ℚ x)
    (hc : IsAlgebraic ℚ (Real.cos (Real.pi * x))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      ∃ (σ : K →+* ℂ) (A D : ℕ) (a b : 𝓞 K), 0 < A ∧ 0 < D ∧
        σ (a : K) = (A : ℂ) * (x : ℂ) ∧
        σ (b : K) = (D : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))
  have hx' : IsAlgebraic ℚ (x : ℂ) := hx.algebraMap (A := ℂ)
  have hz : IsAlgebraic ℚ z := exp_algebraic_of_cos hc
  let K := IntermediateField.adjoin ℚ ({(x : ℂ), z} : Set ℂ)
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin_pair hx'.isIntegral hz.isIntegral
  have : NumberField K := NumberField.of_module_finite ℚ K
  let σ : K →+* ℂ := K.val.toRingHom
  obtain ⟨A, a, hA, ha⟩ :=
    clear_den σ (IntermediateField.AdjoinPair.gen₁ ℚ (x : ℂ) z)
  obtain ⟨D, b, hD, hb⟩ :=
    clear_den σ (IntermediateField.AdjoinPair.gen₂ ℚ (x : ℂ) z)
  exact ⟨K, inferInstance, inferInstance, σ, A, D, a, b, hA, hD, ha, hb⟩

end GS

namespace GS
open NumberField Matrix

-- Uniform linear majorant for the bound in the number field Siegel lemma.
lemma siegel_bound (D : ℝ) {p q : ℕ} (hp : 0 < p) (hpq : 2 * p ≤ q)
    {A : ℝ} (hA : 1 ≤ A) :
    D * (D * q * A) ^ ((p : ℝ) / (q - p)) ≤ (max 1 |D|) ^ 2 * q * A := by
  let E := max 1 |D|
  have hE : 1 ≤ E := le_max_left ..
  have hD : |D| ≤ E := le_max_right ..
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hq' : 0 < (q : ℝ) - p := sub_pos.mpr (by exact_mod_cast (show p < q by omega))
  have he : (p : ℝ) / (q - p) ≤ 1 := by
    rw [div_le_iff₀ hq']
    linarith [show 2 * (p : ℝ) ≤ q by exact_mod_cast hpq]
  have hbase : 1 ≤ E * q * A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hE hq) hA
  have hle : |D * q * A| ≤ E * q * A := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q), abs_of_nonneg (by linarith : 0 ≤ A)]
    gcongr
  calc
    _ ≤ |D * (D * q * A) ^ ((p : ℝ) / (q - p))| := le_abs_self _
    _ = |D| * |(D * q * A) ^ ((p : ℝ) / (q - p))| := abs_mul _ _
    _ ≤ E * (E * q * A) ^ ((p : ℝ) / (q - p)) := by
      apply mul_le_mul hD _ (abs_nonneg _) (zero_le_one.trans hE)
      exact (Real.abs_rpow_le_abs_rpow ..).trans
        (Real.rpow_le_rpow (abs_nonneg _) hle (div_nonneg (Nat.cast_nonneg _) hq'.le))
    _ ≤ E * (E * q * A) ^ (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase he) (zero_le_one.trans hE)
    _ = E ^ 2 * q * A := by simp only [Real.rpow_one, sq, mul_assoc]

theorem small_kernel (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {α β : Type} [Fintype α] [Fintype β],
      0 < Fintype.card α → 2 * Fintype.card α ≤ Fintype.card β →
      ∀ (a : Matrix α β (𝓞 K)), a ≠ 0 → ∀ A : ℝ, 1 ≤ A →
      (∀ i j, house (a i j : K) ≤ A) →
      ∃ c : β → 𝓞 K, c ≠ 0 ∧ a *ᵥ c = 0 ∧ ∀ j, house (c j : K) ≤ C * Fintype.card β * A := by
  classical
  exact ⟨(max 1 |(_ : ℝ)|) ^ 2, one_le_pow₀ (le_max_left ..),
    fun {α β} _ _ hp hpq a ha A hA hb ↦
      (house.exists_ne_zero_int_vec_house_le K a ha hp
        (show Fintype.card α < Fintype.card β by omega) rfl hb rfl).imp fun c hc ↦
          ⟨hc.1, hc.2.1, fun j ↦ (hc.2.2 j).trans (siegel_bound _ hp hpq hA)⟩⟩

theorem liouville {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) {a : K}
    (ha : IsIntegral ℤ a) (hne : a ≠ 0) :
    1 ≤ ‖σ a‖ * house a ^ (Module.finrank ℚ K - 1) := by
  apply le_trans _ (norm_norm_le_norm_mul_house_pow a σ)
  let b : 𝓞 K := ⟨a, ha⟩
  have hb : b ≠ 0 := fun h ↦ hne (congrArg (fun t : 𝓞 K ↦ (t : K)) h)
  change 1 ≤ ‖Algebra.norm ℚ (b : K)‖
  rw [← Rat.norm_cast_real, Real.norm_eq_abs, ← Algebra.coe_norm_int, Rat.cast_intCast,
    ← Int.cast_abs, ← Int.cast_one, Int.cast_le]
  exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hb)

end GS

namespace GS
open Filter Topology Metric

/-- Divide an entire function by a centered monomial, filling in the removable value. -/
lemma extract_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ} {M : ℕ}
    (h : M ≤ analyticOrderAt f a) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = (z - a) ^ M * g z := by
  classical
  obtain ⟨u, hu, hfu⟩ := (natCast_le_analyticOrderAt (hf.analyticAt a)).mp h
  let g (z : ℂ) := if z = a then u z else f z / (z - a) ^ M
  refine ⟨g, ?_, ?_⟩
  · intro z
    by_cases hz : z = a
    · subst z
      apply AnalyticAt.differentiableAt
      apply hu.congr
      filter_upwards [hfu] with y hy
      by_cases hy' : y = a
      · simp [g, hy']
      · simp [g, hy', hy, smul_eq_mul, pow_ne_zero M (sub_ne_zero.mpr hy')]
    · have hd : DifferentiableAt ℂ (fun w ↦ f w / (w - a) ^ M) z :=
        (hf z).div (by fun_prop) (pow_ne_zero M (sub_ne_zero.mpr hz))
      apply hd.congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hz] with y hy
      simp [g, hy]
  · intro z
    by_cases hz : z = a
    · subst z
      simpa [g, smul_eq_mul] using hfu.self_of_nhds
    · simp only [g, if_neg hz, mul_div_cancel₀ _ (pow_ne_zero M (sub_ne_zero.mpr hz))]

/-- Apply the maximum modulus principle after removing each of the prescribed zeros.
The same point on the large circle witnesses all the comparisons. -/
lemma schwarz_point {f : ℂ → ℂ} (hf : Differentiable ℂ f) {n M k : ℕ} (hn : 0 < n)
    (hk : k ≤ n) (hz : ∀ j : ℕ, j < k → M ≤ analyticOrderAt f (j : ℂ))
    {z : ℂ} (hZ : z ∈ sphere (n : ℂ) 1) :
    ∃ w ∈ sphere (n : ℂ) (9 * (n : ℝ)), ‖f z‖ * (2 : ℝ) ^ (M * k) ≤ ‖f w‖ := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hz' := mem_sphere.mp hZ
  induction k generalizing f with
  | zero =>
    have hmem : z ∈ ball (n : ℂ) (9 * (n : ℝ)) := mem_ball.mpr (by linarith)
    obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
      isBounded_ball ⟨z, hmem⟩ hf.diffContOnCl
    refine ⟨w, frontier_ball_subset_sphere hw, ?_⟩
    simpa using (show ‖f z‖ ≤ ‖f w‖ from hmax (subset_closure hmem))
  | succ k ih =>
    obtain ⟨g, hg, hfg⟩ := extract_zero hf (hz k (Nat.lt_succ_self k))
    have hzg : ∀ j : ℕ, j < k → M ≤ analyticOrderAt g (j : ℂ) := by
      intro j hj
      have h := hz j (Nat.lt_succ_of_lt hj)
      let p : ℂ → ℂ := fun w ↦ (w - k) ^ M
      have hp : AnalyticAt ℂ p (j : ℂ) := by unfold p; fun_prop
      have hp0 : p (j : ℂ) ≠ 0 :=
        pow_ne_zero _ (sub_ne_zero.mpr (by exact_mod_cast hj.ne))
      have he : f = p * g := funext hfg
      rwa [he, analyticOrderAt_mul hp (hg.analyticAt _), hp.analyticOrderAt_eq_zero.mpr hp0,
        zero_add] at h
    obtain ⟨w, hw, hgw⟩ := ih hg (by omega) hzg
    refine ⟨w, hw, ?_⟩
    have hkw : ‖z - (k : ℂ)‖ * 2 ≤ ‖w - (k : ℂ)‖ := by
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
      have ht : dist (n : ℂ) (k : ℂ) ≤ n + (k : ℝ) := by
        simpa [dist_eq_norm] using norm_sub_le (n : ℂ) (k : ℂ)
      rw [← dist_eq_norm, ← dist_eq_norm]
      linarith only [hn', hkn, ht, hz', mem_sphere.mp hw, dist_triangle z (n : ℂ) (k : ℂ),
        dist_triangle w (k : ℂ) (n : ℂ), dist_comm (k : ℂ) (n : ℂ)]
    rw [hfg, hfg, norm_mul, norm_mul, norm_pow, norm_pow, Nat.mul_succ, pow_add]
    calc
      _ = (‖z - (k : ℂ)‖ * 2) ^ M * (‖g z‖ * 2 ^ (M * k)) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hkw M) hgw
        (by positivity) (by positivity)

theorem schwarz {f : ℂ → ℂ} (hf : Differentiable ℂ f) {n M : ℕ} (hn : 0 < n)
    (hz : ∀ j : ℕ, j < n → ∀ m : ℕ, m < M → iteratedDeriv m f (j : ℂ) = 0)
    {B : ℝ} (_hB : 0 ≤ B) (hb : ∀ z : ℂ, ‖z‖ ≤ 10 * (n : ℝ) → ‖f z‖ ≤ B)
    (m : ℕ) :
    ‖iteratedDeriv m f (n : ℂ)‖ * (2 : ℝ) ^ (M * n) ≤ m.factorial * B := by
  have hC : ∀ z ∈ sphere (n : ℂ) 1, ‖f z‖ ≤ B / (2 : ℝ) ^ (M * n) := by
    intro z hZ
    obtain ⟨w, hw, h⟩ := schwarz_point (M := M) hf hn le_rfl (fun j hj ↦
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.analyticAt _)).mpr (hz j hj)) hZ
    apply (le_div_iff₀ (by positivity)).mpr
    refine h.trans (hb w ?_)
    have ht := dist_triangle w (n : ℂ) 0
    rw [dist_zero_right, dist_zero_right, Complex.norm_natCast, mem_sphere.mp hw] at ht
    linarith
  apply (le_div_iff₀ (by positivity)).mp
  simpa only [one_pow, div_one, ← mul_div_assoc] using
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m zero_lt_one hf.diffContOnCl hC

end GS

namespace GS

/-- Irrationality gives distinct nodes for the Vandermonde matrix in the sampling index. -/
private lemma exp_pow_injective {x : ℝ} (hx : Irrational x) (L : ℕ) :
    Function.Injective (fun k : Fin L =>
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ k.val) := by
  intro i j hij
  simp only [← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at hij
  obtain ⟨a, ha⟩ := hij
  by_contra hne
  have hd : (i.val : ℤ) - j.val ≠ 0 := by omega
  apply (hx.intCast_mul hd).ne_int a
  apply Complex.ofReal_injective
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply mul_right_cancel₀ (show 2 * (Real.pi : ℂ) * Complex.I ≠ 0 from
    mul_ne_zero (mul_ne_zero two_ne_zero hp) Complex.I_ne_zero)
  linear_combination ha

/-- Two Vandermonde systems, first in the sample and then in the derivative,
    force a nonzero jet for every nonzero family of coefficients. -/
theorem exists_nonzero {x : ℝ} (hx : Irrational x) {L : ℕ} {c : Fin L × Fin L → ℂ}
    (hc : c ≠ 0) :
    ∃ n : ℕ, ∃ m : ℕ, m < L ∧
      (∑ i : Fin L × Fin L, c i * ((i.1.val : ℂ) + (i.2.val : ℂ) * (x : ℂ)) ^ m *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (i.2.val * n)) ≠ 0 := by
  by_contra! h
  apply hc
  have hrow (m : Fin L) :
      (fun k : Fin L => ∑ j : Fin L, c (j, k) *
        ((j.val : ℂ) + (k.val : ℂ) * (x : ℂ)) ^ m.val) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (exp_pow_injective hx L)
    intro n
    simp only [Finset.sum_mul, ← pow_mul]
    rw [Finset.sum_comm]
    simpa only [Fintype.sum_prod_type] using h n.val m.val m.isLt
  funext ⟨j, k⟩
  have hinj : Function.Injective (fun l : Fin L =>
      (l.val : ℂ) + (k.val : ℂ) * (x : ℂ)) := by
    intro a b hab
    exact Fin.ext (Nat.cast_injective (add_right_cancel hab))
  exact congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (v := fun l => c (l, k)) hinj (fun m => congrFun (hrow m) k)) j

end GS

namespace GS
open Finset

noncomputable def tau : ℂ := 2 * (Real.pi : ℂ) * Complex.I

lemma one_le_tau : 1 ≤ ‖tau‖ := by
  simp only [tau, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one, RCLike.norm_ofNat]
  linarith [Real.pi_gt_three]

variable {L : ℕ}

noncomputable def jet (x : ℝ) (c : Fin L × Fin L → ℂ) (n m : ℕ) : ℂ :=
  ∑ i, c i * ((i.1.val : ℂ) + (i.2.val : ℂ) * (x : ℂ)) ^ m *
    Complex.exp (tau * x) ^ (i.2.val * n)

noncomputable def aux (x : ℝ) (c : Fin L × Fin L → ℂ) (z : ℂ) : ℂ :=
  ∑ i, c i * Complex.exp (tau * ((i.1.val : ℂ) + (i.2.val : ℂ) * (x : ℂ)) * z)

lemma entire (x : ℝ) (c : Fin L × Fin L → ℂ) : Differentiable ℂ (aux x c) := by
  unfold aux
  fun_prop

lemma jet_formula (x : ℝ) (c : Fin L × Fin L → ℂ) (n m : ℕ) :
    iteratedDeriv m (aux x c) (n : ℂ) = tau ^ m * jet x c n m := by
  unfold aux jet
  rw [iteratedDeriv_fun_sum (by intros; fun_prop), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
  have he : tau * ((i.1.val : ℂ) + (i.2.val : ℂ) * (x : ℂ)) * (n : ℂ) =
      ((i.1.val * n : ℕ) : ℂ) * tau + ((i.2.val * n : ℕ) : ℂ) * (tau * x) := by
    push_cast
    ring
  rw [he, Complex.exp_add, show Complex.exp ((↑(i.1.val * n) : ℂ) * tau) = 1 from
    Complex.exp_nat_mul_two_pi_mul_I _, Complex.exp_nat_mul, mul_pow]
  ring

lemma jet_le_deriv (x : ℝ) (c : Fin L × Fin L → ℂ) (n m : ℕ) :
    ‖jet x c n m‖ ≤ ‖iteratedDeriv m (aux x c) (n : ℂ)‖ := by
  rw [jet_formula, norm_mul, norm_pow]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_tau)

/-- One exponential on the disk of radius ten times the number of samples. -/
lemma growth_term {x : ℝ} {T n : ℕ}
    (hX : Real.exp (10 * ‖tau‖ * (1 + ‖x‖)) ≤ T)
    (i : Fin L × Fin L) {z : ℂ} (hz : ‖z‖ ≤ 10 * (n : ℝ)) :
    ‖Complex.exp (tau * ((i.1.val : ℂ) + (i.2.val : ℂ) * (x : ℂ)) * z)‖ ≤
      (T : ℝ) ^ (L * n) := by
  have hi : (i.1.val : ℝ) ≤ L := by exact_mod_cast i.1.isLt.le
  have hj : (i.2.val : ℝ) ≤ L := by exact_mod_cast i.2.isLt.le
  refine (Complex.norm_exp_le_exp_norm _).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hX (L * n))
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul, norm_mul, norm_mul]
  calc
    _ ≤ ‖tau‖ * (‖(i.1.val : ℂ)‖ + ‖(i.2.val : ℂ) * (x : ℂ)‖) * (10 * (n : ℝ)) := by
      gcongr
      exact norm_add_le _ _
    _ ≤ ‖tau‖ * ((L : ℝ) + L * ‖x‖) * (10 * (n : ℝ)) := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_real]
      gcongr
    _ = _ := by ring

end GS

namespace GS
open NumberField Finset

variable {K : Type} [Field K] [NumberField K] {L : ℕ}

/-- The matrix entry at sample n, derivative m, after clearing the two denominators. -/
noncomputable def entry (A D : ℕ) (a b : 𝓞 K) (n m : ℕ) (i : Fin L × Fin L) : 𝓞 K :=
  ((i.1.val : 𝓞 K) * A + (i.2.val : 𝓞 K) * a) ^ m *
    (b ^ i.2.val * (D : 𝓞 K) ^ (L - i.2.val)) ^ n

noncomputable def moment (A D : ℕ) (a b : 𝓞 K) (c : Fin L × Fin L → 𝓞 K) (n m : ℕ) : 𝓞 K :=
  ∑ i, entry A D a b n m i * c i

lemma moment_eq {x : ℝ} {A D : ℕ} {a b : 𝓞 K} (σ : K →+* ℂ)
    (ha : σ (a : K) = (A : ℂ) * (x : ℂ))
    (hb : σ (b : K) = (D : ℂ) * Complex.exp (tau * x))
    (c : Fin L × Fin L → 𝓞 K) (n m : ℕ) :
    σ (moment A D a b c n m : K) =
      (A : ℂ) ^ m * (D : ℂ) ^ (L * n) * jet x (fun i => σ (c i : K)) n m := by
  unfold moment entry jet
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul, map_pow, map_add, map_natCast]
    at ha hb ⊢
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ha, hb]
  have he : ((D : ℂ) * Complex.exp (tau * x)) ^ i.2.val * (D : ℂ) ^ (L - i.2.val) =
      (D : ℂ) ^ L * Complex.exp (tau * x) ^ i.2.val := by
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le i.2.isLt.le]
  have ha' : (i.1.val : ℂ) * A + i.2.val * ((A : ℂ) * x) =
      (A : ℂ) * (i.1.val + (i.2.val : ℂ) * (x : ℂ)) := by ring
  rw [he, ha', mul_pow, mul_pow, pow_mul, pow_mul]
  ring

lemma house_nat (d : ℕ) : house (d : K) = d := by
  simpa using house_intCast (K := K) (d : ℤ)

lemma entry_bound {T N n m A D : ℕ} {a b : 𝓞 K}
    (hT : 1 ≤ (T : ℝ)) (hL : L = T ^ 3)
    (ha : (A : ℝ) + house (a : K) ≤ T) (hb : house (b : K) ≤ T)
    (hD : (D : ℝ) ≤ T) (hn : n ≤ N) (hm : m ≤ L * N) (i : Fin L × Fin L) :
    house (entry A D a b n m i : K) ≤ ((T : ℝ) ^ (L * N)) ^ 5 := by
  have hi : (i.1.val : ℝ) ≤ L := by exact_mod_cast i.1.isLt.le
  have hj : (i.2.val : ℝ) ≤ L := by exact_mod_cast i.2.isLt.le
  have h₁ : house ((i.1.val : K) * A + (i.2.val : K) * (a : K)) ≤ (T : ℝ) ^ 4 := by
    refine (house_add_le _ _).trans ?_
    rw [house_nat_mul, house_nat_mul, house_nat]
    calc
      _ ≤ (L : ℝ) * A + L * house (a : K) := by
        have := house_nonneg (a : K)
        gcongr
      _ ≤ (L : ℝ) * T := by rw [← mul_add]; gcongr
      _ = _ := by rw [hL, Nat.cast_pow]; ring
  have h₂ : house ((b : K) ^ i.2.val * (D : K) ^ (L - i.2.val)) ≤ (T : ℝ) ^ L := by
    refine (house_mul_le _ _).trans ?_
    calc
      _ ≤ house (b : K) ^ i.2.val * house (D : K) ^ (L - i.2.val) :=
        mul_le_mul (house_pow_le _ _) (house_pow_le _ _) (house_nonneg _)
          (pow_nonneg (house_nonneg _) _)
      _ ≤ (T : ℝ) ^ i.2.val * (T : ℝ) ^ (L - i.2.val) := by
        rw [house_nat]
        have := house_nonneg (b : K)
        gcongr
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le i.2.isLt.le]
  unfold entry
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_add, map_natCast] at h₁ h₂ ⊢
  refine (house_mul_le _ _).trans ?_
  have h₃ := (house_pow_le _ m).trans (pow_le_pow_left₀ (house_nonneg _) h₁ m)
  have h₄ := (house_pow_le _ n).trans (pow_le_pow_left₀ (house_nonneg _) h₂ n)
  refine (mul_le_mul h₃ h₄ (house_nonneg _) (by positivity)).trans ?_
  calc
    _ ≤ ((T : ℝ) ^ 4) ^ (L * N) * ((T : ℝ) ^ L) ^ N :=
      mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ hT) hm) (pow_le_pow_right₀ (one_le_pow₀ hT) hn)
        (by positivity) (by positivity)
    _ = _ := by rw [pow_right_comm _ 4, ← pow_mul _ L, ← pow_succ]

end GS

namespace GS
open NumberField Matrix Finset

lemma card_bound {L T : ℕ} {W : ℝ} (hL : L = T ^ 3) (hW : (T : ℝ) ≤ W) :
    (Fintype.card (Fin L × Fin L) : ℝ) ≤ W ^ 6 := by
  rw [Fintype.card_prod, Fintype.card_fin, hL, ← pow_add, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg T) hW 6

variable {K : Type} [Field K] [NumberField K] {L M T : ℕ}

/-- Impose M orders of vanishing at each of T points, using L² unknowns. -/
lemma auxiliary {A D : ℕ} {a b : 𝓞 K} (hT : 2 ≤ T) (hL : L = T ^ 3) (hM : M = L * T)
    (hC : (small_kernel K).choose ≤ (T : ℝ))
    (ha : (A : ℝ) + house (a : K) ≤ T) (hb : house (b : K) ≤ T) (hD : (D : ℝ) ≤ T) :
    ∃ c : Fin L × Fin L → 𝓞 K, c ≠ 0 ∧
      (∀ n : ℕ, n < T → ∀ m : ℕ, m < M → moment A D a b c n m = 0) ∧
      ∀ i, house (c i : K) ≤ ((T : ℝ) ^ M) ^ 12 := by
  have ht : 0 < T := by omega
  have ht' : 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have hl : 0 < L := hL.symm ▸ pow_pos ht 3
  have hm : 0 < M := hM.symm ▸ Nat.mul_pos hl ht
  let R : Matrix (Fin T × Fin M) (Fin L × Fin L) (𝓞 K) :=
    Matrix.of fun p i => entry A D a b p.1.val p.2.val i
  have hR : R ≠ 0 := by
    intro h
    have h0 := congrArg (fun r : Matrix (Fin T × Fin M) (Fin L × Fin L) (𝓞 K) =>
      r (⟨0, ht⟩, ⟨0, hm⟩) (⟨0, hl⟩, ⟨0, hl⟩)) h
    simp [R, entry] at h0
  have hp : 0 < Fintype.card (Fin T × Fin M) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Nat.mul_pos ht hm
  have hpq : 2 * Fintype.card (Fin T × Fin M) ≤ Fintype.card (Fin L × Fin L) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc
      _ ≤ T * (T * M) := Nat.mul_le_mul_right _ hT
      _ = L * L := by rw [hM, hL]; ring
  let W := (T : ℝ) ^ M
  have hW : (T : ℝ) ≤ W := le_self_pow₀ ht' hm.ne'
  have h1 : 1 ≤ W := ht'.trans hW
  have hcoeff (p : Fin T × Fin M) (i : Fin L × Fin L) : house (R p i : K) ≤ W ^ 5 := by
    unfold W
    rw [hM]
    exact entry_bound ht' hL ha hb hD p.1.isLt.le (p.2.isLt.le.trans hM.le) i
  obtain ⟨c, hc, hz, hbound⟩ := (small_kernel K).choose_spec.2 hp hpq R hR (W ^ 5)
    (one_le_pow₀ h1) hcoeff
  refine ⟨c, hc, ?_, ?_⟩
  · intro n hn m hmn
    exact congrFun hz (⟨n, hn⟩, ⟨m, hmn⟩)
  · intro i
    refine (hbound i).trans ?_
    calc
      _ ≤ W * W ^ 6 * W ^ 5 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hC.trans hW) (card_bound hL hW) (Nat.cast_nonneg _) (by positivity))
          (by positivity)
      _ = W ^ 12 := by ring

end GS

namespace GS
open NumberField Finset

variable {K : Type} [Field K] [NumberField K] {L T M n m : ℕ} {W : ℝ}

lemma first_sample {x : ℝ} (hx : Irrational x) {c : Fin L × Fin L → ℂ}
    (hc : c ≠ 0) (hLM : L ≤ M) :
    ∃ n : ℕ, (∀ j : ℕ, j < n → ∀ m : ℕ, m < M → iteratedDeriv m (aux x c) (j : ℂ) = 0) ∧
      ∃ m : ℕ, m < M ∧ jet x c n m ≠ 0 := by
  classical
  have h : ∃ n : ℕ, ∃ m : ℕ, m < M ∧ jet x c n m ≠ 0 := by
    obtain ⟨n, m, hm, he⟩ := exists_nonzero hx hc
    exact ⟨n, m, hm.trans_le hLM, he⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  intro j hj m hm
  have hz : jet x c j m = 0 := by
    by_contra hne
    exact Nat.find_min h hj ⟨m, hm, hne⟩
  rw [jet_formula, hz, mul_zero]

lemma moment_bound {A D : ℕ} {a b : 𝓞 K} {c : Fin L × Fin L → 𝓞 K}
    (hW : 0 ≤ W) (hcard : (Fintype.card (Fin L × Fin L) : ℝ) ≤ W ^ 6)
    (hc : ∀ i, house (c i : K) ≤ W ^ 12)
    (he : ∀ i : Fin L × Fin L, house (entry A D a b n m i : K) ≤ W ^ 5) :
    house (moment A D a b c n m : K) ≤ W ^ 23 := by
  unfold moment
  rw [RingOfIntegers.coe_eq_algebraMap, map_sum]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin L × Fin L, W ^ 5 * W ^ 12 := by
      refine sum_le_sum fun i _ => ?_
      rw [map_mul]
      exact (house_mul_le _ _).trans
        (mul_le_mul (he i) (hc i) (house_nonneg _) (by positivity))
    _ = (Fintype.card (Fin L × Fin L) : ℝ) * (W ^ 5 * W ^ 12) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ W ^ 6 * (W ^ 5 * W ^ 12) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

lemma growth {x : ℝ} {c : Fin L × Fin L → ℂ}
    (hX : Real.exp (10 * ‖tau‖ * (1 + ‖x‖)) ≤ T)
    (hW : W = (T : ℝ) ^ (L * n)) (hcard : (Fintype.card (Fin L × Fin L) : ℝ) ≤ W ^ 6)
    (hc : ∀ i, ‖c i‖ ≤ W ^ 12) (z : ℂ) (hz : ‖z‖ ≤ 10 * (n : ℝ)) :
    ‖aux x c z‖ ≤ W ^ 19 := by
  have hw : 0 ≤ W := by rw [hW]; positivity
  unfold aux
  calc
    _ ≤ ∑ _i : Fin L × Fin L, W ^ 12 * W := by
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hc i) ((growth_term hX i hz).trans hW.ge) (norm_nonneg _) (by positivity)
    _ = (Fintype.card (Fin L × Fin L) : ℝ) * (W ^ 12 * W) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ W ^ 6 * (W ^ 12 * W) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

lemma factorial_bound (hT : 1 ≤ (T : ℝ)) (hL : L = T ^ 3) (hm : m ≤ L * T)
    (hn : T ≤ n) : (m.factorial : ℝ) ≤ ((T : ℝ) ^ (L * n)) ^ 4 := by
  have hm4 : m ≤ T ^ 4 := hm.trans (by rw [hL, pow_succ T 3])
  have hmn : m ≤ L * n := hm.trans (Nat.mul_le_mul_left _ hn)
  calc
    _ ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
    _ ≤ ((T : ℝ) ^ 4) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm4) _
    _ ≤ ((T : ℝ) ^ 4) ^ (L * n) := pow_le_pow_right₀ (one_le_pow₀ hT) hmn
    _ = _ := pow_right_comm _ _ _

/-- The analytic upper bound on the cleared algebraic integer, with all
losses expressed in powers of W = T^(L*n). -/
lemma upper {x : ℝ} {c : Fin L × Fin L → ℂ} {A D : ℕ} {s : ℂ}
    (hT : 1 ≤ (T : ℝ)) (hL : L = T ^ 3) (hM : M = L * T)
    (hn : T ≤ n) (hn' : 0 < n) (hm : m < M)
    (hA : (A : ℝ) ≤ T) (hD : (D : ℝ) ≤ T)
    (hX : Real.exp (10 * ‖tau‖ * (1 + ‖x‖)) ≤ T)
    (hW : W = (T : ℝ) ^ (L * n)) (hcard : (Fintype.card (Fin L × Fin L) : ℝ) ≤ W ^ 6)
    (hc : ∀ i, ‖c i‖ ≤ W ^ 12)
    (hz : ∀ j : ℕ, j < n → ∀ r : ℕ, r < M → iteratedDeriv r (aux x c) (j : ℂ) = 0)
    (hs : s = (A : ℂ) ^ m * (D : ℂ) ^ (L * n) * jet x c n m) :
    ‖s‖ * (2 : ℝ) ^ (M * n) ≤ W ^ 25 := by
  have hw : 0 ≤ W := by rw [hW]; positivity
  have hfac : (m.factorial : ℝ) ≤ W ^ 4 := by
    rw [hW]
    exact factorial_bound hT hL (hm.le.trans hM.le) hn
  have hden : (A : ℝ) ^ m * (D : ℝ) ^ (L * n) ≤ W * W := by
    rw [hW]
    apply mul_le_mul _ (pow_le_pow_left₀ (Nat.cast_nonneg _) hD _) (by positivity) (by positivity)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hA m).trans ?_
    exact pow_le_pow_right₀ hT (hm.le.trans (hM.le.trans (Nat.mul_le_mul_left _ hn)))
  have hder := schwarz (entire x c) hn' hz (by positivity : 0 ≤ W ^ 19) (growth hX hW hcard hc) m
  rw [hs, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
    mul_assoc]
  calc
    _ ≤ W * W * ((m.factorial : ℝ) * W ^ 19) := by
      apply mul_le_mul hden _ (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_right (jet_le_deriv x c n m) (by positivity)).trans hder
    _ ≤ W * W * (W ^ 4 * W ^ 19) := by gcongr
    _ = _ := by ring

end GS

namespace GS
open NumberField Filter Topology

/-- Only one asymptotic fact is needed. The degree E is fixed before T is chosen. -/
lemma parameter (B : ℝ) (E : ℕ) :
    ∃ T : ℕ, 2 ≤ T ∧ B ≤ T ∧ (T : ℝ) ^ E < 2 ^ T := by
  have hB : ∀ᶠ T : ℕ in atTop, B ≤ (T : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)
  have he := (tendsto_pow_const_div_const_pow_of_one_lt E (by norm_num : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds zero_lt_one)
  obtain ⟨T, ht, hb, hp⟩ := ((eventually_ge_atTop 2).and (hB.and he)).exists
  exact ⟨T, ht, hb, (div_lt_one (by positivity : (0 : ℝ) < 2 ^ T)).mp hp⟩

variable {K : Type} [Field K] [NumberField K]

lemma incompatible {T L M n : ℕ} {W : ℝ} (σ : K →+* ℂ) (v : 𝓞 K)
    (hM : M = L * T) (hln : 0 < L * n)
    (hT : (T : ℝ) ^ (25 + 23 * (Module.finrank ℚ K - 1)) < 2 ^ T)
    (hW : W = (T : ℝ) ^ (L * n)) (hv : (v : K) ≠ 0)
    (hh : house (v : K) ≤ W ^ 23)
    (hu : ‖σ (v : K)‖ * (2 : ℝ) ^ (M * n) ≤ W ^ 25) : False := by
  let d := Module.finrank ℚ K - 1
  have hw : 0 ≤ W := by rw [hW]; positivity
  have hlo : 1 ≤ ‖σ (v : K)‖ * house (v : K) ^ d := liouville σ v.isIntegral_coe hv
  have hbad : (2 : ℝ) ^ (M * n) < 2 ^ (M * n) := by
    calc
      _ ≤ (‖σ (v : K)‖ * house (v : K) ^ d) * (2 : ℝ) ^ (M * n) :=
        le_mul_of_one_le_left (by positivity) hlo
      _ = (‖σ (v : K)‖ * (2 : ℝ) ^ (M * n)) * house (v : K) ^ d := mul_right_comm _ _ _
      _ ≤ W ^ 25 * (W ^ 23) ^ d :=
        mul_le_mul hu (pow_le_pow_left₀ (house_nonneg _) hh d)
          (pow_nonneg (house_nonneg _) d) (by positivity)
      _ = ((T : ℝ) ^ (25 + 23 * d)) ^ (L * n) := by
        rw [← pow_mul, ← pow_add, hW, pow_right_comm]
      _ < ((2 : ℝ) ^ T) ^ (L * n) := pow_lt_pow_left₀ hT (by positivity) hln.ne'
      _ = _ := by rw [← pow_mul, hM, mul_comm L T, mul_assoc]
  exact lt_irrefl _ hbad

/-- Gelfond's auxiliary function argument at the period 2πi. -/
theorem exclude {x : ℝ} (hx : Irrational x) (σ : K →+* ℂ) {A D : ℕ} {a b : 𝓞 K}
    (hA : 0 < A) (hD : 0 < D)
    (ha : σ (a : K) = (A : ℂ) * (x : ℂ))
    (hb : σ (b : K) = (D : ℂ) * Complex.exp (tau * x)) : False := by
  obtain ⟨T, ht, hB, hT⟩ := parameter
    (max (small_kernel K).choose (max ((A : ℝ) + house (a : K))
      (max (house (b : K)) (max (D : ℝ) (Real.exp (10 * ‖tau‖ * (1 + ‖x‖)))))))
    (25 + 23 * (Module.finrank ℚ K - 1))
  simp only [max_le_iff] at hB
  obtain ⟨hC, ha', hb', hD', hX⟩ := hB
  have ht0 : 0 < T := by omega
  have ht1 : 1 ≤ (T : ℝ) := by exact_mod_cast ht0
  let L := T ^ 3
  let M := L * T
  have hl : 0 < L := pow_pos ht0 _
  have hlm : L ≤ M := le_mul_of_one_le_right (Nat.zero_le _) ht0
  obtain ⟨c, hne, hzero, hsize⟩ := auxiliary (L := L) (M := M) ht rfl rfl hC ha' hb' hD'
  let u : Fin L × Fin L → ℂ := fun i => σ (c i : K)
  have hu : u ≠ 0 := by
    intro h
    apply hne
    funext i
    apply RingOfIntegers.ext
    apply σ.injective
    simpa only [u, Pi.zero_apply, RingOfIntegers.coe_eq_algebraMap, map_zero] using congrFun h i
  obtain ⟨n, hz, m, hm, hj⟩ := first_sample hx hu hlm
  let v := moment A D a b c n m
  have he : σ (v : K) = (A : ℂ) ^ m * (D : ℂ) ^ (L * n) * jet x u n m :=
    moment_eq σ ha hb c n m
  have hv : (v : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hA.ne'))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr hD.ne'))) hj) he.symm
  have hn : T ≤ n := by
    by_contra! h
    apply hv
    unfold v
    rw [hzero n h m hm, RingOfIntegers.coe_eq_algebraMap, map_zero]
  have hn' := ht0.trans_le hn
  have hln := Nat.mul_pos hl hn'
  let W := (T : ℝ) ^ (L * n)
  have hW : (T : ℝ) ≤ W := le_self_pow₀ ht1 hln.ne'
  have hcard := card_bound (L := L) rfl hW
  have hmn : M ≤ L * n := Nat.mul_le_mul_left L hn
  have hc (i) : house (c i : K) ≤ W ^ 12 :=
    (hsize i).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ ht1 hmn) 12)
  have huc (i) : ‖u i‖ ≤ W ^ 12 := (norm_embedding_le_house (c i : K) σ).trans (hc i)
  have hA' : (A : ℝ) ≤ T := (le_add_of_nonneg_right (house_nonneg (a : K))).trans ha'
  exact incompatible σ v rfl hln hT rfl hv
    (moment_bound (by positivity : 0 ≤ W) hcard hc
      (entry_bound ht1 rfl ha' hb' hD' le_rfl (hm.le.trans hmn)))
    (upper ht1 rfl rfl hn hn' hm hA' hD' hX rfl hcard huc hz he)

end GS

theorem OMA.solution : OMA.R_mse_1264972_R1_H2_R1.H1 := by
  intro x hx ha hc
  obtain ⟨K, f, nf, σ, A, D, a, b, hA, hD, ha', hb'⟩ := GS.setup ha hc
  exact GS.exclude hx σ hA hD ha' hb'
