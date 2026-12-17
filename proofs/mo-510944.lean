import OMAStatements.S_mo_510944
import Mathlib

namespace OMA.P_mo_510944

open MeasureTheory Set Filter Topology Real
open scoped BigOperators ContDiff

/-!
# Disproof of `mo-510944` (Boundary version of weak Harnack inequality)

We construct in dimension `n = 2` a family of smooth symmetric uniformly elliptic matrix fields
`A_m` on `B₁ ⊂ ℝ²` with **uniform** ellipticity bounds `λ = 1 / K₀` and `Λ = K₀` independent of `m`,
together with `A_m`-harmonic functions `u_m ∈ C(B̄₁) ∩ C^∞(B₁) ∩ H¹(B₁)` satisfying:
- `u_m ≤ 1` in `B₁`,
- `μH[1]({x ∈ ∂B₁ | u_m(x) ≤ 0}) ≥ 1/2`,
- `u_m(0) ≥ 1 - (48 / π) * (127 / 128) ^ (2 * m) → 1` as `m → ∞`.

The construction uses:
1. Smooth base-5 Riesz products `f_m(t) = ∏_{k < m} (1 - (1/2) cos(2π 5^k t))` whose antiderivatives
   `h_m(x) = ∫_0^x f_m` are uniformly `M₀`-quasisymmetric (`M₀ = 5 exp(5π)`) while
   `∫_0^1 √(f_m(t)) dt ≤ (127/128)^m → 0`.
2. Closed-form smooth Beurling–Ahlfors extensions `Φ_m = (U_m, V_m)` on the upper half-plane `ℍ`
   with uniform distortion `‖DΦ_m‖_F² / det(DΦ_m) ≤ K₀ = 4 M₀ (M₀ + 1)` and `Φ_m(0, 1) = (0, 1/2)`.
3. Conformal Cayley pullback `F_m = Φ_m ∘ Ψ : B₁ → ℍ`, matrix field
   `A_m = (det DF_m)⁻¹ adj(DF_m) adj(DF_m)ᵀ` satisfying `K₀⁻¹ I ≤ A_m ≤ K₀ I` and the exact 2D
   pullback identity `div(A_m ∇(w ∘ F_m)) = (det DF_m) (Δw ∘ F_m) = 0`.
4. Explicit shifted-`arctan` harmonic functions `w_m` on `{v > -σ} ⊃ ℍ̄` collapsing on `h_m(E_m)`
   while remaining `1 - O((127/128)^{2m})` at `(0, 1/2)`, with `|∇w_m(u, v)| = O((1 + u² + v²)⁻¹)`
   cancelling `|DΨ(z)| = O(|1 - z|⁻²)` so `|∇u_m|` is uniformly bounded on `B₁`.
-/

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ## Section 1: Base-5 Riesz product and signed base-5 integral lemma -/

private noncomputable def fFactor (k : ℕ) (t : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (5 : ℝ) ^ k * t)

private noncomputable def fSeg (a b : ℕ) (t : ℝ) : ℝ :=
  ∏ k ∈ Finset.Ico a b, fFactor k t

private noncomputable def fm (m : ℕ) (t : ℝ) : ℝ :=
  fSeg 0 m t

private noncomputable def hm (m : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, fm m t

private noncomputable def Hm (m : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, hm m t

private noncomputable def gFactor (c0 c1 c2 : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  c0 + c1 * Real.cos (2 * Real.pi * (5 : ℝ) ^ k * t) +
    c2 * Real.cos (2 * Real.pi * 2 * (5 : ℝ) ^ k * t)

private lemma fFactor_bounds (k : ℕ) (t : ℝ) :
    (1 / 2 : ℝ) ≤ fFactor k t ∧ fFactor k t ≤ (3 / 2 : ℝ) := by
  unfold fFactor
  have h1 := Real.neg_one_le_cos (2 * Real.pi * (5 : ℝ) ^ k * t)
  have h2 := Real.cos_le_one (2 * Real.pi * (5 : ℝ) ^ k * t)
  constructor <;> linarith

private lemma fFactor_pos (k : ℕ) (t : ℝ) : 0 < fFactor k t := by
  linarith [(fFactor_bounds k t).1]

private lemma fFactor_contDiff (k : ℕ) : ContDiff ℝ (∞ : WithTop ℕ∞) (fFactor k) := by
  unfold fFactor
  have hlin : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => 2 * Real.pi * (5 : ℝ) ^ k * t) :=
    contDiff_const.mul contDiff_id
  exact contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp hlin))

private lemma contDiff_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ (∞ : WithTop ℕ∞) (f i)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (1 : ℝ)))
  | @insert a s ha ih =>
    have heq : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      ext t; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma hasFDerivAt_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y)
      ((g x)⁻¹ • f' - (f x / (g x) ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) (-((g x ^ 2)⁻¹ • g')) x := by
    simpa [Function.comp_def] using (hasDerivAt_inv hgx).comp_hasFDerivAt x hg
  have hmul : HasFDerivAt (fun y => f y * (g y)⁻¹)
      (f x • (-((g x ^ 2)⁻¹ • g')) + (g x)⁻¹ • f') x := hf.mul hinv
  have hL : f x • (-((g x ^ 2)⁻¹ • g')) + (g x)⁻¹ • f' =
      (g x)⁻¹ • f' - (f x / (g x) ^ 2) • g' := by
    ext v
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, smul_eq_mul]
    field_simp [hgx]
    ring
  rw [← hL]
  have heq : (fun y => f y / g y) = fun y => f y * (g y)⁻¹ := by
    ext y; rw [div_eq_mul_inv]
  rw [heq]
  exact hmul

private lemma fSeg_contDiff (a b : ℕ) : ContDiff ℝ (∞ : WithTop ℕ∞) (fSeg a b) := by
  unfold fSeg
  exact contDiff_finset_prod (Finset.Ico a b) fFactor (fun k _ => fFactor_contDiff k)

private lemma fm_contDiff (m : ℕ) : ContDiff ℝ (∞ : WithTop ℕ∞) (fm m) :=
  fSeg_contDiff 0 m

private lemma fSeg_pos (a b : ℕ) (t : ℝ) : 0 < fSeg a b t := by
  unfold fSeg
  exact Finset.prod_pos (fun k _ => fFactor_pos k t)

private lemma fSeg_nonneg (a b : ℕ) (t : ℝ) : 0 ≤ fSeg a b t :=
  le_of_lt (fSeg_pos a b t)

private lemma fm_pos (m : ℕ) (t : ℝ) : 0 < fm m t := fSeg_pos 0 m t

private lemma fm_le_pow (m : ℕ) (t : ℝ) : fm m t ≤ (3 / 2 : ℝ) ^ m := by
  unfold fm fSeg
  have h := Finset.prod_le_prod (f := fun k => fFactor k t) (g := fun _ => (3 / 2 : ℝ))
    (s := Finset.Ico 0 m) (fun k _ => le_of_lt (fFactor_pos k t))
    (fun k _ => (fFactor_bounds k t).2)
  rw [Finset.prod_const, Nat.card_Ico, tsub_zero] at h
  exact h

private lemma fm_ge_pow (m : ℕ) (t : ℝ) : (1 / 2 : ℝ) ^ m ≤ fm m t := by
  unfold fm fSeg
  have h := Finset.prod_le_prod (f := fun _ => (1 / 2 : ℝ)) (g := fun k => fFactor k t)
    (s := Finset.Ico 0 m) (fun _ _ => by norm_num)
    (fun k _ => (fFactor_bounds k t).1)
  rw [Finset.prod_const, Nat.card_Ico, tsub_zero] at h
  exact h

private lemma fSeg_split {r m : ℕ} (hrm : r ≤ m) (t : ℝ) :
    fm m t = fSeg 0 r t * fSeg r m t := by
  unfold fm fSeg
  rw [← Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive 0 r m)]
  rw [Finset.Ico_union_Ico_eq_Ico (Nat.zero_le r) hrm]

private lemma fFactor_even (k : ℕ) (t : ℝ) : fFactor k (-t) = fFactor k t := by
  unfold fFactor
  have : 2 * Real.pi * (5 : ℝ) ^ k * (-t) = -(2 * Real.pi * (5 : ℝ) ^ k * t) := by ring
  rw [this, Real.cos_neg]

private lemma fFactor_periodic (k : ℕ) (t : ℝ) : fFactor k (t + 1) = fFactor k t := by
  unfold fFactor
  have h5 : ∃ z : ℤ, (5 : ℝ) ^ k = (z : ℝ) := ⟨(5 : ℤ) ^ k, by push_cast; rfl⟩
  rcases h5 with ⟨z, hz⟩
  have : 2 * Real.pi * (5 : ℝ) ^ k * (t + 1) =
      2 * Real.pi * (5 : ℝ) ^ k * t + (z : ℝ) * (2 * Real.pi) := by
    rw [hz]; ring
  rw [this, Real.cos_add_int_mul_two_pi]

private lemma fm_even (m : ℕ) (t : ℝ) : fm m (-t) = fm m t := by
  unfold fm fSeg
  exact Finset.prod_congr rfl (fun k _ => fFactor_even k t)

private lemma fm_periodic (m : ℕ) (t : ℝ) : fm m (t + 1) = fm m t := by
  unfold fm fSeg
  exact Finset.prod_congr rfl (fun k _ => fFactor_periodic k t)

private lemma fm_symm_one (m : ℕ) (t : ℝ) : fm m (1 - t) = fm m t := by
  have : (1 - t : ℝ) = (-t) + 1 := by ring
  rw [this, fm_periodic, fm_even]

private lemma hm_hasDerivAt (m : ℕ) (x : ℝ) : HasDerivAt (hm m) (fm m x) x := by
  unfold hm
  exact intervalIntegral.integral_hasDerivAt_right
    ((fm_contDiff m).continuous.intervalIntegrable 0 x)
    ((fm_contDiff m).continuous.stronglyMeasurableAtFilter volume (𝓝 x))
    (fm_contDiff m).continuous.continuousAt

private lemma hm_contDiff (m : ℕ) : ContDiff ℝ (∞ : WithTop ℕ∞) (hm m) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hm_hasDerivAt m x).differentiableAt, ?_⟩
  have hderiv : deriv (hm m) = fm m := funext fun x => (hm_hasDerivAt m x).deriv
  rw [hderiv]
  exact fm_contDiff m

private lemma Hm_hasDerivAt (m : ℕ) (x : ℝ) : HasDerivAt (Hm m) (hm m x) x := by
  unfold Hm
  exact intervalIntegral.integral_hasDerivAt_right
    ((hm_contDiff m).continuous.intervalIntegrable 0 x)
    ((hm_contDiff m).continuous.stronglyMeasurableAtFilter volume (𝓝 x))
    (hm_contDiff m).continuous.continuousAt

private lemma Hm_contDiff (m : ℕ) : ContDiff ℝ (∞ : WithTop ℕ∞) (Hm m) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (Hm_hasDerivAt m x).differentiableAt, ?_⟩
  have hderiv : deriv (Hm m) = hm m := funext fun x => (Hm_hasDerivAt m x).deriv
  rw [hderiv]
  exact hm_contDiff m

private lemma hm_sub (m : ℕ) (a b : ℝ) :
    hm m b - hm m a = ∫ t in a..b, fm m t := by
  unfold hm
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    ((fm_contDiff m).continuous.intervalIntegrable (μ := volume) 0 a)
    ((fm_contDiff m).continuous.intervalIntegrable (μ := volume) a b)
  linarith

private lemma hm_strictMono (m : ℕ) : StrictMono (hm m) := by
  intro a b hab
  have hsub := hm_sub m a b
  have hpos : 0 < ∫ t in a..b, fm m t := by
    have hlow : (1 / 2 : ℝ) ^ m * (b - a) ≤ ∫ t in a..b, fm m t := by
      have hconst : ∫ _ in a..b, ((1 / 2 : ℝ) ^ m) = (b - a) * (1 / 2 : ℝ) ^ m := by
        simp [intervalIntegral.integral_const]
      rw [mul_comm, ← hconst]
      exact intervalIntegral.integral_mono_on (le_of_lt hab)
        intervalIntegrable_const ((fm_contDiff m).continuous.intervalIntegrable a b)
        (fun t _ => fm_ge_pow m t)
    have hba : 0 < b - a := sub_pos.mpr hab
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    nlinarith
  linarith

private lemma hm_zero (m : ℕ) : hm m 0 = 0 := by
  simp [hm]

private lemma hm_neg (m : ℕ) (x : ℝ) : hm m (-x) = -hm m x := by
  unfold hm
  have hcomp := intervalIntegral.integral_comp_neg (f := fm m) (a := (0 : ℝ)) (b := x)
  simp only [neg_zero, fm_even] at hcomp
  rw [intervalIntegral.integral_symm (-x) 0, ← hcomp]

private lemma Hm_zero (m : ℕ) : Hm m 0 = 0 := by
  simp [Hm]

private lemma Hm_neg (m : ℕ) (x : ℝ) : Hm m (-x) = Hm m x := by
  unfold Hm
  have hcomp := intervalIntegral.integral_comp_neg (f := hm m) (a := (0 : ℝ)) (b := x)
  simp only [neg_zero, hm_neg, intervalIntegral.integral_neg] at hcomp
  rw [intervalIntegral.integral_symm (-x) 0, ← hcomp, neg_neg]

/-! ### Signed base-5 digit uniqueness and exact base-5 integral lemma -/

private def digit5 : Fin 5 → ℤ
  | ⟨0, _⟩ => -2
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2

private lemma digit5_eq_zero_iff (d : Fin 5) : digit5 d = 0 ↔ d = ⟨2, by decide⟩ := by
  fin_cases d <;> simp [digit5]

private lemma digit5_dvd_five {d : Fin 5} (h : (5 : ℤ) ∣ digit5 d) : d = ⟨2, by decide⟩ := by
  fin_cases d <;> simp [digit5] at h ⊢

private lemma signed_base5_unique :
    ∀ (n : ℕ) (σ : Fin n → Fin 5),
      (∑ l : Fin n, digit5 (σ l) * (5 : ℤ) ^ l.1) = 0 ↔
      σ = fun _ => ⟨2, by decide⟩ := by
  intro n
  induction n with
  | zero =>
    intro σ
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; simp
  | succ n ih =>
    intro σ
    constructor
    · intro hsum
      rw [Fin.sum_univ_succ] at hsum
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
      have hfactor : ∑ l : Fin n, digit5 (σ l.succ) * (5 * (5 : ℤ) ^ l.1) =
          5 * ∑ l : Fin n, digit5 (σ l.succ) * (5 : ℤ) ^ l.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => by ring)
      rw [hfactor] at hsum
      have hdvd : (5 : ℤ) ∣ digit5 (σ 0) := by
        refine ⟨-(∑ l : Fin n, digit5 (σ l.succ) * (5 : ℤ) ^ l.1), ?_⟩
        linarith
      have h0 : σ 0 = ⟨2, by decide⟩ := digit5_dvd_five hdvd
      have hd0 : digit5 (σ 0) = 0 := (digit5_eq_zero_iff _).mpr h0
      rw [hd0, zero_add] at hsum
      have htail : ∑ l : Fin n, digit5 (σ l.succ) * (5 : ℤ) ^ l.1 = 0 := by omega
      have hσtail := (ih (fun l => σ l.succ)).mp htail
      funext i
      refine Fin.cases h0 (fun l => ?_) i
      exact congrFun hσtail l
    · intro hσ
      subst hσ
      simp [digit5]

private lemma integral_cexp_int (A : ℝ) (N : ℤ) :
    ∫ u in A..(A + 1), Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) * (u : ℂ)) =
      if N = 0 then (1 : ℂ) else 0 := by
  by_cases hN : N = 0
  · subst hN
    simp [intervalIntegral.integral_const]
  · rw [if_neg hN]
    set c : ℂ := 2 * Real.pi * Complex.I * (N : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hN, or_self, not_false_eq_true]
    have hderiv : ∀ u ∈ Set.uIcc A (A + 1),
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (u : ℂ))) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
      have h2 := (Complex.hasDerivAt_exp (c * (u : ℂ))).comp u h1
      have h3 := h2.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h3
    have hint : IntervalIntegrable (fun u : ℝ => Complex.exp (c * (u : ℂ))) volume A (A + 1) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable A (A + 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (c * ((A + 1 : ℝ) : ℂ)) = Complex.exp (c * (A : ℂ)) := by
      have harg : c * ((A + 1 : ℝ) : ℂ) = c * (A : ℂ) + (N : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

private noncomputable def weight5 (c0 c1 c2 : ℝ) : Fin 5 → ℂ
  | ⟨0, _⟩ => ((c2 / 2 : ℝ) : ℂ)
  | ⟨1, _⟩ => ((c1 / 2 : ℝ) : ℂ)
  | ⟨2, _⟩ => (c0 : ℂ)
  | ⟨3, _⟩ => ((c1 / 2 : ℝ) : ℂ)
  | ⟨4, _⟩ => ((c2 / 2 : ℝ) : ℂ)

private lemma gFactor_as_cexp (c0 c1 c2 : ℝ) (l : ℕ) (u : ℝ) :
    ((gFactor c0 c1 c2 l u : ℝ) : ℂ) =
      ∑ d : Fin 5, weight5 c0 c1 c2 d *
        Complex.exp (2 * Real.pi * Complex.I * (digit5 d : ℂ) * ((5 : ℝ) ^ l : ℂ) * (u : ℂ)) := by
  unfold gFactor
  rw [Fin.sum_univ_five]
  simp only [weight5, digit5]
  push_cast
  rw [Complex.cos, Complex.cos]
  have e0 : Complex.exp (2 * ↑Real.pi * Complex.I * (-2 : ℂ) * 5 ^ l * ↑u) =
      Complex.exp (-(2 * ↑Real.pi * 2 * 5 ^ l * ↑u * Complex.I)) := by congr 1; ring
  have e1 : Complex.exp (2 * ↑Real.pi * Complex.I * (-1 : ℂ) * 5 ^ l * ↑u) =
      Complex.exp (-(2 * ↑Real.pi * 5 ^ l * ↑u * Complex.I)) := by congr 1; ring
  have e2 : Complex.exp (2 * ↑Real.pi * Complex.I * (0 : ℂ) * 5 ^ l * ↑u) = 1 := by simp
  have e3 : Complex.exp (2 * ↑Real.pi * Complex.I * (1 : ℂ) * 5 ^ l * ↑u) =
      Complex.exp (2 * ↑Real.pi * 5 ^ l * ↑u * Complex.I) := by congr 1; ring
  have e4 : Complex.exp (2 * ↑Real.pi * Complex.I * (2 : ℂ) * 5 ^ l * ↑u) =
      Complex.exp (2 * ↑Real.pi * 2 * 5 ^ l * ↑u * Complex.I) := by congr 1; ring
  rw [e0, e1, e2, e3, e4]
  ring

private lemma base5_integral_unit (c0 c1 c2 : ℝ) (n : ℕ) (A : ℝ) :
    ∫ u in A..(A + 1), (∏ l : Fin n, gFactor c0 c1 c2 l.1 u) = c0 ^ n := by
  have hC : ((∫ u in A..(A + 1), (∏ l : Fin n, gFactor c0 c1 c2 l.1 u) : ℝ) : ℂ) =
      ((c0 ^ n : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hfun : ∀ u : ℝ,
        ((∏ l : Fin n, gFactor c0 c1 c2 l.1 u : ℝ) : ℂ) =
        ∑ σ : Fin n → Fin 5, (∏ l : Fin n, weight5 c0 c1 c2 (σ l)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((∑ l : Fin n, digit5 (σ l) * (5 : ℤ) ^ l.1 : ℤ) : ℂ) * (u : ℂ)) := by
      intro u
      rw [Complex.ofReal_prod]
      have h1 : ∏ l : Fin n, ((gFactor c0 c1 c2 l.1 u : ℝ) : ℂ) =
          ∏ l : Fin n, ∑ d : Fin 5, weight5 c0 c1 c2 d *
            Complex.exp (2 * Real.pi * Complex.I * (digit5 d : ℂ) * ((5 : ℝ) ^ l.1 : ℂ) * (u : ℂ)) :=
        Finset.prod_congr rfl (fun l _ => gFactor_as_cexp c0 c1 c2 l.1 u)
      rw [h1, Fintype.prod_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 2
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun l _ => by ring)
    simp_rw [hfun]
    rw [intervalIntegral.integral_finsetSum]
    · have hterm : ∀ σ : Fin n → Fin 5,
          (∫ u in A..(A + 1), (∏ l : Fin n, weight5 c0 c1 c2 (σ l)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((∑ l : Fin n, digit5 (σ l) * (5 : ℤ) ^ l.1 : ℤ) : ℂ) * (u : ℂ))) =
          if σ = fun _ => ⟨2, by decide⟩ then (c0 : ℂ) ^ n else 0 := by
        intro σ
        rw [intervalIntegral.integral_const_mul, integral_cexp_int]
        by_cases hσ : σ = fun _ => ⟨2, by decide⟩
        · have hzero : (∑ l : Fin n, digit5 (σ l) * (5 : ℤ) ^ l.1) = 0 :=
            (signed_base5_unique n σ).mpr hσ
          rw [if_pos hzero, if_pos hσ, mul_one, hσ]
          simp [weight5]
        · have hnz : (∑ l : Fin n, digit5 (σ l) * (5 : ℤ) ^ l.1) ≠ 0 := by
            intro hz; exact hσ ((signed_base5_unique n σ).mp hz)
          rw [if_neg hnz, if_neg hσ, mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ (fun _ : Fin n => (⟨2, by decide⟩ : Fin 5))]
      simp
    · intro σ _
      exact (continuous_const.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable A (A + 1)
  exact Complex.ofReal_injective hC

private lemma base5_integral_general (c0 c1 c2 : ℝ) {j m : ℕ} (hjm : j ≤ m) (a : ℝ) :
    ∫ t in a..(a + ((5 : ℝ) ^ j)⁻¹),
      (∏ k ∈ Finset.Ico j m, gFactor c0 c1 c2 k t) =
      ((5 : ℝ) ^ j)⁻¹ * c0 ^ (m - j) := by
  have h5pos : (0 : ℝ) < (5 : ℝ) ^ j := by positivity
  have h5ne : (5 : ℝ) ^ j ≠ 0 := ne_of_gt h5pos
  have hreindex : ∀ t : ℝ,
      (∏ k ∈ Finset.Ico j m, gFactor c0 c1 c2 k t) =
      ∏ l : Fin (m - j), gFactor c0 c1 c2 l.1 ((5 : ℝ) ^ j * t) := by
    intro t
    have hbij : ∏ k ∈ Finset.Ico j m, gFactor c0 c1 c2 k t =
        ∏ l ∈ Finset.range (m - j), gFactor c0 c1 c2 (j + l) t := by
      refine Finset.prod_nbij' (fun k => k - j) (fun l => j + l) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
      · intro l hl; simp only [Finset.mem_range] at hl; simp only [Finset.mem_Ico]; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk; omega
      · intro l _; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk; congr 1; omega
    rw [hbij, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    unfold gFactor
    have h1 : 2 * Real.pi * (5 : ℝ) ^ (j + l.1) * t =
        2 * Real.pi * (5 : ℝ) ^ l.1 * ((5 : ℝ) ^ j * t) := by rw [pow_add]; ring
    have h2 : 2 * Real.pi * 2 * (5 : ℝ) ^ (j + l.1) * t =
        2 * Real.pi * 2 * (5 : ℝ) ^ l.1 * ((5 : ℝ) ^ j * t) := by rw [pow_add]; ring
    rw [h1, h2]
  simp_rw [hreindex]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun u => ∏ l : Fin (m - j), gFactor c0 c1 c2 l.1 u)
    (a := a) (b := a + ((5 : ℝ) ^ j)⁻¹) h5ne
  have hupper : (5 : ℝ) ^ j * (a + ((5 : ℝ) ^ j)⁻¹) = (5 : ℝ) ^ j * a + 1 := by
    rw [mul_add, mul_inv_cancel₀ h5ne]
  rw [hupper, base5_integral_unit c0 c1 c2 (m - j) ((5 : ℝ) ^ j * a)] at hcomp
  simpa [smul_eq_mul] using hcomp

private lemma fSeg_integral_step {j m : ℕ} (hjm : j ≤ m) (a : ℝ) :
    ∫ t in a..(a + ((5 : ℝ) ^ j)⁻¹), fSeg j m t = ((5 : ℝ) ^ j)⁻¹ := by
  have heq : ∀ k t, fFactor k t = gFactor 1 (-1 / 2) 0 k t := by
    intro k t; unfold fFactor gFactor; ring
  unfold fSeg
  simp_rw [heq]
  simpa using base5_integral_general 1 (-1 / 2) 0 hjm a

private lemma hm_add_one (m : ℕ) (x : ℝ) : hm m (x + 1) = hm m x + 1 := by
  have hsub := hm_sub m x (x + 1)
  have h1 := fSeg_integral_step (Nat.zero_le m) x
  simp only [pow_zero, inv_one] at h1
  change ∫ t in x..(x + 1), fm m t = 1 at h1
  linarith

private lemma hm_add_int (m : ℕ) (x : ℝ) (k : ℤ) : hm m (x + k) = hm m x + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at ih ⊢
    rw [← add_assoc, hm_add_one, ih]
    ring
  | pred n ih =>
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] at ih ⊢
    have h1 := hm_add_one m (x - (n : ℝ) - 1)
    have h2 : x - (n : ℝ) - 1 + 1 = x - (n : ℝ) := by ring
    rw [h2] at h1
    have h3 : x + (-(n : ℝ) - 1) = x - (n : ℝ) - 1 := by ring
    have h4 : x + -(n : ℝ) = x - (n : ℝ) := by ring
    rw [h4] at ih
    rw [h3]; linarith

private lemma hm_int (m : ℕ) (k : ℤ) : hm m (k : ℝ) = (k : ℝ) := by
  have h := hm_add_int m 0 k
  simpa [hm_zero] using h

private lemma hm_sub_self_abs_le_one (m : ℕ) (x : ℝ) : |hm m x - x| ≤ 1 := by
  set k : ℤ := ⌊x⌋
  have hkx : (k : ℝ) ≤ x := Int.floor_le x
  have hxk : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have h1 : (k : ℝ) ≤ hm m x := by
    rw [← hm_int m k]
    exact (hm_strictMono m).monotone hkx
  have h2 : hm m x ≤ (k : ℝ) + 1 := by
    have : (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [this, ← hm_int m (k + 1)]
    exact (hm_strictMono m).monotone (by rw [← this]; exact le_of_lt hxk)
  rw [abs_le]
  constructor <;> linarith

private lemma hm_symm_one (m : ℕ) (t : ℝ) : hm m (1 - t) = 1 - hm m t := by
  have h1 : hm m 1 = 1 := by simpa using hm_int m 1
  have hsub := hm_sub m (1 - t) 1
  have hcomp : ∫ s in (1 - t)..(1 : ℝ), fm m s = ∫ u in (0 : ℝ)..t, fm m u := by
    have hc := intervalIntegral.integral_comp_sub_left (f := fm m) (a := (0 : ℝ)) (b := t) (1 : ℝ)
    simp only [sub_zero] at hc
    have hcongr : ∫ u in (0 : ℝ)..t, fm m (1 - u) = ∫ u in (0 : ℝ)..t, fm m u :=
      intervalIntegral.integral_congr (fun u _ => fm_symm_one m u)
    linarith
  have hmt : hm m t = ∫ u in (0 : ℝ)..t, fm m u := rfl
  linarith

private lemma Hm_one (m : ℕ) : Hm m 1 = 1 / 2 := by
  unfold Hm
  have hcomp := intervalIntegral.integral_comp_sub_left (f := hm m) (a := (0 : ℝ)) (b := 1) (1 : ℝ)
  simp only [sub_self, sub_zero] at hcomp
  have hcongr : ∫ t in (0 : ℝ)..(1 : ℝ), hm m (1 - t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), (1 - hm m t) :=
    intervalIntegral.integral_congr (fun t _ => hm_symm_one m t)
  rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
    ((hm_contDiff m).continuous.intervalIntegrable 0 1)] at hcomp
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hcomp
  linarith

private lemma sqrt_fFactor_le (k : ℕ) (t : ℝ) :
    Real.sqrt (fFactor k t) ≤ gFactor (127 / 128) (-1 / 4) (-1 / 128) k t := by
  set θ := 2 * Real.pi * (5 : ℝ) ^ k * t
  set u := Real.cos θ
  have hu1 : -1 ≤ u := Real.neg_one_le_cos θ
  have hu2 : u ≤ 1 := Real.cos_le_one θ
  have hg : gFactor (127 / 128) (-1 / 4) (-1 / 128) k t = 1 - u / 4 - u ^ 2 / 64 := by
    unfold gFactor
    have h2θ : 2 * Real.pi * 2 * (5 : ℝ) ^ k * t = 2 * θ := by ring
    rw [h2θ, Real.cos_two_mul]
    change (127 / 128 : ℝ) + (-1 / 4) * u + (-1 / 128) * (2 * u ^ 2 - 1) = 1 - u / 4 - u ^ 2 / 64
    ring
  rw [hg]
  have hrhs_nonneg : 0 ≤ 1 - u / 4 - u ^ 2 / 64 := by nlinarith
  rw [Real.sqrt_le_left hrhs_nonneg]
  unfold fFactor
  change 1 - (1 / 2 : ℝ) * u ≤ (1 - u / 4 - u ^ 2 / 64) ^ 2
  have hdiff : (1 - u / 4 - u ^ 2 / 64) ^ 2 - (1 - (1 / 2 : ℝ) * u) =
      u ^ 2 * (4 + u) / 128 + u ^ 4 / 4096 := by ring
  have hge : 0 ≤ u ^ 2 * (4 + u) / 128 + u ^ 4 / 4096 := by
    have h4u : 0 ≤ 4 + u := by linarith
    positivity
  linarith

private lemma integral_sqrt_fm_le (m : ℕ) :
    ∫ t in (0 : ℝ)..(1 : ℝ), Real.sqrt (fm m t) ≤ (127 / 128 : ℝ) ^ m := by
  have hpt : ∀ t : ℝ, Real.sqrt (fm m t) ≤
      ∏ k ∈ Finset.Ico 0 m, gFactor (127 / 128) (-1 / 4) (-1 / 128) k t := by
    intro t
    unfold fm fSeg
    rw [Real.sqrt_prod _ (fun k _ => le_of_lt (fFactor_pos k t))]
    exact Finset.prod_le_prod (fun k _ => Real.sqrt_nonneg _) (fun k _ => sqrt_fFactor_le k t)
  have hint1 : IntervalIntegrable (fun t => Real.sqrt (fm m t)) volume 0 1 :=
    (Real.continuous_sqrt.comp (fm_contDiff m).continuous).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun t => ∏ k ∈ Finset.Ico 0 m, gFactor (127 / 128) (-1 / 4) (-1 / 128) k t) volume 0 1 := by
    refine (continuous_finsetProd _ (fun k _ => ?_)).intervalIntegrable 0 1
    unfold gFactor
    exact (continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).add
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  calc ∫ t in (0 : ℝ)..(1 : ℝ), Real.sqrt (fm m t)
      ≤ ∫ t in (0 : ℝ)..(1 : ℝ),
          ∏ k ∈ Finset.Ico 0 m, gFactor (127 / 128) (-1 / 4) (-1 / 128) k t :=
        intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 (fun t _ => hpt t)
    _ = (127 / 128 : ℝ) ^ m := by
        have h := base5_integral_general (127 / 128) (-1 / 4) (-1 / 128) (Nat.zero_le m) 0
        simpa using h

/-! ## Section 2: Uniform quasisymmetry of `h_m` -/

private noncomputable def M0 : ℝ := 5 * Real.exp (5 * Real.pi)

private lemma M0_pos : 0 < M0 := by unfold M0; positivity

private lemma M0_ge_five : 5 ≤ M0 := by
  unfold M0
  have h1 : (1 : ℝ) ≤ Real.exp (5 * Real.pi) := Real.one_le_exp (by positivity)
  linarith

private lemma log_fFactor_lipschitz (k : ℕ) (s1 s2 : ℝ) :
    |Real.log (fFactor k s1) - Real.log (fFactor k s2)| ≤
      2 * Real.pi * (5 : ℝ) ^ k * |s1 - s2| := by
  have hdiff : ∀ t : ℝ, HasDerivAt (fun x => Real.log (fFactor k x))
      ((1 / 2 : ℝ) * (2 * Real.pi * (5 : ℝ) ^ k) *
        Real.sin (2 * Real.pi * (5 : ℝ) ^ k * t) / fFactor k t) t := by
    intro t
    have hlin : HasDerivAt (fun x => 2 * Real.pi * (5 : ℝ) ^ k * x) (2 * Real.pi * (5 : ℝ) ^ k) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (5 : ℝ) ^ k)
    have hcos := (Real.hasDerivAt_cos (2 * Real.pi * (5 : ℝ) ^ k * t)).comp t hlin
    have hf : HasDerivAt (fFactor k)
        ((1 / 2 : ℝ) * (2 * Real.pi * (5 : ℝ) ^ k) *
          Real.sin (2 * Real.pi * (5 : ℝ) ^ k * t)) t := by
      have hsub := (hcos.const_mul (1 / 2 : ℝ)).const_sub (1 : ℝ)
      have hval : -((1 / 2 : ℝ) * (-Real.sin (2 * Real.pi * (5 : ℝ) ^ k * t) *
          (2 * Real.pi * (5 : ℝ) ^ k))) =
          (1 / 2 : ℝ) * (2 * Real.pi * (5 : ℝ) ^ k) *
          Real.sin (2 * Real.pi * (5 : ℝ) ^ k * t) := by ring
      rw [hval] at hsub
      exact hsub
    exact hf.log (ne_of_gt (fFactor_pos k t))
  have hbound : ∀ t : ℝ,
      ‖(1 / 2 : ℝ) * (2 * Real.pi * (5 : ℝ) ^ k) *
        Real.sin (2 * Real.pi * (5 : ℝ) ^ k * t) / fFactor k t‖ ≤
        2 * Real.pi * (5 : ℝ) ^ k := by
    intro t
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (fFactor_pos k t)]
    have hsin : |Real.sin (2 * Real.pi * (5 : ℝ) ^ k * t)| ≤ 1 := Real.abs_sin_le_one _
    have hfac : (1 / 2 : ℝ) ≤ fFactor k t := (fFactor_bounds k t).1
    have hc : 0 ≤ Real.pi * (5 : ℝ) ^ k := by positivity
    rw [div_le_iff₀ (fFactor_pos k t)]
    have hnum : |(1 / 2 : ℝ) * (2 * Real.pi * (5 : ℝ) ^ k) *
        Real.sin (2 * Real.pi * (5 : ℝ) ^ k * t)| ≤ Real.pi * (5 : ℝ) ^ k := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * (2 * Real.pi * (5 : ℝ) ^ k))]
      calc (1 / 2 : ℝ) * (2 * Real.pi * (5 : ℝ) ^ k) * |Real.sin _|
          ≤ (1 / 2 : ℝ) * (2 * Real.pi * (5 : ℝ) ^ k) * 1 := by gcongr
        _ = Real.pi * (5 : ℝ) ^ k := by ring
    nlinarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f := fun x => Real.log (fFactor k x))
    (f' := fun t => (1 / 2 : ℝ) * (2 * Real.pi * (5 : ℝ) ^ k) *
      Real.sin (2 * Real.pi * (5 : ℝ) ^ k * t) / fFactor k t)
    (C := 2 * Real.pi * (5 : ℝ) ^ k)
    (fun t _ => (hdiff t).hasDerivWithinAt)
    (fun t _ => hbound t)
    convex_univ (Set.mem_univ s2) (Set.mem_univ s1)
  simpa [Real.norm_eq_abs] using hmvt

private lemma fSeg_head_ratio {r j : ℕ} (hrj : r ≤ j + 1) {s1 s2 : ℝ}
    (hs : |s1 - s2| ≤ 2 * ((5 : ℝ) ^ j)⁻¹) :
    fSeg 0 r s1 ≤ Real.exp (5 * Real.pi) * fSeg 0 r s2 := by
  have hlog : Real.log (fSeg 0 r s1) - Real.log (fSeg 0 r s2) ≤ 5 * Real.pi := by
    unfold fSeg
    rw [Real.log_prod (fun k _ => ne_of_gt (fFactor_pos k s1)),
        Real.log_prod (fun k _ => ne_of_gt (fFactor_pos k s2)),
        ← Finset.sum_sub_distrib]
    calc ∑ k ∈ Finset.Ico 0 r, (Real.log (fFactor k s1) - Real.log (fFactor k s2))
        ≤ ∑ k ∈ Finset.Ico 0 r, |Real.log (fFactor k s1) - Real.log (fFactor k s2)| :=
          Finset.sum_le_sum (fun k _ => le_abs_self _)
      _ ≤ ∑ k ∈ Finset.Ico 0 r, (2 * Real.pi * (5 : ℝ) ^ k * |s1 - s2|) :=
          Finset.sum_le_sum (fun k _ => log_fFactor_lipschitz k s1 s2)
      _ ≤ ∑ k ∈ Finset.Ico 0 (j + 1), (2 * Real.pi * (5 : ℝ) ^ k * (2 * ((5 : ℝ) ^ j)⁻¹)) := by
          refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_right hrj) (fun k _ _ => by positivity))
          exact Finset.sum_le_sum (fun k _ => by gcongr)
      _ = 4 * Real.pi * ((5 : ℝ) ^ j)⁻¹ * ∑ k ∈ Finset.range (j + 1), (5 : ℝ) ^ k := by
          rw [Nat.Ico_zero_eq_range, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => by ring)
      _ ≤ 5 * Real.pi := by
          have hgeom : ∑ k ∈ Finset.range (j + 1), (5 : ℝ) ^ k = ((5 : ℝ) ^ (j + 1) - 1) / 4 := by
            have h := geom_sum_eq (by norm_num : (5 : ℝ) ≠ 1) (j + 1)
            linarith
          rw [hgeom]
          have h5pos : (0 : ℝ) < (5 : ℝ) ^ j := by positivity
          have h5ne : (5 : ℝ) ^ j ≠ 0 := ne_of_gt h5pos
          have hpow : (5 : ℝ) ^ (j + 1) = 5 * (5 : ℝ) ^ j := by ring
          have hmul : ((5 : ℝ) ^ j)⁻¹ * (((5 : ℝ) ^ (j + 1) - 1) / 4) ≤ 5 / 4 := by
            rw [hpow]
            have : ((5 : ℝ) ^ j)⁻¹ * ((5 * (5 : ℝ) ^ j - 1) / 4) =
                5 / 4 - ((5 : ℝ) ^ j)⁻¹ / 4 := by field_simp
            rw [this]
            have : 0 ≤ ((5 : ℝ) ^ j)⁻¹ / 4 := by positivity
            linarith
          have hpi : 0 ≤ 4 * Real.pi := by positivity
          calc 4 * Real.pi * ((5 : ℝ) ^ j)⁻¹ * (((5 : ℝ) ^ (j + 1) - 1) / 4)
              = 4 * Real.pi * (((5 : ℝ) ^ j)⁻¹ * (((5 : ℝ) ^ (j + 1) - 1) / 4)) := by ring
            _ ≤ 4 * Real.pi * (5 / 4) := by gcongr
            _ = 5 * Real.pi := by ring
  have h1 : Real.log (fSeg 0 r s1) ≤ 5 * Real.pi + Real.log (fSeg 0 r s2) := by linarith
  have hexp := Real.exp_le_exp.mpr h1
  rw [Real.exp_log (fSeg_pos 0 r s1), Real.exp_add, Real.exp_log (fSeg_pos 0 r s2)] at hexp
  exact hexp

private lemma fSeg_tail_integral_five_steps {j m : ℕ} (hjm : j + 1 ≤ m) (a : ℝ) :
    ∫ t in a..(a + ((5 : ℝ) ^ j)⁻¹), fSeg (j + 1) m t = ((5 : ℝ) ^ j)⁻¹ := by
  set step : ℝ := ((5 : ℝ) ^ (j + 1))⁻¹
  have h5step : 5 * step = ((5 : ℝ) ^ j)⁻¹ := by
    simp only [step, pow_succ]
    field_simp
  have hpart : ∀ n : ℕ, ∫ t in a..(a + (n : ℝ) * step), fSeg (j + 1) m t = (n : ℝ) * step := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((fSeg_contDiff (j + 1) m).continuous.intervalIntegrable (μ := volume) a (a + (n : ℝ) * step))
        ((fSeg_contDiff (j + 1) m).continuous.intervalIntegrable (μ := volume)
          (a + (n : ℝ) * step) (a + (n : ℝ) * step + step))
      have h2 := fSeg_integral_step hjm (a + (n : ℝ) * step)
      have h3 : a + ((n + 1 : ℕ) : ℝ) * step = a + (n : ℝ) * step + step := by push_cast; ring
      rw [h3, ← h1, ih, h2]
      push_cast; ring
  have h5 := hpart 5
  norm_num at h5
  rw [h5step] at h5
  exact h5

private lemma exists_pow5_bracket {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ j : ℕ, ((5 : ℝ) ^ (j + 1))⁻¹ ≤ t ∧ t < ((5 : ℝ) ^ j)⁻¹ := by
  have hex : ∃ n : ℕ, ((5 : ℝ) ^ (n + 1))⁻¹ ≤ t := by
    have hlim : Tendsto (fun n : ℕ => ((5 : ℝ) ^ (n + 1))⁻¹) atTop (𝓝 0) := by
      have hinv : (fun n : ℕ => ((5 : ℝ) ^ (n + 1))⁻¹) = fun n => (1 / 5 : ℝ) ^ (n + 1) := by
        ext n; simp [inv_pow]
      rw [hinv]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    rcases (hlim.eventually (gt_mem_nhds ht0)).exists with ⟨n, hn⟩
    exact ⟨n, le_of_lt hn⟩
  classical
  set j := Nat.find hex
  refine ⟨j, Nat.find_spec hex, ?_⟩
  cases hj : j with
  | zero => simpa using ht1
  | succ k =>
    have hlt : k < j := by omega
    have hnot := Nat.find_min hex hlt
    push Not at hnot
    exact hnot

private lemma hm_quasisymmetric_aux (m : ℕ) (x t : ℝ) (ht : 0 < t) :
    hm m (x + t) - hm m x ≤ M0 * (hm m x - hm m (x - t)) ∧
    hm m x - hm m (x - t) ≤ M0 * (hm m (x + t) - hm m x) := by
  by_cases ht1 : 1 ≤ t
  · set k : ℕ := ⌊t⌋₊
    have hk1 : 1 ≤ k := Nat.le_floor (by norm_num; exact ht1)
    have hkt : (k : ℝ) ≤ t := Nat.floor_le (le_of_lt ht)
    have htk : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
    have hR_lo : (k : ℝ) ≤ hm m (x + t) - hm m x := by
      have hmono := (hm_strictMono m).monotone (show x + (k : ℝ) ≤ x + t by linarith)
      have hint := hm_add_int m x (k : ℤ)
      push_cast at hint
      linarith
    have hR_hi : hm m (x + t) - hm m x ≤ (k : ℝ) + 1 := by
      have hmono := (hm_strictMono m).monotone (show x + t ≤ x + ((k : ℝ) + 1) by linarith)
      have hint := hm_add_int m x ((k : ℤ) + 1)
      push_cast at hint
      linarith
    have hL_lo : (k : ℝ) ≤ hm m x - hm m (x - t) := by
      have hmono := (hm_strictMono m).monotone (show x - t ≤ x + (-(k : ℝ)) by linarith)
      have hint := hm_add_int m x (-(k : ℤ))
      push_cast at hint
      linarith
    have hL_hi : hm m x - hm m (x - t) ≤ (k : ℝ) + 1 := by
      have hmono := (hm_strictMono m).monotone (show x + (-((k : ℝ) + 1)) ≤ x - t by linarith)
      have hint := hm_add_int m x (-((k : ℤ) + 1))
      push_cast at hint
      linarith
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hM : 5 ≤ M0 := M0_ge_five
    constructor <;> nlinarith
  · push Not at ht1
    rcases exists_pow5_bracket ht ht1 with ⟨j, hj_lo, hj_hi⟩
    set r : ℕ := min (j + 1) m
    have hrj : r ≤ j + 1 := Nat.min_le_left _ _
    have hrm : r ≤ m := Nat.min_le_right _ _
    have hR : hm m (x + t) - hm m x = ∫ s in x..(x + t), fm m s := hm_sub m x (x + t)
    have hL : hm m x - hm m (x - t) = ∫ s in (x - t)..x, fm m s := hm_sub m (x - t) x
    set c : ℝ := fSeg 0 r x
    have hc_pos : 0 < c := fSeg_pos 0 r x
    have hhead_hi : ∀ s ∈ Set.Icc (x - t) (x + t),
        fSeg 0 r s ≤ Real.exp (5 * Real.pi) * c := by
      intro s hs
      have hdist : |s - x| ≤ 2 * ((5 : ℝ) ^ j)⁻¹ := by
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2]
      exact fSeg_head_ratio hrj hdist
    have hhead_lo : ∀ s ∈ Set.Icc (x - t) (x + t),
        c ≤ Real.exp (5 * Real.pi) * fSeg 0 r s := by
      intro s hs
      have hdist : |x - s| ≤ 2 * ((5 : ℝ) ^ j)⁻¹ := by
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2]
      exact fSeg_head_ratio hrj hdist
    -- Better: directly compare s1 in one interval to s2 in the other via fSeg 0 r s1 ≤ exp(5π) * fSeg 0 r s2!
    set I_R := ∫ s in x..(x + t), fSeg r m s
    set I_L := ∫ s in (x - t)..x, fSeg r m s
    have h_R_upper : hm m (x + t) - hm m x ≤
        Real.exp (5 * Real.pi) * fSeg 0 r x * I_R := by
      -- wait: using c = fSeg 0 r x gives exp(5π) on each side, total exp(10π) unless we use inf/sup!
      -- Instead, let's get the exact sharp factor exp(5π) using `min` or direct comparison!
      rw [hR]
      calc ∫ s in x..(x + t), fm m s
          = ∫ s in x..(x + t), fSeg 0 r s * fSeg r m s :=
            intervalIntegral.integral_congr (fun s _ => fSeg_split hrm s)
        _ ≤ ∫ s in x..(x + t), (Real.exp (5 * Real.pi) * c) * fSeg r m s := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (((fSeg_contDiff 0 r).continuous.mul (fSeg_contDiff r m).continuous).intervalIntegrable _ _)
              ((continuous_const.mul (fSeg_contDiff r m).continuous).intervalIntegrable _ _) ?_
            intro s hs
            exact mul_le_mul_of_nonneg_right (hhead_hi s ⟨by linarith [hs.1], hs.2⟩) (fSeg_nonneg r m s)
        _ = Real.exp (5 * Real.pi) * c * I_R := by
            rw [intervalIntegral.integral_const_mul]
    -- Even better: for |s - x| ≤ t < 5^(-j), fSeg 0 r s ≤ exp((5/2)π) * c AND c ≤ exp((5/2)π) * fSeg 0 r s!
    -- Wait: let's prove that sharper half-radius lemma right here in 3 lines!
    have hhalf : ∀ s1 s2 : ℝ, |s1 - s2| ≤ ((5 : ℝ) ^ j)⁻¹ →
        fSeg 0 r s1 ≤ Real.exp ((5 / 2 : ℝ) * Real.pi) * fSeg 0 r s2 := by
      intro s1 s2 hs
      have hlog : Real.log (fSeg 0 r s1) - Real.log (fSeg 0 r s2) ≤ (5 / 2 : ℝ) * Real.pi := by
        unfold fSeg
        rw [Real.log_prod (fun k _ => ne_of_gt (fFactor_pos k s1)),
            Real.log_prod (fun k _ => ne_of_gt (fFactor_pos k s2)),
            ← Finset.sum_sub_distrib]
        calc ∑ k ∈ Finset.Ico 0 r, (Real.log (fFactor k s1) - Real.log (fFactor k s2))
            ≤ ∑ k ∈ Finset.Ico 0 r, |Real.log (fFactor k s1) - Real.log (fFactor k s2)| :=
              Finset.sum_le_sum (fun k _ => le_abs_self _)
          _ ≤ ∑ k ∈ Finset.Ico 0 r, (2 * Real.pi * (5 : ℝ) ^ k * |s1 - s2|) :=
              Finset.sum_le_sum (fun k _ => log_fFactor_lipschitz k s1 s2)
          _ ≤ ∑ k ∈ Finset.Ico 0 (j + 1), (2 * Real.pi * (5 : ℝ) ^ k * ((5 : ℝ) ^ j)⁻¹) := by
              refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico_right hrj) (fun k _ _ => by positivity))
              exact Finset.sum_le_sum (fun k _ => by gcongr)
          _ = 2 * Real.pi * ((5 : ℝ) ^ j)⁻¹ * ∑ k ∈ Finset.range (j + 1), (5 : ℝ) ^ k := by
              rw [Nat.Ico_zero_eq_range, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k _ => by ring)
          _ ≤ (5 / 2 : ℝ) * Real.pi := by
              have hgeom : ∑ k ∈ Finset.range (j + 1), (5 : ℝ) ^ k = ((5 : ℝ) ^ (j + 1) - 1) / 4 := by
                have h := geom_sum_eq (by norm_num : (5 : ℝ) ≠ 1) (j + 1); linarith
              rw [hgeom]
              have h5pos : (0 : ℝ) < (5 : ℝ) ^ j := by positivity
              have h5ne : (5 : ℝ) ^ j ≠ 0 := ne_of_gt h5pos
              have hmul : ((5 : ℝ) ^ j)⁻¹ * (((5 : ℝ) ^ (j + 1) - 1) / 4) ≤ 5 / 4 := by
                have hpow : (5 : ℝ) ^ (j + 1) = 5 * (5 : ℝ) ^ j := by ring
                rw [hpow]
                have : ((5 : ℝ) ^ j)⁻¹ * ((5 * (5 : ℝ) ^ j - 1) / 4) =
                    5 / 4 - ((5 : ℝ) ^ j)⁻¹ / 4 := by field_simp
                rw [this]
                have : 0 ≤ ((5 : ℝ) ^ j)⁻¹ / 4 := by positivity
                linarith
              have hpi : 0 ≤ 2 * Real.pi := by positivity
              calc 2 * Real.pi * ((5 : ℝ) ^ j)⁻¹ * (((5 : ℝ) ^ (j + 1) - 1) / 4)
                  = 2 * Real.pi * (((5 : ℝ) ^ j)⁻¹ * (((5 : ℝ) ^ (j + 1) - 1) / 4)) := by ring
                _ ≤ 2 * Real.pi * (5 / 4) := by gcongr
                _ = (5 / 2 : ℝ) * Real.pi := by ring
      have hexp := Real.exp_le_exp.mpr (show Real.log (fSeg 0 r s1) ≤ (5 / 2 : ℝ) * Real.pi + Real.log (fSeg 0 r s2) by linarith)
      rw [Real.exp_log (fSeg_pos 0 r s1), Real.exp_add, Real.exp_log (fSeg_pos 0 r s2)] at hexp
      exact hexp
    set E := Real.exp ((5 / 2 : ℝ) * Real.pi)
    have hE_pos : 0 < E := Real.exp_pos _
    have hEE : E * E = Real.exp (5 * Real.pi) := by
      simp only [E, ← Real.exp_add]; congr 1; ring
    have hR_hi : hm m (x + t) - hm m x ≤ E * c * I_R := by
      rw [hR]
      calc ∫ s in x..(x + t), fm m s
          = ∫ s in x..(x + t), fSeg 0 r s * fSeg r m s :=
            intervalIntegral.integral_congr (fun s _ => fSeg_split hrm s)
        _ ≤ ∫ s in x..(x + t), (E * c) * fSeg r m s := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (((fSeg_contDiff 0 r).continuous.mul (fSeg_contDiff r m).continuous).intervalIntegrable _ _)
              ((continuous_const.mul (fSeg_contDiff r m).continuous).intervalIntegrable _ _) ?_
            intro s hs
            refine mul_le_mul_of_nonneg_right (hhalf s x ?_) (fSeg_nonneg r m s)
            rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        _ = E * c * I_R := by rw [intervalIntegral.integral_const_mul]
    have hR_lo : c * I_R ≤ E * (hm m (x + t) - hm m x) := by
      rw [hR, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      calc ∫ s in x..(x + t), c * fSeg r m s
          ≤ ∫ s in x..(x + t), (E * fSeg 0 r s) * fSeg r m s := by
            refine intervalIntegral.integral_mono_on (by linarith)
              ((continuous_const.mul (fSeg_contDiff r m).continuous).intervalIntegrable _ _)
              (((continuous_const.mul (fSeg_contDiff 0 r).continuous).mul
                (fSeg_contDiff r m).continuous).intervalIntegrable _ _) ?_
            intro s hs
            refine mul_le_mul_of_nonneg_right (hhalf x s ?_) (fSeg_nonneg r m s)
            rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        _ = ∫ s in x..(x + t), E * fm m s :=
            intervalIntegral.integral_congr (fun s _ => by rw [fSeg_split hrm s]; ring)
    have hL_hi : hm m x - hm m (x - t) ≤ E * c * I_L := by
      rw [hL]
      calc ∫ s in (x - t)..x, fm m s
          = ∫ s in (x - t)..x, fSeg 0 r s * fSeg r m s :=
            intervalIntegral.integral_congr (fun s _ => fSeg_split hrm s)
        _ ≤ ∫ s in (x - t)..x, (E * c) * fSeg r m s := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (((fSeg_contDiff 0 r).continuous.mul (fSeg_contDiff r m).continuous).intervalIntegrable _ _)
              ((continuous_const.mul (fSeg_contDiff r m).continuous).intervalIntegrable _ _) ?_
            intro s hs
            refine mul_le_mul_of_nonneg_right (hhalf s x ?_) (fSeg_nonneg r m s)
            rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        _ = E * c * I_L := by rw [intervalIntegral.integral_const_mul]
    have hL_lo : c * I_L ≤ E * (hm m x - hm m (x - t)) := by
      rw [hL, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      calc ∫ s in (x - t)..x, c * fSeg r m s
          ≤ ∫ s in (x - t)..x, (E * fSeg 0 r s) * fSeg r m s := by
            refine intervalIntegral.integral_mono_on (by linarith)
              ((continuous_const.mul (fSeg_contDiff r m).continuous).intervalIntegrable _ _)
              (((continuous_const.mul (fSeg_contDiff 0 r).continuous).mul
                (fSeg_contDiff r m).continuous).intervalIntegrable _ _) ?_
            intro s hs
            refine mul_le_mul_of_nonneg_right (hhalf x s ?_) (fSeg_nonneg r m s)
            rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        _ = ∫ s in (x - t)..x, E * fm m s :=
            intervalIntegral.integral_congr (fun s _ => by rw [fSeg_split hrm s]; ring)
    -- Now compare I_R and I_L: I_R ≤ 5 * I_L and I_L ≤ 5 * I_R!
    have hI_ratio : I_R ≤ 5 * I_L ∧ I_L ≤ 5 * I_R := by
      by_cases hcase : m ≤ j + 1
      · have hreq : r = m := Nat.min_eq_right hcase
        have h1 : ∀ s, fSeg r m s = 1 := fun s => by simp [fSeg, hreq]
        have hIR : I_R = t := by
          simp only [I_R, h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
        have hIL : I_L = t := by
          simp only [I_L, h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
        rw [hIR, hIL]; constructor <;> linarith
      · push Not at hcase
        have hjm : j + 1 ≤ m := le_of_lt hcase
        have hreq : r = j + 1 := Nat.min_eq_left hjm
        have hIR_lo : ((5 : ℝ) ^ (j + 1))⁻¹ ≤ I_R := by
          have h1 := fSeg_integral_step hjm x
          have hsub_int : ∫ s in x..(x + ((5 : ℝ) ^ (j + 1))⁻¹), fSeg (j + 1) m s ≤
              ∫ s in x..(x + t), fSeg (j + 1) m s := by
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              ((fSeg_contDiff (j + 1) m).continuous.intervalIntegrable (μ := volume) x (x + ((5 : ℝ) ^ (j + 1))⁻¹))
              ((fSeg_contDiff (j + 1) m).continuous.intervalIntegrable (μ := volume) (x + ((5 : ℝ) ^ (j + 1))⁻¹) (x + t))
            have hnonneg : 0 ≤ ∫ s in (x + ((5 : ℝ) ^ (j + 1))⁻¹)..(x + t), fSeg (j + 1) m s :=
              intervalIntegral.integral_nonneg (by linarith) (fun s _ => fSeg_nonneg _ _ s)
            linarith
          simpa [I_R, hreq, h1] using hsub_int
        have hIR_hi : I_R ≤ ((5 : ℝ) ^ j)⁻¹ := by
          have h1 := fSeg_tail_integral_five_steps hjm x
          have hsub_int : ∫ s in x..(x + t), fSeg (j + 1) m s ≤
              ∫ s in x..(x + ((5 : ℝ) ^ j)⁻¹), fSeg (j + 1) m s := by
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              ((fSeg_contDiff (j + 1) m).continuous.intervalIntegrable (μ := volume) x (x + t))
              ((fSeg_contDiff (j + 1) m).continuous.intervalIntegrable (μ := volume) (x + t) (x + ((5 : ℝ) ^ j)⁻¹))
            have hnonneg : 0 ≤ ∫ s in (x + t)..(x + ((5 : ℝ) ^ j)⁻¹), fSeg (j + 1) m s :=
              intervalIntegral.integral_nonneg (by linarith) (fun s _ => fSeg_nonneg _ _ s)
            linarith
          simpa [I_R, hreq, h1] using hsub_int
        have hIL_lo : ((5 : ℝ) ^ (j + 1))⁻¹ ≤ I_L := by
          have h1 := fSeg_integral_step hjm (x - ((5 : ℝ) ^ (j + 1))⁻¹)
          have h1' : x - ((5 : ℝ) ^ (j + 1))⁻¹ + ((5 : ℝ) ^ (j + 1))⁻¹ = x := by ring
          rw [h1'] at h1
          have hsub_int : ∫ s in (x - ((5 : ℝ) ^ (j + 1))⁻¹)..x, fSeg (j + 1) m s ≤
              ∫ s in (x - t)..x, fSeg (j + 1) m s := by
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              ((fSeg_contDiff (j + 1) m).continuous.intervalIntegrable (μ := volume) (x - t) (x - ((5 : ℝ) ^ (j + 1))⁻¹))
              ((fSeg_contDiff (j + 1) m).continuous.intervalIntegrable (μ := volume) (x - ((5 : ℝ) ^ (j + 1))⁻¹) x)
            have hnonneg : 0 ≤ ∫ s in (x - t)..(x - ((5 : ℝ) ^ (j + 1))⁻¹), fSeg (j + 1) m s :=
              intervalIntegral.integral_nonneg (by linarith) (fun s _ => fSeg_nonneg _ _ s)
            linarith
          simpa [I_L, hreq, h1] using hsub_int
        have hIL_hi : I_L ≤ ((5 : ℝ) ^ j)⁻¹ := by
          have h1 := fSeg_tail_integral_five_steps hjm (x - ((5 : ℝ) ^ j)⁻¹)
          have h1' : x - ((5 : ℝ) ^ j)⁻¹ + ((5 : ℝ) ^ j)⁻¹ = x := by ring
          rw [h1'] at h1
          have hsub_int : ∫ s in (x - t)..x, fSeg (j + 1) m s ≤
              ∫ s in (x - ((5 : ℝ) ^ j)⁻¹)..x, fSeg (j + 1) m s := by
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              ((fSeg_contDiff (j + 1) m).continuous.intervalIntegrable (μ := volume) (x - ((5 : ℝ) ^ j)⁻¹) (x - t))
              ((fSeg_contDiff (j + 1) m).continuous.intervalIntegrable (μ := volume) (x - t) x)
            have hnonneg : 0 ≤ ∫ s in (x - ((5 : ℝ) ^ j)⁻¹)..(x - t), fSeg (j + 1) m s :=
              intervalIntegral.integral_nonneg (by linarith) (fun s _ => fSeg_nonneg _ _ s)
            linarith
          simpa [I_L, hreq, h1] using hsub_int
        have h5eq : ((5 : ℝ) ^ j)⁻¹ = 5 * ((5 : ℝ) ^ (j + 1))⁻¹ := by
          rw [pow_succ]; field_simp
        constructor <;> linarith
    constructor
    · calc hm m (x + t) - hm m x
          ≤ E * c * I_R := hR_hi
        _ ≤ E * c * (5 * I_L) := by
            have hEc : 0 ≤ E * c := by positivity
            exact mul_le_mul_of_nonneg_left hI_ratio.1 hEc
        _ = 5 * E * (c * I_L) := by ring
        _ ≤ 5 * E * (E * (hm m x - hm m (x - t))) := by
            exact mul_le_mul_of_nonneg_left hL_lo (by positivity)
        _ = M0 * (hm m x - hm m (x - t)) := by
            unfold M0; rw [← hEE]; ring
    · calc hm m x - hm m (x - t)
          ≤ E * c * I_L := hL_hi
        _ ≤ E * c * (5 * I_R) := by
            have hEc : 0 ≤ E * c := by positivity
            exact mul_le_mul_of_nonneg_left hI_ratio.2 hEc
        _ = 5 * E * (c * I_R) := by ring
        _ ≤ 5 * E * (E * (hm m (x + t) - hm m x)) := by
            exact mul_le_mul_of_nonneg_left hR_lo (by positivity)
        _ = M0 * (hm m (x + t) - hm m x) := by
            unfold M0; rw [← hEE]; ring

/-! ## Section 3: Closed-form smooth Beurling–Ahlfors extension `Φ_m = (U_m, V_m)` -/

private noncomputable def K0 : ℝ := 4 * M0 * (M0 + 1)

private lemma K0_pos : 0 < K0 := by
  unfold K0; have := M0_pos; positivity

private lemma K0_gt_one : 1 < K0 := by
  unfold K0; have := M0_ge_five; nlinarith

private noncomputable def Um (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = 0 then hm m p.1 else (Hm m (p.1 + p.2) - Hm m (p.1 - p.2)) / (2 * p.2)

private noncomputable def Vm (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = 0 then 0 else (Hm m (p.1 + p.2) - 2 * Hm m p.1 + Hm m (p.1 - p.2)) / (2 * p.2)

private lemma Um_at_01 (m : ℕ) : Um m (0, 1) = 0 := by
  simp [Um, Hm_neg]

private lemma Vm_at_01 (m : ℕ) : Vm m (0, 1) = 1 / 2 := by
  simp [Vm, Hm_zero, Hm_neg, Hm_one]

private lemma Hm_sub (m : ℕ) (a b : ℝ) :
    Hm m b - Hm m a = ∫ t in a..b, hm m t := by
  unfold Hm
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    ((hm_contDiff m).continuous.intervalIntegrable (μ := volume) 0 a)
    ((hm_contDiff m).continuous.intervalIntegrable (μ := volume) a b)
  linarith

private lemma Um_sub_x_abs_le_one (m : ℕ) (x y : ℝ) (hy : 0 ≤ y) :
    |Um m (x, y) - x| ≤ 1 := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simpa [Um] using hm_sub_self_abs_le_one m x
  · have hyne : y ≠ 0 := ne_of_gt hypos
    simp only [Um, if_neg hyne]
    rw [Hm_sub]
    have hxint : ∫ t in (x - y)..(x + y), t = 2 * y * x := by
      have h1 : ∫ t in (x - y)..(x + y), t = ((x + y) ^ 2 - (x - y) ^ 2) / 2 := by
        simp
      rw [h1]; ring
    have hi1 : IntervalIntegrable (hm m) volume (x - y) (x + y) :=
      (hm_contDiff m).continuous.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => t) volume (x - y) (x + y) :=
      continuous_id.intervalIntegrable _ _
    have hdiff : (∫ t in (x - y)..(x + y), hm m t) / (2 * y) - x =
        (∫ t in (x - y)..(x + y), (hm m t - t)) / (2 * y) := by
      rw [intervalIntegral.integral_sub hi1 hi2, hxint]
      field_simp [hyne]
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < 2 * y), div_le_one (by positivity)]
    calc |∫ t in (x - y)..(x + y), (hm m t - t)|
        ≤ ∫ t in (x - y)..(x + y), |hm m t - t| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ _ in (x - y)..(x + y), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hi1.sub hi2).abs
            intervalIntegrable_const (fun t _ => hm_sub_self_abs_le_one m t)
      _ = 2 * y := by simp [intervalIntegral.integral_const]; ring

private lemma Vm_sub_half_y_abs_le_one (m : ℕ) (x y : ℝ) (hy : 0 ≤ y) :
    |Vm m (x, y) - y / 2| ≤ 1 := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp [Vm]
  · have hyne : y ≠ 0 := ne_of_gt hypos
    simp only [Vm, if_neg hyne]
    have hsplit : Hm m (x + y) - 2 * Hm m x + Hm m (x - y) =
        (Hm m (x + y) - Hm m x) - (Hm m x - Hm m (x - y)) := by ring
    rw [hsplit, Hm_sub, Hm_sub]
    have hR : ∫ t in x..(x + y), hm m t = ∫ s in (0 : ℝ)..y, hm m (x + s) := by
      have h := intervalIntegral.integral_comp_add_left (f := hm m) x (a := (0 : ℝ)) (b := y)
      simp only [add_zero] at h; exact h.symm
    have hL : ∫ t in (x - y)..x, hm m t = ∫ s in (0 : ℝ)..y, hm m (x - s) := by
      have h := intervalIntegral.integral_comp_sub_left (f := hm m) x (a := (0 : ℝ)) (b := y)
      simp only [sub_zero] at h; exact h.symm
    have hiR : IntervalIntegrable (fun s => hm m (x + s)) volume 0 y :=
      ((hm_contDiff m).continuous.comp (continuous_const_add x)).intervalIntegrable _ _
    have hiL : IntervalIntegrable (fun s => hm m (x - s)) volume 0 y :=
      ((hm_contDiff m).continuous.comp (continuous_sub_left x)).intervalIntegrable _ _
    have hi2s : IntervalIntegrable (fun s => (2 : ℝ) * s) volume 0 y :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hyint : ∫ s in (0 : ℝ)..y, (2 * s) = y ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    have hdiff : ((∫ t in x..(x + y), hm m t) - ∫ t in (x - y)..x, hm m t) / (2 * y) - y / 2 =
        (∫ s in (0 : ℝ)..y, (hm m (x + s) - hm m (x - s) - 2 * s)) / (2 * y) := by
      rw [hR, hL, intervalIntegral.integral_sub (hiR.sub hiL) hi2s,
          intervalIntegral.integral_sub hiR hiL, hyint]
      field_simp [hyne]
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < 2 * y), div_le_one (by positivity)]
    calc |∫ s in (0 : ℝ)..y, (hm m (x + s) - hm m (x - s) - 2 * s)|
        ≤ ∫ s in (0 : ℝ)..y, |hm m (x + s) - hm m (x - s) - 2 * s| :=
          intervalIntegral.abs_integral_le_integral_abs (le_of_lt hypos)
      _ ≤ ∫ _ in (0 : ℝ)..y, (2 : ℝ) := by
          refine intervalIntegral.integral_mono_on (le_of_lt hypos) ((hiR.sub hiL).sub hi2s).abs
            intervalIntegrable_const ?_
          intro s _
          have h1 := hm_sub_self_abs_le_one m (x + s)
          have h2 := hm_sub_self_abs_le_one m (x - s)
          have heq : hm m (x + s) - hm m (x - s) - 2 * s =
              (hm m (x + s) - (x + s)) - (hm m (x - s) - (x - s)) := by ring
          rw [heq]
          have htri := abs_sub (hm m (x + s) - (x + s)) (hm m (x - s) - (x - s))
          linarith
      _ = 2 * y := by simp [intervalIntegral.integral_const]; ring

private lemma one_add_sq_le_seventeen_Um_Vm (m : ℕ) (x y : ℝ) (hy : 0 ≤ y) :
    1 + x ^ 2 + y ^ 2 ≤ 17 * (1 + Um m (x, y) ^ 2 + Vm m (x, y) ^ 2) := by
  have hU := abs_le.mp (Um_sub_x_abs_le_one m x y hy)
  have hV := abs_le.mp (Vm_sub_half_y_abs_le_one m x y hy)
  nlinarith [sq_nonneg (Um m (x, y) - x), sq_nonneg (Vm m (x, y) - y / 2),
             sq_nonneg (x - 2 * Um m (x, y)), sq_nonneg (y - 4 * Vm m (x, y))]

private lemma Vm_pos {m : ℕ} {x y : ℝ} (hy : 0 < y) : 0 < Vm m (x, y) := by
  have hyne : y ≠ 0 := ne_of_gt hy
  simp only [Vm, if_neg hyne]
  have hsplit : Hm m (x + y) - 2 * Hm m x + Hm m (x - y) =
      (Hm m (x + y) - Hm m x) - (Hm m x - Hm m (x - y)) := by ring
  rw [hsplit, Hm_sub, Hm_sub]
  have hR : ∫ t in x..(x + y), hm m t = ∫ s in (0 : ℝ)..y, hm m (x + s) := by
    have h := intervalIntegral.integral_comp_add_left (f := hm m) x (a := (0 : ℝ)) (b := y)
    simp only [add_zero] at h; exact h.symm
  have hL : ∫ t in (x - y)..x, hm m t = ∫ s in (0 : ℝ)..y, hm m (x - s) := by
    have h := intervalIntegral.integral_comp_sub_left (f := hm m) x (a := (0 : ℝ)) (b := y)
    simp only [sub_zero] at h; exact h.symm
  have hiR : IntervalIntegrable (fun s => hm m (x + s)) volume 0 y :=
    ((hm_contDiff m).continuous.comp (continuous_const_add x)).intervalIntegrable _ _
  have hiL : IntervalIntegrable (fun s => hm m (x - s)) volume 0 y :=
    ((hm_contDiff m).continuous.comp (continuous_sub_left x)).intervalIntegrable _ _
  rw [hR, hL, ← intervalIntegral.integral_sub hiR hiL]
  refine div_pos ?_ (by positivity)
  have hcont : Continuous (fun s => hm m (x + s) - hm m (x - s)) :=
    ((hm_contDiff m).continuous.comp (continuous_const_add x)).sub
      ((hm_contDiff m).continuous.comp (continuous_sub_left x))
  have hnonneg : ∀ s ∈ Set.Ioc (0 : ℝ) y, 0 ≤ hm m (x + s) - hm m (x - s) := by
    intro s hs
    have := (hm_strictMono m).monotone (show x - s ≤ x + s by linarith [hs.1])
    linarith
  have hstrict : 0 < hm m (x + y / 2) - hm m (x - y / 2) := by
    have := hm_strictMono m (show x - y / 2 < x + y / 2 by linarith)
    linarith
  exact intervalIntegral.integral_pos hy hcont.continuousOn hnonneg
    ⟨y / 2, ⟨by linarith, by linarith⟩, hstrict⟩

private lemma Vm_nonneg {m : ℕ} {x y : ℝ} (hy : 0 ≤ y) : 0 ≤ Vm m (x, y) := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp [Vm]
  · exact le_of_lt (Vm_pos hypos)

private lemma hm_lipschitz (m : ℕ) (x1 x2 : ℝ) :
    |hm m x1 - hm m x2| ≤ (3 / 2 : ℝ) ^ m * |x1 - x2| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f := hm m) (f' := fm m) (C := (3 / 2 : ℝ) ^ m)
    (fun t _ => (hm_hasDerivAt m t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs, abs_of_pos (fm_pos m t)]
      exact fm_le_pow m t)
    convex_univ (Set.mem_univ x2) (Set.mem_univ x1)
  simpa [Real.norm_eq_abs] using hmvt

private lemma Um_sub_hm_le (m : ℕ) (x y : ℝ) (hy : 0 ≤ y) :
    |Um m (x, y) - hm m x| ≤ (3 / 2 : ℝ) ^ m * y := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp [Um]
  · have hyne : y ≠ 0 := ne_of_gt hypos
    simp only [Um, if_neg hyne]
    rw [Hm_sub]
    have hconst : hm m x = (∫ _ in (x - y)..(x + y), hm m x) / (2 * y) := by
      simp [intervalIntegral.integral_const]; field_simp; ring
    conv_lhs => rw [hconst]
    rw [← sub_div, ← intervalIntegral.integral_sub
      ((hm_contDiff m).continuous.intervalIntegrable _ _) intervalIntegrable_const]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * y), div_le_iff₀ (by positivity)]
    calc |∫ t in (x - y)..(x + y), (hm m t - hm m x)|
        ≤ ∫ t in (x - y)..(x + y), |hm m t - hm m x| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ _ in (x - y)..(x + y), ((3 / 2 : ℝ) ^ m * y) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (((hm_contDiff m).continuous.sub continuous_const).abs.intervalIntegrable _ _)
            intervalIntegrable_const ?_
          intro t ht
          have h1 := hm_lipschitz m t x
          have h2 : |t - x| ≤ y := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          calc |hm m t - hm m x| ≤ (3 / 2 : ℝ) ^ m * |t - x| := h1
            _ ≤ (3 / 2 : ℝ) ^ m * y := by gcongr
      _ = (3 / 2 : ℝ) ^ m * y * (2 * y) := by
          simp [intervalIntegral.integral_const]; ring

private lemma Vm_le_Mf_mul_y (m : ℕ) (x y : ℝ) (hy : 0 ≤ y) :
    |Vm m (x, y)| ≤ (3 / 2 : ℝ) ^ m * y := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp [Vm]
  · have hyne : y ≠ 0 := ne_of_gt hypos
    simp only [Vm, if_neg hyne]
    have hsplit : Hm m (x + y) - 2 * Hm m x + Hm m (x - y) =
        (Hm m (x + y) - Hm m x) - (Hm m x - Hm m (x - y)) := by ring
    rw [hsplit, Hm_sub, Hm_sub]
    have hR : ∫ t in x..(x + y), hm m t = ∫ s in (0 : ℝ)..y, hm m (x + s) := by
      have h := intervalIntegral.integral_comp_add_left (f := hm m) x (a := (0 : ℝ)) (b := y)
      simp only [add_zero] at h; exact h.symm
    have hL : ∫ t in (x - y)..x, hm m t = ∫ s in (0 : ℝ)..y, hm m (x - s) := by
      have h := intervalIntegral.integral_comp_sub_left (f := hm m) x (a := (0 : ℝ)) (b := y)
      simp only [sub_zero] at h; exact h.symm
    have hiR : IntervalIntegrable (fun s => hm m (x + s)) volume 0 y :=
      ((hm_contDiff m).continuous.comp (continuous_const_add x)).intervalIntegrable _ _
    have hiL : IntervalIntegrable (fun s => hm m (x - s)) volume 0 y :=
      ((hm_contDiff m).continuous.comp (continuous_sub_left x)).intervalIntegrable _ _
    rw [hR, hL, ← intervalIntegral.integral_sub hiR hiL]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * y), div_le_iff₀ (by positivity)]
    calc |∫ s in (0 : ℝ)..y, (hm m (x + s) - hm m (x - s))|
        ≤ ∫ s in (0 : ℝ)..y, |hm m (x + s) - hm m (x - s)| :=
          intervalIntegral.abs_integral_le_integral_abs (le_of_lt hypos)
      _ ≤ ∫ _ in (0 : ℝ)..y, ((3 / 2 : ℝ) ^ m * (2 * y)) := by
          refine intervalIntegral.integral_mono_on (le_of_lt hypos) (hiR.sub hiL).abs intervalIntegrable_const ?_
          intro s hs
          have h1 := hm_lipschitz m (x + s) (x - s)
          have h2 : |(x + s) - (x - s)| ≤ 2 * y := by
            have : (x + s) - (x - s) = 2 * s := by ring
            rw [this, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
          calc |hm m (x + s) - hm m (x - s)| ≤ (3 / 2 : ℝ) ^ m * |(x + s) - (x - s)| := h1
            _ ≤ (3 / 2 : ℝ) ^ m * (2 * y) := by gcongr
      _ = (3 / 2 : ℝ) ^ m * y * (2 * y) := by
          simp [intervalIntegral.integral_const]; ring

private lemma Um_contDiffOn (m : ℕ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (Um m) {p : ℝ × ℝ | 0 < p.2} := by
  have heq : Set.EqOn (Um m) (fun p => (Hm m (p.1 + p.2) - Hm m (p.1 - p.2)) / (2 * p.2))
      {p : ℝ × ℝ | 0 < p.2} := by
    intro p hp; have hp' : 0 < p.2 := hp; simp [Um, ne_of_gt hp']
  refine ContDiffOn.congr ?_ heq
  have h1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => Hm m (p.1 + p.2)) {p | 0 < p.2} :=
    (Hm_contDiff m).contDiffOn.comp (contDiff_fst.add contDiff_snd).contDiffOn (Set.mapsTo_univ _ _)
  have h2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => Hm m (p.1 - p.2)) {p | 0 < p.2} :=
    (Hm_contDiff m).contDiffOn.comp (contDiff_fst.sub contDiff_snd).contDiffOn (Set.mapsTo_univ _ _)
  have h3 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => 2 * p.2) {p | 0 < p.2} :=
    (contDiff_const.mul contDiff_snd).contDiffOn
  exact (h1.sub h2).div h3 (fun p hp => by have hp' : 0 < p.2 := hp; positivity)

private lemma Vm_contDiffOn (m : ℕ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (Vm m) {p : ℝ × ℝ | 0 < p.2} := by
  have heq : Set.EqOn (Vm m)
      (fun p => (Hm m (p.1 + p.2) - 2 * Hm m p.1 + Hm m (p.1 - p.2)) / (2 * p.2))
      {p : ℝ × ℝ | 0 < p.2} := by
    intro p hp; have hp' : 0 < p.2 := hp; simp [Vm, ne_of_gt hp']
  refine ContDiffOn.congr ?_ heq
  have h1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => Hm m (p.1 + p.2)) {p | 0 < p.2} :=
    (Hm_contDiff m).contDiffOn.comp (contDiff_fst.add contDiff_snd).contDiffOn (Set.mapsTo_univ _ _)
  have h2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => 2 * Hm m p.1) {p | 0 < p.2} :=
    contDiffOn_const.mul ((Hm_contDiff m).contDiffOn.comp contDiff_fst.contDiffOn (Set.mapsTo_univ _ _))
  have h3 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => Hm m (p.1 - p.2)) {p | 0 < p.2} :=
    (Hm_contDiff m).contDiffOn.comp (contDiff_fst.sub contDiff_snd).contDiffOn (Set.mapsTo_univ _ _)
  have h4 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => 2 * p.2) {p | 0 < p.2} :=
    (contDiff_const.mul contDiff_snd).contDiffOn
  exact ((h1.sub h2).add h3).div h4 (fun p hp => by have hp' : 0 < p.2 := hp; positivity)

private lemma Um_continuousOn_closed (m : ℕ) :
    ContinuousOn (Um m) {p : ℝ × ℝ | 0 ≤ p.2} := by
  intro p hp
  have hp' : 0 ≤ p.2 := hp
  rcases eq_or_lt_of_le hp' with hpy0 | hpypos
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set Mf : ℝ := (3 / 2 : ℝ) ^ m
    have hMf : 0 < Mf := by positivity
    refine ⟨ε / (2 * Mf), by positivity, ?_⟩
    intro q hq hdist
    have hq' : 0 ≤ q.2 := hq
    have hq1 : |q.1 - p.1| < ε / (2 * Mf) := lt_of_le_of_lt (le_max_left _ _) hdist
    have hq2 : |q.2 - p.2| < ε / (2 * Mf) := lt_of_le_of_lt (le_max_right _ _) hdist
    have hq2' : q.2 < ε / (2 * Mf) := by
      have : p.2 = 0 := hpy0.symm
      rw [this, sub_zero, abs_of_nonneg hq'] at hq2
      exact hq2
    have hpU : Um m p = hm m p.1 := by simp [Um, hpy0.symm]
    rw [Real.dist_eq, hpU]
    have h1 := Um_sub_hm_le m q.1 q.2 hq'
    have h2 := hm_lipschitz m q.1 p.1
    have htri := abs_sub_le (Um m q) (hm m q.1) (hm m p.1)
    have h3 : Mf * q.2 < ε / 2 := by
      calc Mf * q.2 < Mf * (ε / (2 * Mf)) := by gcongr
        _ = ε / 2 := by field_simp
    have h4 : Mf * |q.1 - p.1| < ε / 2 := by
      calc Mf * |q.1 - p.1| < Mf * (ε / (2 * Mf)) := by gcongr
        _ = ε / 2 := by field_simp
    linarith
  · have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
    have hca : ContinuousAt (Um m) p :=
      (Um_contDiffOn m).continuousOn.continuousAt (hopen.mem_nhds hpypos)
    exact hca.continuousWithinAt

private lemma Vm_continuousOn_closed (m : ℕ) :
    ContinuousOn (Vm m) {p : ℝ × ℝ | 0 ≤ p.2} := by
  intro p hp
  have hp' : 0 ≤ p.2 := hp
  rcases eq_or_lt_of_le hp' with hpy0 | hpypos
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set Mf : ℝ := (3 / 2 : ℝ) ^ m
    have hMf : 0 < Mf := by positivity
    refine ⟨ε / Mf, by positivity, ?_⟩
    intro q hq hdist
    have hq' : 0 ≤ q.2 := hq
    have hq2 : |q.2 - p.2| < ε / Mf := lt_of_le_of_lt (le_max_right _ _) hdist
    have hq2' : q.2 < ε / Mf := by
      have : p.2 = 0 := hpy0.symm
      rw [this, sub_zero, abs_of_nonneg hq'] at hq2
      exact hq2
    have hpV : Vm m p = 0 := by simp [Vm, hpy0.symm]
    rw [Real.dist_eq, hpV, sub_zero]
    calc |Vm m q| ≤ Mf * q.2 := Vm_le_Mf_mul_y m q.1 q.2 hq'
      _ < Mf * (ε / Mf) := by gcongr
      _ = ε := by field_simp
  · have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
    have hca : ContinuousAt (Vm m) p :=
      (Vm_contDiffOn m).continuousOn.continuousAt (hopen.mem_nhds hpypos)
    exact hca.continuousWithinAt

/-! ### Partial derivatives, Jacobian, and uniform distortion of `Φ_m` -/

private noncomputable def Ux (m : ℕ) (x y : ℝ) : ℝ :=
  (hm m (x + y) - hm m (x - y)) / (2 * y)

private noncomputable def Uy (m : ℕ) (x y : ℝ) : ℝ :=
  (y * (hm m (x + y) + hm m (x - y)) - (Hm m (x + y) - Hm m (x - y))) / (2 * y ^ 2)

private noncomputable def Vx (m : ℕ) (x y : ℝ) : ℝ :=
  (hm m (x + y) - 2 * hm m x + hm m (x - y)) / (2 * y)

private noncomputable def Vy (m : ℕ) (x y : ℝ) : ℝ :=
  (y * (hm m (x + y) - hm m (x - y)) - (Hm m (x + y) - 2 * Hm m x + Hm m (x - y))) / (2 * y ^ 2)

private lemma Um_hasFDerivAt (m : ℕ) {p : ℝ × ℝ} (hy : 0 < p.2) :
    HasFDerivAt (Um m)
      (Ux m p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
       Uy m p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have hev : Um m =ᶠ[𝓝 p] fun q => (Hm m (q.1 + q.2) - Hm m (q.1 - q.2)) / (2 * q.2) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨{q | 0 < q.2}, hopen.mem_nhds hy,
      fun q hq => by have hq' : 0 < q.2 := hq; simp [Um, ne_of_gt hq']⟩
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have hadd : HasFDerivAt (fun q : ℝ × ℝ => q.1 + q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst (𝕜 := ℝ)).add (hasFDerivAt_snd (𝕜 := ℝ))
  have hsub : HasFDerivAt (fun q : ℝ × ℝ => q.1 - q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst (𝕜 := ℝ)).sub (hasFDerivAt_snd (𝕜 := ℝ))
  have hH1 : HasFDerivAt (fun q : ℝ × ℝ => Hm m (q.1 + q.2))
      (hm m (p.1 + p.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    simpa [Function.comp_def] using (Hm_hasDerivAt m (p.1 + p.2)).comp_hasFDerivAt p hadd
  have hH2 : HasFDerivAt (fun q : ℝ × ℝ => Hm m (q.1 - q.2))
      (hm m (p.1 - p.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    simpa [Function.comp_def] using (Hm_hasDerivAt m (p.1 - p.2)).comp_hasFDerivAt p hsub
  have hnum : HasFDerivAt (fun q : ℝ × ℝ => Hm m (q.1 + q.2) - Hm m (q.1 - q.2))
      (hm m (p.1 + p.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) -
       hm m (p.1 - p.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hH1.sub hH2
  have hden : HasFDerivAt (fun q : ℝ × ℝ => 2 * q.2)
      ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd (𝕜 := ℝ)).const_mul 2
  have hq := hasFDerivAt_div hnum hden (by positivity : 2 * p.2 ≠ 0)
  have hL : (2 * p.2)⁻¹ •
      (hm m (p.1 + p.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) -
       hm m (p.1 - p.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) -
      ((Hm m (p.1 + p.2) - Hm m (p.1 - p.2)) / (2 * p.2) ^ 2) •
        ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      Ux m p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Uy m p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext (fun ⟨dx, dy⟩ => ?_)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Ux, Uy]
    have hyne : p.2 ≠ 0 := ne_of_gt hy
    field_simp [hyne]
    ring
  rw [← hL]
  exact hq

private lemma Vm_hasFDerivAt (m : ℕ) {p : ℝ × ℝ} (hy : 0 < p.2) :
    HasFDerivAt (Vm m)
      (Vx m p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
       Vy m p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have hev : Vm m =ᶠ[𝓝 p]
      fun q => (Hm m (q.1 + q.2) - 2 * Hm m q.1 + Hm m (q.1 - q.2)) / (2 * q.2) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨{q | 0 < q.2}, hopen.mem_nhds hy,
      fun q hq => by have hq' : 0 < q.2 := hq; simp [Vm, ne_of_gt hq']⟩
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have hadd : HasFDerivAt (fun q : ℝ × ℝ => q.1 + q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst (𝕜 := ℝ)).add (hasFDerivAt_snd (𝕜 := ℝ))
  have hsub : HasFDerivAt (fun q : ℝ × ℝ => q.1 - q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst (𝕜 := ℝ)).sub (hasFDerivAt_snd (𝕜 := ℝ))
  have hH1 : HasFDerivAt (fun q : ℝ × ℝ => Hm m (q.1 + q.2))
      (hm m (p.1 + p.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    simpa [Function.comp_def] using (Hm_hasDerivAt m (p.1 + p.2)).comp_hasFDerivAt p hadd
  have hH0 : HasFDerivAt (fun q : ℝ × ℝ => 2 * Hm m q.1)
      ((2 : ℝ) • hm m p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa [Function.comp_def] using
      ((Hm_hasDerivAt m p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))).const_mul 2
  have hH2 : HasFDerivAt (fun q : ℝ × ℝ => Hm m (q.1 - q.2))
      (hm m (p.1 - p.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    simpa [Function.comp_def] using (Hm_hasDerivAt m (p.1 - p.2)).comp_hasFDerivAt p hsub
  have hnum : HasFDerivAt (fun q : ℝ × ℝ => Hm m (q.1 + q.2) - 2 * Hm m q.1 + Hm m (q.1 - q.2))
      (hm m (p.1 + p.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) -
       (2 : ℝ) • hm m p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
       hm m (p.1 - p.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hH1.sub hH0).add hH2
  have hden : HasFDerivAt (fun q : ℝ × ℝ => 2 * q.2)
      ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd (𝕜 := ℝ)).const_mul 2
  have hq := hasFDerivAt_div hnum hden (by positivity : 2 * p.2 ≠ 0)
  have hL : (2 * p.2)⁻¹ •
      (hm m (p.1 + p.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) -
       (2 : ℝ) • hm m p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
       hm m (p.1 - p.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) -
      ((Hm m (p.1 + p.2) - 2 * Hm m p.1 + Hm m (p.1 - p.2)) / (2 * p.2) ^ 2) •
        ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      Vx m p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Vy m p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext (fun ⟨dx, dy⟩ => ?_)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Vx, Vy]
    have hyne : p.2 ≠ 0 := ne_of_gt hy
    field_simp [hyne]
    ring
  rw [← hL]
  exact hq

private lemma Phi_distortion_and_bounds (m : ℕ) {x y : ℝ} (hy : 0 < y) :
    0 < Ux m x y * Vy m x y - Uy m x y * Vx m x y ∧
    Ux m x y ^ 2 + Uy m x y ^ 2 + Vx m x y ^ 2 + Vy m x y ^ 2 ≤
      K0 * (Ux m x y * Vy m x y - Uy m x y * Vx m x y) ∧
    Ux m x y ^ 2 + Uy m x y ^ 2 + Vx m x y ^ 2 + Vy m x y ^ 2 ≤ 4 * ((3 / 2 : ℝ) ^ m) ^ 2 := by
  have hyne : y ≠ 0 := ne_of_gt hy
  set a := hm m (x + y) - hm m x
  set b := hm m x - hm m (x - y)
  set IR := (Hm m (x + y) - Hm m x) / y - hm m x
  set IL := hm m x - (Hm m x - Hm m (x - y)) / y
  set p := a - IR
  set q := b - IL
  have ha_pos : 0 < a := sub_pos.mpr (hm_strictMono m (by linarith))
  have hb_pos : 0 < b := sub_pos.mpr (hm_strictMono m (by linarith))
  have hqs := hm_quasisymmetric_aux m x y hy
  have hab : a ≤ M0 * b := hqs.1
  have hba : b ≤ M0 * a := hqs.2
  -- Integral representations of p and q
  have hiR : IntervalIntegrable (fun t => hm m (x + t)) volume 0 y :=
    ((hm_contDiff m).continuous.comp (continuous_const_add x)).intervalIntegrable _ _
  have hiL : IntervalIntegrable (fun t => hm m (x - t)) volume 0 y :=
    ((hm_contDiff m).continuous.comp (continuous_sub_left x)).intervalIntegrable _ _
  have hp_int : y * p = ∫ t in (0 : ℝ)..y, (hm m (x + y) - hm m (x + t)) := by
    have h1 : Hm m (x + y) - Hm m x = ∫ t in (0 : ℝ)..y, hm m (x + t) := by
      rw [Hm_sub]
      have h := intervalIntegral.integral_comp_add_left (f := hm m) x (a := (0 : ℝ)) (b := y)
      simp only [add_zero] at h; exact h.symm
    rw [intervalIntegral.integral_sub intervalIntegrable_const hiR]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← h1]
    simp only [p, a, IR]
    field_simp; ring
  have hq_int : y * q = ∫ t in (0 : ℝ)..y, (hm m (x - t) - hm m (x - y)) := by
    have h1 : Hm m x - Hm m (x - y) = ∫ t in (0 : ℝ)..y, hm m (x - t) := by
      rw [Hm_sub]
      have h := intervalIntegral.integral_comp_sub_left (f := hm m) x (a := (0 : ℝ)) (b := y)
      simp only [sub_zero] at h; exact h.symm
    rw [intervalIntegral.integral_sub hiL intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← h1]
    simp only [q, b, IL]
    field_simp; ring
  -- Upper bounds: p ≤ a, q ≤ b
  have hp_le : p ≤ a := by
    have h1 : y * p ≤ y * a := by
      rw [hp_int]
      calc ∫ t in (0 : ℝ)..y, (hm m (x + y) - hm m (x + t))
          ≤ ∫ _ in (0 : ℝ)..y, a := by
            refine intervalIntegral.integral_mono_on (le_of_lt hy)
              ((continuous_const.sub ((hm_contDiff m).continuous.comp
                (continuous_const.add continuous_id))).intervalIntegrable _ _)
              intervalIntegrable_const ?_
            intro t ht
            have := (hm_strictMono m).monotone (show x ≤ x + t by linarith [ht.1])
            linarith
        _ = y * a := by simp [intervalIntegral.integral_const]
    exact le_of_mul_le_mul_left h1 hy
  have hq_le : q ≤ b := by
    have h1 : y * q ≤ y * b := by
      rw [hq_int]
      calc ∫ t in (0 : ℝ)..y, (hm m (x - t) - hm m (x - y))
          ≤ ∫ _ in (0 : ℝ)..y, b := by
            refine intervalIntegral.integral_mono_on (le_of_lt hy)
              ((((hm_contDiff m).continuous.comp
                (continuous_const.sub continuous_id)).sub continuous_const).intervalIntegrable _ _)
              intervalIntegrable_const ?_
            intro t ht
            have := (hm_strictMono m).monotone (show x - t ≤ x by linarith [ht.1])
            linarith
        _ = y * b := by simp [intervalIntegral.integral_const]
    exact le_of_mul_le_mul_left h1 hy
  -- Lower bounds: p ≥ a / (2 * (M0 + 1)), q ≥ b / (2 * (M0 + 1))
  have hp_ge : a / (2 * (M0 + 1)) ≤ p := by
    have hcont_p : Continuous (fun t => hm m (x + y) - hm m (x + t)) :=
      continuous_const.sub ((hm_contDiff m).continuous.comp (continuous_const_add x))
    have hsplit_int := intervalIntegral.integral_add_adjacent_intervals
      (hcont_p.intervalIntegrable (μ := volume) 0 (y / 2))
      (hcont_p.intervalIntegrable (μ := volume) (y / 2) y)
    have h2_nonneg : 0 ≤ ∫ t in (y / 2)..y, (hm m (x + y) - hm m (x + t)) :=
      intervalIntegral.integral_nonneg (by linarith) (fun t ht => by
        have := (hm_strictMono m).monotone (show x + t ≤ x + y by linarith [ht.2])
        linarith)
    have h1_ge : (y / 2) * (hm m (x + y) - hm m (x + y / 2)) ≤
        ∫ t in (0 : ℝ)..(y / 2), (hm m (x + y) - hm m (x + t)) := by
      calc (y / 2) * (hm m (x + y) - hm m (x + y / 2))
          = ∫ _ in (0 : ℝ)..(y / 2), (hm m (x + y) - hm m (x + y / 2)) := by
            simp [intervalIntegral.integral_const]; ring
        _ ≤ ∫ t in (0 : ℝ)..(y / 2), (hm m (x + y) - hm m (x + t)) := by
            refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (hcont_p.intervalIntegrable (μ := volume) _ _) ?_
            intro t ht
            have := (hm_strictMono m).monotone (show x + t ≤ x + y / 2 by linarith [ht.2])
            linarith
    have hqs_half := (hm_quasisymmetric_aux m (x + y / 2) (y / 2) (by linarith)).2
    have h1eq : x + y / 2 + y / 2 = x + y := by ring
    have h2eq : x + y / 2 - y / 2 = x := by ring
    rw [h1eq, h2eq] at hqs_half
    have ha_le : a ≤ (M0 + 1) * (hm m (x + y) - hm m (x + y / 2)) := by
      simp only [a]; linarith
    have hM1 : 0 < 2 * (M0 + 1) := by have := M0_pos; positivity
    have hpy : y * (a / (2 * (M0 + 1))) ≤ y * p := by
      rw [hp_int, ← hsplit_int]
      have : y * (a / (2 * (M0 + 1))) ≤ (y / 2) * (hm m (x + y) - hm m (x + y / 2)) := by
        rw [mul_div_assoc', div_le_iff₀ hM1]
        nlinarith
      linarith
    exact le_of_mul_le_mul_left hpy hy
  have hq_ge : b / (2 * (M0 + 1)) ≤ q := by
    have hcont_q : Continuous (fun t => hm m (x - t) - hm m (x - y)) :=
      ((hm_contDiff m).continuous.comp (continuous_sub_left x)).sub continuous_const
    have hsplit_int := intervalIntegral.integral_add_adjacent_intervals
      (hcont_q.intervalIntegrable (μ := volume) 0 (y / 2))
      (hcont_q.intervalIntegrable (μ := volume) (y / 2) y)
    have h2_nonneg : 0 ≤ ∫ t in (y / 2)..y, (hm m (x - t) - hm m (x - y)) :=
      intervalIntegral.integral_nonneg (by linarith) (fun t ht => by
        have := (hm_strictMono m).monotone (show x - y ≤ x - t by linarith [ht.2])
        linarith)
    have h1_ge : (y / 2) * (hm m (x - y / 2) - hm m (x - y)) ≤
        ∫ t in (0 : ℝ)..(y / 2), (hm m (x - t) - hm m (x - y)) := by
      calc (y / 2) * (hm m (x - y / 2) - hm m (x - y))
          = ∫ _ in (0 : ℝ)..(y / 2), (hm m (x - y / 2) - hm m (x - y)) := by
            simp [intervalIntegral.integral_const]; ring
        _ ≤ ∫ t in (0 : ℝ)..(y / 2), (hm m (x - t) - hm m (x - y)) := by
            refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (hcont_q.intervalIntegrable (μ := volume) _ _) ?_
            intro t ht
            have := (hm_strictMono m).monotone (show x - y / 2 ≤ x - t by linarith [ht.2])
            linarith
    have hqs_half := (hm_quasisymmetric_aux m (x - y / 2) (y / 2) (by linarith)).1
    have h1eq : x - y / 2 + y / 2 = x := by ring
    have h2eq : x - y / 2 - y / 2 = x - y := by ring
    rw [h1eq, h2eq] at hqs_half
    have hb_le : b ≤ (M0 + 1) * (hm m (x - y / 2) - hm m (x - y)) := by
      simp only [b]; linarith
    have hM1 : 0 < 2 * (M0 + 1) := by have := M0_pos; positivity
    have hqy : y * (b / (2 * (M0 + 1))) ≤ y * q := by
      rw [hq_int, ← hsplit_int]
      have : y * (b / (2 * (M0 + 1))) ≤ (y / 2) * (hm m (x - y / 2) - hm m (x - y)) := by
        rw [mul_div_assoc', div_le_iff₀ hM1]
        nlinarith
      linarith
    exact le_of_mul_le_mul_left hqy hy
  have hp_pos : 0 < p := lt_of_lt_of_le (by have := M0_pos; positivity) hp_ge
  have hq_pos : 0 < q := lt_of_lt_of_le (by have := M0_pos; positivity) hq_ge
  -- Exact algebraic formulas for Ux, Uy, Vx, Vy in terms of a, b, p, q
  have hUx : Ux m x y = (a + b) / (2 * y) := by simp only [Ux, a, b]; ring
  have hUy : Uy m x y = (p - q) / (2 * y) := by
    simp only [Uy, p, q, a, b, IR, IL]; field_simp; ring
  have hVx : Vx m x y = (a - b) / (2 * y) := by simp only [Vx, a, b]; ring
  have hVy : Vy m x y = (p + q) / (2 * y) := by
    simp only [Vy, p, q, a, b, IR, IL]; field_simp; ring
  have hJ : Ux m x y * Vy m x y - Uy m x y * Vx m x y =
      (a * q + b * p) / (2 * y ^ 2) := by
    rw [hUx, hUy, hVx, hVy]; field_simp; ring
  have hFrob : Ux m x y ^ 2 + Uy m x y ^ 2 + Vx m x y ^ 2 + Vy m x y ^ 2 =
      (a ^ 2 + b ^ 2 + p ^ 2 + q ^ 2) / (2 * y ^ 2) := by
    rw [hUx, hUy, hVx, hVy]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hJ]; positivity
  · rw [hJ, hFrob, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnum : a ^ 2 + b ^ 2 + p ^ 2 + q ^ 2 ≤ 4 * M0 * (a * b) := by
      have ha2 : a ^ 2 ≤ M0 * (a * b) := by
        rw [sq]
        calc a * a ≤ a * (M0 * b) := mul_le_mul_of_nonneg_left hab (le_of_lt ha_pos)
          _ = M0 * (a * b) := by ring
      have hb2 : b ^ 2 ≤ M0 * (a * b) := by
        rw [sq]
        calc b * b ≤ b * (M0 * a) := mul_le_mul_of_nonneg_left hba (le_of_lt hb_pos)
          _ = M0 * (a * b) := by ring
      have hp2 : p ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (le_of_lt hp_pos) hp_le 2
      have hq2 : q ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (le_of_lt hq_pos) hq_le 2
      linarith
    have hM1 : 0 < M0 + 1 := by have := M0_pos; linarith
    have hden : a * b / (M0 + 1) ≤ a * q + b * p := by
      have h1 : a * (b / (2 * (M0 + 1))) ≤ a * q := by gcongr
      have h2 : b * (a / (2 * (M0 + 1))) ≤ b * p := by gcongr
      have : a * (b / (2 * (M0 + 1))) + b * (a / (2 * (M0 + 1))) = a * b / (M0 + 1) := by
        field_simp [ne_of_gt hM1]; ring
      linarith
    have hK : K0 * (a * b / (M0 + 1)) = 4 * M0 * (a * b) := by
      unfold K0; field_simp
    calc a ^ 2 + b ^ 2 + p ^ 2 + q ^ 2
        ≤ 4 * M0 * (a * b) := hnum
      _ = K0 * (a * b / (M0 + 1)) := hK.symm
      _ ≤ K0 * (a * q + b * p) := mul_le_mul_of_nonneg_left hden (le_of_lt K0_pos)
  · rw [hFrob]
    set Mf := (3 / 2 : ℝ) ^ m
    have ha_lip : a ≤ Mf * y := by
      have h := hm_lipschitz m (x + y) x
      have h1 : |(x + y) - x| = y := by simp [abs_of_pos hy]
      rw [h1] at h
      exact le_trans (le_abs_self _) h
    have hb_lip : b ≤ Mf * y := by
      have h := hm_lipschitz m x (x - y)
      have h1 : |x - (x - y)| = y := by simp [abs_of_pos hy]
      rw [h1] at h
      exact le_trans (le_abs_self _) h
    rw [div_le_iff₀ (by positivity : 0 < 2 * y ^ 2)]
    have ha2 : a ^ 2 ≤ (Mf * y) ^ 2 := pow_le_pow_left₀ (le_of_lt ha_pos) ha_lip 2
    have hb2 : b ^ 2 ≤ (Mf * y) ^ 2 := pow_le_pow_left₀ (le_of_lt hb_pos) hb_lip 2
    have hp2 : p ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (le_of_lt hp_pos) hp_le 2
    have hq2 : q ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (le_of_lt hq_pos) hq_le 2
    have hsum4 : a ^ 2 + b ^ 2 + p ^ 2 + q ^ 2 ≤ 4 * (Mf * y) ^ 2 := by linarith
    have heq4 : 4 * Mf ^ 2 * (2 * y ^ 2) = 8 * (Mf * y) ^ 2 := by ring
    linarith [sq_nonneg (Mf * y)]

/-! ## Section 4: Conformal Cayley map `Ψ`, pullback `F_m`, matrix `A_m`, and 2D pullback identity -/

private noncomputable def e0 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private def cayleyDen (z : E2) : ℝ := (1 - z 0) ^ 2 + (z 1) ^ 2

private noncomputable def psi1 (z : E2) : ℝ := -2 * z 1 / cayleyDen z
private noncomputable def psi2 (z : E2) : ℝ := (1 - (z 0) ^ 2 - (z 1) ^ 2) / cayleyDen z
private noncomputable def psi (z : E2) : ℝ × ℝ := (psi1 z, psi2 z)

private lemma norm_sq_E2 (z : E2) : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma e0_apply_zero : e0 0 = 1 := by simp [e0]
private lemma e0_apply_one : e0 1 = 0 := by simp [e0]

private lemma cayleyDen_pos_of_ne_e0 {z : E2} (hz : z ≠ e0) : 0 < cayleyDen z := by
  unfold cayleyDen
  have hne : 1 - z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    ext i
    match i with
    | 0 => rw [e0_apply_zero]; linarith [h.1]
    | 1 => rw [e0_apply_one]; exact h.2
  rcases hne with h0 | h1
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)

private lemma ne_e0_of_mem_ball {z : E2} (hz : z ∈ Metric.ball (0 : E2) 1) : z ≠ e0 := by
  intro h
  rw [Metric.mem_ball, dist_zero_right, h] at hz
  have he : ‖e0‖ = 1 := by simp [e0]
  linarith

private lemma psi2_pos_of_mem_ball {z : E2} (hz : z ∈ Metric.ball (0 : E2) 1) :
    0 < psi2 z := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hsq : (z 0) ^ 2 + (z 1) ^ 2 < 1 := by
    rw [← norm_sq_E2]
    nlinarith [norm_nonneg z]
  unfold psi2
  exact div_pos (by linarith) (cayleyDen_pos_of_ne_e0 (ne_e0_of_mem_ball (by
    rwa [Metric.mem_ball, dist_zero_right])))

private lemma psi2_nonneg_of_mem_closedBall {z : E2}
    (hz : z ∈ Metric.closedBall (0 : E2) 1) (hne : z ≠ e0) :
    0 ≤ psi2 z := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hsq : (z 0) ^ 2 + (z 1) ^ 2 ≤ 1 := by
    rw [← norm_sq_E2]
    nlinarith [norm_nonneg z]
  unfold psi2
  exact div_nonneg (by linarith) (le_of_lt (cayleyDen_pos_of_ne_e0 hne))

private lemma psi_zero : psi (0 : E2) = (0, 1) := by
  simp [psi, psi1, psi2, cayleyDen]

private lemma one_add_psi_sq {z : E2} (hne : z ≠ e0) :
    1 + psi1 z ^ 2 + psi2 z ^ 2 = 2 * (1 + (z 0) ^ 2 + (z 1) ^ 2) / cayleyDen z := by
  have hd : cayleyDen z ≠ 0 := ne_of_gt (cayleyDen_pos_of_ne_e0 hne)
  unfold psi1 psi2 cayleyDen at *
  field_simp
  ring

private lemma psi_contDiffOn :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) psi {z : E2 | z ≠ e0} := by
  have hc0 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : E2 => z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : E2 => z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hden : ContDiff ℝ (∞ : WithTop ℕ∞) cayleyDen :=
    ((contDiff_const.sub hc0).pow 2).add (hc1.pow 2)
  have hp1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) psi1 {z : E2 | z ≠ e0} :=
    (contDiff_const.mul hc1).contDiffOn.div hden.contDiffOn
      (fun z hz => ne_of_gt (cayleyDen_pos_of_ne_e0 hz))
  have hp2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) psi2 {z : E2 | z ≠ e0} :=
    ((contDiff_const.sub (hc0.pow 2)).sub (hc1.pow 2)).contDiffOn.div hden.contDiffOn
      (fun z hz => ne_of_gt (cayleyDen_pos_of_ne_e0 hz))
  exact hp1.prodMk hp2

private lemma psi_hasFDerivAt {z : E2} (hne : z ≠ e0) :
    let d := cayleyDen z
    let c := 4 * (z 0 - 1) * z 1 / d ^ 2
    let s := 2 * ((1 - z 0) ^ 2 - (z 1) ^ 2) / d ^ 2
    HasFDerivAt psi1
      (c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + (-s) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z ∧
    HasFDerivAt psi2
      (s • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + c • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z ∧
    c ^ 2 + s ^ 2 = 4 / d ^ 2 := by
  intro d c s
  have hd : d ≠ 0 := ne_of_gt (cayleyDen_pos_of_ne_e0 hne)
  have h0 : HasFDerivAt (fun x : E2 => x 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun x : E2 => x 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hden : HasFDerivAt cayleyDen
      ((-2 * (1 - z 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
       (2 * z 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z := by
    have hsub : HasFDerivAt (fun x : E2 => 1 - x 0)
        ((0 : E2 →L[ℝ] ℝ) - EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z :=
      (hasFDerivAt_const (1 : ℝ) z).sub h0
    have ha : HasFDerivAt (fun x : E2 => (1 - x 0) ^ 2)
        (((2 : ℕ) • (1 - z 0) ^ (2 - 1)) • ((0 : E2 →L[ℝ] ℝ) - EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) z :=
      hsub.pow 2
    have hb : HasFDerivAt (fun x : E2 => (x 1) ^ 2)
        (((2 : ℕ) • (z 1) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z :=
      h1.pow 2
    have hab : HasFDerivAt cayleyDen
        (((2 : ℕ) • (1 - z 0) ^ (2 - 1)) • ((0 : E2 →L[ℝ] ℝ) - EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
         ((2 : ℕ) • (z 1) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z :=
      ha.add hb
    have hL : ((2 : ℕ) • (1 - z 0) ^ (2 - 1)) • ((0 : E2 →L[ℝ] ℝ) - EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        ((2 : ℕ) • (z 1) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) =
        (-2 * (1 - z 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * z 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      ext v
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
        EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rwa [hL] at hab
  refine ⟨?_, ?_, ?_⟩
  · have hq := hasFDerivAt_div (h1.const_mul (-2 : ℝ)) hden hd
    have hL : (cayleyDen z)⁻¹ • ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) -
        (-2 * z 1 / cayleyDen z ^ 2) •
          ((-2 * (1 - z 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
           (2 * z 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
        c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (-s) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      ext v
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, c, s, d]
      have hd_def : cayleyDen z = (1 - z 0) ^ 2 + (z 1) ^ 2 := rfl
      field_simp [hd]
      rw [hd_def]; ring
    rw [← hL]
    exact hq
  · have hnum : HasFDerivAt (fun x : E2 => 1 - (x 0) ^ 2 - (x 1) ^ 2)
        (((0 : E2 →L[ℝ] ℝ) - ((2 : ℕ) • (z 0) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
         ((2 : ℕ) • (z 1) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z :=
      ((hasFDerivAt_const (1 : ℝ) z).sub (h0.pow 2)).sub (h1.pow 2)
    have hq := hasFDerivAt_div hnum hden hd
    have hL : (cayleyDen z)⁻¹ •
          (((0 : E2 →L[ℝ] ℝ) - ((2 : ℕ) • (z 0) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
           ((2 : ℕ) • (z 1) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) -
        ((1 - (z 0) ^ 2 - (z 1) ^ 2) / cayleyDen z ^ 2) •
          ((-2 * (1 - z 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
           (2 * z 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
        s • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        c • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      ext v
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
        EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, c, s, d]
      have hd_def : cayleyDen z = (1 - z 0) ^ 2 + (z 1) ^ 2 := rfl
      field_simp [hd]
      rw [hd_def]; ring
    rw [← hL]
    exact hq
  · simp only [c, s]
    field_simp [hd]
    simp only [d, cayleyDen]
    ring

/-! ### Pullback map `Fm`, Jacobian `DF_m`, symmetric elliptic matrix `A_m` -/

private noncomputable def F0 (m : ℕ) (z : E2) : ℝ := Um m (psi z)
private noncomputable def F1 (m : ℕ) (z : E2) : ℝ := Vm m (psi z)

private lemma F0_contDiffOn (m : ℕ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (F0 m) (Metric.ball (0 : E2) 1) := by
  have hsub : Metric.ball (0 : E2) 1 ⊆ {z : E2 | z ≠ e0} := fun z hz => ne_e0_of_mem_ball hz
  exact (Um_contDiffOn m).comp (psi_contDiffOn.mono hsub) (fun z hz => psi2_pos_of_mem_ball hz)

private lemma F1_contDiffOn (m : ℕ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (F1 m) (Metric.ball (0 : E2) 1) := by
  have hsub : Metric.ball (0 : E2) 1 ⊆ {z : E2 | z ≠ e0} := fun z hz => ne_e0_of_mem_ball hz
  exact (Vm_contDiffOn m).comp (psi_contDiffOn.mono hsub) (fun z hz => psi2_pos_of_mem_ball hz)

private noncomputable def p00 (m : ℕ) (z : E2) : ℝ := OMA.S_mo_510944.partialDeriv 0 (F0 m) z
private noncomputable def p01 (m : ℕ) (z : E2) : ℝ := OMA.S_mo_510944.partialDeriv 1 (F0 m) z
private noncomputable def p10 (m : ℕ) (z : E2) : ℝ := OMA.S_mo_510944.partialDeriv 0 (F1 m) z
private noncomputable def p11 (m : ℕ) (z : E2) : ℝ := OMA.S_mo_510944.partialDeriv 1 (F1 m) z
private noncomputable def JF (m : ℕ) (z : E2) : ℝ := p00 m z * p11 m z - p01 m z * p10 m z

private lemma partialDeriv_contDiffOn {f : E2 → ℝ} {s : Set E2} (hs : IsOpen s)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f s) (i : Fin 2) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (OMA.S_mo_510944.partialDeriv i f) s := by
  have hfd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fderiv ℝ f) s :=
    hf.fderiv_of_isOpen hs (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp_contDiffOn hfd

private lemma partialDeriv_eq_of_hasFDerivAt {f : E2 → ℝ} {L : E2 →L[ℝ] ℝ} {z : E2}
    (hf : HasFDerivAt f L z) (i : Fin 2) :
    OMA.S_mo_510944.partialDeriv i f z = L (EuclideanSpace.single i (1 : ℝ)) := by
  unfold OMA.S_mo_510944.partialDeriv
  rw [hf.fderiv]

private lemma partialDeriv_eq_formula (m : ℕ) {z : E2} (hz : z ∈ Metric.ball (0 : E2) 1) :
    let d := cayleyDen z
    let c := 4 * (z 0 - 1) * z 1 / d ^ 2
    let s := 2 * ((1 - z 0) ^ 2 - (z 1) ^ 2) / d ^ 2
    let ux := Ux m (psi1 z) (psi2 z)
    let uy := Uy m (psi1 z) (psi2 z)
    let vx := Vx m (psi1 z) (psi2 z)
    let vy := Vy m (psi1 z) (psi2 z)
    p00 m z = ux * c + uy * s ∧
    p01 m z = -ux * s + uy * c ∧
    p10 m z = vx * c + vy * s ∧
    p11 m z = -vx * s + vy * c := by
  intro d c s ux uy vx vy
  have hne := ne_e0_of_mem_ball hz
  have hy := psi2_pos_of_mem_ball hz
  rcases psi_hasFDerivAt hne with ⟨hp1, hp2, _⟩
  have hpsi : HasFDerivAt psi
      ((c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + (-s) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).prod
       (s • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + c • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) z :=
    hp1.prodMk hp2
  have hF0 : HasFDerivAt (F0 m)
      ((ux • ContinuousLinearMap.fst ℝ ℝ ℝ + uy • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + (-s) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).prod
         (s • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + c • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) z :=
    (Um_hasFDerivAt m hy).comp z hpsi
  have hF1 : HasFDerivAt (F1 m)
      ((vx • ContinuousLinearMap.fst ℝ ℝ ℝ + vy • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + (-s) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).prod
         (s • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + c • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) z :=
    (Vm_hasFDerivAt m hy).comp z hpsi
  have he00 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
    simp
  have he01 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
    simp
  have he10 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by
    simp
  have he11 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 1 := by
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold p00
    rw [partialDeriv_eq_of_hasFDerivAt hF0 0]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.prod_apply, smul_eq_mul, he00, he10]
    ring
  · unfold p01
    rw [partialDeriv_eq_of_hasFDerivAt hF0 1]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.prod_apply, smul_eq_mul, he01, he11]
    ring
  · unfold p10
    rw [partialDeriv_eq_of_hasFDerivAt hF1 0]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.prod_apply, smul_eq_mul, he00, he10]
    ring
  · unfold p11
    rw [partialDeriv_eq_of_hasFDerivAt hF1 1]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.prod_apply, smul_eq_mul, he01, he11]
    ring

private lemma JF_pos_and_distortion (m : ℕ) {z : E2} (hz : z ∈ Metric.ball (0 : E2) 1) :
    0 < JF m z ∧
    p00 m z ^ 2 + p01 m z ^ 2 + p10 m z ^ 2 + p11 m z ^ 2 ≤ K0 * JF m z ∧
    p00 m z ^ 2 + p01 m z ^ 2 + p10 m z ^ 2 + p11 m z ^ 2 ≤
      16 * ((3 / 2 : ℝ) ^ m) ^ 2 / (cayleyDen z) ^ 2 := by
  have hne := ne_e0_of_mem_ball hz
  have hy := psi2_pos_of_mem_ball hz
  have hcs := (psi_hasFDerivAt hne).2.2
  rcases partialDeriv_eq_formula m hz with ⟨h00, h01, h10, h11⟩
  rcases Phi_distortion_and_bounds m hy with ⟨hJPhi, hDistPhi, hFrobPhi⟩
  set d := cayleyDen z
  set c := 4 * (z 0 - 1) * z 1 / d ^ 2
  set s := 2 * ((1 - z 0) ^ 2 - (z 1) ^ 2) / d ^ 2
  set ux := Ux m (psi1 z) (psi2 z)
  set uy := Uy m (psi1 z) (psi2 z)
  set vx := Vx m (psi1 z) (psi2 z)
  set vy := Vy m (psi1 z) (psi2 z)
  have hJF_eq : JF m z = (ux * vy - uy * vx) * (c ^ 2 + s ^ 2) := by
    unfold JF; rw [h00, h01, h10, h11]; ring
  have hFrob_eq : p00 m z ^ 2 + p01 m z ^ 2 + p10 m z ^ 2 + p11 m z ^ 2 =
      (ux ^ 2 + uy ^ 2 + vx ^ 2 + vy ^ 2) * (c ^ 2 + s ^ 2) := by
    rw [h00, h01, h10, h11]; ring
  have hdpos : 0 < d := cayleyDen_pos_of_ne_e0 hne
  have hcs_pos : 0 < c ^ 2 + s ^ 2 := by rw [hcs]; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hJF_eq]; exact mul_pos hJPhi hcs_pos
  · rw [hJF_eq, hFrob_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hDistPhi (le_of_lt hcs_pos)
  · rw [hFrob_eq, hcs]
    calc (ux ^ 2 + uy ^ 2 + vx ^ 2 + vy ^ 2) * (4 / d ^ 2)
        ≤ (4 * ((3 / 2 : ℝ) ^ m) ^ 2) * (4 / d ^ 2) := by gcongr
      _ = 16 * ((3 / 2 : ℝ) ^ m) ^ 2 / d ^ 2 := by ring

private noncomputable def Am (m : ℕ) (z : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (p11 m z ^ 2 + p01 m z ^ 2) / JF m z
    | 0, 1 => -(p11 m z * p10 m z + p01 m z * p00 m z) / JF m z
    | 1, 0 => -(p11 m z * p10 m z + p01 m z * p00 m z) / JF m z
    | 1, 1 => (p10 m z ^ 2 + p00 m z ^ 2) / JF m z

private lemma Am_isUniformlyElliptic (m : ℕ) :
    OMA.S_mo_510944.IsUniformlyElliptic (1 / K0) K0 (Am m) := by
  have hball_open : IsOpen (Metric.ball (0 : E2) 1) := Metric.isOpen_ball
  have hp00 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (p00 m) (Metric.ball 0 1) :=
    partialDeriv_contDiffOn hball_open (F0_contDiffOn m) 0
  have hp01 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (p01 m) (Metric.ball 0 1) :=
    partialDeriv_contDiffOn hball_open (F0_contDiffOn m) 1
  have hp10 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (p10 m) (Metric.ball 0 1) :=
    partialDeriv_contDiffOn hball_open (F1_contDiffOn m) 0
  have hp11 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (p11 m) (Metric.ball 0 1) :=
    partialDeriv_contDiffOn hball_open (F1_contDiffOn m) 1
  have hJF : ContDiffOn ℝ (∞ : WithTop ℕ∞) (JF m) (Metric.ball 0 1) :=
    (hp00.mul hp11).sub (hp01.mul hp10)
  have hJFne : ∀ z ∈ Metric.ball (0 : E2) 1, JF m z ≠ 0 :=
    fun z hz => ne_of_gt (JF_pos_and_distortion m hz).1
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hinf : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => Am m z i j) (Metric.ball 0 1) := by
      fin_cases i <;> fin_cases j <;> simp only [Am, Matrix.of_apply, Fin.zero_eta, Fin.mk_one]
      · exact ((hp11.pow 2).add (hp01.pow 2)).div hJF hJFne
      · exact (((hp11.mul hp10).add (hp01.mul hp00)).neg).div hJF hJFne
      · exact (((hp11.mul hp10).add (hp01.mul hp00)).neg).div hJF hJFne
      · exact ((hp10.pow 2).add (hp00.pow 2)).div hJF hJFne
    exact hinf.of_le (by simp)
  · intro z _ i j
    fin_cases i <;> fin_cases j <;> simp [Am]
  · intro z hz ξ
    rcases JF_pos_and_distortion m hz with ⟨hJpos, hDist, _⟩
    have hJne : JF m z ≠ 0 := ne_of_gt hJpos
    set a00 := Am m z 0 0
    set a01 := Am m z 0 1
    set a11 := Am m z 1 1
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2, Am m z i j * ξ i * ξ j) =
        a00 * ξ 0 ^ 2 + 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 1 ^ 2 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have hsym : Am m z 1 0 = a01 := by simp [a01, Am]
      simp only [a00, a01, a11, hsym]
      ring
    have hnorm : (∑ i : Fin 2, ξ i ^ 2) = ξ 0 ^ 2 + ξ 1 ^ 2 := by
      rw [Fin.sum_univ_two]
    rw [hsum, hnorm]
    have hquad_eq : a00 * ξ 0 ^ 2 + 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 1 ^ 2 =
        ((p11 m z * ξ 0 - p10 m z * ξ 1) ^ 2 + (-p01 m z * ξ 0 + p00 m z * ξ 1) ^ 2) / JF m z := by
      simp only [a00, a01, a11, Am, Matrix.of_apply]
      field_simp; ring
    have hquad_dual : a00 * ξ 1 ^ 2 - 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 0 ^ 2 =
        ((p11 m z * ξ 1 + p10 m z * ξ 0) ^ 2 + (p01 m z * ξ 1 + p00 m z * ξ 0) ^ 2) / JF m z := by
      simp only [a00, a01, a11, Am, Matrix.of_apply]
      field_simp; ring
    have hsum_dual :
        (a00 * ξ 0 ^ 2 + 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 1 ^ 2) +
        (a00 * ξ 1 ^ 2 - 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 0 ^ 2) =
        (p00 m z ^ 2 + p01 m z ^ 2 + p10 m z ^ 2 + p11 m z ^ 2) / JF m z * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
      rw [hquad_eq, hquad_dual]; field_simp; ring
    have hq1_nonneg : 0 ≤ a00 * ξ 0 ^ 2 + 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 1 ^ 2 := by
      rw [hquad_eq]; positivity
    have hq2_nonneg : 0 ≤ a00 * ξ 1 ^ 2 - 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 0 ^ 2 := by
      rw [hquad_dual]; positivity
    have htr_le : (p00 m z ^ 2 + p01 m z ^ 2 + p10 m z ^ 2 + p11 m z ^ 2) / JF m z ≤ K0 :=
      (div_le_iff₀ hJpos).mpr hDist
    have hupper : a00 * ξ 0 ^ 2 + 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 1 ^ 2 ≤
        K0 * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
      have h1 : a00 * ξ 0 ^ 2 + 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 1 ^ 2 ≤
          (p00 m z ^ 2 + p01 m z ^ 2 + p10 m z ^ 2 + p11 m z ^ 2) / JF m z *
            (ξ 0 ^ 2 + ξ 1 ^ 2) := by linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right htr_le (by positivity))
    have hupper_dual : a00 * ξ 1 ^ 2 - 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 0 ^ 2 ≤
        K0 * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
      have h1 : a00 * ξ 1 ^ 2 - 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 0 ^ 2 ≤
          (p00 m z ^ 2 + p01 m z ^ 2 + p10 m z ^ 2 + p11 m z ^ 2) / JF m z *
            (ξ 0 ^ 2 + ξ 1 ^ 2) := by linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right htr_le (by positivity))
    have hdetA : a00 * a11 - a01 ^ 2 = 1 := by
      have hJeq : JF m z = p00 m z * p11 m z - p01 m z * p10 m z := rfl
      simp only [a00, a01, a11, Am, Matrix.of_apply]
      field_simp [hJne]
      rw [hJeq]; ring
    have hprod_ge : (ξ 0 ^ 2 + ξ 1 ^ 2) ^ 2 ≤
        (a00 * ξ 0 ^ 2 + 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 1 ^ 2) *
        (a00 * ξ 1 ^ 2 - 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 0 ^ 2) := by
      have hid :
          (a00 * ξ 0 ^ 2 + 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 1 ^ 2) *
          (a00 * ξ 1 ^ 2 - 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 0 ^ 2) -
          (a01 * (ξ 0 ^ 2 - ξ 1 ^ 2) + (a11 - a00) * ξ 0 * ξ 1) ^ 2 =
          (a00 * a11 - a01 ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2) ^ 2 := by ring
      rw [hdetA, one_mul] at hid
      have hsq : 0 ≤ (a01 * (ξ 0 ^ 2 - ξ 1 ^ 2) + (a11 - a00) * ξ 0 * ξ 1) ^ 2 := sq_nonneg _
      linarith
    refine ⟨?_, hupper⟩
    have hKpos : 0 < K0 := K0_pos
    by_cases hξ : ξ 0 ^ 2 + ξ 1 ^ 2 = 0
    · rw [hξ, mul_zero]; exact hq1_nonneg
    · have hξpos : 0 < ξ 0 ^ 2 + ξ 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hξ)
      have h1 : (ξ 0 ^ 2 + ξ 1 ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤
          (K0 * (a00 * ξ 0 ^ 2 + 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 1 ^ 2)) * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
        have hstep := le_trans hprod_ge (mul_le_mul_of_nonneg_left hupper_dual hq1_nonneg)
        have hl : (ξ 0 ^ 2 + ξ 1 ^ 2) ^ 2 = (ξ 0 ^ 2 + ξ 1 ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2) := by ring
        have hr : (a00 * ξ 0 ^ 2 + 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 1 ^ 2) * (K0 * (ξ 0 ^ 2 + ξ 1 ^ 2)) =
            (K0 * (a00 * ξ 0 ^ 2 + 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 1 ^ 2)) * (ξ 0 ^ 2 + ξ 1 ^ 2) := by ring
        linarith
      have h2 : ξ 0 ^ 2 + ξ 1 ^ 2 ≤
          K0 * (a00 * ξ 0 ^ 2 + 2 * a01 * ξ 0 * ξ 1 + a11 * ξ 1 ^ 2) :=
        le_of_mul_le_mul_right h1 hξpos
      rw [one_div, inv_mul_le_iff₀ hKpos]
      exact h2

/-! ### Exact 2D Schwarz-symmetry pullback divergence identity -/

private lemma partialDeriv_comm {f : E2 → ℝ} {z : E2}
    (hf : ContDiffAt ℝ (∞ : WithTop ℕ∞) f z) :
    OMA.S_mo_510944.partialDeriv 0 (OMA.S_mo_510944.partialDeriv 1 f) z =
    OMA.S_mo_510944.partialDeriv 1 (OMA.S_mo_510944.partialDeriv 0 f) z := by
  have hsym := hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr le_top)).differentiableAt (by simp)
  have h0 : HasFDerivAt (OMA.S_mo_510944.partialDeriv 1 f)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ f) z)) z := by
    change HasFDerivAt (fun x => (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) (fderiv ℝ f x)) _ z
    exact (ContinuousLinearMap.apply ℝ ℝ _).hasFDerivAt.comp z hfd.hasFDerivAt
  have h1 : HasFDerivAt (OMA.S_mo_510944.partialDeriv 0 f)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ f) z)) z := by
    change HasFDerivAt (fun x => (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) (fderiv ℝ f x)) _ z
    exact (ContinuousLinearMap.apply ℝ ℝ _).hasFDerivAt.comp z hfd.hasFDerivAt
  rw [partialDeriv_eq_of_hasFDerivAt h0 0, partialDeriv_eq_of_hasFDerivAt h1 1]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsym.eq (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)

private lemma partialDeriv_comp_pair {w : ℝ × ℝ → ℝ} {f0 f1 : E2 → ℝ} {z : E2}
    {wu wv : ℝ}
    (hw : HasFDerivAt w (wu • ContinuousLinearMap.fst ℝ ℝ ℝ + wv • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (f0 z, f1 z))
    (hf0 : DifferentiableAt ℝ f0 z) (hf1 : DifferentiableAt ℝ f1 z) (i : Fin 2) :
    OMA.S_mo_510944.partialDeriv i (fun x => w (f0 x, f1 x)) z =
      wu * OMA.S_mo_510944.partialDeriv i f0 z + wv * OMA.S_mo_510944.partialDeriv i f1 z := by
  have hcomp : HasFDerivAt (fun x => w (f0 x, f1 x))
      ((wu • ContinuousLinearMap.fst ℝ ℝ ℝ + wv • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((fderiv ℝ f0 z).prod (fderiv ℝ f1 z))) z :=
    hw.comp z (hf0.hasFDerivAt.prodMk hf1.hasFDerivAt)
  rw [partialDeriv_eq_of_hasFDerivAt hcomp i]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.prod_apply, smul_eq_mul, OMA.S_mo_510944.partialDeriv]

private lemma partialDeriv_mul_add {a b f g : E2 → ℝ} {z : E2}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : Fin 2) :
    OMA.S_mo_510944.partialDeriv i (fun x => a x * f x - b x * g x) z =
      OMA.S_mo_510944.partialDeriv i a z * f z + a z * OMA.S_mo_510944.partialDeriv i f z -
      (OMA.S_mo_510944.partialDeriv i b z * g z + b z * OMA.S_mo_510944.partialDeriv i g z) := by
  have h : HasFDerivAt (fun x => a x * f x - b x * g x)
      ((a z • fderiv ℝ f z + f z • fderiv ℝ a z) - (b z • fderiv ℝ g z + g z • fderiv ℝ b z)) z :=
    (ha.hasFDerivAt.mul hf.hasFDerivAt).sub (hb.hasFDerivAt.mul hg.hasFDerivAt)
  rw [partialDeriv_eq_of_hasFDerivAt h i]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, OMA.S_mo_510944.partialDeriv]
  ring

private lemma pullback_div_eq_zero (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {w wu wv wuu wuv wvv : ℝ × ℝ → ℝ}
    (hw : ∀ p : ℝ × ℝ, -σ < p.2 →
      HasFDerivAt w (wu p • ContinuousLinearMap.fst ℝ ℝ ℝ + wv p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hwu : ∀ p : ℝ × ℝ, -σ < p.2 →
      HasFDerivAt wu (wuu p • ContinuousLinearMap.fst ℝ ℝ ℝ + wuv p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hwv : ∀ p : ℝ × ℝ, -σ < p.2 →
      HasFDerivAt wv (wuv p • ContinuousLinearMap.fst ℝ ℝ ℝ + wvv p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hharm : ∀ p : ℝ × ℝ, -σ < p.2 → wuu p + wvv p = 0)
    {u : E2 → ℝ} (hu_eq : ∀ z ∈ Metric.ball (0 : E2) 1, u z = w (F0 m z, F1 m z))
    {z : E2} (hz : z ∈ Metric.ball (0 : E2) 1) :
    ∑ i : Fin 2, OMA.S_mo_510944.partialDeriv i
      (fun y => ∑ j : Fin 2, Am m y i j * OMA.S_mo_510944.partialDeriv j u y) z = 0 := by
  have hopen : IsOpen (Metric.ball (0 : E2) 1) := Metric.isOpen_ball
  have hnhds : Metric.ball (0 : E2) 1 ∈ 𝓝 z := hopen.mem_nhds hz
  have hF0_diff : ∀ y ∈ Metric.ball (0 : E2) 1, DifferentiableAt ℝ (F0 m) y :=
    fun y hy => ((F0_contDiffOn m).contDiffAt (hopen.mem_nhds hy)).differentiableAt (by simp)
  have hF1_diff : ∀ y ∈ Metric.ball (0 : E2) 1, DifferentiableAt ℝ (F1 m) y :=
    fun y hy => ((F1_contDiffOn m).contDiffAt (hopen.mem_nhds hy)).differentiableAt (by simp)
  have hF1_gt : ∀ y ∈ Metric.ball (0 : E2) 1, -σ < F1 m y := by
    intro y hy
    have hv : 0 < F1 m y := Vm_pos (psi2_pos_of_mem_ball hy)
    linarith
  have hdu : ∀ y ∈ Metric.ball (0 : E2) 1, ∀ j : Fin 2,
      OMA.S_mo_510944.partialDeriv j u y =
        wu (F0 m y, F1 m y) * OMA.S_mo_510944.partialDeriv j (F0 m) y +
        wv (F0 m y, F1 m y) * OMA.S_mo_510944.partialDeriv j (F1 m) y := by
    intro y hy j
    have hev : u =ᶠ[𝓝 y] fun x => w (F0 m x, F1 m x) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 1, hopen.mem_nhds hy, hu_eq⟩
    have hfd : fderiv ℝ u y = fderiv ℝ (fun x => w (F0 m x, F1 m x)) y := hev.fderiv_eq
    have hstep : OMA.S_mo_510944.partialDeriv j u y =
        OMA.S_mo_510944.partialDeriv j (fun x => w (F0 m x, F1 m x)) y := by
      unfold OMA.S_mo_510944.partialDeriv; rw [hfd]
    rw [hstep]
    exact partialDeriv_comp_pair (hw _ (hF1_gt y hy)) (hF0_diff y hy) (hF1_diff y hy) j
  have hflux0 : (fun y => ∑ j : Fin 2, Am m y 0 j * OMA.S_mo_510944.partialDeriv j u y) =ᶠ[𝓝 z]
      fun y => p11 m y * wu (F0 m y, F1 m y) - p01 m y * wv (F0 m y, F1 m y) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 1, hnhds, fun y hy => ?_⟩
    dsimp only
    rw [Fin.sum_univ_two, hdu y hy 0, hdu y hy 1]
    have hJne : JF m y ≠ 0 := ne_of_gt (JF_pos_and_distortion m hy).1
    have hJeq : JF m y = p00 m y * p11 m y - p01 m y * p10 m y := rfl
    change Am m y 0 0 * (wu (F0 m y, F1 m y) * p00 m y + wv (F0 m y, F1 m y) * p10 m y) +
      Am m y 0 1 * (wu (F0 m y, F1 m y) * p01 m y + wv (F0 m y, F1 m y) * p11 m y) = _
    simp only [Am, Matrix.of_apply]
    field_simp [hJne]
    rw [hJeq]; ring
  have hflux1 : (fun y => ∑ j : Fin 2, Am m y 1 j * OMA.S_mo_510944.partialDeriv j u y) =ᶠ[𝓝 z]
      fun y => p00 m y * wv (F0 m y, F1 m y) - p10 m y * wu (F0 m y, F1 m y) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 1, hnhds, fun y hy => ?_⟩
    dsimp only
    rw [Fin.sum_univ_two, hdu y hy 0, hdu y hy 1]
    have hJne : JF m y ≠ 0 := ne_of_gt (JF_pos_and_distortion m hy).1
    have hJeq : JF m y = p00 m y * p11 m y - p01 m y * p10 m y := rfl
    change Am m y 1 0 * (wu (F0 m y, F1 m y) * p00 m y + wv (F0 m y, F1 m y) * p10 m y) +
      Am m y 1 1 * (wu (F0 m y, F1 m y) * p01 m y + wv (F0 m y, F1 m y) * p11 m y) = _
    simp only [Am, Matrix.of_apply]
    field_simp [hJne]
    rw [hJeq]; ring
  rw [Fin.sum_univ_two]
  have hpd0 : OMA.S_mo_510944.partialDeriv 0
      (fun y => ∑ j : Fin 2, Am m y 0 j * OMA.S_mo_510944.partialDeriv j u y) z =
      OMA.S_mo_510944.partialDeriv 0
        (fun y => p11 m y * wu (F0 m y, F1 m y) - p01 m y * wv (F0 m y, F1 m y)) z :=
    congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      (hflux0.fderiv_eq (𝕜 := ℝ))
  have hpd1 : OMA.S_mo_510944.partialDeriv 1
      (fun y => ∑ j : Fin 2, Am m y 1 j * OMA.S_mo_510944.partialDeriv j u y) z =
      OMA.S_mo_510944.partialDeriv 1
        (fun y => p00 m y * wv (F0 m y, F1 m y) - p10 m y * wu (F0 m y, F1 m y)) z :=
    congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      (hflux1.fderiv_eq (𝕜 := ℝ))
  rw [hpd0, hpd1]
  have hp00_d : DifferentiableAt ℝ (p00 m) z :=
    ((partialDeriv_contDiffOn hopen (F0_contDiffOn m) 0).contDiffAt hnhds).differentiableAt (by simp)
  have hp01_d : DifferentiableAt ℝ (p01 m) z :=
    ((partialDeriv_contDiffOn hopen (F0_contDiffOn m) 1).contDiffAt hnhds).differentiableAt (by simp)
  have hp10_d : DifferentiableAt ℝ (p10 m) z :=
    ((partialDeriv_contDiffOn hopen (F1_contDiffOn m) 0).contDiffAt hnhds).differentiableAt (by simp)
  have hp11_d : DifferentiableAt ℝ (p11 m) z :=
    ((partialDeriv_contDiffOn hopen (F1_contDiffOn m) 1).contDiffAt hnhds).differentiableAt (by simp)
  have hwu_d : DifferentiableAt ℝ (fun y => wu (F0 m y, F1 m y)) z :=
    ((hwu _ (hF1_gt z hz)).comp z ((hF0_diff z hz).hasFDerivAt.prodMk (hF1_diff z hz).hasFDerivAt)).differentiableAt
  have hwv_d : DifferentiableAt ℝ (fun y => wv (F0 m y, F1 m y)) z :=
    ((hwv _ (hF1_gt z hz)).comp z ((hF0_diff z hz).hasFDerivAt.prodMk (hF1_diff z hz).hasFDerivAt)).differentiableAt
  rw [partialDeriv_mul_add hp11_d hp01_d hwu_d hwv_d 0,
      partialDeriv_mul_add hp00_d hp10_d hwv_d hwu_d 1]
  rw [partialDeriv_comp_pair (hwu _ (hF1_gt z hz)) (hF0_diff z hz) (hF1_diff z hz) 0,
      partialDeriv_comp_pair (hwv _ (hF1_gt z hz)) (hF0_diff z hz) (hF1_diff z hz) 0,
      partialDeriv_comp_pair (hwu _ (hF1_gt z hz)) (hF0_diff z hz) (hF1_diff z hz) 1,
      partialDeriv_comp_pair (hwv _ (hF1_gt z hz)) (hF0_diff z hz) (hF1_diff z hz) 1]
  have hsch0 : OMA.S_mo_510944.partialDeriv 0 (p01 m) z = OMA.S_mo_510944.partialDeriv 1 (p00 m) z :=
    partialDeriv_comm ((F0_contDiffOn m).contDiffAt hnhds)
  have hsch1 : OMA.S_mo_510944.partialDeriv 0 (p11 m) z = OMA.S_mo_510944.partialDeriv 1 (p10 m) z :=
    partialDeriv_comm ((F1_contDiffOn m).contDiffAt hnhds)
  have hlap := hharm (F0 m z, F1 m z) (hF1_gt z hz)
  change OMA.S_mo_510944.partialDeriv 0 (p11 m) z * wu (F0 m z, F1 m z) +
      p11 m z * (wuu (F0 m z, F1 m z) * p00 m z + wuv (F0 m z, F1 m z) * p10 m z) -
      (OMA.S_mo_510944.partialDeriv 0 (p01 m) z * wv (F0 m z, F1 m z) +
      p01 m z * (wuv (F0 m z, F1 m z) * p00 m z + wvv (F0 m z, F1 m z) * p10 m z)) +
    (OMA.S_mo_510944.partialDeriv 1 (p00 m) z * wv (F0 m z, F1 m z) +
      p00 m z * (wuv (F0 m z, F1 m z) * p01 m z + wvv (F0 m z, F1 m z) * p11 m z) -
      (OMA.S_mo_510944.partialDeriv 1 (p10 m) z * wu (F0 m z, F1 m z) +
      p10 m z * (wuu (F0 m z, F1 m z) * p01 m z + wuv (F0 m z, F1 m z) * p11 m z))) = 0
  rw [hsch0, hsch1]
  linear_combination (p00 m z * p11 m z - p01 m z * p10 m z) * hlap

/-! ## Section 5: Shifted-`arctan` harmonic `w_m`, boundary Hausdorff bound, and contradiction -/

private noncomputable def phiAtom (c σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.arctan ((c - p.1) / (p.2 + σ))

private noncomputable def phiAtomU (c σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(p.2 + σ) / ((c - p.1) ^ 2 + (p.2 + σ) ^ 2)

private noncomputable def phiAtomV (c σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(c - p.1) / ((c - p.1) ^ 2 + (p.2 + σ) ^ 2)

private noncomputable def phiAtomUU (c σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  -2 * (p.2 + σ) * (c - p.1) / ((c - p.1) ^ 2 + (p.2 + σ) ^ 2) ^ 2

private noncomputable def phiAtomUV (c σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((p.2 + σ) ^ 2 - (c - p.1) ^ 2) / ((c - p.1) ^ 2 + (p.2 + σ) ^ 2) ^ 2

private noncomputable def phiAtomVV (c σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * (p.2 + σ) * (c - p.1) / ((c - p.1) ^ 2 + (p.2 + σ) ^ 2) ^ 2

private lemma phiAtom_contDiffOn (c σ : ℝ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (phiAtom c σ) {p : ℝ × ℝ | -σ < p.2} := by
  unfold phiAtom
  have hq : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => (c - p.1) / (p.2 + σ))
      {p : ℝ × ℝ | -σ < p.2} :=
    (contDiff_const.sub contDiff_fst).contDiffOn.div
      (contDiff_snd.add contDiff_const).contDiffOn (fun p hp => by have hp' : -σ < p.2 := hp; linarith)
  exact Real.contDiff_arctan.comp_contDiffOn hq

private lemma phiAtom_derivs (c σ : ℝ) {p : ℝ × ℝ} (hp : -σ < p.2) :
    HasFDerivAt (phiAtom c σ)
      (phiAtomU c σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
       phiAtomV c σ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
    HasFDerivAt (phiAtomU c σ)
      (phiAtomUU c σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
       phiAtomUV c σ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
    HasFDerivAt (phiAtomV c σ)
      (phiAtomUV c σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
       phiAtomVV c σ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
    phiAtomUU c σ p + phiAtomVV c σ p = 0 := by
  have hv : 0 < p.2 + σ := by linarith
  have hvne : p.2 + σ ≠ 0 := ne_of_gt hv
  have hden : (c - p.1) ^ 2 + (p.2 + σ) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ => c - q.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h := (hasFDerivAt_const c p).sub (hasFDerivAt_fst (𝕜 := ℝ))
    have h0 : (0 : ℝ × ℝ →L[ℝ] ℝ) - ContinuousLinearMap.fst ℝ ℝ ℝ = -ContinuousLinearMap.fst ℝ ℝ ℝ :=
      zero_sub _
    rw [h0] at h
    exact h
  have hf2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 + σ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ)).add (hasFDerivAt_const σ p)
    have h0 : ContinuousLinearMap.snd ℝ ℝ ℝ + (0 : ℝ × ℝ →L[ℝ] ℝ) = ContinuousLinearMap.snd ℝ ℝ ℝ :=
      add_zero _
    rw [h0] at h
    exact h
  have hden_f : HasFDerivAt (fun q : ℝ × ℝ => (c - q.1) ^ 2 + (q.2 + σ) ^ 2)
      ((-2 * (c - p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (2 * (p.2 + σ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h12 : HasFDerivAt (fun q : ℝ × ℝ => (c - q.1) ^ 2 + (q.2 + σ) ^ 2)
        (((2 : ℕ) • (c - p.1) ^ (2 - 1)) • (-ContinuousLinearMap.fst ℝ ℝ ℝ) +
         ((2 : ℕ) • (p.2 + σ) ^ (2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hf1.pow 2).add (hf2.pow 2)
    have hL : ((2 : ℕ) • (c - p.1) ^ (2 - 1)) • (-ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((2 : ℕ) • (p.2 + σ) ^ (2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ =
        (-2 * (c - p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * (p.2 + σ)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext (fun ⟨dx, dy⟩ => ?_)
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.neg_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rwa [hL] at h12
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold phiAtom
    have hq := hasFDerivAt_div hf1 hf2 hvne
    have h : HasFDerivAt (fun q : ℝ × ℝ => Real.arctan ((c - q.1) / (q.2 + σ)))
        ((1 / (1 + ((c - p.1) / (p.2 + σ)) ^ 2)) •
          ((p.2 + σ)⁻¹ • (-ContinuousLinearMap.fst ℝ ℝ ℝ) -
           ((c - p.1) / (p.2 + σ) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_arctan ((c - p.1) / (p.2 + σ))).comp_hasFDerivAt p hq
    have hL : (1 / (1 + ((c - p.1) / (p.2 + σ)) ^ 2)) •
        ((p.2 + σ)⁻¹ • (-ContinuousLinearMap.fst ℝ ℝ ℝ) -
         ((c - p.1) / (p.2 + σ) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        phiAtomU c σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        phiAtomV c σ p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext (fun ⟨dx, dy⟩ => ?_)
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, phiAtomU, phiAtomV]
      have h1sq : 1 + ((c - p.1) / (p.2 + σ)) ^ 2 = ((c - p.1) ^ 2 + (p.2 + σ) ^ 2) / (p.2 + σ) ^ 2 := by
        field_simp [hvne]; ring
      rw [h1sq]
      field_simp [hvne, hden]
      ring
    rwa [hL] at h
  · unfold phiAtomU
    have hf2neg : HasFDerivAt (fun q : ℝ × ℝ => -(q.2 + σ)) (-ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      hf2.neg
    have h := hasFDerivAt_div hf2neg hden_f hden
    have hL : ((c - p.1) ^ 2 + (p.2 + σ) ^ 2)⁻¹ • (-ContinuousLinearMap.snd ℝ ℝ ℝ) -
        (-(p.2 + σ) / ((c - p.1) ^ 2 + (p.2 + σ) ^ 2) ^ 2) •
          ((-2 * (c - p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (2 * (p.2 + σ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        phiAtomUU c σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        phiAtomUV c σ p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext (fun ⟨dx, dy⟩ => ?_)
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, phiAtomUU, phiAtomUV]
      field_simp [hden]
      ring
    rwa [hL] at h
  · unfold phiAtomV
    have hf1neg : HasFDerivAt (fun q : ℝ × ℝ => -(c - q.1)) (-(-ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      hf1.neg
    have h := hasFDerivAt_div hf1neg hden_f hden
    have hL : ((c - p.1) ^ 2 + (p.2 + σ) ^ 2)⁻¹ • (-(-ContinuousLinearMap.fst ℝ ℝ ℝ)) -
        (-(c - p.1) / ((c - p.1) ^ 2 + (p.2 + σ) ^ 2) ^ 2) •
          ((-2 * (c - p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (2 * (p.2 + σ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        phiAtomUV c σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        phiAtomVV c σ p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext (fun ⟨dx, dy⟩ => ?_)
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, phiAtomUV, phiAtomVV]
      field_simp [hden]
      ring
    rwa [hL] at h
  · simp only [phiAtomUU, phiAtomVV]; ring

private lemma quad_lower_bound {M σ s : ℝ} (hσ : 0 < σ) (hs : |s| ≤ M) {p : ℝ × ℝ} (hp : 0 ≤ p.2) :
    1 + p.1 ^ 2 + p.2 ^ 2 ≤ (2 + 2 * M ^ 2 / σ ^ 2 + 1 / σ ^ 2) * ((s - p.1) ^ 2 + (p.2 + σ) ^ 2) := by
  have h1 : σ ^ 2 ≤ (s - p.1) ^ 2 + (p.2 + σ) ^ 2 := by nlinarith
  have h2 : s ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs s]; exact sq_le_sq' (by linarith [abs_nonneg s]) hs
  have h3 : 2 * M ^ 2 ≤ (2 * M ^ 2 / σ ^ 2) * ((s - p.1) ^ 2 + (p.2 + σ) ^ 2) := by
    calc 2 * M ^ 2 = (2 * M ^ 2 / σ ^ 2) * σ ^ 2 := by field_simp
      _ ≤ (2 * M ^ 2 / σ ^ 2) * ((s - p.1) ^ 2 + (p.2 + σ) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : 1 ≤ (1 / σ ^ 2) * ((s - p.1) ^ 2 + (p.2 + σ) ^ 2) := by
    calc (1 : ℝ) = (1 / σ ^ 2) * σ ^ 2 := by field_simp
      _ ≤ (1 / σ ^ 2) * ((s - p.1) ^ 2 + (p.2 + σ) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : p.1 ^ 2 ≤ 2 * (s - p.1) ^ 2 + 2 * s ^ 2 := by nlinarith [sq_nonneg (p.1 - 2 * s)]
  have h6 : p.2 ^ 2 ≤ (p.2 + σ) ^ 2 := by nlinarith
  nlinarith

private lemma pair_decay_U_bound {a b σ : ℝ} (hab : a ≤ b) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ × ℝ, 0 ≤ p.2 →
      |phiAtomU b σ p - phiAtomU a σ p| ≤ C / (1 + p.1 ^ 2 + p.2 ^ 2) := by
  set M := max |a| |b| + 1
  set C0 := 2 + 2 * M ^ 2 / σ ^ 2 + 1 / σ ^ 2
  set K := 4 * M + 4 * σ + 4 * M ^ 2 + 4 * σ ^ 2 + 4
  have hM : 0 < M := by positivity
  have hC0 : 0 < C0 := by positivity
  have hK : 0 < K := by positivity
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
  refine ⟨(b - a + 1) * C0 ^ 2 * K, by positivity, fun p hp => ?_⟩
  have haM : |a| ≤ M := by linarith [le_max_left |a| |b|]
  have hbM : |b| ≤ M := by linarith [le_max_right |a| |b|]
  have hR : 0 < 1 + p.1 ^ 2 + p.2 ^ 2 := by positivity
  have hv : 0 < p.2 + σ := by linarith
  have hDa : 1 + p.1 ^ 2 + p.2 ^ 2 ≤ C0 * ((a - p.1) ^ 2 + (p.2 + σ) ^ 2) :=
    quad_lower_bound hσ haM hp
  have hDb : 1 + p.1 ^ 2 + p.2 ^ 2 ≤ C0 * ((b - p.1) ^ 2 + (p.2 + σ) ^ 2) :=
    quad_lower_bound hσ hbM hp
  have hDa_pos : 0 < (a - p.1) ^ 2 + (p.2 + σ) ^ 2 := by positivity
  have hDb_pos : 0 < (b - p.1) ^ 2 + (p.2 + σ) ^ 2 := by positivity
  have hdiff : phiAtomU b σ p - phiAtomU a σ p =
      (p.2 + σ) * (b - a) * (a + b - 2 * p.1) /
      (((b - p.1) ^ 2 + (p.2 + σ) ^ 2) * ((a - p.1) ^ 2 + (p.2 + σ) ^ 2)) := by
    unfold phiAtomU; field_simp [ne_of_gt hDa_pos, ne_of_gt hDb_pos]; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hDb_pos hDa_pos)]
  have hden_ge : (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 ≤
      C0 ^ 2 * (((b - p.1) ^ 2 + (p.2 + σ) ^ 2) * ((a - p.1) ^ 2 + (p.2 + σ) ^ 2)) := by
    have := mul_le_mul hDb hDa (le_of_lt hR) (by positivity)
    linarith
  have hnum_le : |(p.2 + σ) * (b - a) * (a + b - 2 * p.1)| ≤
      (b - a) * K * (1 + p.1 ^ 2 + p.2 ^ 2) := by
    have ha_abs := abs_le.mp haM
    have hb_abs := abs_le.mp hbM
    have h1 : |a + b - 2 * p.1| ≤ 2 * M + 2 * |p.1| := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le p.1, le_abs_self p.1]
    rw [abs_mul, abs_mul, abs_of_pos hv, abs_of_nonneg hba0]
    have h4 : (p.2 + σ) * |a + b - 2 * p.1| ≤ (p.2 + σ) * (2 * M + 2 * |p.1|) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hv)
    have h5 : (p.2 + σ) * (2 * M + 2 * |p.1|) ≤ K * (1 + p.1 ^ 2 + p.2 ^ 2) := by
      have hp1sq : |p.1| ^ 2 = p.1 ^ 2 := sq_abs p.1
      have ha1 : 2 * |p.1| ≤ 1 + p.1 ^ 2 := by linarith [sq_nonneg (|p.1| - 1)]
      have ha2 : 2 * p.2 ≤ 1 + p.2 ^ 2 := by linarith [sq_nonneg (p.2 - 1)]
      have ha3 : 2 * p.2 * |p.1| ≤ p.2 ^ 2 + p.1 ^ 2 := by linarith [sq_nonneg (p.2 - |p.1|)]
      have ha4 : 2 * p.2 * M ≤ M * (1 + p.2 ^ 2) := by
        have := mul_le_mul_of_nonneg_left ha2 (le_of_lt hM); linarith
      have ha5 : 2 * σ * |p.1| ≤ σ * (1 + p.1 ^ 2) := by
        have := mul_le_mul_of_nonneg_left ha1 (le_of_lt hσ); linarith
      have ha6 : 2 * σ * M ≤ M ^ 2 + σ ^ 2 := by linarith [sq_nonneg (M - σ)]
      have hsum1 : (p.2 + σ) * (2 * M + 2 * |p.1|) =
          2 * p.2 * M + 2 * p.2 * |p.1| + 2 * σ * M + 2 * σ * |p.1| := by ring
      have hb1 : M * (1 + p.2 ^ 2) ≤ M * (1 + p.1 ^ 2 + p.2 ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg p.1]) (le_of_lt hM)
      have hb2 : σ * (1 + p.1 ^ 2) ≤ σ * (1 + p.1 ^ 2 + p.2 ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg p.2]) (le_of_lt hσ)
      have hb3 : M ^ 2 + σ ^ 2 ≤ (M ^ 2 + σ ^ 2) * (1 + p.1 ^ 2 + p.2 ^ 2) := by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + p.1 ^ 2 + p.2 ^ 2 by
          linarith [sq_nonneg p.1, sq_nonneg p.2]) (by positivity : 0 ≤ M ^ 2 + σ ^ 2)
        linarith
      have hb4 : (M + σ + M ^ 2 + σ ^ 2 + 1) * (1 + p.1 ^ 2 + p.2 ^ 2) ≤
          K * (1 + p.1 ^ 2 + p.2 ^ 2) :=
        mul_le_mul_of_nonneg_right (by simp only [K]; linarith [sq_nonneg M, sq_nonneg σ]) (le_of_lt hR)
      linarith
    have h6 := le_trans h4 h5
    calc (p.2 + σ) * (b - a) * |a + b - 2 * p.1|
        = (b - a) * ((p.2 + σ) * |a + b - 2 * p.1|) := by ring
      _ ≤ (b - a) * (K * (1 + p.1 ^ 2 + p.2 ^ 2)) := mul_le_mul_of_nonneg_left h6 hba0
      _ = (b - a) * K * (1 + p.1 ^ 2 + p.2 ^ 2) := by ring
  rw [div_le_div_iff₀ (mul_pos hDb_pos hDa_pos) hR]
  have hC_ge : (b - a) * C0 ^ 2 * K ≤ (b - a + 1) * C0 ^ 2 * K := by
    have := mul_le_mul_of_nonneg_right (show b - a ≤ b - a + 1 by linarith) (by positivity : 0 ≤ C0 ^ 2 * K)
    linarith
  calc |(p.2 + σ) * (b - a) * (a + b - 2 * p.1)| * (1 + p.1 ^ 2 + p.2 ^ 2)
      ≤ ((b - a) * K * (1 + p.1 ^ 2 + p.2 ^ 2)) * (1 + p.1 ^ 2 + p.2 ^ 2) :=
        mul_le_mul_of_nonneg_right hnum_le (le_of_lt hR)
    _ = (b - a) * K * (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 := by ring
    _ ≤ (b - a) * K * (C0 ^ 2 * (((b - p.1) ^ 2 + (p.2 + σ) ^ 2) * ((a - p.1) ^ 2 + (p.2 + σ) ^ 2))) :=
        mul_le_mul_of_nonneg_left hden_ge (mul_nonneg hba0 (le_of_lt hK))
    _ = ((b - a) * C0 ^ 2 * K) * (((b - p.1) ^ 2 + (p.2 + σ) ^ 2) * ((a - p.1) ^ 2 + (p.2 + σ) ^ 2)) := by ring
    _ ≤ ((b - a + 1) * C0 ^ 2 * K) * (((b - p.1) ^ 2 + (p.2 + σ) ^ 2) * ((a - p.1) ^ 2 + (p.2 + σ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hC_ge (mul_nonneg (le_of_lt hDb_pos) (le_of_lt hDa_pos))

private lemma pair_decay_V_bound {a b σ : ℝ} (hab : a ≤ b) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ × ℝ, 0 ≤ p.2 →
      |phiAtomV b σ p - phiAtomV a σ p| ≤ C / (1 + p.1 ^ 2 + p.2 ^ 2) := by
  set M := max |a| |b| + 1
  set C0 := 2 + 2 * M ^ 2 / σ ^ 2 + 1 / σ ^ 2
  set K := 4 * M + 4 * σ + 4 * M ^ 2 + 4 * σ ^ 2 + 4
  have hM : 0 < M := by positivity
  have hC0 : 0 < C0 := by positivity
  have hK : 0 < K := by positivity
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
  refine ⟨(b - a + 1) * C0 ^ 2 * K, by positivity, fun p hp => ?_⟩
  have haM : |a| ≤ M := by linarith [le_max_left |a| |b|]
  have hbM : |b| ≤ M := by linarith [le_max_right |a| |b|]
  have hR : 0 < 1 + p.1 ^ 2 + p.2 ^ 2 := by positivity
  have hv : 0 < p.2 + σ := by linarith
  have hDa : 1 + p.1 ^ 2 + p.2 ^ 2 ≤ C0 * ((a - p.1) ^ 2 + (p.2 + σ) ^ 2) :=
    quad_lower_bound hσ haM hp
  have hDb : 1 + p.1 ^ 2 + p.2 ^ 2 ≤ C0 * ((b - p.1) ^ 2 + (p.2 + σ) ^ 2) :=
    quad_lower_bound hσ hbM hp
  have hDa_pos : 0 < (a - p.1) ^ 2 + (p.2 + σ) ^ 2 := by positivity
  have hDb_pos : 0 < (b - p.1) ^ 2 + (p.2 + σ) ^ 2 := by positivity
  have hdiff : phiAtomV b σ p - phiAtomV a σ p =
      (b - a) * ((a - p.1) * (b - p.1) - (p.2 + σ) ^ 2) /
      (((b - p.1) ^ 2 + (p.2 + σ) ^ 2) * ((a - p.1) ^ 2 + (p.2 + σ) ^ 2)) := by
    unfold phiAtomV; field_simp [ne_of_gt hDa_pos, ne_of_gt hDb_pos]; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hDb_pos hDa_pos)]
  have hden_ge : (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 ≤
      C0 ^ 2 * (((b - p.1) ^ 2 + (p.2 + σ) ^ 2) * ((a - p.1) ^ 2 + (p.2 + σ) ^ 2)) := by
    have := mul_le_mul hDb hDa (le_of_lt hR) (by positivity)
    linarith
  have hnum_le : |(b - a) * ((a - p.1) * (b - p.1) - (p.2 + σ) ^ 2)| ≤
      (b - a) * K * (1 + p.1 ^ 2 + p.2 ^ 2) := by
    rw [abs_mul, abs_of_nonneg hba0]
    have hinner : |(a - p.1) * (b - p.1) - (p.2 + σ) ^ 2| ≤ K * (1 + p.1 ^ 2 + p.2 ^ 2) := by
      have ha1 : |a - p.1| ≤ M + |p.1| := by have := abs_sub a p.1; linarith
      have hb1 : |b - p.1| ≤ M + |p.1| := by have := abs_sub b p.1; linarith
      have hprod1 : |(a - p.1) * (b - p.1)| ≤ (M + |p.1|) ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul ha1 hb1 (abs_nonneg _) (by positivity)
      have htri : |(a - p.1) * (b - p.1) - (p.2 + σ) ^ 2| ≤
          |(a - p.1) * (b - p.1)| + (p.2 + σ) ^ 2 := by
        have h := abs_sub ((a - p.1) * (b - p.1)) ((p.2 + σ) ^ 2)
        rwa [abs_of_nonneg (sq_nonneg (p.2 + σ))] at h
      have hp1sq : |p.1| ^ 2 = p.1 ^ 2 := sq_abs p.1
      have hbound1 : (M + |p.1|) ^ 2 ≤ 2 * M ^ 2 + 2 * p.1 ^ 2 := by
        linarith [sq_nonneg (M - |p.1|)]
      have hbound2 : (p.2 + σ) ^ 2 ≤ 2 * p.2 ^ 2 + 2 * σ ^ 2 := by
        linarith [sq_nonneg (p.2 - σ)]
      have h1 : 2 * M ^ 2 + 2 * σ ^ 2 ≤ (2 * M ^ 2 + 2 * σ ^ 2) * (1 + p.1 ^ 2 + p.2 ^ 2) := by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + p.1 ^ 2 + p.2 ^ 2 by
          linarith [sq_nonneg p.1, sq_nonneg p.2]) (by positivity : 0 ≤ 2 * M ^ 2 + 2 * σ ^ 2)
        linarith
      have h2 : (2 * M ^ 2 + 2 * σ ^ 2 + 2) * (1 + p.1 ^ 2 + p.2 ^ 2) ≤
          K * (1 + p.1 ^ 2 + p.2 ^ 2) :=
        mul_le_mul_of_nonneg_right (by simp only [K]; linarith [sq_nonneg M, sq_nonneg σ]) (le_of_lt hR)
      linarith
    calc (b - a) * |(a - p.1) * (b - p.1) - (p.2 + σ) ^ 2|
        ≤ (b - a) * (K * (1 + p.1 ^ 2 + p.2 ^ 2)) := mul_le_mul_of_nonneg_left hinner hba0
      _ = (b - a) * K * (1 + p.1 ^ 2 + p.2 ^ 2) := by ring
  rw [div_le_div_iff₀ (mul_pos hDb_pos hDa_pos) hR]
  have hC_ge : (b - a) * C0 ^ 2 * K ≤ (b - a + 1) * C0 ^ 2 * K := by
    have := mul_le_mul_of_nonneg_right (show b - a ≤ b - a + 1 by linarith) (by positivity : 0 ≤ C0 ^ 2 * K)
    linarith
  calc |(b - a) * ((a - p.1) * (b - p.1) - (p.2 + σ) ^ 2)| * (1 + p.1 ^ 2 + p.2 ^ 2)
      ≤ ((b - a) * K * (1 + p.1 ^ 2 + p.2 ^ 2)) * (1 + p.1 ^ 2 + p.2 ^ 2) :=
        mul_le_mul_of_nonneg_right hnum_le (le_of_lt hR)
    _ = (b - a) * K * (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 := by ring
    _ ≤ (b - a) * K * (C0 ^ 2 * (((b - p.1) ^ 2 + (p.2 + σ) ^ 2) * ((a - p.1) ^ 2 + (p.2 + σ) ^ 2))) :=
        mul_le_mul_of_nonneg_left hden_ge (mul_nonneg hba0 (le_of_lt hK))
    _ = ((b - a) * C0 ^ 2 * K) * (((b - p.1) ^ 2 + (p.2 + σ) ^ 2) * ((a - p.1) ^ 2 + (p.2 + σ) ^ 2)) := by ring
    _ ≤ ((b - a + 1) * C0 ^ 2 * K) * (((b - p.1) ^ 2 + (p.2 + σ) ^ 2) * ((a - p.1) ^ 2 + (p.2 + σ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hC_ge (mul_nonneg (le_of_lt hDb_pos) (le_of_lt hDa_pos))

private lemma pair_decay_bounds {a b σ : ℝ} (hab : a ≤ b) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ × ℝ, 0 ≤ p.2 →
      0 ≤ phiAtom b σ p - phiAtom a σ p ∧
      phiAtom b σ p - phiAtom a σ p ≤ C / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) ∧
      |phiAtomU b σ p - phiAtomU a σ p| ≤ C / (1 + p.1 ^ 2 + p.2 ^ 2) ∧
      |phiAtomV b σ p - phiAtomV a σ p| ≤ C / (1 + p.1 ^ 2 + p.2 ^ 2) := by
  rcases pair_decay_U_bound hab hσ with ⟨CU, hCU_pos, hCU⟩
  rcases pair_decay_V_bound hab hσ with ⟨CV, hCV_pos, hCV⟩
  set M := max |a| |b| + 1
  have hM : 0 < M := by positivity
  have haM : |a| ≤ M := by linarith [le_max_left |a| |b|]
  have hbM : |b| ≤ M := by linarith [le_max_right |a| |b|]
  set C0 : ℝ := 2 + 2 * M ^ 2 / σ ^ 2 + 1 / σ ^ 2
  have hC0 : 0 < C0 := by positivity
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
  set C1 : ℝ := (b - a + 1) * Real.sqrt C0
  set C : ℝ := max C1 (max CU CV)
  have hC_pos : 0 < C := lt_of_lt_of_le hCU_pos (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨C, hC_pos, fun p hp => ?_⟩
  have hR : 0 < 1 + p.1 ^ 2 + p.2 ^ 2 := by positivity
  have hv : 0 < p.2 + σ := by linarith
  refine ⟨?_, ?_,
    le_trans (hCU p hp) (div_le_div_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt hR)),
    le_trans (hCV p hp) (div_le_div_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt hR))⟩
  · unfold phiAtom
    have hle : (a - p.1) / (p.2 + σ) ≤ (b - p.1) / (p.2 + σ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hv)
    linarith [Real.arctan_mono hle]
  · have hderiv : ∀ s ∈ Set.Icc a b,
        HasDerivWithinAt (fun x => Real.arctan ((x - p.1) / (p.2 + σ)))
          ((p.2 + σ) / ((s - p.1) ^ 2 + (p.2 + σ) ^ 2)) (Set.Icc a b) s := by
      intro s _
      have h1 : HasDerivAt (fun x => (x - p.1) / (p.2 + σ)) (1 / (p.2 + σ)) s := by
        simpa using ((hasDerivAt_id s).sub_const p.1).div_const (p.2 + σ)
      have h2 : HasDerivAt (fun x => Real.arctan ((x - p.1) / (p.2 + σ)))
          (1 / (1 + ((s - p.1) / (p.2 + σ)) ^ 2) * (1 / (p.2 + σ))) s := by
        simpa [Function.comp_def] using (Real.hasDerivAt_arctan ((s - p.1) / (p.2 + σ))).comp s h1
      have hval : 1 / (1 + ((s - p.1) / (p.2 + σ)) ^ 2) * (1 / (p.2 + σ)) =
          (p.2 + σ) / ((s - p.1) ^ 2 + (p.2 + σ) ^ 2) := by
        have hvne : p.2 + σ ≠ 0 := ne_of_gt hv
        have hdsne : (s - p.1) ^ 2 + (p.2 + σ) ^ 2 ≠ 0 := ne_of_gt (by positivity)
        have h1sq : 1 + ((s - p.1) / (p.2 + σ)) ^ 2 = ((s - p.1) ^ 2 + (p.2 + σ) ^ 2) / (p.2 + σ) ^ 2 := by
          field_simp [hvne]; ring
        rw [h1sq]; field_simp [hvne, hdsne]
      rw [hval] at h2
      exact h2.hasDerivWithinAt
    have hbd : ∀ s ∈ Set.Icc a b,
        ‖(p.2 + σ) / ((s - p.1) ^ 2 + (p.2 + σ) ^ 2)‖ ≤
          Real.sqrt C0 / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) := by
      intro s hs
      have hsM : |s| ≤ M := by
        have h1 := abs_le.mp haM
        have h2 := abs_le.mp hbM
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      have hDs := quad_lower_bound hσ hsM hp
      have hDs_pos : 0 < (s - p.1) ^ 2 + (p.2 + σ) ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_of_pos (div_pos hv hDs_pos)]
      have hv_le : p.2 + σ ≤ Real.sqrt ((s - p.1) ^ 2 + (p.2 + σ) ^ 2) := by
        rw [Real.le_sqrt (le_of_lt hv) (le_of_lt hDs_pos)]
        nlinarith [sq_nonneg (s - p.1)]
      have hsq_eq : Real.sqrt ((s - p.1) ^ 2 + (p.2 + σ) ^ 2) / ((s - p.1) ^ 2 + (p.2 + σ) ^ 2) =
          1 / Real.sqrt ((s - p.1) ^ 2 + (p.2 + σ) ^ 2) := by
        set r := Real.sqrt ((s - p.1) ^ 2 + (p.2 + σ) ^ 2)
        have hrpos : 0 < r := Real.sqrt_pos.mpr hDs_pos
        have hr2 : r * r = (s - p.1) ^ 2 + (p.2 + σ) ^ 2 := Real.mul_self_sqrt (le_of_lt hDs_pos)
        rw [← hr2]; field_simp [ne_of_gt hrpos]
      calc (p.2 + σ) / ((s - p.1) ^ 2 + (p.2 + σ) ^ 2)
          ≤ Real.sqrt ((s - p.1) ^ 2 + (p.2 + σ) ^ 2) / ((s - p.1) ^ 2 + (p.2 + σ) ^ 2) :=
            div_le_div_of_nonneg_right hv_le (le_of_lt hDs_pos)
        _ = 1 / Real.sqrt ((s - p.1) ^ 2 + (p.2 + σ) ^ 2) := hsq_eq
        _ ≤ Real.sqrt C0 / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) := by
            rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hDs_pos) (Real.sqrt_pos.mpr hR)]
            rw [one_mul, ← Real.sqrt_mul (le_of_lt hC0)]
            exact Real.sqrt_le_sqrt hDs
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
      (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    simp only [Real.norm_eq_abs] at hmvt
    have hnonneg : 0 ≤ Real.arctan ((b - p.1) / (p.2 + σ)) - Real.arctan ((a - p.1) / (p.2 + σ)) := by
      have hle : (a - p.1) / (p.2 + σ) ≤ (b - p.1) / (p.2 + σ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hv)
      linarith [Real.arctan_mono hle]
    have hab_abs : |b - a| = b - a := abs_of_nonneg hba0
    rw [abs_of_nonneg hnonneg, hab_abs] at hmvt
    unfold phiAtom
    calc Real.arctan ((b - p.1) / (p.2 + σ)) - Real.arctan ((a - p.1) / (p.2 + σ))
        ≤ Real.sqrt C0 / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) * (b - a) := hmvt
      _ = (b - a) * Real.sqrt C0 / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) := by ring
      _ ≤ C / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have h1 : (b - a) * Real.sqrt C0 ≤ C1 := by
            simp only [C1]; linarith [Real.sqrt_nonneg C0]
          exact le_trans h1 (le_max_left _ _)

private lemma cs2_sq (a b x y : ℝ) :
    (a * x + b * y) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (a * y - b * x)]

/-! ### Inverse Cayley map `γ : ℝ → ∂B₁` and Hausdorff 1-measure lower bound -/

private noncomputable def gammaS1 (s : ℝ) : E2 :=
  WithLp.toLp 2 ![(s ^ 2 - 1) / (s ^ 2 + 1), -2 * s / (s ^ 2 + 1)]

private lemma gammaS1_mem_sphere (s : ℝ) : gammaS1 s ∈ Metric.sphere (0 : E2) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖gammaS1 s‖ ^ 2 = 1 := by
    rw [norm_sq_E2]
    simp only [gammaS1, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpos : s ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hpos]; ring
  nlinarith [norm_nonneg (gammaS1 s)]

private lemma gammaS1_ne_e0 (s : ℝ) : gammaS1 s ≠ e0 := by
  intro h
  have h0 := congrArg (fun z : E2 => z 0) h
  rw [e0_apply_zero] at h0
  simp only [gammaS1, Matrix.cons_val_zero] at h0
  have hpos : (0 : ℝ) < s ^ 2 + 1 := by positivity
  have : s ^ 2 - 1 = s ^ 2 + 1 := (div_eq_one_iff_eq (ne_of_gt hpos)).mp h0
  linarith

private lemma psi_gammaS1 (s : ℝ) : psi (gammaS1 s) = (s, 0) := by
  have hpos : s ^ 2 + 1 ≠ 0 := by positivity
  have hg0 : gammaS1 s 0 = (s ^ 2 - 1) / (s ^ 2 + 1) := by simp [gammaS1]
  have hg1 : gammaS1 s 1 = -2 * s / (s ^ 2 + 1) := by simp [gammaS1]
  have hd : cayleyDen (gammaS1 s) = 4 / (s ^ 2 + 1) := by
    unfold cayleyDen
    rw [hg0, hg1]
    field_simp [hpos]; ring
  ext
  · change psi1 (gammaS1 s) = s
    unfold psi1
    rw [hg1, hd]
    field_simp [hpos]; ring
  · change psi2 (gammaS1 s) = 0
    unfold psi2
    rw [hg0, hg1, hd]
    field_simp [hpos]; ring

private lemma dist_gammaS1_ge {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |s - t| ≤ dist (gammaS1 s) (gammaS1 t) := by
  rw [dist_eq_norm]
  have hs1 : 0 < s ^ 2 + 1 := by positivity
  have ht1 : 0 < t ^ 2 + 1 := by positivity
  have hsq : ‖gammaS1 s - gammaS1 t‖ ^ 2 = 4 * (s - t) ^ 2 / ((s ^ 2 + 1) * (t ^ 2 + 1)) := by
    rw [norm_sq_E2]
    simp only [PiLp.sub_apply, gammaS1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    field_simp [ne_of_gt hs1, ne_of_gt ht1]; ring
  have hden : (s ^ 2 + 1) * (t ^ 2 + 1) ≤ 4 := by
    have hs2 : s ^ 2 + 1 ≤ 2 := by nlinarith [hs.1, hs.2]
    have ht2 : t ^ 2 + 1 ≤ 2 := by nlinarith [ht.1, ht.2]
    nlinarith
  have hge : (s - t) ^ 2 ≤ ‖gammaS1 s - gammaS1 t‖ ^ 2 := by
    rw [hsq, le_div_iff₀ (mul_pos hs1 ht1)]
    nlinarith [sq_nonneg (s - t)]
  have habs : |s - t| ^ 2 ≤ ‖gammaS1 s - gammaS1 t‖ ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg (s - t), norm_nonneg (gammaS1 s - gammaS1 t)]

private lemma hausdorffMeasure_gammaS1_ge {A : Set ℝ} (hA : A ⊆ Set.Icc (0 : ℝ) 1) :
    volume A ≤ Measure.hausdorffMeasure (1 : ℝ) (gammaS1 '' A) := by
  have hlip : LipschitzOnWith 1 psi1 (gammaS1 '' A) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hps : psi1 (gammaS1 s) = s := congrArg Prod.fst (psi_gammaS1 s)
    have hpt : psi1 (gammaS1 t) = t := congrArg Prod.fst (psi_gammaS1 t)
    rw [hps, hpt, NNReal.coe_one, one_mul, Real.dist_eq]
    exact dist_gammaS1_ge (hA hs) (hA ht)
  have himg : psi1 '' (gammaS1 '' A) = A := by
    ext x
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      have : psi1 (gammaS1 s) = s := congrArg Prod.fst (psi_gammaS1 s)
      rwa [this]
    · intro hx
      exact ⟨gammaS1 x, ⟨x, hx, rfl⟩, congrArg Prod.fst (psi_gammaS1 x)⟩
  have hle := hlip.hausdorffMeasure_image_le (d := (1 : ℝ)) (by norm_num)
  rw [himg, MeasureTheory.hausdorffMeasure_real] at hle
  simpa using hle

private lemma sphere_hausdorff_gt_half :
    ENNReal.ofReal (1 / 2 : ℝ) <
      Measure.hausdorffMeasure ((2 - 1 : ℕ) : ℝ) (Metric.sphere (0 : E2) 1) := by
  have hsub : gammaS1 '' Set.Icc (0 : ℝ) 1 ⊆ Metric.sphere (0 : E2) 1 := by
    rintro _ ⟨s, _, rfl⟩; exact gammaS1_mem_sphere s
  have h1 : volume (Set.Icc (0 : ℝ) 1) ≤ Measure.hausdorffMeasure (1 : ℝ) (Metric.sphere (0 : E2) 1) :=
    le_trans (hausdorffMeasure_gammaS1_ge subset_rfl) (measure_mono hsub)
  have hvol : volume (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal 1 := by
    rw [Real.volume_Icc]; norm_num
  have hlt : ENNReal.ofReal (1 / 2 : ℝ) < ENNReal.ofReal 1 :=
    ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hdim : ((2 - 1 : ℕ) : ℝ) = (1 : ℝ) := by norm_num
  rw [hdim]
  exact lt_of_lt_of_le (hvol ▸ hlt) h1

private lemma u_continuousOn_closedBall (m : ℕ) {σ Cw : ℝ} (hσ : 0 < σ) (hCw_pos : 0 < Cw)
    {w : ℝ × ℝ → ℝ}
    (hw_contDiff : ContDiffOn ℝ (∞ : WithTop ℕ∞) w {p : ℝ × ℝ | -σ < p.2})
    (hw_decay : ∀ p : ℝ × ℝ, 0 ≤ p.2 → |w p - 1| ≤ Cw / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2)) :
    ContinuousOn (fun z : E2 => if z = e0 then 1 else w (F0 m z, F1 m z))
      (Metric.closedBall (0 : E2) 1) := by
  intro z hz
  by_cases hze : z = e0
  · subst hze
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    set r0 : ℝ := min 1 (η / (Real.sqrt 17 * Cw + 1))
    refine ⟨r0, by positivity, ?_⟩
    intro y hy hdist
    by_cases hye : y = e0
    · simp [hye, hη]
    · simp only [if_neg hye, if_pos rfl, Real.dist_eq]
      have hpsi2 : 0 ≤ psi2 y := psi2_nonneg_of_mem_closedBall hy hye
      have hVnonneg : 0 ≤ F1 m y := Vm_nonneg hpsi2
      have h1 := hw_decay (F0 m y, F1 m y) hVnonneg
      have h2 : 1 + psi1 y ^ 2 + psi2 y ^ 2 ≤ 17 * (1 + F0 m y ^ 2 + F1 m y ^ 2) :=
        one_add_sq_le_seventeen_Um_Vm m (psi1 y) (psi2 y) hpsi2
      have h3 : 2 / cayleyDen y ≤ 1 + psi1 y ^ 2 + psi2 y ^ 2 := by
        rw [one_add_psi_sq hye]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt (cayleyDen_pos_of_ne_e0 hye))
        nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      have hd_eq : cayleyDen y = dist y e0 ^ 2 := by
        rw [dist_eq_norm, norm_sq_E2]
        simp only [cayleyDen, PiLp.sub_apply, e0_apply_zero, e0_apply_one, sub_zero]
        ring
      have hdist_pos : 0 < dist y e0 := dist_pos.mpr hye
      have h4 : 1 / (17 * dist y e0 ^ 2) ≤ 1 + F0 m y ^ 2 + F1 m y ^ 2 := by
        have h5 : 1 / dist y e0 ^ 2 ≤ 2 / cayleyDen y := by
          rw [hd_eq]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have h6 : 1 / dist y e0 ^ 2 ≤ 17 * (1 + F0 m y ^ 2 + F1 m y ^ 2) :=
          le_trans h5 (le_trans h3 h2)
        rw [div_le_iff₀ (by positivity)]
        have h7 := (div_le_iff₀ (by positivity : 0 < dist y e0 ^ 2)).mp h6
        linarith
      have h5 : 1 / Real.sqrt (1 + F0 m y ^ 2 + F1 m y ^ 2) ≤ Real.sqrt 17 * dist y e0 := by
        have hsq : 1 / (Real.sqrt 17 * dist y e0) ≤ Real.sqrt (1 + F0 m y ^ 2 + F1 m y ^ 2) := by
          have hlt : 0 < Real.sqrt 17 * dist y e0 := by positivity
          have heq : Real.sqrt 17 * dist y e0 = Real.sqrt (17 * dist y e0 ^ 2) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt hdist_pos)]
          rw [div_le_iff₀ hlt, heq, ← Real.sqrt_mul (by positivity : 0 ≤ 1 + F0 m y ^ 2 + F1 m y ^ 2)]
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          have := (div_le_iff₀ (by positivity : 0 < 17 * dist y e0 ^ 2)).mp h4
          linarith
        have hpos1 : 0 < Real.sqrt (1 + F0 m y ^ 2 + F1 m y ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hpos2 : 0 < Real.sqrt 17 * dist y e0 := by positivity
        rw [div_le_iff₀ hpos1]
        have hsq2 := (div_le_iff₀ hpos2).mp hsq
        linarith
      calc |w (F0 m y, F1 m y) - 1|
          ≤ Cw / Real.sqrt (1 + F0 m y ^ 2 + F1 m y ^ 2) := h1
        _ = Cw * (1 / Real.sqrt (1 + F0 m y ^ 2 + F1 m y ^ 2)) := by ring
        _ ≤ Cw * (Real.sqrt 17 * dist y e0) := mul_le_mul_of_nonneg_left h5 (le_of_lt hCw_pos)
        _ < (Real.sqrt 17 * Cw + 1) * r0 := by
            have hlt : dist y e0 < r0 := hdist
            have h1 : Cw * (Real.sqrt 17 * dist y e0) ≤ (Real.sqrt 17 * Cw + 1) * dist y e0 := by
              nlinarith [dist_nonneg (x := y) (y := e0)]
            exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hlt (by positivity))
        _ ≤ η := by
            have hr : r0 ≤ η / (Real.sqrt 17 * Cw + 1) := min_le_right _ _
            calc (Real.sqrt 17 * Cw + 1) * r0
                ≤ (Real.sqrt 17 * Cw + 1) * (η / (Real.sqrt 17 * Cw + 1)) :=
                  mul_le_mul_of_nonneg_left hr (by positivity)
              _ = η := by field_simp
  · have hopen_ne : IsOpen {y : E2 | y ≠ e0} := isOpen_ne
    have hev : (fun y : E2 => if y = e0 then 1 else w (F0 m y, F1 m y)) =ᶠ[𝓝[Metric.closedBall (0 : E2) 1] z]
        fun y => w (F0 m y, F1 m y) := by
      filter_upwards [nhdsWithin_le_nhds (hopen_ne.mem_nhds hze)] with y hy
      exact if_neg hy
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev (if_neg hze)
    have hpsi_c : ContinuousWithinAt psi (Metric.closedBall (0 : E2) 1) z :=
      (psi_contDiffOn.continuousOn.continuousAt (hopen_ne.mem_nhds hze)).continuousWithinAt
    have hU_c : ContinuousWithinAt (Um m) {p : ℝ × ℝ | 0 ≤ p.2} (psi z) :=
      Um_continuousOn_closed m (psi z) (psi2_nonneg_of_mem_closedBall hz hze)
    have hV_c : ContinuousWithinAt (Vm m) {p : ℝ × ℝ | 0 ≤ p.2} (psi z) :=
      Vm_continuousOn_closed m (psi z) (psi2_nonneg_of_mem_closedBall hz hze)
    have hmaps : Set.MapsTo psi (Metric.closedBall (0 : E2) 1 ∩ {y | y ≠ e0}) {p : ℝ × ℝ | 0 ≤ p.2} :=
      fun y hy => psi2_nonneg_of_mem_closedBall hy.1 hy.2
    have hF0_c : ContinuousWithinAt (F0 m) (Metric.closedBall (0 : E2) 1) z := by
      have hc := hU_c.comp (hpsi_c.mono Set.inter_subset_left) hmaps
      exact hc.mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (hopen_ne.mem_nhds hze)))
    have hF1_c : ContinuousWithinAt (F1 m) (Metric.closedBall (0 : E2) 1) z := by
      have hc := hV_c.comp (hpsi_c.mono Set.inter_subset_left) hmaps
      exact hc.mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (hopen_ne.mem_nhds hze)))
    have hopen_w : IsOpen {p : ℝ × ℝ | -σ < p.2} := isOpen_lt continuous_const continuous_snd
    have hw_ca : ContinuousAt w (F0 m z, F1 m z) :=
      hw_contDiff.continuousOn.continuousAt (hopen_w.mem_nhds (by
        show -σ < F1 m z
        have : 0 ≤ F1 m z := Vm_nonneg (psi2_nonneg_of_mem_closedBall hz hze)
        linarith))
    exact ContinuousAt.comp_continuousWithinAt (f := fun x => (F0 m x, F1 m x)) hw_ca
      (hF0_c.prodMk hF1_c)

private lemma u_grad_integrableOn (m : ℕ) {σ Cw : ℝ} (hσ : 0 < σ) (hCw_pos : 0 < Cw)
    {w wu wv : ℝ × ℝ → ℝ} {u : E2 → ℝ}
    (hu_eq : ∀ z ∈ Metric.ball (0 : E2) 1, u z = w (F0 m z, F1 m z))
    (hu_contDiffOn : ContDiffOn ℝ (∞ : WithTop ℕ∞) u (Metric.ball (0 : E2) 1))
    (hw_deriv : ∀ p : ℝ × ℝ, -σ < p.2 →
      HasFDerivAt w (wu p • ContinuousLinearMap.fst ℝ ℝ ℝ + wv p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hwu_bd : ∀ p : ℝ × ℝ, 0 ≤ p.2 → |wu p| ≤ Cw / (1 + p.1 ^ 2 + p.2 ^ 2))
    (hwv_bd : ∀ p : ℝ × ℝ, 0 ≤ p.2 → |wv p| ≤ Cw / (1 + p.1 ^ 2 + p.2 ^ 2)) :
    IntegrableOn (fun z => ‖fderiv ℝ u z‖ ^ 2) (Metric.ball (0 : E2) 1) volume := by
  have hfd_cont : ContinuousOn (fun z => ‖fderiv ℝ u z‖ ^ 2) (Metric.ball (0 : E2) 1) :=
    ((hu_contDiffOn.fderiv_of_isOpen Metric.isOpen_ball (m := ∞) (by simp)).continuousOn.norm).pow 2
  have hMgrad : ∀ z ∈ Metric.ball (0 : E2) 1,
      ‖fderiv ℝ u z‖ ^ 2 ≤ (68 * Cw * (3 / 2 : ℝ) ^ m) ^ 2 := by
    intro z hz
    have hne := ne_e0_of_mem_ball hz
    have hv : 0 < F1 m z := Vm_pos (psi2_pos_of_mem_ball hz)
    have hF0_d : DifferentiableAt ℝ (F0 m) z :=
      ((F0_contDiffOn m).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hF1_d : DifferentiableAt ℝ (F1 m) z :=
      ((F1_contDiffOn m).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hev : u =ᶠ[𝓝 z] fun y => w (F0 m y, F1 m y) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 1, Metric.isOpen_ball.mem_nhds hz, hu_eq⟩
    have hdu : HasFDerivAt u
        ((wu (F0 m z, F1 m z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          wv (F0 m z, F1 m z) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((fderiv ℝ (F0 m) z).prod (fderiv ℝ (F1 m) z))) z := by
      have hc : HasFDerivAt (fun y => w (F0 m y, F1 m y))
          ((wu (F0 m z, F1 m z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            wv (F0 m z, F1 m z) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            ((fderiv ℝ (F0 m) z).prod (fderiv ℝ (F1 m) z))) z := by
        simpa [Function.comp_def] using (hw_deriv (F0 m z, F1 m z) (by linarith)).comp z
          (hF0_d.hasFDerivAt.prodMk hF1_d.hasFDerivAt)
      exact hc.congr_of_eventuallyEq hev
    have hnorm_le : ‖fderiv ℝ u z‖ ≤ 68 * Cw * (3 / 2 : ℝ) ^ m := by
      rw [hdu.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
      have hv_eq : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
                       v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> simp
      have hval : ((wu (F0 m z, F1 m z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          wv (F0 m z, F1 m z) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((fderiv ℝ (F0 m) z).prod (fderiv ℝ (F1 m) z))) v =
          (wu (F0 m z, F1 m z) * p00 m z + wv (F0 m z, F1 m z) * p10 m z) * v 0 +
          (wu (F0 m z, F1 m z) * p01 m z + wv (F0 m z, F1 m z) * p11 m z) * v 1 := by
        conv_lhs => rw [hv_eq]
        simp only [map_add, map_smul, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.prod_apply, smul_eq_mul,
          p00, p01, p10, p11, OMA.S_mo_510944.partialDeriv]
        ring
      rw [hval, Real.norm_eq_abs]
      have hcs : ((wu (F0 m z, F1 m z) * p00 m z + wv (F0 m z, F1 m z) * p10 m z) * v 0 +
                  (wu (F0 m z, F1 m z) * p01 m z + wv (F0 m z, F1 m z) * p11 m z) * v 1) ^ 2 ≤
          ((wu (F0 m z, F1 m z) ^ 2 + wv (F0 m z, F1 m z) ^ 2) *
           (p00 m z ^ 2 + p01 m z ^ 2 + p10 m z ^ 2 + p11 m z ^ 2)) * ‖v‖ ^ 2 := by
        rw [norm_sq_E2]
        set A := wu (F0 m z, F1 m z) * p00 m z + wv (F0 m z, F1 m z) * p10 m z
        set B := wu (F0 m z, F1 m z) * p01 m z + wv (F0 m z, F1 m z) * p11 m z
        have h1 := cs2_sq A B (v 0) (v 1)
        have h2 := cs2_sq (wu (F0 m z, F1 m z)) (wv (F0 m z, F1 m z)) (p00 m z) (p10 m z)
        have h3 := cs2_sq (wu (F0 m z, F1 m z)) (wv (F0 m z, F1 m z)) (p01 m z) (p11 m z)
        have h23 : A ^ 2 + B ^ 2 ≤ (wu (F0 m z, F1 m z) ^ 2 + wv (F0 m z, F1 m z) ^ 2) *
            (p00 m z ^ 2 + p01 m z ^ 2 + p10 m z ^ 2 + p11 m z ^ 2) := by linarith
        exact le_trans h1 (mul_le_mul_of_nonneg_right h23 (by positivity))
      have hwu_b := hwu_bd (F0 m z, F1 m z) (le_of_lt hv)
      have hwv_b := hwv_bd (F0 m z, F1 m z) (le_of_lt hv)
      have h17 := one_add_sq_le_seventeen_Um_Vm m (psi1 z) (psi2 z) (le_of_lt (psi2_pos_of_mem_ball hz))
      have hpsi_ge : 2 / cayleyDen z ≤ 1 + psi1 z ^ 2 + psi2 z ^ 2 := by
        rw [one_add_psi_sq hne]
        exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (z 0), sq_nonneg (z 1)])
          (le_of_lt (cayleyDen_pos_of_ne_e0 hne))
      have hinv_le : 1 / (1 + F0 m z ^ 2 + F1 m z ^ 2) ≤ (17 / 2 : ℝ) * cayleyDen z := by
        have hFpos : 0 < 1 + F0 m z ^ 2 + F1 m z ^ 2 := by positivity
        have hdpos : 0 < cayleyDen z := cayleyDen_pos_of_ne_e0 hne
        have hcomb : 2 / cayleyDen z ≤ 17 * (1 + F0 m z ^ 2 + F1 m z ^ 2) := le_trans hpsi_ge h17
        have hcomb2 := (div_le_iff₀ hdpos).mp hcomb
        rw [div_le_iff₀ hFpos]
        linarith
      have hwu_le : |wu (F0 m z, F1 m z)| ≤ Cw * ((17 / 2 : ℝ) * cayleyDen z) := by
        calc |wu (F0 m z, F1 m z)|
            ≤ Cw / (1 + F0 m z ^ 2 + F1 m z ^ 2) := hwu_b
          _ = Cw * (1 / (1 + F0 m z ^ 2 + F1 m z ^ 2)) := by ring
          _ ≤ Cw * ((17 / 2 : ℝ) * cayleyDen z) :=
              mul_le_mul_of_nonneg_left hinv_le (le_of_lt hCw_pos)
      have hwv_le : |wv (F0 m z, F1 m z)| ≤ Cw * ((17 / 2 : ℝ) * cayleyDen z) := by
        calc |wv (F0 m z, F1 m z)|
            ≤ Cw / (1 + F0 m z ^ 2 + F1 m z ^ 2) := hwv_b
          _ = Cw * (1 / (1 + F0 m z ^ 2 + F1 m z ^ 2)) := by ring
          _ ≤ Cw * ((17 / 2 : ℝ) * cayleyDen z) :=
              mul_le_mul_of_nonneg_left hinv_le (le_of_lt hCw_pos)
      have hw_sq : wu (F0 m z, F1 m z) ^ 2 + wv (F0 m z, F1 m z) ^ 2 ≤
          2 * (Cw * ((17 / 2 : ℝ) * cayleyDen z)) ^ 2 := by
        have h1 : wu (F0 m z, F1 m z) ^ 2 ≤ (Cw * ((17 / 2 : ℝ) * cayleyDen z)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hwu_le 2
        have h2 : wv (F0 m z, F1 m z) ^ 2 ≤ (Cw * ((17 / 2 : ℝ) * cayleyDen z)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hwv_le 2
        linarith
      have hDF_sq := (JF_pos_and_distortion m hz).2.2
      have hdne : cayleyDen z ≠ 0 := ne_of_gt (cayleyDen_pos_of_ne_e0 hne)
      have hprod : (wu (F0 m z, F1 m z) ^ 2 + wv (F0 m z, F1 m z) ^ 2) *
          (p00 m z ^ 2 + p01 m z ^ 2 + p10 m z ^ 2 + p11 m z ^ 2) ≤
          (68 * Cw * (3 / 2 : ℝ) ^ m) ^ 2 := by
        calc (wu (F0 m z, F1 m z) ^ 2 + wv (F0 m z, F1 m z) ^ 2) *
              (p00 m z ^ 2 + p01 m z ^ 2 + p10 m z ^ 2 + p11 m z ^ 2)
            ≤ (2 * (Cw * ((17 / 2 : ℝ) * cayleyDen z)) ^ 2) *
              (16 * ((3 / 2 : ℝ) ^ m) ^ 2 / cayleyDen z ^ 2) :=
              mul_le_mul hw_sq hDF_sq (by positivity) (by positivity)
          _ = 2312 * Cw ^ 2 * ((3 / 2 : ℝ) ^ m) ^ 2 := by field_simp [hdne]; ring
          _ ≤ (68 * Cw * (3 / 2 : ℝ) ^ m) ^ 2 := by
              have hsq : (68 * Cw * (3 / 2 : ℝ) ^ m) ^ 2 = 4624 * Cw ^ 2 * ((3 / 2 : ℝ) ^ m) ^ 2 := by ring
              rw [hsq]
              have hnn : 0 ≤ Cw ^ 2 * ((3 / 2 : ℝ) ^ m) ^ 2 := by positivity
              linarith
      have hfinal : ((wu (F0 m z, F1 m z) * p00 m z + wv (F0 m z, F1 m z) * p10 m z) * v 0 +
                     (wu (F0 m z, F1 m z) * p01 m z + wv (F0 m z, F1 m z) * p11 m z) * v 1) ^ 2 ≤
          (68 * Cw * (3 / 2 : ℝ) ^ m * ‖v‖) ^ 2 := by
        have h1 := le_trans hcs (mul_le_mul_of_nonneg_right hprod (sq_nonneg ‖v‖))
        have h2 : (68 * Cw * (3 / 2 : ℝ) ^ m) ^ 2 * ‖v‖ ^ 2 = (68 * Cw * (3 / 2 : ℝ) ^ m * ‖v‖) ^ 2 := by ring
        linarith
      have habs2 : |((wu (F0 m z, F1 m z) * p00 m z + wv (F0 m z, F1 m z) * p10 m z) * v 0 +
                     (wu (F0 m z, F1 m z) * p01 m z + wv (F0 m z, F1 m z) * p11 m z) * v 1)| ^ 2 ≤
          (68 * Cw * (3 / 2 : ℝ) ^ m * ‖v‖) ^ 2 := by rwa [sq_abs]
      exact le_of_sq_le_sq habs2 (by positivity)
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hmeas : AEStronglyMeasurable (fun z => ‖fderiv ℝ u z‖ ^ 2)
      (volume.restrict (Metric.ball (0 : E2) 1)) :=
    hfd_cont.aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have hdom : IntegrableOn (fun _ : E2 => (68 * Cw * (3 / 2 : ℝ) ^ m) ^ 2)
      (Metric.ball (0 : E2) 1) volume :=
    integrableOn_const (by exact measure_ball_lt_top.ne)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hMgrad z hz

/-! ### Construction of `u_m` for arbitrary `m` and final disproof -/

private lemma exists_counterexample_for_m (m : ℕ) :
    ∃ u : E2 → ℝ,
      OMA.S_mo_510944.IsH1Subsolution (Am m) u ∧
      (∀ z ∈ Metric.ball (0 : E2) 1, u z ≤ 1) ∧
      ENNReal.ofReal (1 / 2 : ℝ) ≤
        Measure.hausdorffMeasure (1 : ℝ) {z ∈ Metric.sphere (0 : E2) 1 | u z ≤ 0} ∧
      1 - (48 / Real.pi) * ((127 / 128 : ℝ) ^ (2 * m)) ≤ u 0 := by
  classical
  set ε : ℝ := 2 * (127 / 128 : ℝ) ^ m
  have hε : 0 < ε := by positivity
  -- Uniform continuity of fm m on [0, 1] gives grid size N ≥ 1
  have huc : UniformContinuousOn (fm m) (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (fm_contDiff m).continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc (ε ^ 2) (by positivity) with ⟨δu, hδu_pos, hδu⟩
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (1 : ℝ) (2 / δu))
  have hN_pos : 0 < N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast (show (0 : ℝ) < (N : ℝ) by linarith)
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hstep_lt : 1 / (N : ℝ) < δu := by
    have h1 : 2 / δu < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    rw [div_lt_iff₀ hN_real]
    have : 2 < (N : ℝ) * δu := (div_lt_iff₀ hδu_pos).mp h1
    linarith
  -- Define S_good ⊆ Finset.range N
  set Sgood : Finset ℕ := (Finset.range N).filter (fun j =>
    ∃ t ∈ Set.Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N), fm m t ≤ ε ^ 2)
  -- Markov bound: Sgood.card / N ≥ 1 / 2
  have hcard : (1 / 2 : ℝ) ≤ (Sgood.card : ℝ) / (N : ℝ) := by
    have hsplit : ∫ t in (0 : ℝ)..(1 : ℝ), Real.sqrt (fm m t) =
        ∑ j ∈ Finset.range N,
          ∫ t in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), Real.sqrt (fm m t) := by
      have hind : ∀ k : ℕ,
          ∫ t in (0 : ℝ)..((k : ℝ) / N), Real.sqrt (fm m t) =
          ∑ j ∈ Finset.range k,
            ∫ t in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), Real.sqrt (fm m t) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ← ih]
          have hcont := Real.continuous_sqrt.comp (fm_contDiff m).continuous
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (μ := volume) 0 ((k : ℝ) / N))
            (hcont.intervalIntegrable (μ := volume) ((k : ℝ) / N) (((k : ℝ) + 1) / N))
          simpa [Nat.cast_succ] using hadd.symm
      have hN := hind N
      rwa [div_self (ne_of_gt hN_real)] at hN
    have hbad : ∀ j ∈ (Finset.range N) \ Sgood,
        ε / (N : ℝ) ≤ ∫ t in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), Real.sqrt (fm m t) := by
      intro j hj
      rw [Finset.mem_sdiff] at hj
      have hnot : ∀ t ∈ Set.Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N), ε ≤ Real.sqrt (fm m t) := by
        intro t ht
        have hgt : ε ^ 2 < fm m t := by
          by_contra hle
          push Not at hle
          exact hj.2 (Finset.mem_filter.mpr ⟨hj.1, ⟨t, ht, hle⟩⟩)
        exact Real.le_sqrt_of_sq_le (le_of_lt hgt)
      calc ε / (N : ℝ)
          = ∫ _ in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), ε := by
            simp only [intervalIntegral.integral_const, smul_eq_mul]
            field_simp [ne_of_gt hN_real]; ring
        _ ≤ ∫ t in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), Real.sqrt (fm m t) :=
            intervalIntegral.integral_mono_on (by gcongr; linarith)
              intervalIntegrable_const
              ((Real.continuous_sqrt.comp (fm_contDiff m).continuous).intervalIntegrable _ _)
              hnot
    have hsum_bad :
        (((Finset.range N) \ Sgood).card : ℝ) * (ε / (N : ℝ)) ≤
          ∫ t in (0 : ℝ)..(1 : ℝ), Real.sqrt (fm m t) := by
      rw [hsplit]
      calc (((Finset.range N) \ Sgood).card : ℝ) * (ε / (N : ℝ))
          = ∑ _j ∈ (Finset.range N) \ Sgood, (ε / (N : ℝ)) := by simp
        _ ≤ ∑ j ∈ (Finset.range N) \ Sgood,
              ∫ t in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), Real.sqrt (fm m t) :=
            Finset.sum_le_sum hbad
        _ ≤ ∑ j ∈ Finset.range N,
              ∫ t in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), Real.sqrt (fm m t) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun j _ _ => intervalIntegral.integral_nonneg (by gcongr; linarith)
                (fun t _ => Real.sqrt_nonneg _))
    have htot := integral_sqrt_fm_le m
    have hε2 : (127 / 128 : ℝ) ^ m = ε / 2 := by simp only [ε]; ring
    rw [hε2] at htot
    have hscard : ((Finset.range N) \ Sgood).card = N - Sgood.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), Finset.card_range]
    have hleN : Sgood.card ≤ N := by
      calc Sgood.card ≤ (Finset.range N).card := Finset.card_filter_le _ _
        _ = N := Finset.card_range N
    rw [hscard, Nat.cast_sub hleN] at hsum_bad
    have hcomb : ((N : ℝ) - (Sgood.card : ℝ)) * (ε / (N : ℝ)) ≤ ε / 2 := le_trans hsum_bad htot
    rw [le_div_iff₀ hN_real]
    have hcomb2 : ((N : ℝ) - (Sgood.card : ℝ)) / (N : ℝ) * ε ≤ (1 / 2 : ℝ) * ε := by
      have hl : ((N : ℝ) - (Sgood.card : ℝ)) / (N : ℝ) * ε =
          ((N : ℝ) - (Sgood.card : ℝ)) * (ε / (N : ℝ)) := by ring
      have hr : (1 / 2 : ℝ) * ε = ε / 2 := by ring
      linarith
    have hcomb3 : ((N : ℝ) - (Sgood.card : ℝ)) / (N : ℝ) ≤ 1 / 2 :=
      le_of_mul_le_mul_right hcomb2 hε
    rw [div_le_iff₀ hN_real] at hcomb3
    linarith
  -- Define endpoints a_j, b_j, shift σ > 0, and bound total length
  set aj : ℕ → ℝ := fun j => hm m ((j : ℝ) / N)
  set bj : ℕ → ℝ := fun j => hm m (((j : ℝ) + 1) / N)
  set σ : ℝ := ε ^ 2 / (4 * (N : ℝ))
  have hσ : 0 < σ := by positivity
  have hab_j : ∀ j ∈ Sgood, aj j ≤ bj j ∧ bj j - aj j ≤ 2 * ε ^ 2 / (N : ℝ) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rcases hj with ⟨hjN, t0, ht0, hft0⟩
    have hj_le : ((j : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hN_real]; exact_mod_cast hjN
    refine ⟨(hm_strictMono m).monotone (by gcongr; linarith), ?_⟩
    rw [show bj j - aj j = ∫ t in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), fm m t from
      hm_sub m ((j : ℝ) / N) (((j : ℝ) + 1) / N)]
    calc ∫ t in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), fm m t
        ≤ ∫ _ in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), (2 * ε ^ 2) := by
          refine intervalIntegral.integral_mono_on (by gcongr; linarith)
            ((fm_contDiff m).continuous.intervalIntegrable _ _) intervalIntegrable_const ?_
          intro t ht
          have ht01 : t0 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) ht0.1, le_trans ht0.2 hj_le⟩
          have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) ht.1, le_trans ht.2 hj_le⟩
          have hdist : dist t t0 < δu := by
            rw [Real.dist_eq]
            have hle : |t - t0| ≤ 1 / (N : ℝ) := by
              rw [abs_le]
              have hdiff : ((j : ℝ) + 1) / N - (j : ℝ) / N = 1 / (N : ℝ) := by ring
              constructor <;> linarith [ht.1, ht.2, ht0.1, ht0.2]
            exact lt_of_le_of_lt hle hstep_lt
          have hfm := hδu t ht1 t0 ht01 hdist
          rw [Real.dist_eq] at hfm
          linarith [(abs_lt.mp hfm).2]
      _ = 2 * ε ^ 2 / (N : ℝ) := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]
          field_simp [ne_of_gt hN_real]; ring
  have hsum_len : ∑ j ∈ Sgood, (bj j - aj j + 4 * σ) ≤ 3 * ε ^ 2 := by
    calc ∑ j ∈ Sgood, (bj j - aj j + 4 * σ)
        ≤ ∑ _j ∈ Sgood, (3 * ε ^ 2 / (N : ℝ)) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have h1 := (hab_j j hj).2
          have h4σ : 4 * σ = ε ^ 2 / (N : ℝ) := by simp only [σ]; field_simp
          calc bj j - aj j + 4 * σ ≤ 2 * ε ^ 2 / (N : ℝ) + ε ^ 2 / (N : ℝ) := by linarith
            _ = 3 * ε ^ 2 / (N : ℝ) := by ring
      _ = (Sgood.card : ℝ) * (3 * ε ^ 2 / (N : ℝ)) := by simp
      _ ≤ (N : ℝ) * (3 * ε ^ 2 / (N : ℝ)) := by
          have hleN : (Sgood.card : ℝ) ≤ (N : ℝ) := by
            have : Sgood.card ≤ N := le_trans (Finset.card_filter_le _ _) (by simp)
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right hleN (by positivity)
      _ = 3 * ε ^ 2 := by field_simp [ne_of_gt hN_real]
  -- Define shifted-arctan harmonic function w and its derivatives on {v > -σ}
  set w : ℝ × ℝ → ℝ := fun p =>
    1 - (2 / Real.pi) * ∑ j ∈ Sgood, (phiAtom (bj j + 2 * σ) σ p - phiAtom (aj j - 2 * σ) σ p)
  set wu : ℝ × ℝ → ℝ := fun p =>
    -(2 / Real.pi) * ∑ j ∈ Sgood, (phiAtomU (bj j + 2 * σ) σ p - phiAtomU (aj j - 2 * σ) σ p)
  set wv : ℝ × ℝ → ℝ := fun p =>
    -(2 / Real.pi) * ∑ j ∈ Sgood, (phiAtomV (bj j + 2 * σ) σ p - phiAtomV (aj j - 2 * σ) σ p)
  set wuu : ℝ × ℝ → ℝ := fun p =>
    -(2 / Real.pi) * ∑ j ∈ Sgood, (phiAtomUU (bj j + 2 * σ) σ p - phiAtomUU (aj j - 2 * σ) σ p)
  set wuv : ℝ × ℝ → ℝ := fun p =>
    -(2 / Real.pi) * ∑ j ∈ Sgood, (phiAtomUV (bj j + 2 * σ) σ p - phiAtomUV (aj j - 2 * σ) σ p)
  set wvv : ℝ × ℝ → ℝ := fun p =>
    -(2 / Real.pi) * ∑ j ∈ Sgood, (phiAtomVV (bj j + 2 * σ) σ p - phiAtomVV (aj j - 2 * σ) σ p)
  have hw_contDiff : ContDiffOn ℝ (∞ : WithTop ℕ∞) w {p : ℝ × ℝ | -σ < p.2} := by
    refine contDiffOn_const.sub (contDiffOn_const.mul (ContDiffOn.sum (fun j _ => ?_)))
    exact (phiAtom_contDiffOn _ _).sub (phiAtom_contDiffOn _ _)
  have hw_deriv : ∀ p : ℝ × ℝ, -σ < p.2 →
      HasFDerivAt w (wu p • ContinuousLinearMap.fst ℝ ℝ ℝ + wv p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p hp
    have hsum : HasFDerivAt
        (fun q => ∑ j ∈ Sgood, (phiAtom (bj j + 2 * σ) σ q - phiAtom (aj j - 2 * σ) σ q))
        (∑ j ∈ Sgood,
          ((phiAtomU (bj j + 2 * σ) σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            phiAtomV (bj j + 2 * σ) σ p • ContinuousLinearMap.snd ℝ ℝ ℝ) -
           (phiAtomU (aj j - 2 * σ) σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            phiAtomV (aj j - 2 * σ) σ p • ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
      HasFDerivAt.fun_sum (u := Sgood) (fun j _ =>
        (phiAtom_derivs (bj j + 2 * σ) σ hp).1.sub (phiAtom_derivs (aj j - 2 * σ) σ hp).1)
    have h := (hasFDerivAt_const (1 : ℝ) p).sub (hsum.const_mul (2 / Real.pi))
    have hL : (0 : ℝ × ℝ →L[ℝ] ℝ) - (2 / Real.pi) •
        (∑ j ∈ Sgood,
          ((phiAtomU (bj j + 2 * σ) σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            phiAtomV (bj j + 2 * σ) σ p • ContinuousLinearMap.snd ℝ ℝ ℝ) -
           (phiAtomU (aj j - 2 * σ) σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            phiAtomV (aj j - 2 * σ) σ p • ContinuousLinearMap.snd ℝ ℝ ℝ))) =
        wu p • ContinuousLinearMap.fst ℝ ℝ ℝ + wv p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext (fun ⟨dx, dy⟩ => ?_)
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, wu, wv]
      rw [zero_sub, ← neg_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rwa [hL] at h
  have hwu_deriv : ∀ p : ℝ × ℝ, -σ < p.2 →
      HasFDerivAt wu (wuu p • ContinuousLinearMap.fst ℝ ℝ ℝ + wuv p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p hp
    have hsum : HasFDerivAt
        (fun q => ∑ j ∈ Sgood, (phiAtomU (bj j + 2 * σ) σ q - phiAtomU (aj j - 2 * σ) σ q))
        (∑ j ∈ Sgood,
          ((phiAtomUU (bj j + 2 * σ) σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            phiAtomUV (bj j + 2 * σ) σ p • ContinuousLinearMap.snd ℝ ℝ ℝ) -
           (phiAtomUU (aj j - 2 * σ) σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            phiAtomUV (aj j - 2 * σ) σ p • ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
      HasFDerivAt.fun_sum (u := Sgood) (fun j _ =>
        (phiAtom_derivs (bj j + 2 * σ) σ hp).2.1.sub (phiAtom_derivs (aj j - 2 * σ) σ hp).2.1)
    have h := hsum.const_mul (-(2 / Real.pi))
    have hL : (-(2 / Real.pi)) •
        (∑ j ∈ Sgood,
          ((phiAtomUU (bj j + 2 * σ) σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            phiAtomUV (bj j + 2 * σ) σ p • ContinuousLinearMap.snd ℝ ℝ ℝ) -
           (phiAtomUU (aj j - 2 * σ) σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            phiAtomUV (aj j - 2 * σ) σ p • ContinuousLinearMap.snd ℝ ℝ ℝ))) =
        wuu p • ContinuousLinearMap.fst ℝ ℝ ℝ + wuv p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext (fun ⟨dx, dy⟩ => ?_)
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, wuu, wuv]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rwa [hL] at h
  have hwv_deriv : ∀ p : ℝ × ℝ, -σ < p.2 →
      HasFDerivAt wv (wuv p • ContinuousLinearMap.fst ℝ ℝ ℝ + wvv p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p hp
    have hsum : HasFDerivAt
        (fun q => ∑ j ∈ Sgood, (phiAtomV (bj j + 2 * σ) σ q - phiAtomV (aj j - 2 * σ) σ q))
        (∑ j ∈ Sgood,
          ((phiAtomUV (bj j + 2 * σ) σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            phiAtomVV (bj j + 2 * σ) σ p • ContinuousLinearMap.snd ℝ ℝ ℝ) -
           (phiAtomUV (aj j - 2 * σ) σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            phiAtomVV (aj j - 2 * σ) σ p • ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
      HasFDerivAt.fun_sum (u := Sgood) (fun j _ =>
        (phiAtom_derivs (bj j + 2 * σ) σ hp).2.2.1.sub (phiAtom_derivs (aj j - 2 * σ) σ hp).2.2.1)
    have h := hsum.const_mul (-(2 / Real.pi))
    have hL : (-(2 / Real.pi)) •
        (∑ j ∈ Sgood,
          ((phiAtomUV (bj j + 2 * σ) σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            phiAtomVV (bj j + 2 * σ) σ p • ContinuousLinearMap.snd ℝ ℝ ℝ) -
           (phiAtomUV (aj j - 2 * σ) σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            phiAtomVV (aj j - 2 * σ) σ p • ContinuousLinearMap.snd ℝ ℝ ℝ))) =
        wuv p • ContinuousLinearMap.fst ℝ ℝ ℝ + wvv p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext (fun ⟨dx, dy⟩ => ?_)
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, wuv, wvv]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rwa [hL] at h
  have hharm : ∀ p : ℝ × ℝ, -σ < p.2 → wuu p + wvv p = 0 := by
    intro p hp
    simp only [wuu, wvv, ← mul_add, ← Finset.sum_add_distrib]
    have hz : ∀ j ∈ Sgood,
        (phiAtomUU (bj j + 2 * σ) σ p - phiAtomUU (aj j - 2 * σ) σ p) +
        (phiAtomVV (bj j + 2 * σ) σ p - phiAtomVV (aj j - 2 * σ) σ p) = 0 := by
      intro j _
      have h1 := (phiAtom_derivs (bj j + 2 * σ) σ hp).2.2.2
      have h2 := (phiAtom_derivs (aj j - 2 * σ) σ hp).2.2.2
      linarith
    rw [Finset.sum_eq_zero hz, mul_zero]
  -- Aggregate decay constant Cw for w, wu, wv on {p.2 ≥ 0}
  have hCw_ex : ∃ Cw : ℝ, 0 < Cw ∧ ∀ p : ℝ × ℝ, 0 ≤ p.2 →
      w p ≤ 1 ∧
      |w p - 1| ≤ Cw / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) ∧
      |wu p| ≤ Cw / (1 + p.1 ^ 2 + p.2 ^ 2) ∧
      |wv p| ≤ Cw / (1 + p.1 ^ 2 + p.2 ^ 2) := by
    have hpair : ∀ j ∈ Sgood, ∃ Cj : ℝ, 0 < Cj ∧ ∀ p : ℝ × ℝ, 0 ≤ p.2 →
        0 ≤ phiAtom (bj j + 2 * σ) σ p - phiAtom (aj j - 2 * σ) σ p ∧
        phiAtom (bj j + 2 * σ) σ p - phiAtom (aj j - 2 * σ) σ p ≤
          Cj / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) ∧
        |phiAtomU (bj j + 2 * σ) σ p - phiAtomU (aj j - 2 * σ) σ p| ≤
          Cj / (1 + p.1 ^ 2 + p.2 ^ 2) ∧
        |phiAtomV (bj j + 2 * σ) σ p - phiAtomV (aj j - 2 * σ) σ p| ≤
          Cj / (1 + p.1 ^ 2 + p.2 ^ 2) := by
      intro j hj
      exact pair_decay_bounds (by linarith [(hab_j j hj).1]) hσ
    choose Cj hCj_pos hCj using hpair
    set Cw : ℝ := (2 / Real.pi) * (∑ j ∈ Sgood.attach, Cj j.1 j.2) + 1
    have hsumC_nn : 0 ≤ ∑ j ∈ Sgood.attach, Cj j.1 j.2 :=
      Finset.sum_nonneg (fun j _ => le_of_lt (hCj_pos j.1 j.2))
    have hCw_pos_local : 0 < Cw := by
      simp only [Cw]
      have h2pi : 0 ≤ 2 / Real.pi := by positivity
      linarith [mul_nonneg h2pi hsumC_nn]
    refine ⟨Cw, hCw_pos_local, fun p hp => ?_⟩
    have hsum_nonneg : 0 ≤ ∑ j ∈ Sgood,
        (phiAtom (bj j + 2 * σ) σ p - phiAtom (aj j - 2 * σ) σ p) :=
      Finset.sum_nonneg (fun j hj => (hCj j hj p hp).1)
    have hsum_le_Cw : (2 / Real.pi) * (∑ j ∈ Sgood.attach, Cj j.1 j.2) ≤ Cw := by
      simp only [Cw]; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [w]
      have h2pi : 0 ≤ 2 / Real.pi := by positivity
      linarith [mul_nonneg h2pi hsum_nonneg]
    · have hw1 : w p - 1 = -(2 / Real.pi) * ∑ j ∈ Sgood,
          (phiAtom (bj j + 2 * σ) σ p - phiAtom (aj j - 2 * σ) σ p) := by simp only [w]; ring
      rw [hw1, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 / Real.pi),
          abs_of_nonneg hsum_nonneg]
      calc (2 / Real.pi) * ∑ j ∈ Sgood, (phiAtom (bj j + 2 * σ) σ p - phiAtom (aj j - 2 * σ) σ p)
          = (2 / Real.pi) * ∑ j ∈ Sgood.attach,
              (phiAtom (bj j.1 + 2 * σ) σ p - phiAtom (aj j.1 - 2 * σ) σ p) := by
            rw [Finset.sum_attach Sgood (fun j => phiAtom (bj j + 2 * σ) σ p - phiAtom (aj j - 2 * σ) σ p)]
        _ ≤ (2 / Real.pi) * ∑ j ∈ Sgood.attach, (Cj j.1 j.2 / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => (hCj j.1 j.2 p hp).2.1)) (by positivity)
        _ = ((2 / Real.pi) * ∑ j ∈ Sgood.attach, Cj j.1 j.2) / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) := by
            rw [← Finset.sum_div]; ring
        _ ≤ Cw / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) :=
            div_le_div_of_nonneg_right hsum_le_Cw (Real.sqrt_nonneg _)
    · simp only [wu]
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
      calc (2 / Real.pi) * |∑ j ∈ Sgood, (phiAtomU (bj j + 2 * σ) σ p - phiAtomU (aj j - 2 * σ) σ p)|
          ≤ (2 / Real.pi) * ∑ j ∈ Sgood, |phiAtomU (bj j + 2 * σ) σ p - phiAtomU (aj j - 2 * σ) σ p| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = (2 / Real.pi) * ∑ j ∈ Sgood.attach,
              |phiAtomU (bj j.1 + 2 * σ) σ p - phiAtomU (aj j.1 - 2 * σ) σ p| := by
            rw [Finset.sum_attach Sgood (fun j => |phiAtomU (bj j + 2 * σ) σ p - phiAtomU (aj j - 2 * σ) σ p|)]
        _ ≤ (2 / Real.pi) * ∑ j ∈ Sgood.attach, (Cj j.1 j.2 / (1 + p.1 ^ 2 + p.2 ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => (hCj j.1 j.2 p hp).2.2.1)) (by positivity)
        _ = ((2 / Real.pi) * ∑ j ∈ Sgood.attach, Cj j.1 j.2) / (1 + p.1 ^ 2 + p.2 ^ 2) := by
            rw [← Finset.sum_div]; ring
        _ ≤ Cw / (1 + p.1 ^ 2 + p.2 ^ 2) :=
            div_le_div_of_nonneg_right hsum_le_Cw (by positivity)
    · simp only [wv]
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
      calc (2 / Real.pi) * |∑ j ∈ Sgood, (phiAtomV (bj j + 2 * σ) σ p - phiAtomV (aj j - 2 * σ) σ p)|
          ≤ (2 / Real.pi) * ∑ j ∈ Sgood, |phiAtomV (bj j + 2 * σ) σ p - phiAtomV (aj j - 2 * σ) σ p| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = (2 / Real.pi) * ∑ j ∈ Sgood.attach,
              |phiAtomV (bj j.1 + 2 * σ) σ p - phiAtomV (aj j.1 - 2 * σ) σ p| := by
            rw [Finset.sum_attach Sgood (fun j => |phiAtomV (bj j + 2 * σ) σ p - phiAtomV (aj j - 2 * σ) σ p|)]
        _ ≤ (2 / Real.pi) * ∑ j ∈ Sgood.attach, (Cj j.1 j.2 / (1 + p.1 ^ 2 + p.2 ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => (hCj j.1 j.2 p hp).2.2.2)) (by positivity)
        _ = ((2 / Real.pi) * ∑ j ∈ Sgood.attach, Cj j.1 j.2) / (1 + p.1 ^ 2 + p.2 ^ 2) := by
            rw [← Finset.sum_div]; ring
        _ ≤ Cw / (1 + p.1 ^ 2 + p.2 ^ 2) :=
            div_le_div_of_nonneg_right hsum_le_Cw (by positivity)
  rcases hCw_ex with ⟨Cw, hCw_pos, hCw⟩
  -- Define u : E2 → ℝ
  set u : E2 → ℝ := fun z => if z = e0 then 1 else w (F0 m z, F1 m z)
  have hu_eq : ∀ z ∈ Metric.ball (0 : E2) 1, u z = w (F0 m z, F1 m z) :=
    fun z hz => if_neg (ne_e0_of_mem_ball hz)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · -- IsH1Subsolution (Am m) u
    have hu_contOn : ContinuousOn u (Metric.closedBall (0 : E2) 1) :=
      u_continuousOn_closedBall m hσ hCw_pos hw_contDiff (fun p hp => (hCw p hp).2.1)
    have hu_contDiffOn : ContDiffOn ℝ (∞ : WithTop ℕ∞) u (Metric.ball (0 : E2) 1) := by
      refine ContDiffOn.congr ?_ hu_eq
      exact hw_contDiff.comp ((F0_contDiffOn m).prodMk (F1_contDiffOn m))
        (fun z hz => by
          show -σ < F1 m z
          have hv : 0 < F1 m z := Vm_pos (psi2_pos_of_mem_ball hz)
          linarith)
    refine ⟨hu_contOn, hu_contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top), ?_, ?_, ?_⟩
    · -- IntegrableOn (u^2) (ball 0 1)
      exact (hu_contOn.pow 2).integrableOn_compact (isCompact_closedBall (0 : E2) 1) |>.mono_set
        Metric.ball_subset_closedBall
    · -- IntegrableOn (‖fderiv u‖^2) (ball 0 1)
      exact u_grad_integrableOn m hσ hCw_pos hu_eq hu_contDiffOn hw_deriv
        (fun p hp => (hCw p hp).2.2.1) (fun p hp => (hCw p hp).2.2.2)
    · -- div(A_m ∇u) = 0 ≥ 0 on B₁
      intro z hz
      have hzero := pullback_div_eq_zero m hσ hw_deriv hwu_deriv hwv_deriv hharm hu_eq hz
      linarith
  · -- ∀ z ∈ ball 0 1, u z ≤ 1
    intro z hz
    rw [hu_eq z hz]
    exact (hCw (F0 m z, F1 m z) (le_of_lt (Vm_pos (psi2_pos_of_mem_ball hz)))).1
  · -- μH[1] {z ∈ sphere 0 1 | u z ≤ 0} ≥ ENNReal.ofReal (1/2)
    set E : Set ℝ := ⋃ j ∈ Sgood, Set.Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)
    have hE_sub : E ⊆ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      simp only [E, Set.mem_iUnion, Set.mem_Ico] at ht
      rcases ht with ⟨j, hj, hlo, hhi⟩
      have hjN : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have h1 : ((j : ℝ) + 1) / N ≤ 1 := by
        rw [div_le_one hN_real]; exact_mod_cast hjN
      exact ⟨le_trans (by positivity) hlo, le_trans (le_of_lt hhi) h1⟩
    have hgamma_sub : gammaS1 '' E ⊆ {z ∈ Metric.sphere (0 : E2) 1 | u z ≤ 0} := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨gammaS1_mem_sphere t, ?_⟩
      simp only [E, Set.mem_iUnion, Set.mem_Ico] at ht
      rcases ht with ⟨j0, hj0, hlo, hhi⟩
      have hne : gammaS1 t ≠ e0 := gammaS1_ne_e0 t
      have hu_val : u (gammaS1 t) = w (hm m t, 0) := by
        simp only [u, if_neg hne, F0, F1, psi_gammaS1, Um, Vm, if_true]
      rw [hu_val]
      -- At (hm m t, 0), the j0 term in the sum is ≥ π / 2 and all other terms are ≥ 0!
      have ht_mem : aj j0 ≤ hm m t ∧ hm m t ≤ bj j0 :=
        ⟨(hm_strictMono m).monotone hlo, (hm_strictMono m).monotone (le_of_lt hhi)⟩
      have hj0_ge : Real.pi / 2 ≤
          phiAtom (bj j0 + 2 * σ) σ (hm m t, 0) - phiAtom (aj j0 - 2 * σ) σ (hm m t, 0) := by
        unfold phiAtom
        simp only [zero_add]
        have h1 : (1 : ℝ) ≤ (bj j0 + 2 * σ - hm m t) / σ := by
          rw [one_le_div hσ]; linarith [ht_mem.2]
        have h2 : (aj j0 - 2 * σ - hm m t) / σ ≤ -1 := by
          rw [div_le_iff₀ hσ]; linarith [ht_mem.1]
        have ha1 : Real.pi / 4 ≤ Real.arctan ((bj j0 + 2 * σ - hm m t) / σ) := by
          rw [← Real.arctan_one]; exact Real.arctan_mono h1
        have ha2 : Real.arctan ((aj j0 - 2 * σ - hm m t) / σ) ≤ -(Real.pi / 4) := by
          have : Real.arctan (-1) = -(Real.pi / 4) := by rw [Real.arctan_neg, Real.arctan_one]
          rw [← this]; exact Real.arctan_mono h2
        linarith
      have hsum_ge : Real.pi / 2 ≤
          ∑ j ∈ Sgood, (phiAtom (bj j + 2 * σ) σ (hm m t, 0) - phiAtom (aj j - 2 * σ) σ (hm m t, 0)) := by
        have hsingle : phiAtom (bj j0 + 2 * σ) σ (hm m t, 0) - phiAtom (aj j0 - 2 * σ) σ (hm m t, 0) ≤
            ∑ j ∈ Sgood, (phiAtom (bj j + 2 * σ) σ (hm m t, 0) - phiAtom (aj j - 2 * σ) σ (hm m t, 0)) := by
          refine Finset.single_le_sum
            (f := fun j => phiAtom (bj j + 2 * σ) σ (hm m t, 0) - phiAtom (aj j - 2 * σ) σ (hm m t, 0))
            (fun j hj => ?_) hj0
          unfold phiAtom
          have hle : (aj j - 2 * σ - hm m t) / (0 + σ) ≤ (bj j + 2 * σ - hm m t) / (0 + σ) :=
            div_le_div_of_nonneg_right (by linarith [(hab_j j hj).1]) (by linarith)
          linarith [Real.arctan_mono hle]
        exact le_trans hj0_ge hsingle
      simp only [w]
      have hmul : (1 : ℝ) ≤ (2 / Real.pi) *
          ∑ j ∈ Sgood, (phiAtom (bj j + 2 * σ) σ (hm m t, 0) - phiAtom (aj j - 2 * σ) σ (hm m t, 0)) := by
        have h1 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
        rw [← h1]
        exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      linarith
    have hvol_E : ENNReal.ofReal (1 / 2 : ℝ) ≤ volume E := by
      have hdisj : (Sgood : Set ℕ).PairwiseDisjoint
          (fun j => Set.Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)) := by
        intro j1 _ j2 _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro t ht1 ht2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hstep : ((j1 : ℝ) + 1) / N ≤ (j2 : ℝ) / N := by
            gcongr; exact_mod_cast hlt
          linarith [ht1.2, ht2.1]
        · have hstep : ((j2 : ℝ) + 1) / N ≤ (j1 : ℝ) / N := by
            gcongr; exact_mod_cast hgt
          linarith [ht2.2, ht1.1]
      have hmeas_Ico : ∀ j ∈ Sgood, MeasurableSet (Set.Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)) :=
        fun _ _ => measurableSet_Ico
      have hvol_eq : volume E = ∑ j ∈ Sgood, volume (Set.Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)) :=
        measure_biUnion_finset hdisj hmeas_Ico
      rw [hvol_eq]
      have hterm : ∀ j ∈ Sgood, volume (Set.Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)) =
          ENNReal.ofReal (1 / (N : ℝ)) := by
        intro j _
        rw [Real.volume_Ico]
        congr 1; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hmul : (Sgood.card : ℝ) * (1 / (N : ℝ)) = (Sgood.card : ℝ) / (N : ℝ) := by ring
      rw [hmul]
      exact ENNReal.ofReal_le_ofReal hcard
    exact le_trans hvol_E (le_trans (hausdorffMeasure_gammaS1_ge hE_sub) (measure_mono hgamma_sub))
  · -- Lower bound on u 0 = w (0, 1/2)
    have h0_mem : (0 : E2) ∈ Metric.ball (0 : E2) 1 := Metric.mem_ball_self (by norm_num)
    have hu0 : u 0 = w (0, 1 / 2) := by
      rw [hu_eq 0 h0_mem]
      simp only [F0, F1, psi_zero, Um_at_01, Vm_at_01]
    rw [hu0]
    simp only [w]
    -- Each arctan difference is bounded by 2 * (bj - aj + 4σ) since arctan is 1-Lipschitz!
    have hterm_le : ∀ j ∈ Sgood,
        phiAtom (bj j + 2 * σ) σ (0, 1 / 2) - phiAtom (aj j - 2 * σ) σ (0, 1 / 2) ≤
          2 * (bj j - aj j + 4 * σ) := by
      intro j hj
      unfold phiAtom
      simp only [sub_zero]
      set X := (bj j + 2 * σ) / (1 / 2 + σ)
      set Y := (aj j - 2 * σ) / (1 / 2 + σ)
      have hXY : Y ≤ X := div_le_div_of_nonneg_right (by linarith [(hab_j j hj).1]) (by linarith)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Set.univ) (f := Real.arctan) (f' := fun x => 1 / (1 + x ^ 2)) (C := 1)
        (fun x _ => (Real.hasDerivAt_arctan x).hasDerivWithinAt)
        (fun x _ => by
          rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
          exact div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) (by positivity))
        convex_univ (Set.mem_univ Y) (Set.mem_univ X)
      simp only [Real.norm_eq_abs, one_mul] at hmvt
      have hdiff_le : Real.arctan X - Real.arctan Y ≤ X - Y := by
        have h1 := le_abs_self (Real.arctan X - Real.arctan Y)
        have h2 : |X - Y| = X - Y := abs_of_nonneg (by linarith)
        linarith
      have hXY_le : X - Y ≤ 2 * (bj j - aj j + 4 * σ) := by
        simp only [X, Y]
        rw [← sub_div]
        have hnum : (bj j + 2 * σ) - (aj j - 2 * σ) = bj j - aj j + 4 * σ := by ring
        rw [hnum, div_le_iff₀ (by linarith : 0 < 1 / 2 + σ)]
        have hnn : 0 ≤ bj j - aj j + 4 * σ := by linarith [(hab_j j hj).1]
        nlinarith
      exact le_trans hdiff_le hXY_le
    have hsum_le :
        ∑ j ∈ Sgood, (phiAtom (bj j + 2 * σ) σ (0, 1 / 2) - phiAtom (aj j - 2 * σ) σ (0, 1 / 2)) ≤
          6 * ε ^ 2 := by
      calc ∑ j ∈ Sgood, (phiAtom (bj j + 2 * σ) σ (0, 1 / 2) - phiAtom (aj j - 2 * σ) σ (0, 1 / 2))
          ≤ ∑ j ∈ Sgood, (2 * (bj j - aj j + 4 * σ)) := Finset.sum_le_sum hterm_le
        _ = 2 * ∑ j ∈ Sgood, (bj j - aj j + 4 * σ) := by rw [Finset.mul_sum]
        _ ≤ 2 * (3 * ε ^ 2) := by linarith [hsum_len]
        _ = 6 * ε ^ 2 := by ring
    have hmul_le : (2 / Real.pi) *
        ∑ j ∈ Sgood, (phiAtom (bj j + 2 * σ) σ (0, 1 / 2) - phiAtom (aj j - 2 * σ) σ (0, 1 / 2)) ≤
        (48 / Real.pi) * ((127 / 128 : ℝ) ^ (2 * m)) := by
      have h1 : (2 / Real.pi) * (6 * ε ^ 2) = (48 / Real.pi) * ((127 / 128 : ℝ) ^ (2 * m)) := by
        simp only [ε]
        rw [mul_comm 2 m, pow_mul]
        ring
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    linarith

theorem not_main : ¬ (type_of% @OMA.S_mo_510944.main) := by
  intro hmain
  have hlam_pos : 0 < 1 / K0 := div_pos zero_lt_one K0_pos
  have hlam_le : 1 / K0 ≤ K0 := by
    rw [div_le_iff₀ K0_pos]
    nlinarith [K0_gt_one]
  rcases hmain 2 le_rfl (1 / K0) K0 (1 / 2) hlam_pos hlam_le (by norm_num)
    sphere_hausdorff_gt_half with ⟨c, hc_pos, hc⟩
  -- Choose m so that (48 / π) * (127 / 128) ^ (2 * m) < c
  have hlim : Tendsto (fun m : ℕ => (48 / Real.pi) * ((127 / 128 : ℝ) ^ (2 * m))) atTop (𝓝 0) := by
    have hpow : (fun m : ℕ => (48 / Real.pi) * ((127 / 128 : ℝ) ^ (2 * m))) =
        fun m => (48 / Real.pi) * ((127 / 128 : ℝ) ^ 2) ^ m := by
      ext m; rw [pow_mul]
    rw [hpow]
    have h0 : Tendsto (fun m : ℕ => ((127 / 128 : ℝ) ^ 2) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h0.const_mul (48 / Real.pi)
  rcases (hlim.eventually (gt_mem_nhds hc_pos)).exists with ⟨m, hm_lt⟩
  rcases exists_counterexample_for_m m with ⟨u, hu_sub, hu_le1, hu_haus, hu0⟩
  have hdim : ((2 - 1 : ℕ) : ℝ) = (1 : ℝ) := by norm_num
  have hbound := hc (Am m) u (Am_isUniformlyElliptic m) hu_sub hu_le1
    (by rw [hdim]; exact hu_haus) 0 (Metric.mem_ball_self (by norm_num))
  linarith

end OMA.P_mo_510944

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510944.main) :=
  OMA.P_mo_510944.not_main
