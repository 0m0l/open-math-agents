import OMAStatements.S_mo_374867
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Nat.Choose.Sum

open MeasureTheory Filter Set Topology OMA.S_mo_374867

namespace OMA.P_mo_374867

-- Section 1: Sobolev weights and summability

lemma one_le_one_add_sum_sq (n : ℕ) (k : Fin n → ℤ) :
    (1 : ℝ) ≤ 1 + ∑ j : Fin n, (k j : ℝ) ^ 2 := by
  linarith [Finset.sum_nonneg (s := Finset.univ) (fun (j : Fin n) _ => sq_nonneg (k j : ℝ))]

lemma one_le_hsWeight (n s : ℕ) (k : Fin n → ℤ) : 1 ≤ hsWeight n s k := by
  unfold hsWeight
  exact one_le_pow₀ (one_le_one_add_sum_sq n k)

lemma hsWeight_pos (n s : ℕ) (k : Fin n → ℤ) : 0 < hsWeight n s k :=
  lt_of_lt_of_le zero_lt_one (one_le_hsWeight n s k)

lemma hsWeight_add (n s t : ℕ) (k : Fin n → ℤ) :
    hsWeight n (s + t) k = hsWeight n s k * hsWeight n t k := by
  unfold hsWeight
  rw [pow_add]

lemma hsWeight_mono {n s t : ℕ} (h : s ≤ t) (k : Fin n → ℤ) :
    hsWeight n s k ≤ hsWeight n t k := by
  unfold hsWeight
  exact pow_le_pow_right₀ (one_le_one_add_sum_sq n k) h

lemma summable_one_add_sq_rpow_inv {p : ℝ} (hp : 1 / 2 < p) :
    Summable (fun m : ℤ => ((1 + (m : ℝ) ^ 2) ^ p)⁻¹) := by
  have hp0 : 0 ≤ p := by linarith
  have h2p : 1 < 2 * p := by linarith
  have hsum : Summable (fun m : ℤ => |(m : ℝ)| ^ (-(2 * p))) :=
    Real.summable_abs_int_rpow h2p
  have hsum_ind : Summable (fun m : ℤ => if m = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun m hm => by
      simp [show m ≠ 0 from fun h => hm (Finset.mem_singleton.mpr h)])
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) (hsum.add hsum_ind)
  · positivity
  · by_cases hm : m = 0
    · subst hm
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.one_rpow, inv_one, ↓reduceIte]
      have hnn : 0 ≤ |(0 : ℝ)| ^ (-(2 * p)) := by positivity
      linarith
    · simp only [hm, ↓reduceIte, add_zero]
      have hm_pos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
      have h1 : |(m : ℝ)| ^ (2 * p) ≤ (1 + (m : ℝ) ^ 2) ^ p := by
        calc
          |(m : ℝ)| ^ (2 * p) = (|(m : ℝ)| ^ (2 : ℝ)) ^ p := by
            rw [← Real.rpow_mul (abs_nonneg _)]
          _ = ((m : ℝ) ^ 2) ^ p := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
          _ ≤ (1 + (m : ℝ) ^ 2) ^ p := by
            exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) hp0
      rw [Real.rpow_neg (abs_nonneg _)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos _) h1

lemma summable_prod_pi (n : ℕ) {f : ℤ → ℝ}
    (hf : Summable f) (hnn : ∀ m, 0 ≤ f m) :
    Summable (fun k : Fin n → ℤ => ∏ j : Fin n, f (k j)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    let g : (Fin n → ℤ) → ℝ := fun k => ∏ j : Fin n, f (k j)
    have hg : Summable g := ih
    have hg_nn : 0 ≤ g := fun k => Finset.prod_nonneg (fun j _ => hnn (k j))
    have hf_nn : 0 ≤ f := hnn
    have hprod : Summable (fun p : ℤ × (Fin n → ℤ) => f p.1 * g p.2) :=
      hf.mul_of_nonneg hg hf_nn hg_nn
    let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun k => (k 0, fun j => k j.succ)
        left_inv := fun ⟨a, g⟩ => Prod.ext (by simp) (funext fun j => by simp)
        right_inv := fun k => funext fun i => Fin.cases (by simp) (fun j => by simp) i }
    rw [← e.summable_iff]
    refine hprod.congr (fun p => ?_)
    dsimp [g, e]
    rw [Fin.prod_univ_succ]
    simp

lemma summable_hsWeight_inv {n : ℕ} (hn : 0 < n) :
    Summable (fun k : Fin n → ℤ => (hsWeight n (n / 2 + 1) k)⁻¹) := by
  let d : ℕ := n / 2 + 1
  let p : ℝ := (d : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2d : n < 2 * d := by dsimp [d]; omega
  have hp : 1 / 2 < p := by
    dsimp [p]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hn_pos]
    have : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast h2d
    linarith
  have hp0 : 0 ≤ p := by linarith
  have h1d := summable_one_add_sq_rpow_inv hp
  have hpi := summable_prod_pi n h1d (fun m => by positivity)
  refine Summable.of_nonneg_of_le (fun k => inv_nonneg.mpr (hsWeight_pos n _ k).le) (fun k => ?_) hpi
  set B : ℝ := 1 + ∑ j : Fin n, (k j : ℝ) ^ 2
  have hB1 : 1 ≤ B := one_le_one_add_sum_sq n k
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hle_prod : ∏ j : Fin n, (1 + (k j : ℝ) ^ 2) ≤ B ^ n := by
    calc
      ∏ j : Fin n, (1 + (k j : ℝ) ^ 2) ≤ ∏ _j : Fin n, B := by
        refine Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => ?_)
        have hmem : (k j : ℝ) ^ 2 ≤ ∑ i : Fin n, (k i : ℝ) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin n => (k i : ℝ) ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ j)
        linarith
      _ = B ^ n := by simp
  have hprod_rpow : ∏ j : Fin n, (1 + (k j : ℝ) ^ 2) ^ p ≤ hsWeight n d k := by
    rw [Real.finset_prod_rpow Finset.univ (fun j : Fin n => 1 + (k j : ℝ) ^ 2) (fun j _ => by positivity)]
    calc
      (∏ j : Fin n, (1 + (k j : ℝ) ^ 2)) ^ p ≤ (B ^ n) ^ p :=
        Real.rpow_le_rpow (Finset.prod_nonneg (fun j _ => by positivity)) hle_prod hp0
      _ = B ^ d := by
        rw [← Real.rpow_natCast B n, ← Real.rpow_mul hBpos.le]
        have hnp : (n : ℝ) * p = (d : ℝ) := by
          dsimp [p]
          exact mul_div_cancel₀ _ hn_pos.ne'
        rw [hnp, Real.rpow_natCast]
  rw [Finset.prod_inv_distrib]
  exact inv_anti₀ (Finset.prod_pos (fun j _ => Real.rpow_pos_of_pos (by positivity) _)) hprod_rpow

lemma summable_norm_mul_sqrt_hsWeight {n s : ℕ} (hn : 0 < n) {u : (Fin n → ℤ) → ℂ}
    (hu : InHs n (s + n / 2 + 1) u) :
    Summable (fun k : Fin n → ℤ => Real.sqrt (hsWeight n s k) * ‖u k‖) := by
  have hinv := summable_hsWeight_inv hn
  have hsum : Summable (fun k : Fin n → ℤ =>
      (hsWeight n (s + n / 2 + 1) k * ‖u k‖ ^ 2 + (hsWeight n (n / 2 + 1) k)⁻¹) / 2) :=
    (hu.add hinv).div_const 2
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsum
  set a : ℝ := Real.sqrt (hsWeight n (s + n / 2 + 1) k) * ‖u k‖
  set b : ℝ := (Real.sqrt (hsWeight n (n / 2 + 1) k))⁻¹
  have h_amgm : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
  have ha2 : a ^ 2 = hsWeight n (s + n / 2 + 1) k * ‖u k‖ ^ 2 := by
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (hsWeight_pos n _ k).le]
  have hb2 : b ^ 2 = (hsWeight n (n / 2 + 1) k)⁻¹ := by
    dsimp [b]
    rw [inv_pow, Real.sq_sqrt (hsWeight_pos n _ k).le]
  have hab : a * b = Real.sqrt (hsWeight n s k) * ‖u k‖ := by
    dsimp [a, b]
    have hsplit : s + n / 2 + 1 = s + (n / 2 + 1) := by omega
    rw [hsplit, hsWeight_add, Real.sqrt_mul (hsWeight_pos n s k).le]
    have hne : Real.sqrt (hsWeight n (n / 2 + 1) k) ≠ 0 :=
      (Real.sqrt_pos.mpr (hsWeight_pos n _ k)).ne'
    field_simp [hne]
  rw [← hab, ← ha2, ← hb2]
  exact h_amgm

lemma finset_sum_norm_mul_sqrt_hsWeight_le {n s : ℕ} (hn : 0 < n)
    (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ) :
    ∑ k ∈ S, Real.sqrt (hsWeight n s k) * ‖u k‖ ≤
      Real.sqrt (∑' k : Fin n → ℤ, (hsWeight n (n / 2 + 1) k)⁻¹) *
        Real.sqrt (hsNormSqFin n (s + n / 2 + 1) S u) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun k => (Real.sqrt (hsWeight n (n / 2 + 1) k))⁻¹)
    (fun k => Real.sqrt (hsWeight n (s + n / 2 + 1) k) * ‖u k‖)
  have hlhs : ∑ k ∈ S, (Real.sqrt (hsWeight n (n / 2 + 1) k))⁻¹ *
      (Real.sqrt (hsWeight n (s + n / 2 + 1) k) * ‖u k‖) =
      ∑ k ∈ S, Real.sqrt (hsWeight n s k) * ‖u k‖ := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hsplit : s + n / 2 + 1 = s + (n / 2 + 1) := by omega
    rw [hsplit, hsWeight_add n s (n / 2 + 1) k, Real.sqrt_mul (hsWeight_pos n s k).le]
    have hne : Real.sqrt (hsWeight n (n / 2 + 1) k) ≠ 0 :=
      (Real.sqrt_pos.mpr (hsWeight_pos n _ k)).ne'
    field_simp [hne]
  have hrhs1 : ∑ k ∈ S, ((Real.sqrt (hsWeight n (n / 2 + 1) k))⁻¹) ^ 2 ≤
      ∑' k : Fin n → ℤ, (hsWeight n (n / 2 + 1) k)⁻¹ := by
    have heq : ∑ k ∈ S, ((Real.sqrt (hsWeight n (n / 2 + 1) k))⁻¹) ^ 2 =
        ∑ k ∈ S, (hsWeight n (n / 2 + 1) k)⁻¹ := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [inv_pow, Real.sq_sqrt (hsWeight_pos n _ k).le]
    rw [heq]
    exact (summable_hsWeight_inv hn).sum_le_tsum S (fun k _ => inv_nonneg.mpr (hsWeight_pos n _ k).le)
  have hrhs2 : ∑ k ∈ S, (Real.sqrt (hsWeight n (s + n / 2 + 1) k) * ‖u k‖) ^ 2 =
      hsNormSqFin n (s + n / 2 + 1) S u := by
    unfold hsNormSqFin
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_pow, Real.sq_sqrt (hsWeight_pos n _ k).le]
  have hnorm_nn : 0 ≤ hsNormSqFin n (s + n / 2 + 1) S u := by
    unfold hsNormSqFin
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hsWeight_pos n _ k).le (sq_nonneg _))
  have hsq : (∑ k ∈ S, Real.sqrt (hsWeight n s k) * ‖u k‖) ^ 2 ≤
      (∑' k : Fin n → ℤ, (hsWeight n (n / 2 + 1) k)⁻¹) * hsNormSqFin n (s + n / 2 + 1) S u := by
    rw [← hlhs]
    calc
      (∑ k ∈ S, (Real.sqrt (hsWeight n (n / 2 + 1) k))⁻¹ *
          (Real.sqrt (hsWeight n (s + n / 2 + 1) k) * ‖u k‖)) ^ 2
        ≤ (∑ k ∈ S, ((Real.sqrt (hsWeight n (n / 2 + 1) k))⁻¹) ^ 2) *
          (∑ k ∈ S, (Real.sqrt (hsWeight n (s + n / 2 + 1) k) * ‖u k‖) ^ 2) := hcs
      _ ≤ (∑' k : Fin n → ℤ, (hsWeight n (n / 2 + 1) k)⁻¹) *
          hsNormSqFin n (s + n / 2 + 1) S u := by
        rw [hrhs2]
        exact mul_le_mul_of_nonneg_right hrhs1 hnorm_nn
  have htsum_nn : 0 ≤ ∑' k : Fin n → ℤ, (hsWeight n (n / 2 + 1) k)⁻¹ :=
    tsum_nonneg (fun k => inv_nonneg.mpr (hsWeight_pos n _ k).le)
  rw [← Real.sqrt_mul htsum_nn]
  exact Real.le_sqrt_of_sq_le hsq

-- Section 2: Fourier modes, derivatives, and bounds

noncomputable def expI (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

noncomputable def dotCLM (n : ℕ) (k : Fin n → ℤ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin n, (k j : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j

lemma dotCLM_apply (n : ℕ) (k : Fin n → ℤ) (x : Fin n → ℝ) :
    dotCLM n k x = ∑ j : Fin n, (k j : ℝ) * x j := by
  simp [dotCLM, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

lemma dotCLM_single (n : ℕ) (k : Fin n → ℤ) (j : Fin n) :
    dotCLM n k (Pi.single j (1 : ℝ)) = (k j : ℝ) := by
  rw [dotCLM_apply]
  simp [Pi.single_apply]

lemma fourierMode_eq_expI_dotCLM (n : ℕ) (k : Fin n → ℤ) (x : Fin n → ℝ) :
    fourierMode n k x = expI (dotCLM n k x) := by
  unfold fourierMode expI
  rw [dotCLM_apply]
  congr 1
  simp [Complex.ofReal_sum, Complex.ofReal_mul]

lemma norm_expI (t : ℝ) : ‖expI t‖ = 1 := by
  unfold expI
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma norm_fourierMode (n : ℕ) (k : Fin n → ℤ) (x : Fin n → ℝ) : ‖fourierMode n k x‖ = 1 := by
  rw [fourierMode_eq_expI_dotCLM, norm_expI]

lemma fourierMode_periodic (n : ℕ) (k : Fin n → ℤ) : IsPeriodic2Pi n (fourierMode n k) := by
  intro x m
  unfold fourierMode
  have hsum :
      Complex.I * ∑ j : Fin n, (k j : ℂ) * ((x j + 2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) =
      Complex.I * (∑ j : Fin n, (k j : ℂ) * (x j : ℂ)) +
        ((∑ j : Fin n, k j * m j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma fourierMode_mul (n : ℕ) (k l : Fin n → ℤ) (x : Fin n → ℝ) :
    fourierMode n k x * fourierMode n l x = fourierMode n (k + l) x := by
  unfold fourierMode
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add]

lemma fourierMode_neg (n : ℕ) (k : Fin n → ℤ) (x : Fin n → ℝ) :
    fourierMode n (-k) x = starRingEnd ℂ (fourierMode n k x) := by
  rw [fourierMode_eq_expI_dotCLM, fourierMode_eq_expI_dotCLM]
  unfold expI
  rw [← Complex.exp_conj]
  congr 1
  simp [dotCLM_apply, Complex.conj_I, Complex.conj_ofReal]

lemma contDiff_expI : ContDiff ℝ (⊤ : ℕ∞) expI := by
  unfold expI
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Complex.I * (t : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact ((Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ).comp h1

lemma hasDerivAt_expI (t : ℝ) : HasDerivAt expI (Complex.I * expI t) t := by
  unfold expI
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
    simpa using h1.const_mul Complex.I
  simpa [mul_comm] using h2.cexp

lemma iteratedDeriv_expI : ∀ (m : ℕ) (t : ℝ), iteratedDeriv m expI t = Complex.I ^ m * expI t
  | 0, t => by simp [iteratedDeriv_zero]
  | m + 1, t => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m expI = fun s => Complex.I ^ m * expI s :=
      funext (iteratedDeriv_expI m)
    rw [hfun]
    have hd : HasDerivAt (fun s => Complex.I ^ m * expI s) (Complex.I ^ m * (Complex.I * expI t)) t :=
      (hasDerivAt_expI t).const_mul (Complex.I ^ m)
    rw [hd.deriv, pow_succ, mul_assoc]

lemma norm_iteratedFDeriv_expI (m : ℕ) (t : ℝ) : ‖iteratedFDeriv ℝ m expI t‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_expI, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul, norm_expI]

lemma contDiff_fourierMode (n : ℕ) (k : Fin n → ℤ) : ContDiff ℝ (⊤ : ℕ∞) (fourierMode n k) := by
  have heq : fourierMode n k = expI ∘ dotCLM n k := funext (fourierMode_eq_expI_dotCLM n k)
  rw [heq]
  exact contDiff_expI.comp (dotCLM n k).contDiff

lemma iteratedFDeriv_fourierMode (n m : ℕ) (k : Fin n → ℤ) (x : Fin n → ℝ) :
    iteratedFDeriv ℝ m (fourierMode n k) x =
      (iteratedFDeriv ℝ m expI (dotCLM n k x)).compContinuousLinearMap (fun _ => dotCLM n k) := by
  have heq : fourierMode n k = expI ∘ dotCLM n k := funext (fourierMode_eq_expI_dotCLM n k)
  rw [heq]
  exact (dotCLM n k).iteratedFDeriv_comp_right contDiff_expI x (WithTop.coe_le_coe.mpr le_top)

lemma iteratedFDeriv_fourierMode_apply (n m : ℕ) (k : Fin n → ℤ) (x : Fin n → ℝ)
    (v : Fin m → Fin n → ℝ) :
    iteratedFDeriv ℝ m (fourierMode n k) x v =
      Complex.I ^ m * fourierMode n k x * ∏ i : Fin m, (dotCLM n k (v i) : ℂ) := by
  rw [iteratedFDeriv_fourierMode, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hv : (fun i : Fin m => dotCLM n k (v i)) =
      fun i : Fin m => dotCLM n k (v i) • (1 : ℝ) := by
    ext i; simp
  conv_lhs => rw [hv]
  rw [ContinuousMultilinearMap.map_smul_univ, ← iteratedDeriv_eq_iteratedFDeriv,
    iteratedDeriv_expI, ← fourierMode_eq_expI_dotCLM, Complex.real_smul]
  push_cast
  ring

lemma norm_dotCLM_le (n : ℕ) (k : Fin n → ℤ) :
    ‖dotCLM n k‖ ≤ Real.sqrt (n : ℝ) * Real.sqrt (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) := by
  have h1 : ‖dotCLM n k‖ ≤ ∑ j : Fin n, |(k j : ℝ)| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun j _ => abs_nonneg _)) ?_
    intro x
    rw [dotCLM_apply, Real.norm_eq_abs]
    calc
      |∑ j : Fin n, (k j : ℝ) * x j| ≤ ∑ j : Fin n, |(k j : ℝ) * x j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |(k j : ℝ)| * |x j| := by
        refine Finset.sum_congr rfl (fun j _ => abs_mul _ _)
      _ ≤ ∑ j : Fin n, |(k j : ℝ)| * ‖x‖ := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
      _ = (∑ j : Fin n, |(k j : ℝ)|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun j => |(k j : ℝ)|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] at hcs
  have h2 : (∑ j : Fin n, |(k j : ℝ)|) ^ 2 ≤ (n : ℝ) * (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) := by
    calc
      (∑ j : Fin n, |(k j : ℝ)|) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, (k j : ℝ) ^ 2 := hcs
      _ ≤ (n : ℝ) * (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
  rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
  exact h1.trans (Real.le_sqrt_of_sq_le h2)

lemma norm_iteratedFDeriv_fourierMode_le (n m : ℕ) (k : Fin n → ℤ) (x : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ m (fourierMode n k) x‖ ≤
      (Real.sqrt (n : ℝ)) ^ m * Real.sqrt (hsWeight n m k) := by
  rw [iteratedFDeriv_fourierMode]
  calc
    ‖(iteratedFDeriv ℝ m expI (dotCLM n k x)).compContinuousLinearMap (fun _ => dotCLM n k)‖
      ≤ ‖iteratedFDeriv ℝ m expI (dotCLM n k x)‖ * ∏ _i : Fin m, ‖dotCLM n k‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖dotCLM n k‖ ^ m := by
      rw [norm_iteratedFDeriv_expI, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (Real.sqrt (n : ℝ) * Real.sqrt (1 + ∑ j : Fin n, (k j : ℝ) ^ 2)) ^ m :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_dotCLM_le n k) m
    _ = (Real.sqrt (n : ℝ)) ^ m * Real.sqrt (hsWeight n m k) := by
      rw [mul_pow]
      congr 1
      unfold hsWeight
      rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) m), ← pow_mul, mul_comm m 2, pow_mul,
        Real.sq_sqrt (le_trans zero_le_one (one_le_one_add_sum_sq n k))]

-- Section 3: Orthogonality and Parseval on torusBox n

lemma setIntegral_Icc_exp_I_mul_int (m : ℤ) :
    ∫ t in Icc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    have hc : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    rw [integral_exp_mul_complex hc]
    have h2pi : Complex.exp (Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ))) = 1 := by
      have : Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [h2pi]

lemma setIntegral_torusBox_fourierMode (n : ℕ) (k : Fin n → ℤ) :
    ∫ x in torusBox n, fourierMode n k x =
      if k = 0 then ((2 * Real.pi : ℂ) ^ n) else 0 := by
  have hprod : ∀ x : Fin n → ℝ,
      fourierMode n k x = ∏ j : Fin n, Complex.exp (Complex.I * (k j : ℂ) * (x j : ℂ)) := by
    intro x
    unfold fourierMode
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl (fun j _ => by ring_nf)
  simp_rw [hprod]
  have hvol : (volume : Measure (Fin n → ℝ)).restrict (torusBox n) =
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Icc (0 : ℝ) (2 * Real.pi))) := by
    unfold torusBox
    change (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
      (Set.univ.pi (fun _ : Fin n => Icc (0 : ℝ) (2 * Real.pi))) = _
    exact Measure.restrict_pi_pi (μ := fun _ : Fin n => (volume : Measure ℝ))
      (fun _ : Fin n => Icc (0 : ℝ) (2 * Real.pi))
  rw [hvol, integral_fintype_prod_eq_prod
    (f := fun j (t : ℝ) => Complex.exp (Complex.I * (k j : ℂ) * (t : ℂ)))]
  simp_rw [setIntegral_Icc_exp_I_mul_int]
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    have hex : ∃ j : Fin n, k j ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hk (funext hall)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma parseval_trigPoly (n : ℕ) (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) :
    (1 / (2 * Real.pi) ^ n) * ∫ x in torusBox n, ‖trigPoly n S c x‖ ^ 2 =
      ∑ k ∈ S, ‖c k‖ ^ 2 := by
  have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ n := by positivity
  have h2pi_ne : ((2 * Real.pi : ℂ) ^ n) ≠ 0 := by
    exact_mod_cast h2pi_pos.ne'
  apply Complex.ofReal_injective
  push_cast
  have hofReal : ((∫ x in torusBox n, ‖trigPoly n S c x‖ ^ 2 : ℝ) : ℂ) =
      ∫ x in torusBox n, ((‖trigPoly n S c x‖ ^ 2 : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [hofReal]
  have hnorm : ∀ x : Fin n → ℝ,
      ((‖trigPoly n S c x‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ S, ∑ l ∈ S, (c k * starRingEnd ℂ (c l)) * fourierMode n (k - l) x := by
    intro x
    push_cast
    rw [← Complex.mul_conj', trigPoly, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [map_mul, ← fourierMode_neg, sub_eq_add_neg, ← fourierMode_mul]
    ring
  simp_rw [hnorm]
  have hint : ∀ k l : Fin n → ℤ,
      IntegrableOn (fun x => (c k * starRingEnd ℂ (c l)) * fourierMode n (k - l) x)
        (torusBox n) volume := by
    intro k l
    refine ContinuousOn.integrableOn_compact ?_ ?_
    · exact isCompact_univ_pi (fun _ => isCompact_Icc)
    · exact (continuous_const.mul (contDiff_fourierMode n (k - l)).continuous).continuousOn
  rw [integral_finset_sum S (fun k _ => integrable_finset_sum S (fun l _ => hint k l))]
  have hinner : ∀ k ∈ S,
      ∫ x in torusBox n, ∑ l ∈ S, (c k * starRingEnd ℂ (c l)) * fourierMode n (k - l) x =
      ((2 * Real.pi : ℂ) ^ n) * ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    intro k hk
    rw [integral_finset_sum S (fun l _ => hint k l)]
    simp_rw [integral_const_mul, setIntegral_torusBox_fourierMode]
    rw [Finset.sum_eq_single k]
    · simp only [sub_self, ↓reduceIte]
      push_cast
      rw [← Complex.mul_conj']
      ring
    · intro l _ hlk
      have hne : k - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hlk)
      simp [hne]
    · intro h
      exact absurd hk h
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  field_simp [h2pi_ne]
  push_cast
  rfl

-- Section 4: Multilinear norm equivalence

lemma sum_basis_sq_le {n m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Fin n → ℝ) ℂ) :
    ∑ α : Fin m → Fin n, ‖A (fun i => Pi.single (α i) (1 : ℝ))‖ ^ 2 ≤
      (n : ℝ) ^ m * ‖A‖ ^ 2 := by
  calc
    ∑ α : Fin m → Fin n, ‖A (fun i => Pi.single (α i) (1 : ℝ))‖ ^ 2
      ≤ ∑ _α : Fin m → Fin n, ‖A‖ ^ 2 := by
      refine Finset.sum_le_sum (fun α _ => ?_)
      have h1 : ‖A (fun i => Pi.single (α i) (1 : ℝ))‖ ≤ ‖A‖ := by
        calc
          ‖A (fun i => Pi.single (α i) (1 : ℝ))‖
            ≤ ‖A‖ * ∏ i : Fin m, ‖(Pi.single (α i) (1 : ℝ) : Fin n → ℝ)‖ := A.le_opNorm _
          _ ≤ ‖A‖ * ∏ _i : Fin m, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            refine Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => ?_)
            rw [Pi.norm_single, norm_one]
          _ = ‖A‖ := by simp
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (n : ℝ) ^ m * ‖A‖ ^ 2 := by
      simp [Finset.sum_const, Fintype.card_fun, Fintype.card_fin]

lemma multilinear_expand {n m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Fin n → ℝ) ℂ)
    (v : Fin m → Fin n → ℝ) :
    A v = ∑ α : Fin m → Fin n, (∏ i : Fin m, v i (α i)) • A (fun i => Pi.single (α i) (1 : ℝ)) := by
  have hv : v = fun i => ∑ j ∈ (Finset.univ : Finset (Fin n)), v i j • Pi.single j (1 : ℝ) := by
    ext i k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [ContinuousMultilinearMap.map_sum_finset]
  rw [Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  exact A.map_smul_univ (fun i => v i (α i)) (fun i => Pi.single (α i) (1 : ℝ))

lemma norm_sq_le_sum_basis_sq {n m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Fin n → ℝ) ℂ) :
    ‖A‖ ^ 2 ≤ (n : ℝ) ^ m * ∑ α : Fin m → Fin n, ‖A (fun i => Pi.single (α i) (1 : ℝ))‖ ^ 2 := by
  have h1 : ‖A‖ ≤ ∑ α : Fin m → Fin n, ‖A (fun i => Pi.single (α i) (1 : ℝ))‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound
      (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (fun v => ?_)
    rw [multilinear_expand A v]
    calc
      ‖∑ α : Fin m → Fin n, (∏ i : Fin m, v i (α i)) • A (fun i => Pi.single (α i) (1 : ℝ))‖
        ≤ ∑ α : Fin m → Fin n, ‖(∏ i : Fin m, v i (α i)) • A (fun i => Pi.single (α i) (1 : ℝ))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ α : Fin m → Fin n, (∏ i : Fin m, ‖v i‖) * ‖A (fun i => Pi.single (α i) (1 : ℝ))‖ := by
        refine Finset.sum_le_sum (fun α _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => norm_le_pi_norm (v i) (α i))
      _ = (∑ α : Fin m → Fin n, ‖A (fun i => Pi.single (α i) (1 : ℝ))‖) * ∏ i : Fin m, ‖v i‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Fin n))
    (fun _ => (1 : ℝ)) (fun α => ‖A (fun i => Pi.single (α i) (1 : ℝ))‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs

-- Section 5: Iterated derivative of trigPoly

lemma iteratedFDeriv_trigPoly (n m : ℕ) (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ)
    (x : Fin n → ℝ) :
    iteratedFDeriv ℝ m (trigPoly n S u) x =
      ∑ k ∈ S, u k • iteratedFDeriv ℝ m (fourierMode n k) x := by
  have hfun : trigPoly n S u = ∑ k ∈ S, u k • fourierMode n k := by
    ext y
    simp [trigPoly, smul_eq_mul]
  rw [hfun, iteratedFDeriv_sum_apply (f := fun k => u k • fourierMode n k)
    (fun k _ => (((contDiff_fourierMode n k).const_smul (u k)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact iteratedFDeriv_const_smul_apply
    (((contDiff_fourierMode n k).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)

lemma norm_iteratedFDeriv_trigPoly_le {n j s : ℕ} (hn : 0 < n) (hj : j ≤ s)
    (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ j (trigPoly n S u) x‖ ≤
      (Real.sqrt (n : ℝ)) ^ s * ∑ k ∈ S, Real.sqrt (hsWeight n s k) * ‖u k‖ := by
  rw [iteratedFDeriv_trigPoly]
  have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg n)]
    have : (1 : ℕ) ≤ n := hn
    exact_mod_cast this
  calc
    ‖∑ k ∈ S, u k • iteratedFDeriv ℝ j (fourierMode n k) x‖
      ≤ ∑ k ∈ S, ‖u k • iteratedFDeriv ℝ j (fourierMode n k) x‖ := norm_sum_le _ _
    _ = ∑ k ∈ S, ‖u k‖ * ‖iteratedFDeriv ℝ j (fourierMode n k) x‖ := by
      refine Finset.sum_congr rfl (fun k _ => norm_smul _ _)
    _ ≤ ∑ k ∈ S, ‖u k‖ * ((Real.sqrt (n : ℝ)) ^ j * Real.sqrt (hsWeight n j k)) := by
      refine Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_fourierMode_le n j k x) (norm_nonneg _))
    _ ≤ ∑ k ∈ S, (Real.sqrt (n : ℝ)) ^ s * (Real.sqrt (hsWeight n s k) * ‖u k‖) := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hp1 : (Real.sqrt (n : ℝ)) ^ j ≤ (Real.sqrt (n : ℝ)) ^ s := pow_le_pow_right₀ h1 hj
      have hp2 : Real.sqrt (hsWeight n j k) ≤ Real.sqrt (hsWeight n s k) :=
        Real.sqrt_le_sqrt (hsWeight_mono hj k)
      have hmul : (Real.sqrt (n : ℝ)) ^ j * Real.sqrt (hsWeight n j k) ≤
          (Real.sqrt (n : ℝ)) ^ s * Real.sqrt (hsWeight n s k) :=
        mul_le_mul hp1 hp2 (Real.sqrt_nonneg _) (by positivity)
      calc
        ‖u k‖ * ((Real.sqrt (n : ℝ)) ^ j * Real.sqrt (hsWeight n j k))
          ≤ ‖u k‖ * ((Real.sqrt (n : ℝ)) ^ s * Real.sqrt (hsWeight n s k)) :=
          mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
        _ = (Real.sqrt (n : ℝ)) ^ s * (Real.sqrt (hsWeight n s k) * ‖u k‖) := by ring
    _ = (Real.sqrt (n : ℝ)) ^ s * ∑ k ∈ S, Real.sqrt (hsWeight n s k) * ‖u k‖ :=
      (Finset.mul_sum _ _ _).symm

-- Section 6: Proof of Part 1

lemma part1 (n s : ℕ) (hn : 0 < n) (u : (Fin n → ℤ) → ℂ) (hu : InHs n (s + n / 2 + 1) u) :
    ContDiff ℝ s (fourierSeries n u) ∧
    IsPeriodic2Pi n (fourierSeries n u) ∧
    TendstoUniformly (fun S : Finset (Fin n → ℤ) => trigPoly n S u)
      (fourierSeries n u) atTop ∧
    (∀ k : Fin n → ℤ,
      (1 / (2 * Real.pi) ^ n : ℂ) *
        ∫ x in torusBox n, fourierSeries n u x * fourierMode n (-k) x = u k) := by
  have hsum_s := summable_norm_mul_sqrt_hsWeight hn hu
  have hsum_norm : Summable (fun k : Fin n → ℤ => ‖u k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_s
    have h1 : 1 ≤ Real.sqrt (hsWeight n s k) := by
      rw [Real.le_sqrt zero_le_one (hsWeight_pos n s k).le]
      simpa using one_le_hsWeight n s k
    nlinarith [norm_nonneg (u k)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- ContDiff ℝ s (fourierSeries n u)
    refine contDiff_tsum (v := fun m k => (Real.sqrt (n : ℝ)) ^ m * Real.sqrt (hsWeight n m k) * ‖u k‖)
      (fun k => (contDiff_const.mul (contDiff_fourierMode n k)).of_le (WithTop.coe_le_coe.mpr le_top)) ?_ ?_
    · intro m hm
      have hms : m ≤ s := by exact_mod_cast hm
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
        (hsum_s.mul_left ((Real.sqrt (n : ℝ)) ^ m))
      have hle : Real.sqrt (hsWeight n m k) ≤ Real.sqrt (hsWeight n s k) :=
        Real.sqrt_le_sqrt (hsWeight_mono hms k)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity)
    · intro m k x _
      have hsmul : (fun y => u k * fourierMode n k y) = u k • fourierMode n k := by
        ext y; simp [smul_eq_mul]
      rw [hsmul, iteratedFDeriv_const_smul_apply
        (((contDiff_fourierMode n k).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt), norm_smul]
      calc
        ‖u k‖ * ‖iteratedFDeriv ℝ m (fourierMode n k) x‖
          ≤ ‖u k‖ * ((Real.sqrt (n : ℝ)) ^ m * Real.sqrt (hsWeight n m k)) :=
          mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_fourierMode_le n m k x) (norm_nonneg _)
        _ = (Real.sqrt (n : ℝ)) ^ m * Real.sqrt (hsWeight n m k) * ‖u k‖ := by ring
  · -- IsPeriodic2Pi
    intro x m
    unfold fourierSeries
    refine tsum_congr (fun k => ?_)
    rw [fourierMode_periodic n k x m]
  · -- TendstoUniformly
    exact tendstoUniformly_tsum hsum_norm (fun k x => by
      rw [norm_mul, norm_fourierMode, mul_one])
  · -- Fourier coefficient recovery
    intro k
    have hmul : ∀ x : Fin n → ℝ,
        fourierSeries n u x * fourierMode n (-k) x =
        ∑' l : Fin n → ℤ, u l * fourierMode n (l - k) x := by
      intro x
      unfold fourierSeries
      rw [← tsum_mul_right]
      refine tsum_congr (fun l => ?_)
      rw [mul_assoc, fourierMode_mul, sub_eq_add_neg]
    simp_rw [hmul]
    have hbox_cpt : IsCompact (torusBox n) := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hF_int : ∀ l : Fin n → ℤ,
        Integrable (fun x => u l * fourierMode n (l - k) x) (volume.restrict (torusBox n)) := by
      intro l
      exact ContinuousOn.integrableOn_compact hbox_cpt
        (continuous_const.mul (contDiff_fourierMode n (l - k)).continuous).continuousOn
    have hbox_vol : (volume.restrict (torusBox n)).real Set.univ = (2 * Real.pi) ^ n := by
      rw [Measure.real_def, Measure.restrict_apply_univ]
      unfold torusBox
      change (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
        (Set.univ.pi (fun _ => Icc (0 : ℝ) (2 * Real.pi)))).toReal = (2 * Real.pi) ^ n
      rw [Measure.pi_pi]
      simp [Real.volume_Icc, ENNReal.toReal_ofReal Real.pi_pos.le,
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hF_sum : Summable (fun l : Fin n → ℤ =>
        ∫ x in torusBox n, ‖u l * fourierMode n (l - k) x‖) := by
      have heq : ∀ l : Fin n → ℤ,
          ∫ x in torusBox n, ‖u l * fourierMode n (l - k) x‖ = (2 * Real.pi) ^ n * ‖u l‖ := by
        intro l
        simp_rw [norm_mul, norm_fourierMode, mul_one]
        rw [integral_const, smul_eq_mul, hbox_vol]
      simp_rw [heq]
      exact hsum_norm.mul_left ((2 * Real.pi) ^ n)
    have hhasSum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
    rw [← hhasSum.tsum_eq]
    have hterm : ∀ l : Fin n → ℤ,
        ∫ x in torusBox n, u l * fourierMode n (l - k) x =
        if l = k then u k * ((2 * Real.pi : ℂ) ^ n) else 0 := by
      intro l
      rw [integral_const_mul, setIntegral_torusBox_fourierMode]
      by_cases hlk : l = k
      · subst hlk; simp
      · have hne : l - k ≠ 0 := sub_ne_zero.mpr hlk
        simp [hlk, hne]
    simp_rw [hterm]
    rw [tsum_ite_eq]
    have h2pi_ne : ((2 * Real.pi : ℂ) ^ n) ≠ 0 := by
      have : (0 : ℝ) < (2 * Real.pi) ^ n := by positivity
      exact_mod_cast this.ne'
    field_simp [h2pi_ne]

-- Section 7: Proof of Part 2

lemma sum_pow_le_one_add_pow (s : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∑ m ∈ Finset.range (s + 1), r ^ m ≤ (1 + r) ^ s := by
  rw [add_comm 1 r, add_pow]
  refine Finset.sum_le_sum (fun m hm => ?_)
  have hms : m ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hch : (1 : ℝ) ≤ (s.choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos hms
  rw [one_pow, mul_one]
  exact le_mul_of_one_le_right (pow_nonneg hr m) hch

lemma one_add_pow_le_two_pow_mul_sum_pow (s : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ s ≤ (2 : ℝ) ^ s * ∑ m ∈ Finset.range (s + 1), r ^ m := by
  rw [add_comm 1 r, add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum (fun m hm => ?_)
  rw [one_pow, mul_one, mul_comm (r ^ m)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr m)
  have hch : s.choose m ≤ 2 ^ s := by
    calc
      s.choose m ≤ ∑ i ∈ Finset.range (s + 1), s.choose i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
      _ = 2 ^ s := Nat.sum_range_choose s
  exact_mod_cast hch

lemma part2 (n s : ℕ) (hn : 0 < n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ),
        c * hsNormSqFin n s S u ≤ torusSobolevNormSq n s (trigPoly n S u) ∧
        torusSobolevNormSq n s (trigPoly n S u) ≤ C * hsNormSqFin n s S u := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨1 / ((2 : ℝ) ^ s * (n : ℝ) ^ s), (n : ℝ) ^ s, by positivity, by positivity, ?_⟩
  intro S u
  have hbox_cpt : IsCompact (torusBox n) := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hpoly_smooth : ContDiff ℝ (⊤ : ℕ∞) (trigPoly n S u) := by
    unfold trigPoly
    exact ContDiff.sum (fun k _ => contDiff_const.mul (contDiff_fourierMode n k))
  have hint_norm : ∀ m : ℕ,
      IntegrableOn (fun x => ‖iteratedFDeriv ℝ m (trigPoly n S u) x‖ ^ 2) (torusBox n) volume := by
    intro m
    exact ContinuousOn.integrableOn_compact hbox_cpt
      ((hpoly_smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm.pow 2).continuousOn
  have hint_basis : ∀ (m : ℕ) (α : Fin m → Fin n),
      IntegrableOn
        (fun x => ‖iteratedFDeriv ℝ m (trigPoly n S u) x (fun i => Pi.single (α i) (1 : ℝ))‖ ^ 2)
        (torusBox n) volume := by
    intro m α
    have hc : Continuous (fun x =>
        iteratedFDeriv ℝ m (trigPoly n S u) x (fun i => Pi.single (α i) (1 : ℝ))) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Fin n → ℝ) ℂ
        (fun i => Pi.single (α i) (1 : ℝ))).continuous.comp
        (hpoly_smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
    exact ContinuousOn.integrableOn_compact hbox_cpt (hc.norm.pow 2).continuousOn
  -- Key identity for each order m: sum over basis evaluations equals ∑_{k ∈ S} |u_k|^2 |k|^{2m}
  have hbasis_eq : ∀ m : ℕ,
      (1 / (2 * Real.pi) ^ n) *
        ∫ x in torusBox n,
          ∑ α : Fin m → Fin n,
            ‖iteratedFDeriv ℝ m (trigPoly n S u) x (fun i => Pi.single (α i) (1 : ℝ))‖ ^ 2 =
      ∑ k ∈ S, (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m * ‖u k‖ ^ 2 := by
    intro m
    rw [integral_finset_sum _ (fun α _ => hint_basis m α), Finset.mul_sum]
    have hα : ∀ α : Fin m → Fin n,
        (1 / (2 * Real.pi) ^ n) *
          ∫ x in torusBox n,
            ‖iteratedFDeriv ℝ m (trigPoly n S u) x (fun i => Pi.single (α i) (1 : ℝ))‖ ^ 2 =
        ∑ k ∈ S, (∏ i : Fin m, (k (α i) : ℝ) ^ 2) * ‖u k‖ ^ 2 := by
      intro α
      let cα : (Fin n → ℤ) → ℂ := fun k =>
        u k * (Complex.I ^ m * ∏ i : Fin m, ((k (α i) : ℝ) : ℂ))
      have heval : ∀ x : Fin n → ℝ,
          iteratedFDeriv ℝ m (trigPoly n S u) x (fun i => Pi.single (α i) (1 : ℝ)) =
          trigPoly n S cα x := by
        intro x
        rw [iteratedFDeriv_trigPoly, ContinuousMultilinearMap.sum_apply]
        unfold trigPoly
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [ContinuousMultilinearMap.smul_apply, iteratedFDeriv_fourierMode_apply, smul_eq_mul]
        simp_rw [dotCLM_single]
        dsimp [cα]
        ring
      simp_rw [heval]
      rw [parseval_trigPoly n S cα]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      dsimp [cα]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_prod,
        mul_pow, ← Finset.prod_pow]
      simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [hα]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_mul]
    congr 1
    rw [Fintype.sum_pow]
  -- Bounds for each m ≤ s
  have h2pi_nn : (0 : ℝ) ≤ 1 / (2 * Real.pi) ^ n := by positivity
  have hm_bounds : ∀ m ∈ Finset.range (s + 1),
      (1 / (n : ℝ) ^ s) * (∑ k ∈ S, (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m * ‖u k‖ ^ 2) ≤
        (1 / (2 * Real.pi) ^ n) * ∫ x in torusBox n, ‖iteratedFDeriv ℝ m (trigPoly n S u) x‖ ^ 2 ∧
      (1 / (2 * Real.pi) ^ n) * ∫ x in torusBox n, ‖iteratedFDeriv ℝ m (trigPoly n S u) x‖ ^ 2 ≤
        (n : ℝ) ^ s * (∑ k ∈ S, (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m * ‖u k‖ ^ 2) := by
    intro m hm
    have hms : m ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hnm_le : (n : ℝ) ^ m ≤ (n : ℝ) ^ s := pow_le_pow_right₀ hn1 hms
    have hnm_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hn_pos m
    have hns_pos : (0 : ℝ) < (n : ℝ) ^ s := pow_pos hn_pos s
    have hsum_int : IntegrableOn
        (fun x => ∑ α : Fin m → Fin n,
          ‖iteratedFDeriv ℝ m (trigPoly n S u) x (fun i => Pi.single (α i) (1 : ℝ))‖ ^ 2)
        (torusBox n) volume :=
      integrable_finset_sum _ (fun α _ => hint_basis m α)
    constructor
    · have hle1 : ∫ x in torusBox n,
          ∑ α : Fin m → Fin n,
            ‖iteratedFDeriv ℝ m (trigPoly n S u) x (fun i => Pi.single (α i) (1 : ℝ))‖ ^ 2 ≤
          ∫ x in torusBox n, (n : ℝ) ^ m * ‖iteratedFDeriv ℝ m (trigPoly n S u) x‖ ^ 2 :=
        integral_mono hsum_int ((hint_norm m).const_mul _)
          (fun x => sum_basis_sq_le (iteratedFDeriv ℝ m (trigPoly n S u) x))
      rw [integral_const_mul] at hle1
      have hle2 : ∑ k ∈ S, (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m * ‖u k‖ ^ 2 ≤
          (n : ℝ) ^ s * ((1 / (2 * Real.pi) ^ n) *
            ∫ x in torusBox n, ‖iteratedFDeriv ℝ m (trigPoly n S u) x‖ ^ 2) := by
        rw [← hbasis_eq m]
        have h3 := mul_le_mul_of_nonneg_left hle1 h2pi_nn
        have h4 : (n : ℝ) ^ m * ((1 / (2 * Real.pi) ^ n) *
            ∫ x in torusBox n, ‖iteratedFDeriv ℝ m (trigPoly n S u) x‖ ^ 2) ≤
            (n : ℝ) ^ s * ((1 / (2 * Real.pi) ^ n) *
              ∫ x in torusBox n, ‖iteratedFDeriv ℝ m (trigPoly n S u) x‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_right hnm_le ?_
          exact mul_nonneg h2pi_nn (integral_nonneg (fun _ => sq_nonneg _))
        linarith
      rw [one_div, inv_mul_le_iff₀ hns_pos]
      exact hle2
    · have hle1 : ∫ x in torusBox n, ‖iteratedFDeriv ℝ m (trigPoly n S u) x‖ ^ 2 ≤
          ∫ x in torusBox n, (n : ℝ) ^ m * ∑ α : Fin m → Fin n,
            ‖iteratedFDeriv ℝ m (trigPoly n S u) x (fun i => Pi.single (α i) (1 : ℝ))‖ ^ 2 :=
        integral_mono (hint_norm m) (hsum_int.const_mul _)
          (fun x => norm_sq_le_sum_basis_sq (iteratedFDeriv ℝ m (trigPoly n S u) x))
      rw [integral_const_mul] at hle1
      have h3 := mul_le_mul_of_nonneg_left hle1 h2pi_nn
      have hsum_nn : 0 ≤ ∑ k ∈ S, (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m * ‖u k‖ ^ 2 :=
        Finset.sum_nonneg (fun k _ => mul_nonneg (pow_nonneg (Finset.sum_nonneg (fun j _ => sq_nonneg _)) _) (sq_nonneg _))
      calc
        (1 / (2 * Real.pi) ^ n) * ∫ x in torusBox n, ‖iteratedFDeriv ℝ m (trigPoly n S u) x‖ ^ 2
          ≤ (n : ℝ) ^ m * ((1 / (2 * Real.pi) ^ n) * ∫ x in torusBox n,
              ∑ α : Fin m → Fin n,
                ‖iteratedFDeriv ℝ m (trigPoly n S u) x (fun i => Pi.single (α i) (1 : ℝ))‖ ^ 2) := by
            linarith
        _ = (n : ℝ) ^ m * (∑ k ∈ S, (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m * ‖u k‖ ^ 2) := by
          rw [hbasis_eq m]
        _ ≤ (n : ℝ) ^ s * (∑ k ∈ S, (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m * ‖u k‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hnm_le hsum_nn
  -- Sum over m ∈ range (s + 1)
  have hsum_swap :
      ∑ m ∈ Finset.range (s + 1), ∑ k ∈ S, (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m * ‖u k‖ ^ 2 =
      ∑ k ∈ S, (∑ m ∈ Finset.range (s + 1), (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m) * ‖u k‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => (Finset.sum_mul _ _ _).symm)
  unfold torusSobolevNormSq hsNormSqFin hsWeight
  constructor
  · have hlow := Finset.sum_le_sum (fun m hm => (hm_bounds m hm).1)
    rw [← Finset.mul_sum, hsum_swap] at hlow
    have hbin : hsNormSqFin n s S u ≤
        (2 : ℝ) ^ s * ∑ k ∈ S, (∑ m ∈ Finset.range (s + 1), (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m) * ‖u k‖ ^ 2 := by
      unfold hsNormSqFin hsWeight
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k _ => ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (one_add_pow_le_two_pow_mul_sum_pow s (Finset.sum_nonneg (fun j _ => sq_nonneg _)))
        (sq_nonneg _)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have hns_pos : (0 : ℝ) < (n : ℝ) ^ s := by positivity
    have hlow' : 1 / ((2 : ℝ) ^ s * (n : ℝ) ^ s) *
        ((2 : ℝ) ^ s * ∑ k ∈ S, (∑ m ∈ Finset.range (s + 1), (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m) * ‖u k‖ ^ 2) ≤
        ∑ m ∈ Finset.range (s + 1),
          (1 / (2 * Real.pi) ^ n) * ∫ x in torusBox n, ‖iteratedFDeriv ℝ m (trigPoly n S u) x‖ ^ 2 := by
      have : 1 / ((2 : ℝ) ^ s * (n : ℝ) ^ s) *
          ((2 : ℝ) ^ s * ∑ k ∈ S, (∑ m ∈ Finset.range (s + 1), (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m) * ‖u k‖ ^ 2) =
          (1 / (n : ℝ) ^ s) *
            ∑ k ∈ S, (∑ m ∈ Finset.range (s + 1), (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m) * ‖u k‖ ^ 2 := by
        field_simp [h2pos.ne', hns_pos.ne']
      rw [this]
      exact hlow
    calc
      1 / ((2 : ℝ) ^ s * (n : ℝ) ^ s) *
          ∑ k ∈ S, (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) ^ s * ‖u k‖ ^ 2
        ≤ 1 / ((2 : ℝ) ^ s * (n : ℝ) ^ s) *
          ((2 : ℝ) ^ s * ∑ k ∈ S, (∑ m ∈ Finset.range (s + 1), (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m) * ‖u k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hbin (by positivity)
      _ ≤ _ := hlow'
  · have hupp := Finset.sum_le_sum (fun m hm => (hm_bounds m hm).2)
    rw [← Finset.mul_sum (a := (n : ℝ) ^ s), hsum_swap] at hupp
    refine hupp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Finset.sum_le_sum (fun k _ => ?_)
    exact mul_le_mul_of_nonneg_right
      (sum_pow_le_one_add_pow s (Finset.sum_nonneg (fun j _ => sq_nonneg _)))
      (sq_nonneg _)

-- Section 8: Proof of Part 3

lemma part3 (n s : ℕ) (hn : 0 < n) :
    ∃ C_per : ℝ, 0 < C_per ∧
      ∀ (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ),
        ∑ j ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ j (trigPoly n S u) x‖ ≤
          C_per * Real.sqrt (hsNormSqFin n (s + n / 2 + 1) S u) := by
  let M : ℝ := Real.sqrt (∑' k : Fin n → ℤ, (hsWeight n (n / 2 + 1) k)⁻¹)
  let C_per : ℝ := ((s + 1 : ℕ) : ℝ) * (Real.sqrt (n : ℝ)) ^ s * M + 1
  have hC_pos : 0 < C_per := by
    dsimp [C_per, M]
    positivity
  refine ⟨C_per, hC_pos, fun S u x => ?_⟩
  have hterm : ∀ j ∈ Finset.range (s + 1),
      ‖iteratedFDeriv ℝ j (trigPoly n S u) x‖ ≤
        (Real.sqrt (n : ℝ)) ^ s * (M * Real.sqrt (hsNormSqFin n (s + n / 2 + 1) S u)) := by
    intro j hj
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      ‖iteratedFDeriv ℝ j (trigPoly n S u) x‖
        ≤ (Real.sqrt (n : ℝ)) ^ s * ∑ k ∈ S, Real.sqrt (hsWeight n s k) * ‖u k‖ :=
        norm_iteratedFDeriv_trigPoly_le hn hjs S u x
      _ ≤ (Real.sqrt (n : ℝ)) ^ s * (M * Real.sqrt (hsNormSqFin n (s + n / 2 + 1) S u)) :=
        mul_le_mul_of_nonneg_left (finset_sum_norm_mul_sqrt_hsWeight_le hn S u) (by positivity)
  calc
    ∑ j ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ j (trigPoly n S u) x‖
      ≤ ∑ _j ∈ Finset.range (s + 1),
          (Real.sqrt (n : ℝ)) ^ s * (M * Real.sqrt (hsNormSqFin n (s + n / 2 + 1) S u)) :=
      Finset.sum_le_sum hterm
    _ = ((s + 1 : ℕ) : ℝ) * (Real.sqrt (n : ℝ)) ^ s * M *
          Real.sqrt (hsNormSqFin n (s + n / 2 + 1) S u) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ C_per * Real.sqrt (hsNormSqFin n (s + n / 2 + 1) S u) := by
      dsimp [C_per]
      nlinarith [Real.sqrt_nonneg (hsNormSqFin n (s + n / 2 + 1) S u)]

end OMA.P_mo_374867

theorem OMA.solution : type_of% @OMA.S_mo_374867.main :=
  ⟨OMA.P_mo_374867.part1, OMA.P_mo_374867.part2,
    fun n s hn _ => OMA.P_mo_374867.part3 n s hn⟩
