import OMAStatements.S_mo_296493
import Mathlib

namespace OMA.UnipotentAux

open Finset PowerSeries
open scoped PowerSeries

private theorem coeff_one_add_X_mul (f : PowerSeries ℚ) (n : ℕ) :
    coeff (n + 1) ((1 + X) * f) = coeff (n + 1) f + coeff n f := by
  rw [add_mul, one_mul, map_add, mul_comm X f, ← pow_one (X : PowerSeries ℚ),
    coeff_mul_X_pow]

private theorem log_derivative :
    (1 + X) * PowerSeries.derivative ℚ (PowerSeries.log ℚ) = 1 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_add, constantCoeff_one,
      constantCoeff_X, add_zero, one_mul, ← coeff_zero_eq_constantCoeff_apply,
      coeff_derivative, coeff_log]
    norm_num
  | succ n =>
    rw [coeff_one_add_X_mul, coeff_derivative, coeff_derivative, coeff_log, coeff_log]
    simp only [Nat.succ_ne_zero, if_false, Algebra.algebraMap_self_apply, coeff_one]
    push_cast
    have h₁ : (n : ℚ) + 1 ≠ 0 := by positivity
    have h₂ : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ h₂, div_mul_cancel₀ _ h₁, pow_succ]
    ring

private theorem exp_subst_log :
    (PowerSeries.exp ℚ).subst (PowerSeries.log ℚ) = 1 + X := by
  let f := (PowerSeries.exp ℚ).subst (PowerSeries.log ℚ)
  have hc : constantCoeff f = 1 := by
    change MvPowerSeries.constantCoeff f = 1
    rw [constantCoeff_subst (HasSubst.log (A := ℚ))]
    rw [finsum_eq_single _ 0]
    · simp
    · intro n hn
      change coeff n (PowerSeries.exp ℚ) • constantCoeff (PowerSeries.log ℚ ^ n) = 0
      simp [hn]
  have hd : (1 + X) * PowerSeries.derivative ℚ f = f := by
    dsimp only [f]
    rw [derivative_subst (HasSubst.log (A := ℚ)), derivative_exp]
    rw [mul_left_comm, log_derivative, mul_one]
  let g : PowerSeries ℚ := f - (1 + X)
  have hg : (1 + X) * PowerSeries.derivative ℚ g = g := by
    simp [g, mul_sub, hd]
  have h₀ : coeff 0 g = 0 := by simp [g, coeff_zero_eq_constantCoeff_apply, hc]
  have hs (n : ℕ) : coeff (n + 1) g = 0 := by
    induction n with
    | zero =>
      have h := congrArg (coeff 0) hg
      rw [h₀, coeff_zero_eq_constantCoeff_apply, map_mul, map_add,
        constantCoeff_one, constantCoeff_X, add_zero, one_mul,
        ← coeff_zero_eq_constantCoeff_apply, coeff_derivative] at h
      simpa using h
    | succ n ih =>
      have h := congrArg (coeff (n + 1)) hg
      rw [coeff_one_add_X_mul, coeff_derivative, coeff_derivative, ih, zero_mul,
        add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (by positivity)
  have hz : g = 0 := PowerSeries.ext fun n => by
    cases n with
    | zero => rw [h₀, map_zero]
    | succ n => rw [hs, map_zero]
  exact sub_eq_zero.mp hz

open scoped PowerSeries.WithPiTopology

local instance : UniformSpace ℚ := ⊥

local instance {B : Type} [UniformSpace B] [DiscreteUniformity B] [SMul ℚ B] :
    ContinuousSMul ℚ B := ⟨continuous_of_discreteTopology⟩

private theorem eval_X {B : Type} [CommRing B] [Algebra ℚ B] [UniformSpace B]
    [DiscreteUniformity B] {x : B} (hx : HasEval x) :
    PowerSeries.aeval (R := ℚ) hx (X : PowerSeries ℚ) = x := by
  simpa only [Polynomial.coe_X, Polynomial.aeval_X] using
    (PowerSeries.aeval_coe hx (Polynomial.X : Polynomial ℚ))

private theorem eval_sum {B : Type} [CommRing B] [Algebra ℚ B] [UniformSpace B]
    [DiscreteUniformity B] {x : B} (hx : HasEval x) {N : ℕ} (hN : x ^ N = 0)
    (f : PowerSeries ℚ) :
    PowerSeries.aeval (R := ℚ) hx f = ∑ n ∈ range N, coeff n f • x ^ n := by
  have hd : (X : PowerSeries ℚ) ^ N ∣ f - (trunc N f : PowerSeries ℚ) := by
    rw [X_pow_dvd_iff]
    intro n hn
    simp [Polynomial.coeff_coe, coeff_trunc, hn]
  obtain ⟨g, hg⟩ := hd
  have hz := congrArg (PowerSeries.aeval (R := ℚ) hx) hg
  rw [map_sub, map_mul, map_pow, eval_X hx, hN, zero_mul] at hz
  rw [sub_eq_zero.mp hz, PowerSeries.aeval_coe, trunc_apply, Nat.Ico_zero_eq_range]
  simp [Polynomial.aeval_monomial, Algebra.smul_def]

private theorem eval_log {B : Type} [CommRing B] [Algebra ℚ B] [UniformSpace B]
    [DiscreteUniformity B] {x : B} (hx : HasEval x) {N : ℕ} (hN : x ^ N = 0)
    (hp : 1 ≤ N) :
    PowerSeries.aeval (R := ℚ) hx (PowerSeries.log ℚ) =
      OMA.S_mo_296493.unipotentLog N (x + 1) := by
  rw [eval_sum hx hN, ← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
  simp only [coeff_log, if_true, zero_smul, zero_add,
    OMA.S_mo_296493.unipotentLog, add_sub_cancel_right]
  apply sum_congr rfl
  intro m hm
  have hm' : m ≠ 0 := by have := mem_Ico.mp hm; omega
  have he : m + 1 = (m - 1) + 2 := by omega
  rw [if_neg hm', Algebra.algebraMap_self_apply, he, pow_add, neg_one_sq, mul_one]

private theorem inverse_at {B : Type} [CommRing B] [Algebra ℚ B]
    (x : B) (N : ℕ) (hp : 1 ≤ N) (hn : x ^ N = 0) :
    let l := OMA.S_mo_296493.unipotentLog N (x + 1)
    l ^ N = 0 ∧ OMA.S_mo_296493.unipotentExp N l 1 = x + 1 := by
  let : UniformSpace B := ⊥
  let hx : HasEval x := IsNilpotent.isTopologicallyNilpotent ⟨N, hn⟩
  let e := PowerSeries.aeval (R := ℚ) hx
  let l := OMA.S_mo_296493.unipotentLog N (x + 1)
  have hl : e (PowerSeries.log ℚ) = l := eval_log hx hn hp
  have hlN : l ^ N = 0 := by
    obtain ⟨g, hg⟩ := X_dvd_iff.mpr (constantCoeff_log (A := ℚ))
    rw [← hl, hg, map_mul, mul_pow, eval_X hx, hn, zero_mul]
  refine ⟨hlN, ?_⟩
  have ha := HasSubst.log (A := ℚ)
  have hc := PowerSeries.comp_aeval (ha.hasEval (S := ℚ)) (PowerSeries.continuous_aeval hx)
  have he := DFunLike.congr_fun hc (PowerSeries.exp ℚ)
  change e (PowerSeries.aeval (ha.hasEval (S := ℚ)) (PowerSeries.exp ℚ)) = _ at he
  rw [← PowerSeries.substAlgHom_eq_aeval ha] at he
  simp only [coe_substAlgHom ha] at he
  rw [exp_subst_log, map_add, map_one, eval_X hx] at he
  rw [eval_sum _ (show (e (PowerSeries.log ℚ)) ^ N = 0 by rw [hl, hlN])] at he
  simpa [l, hl, coeff_exp, OMA.S_mo_296493.unipotentExp, add_comm] using he.symm

open OMA.S_mo_296493

private theorem exp_eq_nilpotent_exp {A : Type} [Ring A] [Algebra ℚ A]
    {l : A} {N : ℕ} (h : l ^ N = 0) (t : ℚ) :
    unipotentExp N l t = IsNilpotent.exp (t • l) := by
  have ht : (t • l) ^ N = 0 := by rw [smul_pow, h, smul_zero]
  rw [IsNilpotent.exp_eq_sum ht, unipotentExp]
  apply sum_congr rfl
  intro k _
  rw [smul_pow, smul_smul, div_eq_mul_inv, mul_comm]

private theorem exp_zero {A : Type} [Ring A] [Algebra ℚ A] (l : A)
    {N : ℕ} (hp : 1 ≤ N) : unipotentExp N l 0 = 1 := by
  rw [unipotentExp, ← Nat.Ico_zero_eq_range,
    sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
  rw [sum_eq_zero, add_zero]
  intro k hk
  have hk' : k ≠ 0 := by have := mem_Ico.mp hk; omega
  simp [zero_pow hk']

private theorem exp_add {A : Type} [Ring A] [Algebra ℚ A] {l : A}
    {N : ℕ} (h : l ^ N = 0) (s t : ℚ) :
    unipotentExp N l (s + t) = unipotentExp N l s * unipotentExp N l t := by
  simp only [exp_eq_nilpotent_exp h, add_smul]
  apply IsNilpotent.exp_add_of_commute (((Commute.refl l).smul_left s).smul_right t)
  all_goals exact ⟨N, by rw [smul_pow, h, smul_zero]⟩

private theorem map_unipotentLog {B A : Type} [Ring B] [Ring A] [Algebra ℚ B] [Algebra ℚ A]
    (e : B →ₐ[ℚ] A) (N : ℕ) (u : B) :
    e (unipotentLog N u) = unipotentLog N (e u) := by
  simp [unipotentLog, map_smul]

private theorem map_unipotentExp {B A : Type} [Ring B] [Ring A] [Algebra ℚ B] [Algebra ℚ A]
    (e : B →ₐ[ℚ] A) (N : ℕ) (l : B) (t : ℚ) :
    e (unipotentExp N l t) = unipotentExp N (e l) t := by
  simp [unipotentExp, map_smul]

end OMA.UnipotentAux

open scoped IsMulCommutative in
open OMA.S_mo_296493 OMA.UnipotentAux in
theorem OMA.solution : type_of% @OMA.S_mo_296493.main := by
  intro A _ _ N u hp hn
  let B := Algebra.adjoin ℚ ({u - 1} : Set A)
  let x : B := ⟨u - 1, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let e : B →ₐ[ℚ] A := B.val
  have hx : x ^ N = 0 := Subtype.ext hn
  have hu : e (x + 1) = u := sub_add_cancel u 1
  obtain ⟨hL, he⟩ := inverse_at x N hp hx
  have hL' := congrArg e hL
  rw [map_pow, map_unipotentLog, hu, map_zero] at hL'
  have he' := congrArg e he
  rw [map_unipotentExp, map_unipotentLog, hu] at he'
  exact ⟨hL', exp_zero _ hp, exp_add hL', he'⟩
