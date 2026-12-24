import OMAStatements.S_mo_472652
import Mathlib

open OMA.S_mo_472652 Matrix

namespace OMA_H_S

abbrev P := Equiv.Perm (Fin 4)
abbrev V := Fin 4 → ℝ
variable {n : ℕ}

def Sm (k : WithTop ℕ∞) (F : V → Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j, ContDiff ℝ k (fun y => F y i j)

lemma pd_eq (μ : Fin 4) (f : V → ℂ) (x : V) (hf : DifferentiableAt ℝ f x) :
    pDeriv4 μ f x = fderiv ℝ f x (Pi.single μ 1) := by
  have e : Function.update x μ (x μ) = x := Function.update_eq_self μ x
  have h1 : HasFDerivAt f (fderiv ℝ f x) (Function.update x μ (x μ)) := by rw [e]; exact hf.hasFDerivAt
  exact (h1.comp_hasDerivAt (x μ) (hasDerivAt_update x μ (x μ))).deriv

lemma pd_add (μ : Fin 4) (f g : V → ℂ) (x : V) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    pDeriv4 μ (fun y => f y + g y) x = pDeriv4 μ f x + pDeriv4 μ g x := by
  rw [pd_eq μ _ x ((hf x).fun_add (hg x)), pd_eq μ _ x (hf x), pd_eq μ _ x (hg x), fderiv_fun_add (hf x) (hg x)]
  rfl

lemma pd_mul (μ : Fin 4) (f g : V → ℂ) (x : V) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    pDeriv4 μ (fun y => f y * g y) x = pDeriv4 μ f x * g x + f x * pDeriv4 μ g x := by
  rw [pd_eq μ _ x ((hf x).fun_mul (hg x)), pd_eq μ _ x (hf x), pd_eq μ _ x (hg x), fderiv_fun_mul (hf x) (hg x)]
  simp
  ring

lemma pd_sum {ι : Type*} (s : Finset ι) (μ : Fin 4) (f : ι → V → ℂ) (x : V) (hf : ∀ i, Differentiable ℝ (f i)) :
    pDeriv4 μ (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, pDeriv4 μ (f i) x := by
  rw [pd_eq μ _ x (DifferentiableAt.fun_sum (fun i _ => hf i x)), fderiv_fun_sum (fun i _ => hf i x)]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => (pd_eq μ _ x (hf i x)).symm)

lemma pd_const (μ : Fin 4) (c : ℂ) (x : V) : pDeriv4 μ (fun _ => c) x = 0 := by
  simp [pDeriv4]

lemma pd_cmul (μ : Fin 4) (c : ℂ) (f : V → ℂ) (x : V) (hf : Differentiable ℝ f) :
    pDeriv4 μ (fun y => c * f y) x = c * pDeriv4 μ f x := by
  rw [pd_mul μ (fun _ => c) f x (differentiable_const c) hf, pd_const]; ring

def Df (F : V → Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j, Differentiable ℝ (fun y => F y i j)

lemma Sm.df {k} {F : V → Matrix (Fin n) (Fin n) ℂ} (h : Sm k F) (hk : k ≠ 0) : Df F :=
  fun i j => (h i j).differentiable hk

lemma Df.mul {F G : V → Matrix (Fin n) (Fin n) ℂ} (hF : Df F) (hG : Df G) : Df (fun y => F y * G y) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum (fun k _ => (hF i k).mul (hG k j))

lemma dM_mul (μ : Fin 4) {F G : V → Matrix (Fin n) (Fin n) ℂ} (hF : Df F) (hG : Df G) (x : V) :
    pDerivM μ (fun y => F y * G y) x = pDerivM μ F x * G x + F x * pDerivM μ G x := by
  ext i j
  simp only [pDerivM, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [pd_sum _ μ (fun k y => F y i k * G y k j) x (fun k => (hF i k).mul (hG k j)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => pd_mul μ _ _ x (hF i k) (hG k j))

lemma pd_tr (μ : Fin 4) {F : V → Matrix (Fin n) (Fin n) ℂ} (hF : Df F) (x : V) :
    pDeriv4 μ (fun y => (F y).trace) x = (pDerivM μ F x).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [pd_sum _ μ (fun i y => F y i i) x (fun i => hF i i)]
  rfl

lemma smD (μ : Fin 4) {F : V → Matrix (Fin n) (Fin n) ℂ} (h : Sm 2 F) : Sm 1 (pDerivM μ F) := by
  intro i j
  have e : (fun y => pDerivM μ F y i j) = fun y => fderiv ℝ (fun z => F z i j) y (Pi.single μ 1) := by
    funext y
    exact pd_eq μ _ y ((h i j).differentiable (by norm_num) y)
  rw [e]
  exact ((h i j).fderiv_right (by norm_num)).clm_apply contDiff_const

lemma symm2 (μ ν : Fin 4) {F : V → Matrix (Fin n) (Fin n) ℂ} (h : Sm 2 F) (x : V) :
    pDerivM μ (pDerivM ν F) x = pDerivM ν (pDerivM μ F) x := by
  ext i j
  have hf := h i j
  have key : ∀ a b : Fin 4, pDeriv4 a (fun y => pDerivM b F y i j) x
      = fderiv ℝ (fderiv ℝ (fun z => F z i j)) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    have e : (fun y => pDerivM b F y i j) = fun y => fderiv ℝ (fun z => F z i j) y (Pi.single b 1) := by
      funext y
      exact pd_eq b _ y (hf.differentiable (by norm_num) y)
    have d1 : Differentiable ℝ (fderiv ℝ (fun z => F z i j)) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    rw [e, pd_eq a _ x ((d1 x).clm_apply (differentiableAt_const _)),
      fderiv_clm_apply (d1 x) (differentiableAt_const _)]
    simp
  show pDeriv4 μ (fun y => pDerivM ν F y i j) x = pDeriv4 ν (fun y => pDerivM μ F y i j) x
  rw [key, key]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

lemma re (τ : P) (f : P → ℂ) :
    ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * f (σ * τ) = (Equiv.Perm.sign τ : ℂ) * ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * f σ := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun σ => ?_)
  simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

lemma odd0 (τ : P) (hτ : Equiv.Perm.sign τ = -1) (f : P → ℂ) (hf : ∀ σ, f (σ * τ) = f σ) :
    ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * f σ = 0 := by
  have := re τ f
  simp only [hf, hτ] at this
  push_cast at this
  linear_combination (1/2 : ℂ) * this

lemma swp (τ : P) (s : ℤˣ) (hτ : Equiv.Perm.sign τ = s) (f g : P → ℂ) (hf : ∀ σ, g σ = f (σ * τ)) :
    ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * g σ = ((s:ℤ) : ℂ) * ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * f σ := by
  simp only [hf]
  rw [re τ f, hτ]

def c3 : P := Equiv.swap 1 2 * Equiv.swap 2 3
def c3' : P := Equiv.swap 1 3 * Equiv.swap 2 3

lemma c3v : c3 0 = 0 ∧ c3 1 = 2 ∧ c3 2 = 3 ∧ c3 3 = 1 := by unfold c3; decide
lemma c3v' : c3' 0 = 0 ∧ c3' 1 = 3 ∧ c3' 2 = 1 ∧ c3' 3 = 2 := by unfold c3'; decide

lemma cyc (D A : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ) (B : Fin 4 → Matrix (Fin n) (Fin n) ℂ) :
    ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * (D (σ 0) (σ 1) * B (σ 2) * B (σ 3) + B (σ 1) * D (σ 0) (σ 2) * B (σ 3) + B (σ 1) * B (σ 2) * D (σ 0) (σ 3)).trace
    = 3 * ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * (D (σ 0) (σ 1) * B (σ 2) * B (σ 3)).trace := by
  simp only [Matrix.trace_add, mul_add, Finset.sum_add_distrib]
  have a := swp c3 1 (by unfold c3; decide) (fun σ => (D (σ 0) (σ 1) * B (σ 2) * B (σ 3)).trace)
    (fun σ => (B (σ 1) * D (σ 0) (σ 2) * B (σ 3)).trace) (fun σ => by
      simp only [Equiv.Perm.mul_apply, c3v.1, c3v.2.1, c3v.2.2.1, c3v.2.2.2]
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle])
  have b := swp c3' 1 (by unfold c3'; decide) (fun σ => (D (σ 0) (σ 1) * B (σ 2) * B (σ 3)).trace)
    (fun σ => (B (σ 1) * B (σ 2) * D (σ 0) (σ 3)).trace) (fun σ => by
      simp only [Equiv.Perm.mul_apply, c3v'.1, c3v'.2.1, c3v'.2.2.1, c3v'.2.2.2]
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle])
  rw [a, b]; push_cast; ring

def r4 : P := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
lemma r4v : r4 0 = 1 ∧ r4 1 = 2 ∧ r4 2 = 3 ∧ r4 3 = 0 := by unfold r4; decide

lemma quart (B : Fin 4 → Matrix (Fin n) (Fin n) ℂ) :
    ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * (B (σ 0) * B (σ 1) * B (σ 2) * B (σ 3)).trace = 0 := by
  refine odd0 r4 (by unfold r4; decide) _ (fun σ => ?_)
  simp only [Equiv.Perm.mul_apply, r4v.1, r4v.2.1, r4v.2.2.1, r4v.2.2.2]
  rw [Matrix.trace_mul_comm (B (σ 1) * B (σ 2) * B (σ 3))]
  simp only [Matrix.mul_assoc]

lemma anti (G : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ) (M : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ) :
    ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * ((G (σ 0) (σ 1) - G (σ 1) (σ 0)) * M (σ 2) (σ 3)).trace
    = 2 * ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * (G (σ 0) (σ 1) * M (σ 2) (σ 3)).trace := by
  have a := swp (Equiv.swap 0 1) (-1) (by decide) (fun σ => (G (σ 0) (σ 1) * M (σ 2) (σ 3)).trace)
    (fun σ => (G (σ 1) (σ 0) * M (σ 2) (σ 3)).trace) (fun σ => by
      have h2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
      have h3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h2, h3])
  simp only [Matrix.sub_mul, Matrix.trace_sub, mul_sub, Finset.sum_sub_distrib]
  rw [a]; push_cast; ring

lemma main1 (A : Fin 4 → V → Matrix (Fin n) (Fin n) ℂ) (x : V) (hA : ∀ μ, Sm 2 (A μ)) :
    cs4Div A x = chern4 A x := by
  have d1 : ∀ μ, Df (A μ) := fun μ => (hA μ).df (by norm_num)
  have d2 : ∀ ν μ, Df (pDerivM ν (A μ)) := fun ν μ => (smD ν (hA μ)).df (by norm_num)
  let D : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ := fun a b => pDerivM a (A b) x
  let B : Fin 4 → Matrix (Fin n) (Fin n) ℂ := fun a => A a x
  let S1 := ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * (D (σ 0) (σ 1) * D (σ 2) (σ 3)).trace
  let S2 := ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * (D (σ 0) (σ 1) * B (σ 2) * B (σ 3)).trace
  have L : cs4Div A x = S1 + 2 * S2 := by
    have step : ∀ σ : P, pDeriv4 (σ 0)
        (fun y =>
          (A (σ 1) y * pDerivM (σ 2) (A (σ 3)) y +
            (2 / 3 : ℂ) • (A (σ 1) y * A (σ 2) y * A (σ 3) y)).trace) x
        = (D (σ 0) (σ 1) * D (σ 2) (σ 3)).trace + (B (σ 1) * pDerivM (σ 0) (pDerivM (σ 2) (A (σ 3))) x).trace
          + (2/3 : ℂ) * (D (σ 0) (σ 1) * B (σ 2) * B (σ 3) + B (σ 1) * D (σ 0) (σ 2) * B (σ 3) + B (σ 1) * B (σ 2) * D (σ 0) (σ 3)).trace := by
      intro σ
      have e1 := (d1 (σ 1)).mul (d2 (σ 2) (σ 3))
      have e2 := ((d1 (σ 1)).mul (d1 (σ 2))).mul (d1 (σ 3))
      have t1 : Differentiable ℝ (fun y => (A (σ 1) y * pDerivM (σ 2) (A (σ 3)) y).trace) :=
        Differentiable.fun_sum (fun i _ => e1 i i)
      have t2 : Differentiable ℝ (fun y => (A (σ 1) y * A (σ 2) y * A (σ 3) y).trace) :=
        Differentiable.fun_sum (fun i _ => e2 i i)
      simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      rw [pd_add _ _ _ _ t1 (t2.const_mul _), pd_cmul _ _ _ _ t2, pd_tr _ e1, pd_tr _ e2,
        dM_mul _ (d1 _) (d2 _ _), dM_mul _ ((d1 (σ 1)).mul (d1 (σ 2))) (d1 _), dM_mul _ (d1 _) (d1 _)]
      simp only [Matrix.add_mul, Matrix.trace_add, D, B]
    have z : ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * (B (σ 1) * pDerivM (σ 0) (pDerivM (σ 2) (A (σ 3))) x).trace = 0 := by
      refine odd0 (Equiv.swap 0 2) (by decide) _ (fun σ => ?_)
      have h1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
      have h3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h1, h3]
      rw [symm2 (σ 2) (σ 0) (hA _)]
    unfold cs4Div
    simp only [step, mul_add, Finset.sum_add_distrib]
    rw [z]
    have c := cyc D D B
    simp only [mul_left_comm _ (2/3 : ℂ), ← Finset.mul_sum]
    rw [c]; simp only [S1, S2]; ring
  have R : chern4 A x = S1 + 2 * S2 := by
    let G : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ := fun a b => D a b + B a * B b
    have hc : ∀ a b, curv A a b x = G a b - G b a := by
      intro a b; simp only [curv, G, D, B]; abel
    have s1 := anti G (fun a b => G a b - G b a)
    have s2 : ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * (G (σ 0) (σ 1) * (G (σ 2) (σ 3) - G (σ 3) (σ 2))).trace
        = 2 * ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * (G (σ 0) (σ 1) * G (σ 2) (σ 3)).trace := by
      have a := swp (Equiv.swap 2 3) (-1) (by decide) (fun σ => (G (σ 0) (σ 1) * G (σ 2) (σ 3)).trace)
        (fun σ => (G (σ 0) (σ 1) * G (σ 3) (σ 2)).trace) (fun σ => by
          have h0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
          have h1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h0, h1])
      simp only [Matrix.mul_sub, Matrix.trace_sub, mul_sub, Finset.sum_sub_distrib]
      rw [a]; push_cast; ring
    have m : ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * (B (σ 0) * B (σ 1) * D (σ 2) (σ 3)).trace = S2 := by
      have a := swp (Equiv.swap 0 2 * Equiv.swap 1 3) 1 (by decide) (fun σ => (D (σ 0) (σ 1) * B (σ 2) * B (σ 3)).trace)
        (fun σ => (B (σ 0) * B (σ 1) * D (σ 2) (σ 3)).trace) (fun σ => by
          have h0 : (Equiv.swap 0 2 * Equiv.swap 1 3 : P) 0 = 2 := by decide
          have h1 : (Equiv.swap 0 2 * Equiv.swap 1 3 : P) 1 = 3 := by decide
          have h2 : (Equiv.swap 0 2 * Equiv.swap 1 3 : P) 2 = 0 := by decide
          have h3 : (Equiv.swap 0 2 * Equiv.swap 1 3 : P) 3 = 1 := by decide
          simp only [Equiv.Perm.mul_apply (f := σ), h0, h1, h2, h3]
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc])
      rw [a]; simp [S2]
    have q := quart B
    have e : ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * (G (σ 0) (σ 1) * G (σ 2) (σ 3)).trace = S1 + 2 * S2 := by
      have : ∀ σ : P, (G (σ 0) (σ 1) * G (σ 2) (σ 3)).trace =
          (D (σ 0) (σ 1) * D (σ 2) (σ 3)).trace + (D (σ 0) (σ 1) * B (σ 2) * B (σ 3)).trace
          + (B (σ 0) * B (σ 1) * D (σ 2) (σ 3)).trace + (B (σ 0) * B (σ 1) * B (σ 2) * B (σ 3)).trace := by
        intro σ
        simp only [G, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc]
        ring
      simp only [this, mul_add, Finset.sum_add_distrib]
      rw [m, q]; simp only [S1, S2]; ring
    unfold chern4
    simp only [hc]
    rw [s1, s2, e]; ring
  rw [L, R]

lemma flat (g h : V → Matrix (Fin n) (Fin n) ℂ) (hg : Sm 2 g) (hh : Sm 2 h) (e : ∀ y, h y * g y = 1)
    (μ ν : Fin 4) (x : V) : curv (mcForm g h) μ ν x = 0 := by
  have dg : Df g := hg.df (by norm_num)
  have dh : Df h := hh.df (by norm_num)
  have d2 : ∀ a, Df (pDerivM a g) := fun a => (smD a hg).df (by norm_num)
  have e' : ∀ y, g y * h y = 1 := fun y => mul_eq_one_comm.mp (e y)
  have dH : ∀ a, pDerivM a h x = -(h x * pDerivM a g x * h x) := by
    intro a
    have z : pDerivM a (fun y => h y * g y) x = 0 := by
      ext i j
      simp only [pDerivM, e, Matrix.of_apply, Matrix.zero_apply, pd_const]
    rw [dM_mul a dh dg] at z
    have := congrArg (fun M => M * h x) z
    simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc, e', Matrix.mul_one] at this
    rw [eq_neg_of_add_eq_zero_left this, Matrix.mul_assoc]
  have m : ∀ a b, pDerivM a (mcForm g h b) x = pDerivM a h x * pDerivM b g x + h x * pDerivM a (pDerivM b g) x :=
    fun a b => dM_mul a dh (d2 b) x
  unfold curv
  rw [m, m, dH, dH, symm2 μ ν hg]
  simp only [mcForm, Matrix.neg_mul, Matrix.mul_assoc]
  abel

lemma closed (g h : V → Matrix (Fin n) (Fin n) ℂ) (hg : Sm 2 g) (hh : Sm 2 h) (e : ∀ y, h y * g y = 1)
    (x : V) : wzw4Div g h x = 0 := by
  have d1 : ∀ μ, Df (mcForm g h μ) := fun μ => (hh.df (by norm_num)).mul ((smD μ hg).df (by norm_num))
  let D : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ := fun a b => pDerivM a (mcForm g h b) x
  let B : Fin 4 → Matrix (Fin n) (Fin n) ℂ := fun a => mcForm g h a x
  have step : ∀ σ : P, pDeriv4 (σ 0)
        (fun y => -(1 / 3 : ℂ) * (mcForm g h (σ 1) y * mcForm g h (σ 2) y * mcForm g h (σ 3) y).trace) x
      = -(1/3 : ℂ) * (D (σ 0) (σ 1) * B (σ 2) * B (σ 3) + B (σ 1) * D (σ 0) (σ 2) * B (σ 3) + B (σ 1) * B (σ 2) * D (σ 0) (σ 3)).trace := by
    intro σ
    have e2 := ((d1 (σ 1)).mul (d1 (σ 2))).mul (d1 (σ 3))
    have t2 : Differentiable ℝ (fun y => (mcForm g h (σ 1) y * mcForm g h (σ 2) y * mcForm g h (σ 3) y).trace) :=
      Differentiable.fun_sum (fun i _ => e2 i i)
    rw [pd_cmul _ _ _ _ t2, pd_tr _ e2,
      dM_mul _ ((d1 (σ 1)).mul (d1 (σ 2))) (d1 _), dM_mul _ (d1 _) (d1 _)]
    simp only [Matrix.add_mul, D, B]
  have a := anti D (fun a b => B a * B b)
  have hc : ∀ a b, D a b - D b a = B b * B a - B a * B b := by
    intro a b
    have := flat g h hg hh e a b x
    unfold curv at this
    rw [← sub_eq_zero]
    rw [← this]
    simp only [D, B]; abel
  have z : ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * ((D (σ 0) (σ 1) - D (σ 1) (σ 0)) * (B (σ 2) * B (σ 3))).trace = 0 := by
    have w := anti (fun a b => B b * B a) (fun a b => B a * B b)
    simp only [hc]
    rw [w]
    have s := swp (Equiv.swap 0 1) (-1) (by decide)
      (fun σ => (B (σ 0) * B (σ 1) * B (σ 2) * B (σ 3)).trace)
      (fun σ => (B (σ 1) * B (σ 0) * (B (σ 2) * B (σ 3))).trace) (fun σ => by
        have h2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
        have h3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h2, h3, Matrix.mul_assoc])
    rw [s, quart]; simp
  rw [z] at a
  unfold wzw4Div
  simp only [step, mul_left_comm _ (-(1/3) : ℂ), ← Finset.mul_sum]
  rw [cyc D D B]
  simp only [← Matrix.mul_assoc] at a
  have : ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * (D (σ 0) (σ 1) * B (σ 2) * B (σ 3)).trace = 0 := by
    linear_combination (-(1/2) : ℂ) * a
  rw [this]; ring

lemma sym_card (d : ℕ) : sym2Card d = d * (d + 1) / 2 := by
  have h1 : sym2Card d = ∑ j : Fin d, ((j : ℕ) + 1) := by
    unfold sym2Card
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.card_filter, ← Fin.card_Iic j]
    congr 1; ext; simp
  have h2 : ∀ m : ℕ, (∑ j ∈ Finset.range m, (j+1)) * 2 = m * (m+1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  rw [h1, Fin.sum_univ_eq_sum_range (fun j => j + 1), ← h2]
  omega

lemma alt_card (d : ℕ) : alt3Card d = Nat.choose d 3 := by
  have : alt3Card d = (Finset.powersetCard 3 (Finset.univ : Finset (Fin d))).card := by
    unfold alt3Card
    refine Finset.card_bij (fun t _ => {t.1, t.2.1, t.2.2}) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_eq_three]
      exact ⟨_, _, _, ne_of_lt ht.1, ne_of_lt (ht.1.trans ht.2), ne_of_lt ht.2, rfl⟩
    · rintro ⟨a, b, c⟩ h ⟨p, q, r⟩ h' eq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h h'
      simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at eq
      have e1 := (eq a).1 (Or.inl rfl)
      have e2 := (eq b).1 (Or.inr (Or.inl rfl))
      have e3 := (eq c).1 (Or.inr (Or.inr rfl))
      have f1 := (eq p).2 (Or.inl rfl)
      have f2 := (eq q).2 (Or.inr (Or.inl rfl))
      have f3 := (eq r).2 (Or.inr (Or.inr rfl))
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.lt_def] at *
      omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      let f := s.orderEmbOfFin hs.2
      refine ⟨(f 0, f 1, f 2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f.strictMono (by decide), f.strictMono (by decide)⟩
      · have := s.image_orderEmbOfFin_univ hs.2
        have u : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [u] at this
        simpa [Finset.image_insert] using this
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_472652.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n A x k hA
    have := main1 A x hA
    exact ⟨this, by rw [this]⟩
  · intro n g h c cinv μ ν x hg hh e hc
    have dg : Df g := Sm.df (k := 2) hg (by norm_num)
    have hc' : c * cinv = 1 := mul_eq_one_comm.mp hc
    have dc : ∀ M : Matrix (Fin n) (Fin n) ℂ, Df (fun _ : V => M) := fun M i j => differentiable_const _
    have z : ∀ (a : Fin 4) (M : Matrix (Fin n) (Fin n) ℂ) (y : V), pDerivM a (fun _ => M) y = 0 := by
      intro a M y; ext i j; simp [pDerivM, pd_const]
    refine ⟨flat g h hg hh e μ ν x, closed g h hg hh e x, ?_, ?_⟩
    · unfold mcForm
      rw [dM_mul μ (dc c) dg, z, Matrix.zero_mul, zero_add, Matrix.mul_assoc, ← Matrix.mul_assoc cinv, hc, Matrix.one_mul]
    · intro ρ σ
      have key : ∀ a, mcForm (fun y => g y * c) (fun y => cinv * h y) a x = cinv * mcForm g h a x * c := by
        intro a
        unfold mcForm
        rw [dM_mul a dg (dc c), z, Matrix.mul_zero, add_zero]
        simp only [Matrix.mul_assoc]
      simp only [key]
      have : ∀ P Q R : Matrix (Fin n) (Fin n) ℂ, cinv * P * c * (cinv * Q * c) * (cinv * R * c) = cinv * (P * Q * R) * c := by
        intro P Q R
        have q : ∀ X : Matrix (Fin n) (Fin n) ℂ, c * (cinv * X) = X := fun X => by
          rw [← Matrix.mul_assoc, hc', Matrix.one_mul]
        simp only [Matrix.mul_assoc, q]
      rw [this, Matrix.trace_mul_cycle, hc', Matrix.one_mul]
  · intro n d A a ω μ ν x
    have cv : ∀ (a : Fin 4 → V → Fin d → ℂ) (μ ν : Fin 4) (x : V),
        curv (fun α y => Matrix.diagonal (a α y)) μ ν x = Matrix.diagonal (fun i => pDeriv4 μ (fun y => a ν y i) x - pDeriv4 ν (fun y => a μ y i) x) := by
      intro a μ ν x
      have dd : ∀ (μ ν : Fin 4), pDerivM μ (fun y => Matrix.diagonal (a ν y)) x = Matrix.diagonal (fun i => pDeriv4 μ (fun y => a ν y i) x) := by
        intro μ ν
        ext i j
        by_cases h : i = j
        · subst h; simp [pDerivM]
        · simp [pDerivM, h, pd_const]
      unfold curv
      rw [dd, dd, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h; simp; ring
      · simp [h]
    have c0 : ∀ (B : Fin 4 → V → Matrix (Fin d) (Fin d) ℂ) (x : V), (∀ a b, curv B a b x = 0) → chern4 B x = 0 := by
      intro B x h
      simp [chern4, h]
    refine ⟨?_, cv a μ ν x, ?_, ?_⟩
    · intro hc
      refine odd0 (Equiv.swap 1 2) (by decide) (fun σ => (A (σ 1) x * A (σ 2) x * A (σ 3) x).trace) (fun σ => ?_)
      have h3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h3]
      rw [hc (σ 2) (σ 1)]
    · intro ha hf
      rw [main1 _ x]
      · apply c0
        intro α β
        rw [cv]
        simp [hf α β]
      · intro α i j
        by_cases h : i = j
        · subst h; simpa using ha α i
        · simp [h, contDiff_const]
    · have s : ∀ α : Fin 4, Sm 2 (fun _ : V => Matrix.diagonal (ω α)) := fun α i j => contDiff_const
      have h0 : chern4 (fun α _ => Matrix.diagonal (ω α)) x = 0 := by
        apply c0
        intro α β
        rw [cv (fun α _ => ω α)]
        simp [pd_const]
      exact ⟨(main1 _ x s).trans h0, h0⟩
  · intro d
    refine ⟨sym_card d, alt_card d, ?_, ?_, ?_, ?_, ?_⟩
    · intro hd
      rw [sym_card]
      have : 2 ≤ d * (d+1) := Nat.mul_le_mul hd (by omega : 2 ≤ d + 1) |>.trans_eq' (by norm_num)
      omega
    · rw [alt_card]; decide
    · rw [alt_card]; decide
    · rw [sym_card]
    · rw [alt_card]; decide
