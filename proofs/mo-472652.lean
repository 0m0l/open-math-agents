import OMAStatements.S_mo_472652
import Mathlib

open OMA.S_mo_472652

private lemma hasDerivAt_slice {μ : Fin 4} {f : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s : ℝ => f (Function.update x μ s)) (pDeriv4 μ f x) (x μ) := by
  have hu : HasDerivAt (Function.update x μ) (Pi.single μ (1 : ℝ)) (x μ) := by
    refine hasDerivAt_pi.mpr fun k => ?_
    by_cases hk : k = μ
    · subst hk; simp only [Function.update_self, Pi.single_eq_same]; exact hasDerivAt_id _
    · simp only [Function.update_of_ne hk, Pi.single_eq_of_ne hk]; exact hasDerivAt_const _ _
  have hcomp : DifferentiableAt ℝ (fun s : ℝ => f (Function.update x μ s)) (x μ) := by
    have hf' : DifferentiableAt ℝ f (Function.update x μ (x μ)) := by simpa using hf
    exact (hf'.hasFDerivAt.comp_hasDerivAt (x μ) hu).differentiableAt
  exact hcomp.hasDerivAt

private lemma pDeriv4_add {μ : Fin 4} {f g : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pDeriv4 μ (fun y => f y + g y) x = pDeriv4 μ f x + pDeriv4 μ g x :=
  ((hasDerivAt_slice (μ := μ) hf).add (hasDerivAt_slice (μ := μ) hg)).deriv

private lemma pDeriv4_mul {μ : Fin 4} {f g : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pDeriv4 μ (fun y => f y * g y) x = pDeriv4 μ f x * g x + f x * pDeriv4 μ g x := by
  have h := (hasDerivAt_slice (μ := μ) hf).mul (hasDerivAt_slice (μ := μ) hg)
  have h' : HasDerivAt (fun s : ℝ => f (Function.update x μ s) * g (Function.update x μ s)) _ (x μ) := h
  simpa [pDeriv4, Function.update_eq_self] using h'.deriv

private lemma pDeriv4_const_mul {μ : Fin 4} (c : ℂ) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    pDeriv4 μ (fun y => c * f y) x = c * pDeriv4 μ f x := by
  simp only [pDeriv4, deriv_const_mul_field]

private lemma pDeriv4_const {μ : Fin 4} (c : ℂ) (x : Fin 4 → ℝ) :
    pDeriv4 μ (fun _ => c) x = 0 := by
  simp [pDeriv4]

private lemma pDeriv4_sum {ι : Type*} (s : Finset ι) {μ : Fin 4}
    {f : ι → (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    pDeriv4 μ (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, pDeriv4 μ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pDeriv4]
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, DifferentiableAt ℝ (f i) x := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsumd : DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x :=
      DifferentiableAt.fun_sum hfs
    simp only [Finset.sum_insert ha]
    rw [pDeriv4_add hfa hsumd, ih hfs]

private lemma pDeriv4_eq_fderiv {μ : Fin 4} {f : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    pDeriv4 μ f x = fderiv ℝ f x (Pi.single μ 1) := by
  have hu : HasDerivAt (Function.update x μ) (Pi.single μ (1 : ℝ)) (x μ) := by
    refine hasDerivAt_pi.mpr fun k => ?_
    by_cases hk : k = μ
    · subst hk; simp only [Function.update_self, Pi.single_eq_same]; exact hasDerivAt_id _
    · simp only [Function.update_of_ne hk, Pi.single_eq_of_ne hk]; exact hasDerivAt_const _ _
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x μ (x μ)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (x μ) hu).deriv

private lemma pDeriv4_comm {μ ν : Fin 4} {f : (Fin 4 → ℝ) → ℂ} (hf : ContDiff ℝ 2 f)
    (x : Fin 4 → ℝ) :
    pDeriv4 μ (pDeriv4 ν f) x = pDeriv4 ν (pDeriv4 μ f) x := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h1 : ∀ y, pDeriv4 ν f y = fderiv ℝ f y (Pi.single ν 1) := fun y => pDeriv4_eq_fderiv (hdf y)
  have h2 : ∀ y, pDeriv4 μ f y = fderiv ℝ f y (Pi.single μ 1) := fun y => pDeriv4_eq_fderiv (hdf y)
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have hev : ∀ (α : Fin 4) (e2 : Fin 4 → ℝ),
      pDeriv4 α (fun y => fderiv ℝ f y e2) x = fderiv ℝ (fderiv ℝ f) x (Pi.single α 1) e2 := by
    intro α e2
    have hcomp : HasFDerivAt (fun y => fderiv ℝ f y e2)
        ((ContinuousLinearMap.apply ℝ ℂ e2).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℂ e2).hasFDerivAt.comp x hdf2.hasFDerivAt
    rw [pDeriv4_eq_fderiv hcomp.differentiableAt, hcomp.fderiv]
    rfl
  have hsym := ((hf.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)).eq (Pi.single μ (1 : ℝ)) (Pi.single ν (1 : ℝ))
  rw [show pDeriv4 ν f = fun y => fderiv ℝ f y (Pi.single ν 1) from funext h1,
      show pDeriv4 μ f = fun y => fderiv ℝ f y (Pi.single μ 1) from funext h2]
  rw [hev μ (Pi.single ν 1), hev ν (Pi.single μ 1), hsym]

private lemma pDeriv4_contDiff_one {μ : Fin 4} {f : (Fin 4 → ℝ) → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (pDeriv4 μ f) := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have heq : pDeriv4 μ f = fun y => (ContinuousLinearMap.apply ℝ ℂ (Pi.single μ (1 : ℝ))) (fderiv ℝ f y) := by
    ext y; exact pDeriv4_eq_fderiv (hdf y)
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single μ (1 : ℝ))).contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))

private lemma pDerivM_mul {n : ℕ} {μ : Fin 4}
    {F G : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {x : Fin 4 → ℝ}
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x)
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x) :
    pDerivM μ (fun y => F y * G y) x = pDerivM μ F x * G x + F x * pDerivM μ G x := by
  ext i j
  simp only [pDerivM, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  have hsum := pDeriv4_sum Finset.univ (μ := μ) (f := fun k y => F y i k * G y k j) (x := x)
    (fun k _ => (hF i k).mul (hG k j))
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ => pDeriv4_mul (hF i k) (hG k j)

private lemma pDeriv4_trace {n : ℕ} {μ : Fin 4}
    {F : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {x : Fin 4 → ℝ}
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x) :
    pDeriv4 μ (fun y => (F y).trace) x = (pDerivM μ F x).trace := by
  simp only [Matrix.trace, Matrix.diag, pDerivM, Matrix.of_apply]
  exact pDeriv4_sum Finset.univ (fun i _ => hF i i)

private lemma pDerivM_const_mul {n : ℕ} {μ : Fin 4} (c : Matrix (Fin n) (Fin n) ℂ)
    {F : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {x : Fin 4 → ℝ}
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x) :
    pDerivM μ (fun y => c * F y) x = c * pDerivM μ F x := by
  have h := pDerivM_mul (μ := μ) (F := fun _ => c) (G := F) (fun _ _ => differentiableAt_const _) hF
  have hc : pDerivM μ (fun _ => c) x = 0 := by ext i j; simp [pDerivM, pDeriv4]
  rw [hc, Matrix.zero_mul, zero_add] at h
  exact h

private lemma pDerivM_mul_const {n : ℕ} {μ : Fin 4}
    {F : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ} (c : Matrix (Fin n) (Fin n) ℂ) {x : Fin 4 → ℝ}
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x) :
    pDerivM μ (fun y => F y * c) x = pDerivM μ F x * c := by
  have h := pDerivM_mul (μ := μ) (F := F) (G := fun _ => c) hF (fun _ _ => differentiableAt_const _)
  have hc : pDerivM μ (fun _ => c) x = 0 := by ext i j; simp [pDerivM, pDeriv4]
  rw [hc, Matrix.mul_zero, add_zero] at h
  exact h

private lemma pDerivM_comm {n : ℕ} {μ ν : Fin 4}
    {F : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hF : ∀ i j, ContDiff ℝ 2 (fun y => F y i j)) (x : Fin 4 → ℝ) :
    pDerivM μ (pDerivM ν F) x = pDerivM ν (pDerivM μ F) x := by
  ext i j; exact pDeriv4_comm (hF i j) x

private lemma sum_perm_swap_eq_zero {f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ}
    (τ : Equiv.Perm (Fin 4)) (hsgn : Equiv.Perm.sign τ = -1)
    (heq : ∀ σ : Equiv.Perm (Fin 4), f (σ (τ 0)) (σ (τ 1)) (σ (τ 2)) (σ (τ 3)) =
      f (σ 0) (σ 1) (σ 2) (σ 3)) :
    ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * f (σ 0) (σ 1) (σ 2) (σ 3) = 0 := by
  have h := Equiv.sum_comp (Equiv.mulRight τ)
    (fun σ : Equiv.Perm (Fin 4) => (Equiv.Perm.sign σ : ℂ) * f (σ 0) (σ 1) (σ 2) (σ 3))
  have hneg : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * f (σ 0) (σ 1) (σ 2) (σ 3) =
      -(∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * f (σ 0) (σ 1) (σ 2) (σ 3)) := by
    conv_rhs => rw [← h]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change (Equiv.Perm.sign σ : ℂ) * f (σ 0) (σ 1) (σ 2) (σ 3) =
      -((Equiv.Perm.sign (σ * τ) : ℂ) * f (σ (τ 0)) (σ (τ 1)) (σ (τ 2)) (σ (τ 3)))
    rw [map_mul, hsgn, heq σ]
    push_cast; ring
  have h2 : (2 : ℂ) * ∑ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℂ) * f (σ 0) (σ 1) (σ 2) (σ 3) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma sum_perm_relabel {f g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ}
    (τ : Equiv.Perm (Fin 4)) (hsgn : Equiv.Perm.sign τ = 1)
    (heq : ∀ σ : Equiv.Perm (Fin 4), f (σ (τ 0)) (σ (τ 1)) (σ (τ 2)) (σ (τ 3)) =
      g (σ 0) (σ 1) (σ 2) (σ 3)) :
    ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * f (σ 0) (σ 1) (σ 2) (σ 3) =
    ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * g (σ 0) (σ 1) (σ 2) (σ 3) := by
  have h := Equiv.sum_comp (Equiv.mulRight τ)
    (fun σ : Equiv.Perm (Fin 4) => (Equiv.Perm.sign σ : ℂ) * f (σ 0) (σ 1) (σ 2) (σ 3))
  rw [← h]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (Equiv.Perm.sign (σ * τ) : ℂ) * f (σ (τ 0)) (σ (τ 1)) (σ (τ 2)) (σ (τ 3)) = _
  rw [map_mul, hsgn, mul_one, heq σ]

private def permSwap01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
private def permSwap23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
private def permSwap02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
private def permSwap12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
private def permSwap0123 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
private def permCycle123 : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
private def permCycle132 : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 1 2
private def permCycle4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 2 3)

private lemma perm_signs :
    Equiv.Perm.sign permSwap01 = -1 ∧
    Equiv.Perm.sign permSwap23 = -1 ∧
    Equiv.Perm.sign permSwap02 = -1 ∧
    Equiv.Perm.sign permSwap12 = -1 ∧
    Equiv.Perm.sign permSwap0123 = 1 ∧
    Equiv.Perm.sign permCycle123 = 1 ∧
    Equiv.Perm.sign permCycle132 = 1 ∧
    Equiv.Perm.sign permCycle4 = -1 := by decide

private lemma perm_evals :
    (permSwap01 0 = 1 ∧ permSwap01 1 = 0 ∧ permSwap01 2 = 2 ∧ permSwap01 3 = 3) ∧
    (permSwap23 0 = 0 ∧ permSwap23 1 = 1 ∧ permSwap23 2 = 3 ∧ permSwap23 3 = 2) ∧
    (permSwap02 0 = 2 ∧ permSwap02 1 = 1 ∧ permSwap02 2 = 0 ∧ permSwap02 3 = 3) ∧
    (permSwap12 0 = 0 ∧ permSwap12 1 = 2 ∧ permSwap12 2 = 1 ∧ permSwap12 3 = 3) ∧
    (permSwap0123 0 = 2 ∧ permSwap0123 1 = 3 ∧ permSwap0123 2 = 0 ∧ permSwap0123 3 = 1) ∧
    (permCycle123 0 = 0 ∧ permCycle123 1 = 2 ∧ permCycle123 2 = 3 ∧ permCycle123 3 = 1) ∧
    (permCycle132 0 = 0 ∧ permCycle132 1 = 3 ∧ permCycle132 2 = 1 ∧ permCycle132 3 = 2) ∧
    (permCycle4 0 = 1 ∧ permCycle4 1 = 2 ∧ permCycle4 2 = 3 ∧ permCycle4 3 = 0) := by decide

private lemma alt_sum_curv_eq {n : ℕ}
    (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (x : Fin 4 → ℝ) :
    chern4 A x =
      (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
        (pDerivM (σ 0) (A (σ 1)) x * pDerivM (σ 2) (A (σ 3)) x).trace) +
      2 * (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
        (pDerivM (σ 0) (A (σ 1)) x * A (σ 2) x * A (σ 3) x).trace) := by
  have hs := perm_signs
  have he := perm_evals
  let D : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ := fun μ ν => pDerivM μ (A ν) x
  let Q : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ := fun μ ν => A μ x * A ν x
  have hcurv : ∀ μ ν, curv A μ ν x = (D μ ν - D ν μ) + (Q μ ν - Q ν μ) := fun μ ν => by
    simp only [curv, D, Q]; abel
  -- Helper: anti-symmetrize (0,1)
  have hanti01 : ∀ B : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ,
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * ((D (σ 0) (σ 1) - D (σ 1) (σ 0)) * B (σ 2) (σ 3)).trace =
      2 * ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * (D (σ 0) (σ 1) * B (σ 2) (σ 3)).trace := by
    intro B
    simp only [sub_mul, Matrix.trace_sub, mul_sub, Finset.sum_sub_distrib]
    have hsw := Equiv.sum_comp (Equiv.mulRight permSwap01)
      (fun σ : Equiv.Perm (Fin 4) => (Equiv.Perm.sign σ : ℂ) * (D (σ 1) (σ 0) * B (σ 2) (σ 3)).trace)
    have heq : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * (D (σ 1) (σ 0) * B (σ 2) (σ 3)).trace =
        -(∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * (D (σ 0) (σ 1) * B (σ 2) (σ 3)).trace) := by
      rw [← hsw, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change (Equiv.Perm.sign (σ * permSwap01) : ℂ) *
        (D (σ (permSwap01 1)) (σ (permSwap01 0)) * B (σ (permSwap01 2)) (σ (permSwap01 3))).trace = _
      rw [map_mul, hs.1, he.1.1, he.1.2.1, he.1.2.2.1, he.1.2.2.2]
      push_cast; ring
    rw [heq]; ring
  have hanti01Q : ∀ B : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ,
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * ((Q (σ 0) (σ 1) - Q (σ 1) (σ 0)) * B (σ 2) (σ 3)).trace =
      2 * ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * (Q (σ 0) (σ 1) * B (σ 2) (σ 3)).trace := by
    intro B
    simp only [sub_mul, Matrix.trace_sub, mul_sub, Finset.sum_sub_distrib]
    have hsw := Equiv.sum_comp (Equiv.mulRight permSwap01)
      (fun σ : Equiv.Perm (Fin 4) => (Equiv.Perm.sign σ : ℂ) * (Q (σ 1) (σ 0) * B (σ 2) (σ 3)).trace)
    have heq : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * (Q (σ 1) (σ 0) * B (σ 2) (σ 3)).trace =
        -(∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * (Q (σ 0) (σ 1) * B (σ 2) (σ 3)).trace) := by
      rw [← hsw, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change (Equiv.Perm.sign (σ * permSwap01) : ℂ) *
        (Q (σ (permSwap01 1)) (σ (permSwap01 0)) * B (σ (permSwap01 2)) (σ (permSwap01 3))).trace = _
      rw [map_mul, hs.1, he.1.1, he.1.2.1, he.1.2.2.1, he.1.2.2.2]
      push_cast; ring
    rw [heq]; ring
  have hanti23 : ∀ B : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ,
      ∀ C : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ,
      (∀ σ : Equiv.Perm (Fin 4), C (σ 3) (σ 2) = C (σ 3) (σ 2)) →
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * (B (σ 0) (σ 1) * (C (σ 2) (σ 3) - C (σ 3) (σ 2))).trace =
      2 * ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * (B (σ 0) (σ 1) * C (σ 2) (σ 3)).trace := by
    intro B C _
    simp only [mul_sub, Matrix.trace_sub, Finset.sum_sub_distrib]
    have hsw := Equiv.sum_comp (Equiv.mulRight permSwap23)
      (fun σ : Equiv.Perm (Fin 4) => (Equiv.Perm.sign σ : ℂ) * (B (σ 0) (σ 1) * C (σ 3) (σ 2)).trace)
    have heq : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * (B (σ 0) (σ 1) * C (σ 3) (σ 2)).trace =
        -(∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * (B (σ 0) (σ 1) * C (σ 2) (σ 3)).trace) := by
      rw [← hsw, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change (Equiv.Perm.sign (σ * permSwap23) : ℂ) *
        (B (σ (permSwap23 0)) (σ (permSwap23 1)) * C (σ (permSwap23 3)) (σ (permSwap23 2))).trace = _
      rw [map_mul, hs.2.1, he.2.1.1, he.2.1.2.1, he.2.1.2.2.1, he.2.1.2.2.2]
      push_cast; ring
    rw [heq]; ring
  have hQD : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * (Q (σ 0) (σ 1) * D (σ 2) (σ 3)).trace =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * (D (σ 0) (σ 1) * Q (σ 2) (σ 3)).trace := by
    exact sum_perm_relabel (f := fun a b c d => (Q a b * D c d).trace)
      (g := fun a b c d => (D a b * Q c d).trace) permSwap0123 hs.2.2.2.2.1 fun σ => by
        rw [he.2.2.2.2.1.1, he.2.2.2.2.1.2.1, he.2.2.2.2.1.2.2.1, he.2.2.2.2.1.2.2.2,
          Matrix.trace_mul_comm]
  have hQQ : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * (Q (σ 0) (σ 1) * Q (σ 2) (σ 3)).trace = 0 := by
    exact sum_perm_swap_eq_zero (f := fun a b c d => (Q a b * Q c d).trace) permCycle4 hs.2.2.2.2.2.2.2 fun σ => by
      rw [he.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.2.2]
      simp only [Q]
      rw [show A (σ 1) x * A (σ 2) x * (A (σ 3) x * A (σ 0) x) =
            (A (σ 1) x * A (σ 2) x * A (σ 3) x) * A (σ 0) x by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]
      congr 1; simp only [Matrix.mul_assoc]
  unfold chern4
  simp_rw [hcurv]
  simp only [add_mul, mul_add, Matrix.trace_add, Finset.sum_add_distrib]
  rw [hanti01 (fun a b => D a b - D b a), hanti01Q (fun a b => D a b - D b a),
      hanti01 (fun a b => Q a b - Q b a), hanti01Q (fun a b => Q a b - Q b a),
      hanti23 D D (fun _ => rfl), hanti23 D Q (fun _ => rfl),
      hanti23 Q D (fun _ => rfl), hanti23 Q Q (fun _ => rfl), hQD, hQQ]
  simp only [Q, D, ← Matrix.mul_assoc]
  ring

private lemma cs4Div_eq_chern4 {n : ℕ}
    (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (x : Fin 4 → ℝ)
    (hA : ∀ μ i j, ContDiff ℝ 2 (fun y => A μ y i j)) :
    cs4Div A x = chern4 A x := by
  have hAd : ∀ μ i j y, DifferentiableAt ℝ (fun z => A μ z i j) y :=
    fun μ i j y => (hA μ i j).differentiable (by norm_num) y
  have hpdA : ∀ μ ν i j, ContDiff ℝ 1 (fun y => pDerivM μ (A ν) y i j) :=
    fun μ ν i j => pDeriv4_contDiff_one (hA ν i j)
  have hpdAd : ∀ μ ν i j y, DifferentiableAt ℝ (fun z => pDerivM μ (A ν) z i j) y :=
    fun μ ν i j y => (hpdA μ ν i j).differentiable (by norm_num) y
  have hmuld : ∀ {F G : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ},
      (∀ i j, DifferentiableAt ℝ (fun z => F z i j) x) →
      (∀ i j, DifferentiableAt ℝ (fun z => G z i j) x) →
      ∀ i j, DifferentiableAt ℝ (fun z => (F z * G z) i j) x := by
    intro F G hF hG i j
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun m _ => (hF i m).mul (hG m j)
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      pDeriv4 (σ 0)
        (fun y => (A (σ 1) y * pDerivM (σ 2) (A (σ 3)) y +
          (2 / 3 : ℂ) • (A (σ 1) y * A (σ 2) y * A (σ 3) y)).trace) x =
      (pDerivM (σ 0) (A (σ 1)) x * pDerivM (σ 2) (A (σ 3)) x).trace +
      (A (σ 1) x * pDerivM (σ 0) (pDerivM (σ 2) (A (σ 3))) x).trace +
      (2 / 3 : ℂ) * (
        (pDerivM (σ 0) (A (σ 1)) x * A (σ 2) x * A (σ 3) x).trace +
        (A (σ 1) x * pDerivM (σ 0) (A (σ 2)) x * A (σ 3) x).trace +
        (A (σ 1) x * A (σ 2) x * pDerivM (σ 0) (A (σ 3)) x).trace) := by
    intro σ
    have h1d := hmuld (hAd (σ 1) · · x) (hpdAd (σ 2) (σ 3) · · x)
    have h2d := hmuld (hmuld (hAd (σ 1) · · x) (hAd (σ 2) · · x)) (hAd (σ 3) · · x)
    have htr1 : DifferentiableAt ℝ (fun y => (A (σ 1) y * pDerivM (σ 2) (A (σ 3)) y).trace) x :=
      DifferentiableAt.fun_sum fun i _ => h1d i i
    have htr2 : DifferentiableAt ℝ (fun y => (A (σ 1) y * A (σ 2) y * A (σ 3) y).trace) x :=
      DifferentiableAt.fun_sum fun i _ => h2d i i
    have hsplit : (fun y => (A (σ 1) y * pDerivM (σ 2) (A (σ 3)) y +
        (2 / 3 : ℂ) • (A (σ 1) y * A (σ 2) y * A (σ 3) y)).trace) =
        fun y => (A (σ 1) y * pDerivM (σ 2) (A (σ 3)) y).trace +
          (2 / 3 : ℂ) * (A (σ 1) y * A (σ 2) y * A (σ 3) y).trace := by
      ext y; simp [Matrix.trace_add, Matrix.trace_smul]
    rw [hsplit, pDeriv4_add htr1 (htr2.const_mul _), pDeriv4_const_mul,
        pDeriv4_trace h1d, pDeriv4_trace h2d,
        pDerivM_mul (hAd (σ 1) · · x) (hpdAd (σ 2) (σ 3) · · x),
        pDerivM_mul (hmuld (hAd (σ 1) · · x) (hAd (σ 2) · · x)) (hAd (σ 3) · · x),
        pDerivM_mul (hAd (σ 1) · · x) (hAd (σ 2) · · x)]
    simp only [add_mul, Matrix.trace_add]
  have hclair : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
      (A (σ 1) x * pDerivM (σ 0) (pDerivM (σ 2) (A (σ 3))) x).trace = 0 :=
    sum_perm_swap_eq_zero
      (f := fun a b c d => (A b x * pDerivM a (pDerivM c (A d)) x).trace)
      permSwap02 perm_signs.2.2.1 fun σ => by
        rw [perm_evals.2.2.1.1, perm_evals.2.2.1.2.1, perm_evals.2.2.1.2.2.1, perm_evals.2.2.1.2.2.2,
          pDerivM_comm (hA (σ 3) · ·) x]
  have hcyc1 : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
      (A (σ 1) x * pDerivM (σ 0) (A (σ 2)) x * A (σ 3) x).trace =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
      (pDerivM (σ 0) (A (σ 1)) x * A (σ 2) x * A (σ 3) x).trace :=
    sum_perm_relabel
      (f := fun a b c d => (A b x * pDerivM a (A c) x * A d x).trace)
      (g := fun a b c d => (pDerivM a (A b) x * A c x * A d x).trace)
      permCycle132 perm_signs.2.2.2.2.2.2.1 fun σ => by
        rw [perm_evals.2.2.2.2.2.2.1.1, perm_evals.2.2.2.2.2.2.1.2.1,
            perm_evals.2.2.2.2.2.2.1.2.2.1, perm_evals.2.2.2.2.2.2.1.2.2.2,
            Matrix.trace_mul_comm (A (σ 3) x * pDerivM (σ 0) (A (σ 1)) x) (A (σ 2) x),
            show A (σ 2) x * (A (σ 3) x * pDerivM (σ 0) (A (σ 1)) x) =
              (A (σ 2) x * A (σ 3) x) * pDerivM (σ 0) (A (σ 1)) x by simp [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
  have hcyc2 : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
      (A (σ 1) x * A (σ 2) x * pDerivM (σ 0) (A (σ 3)) x).trace =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
      (pDerivM (σ 0) (A (σ 1)) x * A (σ 2) x * A (σ 3) x).trace :=
    sum_perm_relabel
      (f := fun a b c d => (A b x * A c x * pDerivM a (A d) x).trace)
      (g := fun a b c d => (pDerivM a (A b) x * A c x * A d x).trace)
      permCycle123 perm_signs.2.2.2.2.2.1 fun σ => by
        rw [perm_evals.2.2.2.2.2.1.1, perm_evals.2.2.2.2.2.1.2.1,
            perm_evals.2.2.2.2.2.1.2.2.1, perm_evals.2.2.2.2.2.1.2.2.2,
            Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
  unfold cs4Div
  simp_rw [hterm]
  simp only [mul_add, Finset.sum_add_distrib]
  have hpull : (∑ σ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign σ : ℂ) * ((2 / 3 : ℂ) * (pDerivM (σ 0) (A (σ 1)) x * A (σ 2) x * A (σ 3) x).trace)) +
      (∑ σ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign σ : ℂ) * ((2 / 3 : ℂ) * (A (σ 1) x * pDerivM (σ 0) (A (σ 2)) x * A (σ 3) x).trace)) +
      (∑ σ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign σ : ℂ) * ((2 / 3 : ℂ) * (A (σ 1) x * A (σ 2) x * pDerivM (σ 0) (A (σ 3)) x).trace)) =
      (2 / 3 : ℂ) * (
        (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
          (pDerivM (σ 0) (A (σ 1)) x * A (σ 2) x * A (σ 3) x).trace) +
        (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
          (A (σ 1) x * pDerivM (σ 0) (A (σ 2)) x * A (σ 3) x).trace) +
        (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
          (A (σ 1) x * A (σ 2) x * pDerivM (σ 0) (A (σ 3)) x).trace)) := by
    simp_rw [show ∀ (a b : ℂ), a * ((2 / 3 : ℂ) * b) = (2 / 3 : ℂ) * (a * b) by intro a b; ring,
      ← Finset.mul_sum]
    ring
  rw [hclair, add_zero, hpull, hcyc1, hcyc2, alt_sum_curv_eq A x]
  ring

private lemma matrix_mul_eq_one_symm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (h : A * B = 1) :
    B * A = 1 := by
  have hd : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have hB : IsUnit B.det := isUnit_iff_exists_inv'.mpr ⟨A.det, hd⟩
  have hinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
  have hAB : A = B⁻¹ :=
    calc A = A * (B * B⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = (A * B) * B⁻¹ := by rw [Matrix.mul_assoc]
      _ = B⁻¹ := by rw [h, Matrix.one_mul]
  rwa [hAB]

theorem OMA.solution : type_of% @OMA.S_mo_472652.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Non-abelian Chern-Simons transgression d CS = (1/4) tr(F wedge F) and level scaling
    intro n A x k hA
    have hmain := cs4Div_eq_chern4 A x hA
    exact ⟨hmain, by rw [hmain]⟩
  · -- (2) Maurer-Cartan flatness, WZW closedness, and bi-invariance
    intro n g h c cinv μ ν x hg hh hhg hc
    have hgd : ∀ i j y, DifferentiableAt ℝ (fun z => g z i j) y :=
      fun i j y => (hg i j).differentiable (by norm_num) y
    have hhd : ∀ i j y, DifferentiableAt ℝ (fun z => h z i j) y :=
      fun i j y => (hh i j).differentiable (by norm_num) y
    have hgh : ∀ y, g y * h y = 1 := fun y => matrix_mul_eq_one_symm (hhg y)
    have hcc : c * cinv = 1 := matrix_mul_eq_one_symm hc
    have hdh : ∀ α y, pDerivM α h y = -(h y * pDerivM α g y * h y) := by
      intro α y
      have h0 : pDerivM α (fun z => h z * g z) y = 0 := by
        have : (fun z => h z * g z) = fun _ => (1 : Matrix (Fin n) (Fin n) ℂ) := funext hhg
        rw [this]; ext i j; simp [pDerivM, pDeriv4]
      rw [pDerivM_mul (hhd · · y) (hgd · · y)] at h0
      have h1 : pDerivM α h y * g y = -(h y * pDerivM α g y) := eq_neg_of_add_eq_zero_left h0
      calc pDerivM α h y = pDerivM α h y * (g y * h y) := by rw [hgh y, Matrix.mul_one]
        _ = (pDerivM α h y * g y) * h y := by rw [Matrix.mul_assoc]
        _ = -(h y * pDerivM α g y) * h y := by rw [h1]
        _ = -(h y * pDerivM α g y * h y) := by simp
    have hd_mc : ∀ α β y, pDerivM α (mcForm g h β) y =
        -(mcForm g h α y * mcForm g h β y) + h y * pDerivM α (pDerivM β g) y := by
      intro α β y
      have hpd_gd : ∀ i j, DifferentiableAt ℝ (fun z => pDerivM β g z i j) y :=
        fun i j => (pDeriv4_contDiff_one (hg i j)).differentiable (by norm_num) y
      change pDerivM α (fun z => h z * pDerivM β g z) y = _
      rw [pDerivM_mul (hhd · · y) hpd_gd, hdh α y]
      simp only [mcForm, neg_mul, Matrix.mul_assoc]
    have hflat : ∀ α β y, curv (mcForm g h) α β y = 0 := by
      intro α β y
      simp only [curv, hd_mc α β y, hd_mc β α y, pDerivM_comm hg y]
      abel
    have hmc_d : ∀ α i j, DifferentiableAt ℝ (fun y => mcForm g h α y i j) x := by
      intro α i j
      simp only [mcForm, Matrix.mul_apply]
      refine DifferentiableAt.fun_sum fun m _ => ?_
      exact (hhd i m x).mul ((pDeriv4_contDiff_one (hg m j)).differentiable (by norm_num) x)
    have hmuld : ∀ {F G : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ},
        (∀ i j, DifferentiableAt ℝ (fun z => F z i j) x) →
        (∀ i j, DifferentiableAt ℝ (fun z => G z i j) x) →
        ∀ i j, DifferentiableAt ℝ (fun z => (F z * G z) i j) x := by
      intro F G hF hG i j
      simp only [Matrix.mul_apply]
      exact DifferentiableAt.fun_sum fun m _ => (hF i m).mul (hG m j)
    refine ⟨hflat μ ν x, ?_, ?_, ?_⟩
    · -- Closedness of WZW 3-form: wzw4Div g h x = 0
      unfold wzw4Div
      have hstep : ∀ σ : Equiv.Perm (Fin 4),
          pDeriv4 (σ 0) (fun y => -(1 / 3 : ℂ) *
            (mcForm g h (σ 1) y * mcForm g h (σ 2) y * mcForm g h (σ 3) y).trace) x =
          -(1 / 3 : ℂ) * (
            (pDerivM (σ 0) (mcForm g h (σ 1)) x * mcForm g h (σ 2) x * mcForm g h (σ 3) x).trace +
            (mcForm g h (σ 1) x * pDerivM (σ 0) (mcForm g h (σ 2)) x * mcForm g h (σ 3) x).trace +
            (mcForm g h (σ 1) x * mcForm g h (σ 2) x * pDerivM (σ 0) (mcForm g h (σ 3)) x).trace) := by
        intro σ
        rw [pDeriv4_const_mul,
            pDeriv4_trace (hmuld (hmuld (hmc_d (σ 1)) (hmc_d (σ 2))) (hmc_d (σ 3))),
            pDerivM_mul (hmuld (hmc_d (σ 1)) (hmc_d (σ 2))) (hmc_d (σ 3)),
            pDerivM_mul (hmc_d (σ 1)) (hmc_d (σ 2))]
        simp only [add_mul, Matrix.trace_add]
      simp_rw [hstep]
      have hpull : ∑ σ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℂ) * (-(1 / 3 : ℂ) * (
            (pDerivM (σ 0) (mcForm g h (σ 1)) x * mcForm g h (σ 2) x * mcForm g h (σ 3) x).trace +
            (mcForm g h (σ 1) x * pDerivM (σ 0) (mcForm g h (σ 2)) x * mcForm g h (σ 3) x).trace +
            (mcForm g h (σ 1) x * mcForm g h (σ 2) x * pDerivM (σ 0) (mcForm g h (σ 3)) x).trace)) =
          -(1 / 3 : ℂ) * (
            (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
              (pDerivM (σ 0) (mcForm g h (σ 1)) x * mcForm g h (σ 2) x * mcForm g h (σ 3) x).trace) +
            (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
              (mcForm g h (σ 1) x * pDerivM (σ 0) (mcForm g h (σ 2)) x * mcForm g h (σ 3) x).trace) +
            (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
              (mcForm g h (σ 1) x * mcForm g h (σ 2) x * pDerivM (σ 0) (mcForm g h (σ 3)) x).trace)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring
      have hcyc1 : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
          (mcForm g h (σ 1) x * pDerivM (σ 0) (mcForm g h (σ 2)) x * mcForm g h (σ 3) x).trace =
          ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
          (pDerivM (σ 0) (mcForm g h (σ 1)) x * mcForm g h (σ 2) x * mcForm g h (σ 3) x).trace :=
        sum_perm_relabel
          (f := fun a b c d => (mcForm g h b x * pDerivM a (mcForm g h c) x * mcForm g h d x).trace)
          (g := fun a b c d => (pDerivM a (mcForm g h b) x * mcForm g h c x * mcForm g h d x).trace)
          permCycle132 perm_signs.2.2.2.2.2.2.1 fun σ => by
          rw [perm_evals.2.2.2.2.2.2.1.1, perm_evals.2.2.2.2.2.2.1.2.1,
              perm_evals.2.2.2.2.2.2.1.2.2.1, perm_evals.2.2.2.2.2.2.1.2.2.2,
              Matrix.trace_mul_comm (mcForm g h (σ 3) x * pDerivM (σ 0) (mcForm g h (σ 1)) x)
                (mcForm g h (σ 2) x),
              show mcForm g h (σ 2) x * (mcForm g h (σ 3) x * pDerivM (σ 0) (mcForm g h (σ 1)) x) =
                (mcForm g h (σ 2) x * mcForm g h (σ 3) x) * pDerivM (σ 0) (mcForm g h (σ 1)) x by
                simp [Matrix.mul_assoc],
              Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      have hcyc2 : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
          (mcForm g h (σ 1) x * mcForm g h (σ 2) x * pDerivM (σ 0) (mcForm g h (σ 3)) x).trace =
          ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
          (pDerivM (σ 0) (mcForm g h (σ 1)) x * mcForm g h (σ 2) x * mcForm g h (σ 3) x).trace :=
        sum_perm_relabel
          (f := fun a b c d => (mcForm g h b x * mcForm g h c x * pDerivM a (mcForm g h d) x).trace)
          (g := fun a b c d => (pDerivM a (mcForm g h b) x * mcForm g h c x * mcForm g h d x).trace)
          permCycle123 perm_signs.2.2.2.2.2.1 fun σ => by
          rw [perm_evals.2.2.2.2.2.1.1, perm_evals.2.2.2.2.2.1.2.1,
              perm_evals.2.2.2.2.2.1.2.2.1, perm_evals.2.2.2.2.2.1.2.2.2,
              Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      have hzero : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
          (pDerivM (σ 0) (mcForm g h (σ 1)) x * mcForm g h (σ 2) x * mcForm g h (σ 3) x).trace = 0 := by
        simp_rw [hd_mc _ _ x]
        simp only [add_mul, Matrix.trace_add, neg_mul, Matrix.trace_neg, mul_add, mul_neg,
          Finset.sum_add_distrib, Finset.sum_neg_distrib]
        have h4 : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
            (mcForm g h (σ 0) x * mcForm g h (σ 1) x * mcForm g h (σ 2) x * mcForm g h (σ 3) x).trace = 0 :=
          sum_perm_swap_eq_zero
            (f := fun a b c d => (mcForm g h a x * mcForm g h b x * mcForm g h c x * mcForm g h d x).trace)
            permCycle4 perm_signs.2.2.2.2.2.2.2 fun σ => by
            rw [perm_evals.2.2.2.2.2.2.2.1, perm_evals.2.2.2.2.2.2.2.2.1,
                perm_evals.2.2.2.2.2.2.2.2.2.1, perm_evals.2.2.2.2.2.2.2.2.2.2,
                Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
        have hc01 : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
            (h x * pDerivM (σ 0) (pDerivM (σ 1) g) x * mcForm g h (σ 2) x * mcForm g h (σ 3) x).trace = 0 :=
          sum_perm_swap_eq_zero
            (f := fun a b c d => (h x * pDerivM a (pDerivM b g) x * mcForm g h c x * mcForm g h d x).trace)
            permSwap01 perm_signs.1 fun σ => by
            rw [perm_evals.1.1, perm_evals.1.2.1, perm_evals.1.2.2.1, perm_evals.1.2.2.2,
              pDerivM_comm hg x]
        rw [h4, hc01]; ring
      rw [hpull, hcyc1, hcyc2, hzero]; ring
    · -- Left invariance
      simp only [mcForm, pDerivM_const_mul c (hgd · · x)]
      rw [Matrix.mul_assoc (h x) cinv, ← Matrix.mul_assoc cinv c, hc, Matrix.one_mul]
    · -- Right invariance of WZW trace
      intro ρ σ
      have hr : ∀ α, mcForm (fun y => g y * c) (fun y => cinv * h y) α x =
          cinv * mcForm g h α x * c := fun α => by
        simp only [mcForm, pDerivM_mul_const c (hgd · · x), Matrix.mul_assoc]
      rw [hr ν, hr ρ, hr σ]
      have hprod : (cinv * mcForm g h ν x * c) * (cinv * mcForm g h ρ x * c) *
          (cinv * mcForm g h σ x * c) =
          cinv * (mcForm g h ν x * mcForm g h ρ x * mcForm g h σ x) * c := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc c cinv, hcc, Matrix.one_mul]
      rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hcc, Matrix.one_mul]
  · -- (3) Abelian cubic vanishing, diagonal U(1)^d curvature & flat/constant vanishing
    intro n d A a ω μ ν x
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hcomm
      exact sum_perm_swap_eq_zero
        (f := fun _ b c d => (A b x * A c x * A d x).trace)
        permSwap12 perm_signs.2.2.2.1 fun σ => by
        rw [perm_evals.2.2.2.1.2.1,
            perm_evals.2.2.2.1.2.2.1, perm_evals.2.2.2.1.2.2.2,
            hcomm (σ 2) (σ 1)]
    · ext i j
      simp only [curv, pDerivM, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, pDeriv4]; ring
      · simp only [hij, ↓reduceIte, pDeriv4_const]; ring
    · intro ha hflat
      have hA_cd : ∀ α i j, ContDiff ℝ 2 (fun y => Matrix.diagonal (a α y) i j) := by
        intro α i j; by_cases hij : i = j
        · subst hij; simpa [Matrix.diagonal_apply] using ha α i
        · simpa [Matrix.diagonal_apply, hij] using contDiff_const
      have hcurv0 : ∀ α β y, curv (fun γ z => Matrix.diagonal (a γ z)) α β y = 0 := by
        intro α β y; ext i j
        simp only [curv, pDerivM, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, hflat α β i y]; ring
        · simp only [hij, ↓reduceIte, pDeriv4_const]; ring
      rw [cs4Div_eq_chern4 (fun α y => Matrix.diagonal (a α y)) x hA_cd]
      unfold chern4; simp [hcurv0]
    · refine ⟨?_, ?_⟩
      · have hp0 : ∀ α β, pDerivM α (fun _ : Fin 4 → ℝ => Matrix.diagonal (ω β)) = fun _ => 0 := by
          intro α β; ext z i j; simp [pDerivM, pDeriv4]
        unfold cs4Div; simp [hp0, pDeriv4]
      · unfold chern4
        have hc0 : ∀ α β, curv (fun γ _ => Matrix.diagonal (ω γ)) α β x = 0 := by
          intro α β; ext i j
          simp only [curv, pDerivM, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
            Matrix.diagonal_mul_diagonal, pDeriv4_const, Matrix.zero_apply]
          ring_nf; simp [Matrix.diagonal_apply, mul_comm]
        simp [hc0]
  · -- (4) Sym^2 vs Alt^3 rank counts for U(1)^d
    intro d
    have hsym : sym2Card d = d * (d + 1) / 2 := by
      unfold sym2Card
      induction d with
      | zero => simp
      | succ m ih =>
        have hbij : (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) => p.1 ≤ p.2).card =
            (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≤ p.2).card + (m + 1) := by
          let S := Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) => p.1 ≤ p.2
          let A := S.filter fun p => p.2.val < m
          let B := S.filter fun p => p.2.val = m
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
          have hunion : S = A ∪ B := by
            ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hp; refine if hlt : p.2.val < m then Or.inl ⟨hp, hlt⟩ else Or.inr ⟨hp, by omega⟩
            · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
          have hA : A.card = (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≤ p.2).card := by
            refine Finset.card_bij
              (fun p hp => (⟨p.1.val, by
                simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                exact lt_of_le_of_lt hp.1 hp.2⟩,
                ⟨p.2.val, by
                simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                exact hp.2⟩)) ?_ ?_ ?_
            · intro p hp
              simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              exact hp.1
            · intro p₁ hp₁ p₂ hp₂ h
              simp only [Prod.mk.injEq, Fin.mk.injEq] at h
              exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
            · intro q hq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
              refine ⟨(q.1.castSucc, q.2.castSucc), ?_, ?_⟩
              · simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
                exact ⟨hq, q.2.isLt⟩
              · ext <;> simp
          have hB : B.card = m + 1 := by
            trans (Finset.univ : Finset (Fin (m + 1))).card
            · refine Finset.card_bij (fun (p : Fin (m + 1) × Fin (m + 1)) _ => p.1) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro p₁ hp₁ p₂ hp₂ h
                simp only [B, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
                exact Prod.ext h (Fin.ext (by omega))
              · intro i _
                refine ⟨(i, Fin.last m), ?_, rfl⟩
                simp only [B, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
                exact ⟨Fin.le_last i, trivial⟩
            · simp
          have : S.card = A.card + B.card := by rw [hunion, Finset.card_union_of_disjoint hdisj]
          rw [this, hA, hB]
        rw [hbij, ih]
        have heven : 2 ∣ m * (m + 1) := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.even_mul_succ_self m))
        rcases heven with ⟨q, hq⟩
        rw [show (m + 1) * (m + 1 + 1) = 2 * q + 2 * (m + 1) by linarith, hq]
        omega
    have halt : alt3Card d = Nat.choose d 3 := by
      unfold alt3Card
      rw [show d.choose 3 = (Finset.powersetCard 3 (Finset.univ : Finset (Fin d))).card by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
      refine Finset.card_bij
        (fun t _ => ({t.1, t.2.1, t.2.2} : Finset (Fin d))) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
        have h12 : t.1 ≠ t.2.1 := ne_of_lt ht.1
        have h13 : t.1 ≠ t.2.2 := ne_of_lt (lt_trans ht.1 ht.2)
        have h23 : t.2.1 ≠ t.2.2 := ne_of_lt ht.2
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at ht₁ ht₂
        have hmem1 : ∀ x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin d)),
            x = t₂.1 ∨ x = t₂.2.1 ∨ x = t₂.2.2 := fun x hx => by
          rw [heq] at hx; simpa using hx
        have hmem2 : ∀ x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset (Fin d)),
            x = t₁.1 ∨ x = t₁.2.1 ∨ x = t₁.2.2 := fun x hx => by
          rw [← heq] at hx; simpa using hx
        have a1 := hmem1 t₁.1 (by simp); have a2 := hmem1 t₁.2.1 (by simp); have a3 := hmem1 t₁.2.2 (by simp)
        have b1 := hmem2 t₂.1 (by simp); have b2 := hmem2 t₂.2.1 (by simp); have b3 := hmem2 t₂.2.2 (by simp)
        have e1 : t₁.1 = t₂.1 := by
          apply Fin.ext
          rcases a1 with h | h | h <;> rcases b1 with h' | h' | h' <;>
            (have := congrArg Fin.val h; have := congrArg Fin.val h'; omega)
        have e3 : t₁.2.2 = t₂.2.2 := by
          apply Fin.ext
          rcases a3 with h | h | h <;> rcases b3 with h' | h' | h' <;>
            (have := congrArg Fin.val h; have := congrArg Fin.val h'; omega)
        have e2 : t₁.2.1 = t₂.2.1 := by
          apply Fin.ext
          have v1 := congrArg Fin.val e1; have v3 := congrArg Fin.val e3
          rcases a2 with h | h | h <;> (have := congrArg Fin.val h; omega)
        exact Prod.ext e1 (Prod.ext e2 e3)
      · intro s hs
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
        have hlen : (s.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort, hs]
        have hpw : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
        have hnd : (s.sort (· ≤ ·)).Nodup := s.sort_nodup (· ≤ ·)
        have hmem : ∀ x : Fin d, x ∈ s ↔ x ∈ s.sort (· ≤ ·) := fun x => (s.mem_sort (· ≤ ·)).symm
        cases hl : s.sort (· ≤ ·) with
        | nil => simp [hl] at hlen
        | cons a t1 =>
          cases t1 with
          | nil => simp [hl] at hlen
          | cons b t2 =>
            cases t2 with
            | nil => simp [hl] at hlen
            | cons c t3 =>
              cases t3 with
              | cons e t4 => simp [hl] at hlen
              | nil =>
                rw [hl] at hpw hnd hmem
                have hab_le : a ≤ b := (List.pairwise_cons.mp hpw).1 b (by simp)
                have hbc_le : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c (by simp)
                have hab_ne : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
                have hbc_ne : b ≠ c := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h])
                refine ⟨(a, b, c), by simp [lt_of_le_of_ne hab_le hab_ne, lt_of_le_of_ne hbc_le hbc_ne], ?_⟩
                ext x; simpa using (hmem x).symm
    refine ⟨hsym, halt, ?_, by decide, by decide, by decide, by decide⟩
    intro hd
    rw [hsym]
    have : 2 ≤ d * (d + 1) := by nlinarith
    omega
