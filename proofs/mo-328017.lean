import OMAStatements.S_mo_328017
import Mathlib

namespace OMA_H_S
open OMA.S_mo_328017

variable {d : ℕ}

noncomputable def D (j : Fin d) (f : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun x => fderiv ℝ f x (Pi.single j 1)

lemma pD (j : Fin d) (f : (Fin d → ℝ) → ℝ) (hf : Differentiable ℝ f) : pDeriv d j f = D j f := by
  funext x
  have h1 : HasDerivAt (Function.update x j) (Pi.single j 1) (x j) := hasDerivAt_update x j (x j)
  have h2 : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self]; exact (hf x).hasFDerivAt
  exact (h2.comp_hasDerivAt (x j) h1).deriv

lemma cD {n m : ℕ} (j : Fin d) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ n f) (h : m + 1 ≤ n) :
    ContDiff ℝ m (D j f) := by
  have : ContDiff ℝ m (fderiv ℝ f) := hf.fderiv_right (by exact_mod_cast h)
  exact this.clm_apply contDiff_const

lemma df {n : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ n f) (h : 1 ≤ n) : Differentiable ℝ f :=
  hf.differentiable (by
    have : n ≠ 0 := by omega
    exact_mod_cast this)

lemma comm (i j : Fin d) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) : D i (D j f) = D j (D i f) := by
  funext x
  have hs : IsSymmSndFDerivAt ℝ f x := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have key : ∀ v w : Fin d → ℝ, fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fderiv ℝ f) x v w := by
    intro v w
    rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
    simp
  unfold D
  rw [key, key]
  exact hs _ _

lemma Dadd (j : Fin d) {f g : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    D j (fun x => f x + g x) = fun x => D j f x + D j g x := by
  funext x; simp [D, fderiv_fun_add (hf x) (hg x)]
lemma Dsub (j : Fin d) {f g : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    D j (fun x => f x - g x) = fun x => D j f x - D j g x := by
  funext x; simp [D, fderiv_fun_sub (hf x) (hg x)]
lemma Dneg (j : Fin d) (f : (Fin d → ℝ) → ℝ) :
    D j (fun x => -f x) = fun x => -D j f x := by
  funext x; simp [D, fderiv_fun_neg]
lemma Dcm (j : Fin d) (c : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) :
    D j (fun x => c * f x) = fun x => c * D j f x := by
  funext x; simp [D, fderiv_const_mul (hf x)]

end OMA_H_S

open OMA.S_mo_328017 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_328017.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ x ν a b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have d0 := df (cD 0 h (m := 1) (by norm_num)) le_rfl
      have d1 := df (cD 1 h (m := 1) (by norm_num)) le_rfl
      have e := df h (by norm_num)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [airyMat, pD, e, d0, d1, comm 0 1 h]
    · intro h i
      have h2 : ContDiff ℝ 2 φ := h.of_le (by norm_num)
      have e := df h (by norm_num)
      have c0 := cD 0 h (m := 2) (by norm_num)
      have c1 := cD 1 h (m := 2) (by norm_num)
      have d0 := df c0 (by norm_num)
      have d1 := df c1 (by norm_num)
      have d00 := df (cD 0 c0 (m := 1) (by norm_num)) le_rfl
      have d01 := df (cD 0 c1 (m := 1) (by norm_num)) le_rfl
      have d10 := df (cD 1 c0 (m := 1) (by norm_num)) le_rfl
      have d11 := df (cD 1 c1 (m := 1) (by norm_num)) le_rfl
      have n01 : Differentiable ℝ (fun y => -D 0 (D 1 φ) y) := d01.neg
      have n10 : Differentiable ℝ (fun y => -D 1 (D 0 φ) y) := d10.neg
      fin_cases i
      · simp [Fin.sum_univ_two, airyMat, pD, e, d0, d1, d11, n01, Dneg]
        rw [comm 1 0 c1]; ring
      · simp [Fin.sum_univ_two, airyMat, pD, e, d0, d1, d00, n10, Dneg]
        rw [comm 0 1 c0]; ring
    · simp [Matrix.trace_fin_two, airyMat, lap, Fin.sum_univ_two, add_comm]
    · intro h
      have d0 := df (cD 0 h (m := 1) (by norm_num)) le_rfl
      have d1 := df (cD 1 h (m := 1) (by norm_num)) le_rfl
      have e := df h (by norm_num)
      simp [Matrix.det_fin_two, airyMat, pD, e, d0, d1, comm 1 0 h]; ring
    · intro h
      have e := df h le_rfl
      have key : ∀ j : Fin 2, pDeriv 2 j (fun y => φ y + (a + ∑ j : Fin 2, b j * y j))
          = fun y => pDeriv 2 j φ y + b j := by
        intro j
        funext y
        have h1 : HasDerivAt (Function.update y j) (Pi.single j 1) (y j) := hasDerivAt_update y j (y j)
        have h2 : HasDerivAt (fun s => φ (Function.update y j s)) (D j φ y) (y j) := by
          have h3 : HasFDerivAt φ (fderiv ℝ φ y) (Function.update y j (y j)) := by
            rw [Function.update_eq_self]; exact (e y).hasFDerivAt
          exact h3.comp_hasDerivAt (y j) h1
        have h4 : HasDerivAt (fun s => a + ∑ k : Fin 2, b k * Function.update y j s k)
            (∑ k : Fin 2, b k * (Pi.single j (1:ℝ) : Fin 2 → ℝ) k) (y j) :=
          (HasDerivAt.fun_sum fun k _ => (hasDerivAt_pi.1 h1 k).const_mul (b k)).const_add a
        have h5 := (h2.fun_add h4).deriv
        unfold pDeriv
        rw [h5, h2.deriv]
        simp [Pi.single_apply]
      have key2 : ∀ i j : Fin 2, pDeriv 2 i (pDeriv 2 j (fun y => φ y + (a + ∑ j : Fin 2, b j * y j)))
          = pDeriv 2 i (pDeriv 2 j φ) := by
        intro i j
        rw [key]
        funext y
        unfold pDeriv
        exact deriv_add_const (b j)
      unfold airyMat
      simp only [key2]
    · intro h
      have e := df h (by norm_num)
      have c0 := cD 0 h (m := 3) (by norm_num)
      have c1 := cD 1 h (m := 3) (by norm_num)
      have d0 := df c0 (by norm_num)
      have d1 := df c1 (by norm_num)
      have c00 := cD 0 c0 (m := 2) (by norm_num)
      have c01 := cD 0 c1 (m := 2) (by norm_num)
      have c11 := cD 1 c1 (m := 2) (by norm_num)
      have d00 := df c00 (by norm_num)
      have d01 := df c01 (by norm_num)
      have d11 := df c11 (by norm_num)
      have s : D 1 (D 0 φ) = D 0 (D 1 φ) := comm 1 0 (h.of_le (by norm_num))
      have h00 : (fun y => hookeStrain ν (airyMat φ y) 0 0)
          = fun y => (1+ν) * D 1 (D 1 φ) y - ν * (D 0 (D 0 φ) y + D 1 (D 1 φ) y) := by
        funext y; simp [hookeStrain, Matrix.trace_fin_two, airyMat, pD, e, d0, d1] <;> (try ring_nf) <;> (try simp)
      have h11 : (fun y => hookeStrain ν (airyMat φ y) 1 1)
          = fun y => (1+ν) * D 0 (D 0 φ) y - ν * (D 0 (D 0 φ) y + D 1 (D 1 φ) y) := by
        funext y; simp [hookeStrain, Matrix.trace_fin_two, airyMat, pD, e, d0, d1] <;> (try ring_nf) <;> (try simp)
      have h01 : (fun y => hookeStrain ν (airyMat φ y) 0 1)
          = fun y => (1+ν) * -D 0 (D 1 φ) y := by
        funext y; simp [hookeStrain, airyMat, pD, e, d0, d1]
      have lapE : ∀ f : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 2 f →
          lap 2 f = fun y => D 0 (D 0 f) y + D 1 (D 1 f) y := by
        intro f hf
        funext y
        have a0 := df (cD 0 hf (m := 1) (by norm_num)) le_rfl
        have a1 := df (cD 1 hf (m := 1) (by norm_num)) le_rfl
        simp [lap, Fin.sum_univ_two, pD, df hf (by norm_num), a0, a1]
      have cl : ContDiff ℝ 2 (fun y => D 0 (D 0 φ) y + D 1 (D 1 φ) y) := c00.add c11
      rw [h00, h11, h01, lapE φ (h.of_le (by norm_num)), lapE _ cl]
      have key : ∀ (i : Fin 2) (f g : (Fin 2 → ℝ) → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 2 g → ∀ p q : ℝ,
          pDeriv 2 i (pDeriv 2 i (fun y => p * f y - q * (g y))) x
            = p * D i (D i f) x - q * D i (D i g) x := by
        intro i f g hf hg p q
        have f1 := df hf (by norm_num)
        have g1 := df hg (by norm_num)
        have f2 := df (cD i hf (m := 1) (by norm_num)) le_rfl
        have g2 := df (cD i hg (m := 1) (by norm_num)) le_rfl
        rw [pD _ _ ((f1.const_mul p).fun_sub (g1.const_mul q)), Dsub _ (f1.const_mul p) (g1.const_mul q),
          Dcm _ _ f1, Dcm _ _ g1, pD _ _ ((f2.const_mul p).fun_sub (g2.const_mul q)),
          Dsub _ (f2.const_mul p) (g2.const_mul q), Dcm _ _ f2, Dcm _ _ g2]
      have m : pDeriv 2 0 (pDeriv 2 1 (fun y => (1+ν) * -D 0 (D 1 φ) y)) x
          = (1+ν) * -D 0 (D 1 (D 0 (D 1 φ))) x := by
        have g1 := df c01 (by norm_num)
        have g2 := df (cD 1 c01 (m := 1) (by norm_num)) le_rfl
        have n1 : Differentiable ℝ (fun y => -D 0 (D 1 φ) y) := g1.neg
        have n2 : Differentiable ℝ (fun y => -D 1 (D 0 (D 1 φ)) y) := g2.neg
        rw [pD _ _ (n1.const_mul _), Dcm _ _ n1, Dneg, pD _ _ (n2.const_mul _), Dcm _ _ n2, Dneg]
      rw [key 1 _ _ c11 cl, key 0 _ _ c00 cl, m]
      have A : ∀ i : Fin 2, D i (D i (fun y => D 0 (D 0 φ) y + D 1 (D 1 φ) y))
          = fun y => D i (D i (D 0 (D 0 φ))) y + D i (D i (D 1 (D 1 φ))) y := by
        intro i
        rw [Dadd _ d00 d11, Dadd]
        · exact df (cD i c00 (m := 1) (by norm_num)) le_rfl
        · exact df (cD i c11 (m := 1) (by norm_num)) le_rfl
      have B : D 0 (D 1 (D 0 (D 1 φ))) = D 1 (D 1 (D 0 (D 0 φ))) := by
        rw [comm 0 1 (c01.of_le le_rfl)]
        have : D 0 (D 0 (D 1 φ)) = D 1 (D 0 (D 0 φ)) := by
          rw [← s, comm 0 1 (c0.of_le (by norm_num))]
        rw [this]
      have C : D 0 (D 0 (D 1 (D 1 φ))) = D 1 (D 1 (D 0 (D 0 φ))) := by
        have e1 : D 0 (D 1 (D 1 φ)) = D 1 (D 0 (D 1 φ)) := comm 0 1 (c1.of_le (by norm_num))
        rw [e1, B]
      rw [A 0, A 1]
      simp only [B, C]
      ring
    · have q0 : ∀ (y : Fin 2 → ℝ) (j : Fin 2), pDeriv 2 j (fun y => y 0 * (y 0 ^ 2 + y 1 ^ 2)) y
          = if j = 0 then 3 * y 0 ^ 2 + y 1 ^ 2 else 2 * y 0 * y 1 := by
        intro y j
        fin_cases j
        · unfold pDeriv
          simp [Function.update]
          ring
        · unfold pDeriv
          simp [Function.update]
          ring
      have q1 : lap 2 (fun y => y 0 * (y 0 ^ 2 + y 1 ^ 2)) = fun y => 8 * y 0 := by
        funext y
        unfold lap
        rw [Fin.sum_univ_two, funext (fun y => q0 y 0), funext (fun y => q0 y 1)]
        unfold pDeriv
        simp [Function.update]
        ring
      refine ⟨by rw [q1], ?_⟩
      rw [q1]
      unfold lap pDeriv
      simp [Fin.sum_univ_two, Function.update]
  · intro d F Q
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      unfold pkStress
      rw [Matrix.transpose_mul, Matrix.mul_assoc F.transpose, ← Matrix.mul_assoc Q.transpose, h,
        Matrix.one_mul, Matrix.mul_assoc]
    · intro h h'
      unfold pkStress
      have : (F * Q).transpose * (F * Q) - 1 = Q.transpose * (F.transpose * F - 1) * Q := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [this]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Q.transpose, h', Matrix.one_mul]
    · intro h
      simp [pkStress, h]
    · simp [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.mul_assoc]
  · intro w a x
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have e := fun j => df (h j) (by norm_num)
      have f := fun i j => df (cD i (h j) (m := 1) (by norm_num)) le_rfl
      have c0 : curl3 w 0 = fun y => D 1 (w 2) y - D 2 (w 1) y := by
        funext y; simp [curl3, pD, e]
      have c1 : curl3 w 1 = fun y => D 2 (w 0) y - D 0 (w 2) y := by
        funext y; simp [curl3, pD, e]
      have c2 : curl3 w 2 = fun y => D 0 (w 1) y - D 1 (w 0) y := by
        funext y; simp [curl3, pD, e]
      rw [Fin.sum_univ_three, c0, c1, c2, pD _ _ ((f _ _).fun_sub (f _ _)), pD _ _ ((f _ _).fun_sub (f _ _)),
        pD _ _ ((f _ _).fun_sub (f _ _)), Dsub _ (f _ _) (f _ _), Dsub _ (f _ _) (f _ _), Dsub _ (f _ _) (f _ _),
        comm 0 1 (h 2), comm 0 2 (h 1), comm 1 2 (h 0)]
      ring
    · intro h
      have e := fun j => df (h j) (by norm_num)
      have f := fun i j => df (cD i (h j) (m := 1) (by norm_num)) le_rfl
      ext i j
      fin_cases i <;> fin_cases j <;> simp [beltramiDiag, pD, e, f] <;>
        first
          | exact congrFun (comm _ _ (h _)) x
    · intro h i
      have e := fun j => df (h j) (by norm_num)
      have c := fun i j => cD i (h j) (m := 2) (by norm_num)
      have f := fun i j => df (c i j) (by norm_num)
      have g := fun k i j => df (cD k (c i j) (m := 1) (by norm_num)) le_rfl
      have s := fun (i j k : Fin 3) => comm i j ((h k).of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3))
      have t : ∀ (p q r k : Fin 3), D p (D q (D r (a k))) = D q (D p (D r (a k))) :=
        fun p q r k => comm p q (c r k)
      have n : ∀ p q k, Differentiable ℝ (fun y => -D p (D q (a k)) y) := fun p q k => (g p q k).neg
      have ad : ∀ p q k p' q' k', Differentiable ℝ (fun y => D p (D q (a k)) y + D p' (D q' (a k')) y) :=
        fun p q k p' q' k' => (g p q k).add (g p' q' k')
      fin_cases i <;>
        simp [Fin.sum_univ_three, beltramiDiag, pD, e, f, g, n, ad, Dneg, Dadd]
      · rw [t 0 2 2 1, t 0 1 1 2]
        ring
      · rw [t 1 0 0 2, t 1 2 2 0]
        ring
      · rw [t 2 1 1 0, t 2 0 0 1]
        ring
