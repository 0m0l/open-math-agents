import OMAStatements.S_mo_232380
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_232380

namespace P232380

universe u

section Basic
variable {K : Type u} [Field K] {n : Nat}

theorem lp_eval (A X : Matrix (Fin n) (Fin n) K) (p : MvPolynomial (Fin n × Fin n) K) (t : K) :
    (linePoly A X p).eval t = MvPolynomial.eval (fun ij => A ij.1 ij.2 + t * X ij.1 ij.2) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add p q hp hq =>
    simp only [linePoly, MvPolynomial.eval₂_add, Polynomial.eval_add, map_add] at *
    rw [hp, hq]
  | mul_X p v hp =>
    simp only [linePoly, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, map_mul,
      MvPolynomial.eval_X] at *
    rw [hp]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    ring

theorem lp_coeff0 (A X : Matrix (Fin n) (Fin n) K) (p : MvPolynomial (Fin n × Fin n) K) :
    (linePoly A X p).coeff 0 = MvPolynomial.eval (fun ij => A ij.1 ij.2) p := by
  rw [Polynomial.coeff_zero_eq_eval_zero, lp_eval]; simp

theorem lp_coeff1 (A X : Matrix (Fin n) (Fin n) K) (p : MvPolynomial (Fin n × Fin n) K) :
    (linePoly A X p).coeff 1 = ∑ v : Fin n × Fin n,
      X v.1 v.2 * MvPolynomial.eval (fun ij => A ij.1 ij.2) (MvPolynomial.pderiv v p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add p q hp hq =>
    have e : linePoly A X (p + q) = linePoly A X p + linePoly A X q := by
      simp [linePoly, MvPolynomial.eval₂_add]
    rw [e, Polynomial.coeff_add, hp, hq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; simp [mul_add]
  | mul_X p w hp =>
    have e : linePoly A X (p * MvPolynomial.X w) = linePoly A X p *
        (Polynomial.C (A w.1 w.2) + Polynomial.C (X w.1 w.2) * Polynomial.X) := by
      simp [linePoly, MvPolynomial.eval₂_mul]
    rw [e, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_C, hp, lp_coeff0]
    have hd : ∀ v, MvPolynomial.pderiv v (p * MvPolynomial.X w) =
        MvPolynomial.pderiv v p * MvPolynomial.X w +
          p * (if w = v then 1 else 0) := by
      intro v
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply]
      simp only [smul_eq_mul]; ring
    simp only [hd, map_add, map_mul, MvPolynomial.eval_X, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl; intro v _; ring
    · rw [Finset.sum_eq_single w]
      · simp [mul_comm]
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ w) h

end Basic


section Rep
variable {K : Type u} [Field K] {n d : Nat}

noncomputable def LP (ρ : PolyGLRep K n d) (A X : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin d) (Fin d) (Polynomial K) := fun r c => linePoly A X (ρ.poly r c)

theorem LP_eval (ρ : PolyGLRep K n d) (A X : Matrix (Fin n) (Fin n) K) (t : K) (r c : Fin d) :
    (LP ρ A X r c).eval t = ρ.act (A + t • X) r c := by
  simp [LP, lp_eval, PolyGLRep.act, evalMat]

theorem LP_coeff0 (ρ : PolyGLRep K n d) (X : Matrix (Fin n) (Fin n) K) (r c : Fin d) :
    (LP ρ 1 X r c).coeff 0 = (1 : Matrix (Fin d) (Fin d) K) r c := by
  rw [Polynomial.coeff_zero_eq_eval_zero, LP_eval, zero_smul, add_zero]
  show evalMat ρ.poly 1 r c = _
  rw [ρ.eval_one]

theorem diffRep_formula (ρ : PolyGLRep K n d) (X : Matrix (Fin n) (Fin n) K) (r c : Fin d) :
    diffRep ρ X r c = ∑ v : Fin n × Fin n, X v.1 v.2 *
      MvPolynomial.eval (fun ij => (1 : Matrix (Fin n) (Fin n) K) ij.1 ij.2)
        (MvPolynomial.pderiv v (ρ.poly r c)) :=
  lp_coeff1 _ _ _

theorem diffRep_add (ρ : PolyGLRep K n d) (X Y : Matrix (Fin n) (Fin n) K) :
    diffRep ρ (X + Y) = diffRep ρ X + diffRep ρ Y := by
  funext r c
  simp only [Matrix.add_apply, diffRep_formula, add_mul, Finset.sum_add_distrib]

theorem diffRep_smul (ρ : PolyGLRep K n d) (a : K) (X : Matrix (Fin n) (Fin n) K) :
    diffRep ρ (a • X) = a • diffRep ρ X := by
  funext r c
  simp only [Matrix.smul_apply, diffRep_formula, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem diffRep_sub (ρ : PolyGLRep K n d) (X Y : Matrix (Fin n) (Fin n) K) :
    diffRep ρ (X - Y) = diffRep ρ X - diffRep ρ Y := by
  have h := diffRep_add ρ (X - Y) Y
  rw [sub_add_cancel] at h
  rw [h]; abel

theorem diffRep_sum (ρ : PolyGLRep K n d) {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) K) :
    diffRep ρ (∑ i ∈ s, f i) = ∑ i ∈ s, diffRep ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := diffRep_smul ρ 0 0
    simp only [zero_smul] at this
    simpa using this
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, diffRep_add, ih]

variable [CharZero K]

theorem mul_poly_left (ρ : PolyGLRep K n d) (A X : Matrix (Fin n) (Fin n) K) (r c : Fin d) :
    linePoly A (A * X) (ρ.poly r c) = ∑ k, Polynomial.C (ρ.act A r k) * LP ρ 1 X k c := by
  haveI := CharZero.infinite K
  apply Polynomial.funext; intro t
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, LP_eval]
  have h := congrFun (congrFun (ρ.eval_mul A (1 + t • X)) r) c
  rw [show A * (1 + t • X) = A + t • (A * X) by rw [mul_add, mul_one, mul_smul_comm]] at h
  have e : (linePoly A (A * X) (ρ.poly r c)).eval t = evalMat ρ.poly (A + t • (A * X)) r c := by
    simp [lp_eval, evalMat]
  rw [e, h, Matrix.mul_apply]; rfl

theorem mul_poly_right (ρ : PolyGLRep K n d) (A X : Matrix (Fin n) (Fin n) K) (r c : Fin d) :
    linePoly A (X * A) (ρ.poly r c) = ∑ k, LP ρ 1 X r k * Polynomial.C (ρ.act A k c) := by
  haveI := CharZero.infinite K
  apply Polynomial.funext; intro t
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, LP_eval]
  have h := congrFun (congrFun (ρ.eval_mul (1 + t • X) A) r) c
  rw [show (1 + t • X) * A = A + t • (X * A) by rw [add_mul, one_mul, smul_mul_assoc]] at h
  have e : (linePoly A (X * A) (ρ.poly r c)).eval t = evalMat ρ.poly (A + t • (X * A)) r c := by
    simp [lp_eval, evalMat]
  rw [e, h, Matrix.mul_apply]; rfl

theorem DF_left (ρ : PolyGLRep K n d) (A X : Matrix (Fin n) (Fin n) K) (r c : Fin d) :
    ∑ v : Fin n × Fin n, (A * X) v.1 v.2 *
      MvPolynomial.eval (fun ij => A ij.1 ij.2) (MvPolynomial.pderiv v (ρ.poly r c)) =
    (ρ.act A * diffRep ρ X) r c := by
  rw [← lp_coeff1, mul_poly_left, Polynomial.finsetSum_coeff, Matrix.mul_apply]
  simp only [Polynomial.coeff_C_mul]; rfl

theorem DF_right (ρ : PolyGLRep K n d) (A X : Matrix (Fin n) (Fin n) K) (r c : Fin d) :
    ∑ v : Fin n × Fin n, (X * A) v.1 v.2 *
      MvPolynomial.eval (fun ij => A ij.1 ij.2) (MvPolynomial.pderiv v (ρ.poly r c)) =
    (diffRep ρ X * ρ.act A) r c := by
  rw [← lp_coeff1, mul_poly_right, Polynomial.finsetSum_coeff, Matrix.mul_apply]
  simp only [Polynomial.coeff_mul_C]; rfl

theorem bracket_key (ρ : PolyGLRep K n d) (X Y W : Matrix (Fin n) (Fin n) K)
    (hW : ∀ s : K, (1 + s • Y) * X - X * (1 + s • Y) = s • W) (r c : Fin d) (s : K) :
    s * ∑ v : Fin n × Fin n, W v.1 v.2 *
      (linePoly 1 Y (MvPolynomial.pderiv v (ρ.poly r c))).eval s =
      ∑ k, ((LP ρ 1 Y r k).eval s * diffRep ρ X k c - diffRep ρ X r k * (LP ρ 1 Y k c).eval s) := by
  have h1 := DF_left ρ (1 + s • Y) X r c
  have h2 := DF_right ρ (1 + s • Y) X r c
  have h3 : ∑ v : Fin n × Fin n, ((1 + s • Y) * X - X * (1 + s • Y)) v.1 v.2 *
      MvPolynomial.eval (fun ij => (1 + s • Y) ij.1 ij.2) (MvPolynomial.pderiv v (ρ.poly r c)) =
      (ρ.act (1 + s • Y) * diffRep ρ X - diffRep ρ X * ρ.act (1 + s • Y)) r c := by
    rw [Matrix.sub_apply, ← h1, ← h2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro v _
    rw [Matrix.sub_apply]; ring
  rw [hW s, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib] at h3
  rw [Finset.mul_sum]
  have e1 : ∀ k, (LP ρ 1 Y r k).eval s = ρ.act (1 + s • Y) r k := fun k => by rw [LP_eval]
  have e2 : ∀ k, (LP ρ 1 Y k c).eval s = ρ.act (1 + s • Y) k c := fun k => by rw [LP_eval]
  simp only [e1, e2]
  rw [← h3]
  apply Finset.sum_congr rfl; intro v _
  simp only [lp_eval, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  ring

theorem diffRep_bracket' (ρ : PolyGLRep K n d) (X Y : Matrix (Fin n) (Fin n) K) :
    diffRep ρ (Y * X - X * Y) = diffRep ρ Y * diffRep ρ X - diffRep ρ X * diffRep ρ Y := by
  haveI := CharZero.infinite K
  funext r c
  have hW : ∀ s : K, (1 + s • Y) * X - X * (1 + s • Y) = s • (Y * X - X * Y) := by
    intro s; simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have key := bracket_key ρ X Y (Y * X - X * Y) hW r c
  have hp : Polynomial.X * ∑ v : Fin n × Fin n, Polynomial.C ((Y * X - X * Y) v.1 v.2) *
      linePoly 1 Y (MvPolynomial.pderiv v (ρ.poly r c)) =
      ∑ k, (LP ρ 1 Y r k * Polynomial.C (diffRep ρ X k c) -
        Polynomial.C (diffRep ρ X r k) * LP ρ 1 Y k c) := by
    apply Polynomial.funext; intro s
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_finsetSum]
    exact key s
  have hc := congrArg (fun q => Polynomial.coeff q 1) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_sub,
    Polynomial.coeff_mul_C, Polynomial.coeff_C_mul] at hc
  rw [Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff] at hc
  simp only [Polynomial.coeff_C_mul, lp_coeff0] at hc
  rw [diffRep_formula, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  convert hc using 1
  rfl

end Rep


section Equiv
variable {K : Type u} [Field K] [CharZero K] {n d₁ d₂ : Nat}

theorem gl_to_lie (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂) (T : Matrix (Fin d₂) (Fin d₁) K)
    (h : IsGLEquivariant ρV ρW T) : IsLieEquivariant ρV ρW T := by
  classical
  haveI := CharZero.infinite K
  intro X
  let q : Polynomial K := Matrix.det (Matrix.of fun i j : Fin n =>
    Polynomial.C ((1 : Matrix (Fin n) (Fin n) K) i j) + Polynomial.C (X i j) * Polynomial.X)
  have hq : ∀ t, q.eval t = (1 + t • X).det := by
    intro t
    show (Polynomial.evalRingHom t) (Matrix.det _) = _
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  have hq0 : q ≠ 0 := fun h0 => by
    have := hq 0; rw [h0] at this; simp at this
  have hinf : {t : K | q.eval t ≠ 0}.Infinite := by
    have hfin : {t : K | q.eval t = 0}.Finite :=
      (q.roots.toFinset.finite_toSet).subset (fun t ht => by
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot.def]
        exact ht)
    exact hfin.infinite_compl
  funext r c
  have hF : (∑ k, LP ρW 1 X r k * Polynomial.C (T k c) - ∑ k, Polynomial.C (T r k) * LP ρV 1 X k c) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hinf.mono
    intro t ht
    have hu : IsUnit (1 + t • X).det := isUnit_iff_ne_zero.mpr (by rw [← hq]; exact ht)
    have hinv : IsInvertible (1 + t • X) :=
      ⟨(1 + t • X)⁻¹, Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩
    have := congrFun (congrFun (h _ hinv) r) c
    simp only [Matrix.mul_apply] at this
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, LP_eval, zero_add]
    rw [sub_eq_zero]
    convert this using 2
  have := congrArg (fun q => Polynomial.coeff q 1) hF
  simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
    Polynomial.coeff_C_mul, Polynomial.coeff_zero] at this
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact sub_eq_zero.mp this

theorem comp_coeff1 (q : Polynomial K) (a b : K) :
    (q.comp (Polynomial.C a + Polynomial.C b * Polynomial.X)).coeff 1 = b * q.derivative.eval a := by
  have e : q.comp (Polynomial.C a + Polynomial.C b * Polynomial.X) =
      (q.comp (Polynomial.X + Polynomial.C a)).comp (Polynomial.C b * Polynomial.X) := by
    rw [Polynomial.comp_assoc]; congr 1; simp [add_comm]
  rw [e, Polynomial.comp_C_mul_X_coeff, ← Polynomial.taylor_apply, Polynomial.taylor_coeff_one]
  ring

theorem ode_L {d : Nat} (ρ : PolyGLRep K n d) (E : Matrix (Fin n) (Fin n) K) (c0 : K)
    (hE : E * E = c0 • E) (r c : Fin d) :
    (1 + Polynomial.C c0 * Polynomial.X) * Polynomial.derivative (LP ρ 1 E r c) =
      ∑ k, LP ρ 1 E r k * Polynomial.C (diffRep ρ E k c) := by
  haveI := CharZero.infinite K
  apply Polynomial.funext; intro s
  have hc : (LP ρ 1 E r c).comp (Polynomial.C s + Polynomial.C (1 + c0 * s) * Polynomial.X) =
      ∑ k, Polynomial.C (ρ.act (1 + s • E) r k) * LP ρ 1 E k c := by
    apply Polynomial.funext; intro u
    rw [Polynomial.eval_comp, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, LP_eval]
    have hm := congrFun (congrFun (ρ.eval_mul (1 + s • E) (1 + u • E)) r) c
    have e : (1 + s • E) * (1 + u • E) = 1 + (s + (1 + c0 * s) * u) • E := by
      have h0 : (1 + s • E) * (1 + u • E) = 1 + s • E + u • E + (s * u) • (E * E) := by
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm]; abel
      rw [h0, hE, smul_smul]
      module
    rw [e] at hm
    show evalMat ρ.poly _ r c = _
    rw [hm, Matrix.mul_apply]; rfl
  have h1 := congrArg (fun q => Polynomial.coeff q 1) hc
  simp only [comp_coeff1, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at h1
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_finsetSum]
  rw [h1]
  apply Finset.sum_congr rfl; intro k _
  rw [LP_eval]; rfl

theorem ode_matrix {d : Nat} (ρ : PolyGLRep K n d) (E : Matrix (Fin n) (Fin n) K) (c0 : K)
    (hE : E * E = c0 • E) :
    (1 + Polynomial.C c0 * Polynomial.X) • (LP ρ 1 E).map Polynomial.derivative =
      LP ρ 1 E * (diffRep ρ E).map Polynomial.C := by
  refine Matrix.ext fun r c => ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.mul_apply]
  exact ode_L ρ E c0 hE r c

theorem deriv_mul_const {a b e : Nat} (M : Matrix (Fin a) (Fin b) (Polynomial K))
    (T : Matrix (Fin b) (Fin e) K) :
    (M * T.map Polynomial.C).map Polynomial.derivative = M.map Polynomial.derivative * T.map Polynomial.C := by
  ext i j
  simp [Matrix.mul_apply, Polynomial.derivative_sum, Polynomial.derivative_mul]

theorem deriv_const_mul {a b e : Nat} (T : Matrix (Fin a) (Fin b) K)
    (M : Matrix (Fin b) (Fin e) (Polynomial K)) :
    (T.map Polynomial.C * M).map Polynomial.derivative = T.map Polynomial.C * M.map Polynomial.derivative := by
  ext i j
  simp [Matrix.mul_apply, Polynomial.derivative_sum, Polynomial.derivative_mul]

theorem phi_ode (a : Polynomial K) (LW : Matrix (Fin d₂) (Fin d₂) (Polynomial K))
    (LV : Matrix (Fin d₁) (Fin d₁) (Polynomial K)) (T : Matrix (Fin d₂) (Fin d₁) K)
    (DW : Matrix (Fin d₂) (Fin d₂) (Polynomial K)) (DV : Matrix (Fin d₁) (Fin d₁) (Polynomial K))
    (eW : a • LW.map Polynomial.derivative = LW * DW) (eV : a • LV.map Polynomial.derivative = LV * DV)
    (hT : DW * T.map Polynomial.C = T.map Polynomial.C * DV) :
    a • (LW * T.map Polynomial.C - T.map Polynomial.C * LV).map Polynomial.derivative =
      (LW * T.map Polynomial.C - T.map Polynomial.C * LV) * DV := by
  have e : (LW * T.map Polynomial.C - T.map Polynomial.C * LV).map Polynomial.derivative =
      (LW * T.map Polynomial.C).map Polynomial.derivative -
        (T.map Polynomial.C * LV).map Polynomial.derivative := by
    ext i j; simp
  rw [e, deriv_mul_const, deriv_const_mul, smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, eW, eV,
    Matrix.mul_assoc, hT, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]

theorem coeff_ind (Φ : Matrix (Fin d₂) (Fin d₁) (Polynomial K)) (DV : Matrix (Fin d₁) (Fin d₁) K) (c0 : K)
    (hode : ∀ r c, (1 + Polynomial.C c0 * Polynomial.X) * Polynomial.derivative (Φ r c) =
      ∑ m, Φ r m * Polynomial.C (DV m c))
    (h0 : ∀ r c, (Φ r c).coeff 0 = 0) : Φ = 0 := by
  have hz : ∀ m r c, (Φ r c).coeff m = 0 := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      intro r c
      have h := congrArg (fun q => Polynomial.coeff q m) (hode r c)
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, ih, zero_mul,
        Finset.sum_const_zero, add_mul, one_mul, mul_assoc, Polynomial.coeff_add,
        Polynomial.coeff_C_mul] at h
      rw [Polynomial.coeff_derivative] at h
      have h2 : (Polynomial.X * Polynomial.derivative (Φ r c)).coeff m = 0 := by
        rcases m with _ | m
        · simp
        · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, ih]; simp
      rw [h2, mul_zero, add_zero] at h
      have hne : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      exact (mul_eq_zero.mp h).resolve_right hne
  ext r c m
  rw [hz]; simp

theorem unip_int (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂) (T : Matrix (Fin d₂) (Fin d₁) K)
    (E : Matrix (Fin n) (Fin n) K) (c0 : K) (hE : E * E = c0 • E)
    (hT : diffRep ρW E * T = T * diffRep ρV E) (t : K) :
    ρW.act (1 + t • E) * T = T * ρV.act (1 + t • E) := by
  have hTc : (diffRep ρW E).map Polynomial.C * T.map Polynomial.C =
      T.map Polynomial.C * (diffRep ρV E).map Polynomial.C := by
    rw [← Matrix.map_mul, hT, Matrix.map_mul]
  have key := phi_ode _ (LP ρW 1 E) (LP ρV 1 E) T _ _ (ode_matrix ρW E c0 hE) (ode_matrix ρV E c0 hE) hTc
  have hΦ := coeff_ind (LP ρW 1 E * T.map Polynomial.C - T.map Polynomial.C * LP ρV 1 E) (diffRep ρV E) c0
    (fun r c => by
      have := congrFun (congrFun key r) c
      simpa only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.mul_apply] using this)
    (fun r c => by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Polynomial.coeff_sub,
        Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, LP_coeff0]
      simp [Matrix.one_apply])
  funext r c
  have := congrArg (Polynomial.eval t) (congrFun (congrFun hΦ r) c)
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Polynomial.eval_sub,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, LP_eval,
    Matrix.zero_apply, Polynomial.eval_zero, zero_add] at this
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact sub_eq_zero.mp this

theorem matUnit_mul (i j k l : Fin n) :
    (matUnit i j : Matrix (Fin n) (Fin n) K) * matUnit k l = if j = k then matUnit i l else 0 := by
  ext r c
  simp only [Matrix.mul_apply, matUnit]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single j]
    · by_cases h1 : r = i <;> by_cases h2 : c = l <;> simp [h1, h2, matUnit]
    · intro b _ hb; simp [hb]
    · simp
  · simp only [Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro x _
    by_cases h1 : x = j
    · subst h1; simp [h]
    · simp [h1]

theorem single_eq (i j : Fin n) (a : K) : Matrix.single i j a = a • (matUnit i j : Matrix (Fin n) (Fin n) K) := by
  ext r c
  simp only [Matrix.single_apply, Matrix.smul_apply, matUnit, smul_eq_mul]
  split_ifs with h1 h2 h2 <;> simp_all

theorem P_mul (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂) (T : Matrix (Fin d₂) (Fin d₁) K)
    (g h : Matrix (Fin n) (Fin n) K) (hg : ρW.act g * T = T * ρV.act g) (hh : ρW.act h * T = T * ρV.act h) :
    ρW.act (g * h) * T = T * ρV.act (g * h) := by
  simp only [PolyGLRep.act] at *
  rw [ρW.eval_mul, ρV.eval_mul, Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]

theorem lie_to_gl (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂) (T : Matrix (Fin d₂) (Fin d₁) K)
    (h : IsLieEquivariant ρV ρW T) (g : Matrix (Fin n) (Fin n) K) :
    ρW.act g * T = T * ρV.act g := by
  have hone : ρW.act 1 * T = T * ρV.act 1 := by
    simp only [PolyGLRep.act, ρW.eval_one, ρV.eval_one, Matrix.one_mul, Matrix.mul_one]
  have htr : ∀ t : Matrix.TransvectionStruct (Fin n) K,
      ρW.act t.toMatrix * T = T * ρV.act t.toMatrix := by
    intro t
    have e : t.toMatrix = 1 + t.c • matUnit t.i t.j := by
      simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, single_eq]
    rw [e]
    apply unip_int ρV ρW T _ 0 _ (h _)
    rw [matUnit_mul, if_neg t.hij.symm, zero_smul]
  have hlist : ∀ L : List (Matrix.TransvectionStruct (Fin n) K),
      ρW.act (L.map Matrix.TransvectionStruct.toMatrix).prod * T =
        T * ρV.act (L.map Matrix.TransvectionStruct.toMatrix).prod := by
    intro L
    induction L with
    | nil => simpa using hone
    | cons t L ih =>
      simp only [List.map_cons, List.prod_cons]
      exact P_mul ρV ρW T _ _ (htr t) ih
  have hdiag : ∀ (D : Fin n → K) (S : Finset (Fin n)),
      ρW.act (Matrix.diagonal fun k => if k ∈ S then D k else 1) * T =
        T * ρV.act (Matrix.diagonal fun k => if k ∈ S then D k else 1) := by
    intro D S
    classical
    induction S using Finset.induction_on with
    | empty => simpa using hone
    | insert a S ha ih =>
      have e : (Matrix.diagonal fun k => if k ∈ insert a S then D k else 1) =
          (Matrix.diagonal fun k => if k ∈ S then D k else 1) * (1 + (D a - 1) • matUnit a a) := by
        ext i j
        rw [Matrix.diagonal_mul]
        simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, matUnit,
          smul_eq_mul, Finset.mem_insert]
        by_cases hij : i = j
        · subst hij
          by_cases hia : i = a
          · subst hia; simp [ha]
          · simp [hia]
        · by_cases hia : i = a
          · subst hia; simp [hij, Ne.symm hij, ha]
          · simp [hij, hia]
      rw [e]
      apply P_mul ρV ρW T _ _ ih
      apply unip_int ρV ρW T _ 1 _ (h _)
      rw [matUnit_mul, if_pos rfl, one_smul]
  obtain ⟨L, L', D, hg⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec g
  have hD : Matrix.diagonal D = Matrix.diagonal fun k => if k ∈ (Finset.univ : Finset (Fin n)) then D k else 1 := by
    simp
  rw [hg, hD]
  exact P_mul ρV ρW T _ _ (P_mul ρV ρW T _ _ (hlist L) (hdiag D _)) (hlist L')

theorem cheval_to_lie (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂) (T : Matrix (Fin d₂) (Fin d₁) K)
    (h : IsChevalleyEquivariant ρV ρW T) : IsLieEquivariant ρV ρW T := by
  obtain ⟨hd, hu, hl⟩ := h
  let Cm : Matrix (Fin n) (Fin n) K → Prop := fun X => diffRep ρW X * T = T * diffRep ρV X
  have cadd : ∀ X Y, Cm X → Cm Y → Cm (X + Y) := by
    intro X Y hX hY
    simp only [Cm, diffRep_add, Matrix.add_mul, Matrix.mul_add] at *
    rw [hX, hY]
  have csmul : ∀ (a : K) X, Cm X → Cm (a • X) := by
    intro a X hX
    simp only [Cm, diffRep_smul, Matrix.smul_mul, Matrix.mul_smul] at *
    rw [hX]
  have czero : Cm 0 := by
    have := csmul 0 0 (by
      show diffRep ρW 0 * T = T * diffRep ρV 0
      have h1 := diffRep_smul ρW 0 0
      have h2 := diffRep_smul ρV 0 0
      simp only [zero_smul] at h1 h2
      rw [h1, h2]; simp)
    simpa using this
  have cbr : ∀ X Y, Cm X → Cm Y → Cm (X * Y - Y * X) := by
    intro X Y hX hY
    simp only [Cm] at *
    rw [diffRep_bracket' ρW Y X, diffRep_bracket' ρV Y X, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc, Matrix.mul_assoc, hX, hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hX, hY,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have brk : ∀ i m j : Fin n, i ≠ j →
      (matUnit i j : Matrix (Fin n) (Fin n) K) = matUnit i m * matUnit m j - matUnit m j * matUnit i m := by
    intro i m j hij
    rw [matUnit_mul, matUnit_mul, if_pos rfl, if_neg (Ne.symm hij), sub_zero]
  have upper : ∀ dist (i j : Fin n), j.val = i.val + dist + 1 → Cm (matUnit i j) := by
    intro dist
    induction dist with
    | zero =>
      intro i j hj
      have hk : i.val + 1 < n := by omega
      have := hu i.val hk
      have e1 : (⟨i.val + 1, hk⟩ : Fin n) = j := Fin.ext (by simp; omega)
      rw [e1] at this
      exact this
    | succ dist ih =>
      intro i j hj
      have hk : i.val + 1 < n := by omega
      let m : Fin n := ⟨i.val + 1, hk⟩
      rw [brk i m j (fun e => by rw [e] at hj; omega)]
      have h1 : Cm (matUnit i m) := by
        have := hu i.val hk
        exact this
      exact cbr _ _ h1 (ih m j (by simp [m]; omega))
  have lower : ∀ dist (i j : Fin n), i.val = j.val + dist + 1 → Cm (matUnit i j) := by
    intro dist
    induction dist with
    | zero =>
      intro i j hi
      have hk : j.val + 1 < n := by omega
      have := hl j.val hk
      have e1 : (⟨j.val + 1, hk⟩ : Fin n) = i := Fin.ext (by simp; omega)
      rw [e1] at this
      exact this
    | succ dist ih =>
      intro i j hi
      have hk : j.val + dist + 1 < n := by omega
      let m : Fin n := ⟨j.val + dist + 1, hk⟩
      rw [brk i m j (fun e => by rw [e] at hi; omega)]
      have h1 : Cm (matUnit i m) := by
        have hk2 : m.val + 1 < n := by simp [m]; omega
        have := hl m.val hk2
        have e1 : (⟨m.val + 1, hk2⟩ : Fin n) = i := Fin.ext (by simp [m]; omega)
        rw [e1] at this
        exact this
      exact cbr _ _ h1 (ih m j (by simp [m]))
  have all : ∀ i j : Fin n, Cm (matUnit i j) := by
    intro i j
    rcases lt_trichotomy i.val j.val with h1 | h1 | h1
    · exact upper (j.val - i.val - 1) i j (by omega)
    · have : i = j := Fin.ext h1
      subst this; exact hd i
    · exact lower (i.val - j.val - 1) i j (by omega)
  intro X
  have hX : X = ∑ i, ∑ j, X i j • (matUnit i j : Matrix (Fin n) (Fin n) K) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [single_eq]
  show Cm X
  rw [hX]
  apply Finset.sum_induction _ Cm cadd czero
  intro i _
  apply Finset.sum_induction _ Cm cadd czero
  intro j _
  exact csmul _ _ (all i j)

end Equiv

theorem hw_part {K : Type u} [Field K] [CharZero K] {n d₁ d₂ : Nat}
    (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂) (ν : Fin n → K) (v₀ : Fin d₁ → K)
    (hv : IsHighestWeightVector ρV ν v₀) (hspan : ∀ v : Fin d₁ → K, InLowerSpan ρV v₀ v) :
    (∀ T : Matrix (Fin d₂) (Fin d₁) K,
      IsGLEquivariant ρV ρW T → IsHighestWeightVector ρW ν (Matrix.mulVec T v₀)) ∧
    (∀ T₁ T₂ : Matrix (Fin d₂) (Fin d₁) K,
      IsGLEquivariant ρV ρW T₁ → IsGLEquivariant ρV ρW T₂ →
      Matrix.mulVec T₁ v₀ = Matrix.mulVec T₂ v₀ → T₁ = T₂) := by
  constructor
  · intro T hT
    have hL := gl_to_lie ρV ρW T hT
    refine ⟨fun k => ?_, fun k hk => ?_⟩
    · rw [Matrix.mulVec_mulVec, hL, ← Matrix.mulVec_mulVec, hv.1 k, Matrix.mulVec_smul]
    · rw [Matrix.mulVec_mulVec, hL, ← Matrix.mulVec_mulVec, hv.2 k hk, Matrix.mulVec_zero]
  · intro T₁ T₂ h1 h2 he
    have hL1 := gl_to_lie ρV ρW T₁ h1
    have hL2 := gl_to_lie ρV ρW T₂ h2
    have key : ∀ v, InLowerSpan ρV v₀ v → Matrix.mulVec T₁ v = Matrix.mulVec T₂ v := by
      intro v hv'
      induction hv' with
      | gen => exact he
      | add _ _ ih1 ih2 => rw [Matrix.mulVec_add, Matrix.mulVec_add, ih1, ih2]
      | smul c _ ih => rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ih]
      | lower k hk _ ih =>
        rw [Matrix.mulVec_mulVec, ← hL1, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_mulVec, hL2,
          ← Matrix.mulVec_mulVec]
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    exact key v (hspan v)

end P232380

open P232380 in
theorem OMA.solution : type_of% @OMA.S_mo_232380.main := by
  intro K _ _ n d₁ d₂ ρV ρW
  refine ⟨diffRep_add ρV, diffRep_smul ρV, ?_, ?_, ?_, ?_⟩
  · intro X Y
    exact diffRep_bracket' ρV Y X
  · intro T
    exact ⟨gl_to_lie ρV ρW T, fun h g _ => lie_to_gl ρV ρW T h g⟩
  · intro T
    constructor
    · intro hT
      have hL := gl_to_lie ρV ρW T hT
      exact ⟨fun k => hL _, fun k hk => hL _, fun k hk => hL _⟩
    · intro hC g _
      exact lie_to_gl ρV ρW T (cheval_to_lie ρV ρW T hC) g
  · intro ν v₀ hv hspan
    exact hw_part ρV ρW ν v₀ hv hspan
