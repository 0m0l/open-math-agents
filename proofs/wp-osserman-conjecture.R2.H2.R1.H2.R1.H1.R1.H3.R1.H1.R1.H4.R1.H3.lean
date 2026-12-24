import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
import Mathlib

/-
Seven cubic orthonormal eigenvector fields P_a of a Jacobi operator on R^8 with distinct eigenvalues:
the squared norm N divides a field (in fact all of them).

* For a quadratic q with two roots at eigenvalues, N divides the matrix sum of q(t_a) P_a P_a. With the
  Cassels descent for four squares, N divides all minors P_ai P_bj - P_aj P_bi.
* Duality gives P_a(P_a(X)) = N^4 X or -N^4 X, so P_a(P_a(z)) = 0 on the complex null cone.
* If a field is nonzero at a null vector, rotate that vector to e = (1, I, 0, ..). The null cone has the
  polynomial parametrization phi(v) = 2 v_0 v - N(v) e. In the factorial ring C[v] the fields are
  g_a(v) u(v) with u, g_a homogeneous of degrees 2k and 6 - 2k, by restriction to v_0 = 0.
* k = 0: u is orthogonal to all null vectors. k = 2, 3: the g_a have real ratios and vanishing sum of
  squares. k = 1: u = M phi with M a multiple of an orthogonal matrix, and P_a(M z) = 0 on the cone.
  All cases are impossible. The Nullstellensatz gives the divisibility.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.S1
open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1 (eval_scale sph hom_ext N_hom N_eval div_hom)

section B4
open MvPolynomial (eval)
open Matrix (mulVec)
open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1 (jac_self jac_symm)

variable {Jac : (Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ}
  {R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ}

/-- Pair symmetry of the sectional form. -/
lemma sec (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k) (p x : Fin 8 → ℝ) :
    p ⬝ᵥ (Jac R x).mulVec p = x ⬝ᵥ (Jac R p).mulVec x := by
  have e : ∀ p x : Fin 8 → ℝ, p ⬝ᵥ (Jac R x).mulVec p =
      ∑ l, ∑ i, ∑ j, ∑ k, p l * p i * x j * x k * R i j k l := by
    intro p x
    simp only [hJ, mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [e, e]
  calc ∑ l, ∑ i, ∑ j, ∑ k, p l * p i * x j * x k * R i j k l
      = ∑ l, ∑ j, ∑ i, ∑ k, p l * p i * x j * x k * R i j k l :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ k, ∑ i, p l * p i * x j * x k * R i j k l :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ l, ∑ k, ∑ j, ∑ i, p l * p i * x j * x k * R i j k l :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ j, ∑ i, p l * p i * x j * x k * R i j k l := Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ l, ∑ i, p l * p i * x j * x k * R i j k l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, ∑ l, p l * p i * x j * x k * R i j k l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun l _ => by rw [h1 i j k l, h2 j i k l]; ring

/-- The Jacobi operator on a line. -/
lemma jac_line (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) (u w : Fin 8 → ℝ)
    (t : ℝ) : Jac R (u + t • w) = Jac R u + t • (Jac R (u + w) - Jac R u - Jac R w) + (t * t) • Jac R w := by
  ext l i
  simp only [hJ, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- Duality for an eigenvector field: first order variation. -/
lemma duality (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    (hR : ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))) {t : ℝ} {P : Fin 8 → MvPolynomial (Fin 8) ℝ}
    (hP : ∀ x : Fin 8 → ℝ, (Jac R x).mulVec (fun i => eval x (P i)) = (t * (x ⬝ᵥ x)) • fun i => eval x (P i))
    {u : Fin 8 → ℝ} (hu : u ⬝ᵥ u = 1) (hn : (fun i => eval u (P i)) ⬝ᵥ (fun i => eval u (P i)) = 1) :
    (Jac R fun i => eval u (P i)).mulVec u = t • u := by
  set p := fun i => eval u (P i) with hp
  have hq : ∀ w : Fin 8 → ℝ, ∃ q : ℝ → Fin 8 → ℝ, Continuous q ∧
      ∀ s : ℝ, (fun i => eval (u + s • w) (P i)) = p + s • q s := by
    intro w
    have h1 : ∀ i, ∃ f : Polynomial ℝ, ∀ s : ℝ, eval (u + s • w) (P i) = p i + s * f.eval s := by
      intro i
      let f : Polynomial ℝ := MvPolynomial.aeval (fun i => Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) (P i)
      have hf : ∀ s : ℝ, f.eval s = eval (u + s • w) (P i) := by
        intro s
        have := MvPolynomial.map_aeval (fun i => Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X)
          (Polynomial.evalRingHom s) (P i)
        show Polynomial.evalRingHom s f = _
        rw [this, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
        congr 1
        · ext c; simp
        · funext i
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      obtain ⟨g, hg⟩ := Polynomial.X_dvd_sub_C (p := f)
      refine ⟨g, fun s => ?_⟩
      have h2 := congrArg (Polynomial.eval s) hg
      have h3 : f.coeff 0 = p i := by
        rw [Polynomial.coeff_zero_eq_eval_zero, hf]; simp [hp]
      rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, h3, hf] at h2
      linarith
    choose f hf using h1
    exact ⟨fun s i => (f i).eval s, continuous_pi fun i => (f i).continuous, fun s => by
      funext i; rw [hf]; rfl⟩
  have key : ∀ w : Fin 8 → ℝ, w ⬝ᵥ (Jac R p).mulVec u = w ⬝ᵥ (t • u) := by
    intro w
    obtain ⟨q, hqc, hq⟩ := hq w
    set A := Jac R u with hA
    set B := Jac R (u + w) - Jac R u - Jac R w with hB
    set C := Jac R w with hC
    have hAp : A.mulVec p = t • p := by
      have := hP u
      rw [hu, mul_one] at this
      exact this
    have hsy : ∀ v, p ⬝ᵥ A.mulVec v = t * (p ⬝ᵥ v) := fun v => by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, jac_symm hJ hR u, hAp, smul_dotProduct, smul_eq_mul]
    have hline : ∀ s : ℝ, s * ((p ⬝ᵥ B.mulVec p - 2 * t * (u ⬝ᵥ w)) + s * (p ⬝ᵥ B.mulVec (q s) +
        p ⬝ᵥ C.mulVec p + s * (p ⬝ᵥ C.mulVec (q s)) - 2 * t * (u ⬝ᵥ w) * (p ⬝ᵥ q s) - t * (w ⬝ᵥ w) -
        s * t * (w ⬝ᵥ w) * (p ⬝ᵥ q s))) = 0 := by
      intro s
      have h1 := congrArg (fun v => p ⬝ᵥ v) (hP (u + s • w))
      simp only [hq, jac_line hJ] at h1
      rw [← hA, ← hB, ← hC] at h1
      have hwu : w ⬝ᵥ u = u ⬝ᵥ w := dotProduct_comm _ _
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, hsy, hn, hu, hwu] at h1
      linear_combination h1
    have hz : p ⬝ᵥ B.mulVec p - 2 * t * (u ⬝ᵥ w) = 0 := by
      let φ : ℝ → ℝ := fun s => (p ⬝ᵥ B.mulVec p - 2 * t * (u ⬝ᵥ w)) + s * (p ⬝ᵥ B.mulVec (q s) +
        p ⬝ᵥ C.mulVec p + s * (p ⬝ᵥ C.mulVec (q s)) - 2 * t * (u ⬝ᵥ w) * (p ⬝ᵥ q s) - t * (w ⬝ᵥ w) -
        s * t * (w ⬝ᵥ w) * (p ⬝ᵥ q s))
      have hd : ∀ v : Fin 8 → ℝ, Continuous fun s => v ⬝ᵥ q s := fun v => by
        unfold dotProduct
        exact continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hqc)
      have hdm : ∀ M : Matrix (Fin 8) (Fin 8) ℝ, Continuous fun s => p ⬝ᵥ M.mulVec (q s) := fun M => by
        simp only [Matrix.dotProduct_mulVec]
        exact hd _
      have hφ : Continuous φ := by
        have a1 := hd p
        have a2 := hdm B
        have a3 := hdm C
        simp only [φ]
        fun_prop
      have h0 : φ = fun _ => 0 := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hφ continuous_const
        fun s hs => (mul_eq_zero.1 (hline s)).resolve_left hs
      have := congrFun h0 0
      simpa [φ] using this
    have h3 : p ⬝ᵥ B.mulVec p = 2 * (w ⬝ᵥ (Jac R p).mulVec u) := by
      rw [hB, hC, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub,
        sec hJ hR.1 hR.2.1 p (u + w), sec hJ hR.1 hR.2.1 p u, sec hJ hR.1 hR.2.1 p w, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
      have : u ⬝ᵥ (Jac R p).mulVec w = w ⬝ᵥ (Jac R p).mulVec u := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, jac_symm hJ hR p, dotProduct_comm]
      rw [this]; ring
    rw [dotProduct_smul, dotProduct_comm w u, smul_eq_mul]
    linarith
  funext i
  have := key (Pi.single i 1)
  simpa using this

end B4

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.S1

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.T2

section Q1
open MvPolynomial

/-- A continuous odd complex function on punctured `R^8` has a zero (lifting on a hemisphere
of a two-sphere). -/
lemma odd_zero (f : (Fin 8 → ℝ) → ℂ) (hc : Continuous f)
    (odd : ∀ x, x ≠ 0 → f (-x) = -f x) : ∃ x, x ≠ 0 ∧ f x = 0 := by
  by_contra! hnone
  let v : ℂ → Fin 8 → ℝ := fun z => ![2 * z.re, 2 * z.im, 1 - Complex.normSq z, 0, 0, 0, 0, 0]
  have hv0 : ∀ z, v z ≠ 0 := by
    intro z h
    have h0 : 2 * z.re = 0 := congrFun h 0
    have h1 : 2 * z.im = 0 := congrFun h 1
    have h2 : 1 - Complex.normSq z = 0 := congrFun h 2
    rw [Complex.normSq_apply, show z.re = 0 by linarith, show z.im = 0 by linarith] at h2
    norm_num at h2
  have hvc : Continuous v := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [v, Complex.normSq_apply] <;> fun_prop
  have hve : ∀ z, Complex.normSq z = 1 → v (-z) = -v z := by
    intro z hz
    funext i
    fin_cases i <;> simp [v, Complex.normSq_neg, hz]
  let g : ℂ → ℂ := fun z => f (v z)
  have hg : Continuous g := hc.comp hvc
  have hnonzero (z : ℂ) : g z ≠ 0 := hnone _ (hv0 z)
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) := by
    change SimplyConnectedSpace (Set.univ : Set ℂ)
    let _ : ContractibleSpace (Set.univ : Set ℂ) :=
      (convex_univ : Convex ℝ (Set.univ : Set ℂ)).contractibleSpace Set.univ_nonempty
    infer_instance
  obtain ⟨L, hL, hLift⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    hg.continuousOn (by simpa [Set.mem_image] using hnonzero)
  have hLc : Continuous L := continuousOn_univ.mp hL
  have he (z : ℂ) : Complex.exp (L z) = g z := hLift (Set.mem_univ z)
  let ζ (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hζc : Continuous ζ := by unfold ζ; fun_prop
  have hζ (t : ℝ) : Complex.normSq (ζ t) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hex (t : ℝ) : Complex.exp (L (-ζ t) - L (ζ t)) = -1 := by
    have h : g (-ζ t) = -g (ζ t) := by
      show f (v (-ζ t)) = -f (v (ζ t))
      rw [hve _ (hζ t), odd _ (hv0 _)]
    rw [Complex.exp_sub, he, he, h, neg_div, div_self (hnonzero _)]
  let d (t : ℝ) : ℝ := (L (-ζ t) - L (ζ t)).im
  have hd : Continuous d := Complex.continuous_im.comp ((hLc.comp hζc.neg).sub (hLc.comp hζc))
  have h0 : ζ 0 = 1 := by simp [ζ]
  have hπ : ζ Real.pi = -1 := Complex.exp_pi_mul_I
  have flip : d Real.pi = -d 0 := by
    simp only [d, hπ, h0, neg_neg, Complex.sub_im]
    ring
  have hz : ∃ t, d t = 0 := by
    by_cases hh : d 0 ≤ 0
    · exact intermediate_value_univ 0 Real.pi hd (show (0 : ℝ) ∈ Set.Icc (d 0) (d Real.pi) from
        ⟨hh, by rw [flip]; linarith⟩)
    · exact intermediate_value_univ Real.pi 0 hd (show (0 : ℝ) ∈ Set.Icc (d Real.pi) (d 0) from
        ⟨by rw [flip]; linarith, by linarith⟩)
  obtain ⟨t, ht⟩ := hz
  have h := congrArg Complex.re (hex t)
  rw [Complex.exp_re, show (L (-ζ t) - L (ζ t)).im = 0 from ht,
    Real.cos_zero, mul_one, Complex.neg_re, Complex.one_re] at h
  linarith [Real.exp_pos (L (-ζ t) - L (ζ t)).re]

/-- The squared norm is irreducible over the complex numbers. -/
lemma irrC : Irreducible (∑ i, X i * X i : MvPolynomial (Fin 8) ℂ) := by
  have h1 : Irreducible (sumSMulXSMulY (Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => (1 : ℂ)))) := by
    refine irreducible_sumSMulXSMulY _ ?_ ?_
    · exact ⟨0, by simp, 1, by simp, by decide⟩
    · intro r hr
      exact isUnit_of_dvd_one (by simpa using hr 0)
  have h2 : sumSMulXSMulY (Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => (1 : ℂ))) =
      ∑ k : Fin 4, X (Sum.inl k) * X (Sum.inr k) := by
    rw [sumSMulXSMulY, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [h2] at h1
  have hI : (C Complex.I * C Complex.I : MvPolynomial (Fin 8) ℂ) = -1 := by
    rw [← C_mul, Complex.I_mul_I]; simp
  have hI' : (C Complex.I * C Complex.I : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ) = -1 := by
    rw [← C_mul, Complex.I_mul_I]; simp
  have hh : (C (1 / 2) : MvPolynomial (Fin 8) ℂ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 8) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
  have hh' : (C (1 / 2) : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]
    norm_num
  let a : Fin 4 → Fin 8 := ![0, 2, 4, 6]
  let b : Fin 4 → Fin 8 := ![1, 3, 5, 7]
  let P : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 4) ℂ :=
    fun k => C (1 / 2) * (X (Sum.inl k) + X (Sum.inr k))
  let Q : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 4) ℂ :=
    fun k => C (1 / 2) * (C Complex.I * (X (Sum.inr k) - X (Sum.inl k)))
  let φ : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 8) ℂ :=
    aeval (Sum.elim (fun k => X (a k) + C Complex.I * X (b k))
      (fun k => X (a k) - C Complex.I * X (b k)))
  let ψ : MvPolynomial (Fin 8) ℂ →ₐ[ℂ] MvPolynomial (Fin 4 ⊕ Fin 4) ℂ :=
    aeval ![P 0, Q 0, P 1, Q 1, P 2, Q 2, P 3, Q 3]
  have hφC : ∀ c, φ (C c) = C c := fun c => φ.commutes c
  have hψC : ∀ c, ψ (C c) = C c := fun c => ψ.commutes c
  have hφl : ∀ k, φ (X (Sum.inl k)) = X (a k) + C Complex.I * X (b k) := fun k => by simp [φ]
  have hφr : ∀ k, φ (X (Sum.inr k)) = X (a k) - C Complex.I * X (b k) := fun k => by simp [φ]
  have hφP : ∀ k, φ (P k) = X (a k) := fun k => by
    simp only [P, map_mul, map_add, hφC, hφl, hφr]
    linear_combination X (a k) * hh
  have hφQ : ∀ k, φ (Q k) = X (b k) := fun k => by
    simp only [Q, map_mul, map_sub, hφC, hφl, hφr]
    linear_combination X (b k) * hh - 2 * C (1 / 2) * X (b k) * hI
  have hψa : ∀ k, ψ (X (a k)) = P k := fun k => by fin_cases k <;> simp [ψ, a]
  have hψb : ∀ k, ψ (X (b k)) = Q k := fun k => by fin_cases k <;> simp [ψ, b]
  let e : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 8) ℂ := by
    refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
    · refine MvPolynomial.algHom_ext fun i => ?_
      show φ (ψ (X i)) = X i
      fin_cases i
      · exact (congrArg φ (hψa 0)).trans (hφP 0)
      · exact (congrArg φ (hψb 0)).trans (hφQ 0)
      · exact (congrArg φ (hψa 1)).trans (hφP 1)
      · exact (congrArg φ (hψb 1)).trans (hφQ 1)
      · exact (congrArg φ (hψa 2)).trans (hφP 2)
      · exact (congrArg φ (hψb 2)).trans (hφQ 2)
      · exact (congrArg φ (hψa 3)).trans (hφP 3)
      · exact (congrArg φ (hψb 3)).trans (hφQ 3)
    · refine MvPolynomial.algHom_ext fun i => ?_
      show ψ (φ (X i)) = X i
      rcases i with k | k
      · rw [hφl, map_add, map_mul, hψC, hψa, hψb]
        simp only [P, Q]
        linear_combination X (Sum.inl k) * hh' + C (1 / 2) * (X (Sum.inr k) - X (Sum.inl k)) * hI'
      · rw [hφr, map_sub, map_mul, hψC, hψa, hψb]
        simp only [P, Q]
        linear_combination X (Sum.inr k) * hh' - C (1 / 2) * (X (Sum.inr k) - X (Sum.inl k)) * hI'
  have h3 := (MulEquiv.irreducible_iff (e : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ ≃* MvPolynomial (Fin 8) ℂ)).2 h1
  have h4 : e (∑ k : Fin 4, X (Sum.inl k) * X (Sum.inr k)) = ∑ i, X i * X i := by
    show φ _ = _
    simp only [map_sum, map_mul, hφl, hφr]
    simp only [Fin.sum_univ_four, Fin.sum_univ_eight, a, b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -(X 1 * X 1 + X 3 * X 3 + X 5 * X 5 + X 7 * X 7) * hI
  rw [← h4]
  exact h3

/-- A real polynomial that is a unit over the complex numbers is a unit. -/
lemma unit_of_map {p : MvPolynomial (Fin 8) ℝ} (h : IsUnit (map Complex.ofRealHom p)) :
    IsUnit p := by
  obtain ⟨r, hr, hp⟩ := (isUnit_iff_eq_C_of_isReduced).1 h
  have hp2 : p = C (coeff 0 p) := by
    ext m
    have h1 := congrArg (coeff m) hp
    rw [coeff_map, coeff_C] at h1
    rw [coeff_C]
    split_ifs with hm
    · rw [hm]
    · rw [if_neg hm] at h1
      simpa using h1
  have h0 : coeff 0 p ≠ 0 := by
    intro h0
    rw [hp2, h0] at h
    simp at h
  rw [hp2]
  exact (isUnit_iff_ne_zero.2 h0).map C

/-- The squared norm is irreducible over the real numbers. -/
lemma irrR : Irreducible (∑ i, X i * X i : MvPolynomial (Fin 8) ℝ) := by
  have hm : map Complex.ofRealHom (∑ i, X i * X i : MvPolynomial (Fin 8) ℝ) = ∑ i, X i * X i := by
    simp
  refine ⟨fun h => irrC.not_isUnit (hm ▸ h.map _), fun {a b} hab => ?_⟩
  rcases irrC.isUnit_or_isUnit (a := map Complex.ofRealHom a) (b := map Complex.ofRealHom b)
    (by rw [← hm, hab, map_mul]) with h | h
  · exact Or.inl (unit_of_map h)
  · exact Or.inr (unit_of_map h)

/-- A complex polynomial whose modulus is homogeneous along a real line is homogeneous there. -/
lemma scal (F : MvPolynomial (Fin 8) ℂ) (s : ℕ) (x : Fin 8 → ℝ)
    (h : ∀ t : ℝ, t ≠ 0 → Complex.normSq (eval (fun i => ((t * x i : ℝ) : ℂ)) F) =
      t ^ (2 * s) * Complex.normSq (eval (fun i => ((x i : ℝ) : ℂ)) F)) (t : ℝ) :
    eval (fun i => ((t * x i : ℝ) : ℂ)) F = (t : ℂ) ^ s * eval (fun i => ((x i : ℝ) : ℂ)) F := by
  let f : Polynomial ℂ := aeval (fun i => Polynomial.C (x i : ℂ) * Polynomial.X) F
  have hf : ∀ t : ℝ, f.eval (t : ℂ) = eval (fun i => ((t * x i : ℝ) : ℂ)) F := by
    intro t
    have := MvPolynomial.map_aeval (fun i => Polynomial.C (x i : ℂ) * Polynomial.X)
      (Polynomial.evalRingHom (t : ℂ)) F
    show Polynomial.evalRingHom (t : ℂ) f = _
    rw [this, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    congr 1
    · ext c; simp
    · funext i
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Complex.ofReal_mul]
      ring
  set κ := eval (fun i => ((x i : ℝ) : ℂ)) F with hκ
  have hf1 : f.eval 1 = κ := by
    have := hf 1
    simpa using this
  have key : f * f.map (starRingEnd ℂ) =
      Polynomial.C ((Complex.normSq κ : ℝ) : ℂ) * Polynomial.X ^ (2 * s) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.Infinite.mono (s := (fun t : ℝ => (t : ℂ)) '' (Set.Ioi (0 : ℝ))) ?_
      ((Set.Ioi_infinite 0).image (Complex.ofReal_injective.injOn))
    rintro _ ⟨t, ht, rfl⟩
    have h2 : (f.map (starRingEnd ℂ)).eval (t : ℂ) = starRingEnd ℂ (f.eval (t : ℂ)) := by
      have := Polynomial.eval₂_at_apply (p := f) (starRingEnd ℂ) (t : ℂ)
      rwa [Complex.conj_ofReal, ← Polynomial.eval_map] at this
    show (f * f.map (starRingEnd ℂ)).eval (t : ℂ) = _
    rw [Polynomial.eval_mul, h2, Complex.mul_conj, hf, h t (ne_of_gt ht)]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
  rw [← hf]
  by_cases h0 : κ = 0
  · have : f = 0 := by
      rw [h0] at key
      simp only [map_zero, Complex.ofReal_zero, zero_mul, mul_eq_zero] at key
      rcases key with h | h
      · exact h
      · exact (Polynomial.map_eq_zero_iff (starRingEnd ℂ).injective).1 h
    rw [this, h0]; simp
  · have hκ0 : ((Complex.normSq κ : ℝ) : ℂ) ≠ 0 := by
      simpa using h0
    have hd : f ∣ Polynomial.X ^ (2 * s) := by
      have h1 : f ∣ Polynomial.C ((Complex.normSq κ : ℝ) : ℂ) * Polynomial.X ^ (2 * s) :=
        ⟨_, key.symm⟩
      exact ((Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hκ0)).dvd_mul_left).1 h1
    obtain ⟨j, -, u, hu⟩ := (dvd_prime_pow Polynomial.prime_X _).1 hd
    obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.1 u.isUnit
    have hev : ∀ z : ℂ, f.eval z * c = z ^ j := fun z => by
      have := congrArg (Polynomial.eval z) hu
      rwa [Polynomial.eval_mul, ← hcu, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        at this
    have hc0 : c ≠ 0 := hc.ne_zero
    have h1 : κ * c = 1 := by rw [← hf1, hev, one_pow]
    have hev2 : ∀ z : ℂ, f.eval z = z ^ j * κ := fun z => by
      apply mul_right_cancel₀ hc0
      rw [hev, mul_assoc, h1, mul_one]
    have hj : j = s := by
      have h2 := h 2 two_ne_zero
      rw [← hf, hev2, map_mul, map_pow] at h2
      have h3 := mul_right_cancel₀ (Complex.normSq_pos.2 h0).ne' h2
      have h4 : Complex.normSq ((2 : ℝ) : ℂ) = 2 ^ 2 := by rw [Complex.normSq_ofReal]; norm_num
      rw [h4, ← pow_mul] at h3
      have := pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h3
      omega
    rw [hev2, hj]
end Q1

section Q2
open MvPolynomial

/-- Every nonzero element of a factorial domain is a square times a squarefree element. -/
lemma sq_free {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R] (q : R) (hq : q ≠ 0) :
    ∃ s q0 : R, q = s ^ 2 * q0 ∧ Squarefree q0 := by
  induction q using (wellFounded_dvdNotUnit (α := R)).induction with
  | _ q ih =>
    by_cases h : Squarefree q
    · exact ⟨1, q, by ring, h⟩
    · unfold Squarefree at h
      push Not at h
      obtain ⟨x, ⟨y, hy⟩, hx⟩ := h
      have hy0 : y ≠ 0 := by rintro rfl; exact hq (by rw [hy, mul_zero])
      have hx0 : x ≠ 0 := by rintro rfl; exact hq (by rw [hy]; ring)
      obtain ⟨s, q0, h1, h2⟩ := ih y ⟨hy0, x * x, fun hu => hx (isUnit_of_mul_isUnit_left hu),
        by rw [hy]; ring⟩ hy0
      exact ⟨x * s, q0, by rw [hy, h1]; ring, h2⟩

/-- If a common multiplier turns every minor into a square and the minors generate a power of an
irreducible element, then the multiplier is a square up to that element. -/
lemma sq_class {R ι : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (S : Finset ι)
    (q N : R) (hN : Irreducible N) (hq : q ≠ 0) (m z : ι → R) (h : ∀ i, q * m i = z i ^ 2)
    (k : ℕ) (hk : k ≠ 0) (c : R) (hc : IsUnit c) (hs : ∑ i ∈ S, m i = c * N ^ k) :
    ∃ s c : R, IsUnit c ∧ (q = c * s ^ 2 ∨ q = c * N * s ^ 2) := by
  obtain ⟨s, q0, h1, h2⟩ := sq_free q hq
  have hs0 : s ≠ 0 := by rintro rfl; exact hq (by rw [h1]; ring)
  have hq0 : q0 ≠ 0 := by rintro rfl; exact hq (by rw [h1]; ring)
  have hd : ∀ i, q0 ∣ m i := by
    intro i
    have h3 : s ^ 2 ∣ z i ^ 2 := ⟨q0 * m i, by rw [← h i, h1]; ring⟩
    obtain ⟨y, hy⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 h3
    have h4 : q0 * m i = y ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hs0)
      rw [← mul_assoc, ← h1, h i, hy]; ring
    obtain ⟨w, hw⟩ := (h2.dvd_pow_iff_dvd two_ne_zero).1 (Dvd.intro _ h4)
    refine ⟨w ^ 2, ?_⟩
    apply mul_left_cancel₀ hq0
    rw [h4, hw]; ring
  have h5 : q0 ∣ N := by
    have : q0 ∣ c * N ^ k := hs ▸ Finset.dvd_sum fun i _ => hd i
    exact (h2.dvd_pow_iff_dvd hk).1 ((hc.dvd_mul_left).1 this)
  obtain ⟨e, he⟩ := h5
  rcases hN.isUnit_or_isUnit he with hu | hu
  · exact ⟨s, q0, hu, Or.inl (by rw [h1]; ring)⟩
  · obtain ⟨u, rfl⟩ := hu
    refine ⟨s, ↑u⁻¹, u⁻¹.isUnit, Or.inr ?_⟩
    rw [h1, he]
    linear_combination -(s ^ 2 * q0) * u.inv_mul

/-- The division step of the descent. -/
lemma dstep {R : Type*} [CommRing R] [IsDomain R] (σ : R →+* R)
    {w : Fin 8 → Fin 8 → R} {F : Fin 8 → R} {d r : R} (hr : Prime r) (hrd : r ∣ d)
    (h : ∀ i j, F i * σ (F j) + σ (F i) * F j = d * w i j) (h2 : IsUnit (2 : R)) :
    ∃ G : Fin 8 → R, (∀ i, F i = r * G i) ∨ (∀ i, σ (F i) = r * G i) := by
  have hii : ∀ i, r ∣ F i ∨ r ∣ σ (F i) := by
    intro i
    have h1 : r ∣ 2 * (F i * σ (F i)) := by
      rw [show 2 * (F i * σ (F i)) = d * w i i by rw [← h i i]; ring]
      exact hrd.mul_right _
    exact hr.dvd_or_dvd ((h2.dvd_mul_left).1 h1)
  have key : (∀ i, r ∣ F i) ∨ (∀ i, r ∣ σ (F i)) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨i, hi⟩, j, hj⟩ := hc
    have h1 := (hii i).resolve_left hi
    have h3 : r ∣ F i * σ (F j) + σ (F i) * F j := h i j ▸ hrd.mul_right _
    have h4 : r ∣ F i * σ (F j) := (dvd_add_left (h1.mul_right _)).1 h3
    rcases hr.dvd_or_dvd h4 with h5 | h5
    · exact hi h5
    · exact hj h5
  rcases key with hk | hk
  · choose G hG using hk
    exact ⟨G, Or.inl hG⟩
  · choose G hG using hk
    exact ⟨G, Or.inr hG⟩

/-- Descent for primes that do not divide all entries. -/
lemma descD {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (σ : R →+* R) (hσ : ∀ x, σ (σ x) = x) (h2 : IsUnit (2 : R))
    {w : Fin 8 → Fin 8 → R} (d : R) :
    d ≠ 0 → σ d = d → (∀ r, Prime r → r ∣ d → ¬ ∀ i j, r ∣ w i j) →
    ∀ F : Fin 8 → R, (∀ i j, F i * σ (F j) + σ (F i) * F j = d * w i j) →
    ∃ (G : Fin 8 → R) (c : R), IsUnit c ∧ σ c = c ∧
      ∀ i j, G i * σ (G j) + σ (G i) * G j = c * w i j := by
  induction d using (wellFounded_dvdNotUnit (α := R)).induction with
  | _ d ih =>
    intro hd0 hdσ hp F hF
    by_cases hu : IsUnit d
    · exact ⟨F, d, hu, hdσ, hF⟩
    obtain ⟨r, hr, hrd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
    have hrp : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.1 hr
    let e : R ≃+* R := RingEquiv.ofRingHom σ σ (RingHom.ext hσ) (RingHom.ext hσ)
    have hrp' : Prime (σ r) := (MulEquiv.prime_iff (e : R ≃* R)).2 hrp
    have hrd' : σ r ∣ d := by rw [← hdσ]; exact map_dvd σ hrd
    have hr0 : r ≠ 0 := hrp.ne_zero
    have hr0' : σ r ≠ 0 := hrp'.ne_zero
    obtain ⟨d1, hd1⟩ := hrd
    obtain ⟨G, hG⟩ : ∃ G : Fin 8 → R, ∀ i j,
        r * σ r * (G i * σ (G j) + σ (G i) * G j) = d * w i j := by
      obtain ⟨G, hG | hG⟩ := dstep σ hrp ⟨d1, hd1⟩ hF h2
      · refine ⟨G, fun i j => ?_⟩
        rw [← hF i j, hG i, hG j, map_mul, map_mul]; ring
      · refine ⟨G, fun i j => ?_⟩
        have hG' : ∀ i, F i = σ r * σ (G i) := fun i => by rw [← map_mul, ← hG i, hσ]
        rw [← hF i j, hG i, hG j, hG' i, hG' j]; ring
    have h3 : ∀ i j, σ r * (G i * σ (G j) + σ (G i) * G j) = d1 * w i j := fun i j => by
      apply mul_left_cancel₀ hr0
      rw [← mul_assoc, hG i j, hd1]; ring
    have h4 : σ r ∣ d1 := by
      by_contra hn
      exact hp _ hrp' hrd' fun i j =>
        (hrp'.dvd_or_dvd (Dvd.intro _ (h3 i j))).resolve_left hn
    obtain ⟨d2, hd2⟩ := h4
    have hdd : d = r * σ r * d2 := by rw [hd1, hd2]; ring
    have hd20 : d2 ≠ 0 := by rintro rfl; exact hd0 (by rw [hdd, mul_zero])
    refine ih d2 ⟨hd20, r * σ r, fun h => hrp.not_isUnit (isUnit_of_mul_isUnit_left h),
      by rw [hdd]; ring⟩ hd20 ?_ ?_ G ?_
    · apply mul_left_cancel₀ (mul_ne_zero hr0 hr0')
      rw [← hdd]
      conv_rhs => rw [← hdσ, hdd]
      rw [map_mul, map_mul, hσ]; ring
    · intro p hpp hpd
      exact hp p hpp (hdd ▸ hpd.mul_left _)
    · intro i j
      apply mul_left_cancel₀ hr0'
      rw [h3 i j, hd2]; ring

/-- Descent with one real prime `N` that may divide all entries. -/
lemma descN {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (σ : R →+* R) (hσ : ∀ x, σ (σ x) = x) (h2 : IsUnit (2 : R))
    {w : Fin 8 → Fin 8 → R} {N : R} (hN : Prime N) (hNσ : σ N = N)
    (hw : ∀ r, Prime r → (∀ i j, r ∣ w i j) → N ∣ r) (d : R) (hd0 : d ≠ 0) (hdσ : σ d = d)
    (hNd : ¬ N ∣ d) : ∀ (k : ℕ) (F : Fin 8 → R),
    (∀ i j, F i * σ (F j) + σ (F i) * F j = N ^ k * d * w i j) →
    ∃ (G : Fin 8 → R) (c : R), IsUnit c ∧ σ c = c ∧
      ((∀ i j, G i * σ (G j) + σ (G i) * G j = c * w i j) ∨
        ∃ w' : Fin 8 → Fin 8 → R, (∀ i j, w i j = N * w' i j) ∧
          ∀ i j, G i * σ (G j) + σ (G i) * G j = c * w' i j) := by
  have step : ∀ (k : ℕ) (F : Fin 8 → R),
      (∀ i j, F i * σ (F j) + σ (F i) * F j = N ^ (k + 1) * d * w i j) →
      ∃ G : Fin 8 → R, ∀ i j, N * (G i * σ (G j) + σ (G i) * G j) = N ^ k * d * w i j := by
    intro k F hF
    have hq : ∀ G : Fin 8 → R, (∀ i j, N * N * (G i * σ (G j) + σ (G i) * G j) =
        N ^ (k + 1) * d * w i j) →
        ∃ G : Fin 8 → R, ∀ i j, N * (G i * σ (G j) + σ (G i) * G j) = N ^ k * d * w i j :=
      fun G hG => ⟨G, fun i j => by
        apply mul_left_cancel₀ hN.ne_zero
        rw [← mul_assoc, hG i j]; ring⟩
    obtain ⟨G, hG | hG⟩ := dstep σ hN ⟨N ^ k * d, by ring⟩ hF h2
    · refine hq G fun i j => ?_
      rw [← hF i j, hG i, hG j, map_mul, map_mul, hNσ]; ring
    · refine hq G fun i j => ?_
      have hG' : ∀ i, F i = N * σ (G i) := fun i => by rw [← hNσ, ← map_mul, ← hG i, hσ]
      rw [← hF i j, hG i, hG j, hG' i, hG' j]; ring
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    intro F hF
    obtain ⟨G, c, hc, hcσ, hG⟩ := descD σ hσ h2 d hd0 hdσ
      (fun r hr hrd hrw => hNd ((hw r hr hrw).trans hrd)) F (by simpa using hF)
    exact ⟨G, c, hc, hcσ, Or.inl hG⟩
  | one =>
    intro F hF
    obtain ⟨G, hG⟩ := step 0 F hF
    have hdv : ∀ i j, N ∣ w i j := fun i j => by
      have : N ∣ d * w i j := ⟨_, by rw [hG i j]; ring⟩
      exact (hN.dvd_or_dvd this).resolve_left hNd
    choose w' hw' using hdv
    obtain ⟨G', c, hc, hcσ, hG'⟩ := descD σ hσ h2 (w := w') d hd0 hdσ
      (fun r hr hrd hrw => hNd ((hw r hr fun i j => by
        rw [hw' i j]; exact (hrw i j).mul_left _).trans hrd)) G (fun i j => by
        apply mul_left_cancel₀ hN.ne_zero
        rw [hG i j, hw' i j]; ring)
    exact ⟨G', c, hc, hcσ, Or.inr ⟨w', hw', hG'⟩⟩
  | more k ih _ =>
    intro F hF
    obtain ⟨G, hG⟩ := step (k + 1) F hF
    exact ih G fun i j => by
      apply mul_left_cancel₀ hN.ne_zero
      rw [hG i j]; ring
end Q2

section Q3
open MvPolynomial Matrix

lemma eval_scale {P : MvPolynomial (Fin 8) ℝ} {n : ℕ} (h : P.IsHomogeneous n) (t : ℝ)
    (x : Fin 8 → ℝ) : eval (fun i => t * x i) P = t ^ n * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = n := by
    have := h (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

lemma sph {x : Fin 8 → ℝ} (hx : x ≠ 0) : ∃ r : ℝ, 0 < r ∧ ∃ u : Fin 8 → ℝ,
    ∑ i, u i * u i = 1 ∧ x = fun i => r * u i := by
  have hp : 0 < ∑ i, x i * x i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  have hr := Real.sqrt_pos.2 hp
  refine ⟨_, hr, fun i => (√(∑ i, x i * x i))⁻¹ * x i, ?_, ?_⟩
  · have : ∀ i, (√(∑ i, x i * x i))⁻¹ * x i * ((√(∑ i, x i * x i))⁻¹ * x i) =
        (√(∑ i, x i * x i) * √(∑ i, x i * x i))⁻¹ * (x i * x i) := fun i => by
      rw [mul_inv]; ring
    simp only [this, ← Finset.mul_sum]
    rw [Real.mul_self_sqrt hp.le]
    exact inv_mul_cancel₀ hp.ne'
  · funext i
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

lemma hom_ext {f g : MvPolynomial (Fin 8) ℝ} {n : ℕ} (hf : f.IsHomogeneous n)
    (hg : g.IsHomogeneous n) (h : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → eval u f = eval u g) :
    f = g := by
  have h1 : X 0 * f = X 0 * g := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_mul, map_mul, eval_X]
    by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨r, -, u, hu, rfl⟩ := sph hx
      rw [eval_scale hf, eval_scale hg, h u hu]
  exact mul_left_cancel₀ (X_ne_zero 0) h1

lemma vv (a b c d : Fin 8 → ℝ) :
    vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A rank-two orthogonal projection written with two orthogonal vectors of its image. -/
lemma proj_two {Q : Matrix (Fin 8) (Fin 8) ℝ} (h1 : Q.transpose = Q) (h2 : Q * Q = Q)
    (h3 : Q.trace = 2) {p q : Fin 8 → ℝ} (hp : Q.mulVec p = p) (hq : Q.mulVec q = q)
    (hpq : p ⬝ᵥ q = 0) (i j : Fin 8) :
    (q ⬝ᵥ q) * (p i * p j) + (p ⬝ᵥ p) * (q i * q j) = (p ⬝ᵥ p) * (q ⬝ᵥ q) * Q i j := by
  have hqp : q ⬝ᵥ p = 0 := by rw [dotProduct_comm]; exact hpq
  have e1 : ∀ v : Fin 8 → ℝ, Q.mulVec v = v → Q * vecMulVec v v = vecMulVec v v := fun v hv => by
    rw [Matrix.mul_vecMulVec, hv]
  have e2 : ∀ v : Fin 8 → ℝ, Q.mulVec v = v → vecMulVec v v * Q = vecMulVec v v := fun v hv => by
    rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, h1, hv]
  have ht : ∀ v : Fin 8 → ℝ, (vecMulVec v v).trace = v ⬝ᵥ v := fun v => by
    simp [Matrix.trace, vecMulVec_apply, dotProduct]
  obtain ⟨D, hD⟩ : ∃ D, D = ((p ⬝ᵥ p) * (q ⬝ᵥ q)) • Q - (q ⬝ᵥ q) • vecMulVec p p -
    (p ⬝ᵥ p) • vecMulVec q q := ⟨_, rfl⟩
  have hDt : D.transpose = D := by
    rw [hD]
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, h1, Matrix.transpose_vecMulVec]
  have hDD : D * D = ((p ⬝ᵥ p) * (q ⬝ᵥ q)) • D := by
    rw [hD]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, h2, e1 p hp,
      e1 q hq, e2 p hp, e2 q hq, vv, hpq, hqp, zero_smul, smul_zero]
    module
  have hDtr : D.trace = 0 := by
    rw [hD]
    simp only [Matrix.trace_sub, Matrix.trace_smul, h3, ht, smul_eq_mul]
    ring
  have hz : ∑ i, ∑ j, D i j * D i j = 0 := by
    have : (D * D.transpose).trace = 0 := by rw [hDt, hDD, Matrix.trace_smul, hDtr, smul_zero]
    simpa [Matrix.trace, Matrix.mul_apply] using this
  have h0 : D i j = 0 := by
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_self_nonneg (D i j)).1 hz i (Finset.mem_univ i)
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_self_nonneg (D i j)).1 h4 j (Finset.mem_univ j))
  rw [hD] at h0
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul] at h0
  linarith

lemma ev_real (p : MvPolynomial (Fin 8) ℝ) (x : Fin 8 → ℝ) :
    eval (fun i => ((x i : ℝ) : ℂ)) (map Complex.ofRealHom p) = ((eval x p : ℝ) : ℂ) :=
  (MvPolynomial.map_eval Complex.ofRealHom x p).symm

lemma ev_conj (p : MvPolynomial (Fin 8) ℂ) (x : Fin 8 → ℝ) :
    eval (fun i => ((x i : ℝ) : ℂ)) (map (starRingEnd ℂ) p) =
      starRingEnd ℂ (eval (fun i => ((x i : ℝ) : ℂ)) p) := by
  rw [MvPolynomial.map_eval]
  congr 2
  funext i
  simp

lemma ev_diff (p : MvPolynomial (Fin 8) ℂ) :
    Differentiable ℝ (fun x : Fin 8 → ℝ => eval (fun i => ((x i : ℝ) : ℂ)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (Complex.ofRealCLM.differentiable.comp (differentiable_apply i))

/-- A polynomial that is homogeneous of degree one on real lines is a linear form. -/
lemma lin (p : MvPolynomial (Fin 8) ℂ)
    (h : ∀ x : Fin 8 → ℝ, x ≠ 0 → ∀ t : ℝ, eval (fun i => ((t * x i : ℝ) : ℂ)) p =
      (t : ℂ) * eval (fun i => ((x i : ℝ) : ℂ)) p) :
    ∃ M : Fin 8 → ℂ, ∀ x : Fin 8 → ℝ, x ≠ 0 →
      eval (fun i => ((x i : ℝ) : ℂ)) p = ∑ j, (x j : ℂ) * M j := by
  set f := fun x : Fin 8 → ℝ => eval (fun i => ((x i : ℝ) : ℂ)) p with hf
  let L := fderiv ℝ f 0
  refine ⟨fun j => L (Pi.single j 1), fun x hx => ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
  have h2 : HasFDerivAt f L ((0 : ℝ) • x) := by
    rw [zero_smul]; exact (ev_diff p 0).hasFDerivAt
  have h3 : HasDerivAt (f ∘ fun t : ℝ => t • x) (L x) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) h2 h1
  have h4 : (f ∘ fun t : ℝ => t • x) = fun t : ℝ => (t : ℂ) * f x := by
    funext t; exact h x hx t
  have h5 : HasDerivAt (fun t : ℝ => (t : ℂ) * f x) (1 * f x) 0 :=
    (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (f x)
  rw [h4] at h3
  have h6 : f x = L x := by rw [← one_mul (f x)]; exact h5.unique h3
  show f x = _
  rw [h6]
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (x j) : Fin 8 → ℝ) = x j • Pi.single j 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, Complex.real_smul]
end Q3

section Q3b
open MvPolynomial
/-- A real polynomial that scales like a homogeneous one is homogeneous. -/
lemma homog_of_eval {p : MvPolynomial (Fin 8) ℝ} {d : ℕ}
    (h : ∀ (t : ℝ) (x : Fin 8 → ℝ), eval (fun i => t * x i) p = t ^ d * eval x p) : p.IsHomogeneous d := by
  have h0 : ∀ k, k ≠ d → homogeneousComponent k p = 0 := by
    intro k hk
    refine MvPolynomial.funext fun x => ?_
    let f : Polynomial ℝ := ∑ k ∈ Finset.range (p.totalDegree + 1),
      Polynomial.C (eval x (homogeneousComponent k p)) * Polynomial.X ^ k -
      Polynomial.C (eval x p) * Polynomial.X ^ d
    have hf : f = 0 := by
      refine Polynomial.funext fun t => ?_
      simp only [f, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
      have h1 := h t x
      conv_lhs at h1 => rw [← sum_homogeneousComponent p]
      rw [map_sum] at h1
      simp only [eval_scale (homogeneousComponent_isHomogeneous _ p)] at h1
      rw [sub_eq_zero, mul_comm (eval x p), ← h1]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have h2 := congrArg (fun q => Polynomial.coeff q k) hf
    simp only [f, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      if_neg hk, mul_zero, sub_zero, mul_ite, mul_one, Polynomial.coeff_zero, Finset.sum_ite_eq] at h2
    rw [map_zero]
    by_cases h3 : k ∈ Finset.range (p.totalDegree + 1)
    · rwa [if_pos h3] at h2
    · rw [homogeneousComponent_eq_zero k p (by simpa using h3), map_zero]
  have h1 : p = homogeneousComponent d p := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    by_cases h3 : d ∈ Finset.range (p.totalDegree + 1)
    · exact Finset.sum_eq_single_of_mem d h3 fun k _ hk => h0 k hk
    · rw [homogeneousComponent_eq_zero d p (by simpa using h3)]
      exact Finset.sum_eq_zero fun k hk => h0 k fun h => h3 (h ▸ hk)
  rw [h1]
  exact homogeneousComponent_isHomogeneous _ _

end Q3b

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.T2

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.U1
section E0
open MvPolynomial

/-- The squared norm is irreducible over the complex numbers. -/
lemma irr6 : Irreducible (∑ i, X i * X i : MvPolynomial (Fin 6) ℂ) := by
  have h1 : Irreducible (sumSMulXSMulY (Finsupp.equivFunOnFinite.symm (fun _ : Fin 3 => (1 : ℂ)))) := by
    refine irreducible_sumSMulXSMulY _ ?_ ?_
    · exact ⟨0, by simp, 1, by simp, by decide⟩
    · intro r hr
      exact isUnit_of_dvd_one (by simpa using hr 0)
  have h2 : sumSMulXSMulY (Finsupp.equivFunOnFinite.symm (fun _ : Fin 3 => (1 : ℂ))) =
      ∑ k : Fin 3, X (Sum.inl k) * X (Sum.inr k) := by
    rw [sumSMulXSMulY, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [h2] at h1
  have hI : (C Complex.I * C Complex.I : MvPolynomial (Fin 6) ℂ) = -1 := by
    rw [← C_mul, Complex.I_mul_I]; simp
  have hI' : (C Complex.I * C Complex.I : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) = -1 := by
    rw [← C_mul, Complex.I_mul_I]; simp
  have hh : (C (1 / 2) : MvPolynomial (Fin 6) ℂ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 6) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
  have hh' : (C (1 / 2) : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]
    norm_num
  let a : Fin 3 → Fin 6 := ![0, 2, 4]
  let b : Fin 3 → Fin 6 := ![1, 3, 5]
  let P : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) ℂ :=
    fun k => C (1 / 2) * (X (Sum.inl k) + X (Sum.inr k))
  let Q : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) ℂ :=
    fun k => C (1 / 2) * (C Complex.I * (X (Sum.inr k) - X (Sum.inl k)))
  let φ : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 6) ℂ :=
    aeval (Sum.elim (fun k => X (a k) + C Complex.I * X (b k))
      (fun k => X (a k) - C Complex.I * X (b k)))
  let ψ : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 3 ⊕ Fin 3) ℂ :=
    aeval ![P 0, Q 0, P 1, Q 1, P 2, Q 2]
  have hφC : ∀ c, φ (C c) = C c := fun c => φ.commutes c
  have hψC : ∀ c, ψ (C c) = C c := fun c => ψ.commutes c
  have hφl : ∀ k, φ (X (Sum.inl k)) = X (a k) + C Complex.I * X (b k) := fun k => by simp [φ]
  have hφr : ∀ k, φ (X (Sum.inr k)) = X (a k) - C Complex.I * X (b k) := fun k => by simp [φ]
  have hφP : ∀ k, φ (P k) = X (a k) := fun k => by
    simp only [P, map_mul, map_add, hφC, hφl, hφr]
    linear_combination X (a k) * hh
  have hφQ : ∀ k, φ (Q k) = X (b k) := fun k => by
    simp only [Q, map_mul, map_sub, hφC, hφl, hφr]
    linear_combination X (b k) * hh - 2 * C (1 / 2) * X (b k) * hI
  have hψa : ∀ k, ψ (X (a k)) = P k := fun k => by fin_cases k <;> simp [ψ, a]
  have hψb : ∀ k, ψ (X (b k)) = Q k := fun k => by fin_cases k <;> simp [ψ, b]
  let e : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 6) ℂ := by
    refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
    · refine MvPolynomial.algHom_ext fun i => ?_
      show φ (ψ (X i)) = X i
      fin_cases i
      · exact (congrArg φ (hψa 0)).trans (hφP 0)
      · exact (congrArg φ (hψb 0)).trans (hφQ 0)
      · exact (congrArg φ (hψa 1)).trans (hφP 1)
      · exact (congrArg φ (hψb 1)).trans (hφQ 1)
      · exact (congrArg φ (hψa 2)).trans (hφP 2)
      · exact (congrArg φ (hψb 2)).trans (hφQ 2)
    · refine MvPolynomial.algHom_ext fun i => ?_
      show ψ (φ (X i)) = X i
      rcases i with k | k
      · rw [hφl, map_add, map_mul, hψC, hψa, hψb]
        simp only [P, Q]
        linear_combination X (Sum.inl k) * hh' + C (1 / 2) * (X (Sum.inr k) - X (Sum.inl k)) * hI'
      · rw [hφr, map_sub, map_mul, hψC, hψa, hψb]
        simp only [P, Q]
        linear_combination X (Sum.inr k) * hh' - C (1 / 2) * (X (Sum.inr k) - X (Sum.inl k)) * hI'
  have h3 := (MulEquiv.irreducible_iff (e : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ ≃* MvPolynomial (Fin 6) ℂ)).2 h1
  have h4 : e (∑ k : Fin 3, X (Sum.inl k) * X (Sum.inr k)) = ∑ i, X i * X i := by
    show φ _ = _
    simp only [map_sum, map_mul, hφl, hφr]
    simp only [Fin.sum_univ_three, Fin.sum_univ_six, a, b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -(X 1 * X 1 + X 3 * X 3 + X 5 * X 5) * hI
  rw [← h4]
  exact h3


end E0
end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.U1

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.U1
section E1
open MvPolynomial

variable {σ : Type*}

/-- Grading by a formal variable. -/
noncomputable def Phi : MvPolynomial σ ℂ →ₐ[ℂ] Polynomial (MvPolynomial σ ℂ) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X

lemma Phi_hom {p : MvPolynomial σ ℂ} {m : ℕ} (h : p.IsHomogeneous m) :
    Phi p = Polynomial.C p * Polynomial.X ^ m := by
  have e : p = ∑ d ∈ p.support, C (coeff d p) * d.prod fun i k => X i ^ k := by
    conv_lhs => rw [p.as_sum]
    exact Finset.sum_congr rfl fun d _ => monomial_eq
  have e2 : Phi p = ∑ d ∈ p.support, Phi (C (coeff d p) * d.prod fun i k => X i ^ k) := by
    rw [← map_sum, ← e]
  rw [e2]
  conv_rhs => rw [e, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i ∈ d.support, d i = m := by
    have := h (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  have h2 : Phi (C (coeff d p) : MvPolynomial σ ℂ) = Polynomial.C (C (coeff d p)) := by
    unfold Phi; rw [aeval_C]; rfl
  have h3 : ∀ i, Phi (X i : MvPolynomial σ ℂ) = Polynomial.C (X i) * Polynomial.X := fun i => by
    unfold Phi; rw [aeval_X]
  rw [map_mul, h2, Finsupp.prod, map_prod, map_mul, map_prod]
  simp only [map_pow, h3, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

lemma Phi_coeff (f : MvPolynomial σ ℂ) (j : ℕ) : (Phi f).coeff j = homogeneousComponent j f := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp only [Phi_hom (homogeneousComponent_isHomogeneous _ f), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (homogeneousComponent_eq_zero j f (by simpa using h)).symm

/-- Factors of a nonzero homogeneous polynomial are homogeneous. -/
lemma hom_fac {f g : MvPolynomial σ ℂ} {m : ℕ} (h : (f * g).IsHomogeneous m) (h0 : f * g ≠ 0) :
    ∃ k l, k + l = m ∧ f.IsHomogeneous k ∧ g.IsHomogeneous l := by
  have h1 := Phi_hom h
  rw [map_mul] at h1
  have hr : Polynomial.C (f * g) * Polynomial.X ^ m ≠ 0 :=
    mul_ne_zero (by simpa using h0) (pow_ne_zero _ Polynomial.X_ne_zero)
  have hF : Phi f ≠ 0 := fun h2 => hr (by rw [← h1, h2, zero_mul])
  have hG : Phi g ≠ 0 := fun h2 => hr (by rw [← h1, h2, mul_zero])
  have e1 := congrArg Polynomial.natDegree h1
  have e2 := congrArg Polynomial.natTrailingDegree h1
  rw [Polynomial.natDegree_mul hF hG, Polynomial.natDegree_C_mul_X_pow _ _ h0] at e1
  rw [Polynomial.natTrailingDegree_mul hF hG, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.natTrailingDegree_monomial h0] at e2
  have e3 := Polynomial.natTrailingDegree_le_natDegree (Phi f)
  have e4 := Polynomial.natTrailingDegree_le_natDegree (Phi g)
  have key : ∀ q : MvPolynomial σ ℂ, (Phi q).natTrailingDegree = (Phi q).natDegree →
      q.IsHomogeneous (Phi q).natDegree := by
    intro q hq
    have h3 : ∀ j, j ≠ (Phi q).natDegree → homogeneousComponent j q = 0 := by
      intro j hj
      rw [← Phi_coeff]
      rcases lt_or_gt_of_ne hj with h4 | h4
      · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hq ▸ h4)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt h4
    have h5 : q = homogeneousComponent (Phi q).natDegree q := by
      conv_lhs => rw [← sum_homogeneousComponent q]
      by_cases h6 : (Phi q).natDegree ∈ Finset.range (q.totalDegree + 1)
      · exact Finset.sum_eq_single_of_mem _ h6 fun k _ hk => h3 k hk
      · rw [homogeneousComponent_eq_zero _ q (by simpa using h6)]
        exact Finset.sum_eq_zero fun k hk => h3 k fun h => h6 (h ▸ hk)
    have h7 := homogeneousComponent_isHomogeneous (Phi q).natDegree q
    rwa [← h5] at h7
  exact ⟨_, _, e1, key f (by omega), key g (by omega)⟩

end E1
end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.U1

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.U1
section E2
open MvPolynomial Matrix
open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1 (hom_ext N_hom N_eval four)

lemma pick {t : Fin 7 → ℝ} (ht : Function.Injective t) {a b : Fin 7} (hab : b ≠ a) :
    ∃ c d, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧ ∀ e, e ≠ a → 0 ≤ (t e - t c) * (t e - t d) := by
  let L := Finset.univ.filter fun e => e ≠ a ∧ t e < t b
  let U := Finset.univ.filter fun e => e ≠ a ∧ t b < t e
  have hLU : (Finset.univ.erase a).erase b ⊆ L ∪ U := by
    intro e he
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at he
    simp only [L, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne (fun h => he.1 (ht h) : t e ≠ t b) with h | h
    · exact Or.inl ⟨he.2, h⟩
    · exact Or.inr ⟨he.2, h⟩
  have h5 : 5 ≤ L.card + U.card := by
    have h1 := (Finset.card_le_card hLU).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem (by simp [hab]), Finset.card_erase_of_mem (Finset.mem_univ _)] at h1
    simpa using h1
  rcases (by omega : 2 ≤ L.card ∨ 2 ≤ U.card) with h | h
  · obtain ⟨c, hc, hc'⟩ := L.exists_min_image t (Finset.card_pos.1 (by omega))
    obtain ⟨d, hd, hd'⟩ := (L.erase c).exists_min_image t
      (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hc]; omega))
    have hd1 := Finset.mem_erase.1 hd
    have c1 := (Finset.mem_filter.1 hc).2
    have d1 := (Finset.mem_filter.1 hd1.2).2
    refine ⟨c, d, c1.1, fun h => c1.2.ne (by rw [h]), d1.1, fun h => d1.2.ne (by rw [h]), hd1.1.symm,
      fun e he => ?_⟩
    by_cases h1 : t e < t b
    · have he1 : e ∈ L := by simp [L, he, h1]
      by_cases h2 : e = c
      · rw [h2, sub_self, zero_mul]
      · exact mul_nonneg (sub_nonneg.2 (hc' e he1)) (sub_nonneg.2 (hd' e (Finset.mem_erase.2 ⟨h2, he1⟩)))
    · push Not at h1
      exact mul_nonneg (by linarith [c1.2]) (by linarith [d1.2])
  · obtain ⟨c, hc, hc'⟩ := U.exists_max_image t (Finset.card_pos.1 (by omega))
    obtain ⟨d, hd, hd'⟩ := (U.erase c).exists_max_image t
      (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hc]; omega))
    have hd1 := Finset.mem_erase.1 hd
    have c1 := (Finset.mem_filter.1 hc).2
    have d1 := (Finset.mem_filter.1 hd1.2).2
    refine ⟨c, d, c1.1, fun h => c1.2.ne (by rw [h]), d1.1, fun h => d1.2.ne (by rw [h]), hd1.1.symm,
      fun e he => ?_⟩
    by_cases h1 : t b < t e
    · have he1 : e ∈ U := by simp [U, he, h1]
      by_cases h2 : e = c
      · rw [h2, sub_self, zero_mul]
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hc' e he1))
          (sub_nonpos.2 (hd' e (Finset.mem_erase.2 ⟨h2, he1⟩)))
    · push Not at h1
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [c1.2]) (by linarith [d1.2])

variable {R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ} {t : Fin 7 → ℝ} {P : Fin 7 → Fin 8 → MvPolynomial (Fin 8) ℝ}

/-- The frame matrix. -/
noncomputable def Fr (P : Fin 7 → Fin 8 → MvPolynomial (Fin 8) ℝ) (u : Fin 8 → ℝ) : Matrix (Fin 7) (Fin 8) ℝ :=
  Matrix.of fun a i => eval u (P a i)

/-- The data of the statement in matrix form. -/
def Dat (R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) (t : Fin 7 → ℝ) (P : Fin 7 → Fin 8 → MvPolynomial (Fin 8) ℝ) : Prop :=
  ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → Fr P u * (Fr P u)ᵀ = 1 ∧ (∀ a, ∑ i, u i * eval u (P a i) = 0) ∧
    (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) = (Fr P u)ᵀ * diagonal t * Fr P u ∧
    (Fr P u)ᵀ * Fr P u = 1 - vecMulVec u u

lemma dat (hU : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (∀ a b, ∑ i, eval u (P a i) * eval u (P b i) = if a = b then 1 else 0) ∧
      (∀ a, ∑ i, u i * eval u (P a i) = 0) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        ∑ a, t a • Matrix.vecMulVec (fun i => eval u (P a i)) (fun i => eval u (P a i))) : Dat R t P := by
  intro u hu
  obtain ⟨h1, h2, h3⟩ := hU u hu
  refine ⟨?_, h2, ?_, ?_⟩
  · ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h1 a b
  · rw [h3]
    ext l i
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_diagonal, Matrix.smul_apply, vecMulVec_apply]
    simp only [Fr, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
    ring
  · let M : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of (Fin.cons u fun a i => eval u (P a i))
    have hM : M * Mᵀ = 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · simpa [M] using hu
      · simpa [M, (Fin.succ_ne_zero b).symm] using h2 b
      · have := h2 a
        simp only [mul_comm (u _)] at this
        simpa [M, Fin.succ_ne_zero a] using this
      · simpa [M] using h1 a b
    have hM' := mul_eq_one_comm.1 hM
    ext i j
    have := congrFun (congrFun hM' i) j
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at this
    rw [Matrix.sub_apply, ← this, Matrix.mul_apply, vecMulVec_apply]
    simp [M, Fr]

/-- The Jacobi polynomials. -/
noncomputable def Jp (R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) (l i : Fin 8) : MvPolynomial (Fin 8) ℝ :=
  ∑ j, ∑ k, X j * X k * C (R i j k l)

lemma Jp_hom (l i : Fin 8) : (Jp R l i).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun j _ => IsHomogeneous.sum _ _ _ fun k _ =>
    ((isHomogeneous_X ℝ j).mul (isHomogeneous_X ℝ k)).mul (isHomogeneous_C _ _)

lemma Jp_eval (u : Fin 8 → ℝ) (l i : Fin 8) : eval u (Jp R l i) = ∑ j, ∑ k, u j * u k * R i j k l := by
  simp [Jp]

lemma sumsq (hD : Dat R t P) (h3 : ∀ a i, (P a i).IsHomogeneous 3) (x y : ℝ) :
    ∃ w : Fin 8 → Fin 8 → MvPolynomial (Fin 8) ℝ, ∀ l i,
      ∑ a, C ((t a - x) * (t a - y)) * (P a l * P a i) = (∑ i, X i * X i) * w l i := by
  obtain ⟨N, hN⟩ : ∃ N : MvPolynomial (Fin 8) ℝ, N = ∑ i, X i * X i := ⟨_, rfl⟩
  have hNh : N.IsHomogeneous 2 := hN ▸ N_hom
  rw [← hN]
  refine ⟨fun l i => ∑ k, Jp R l k * Jp R k i - C (x + y) * (N * Jp R l i) +
    C (x * y) * (N * (C (if l = i then 1 else 0) * N - X l * X i)), fun l i => ?_⟩
  refine hom_ext (n := 6) (IsHomogeneous.sum _ _ _ fun a _ => ((h3 a l).mul (h3 a i)).C_mul _) ?_ fun u hu => ?_
  · refine hNh.mul (m := 2) (n := 4) ((IsHomogeneous.sub (IsHomogeneous.sum _ _ _ fun k _ =>
      (Jp_hom l k).mul (Jp_hom k i)) ((hNh.mul (Jp_hom l i)).C_mul _)).add ((hNh.mul (IsHomogeneous.sub
      (hNh.C_mul _) ((isHomogeneous_X ℝ l).mul (isHomogeneous_X ℝ i)))).C_mul _))
  · obtain ⟨k1, -, k3, k4⟩ := hD u hu
    have hNu : eval u N = 1 := by rw [hN, N_eval, hu]
    have e : (Fr P u)ᵀ * diagonal (fun a => (t a - x) * (t a - y)) * Fr P u =
        ((Fr P u)ᵀ * diagonal t * Fr P u) * ((Fr P u)ᵀ * diagonal t * Fr P u) -
        (x + y) • ((Fr P u)ᵀ * diagonal t * Fr P u) + (x * y) • ((Fr P u)ᵀ * Fr P u) := by
      have e1 : ((Fr P u)ᵀ * diagonal t * Fr P u) * ((Fr P u)ᵀ * diagonal t * Fr P u) =
          (Fr P u)ᵀ * (diagonal t * diagonal t) * Fr P u := by
        calc _ = (Fr P u)ᵀ * diagonal t * (Fr P u * (Fr P u)ᵀ) * diagonal t * Fr P u := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [k1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have e2 : diagonal (fun a => (t a - x) * (t a - y)) =
          diagonal t * diagonal t - (x + y) • diagonal t + (x * y) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by
        rw [Matrix.diagonal_mul_diagonal]
        ext a b
        by_cases hab : a = b
        · subst hab; simp; ring
        · simp [hab]
      rw [e1, e2]
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
    rw [← k3, k4] at e
    have e3 := congrFun (congrFun e l) i
    rw [Matrix.mul_apply] at e3
    simp only [Matrix.mul_diagonal] at e3
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.of_apply, vecMulVec_apply, Matrix.one_apply] at e3
    simp only [map_sum, map_mul, map_add, map_sub, eval_C, eval_X, hNu, Jp_eval, one_mul, mul_one]
    rw [← e3]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fr, Matrix.transpose_apply, Matrix.of_apply]
    ring

/-- The minors of two fields are divisible by the squared norm. -/
lemma minors (hD : Dat R t P) (h3 : ∀ a i, (P a i).IsHomogeneous 3) (ht : Function.Injective t)
    (a b : Fin 7) (i j : Fin 8) : (∑ i, X i * X i) ∣ P a i * P b j - P a j * P b i := by
  by_cases hab : b = a
  · subst hab
    exact ⟨0, by ring⟩
  obtain ⟨c, d, hca, hcb, hda, hdb, hcd, hq⟩ := pick ht hab
  obtain ⟨w, hw⟩ := sumsq hD h3 (t c) (t d)
  let S : Finset (Fin 7) := ((Finset.univ.erase a).erase c).erase d
  have hS : S.card ≤ 4 := by
    simp only [S]
    rw [Finset.card_erase_of_mem (by simp [hda, hcd.symm]), Finset.card_erase_of_mem (by simp [hca]),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  let q : Fin 7 → ℝ := fun e => (t e - t c) * (t e - t d)
  let v : Fin 7 → MvPolynomial (Fin 8) ℝ := fun e => P a i * P e j - P a j * P e i
  have h1 : ∑ e ∈ S, (C √(q e) * v e) ^ 2 = ∑ e, C (q e) * v e ^ 2 := by
    have : ∀ e ∈ S, (C √(q e) * v e) ^ 2 = C (q e) * v e ^ 2 := by
      intro e he
      have he' : e ≠ a := by
        simp only [S, Finset.mem_erase] at he; exact he.2.2.1
      rw [mul_pow, ← C_pow, Real.sq_sqrt (hq e he')]
    rw [Finset.sum_congr rfl this]
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at he
    rcases he with h | h | h
    · simp [q, h]
    · simp [q, h]
    · simp [v, h, mul_comm]
  have h2 : ∑ e, C (q e) * v e ^ 2 = (∑ i, X i * X i) *
      (P a i ^ 2 * w j j - 2 * P a i * P a j * w i j + P a j ^ 2 * w i i) := by
    calc _ = P a i ^ 2 * (∑ e, C (q e) * (P e j * P e j)) - 2 * P a i * P a j * (∑ e, C (q e) * (P e i * P e j)) +
          P a j ^ 2 * ∑ e, C (q e) * (P e i * P e i) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => by simp only [v]; ring
      _ = _ := by simp only [q]; rw [hw, hw, hw]; ring
  have hbS : b ∈ S := by simp [S, hab, hcb.symm, hdb.symm]
  have h4 := four S hS (fun e => C √(q e) * v e) (by rw [h1, h2]; exact Dvd.intro _ rfl) hbS
  have hqb : q b ≠ 0 := mul_ne_zero (sub_ne_zero.2 fun h => hcb (ht h).symm) (sub_ne_zero.2 fun h => hdb (ht h).symm)
  have hu : IsUnit (C √(q b) : MvPolynomial (Fin 8) ℝ) :=
    (isUnit_iff_ne_zero.2 (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (hq b hab) hqb.symm))).map C
  exact (hu.dvd_mul_left).1 h4

/-- The square of the iterated field. -/
lemma iter (hR : ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))) (hD : Dat R t P)
    (h3 : ∀ a i, (P a i).IsHomogeneous 3) (ht : Function.Injective t) (a : Fin 7) (i : Fin 8) :
    (aeval (P a) (P a i)) ^ 2 = (∑ i, X i * X i : MvPolynomial (Fin 8) ℝ) ^ 8 * X i ^ 2 := by
  have hev : ∀ (x : Fin 8 → ℝ) (q : MvPolynomial (Fin 8) ℝ),
      eval x (aeval (P a) q) = eval (fun i => eval x (P a i)) q := by
    intro x q
    induction q using MvPolynomial.induction_on with
    | C r => rw [aeval_C, eval_C]; exact eval_C r
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]
  refine hom_ext (n := 18) (((h3 a i).aeval _ (h3 a)).pow 2) ((N_hom.pow 8).mul ((isHomogeneous_X ℝ i).pow 2))
    fun u hu => ?_
  rw [map_pow, hev, map_mul, map_pow, N_eval, hu, map_pow, eval_X, one_pow, one_mul]
  obtain ⟨k1, k2, k3, k4⟩ := hD u hu
  set w : Fin 8 → ℝ := fun i => eval u (P a i) with hw
  have hw1 : ∑ i, w i * w i = 1 := by
    have := congrFun (congrFun k1 a) a
    rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
  obtain ⟨l1, l2, l3, l4⟩ := hD w hw1
  have hdual : (Matrix.of fun l i => ∑ j, ∑ k, w j * w k * R i j k l).mulVec u = t a • u := by
    refine OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.S1.duality (R := R) (Jac := fun S u => Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
      (fun S u => rfl) hR (t := t a) (P := P a) (fun x => ?_) hu hw1
    have h5 : ∀ l, ∑ i, Jp R l i * P a i = C (t a) * (∑ i, X i * X i) * P a l := by
      intro l
      refine hom_ext (n := 5) (IsHomogeneous.sum _ _ _ fun i _ => (Jp_hom l i).mul (h3 a i))
        ((N_hom.C_mul _).mul (h3 a l)) fun u hu => ?_
      obtain ⟨m1, -, m3, -⟩ := hD u hu
      have e : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * (Fr P u)ᵀ = (Fr P u)ᵀ * diagonal t := by
        rw [m3, Matrix.mul_assoc, m1, Matrix.mul_one]
      have e1 := congrFun (congrFun e l) a
      rw [Matrix.mul_apply, Matrix.mul_diagonal] at e1
      simp only [map_sum, map_mul, eval_C, eval_X, hu, Jp_eval]
      rw [mul_one, mul_comm (t a)]
      exact e1
    funext l
    have h6 := congrArg (eval x) (h5 l)
    simp only [map_sum, map_mul, eval_C, eval_X, Jp_eval] at h6
    simpa [Matrix.mulVec, dotProduct] using h6
  have h7 : (Fr P w).mulVec ((Matrix.of fun l i => ∑ j, ∑ k, w j * w k * R i j k l).mulVec u) =
      (diagonal t).mulVec ((Fr P w).mulVec u) := by
    rw [l3, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, l1, Matrix.one_mul]
  rw [hdual, Matrix.mulVec_smul] at h7
  have h8 : ∀ b, b ≠ a → (Fr P w).mulVec u b = 0 := by
    intro b hb
    have := congrFun h7 b
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
    have h9 : (t a - t b) * (Fr P w).mulVec u b = 0 := by linear_combination this
    exact (mul_eq_zero.1 h9).resolve_left (sub_ne_zero.2 fun h => hb (ht h).symm)
  have h10 : w ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact k2 a
  have h11 : u = fun i => (Fr P w).mulVec u a * eval w (P a i) := by
    have e := congrArg (fun M => M.mulVec u) l4
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, h10] at e
    rw [← Matrix.mulVec_mulVec] at e
    funext i
    have e1 := congrFun e i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a (fun b _ hb => by rw [h8 b hb, mul_zero]) (by simp)] at e1
    simp [Fr] at e1
    simp only [Fr]
    linarith
  obtain ⟨c, hc⟩ : ∃ c, c = (Fr P w).mulVec u a := ⟨_, rfl⟩
  rw [← hc] at h11
  have h12 : ∑ i, eval w (P a i) * eval w (P a i) = 1 := by
    have := congrFun (congrFun l1 a) a
    rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
  have h13 : c ^ 2 = 1 := by
    have e : ∑ i, u i * u i = c ^ 2 * ∑ i, eval w (P a i) * eval w (P a i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [congrFun h11 i]; ring
    rw [hu, h12] at e; linarith
  rw [congrFun h11 i, mul_pow, h13, one_mul]

end E2
end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.U1

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.U1
section E3
open MvPolynomial Matrix

/-- A matrix over a factorial domain with vanishing minors is a product of a column and a row. -/
lemma fac {R ι κ : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Fintype κ]
    (p : ι → κ → R) (hm : ∀ a b i j, p a i * p b j = p a j * p b i) {a0 : ι} {i0 : κ} (h0 : p a0 i0 ≠ 0) :
    ∃ (g : ι → R) (u : κ → R), ∀ a j, p a j = g a * u j := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : StrongNormalizedGCDMonoid R := UniqueFactorizationMonoid.toStrongNormalizedGCDMonoid R
  obtain ⟨u, hu, hg⟩ := Finset.extract_gcd (s := Finset.univ) (p a0) ⟨i0, Finset.mem_univ _⟩
  obtain ⟨h, hh⟩ : ∃ h, h = Finset.univ.gcd (p a0) := ⟨_, rfl⟩
  rw [← hh] at hu
  have hu' : ∀ j, p a0 j = h * u j := fun j => hu j (Finset.mem_univ _)
  have hh0 : h ≠ 0 := by rintro rfl; exact h0 (by rw [hu', zero_mul])
  have hui : u i0 ≠ 0 := fun h1 => h0 (by rw [hu', h1, mul_zero])
  have hc : ∀ a j, p a i0 * u j = p a j * u i0 := fun a j => by
    apply mul_left_cancel₀ hh0
    have := hm a a0 i0 j
    rw [hu', hu'] at this
    linear_combination this
  have hd : ∀ a, u i0 ∣ p a i0 := by
    intro a
    have h1 : u i0 ∣ Finset.univ.gcd fun j => p a i0 * u j :=
      Finset.dvd_gcd fun j _ => ⟨p a j, by rw [hc]; ring⟩
    have h2 := (Finset.gcd_mul_left' Finset.univ u (p a i0)).dvd_iff_dvd_right.1 h1
    rwa [hg, mul_one] at h2
  choose g hgg using hd
  refine ⟨g, u, fun a j => ?_⟩
  apply mul_left_cancel₀ hui
  have := hc a j
  rw [hgg a] at this
  linear_combination -this

lemma eval_scaleC {n : ℕ} {P : MvPolynomial (Fin 8) ℂ} (h : P.IsHomogeneous n) (t : ℂ)
    (x : Fin 8 → ℂ) : eval (fun i => t * x i) P = t ^ n * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = n := by
    have := h (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

lemma deg_one7 {d : Fin 7 →₀ ℕ} (h : d.degree = 1) : ∃ j, d = Finsupp.single j 1 := by
  rw [Finsupp.degree_eq_sum] at h
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra h0
    push Not at h0
    simp [h0] at h
  have h1 := Finset.add_sum_erase Finset.univ (fun i => d i) (Finset.mem_univ j)
  have h2 : ∑ i ∈ Finset.univ.erase j, d i = 0 := by
    have : d j + ∑ i ∈ Finset.univ.erase j, d i = 1 := h1.trans h
    omega
  refine ⟨j, Finsupp.ext fun i => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [Finsupp.single_eq_same]
    have : d i + ∑ i ∈ Finset.univ.erase i, d i = 1 := h1.trans h
    omega
  · rw [Finsupp.single_eq_of_ne hij]
    exact Finset.sum_eq_zero_iff.1 h2 i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩)

lemma lin_form {q : MvPolynomial (Fin 7) ℂ} (h : q.IsHomogeneous 1) :
    ∃ l : Fin 7 → ℂ, ∀ v, eval v q = ∑ i, l i * v i := by
  refine ⟨fun i => coeff (Finsupp.single i 1) q, fun v => ?_⟩
  rw [eval_eq']
  have h1 : q.support ⊆ Finset.univ.image fun i : Fin 7 => Finsupp.single i 1 := by
    intro d hd
    have h2 : d.degree = 1 := by
      have := h (mem_support_iff.1 hd)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Finsupp.degree_eq_sum] using this
    obtain ⟨i, hi⟩ := deg_one7 h2
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi.symm⟩
  rw [Finset.sum_subset h1 fun d _ hd => by rw [notMem_support_iff.1 hd, zero_mul],
    Finset.sum_image fun i _ j _ hij => Finsupp.single_left_injective one_ne_zero hij]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [Finsupp.single_apply, hj.symm]) (by simp)]
  simp

/-- The parametrization of the null cone. -/
noncomputable def n7 (v : Fin 7 → ℂ) : ℂ :=
  v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 + v 4 * v 4 + v 5 * v 5 + v 6 * v 6
noncomputable def phi (v : Fin 7 → ℂ) : Fin 8 → ℂ :=
  ![2 * v 0 * v 0 - n7 v, -(n7 v * Complex.I), 2 * v 0 * v 1, 2 * v 0 * v 2, 2 * v 0 * v 3, 2 * v 0 * v 4,
    2 * v 0 * v 5, 2 * v 0 * v 6]
noncomputable def NN : MvPolynomial (Fin 7) ℂ :=
  X 0 * X 0 + X 1 * X 1 + X 2 * X 2 + X 3 * X 3 + X 4 * X 4 + X 5 * X 5 + X 6 * X 6
noncomputable def PH : Fin 8 → MvPolynomial (Fin 7) ℂ :=
  ![C 2 * (X 0 * X 0) - NN, -(C Complex.I * NN), C 2 * (X 0 * X 1), C 2 * (X 0 * X 2), C 2 * (X 0 * X 3),
    C 2 * (X 0 * X 4), C 2 * (X 0 * X 5), C 2 * (X 0 * X 6)]
noncomputable def ee : Fin 8 → ℂ := ![1, Complex.I, 0, 0, 0, 0, 0, 0]

lemma PH_eval (v : Fin 7 → ℂ) (i : Fin 8) : eval v (PH i) = phi v i := by
  fin_cases i <;> simp [PH, phi, NN, n7] <;> ring

lemma NN_hom : NN.IsHomogeneous 2 := by
  have h : ∀ i : Fin 7, (X i * X i : MvPolynomial (Fin 7) ℂ).IsHomogeneous 2 := fun i =>
    (isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ i)
  exact (((((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)).add (h 5)).add (h 6))

lemma PH_hom (i : Fin 8) : (PH i).IsHomogeneous 2 := by
  have h : ∀ i : Fin 7, (C 2 * (X 0 * X i) : MvPolynomial (Fin 7) ℂ).IsHomogeneous 2 := fun i =>
    ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ i)).C_mul 2
  fin_cases i
  · exact (h 0).sub NN_hom
  · exact (NN_hom.C_mul _).neg
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact h 6

lemma phi_null (v : Fin 7 → ℂ) : phi v ⬝ᵥ phi v = 0 := by
  have hI := Complex.I_mul_I
  simp only [dotProduct, Fin.sum_univ_eight, phi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [n7]
  linear_combination (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 + v 4 * v 4 + v 5 * v 5 + v 6 * v 6) ^ 2 * hI

lemma gen {y : Fin 8 → ℂ} (hy : y ⬝ᵥ y = 0) (h : y 0 + Complex.I * y 1 ≠ 0) :
    ∃ (v : Fin 7 → ℂ) (s : ℂ), s ≠ 0 ∧ phi v = fun i => s * y i := by
  have hI := Complex.I_mul_I
  refine ⟨![y 0 + Complex.I * y 1, y 2, y 3, y 4, y 5, y 6, y 7], 2 * (y 0 + Complex.I * y 1),
    mul_ne_zero two_ne_zero h, ?_⟩
  simp only [dotProduct, Fin.sum_univ_eight] at hy
  have hn : n7 ![y 0 + Complex.I * y 1, y 2, y 3, y 4, y 5, y 6, y 7] =
      2 * Complex.I * y 1 * (y 0 + Complex.I * y 1) := by
    simp only [n7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hy - y 1 * y 1 * hI
  funext i
  fin_cases i <;> simp only [phi, hn] <;> simp
  · ring
  · linear_combination -2 * y 1 * (y 0 + Complex.I * y 1) * hI

lemma dens {q Z : MvPolynomial (Fin 7) ℂ} (hZ : Z ≠ 0) (h : ∀ v, eval v Z ≠ 0 → eval v q = 0) : q = 0 := by
  have : q * Z = 0 := MvPolynomial.funext fun v => by
    rw [map_mul, map_zero]
    by_cases h1 : eval v Z = 0
    · rw [h1, mul_zero]
    · rw [h v h1, zero_mul]
  exact (mul_eq_zero.1 this).resolve_right hZ

/-- A linear form that vanishes on the parametrized vectors is zero. -/
lemma linQ {m : Fin 8 → ℂ} (h : ∀ v, m ⬝ᵥ phi v = 0) : m = 0 := by
  have hI := Complex.I_mul_I
  have h1 : ∀ y : Fin 8 → ℂ, y ⬝ᵥ y = 0 → y 0 + Complex.I * y 1 ≠ 0 → m ⬝ᵥ y = 0 := by
    intro y hy h2
    obtain ⟨v, s, hs, hv⟩ := gen hy h2
    have h3 := h v
    rw [hv, show (fun i => s * y i) = s • y from rfl, dotProduct_smul, smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left hs
  have a0 : ∀ j : Fin 8, j ≠ 0 → j ≠ 1 → ∀ s : ℂ, s * s = -1 → m 0 + m j * s = 0 := by
    intro j hj0 hj1 s hs
    have := h1 (Pi.single 0 1 + Pi.single j s) (by simp [hj0, hj0.symm, hs]) (by simp [hj0.symm, hj1.symm])
    simpa using this
  have a1 : ∀ j : Fin 8, j ≠ 0 → j ≠ 1 → ∀ s : ℂ, s * s = -1 → m 1 + m j * s = 0 := by
    intro j hj0 hj1 s hs
    have := h1 (Pi.single 1 1 + Pi.single j s) (by simp [hj1, hj1.symm, hs]) (by simp [hj0.symm, hj1.symm])
    simpa using this
  have hI2 : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg]; exact hI
  have m0 : m 0 = 0 := by
    linear_combination (1 / 2) * a0 2 (by decide) (by decide) _ hI + (1 / 2) * a0 2 (by decide) (by decide) _ hI2
  have m1 : m 1 = 0 := by
    linear_combination (1 / 2) * a1 2 (by decide) (by decide) _ hI + (1 / 2) * a1 2 (by decide) (by decide) _ hI2
  funext j
  by_cases hj0 : j = 0
  · rw [hj0]; exact m0
  by_cases hj1 : j = 1
  · rw [hj1]; exact m1
  have := a0 j hj0 hj1 _ hI
  rw [m0, zero_add] at this
  exact (mul_eq_zero.1 this).resolve_right Complex.I_ne_zero

/-- A quadratic form that vanishes on the parametrized vectors is a multiple of the squared norm. -/
lemma quadQ {S : Matrix (Fin 8) (Fin 8) ℂ} (h : ∀ v, phi v ⬝ᵥ S.mulVec (phi v) = 0) :
    ∃ c : ℂ, ∀ i j, S i j + S j i = if i = j then 2 * c else 0 := by
  have hI := Complex.I_mul_I
  have hI2 : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg]; exact hI
  have h1 : ∀ y : Fin 8 → ℂ, y ⬝ᵥ y = 0 → y 0 + Complex.I * y 1 ≠ 0 → y ⬝ᵥ S.mulVec y = 0 := by
    intro y hy h2
    obtain ⟨v, s, hs, hv⟩ := gen hy h2
    have h3 := h v
    rw [hv, show (fun i => s * y i) = s • y from rfl, mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul] at h3
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hs)).resolve_left hs
  have hb : ∀ i j, (Pi.single i 1 : Fin 8 → ℂ) ⬝ᵥ S.mulVec (Pi.single j 1) = S i j := fun i j => by simp
  have hn : ∀ i j, (Pi.single i 1 : Fin 8 → ℂ) ⬝ᵥ Pi.single j 1 = if i = j then 1 else 0 := fun i j => by
    simp [Pi.single_apply, eq_comm]
  have two : ∀ i j : Fin 8, i ≠ j → ∀ s : ℂ, s * s = -1 → (i = 0 ∧ j ≠ 1 ∨ i = 1 ∧ j ≠ 0) →
      S i i - S j j + s * (S i j + S j i) = 0 := by
    intro i j hij s hs hc
    have := h1 (Pi.single i 1 + s • Pi.single j 1) (by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hn, if_neg hij, if_neg hij.symm,
        if_true, smul_eq_mul]
      linear_combination hs) (by
      rcases hc with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
      · simp [Pi.single_apply, hij, hj.symm]
      · simp [Pi.single_apply, hij, hj.symm])
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, mulVec_add, mulVec_smul, hb,
      smul_eq_mul] at this
    linear_combination this - S j j * hs
  have t01 : S 0 0 - S 1 1 - Complex.I * (S 0 1 + S 1 0) = 0 := by
    have := h1 (Pi.single 0 1 + (-Complex.I) • Pi.single 1 1) (by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hn]
      simp) (by
      simp)
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, mulVec_add, mulVec_smul, hb,
      smul_eq_mul] at this
    linear_combination this - S 1 1 * hI
  have d0 : ∀ j : Fin 8, j ≠ 0 → j ≠ 1 → S j j = S 0 0 ∧ S 0 j + S j 0 = 0 := by
    intro j h0 h2
    have a := two 0 j h0.symm _ hI (Or.inl ⟨rfl, h2⟩)
    have b := two 0 j h0.symm _ hI2 (Or.inl ⟨rfl, h2⟩)
    refine ⟨by linear_combination -(1 / 2) * a - (1 / 2) * b, ?_⟩
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination (1 / 2) * a - (1 / 2) * b
  have d1 : ∀ j : Fin 8, j ≠ 0 → j ≠ 1 → S j j = S 1 1 ∧ S 1 j + S j 1 = 0 := by
    intro j h0 h2
    have a := two 1 j h2.symm _ hI (Or.inr ⟨rfl, h0⟩)
    have b := two 1 j h2.symm _ hI2 (Or.inr ⟨rfl, h0⟩)
    refine ⟨by linear_combination -(1 / 2) * a - (1 / 2) * b, ?_⟩
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination (1 / 2) * a - (1 / 2) * b
  have e11 : S 1 1 = S 0 0 := ((d1 2 (by decide) (by decide)).1).symm.trans (d0 2 (by decide) (by decide)).1
  have e01 : S 0 1 + S 1 0 = 0 := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination -t01 - e11
  have djk : ∀ j k : Fin 8, j ≠ 0 → j ≠ 1 → k ≠ 0 → k ≠ 1 → j ≠ k → S j k + S k j = 0 := by
    intro j k hj0 hj1 hk0 hk1 hjk
    have := h1 (Pi.single j 1 + Pi.single k 1 + Complex.I • Pi.single 0 1 + Complex.I • Pi.single 1 1) (by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hn, hj0, hj1, hk0, hk1, hjk,
        hj0.symm, hj1.symm, hk0.symm, hk1.symm, hjk.symm, if_true, if_false, smul_eq_mul]
      simp) (by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, hj0.symm, hj1.symm, hk0.symm, hk1.symm, if_false]
      simp
      intro h5
      have := congrArg Complex.re h5
      simp at this)
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, mulVec_add, mulVec_smul, hb,
      smul_eq_mul] at this
    have q1 := d0 j hj0 hj1
    have q2 := d0 k hk0 hk1
    have q3 := d1 j hj0 hj1
    have q4 := d1 k hk0 hk1
    linear_combination this - q1.1 - q2.1 - Complex.I * q1.2 - Complex.I * q2.2 - Complex.I * q3.2 -
      Complex.I * q4.2 - (S 0 0 + S 1 1 + S 0 1 + S 1 0) * hI + e11 + e01
  refine ⟨S 0 0, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    by_cases h0 : i = 0
    · subst h0; ring
    by_cases h2 : i = 1
    · subst h2; rw [e11]; ring
    rw [(d0 i h0 h2).1]; ring
  · rw [if_neg hij]
    by_cases i0 : i = 0
    · subst i0
      by_cases j1 : j = 1
      · subst j1; exact e01
      · exact (d0 j (Ne.symm hij) j1).2
    by_cases i1 : i = 1
    · subst i1
      by_cases j0 : j = 0
      · subst j0; rw [add_comm]; exact e01
      · exact (d1 j j0 (Ne.symm hij)).2
    by_cases j0 : j = 0
    · subst j0; rw [add_comm]; exact (d0 i i0 i1).2
    by_cases j1 : j = 1
    · subst j1; rw [add_comm]; exact (d1 i i0 i1).2
    exact djk i j i0 i1 j0 j1 hij

/-- Few linear forms have a common zero. -/
lemma ker_few {n : ℕ} (hn : n < 8) (M : Matrix (Fin n) (Fin 8) ℂ) : ∃ y : Fin 8 → ℂ, y ≠ 0 ∧ M.mulVec y = 0 := by
  have h : LinearMap.ker M.mulVecLin ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hn)
  obtain ⟨y, hy, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨y, h0, by simpa using hy⟩

lemma rk {S : Matrix (Fin 8) (Fin 8) ℂ} {c : ℂ} (h : ∀ i j, S i j + S j i = if i = j then 2 * c else 0)
    {y : Fin 8 → ℂ} (hy : y ≠ 0) (h1 : S.mulVec y = 0) (h2 : Sᵀ.mulVec y = 0) : c = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have e : ∑ j, (S i j + S j i) * y j = 0 := by
    have a := congrFun h1 i
    have b := congrFun h2 i
    simp only [mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at a b
    simp only [add_mul, Finset.sum_add_distrib, a, b, add_zero]
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at e
  have := (mul_eq_zero.1 e).resolve_right hi
  simpa using this

lemma quad_eval {S : Matrix (Fin 8) (Fin 8) ℂ} {c : ℂ} (h : ∀ i j, S i j + S j i = if i = j then 2 * c else 0)
    (y : Fin 8 → ℂ) : y ⬝ᵥ S.mulVec y = c * (y ⬝ᵥ y) := by
  have e1 : y ⬝ᵥ S.mulVec y = ∑ i, ∑ j, S i j * (y i * y j) := by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ∑ j, S i j * (y i * y j) = ∑ i, ∑ j, S j i * (y i * y j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ i, ∑ j, (S i j + S j i) * (y i * y j) = 2 * c * (y ⬝ᵥ y) := by
    simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, dotProduct, Finset.mul_sum]
  simp only [add_mul, Finset.sum_add_distrib, ← e2, ← e1] at e3
  linear_combination (1 / 2) * e3

/-- A family of numbers with real ratios and vanishing sum of squares is zero. -/
lemma realfam {ι : Type*} [Fintype ι] {w : ι → ℂ}
    (h : ∀ i j, w i * starRingEnd ℂ (w j) = w j * starRingEnd ℂ (w i)) (hz : ∑ i, w i * w i = 0) (j : ι) :
    w j = 0 := by
  have h1 : ∀ i, w i * starRingEnd ℂ (w j) = (((w i * starRingEnd ℂ (w j)).re : ℝ) : ℂ) := fun i => by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    rw [map_mul, Complex.conj_conj, mul_comm]; exact (h i j).symm
  have h2 : ∑ i, ((w i * starRingEnd ℂ (w j)).re) ^ 2 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    simp only [← h1]
    rw [show (0 : ℂ) = (∑ i, w i * w i) * (starRingEnd ℂ (w j)) ^ 2 by rw [hz, zero_mul], Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h2 j (Finset.mem_univ _)
  have h4 := h1 j
  rw [pow_eq_zero_iff two_ne_zero |>.1 h3, Complex.ofReal_zero] at h4
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact h5
  · simpa using h5

/-- The same for linear forms. -/
lemma fam {ι : Type*} [Fintype ι] {L : ι → Fin 8 → ℂ}
    (h : ∀ v i j, (L i ⬝ᵥ phi v) * ((fun k => starRingEnd ℂ (L j k)) ⬝ᵥ phi v) =
      (L j ⬝ᵥ phi v) * ((fun k => starRingEnd ℂ (L i k)) ⬝ᵥ phi v))
    (hz : ∀ y : Fin 8 → ℂ, ∑ i, (L i ⬝ᵥ y) * (L i ⬝ᵥ y) = 0) (i : ι) : L i = 0 := by
  have h1 : ∀ i j (y : Fin 8 → ℂ), (L i ⬝ᵥ y) * ((fun k => starRingEnd ℂ (L j k)) ⬝ᵥ y) =
      (L j ⬝ᵥ y) * ((fun k => starRingEnd ℂ (L i k)) ⬝ᵥ y) := by
    intro i j
    let S := vecMulVec (L i) (fun k => starRingEnd ℂ (L j k)) - vecMulVec (L j) (fun k => starRingEnd ℂ (L i k))
    have hS : ∀ y, y ⬝ᵥ S.mulVec y = (L i ⬝ᵥ y) * ((fun k => starRingEnd ℂ (L j k)) ⬝ᵥ y) -
        (L j ⬝ᵥ y) * ((fun k => starRingEnd ℂ (L i k)) ⬝ᵥ y) := by
      intro y
      simp only [S, sub_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_comm y]
      simp [smul_dotProduct, mul_comm]
    obtain ⟨c, hc⟩ := quadQ (S := S) fun v => by rw [hS, h v i j, sub_self]
    obtain ⟨y, hy, hy1⟩ := ker_few (n := 4) (by norm_num) (Matrix.of ![L i, L j, fun k => starRingEnd ℂ (L i k),
      fun k => starRingEnd ℂ (L j k)])
    have y0 : L i ⬝ᵥ y = 0 := congrFun hy1 0
    have y1 : L j ⬝ᵥ y = 0 := congrFun hy1 1
    have y2 : (fun k => starRingEnd ℂ (L i k)) ⬝ᵥ y = 0 := congrFun hy1 2
    have y3 : (fun k => starRingEnd ℂ (L j k)) ⬝ᵥ y = 0 := congrFun hy1 3
    have c0 := rk hc hy (by simp only [S, sub_mulVec, vecMulVec_mulVec, y2, y3]; simp)
      (by simp only [S, transpose_sub, transpose_vecMulVec, sub_mulVec, vecMulVec_mulVec, y0, y1]; simp)
    intro y
    have := quad_eval hc y
    rw [hS, c0, zero_mul] at this
    exact sub_eq_zero.1 this
  funext k
  have h2 : ∀ i, L i ⬝ᵥ Pi.single k 1 = L i k := fun i => by simp
  refine realfam (w := fun i => L i k) (fun i j => ?_) ?_ i
  · have := h1 i j (Pi.single k 1)
    simpa using this
  · have := hz (Pi.single k 1)
    simpa only [h2] using this

end E3
end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.U1

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.U1
section E4
open MvPolynomial Matrix

/-- Restriction to the hyperplane where the first variable is zero. -/
noncomputable def rho : MvPolynomial (Fin 7) ℂ →ₐ[ℂ] MvPolynomial (Fin 6) ℂ := aeval (Fin.cons 0 X)
noncomputable def iot : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 7) ℂ := aeval fun i => X i.succ
noncomputable def N6 : MvPolynomial (Fin 6) ℂ := ∑ i, X i * X i

lemma rho_X (i : Fin 7) : rho (X i) = (Fin.cons 0 X : Fin 7 → MvPolynomial (Fin 6) ℂ) i := by
  unfold rho; rw [aeval_X]

lemma rho_eval (q : MvPolynomial (Fin 7) ℂ) (r : Fin 6 → ℂ) :
    eval r (rho q) = eval (Fin.cons 0 r : Fin 7 → ℂ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => unfold rho; rw [aeval_C, eval_C]; exact eval_C a
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, rho_X, eval_X]
    refine congrArg _ ?_
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma rho_hom {q : MvPolynomial (Fin 7) ℂ} {n : ℕ} (h : q.IsHomogeneous n) : (rho q).IsHomogeneous n := by
  have := h.aeval (S := ℂ) (n := 1) (Fin.cons 0 X : Fin 7 → MvPolynomial (Fin 6) ℂ) (fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_X ℂ j)
  rwa [one_mul] at this

lemma X_dvd_sub (q : MvPolynomial (Fin 7) ℂ) : X 0 ∣ q - iot (rho q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    unfold rho iot
    rw [aeval_C]
    show C a - (aeval _) (C a) = _
    rw [aeval_C, mul_zero]
    exact sub_self _
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, rho_X]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, map_zero, mul_zero, sub_zero]; exact Dvd.intro_left _ rfl
    · have : iot (X j) = X j.succ := by unfold iot; rw [aeval_X]
      rw [Fin.cons_succ, this, ← sub_mul]; exact hp.mul_right _

lemma N6_hom : N6.IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ i)

lemma N6_eval (r : Fin 6 → ℂ) : eval r N6 = ∑ i, r i * r i := by simp [N6]

/-- A quadratic polynomial whose restriction is a multiple of the squared norm is linear in the
parametrized vector. -/
lemma lin2 {q : MvPolynomial (Fin 7) ℂ} (hq : q.IsHomogeneous 2) {c : ℂ} (h : rho q = C c * N6) :
    ∃ m : Fin 8 → ℂ, ∀ v, eval v q = m ⬝ᵥ phi v := by
  have hI := Complex.I_mul_I
  obtain ⟨g, hg⟩ := X_dvd_sub q
  have hio : ∀ i, iot (X i) = X i.succ := fun i => by unfold iot; rw [aeval_X]
  have hiC : iot (C c) = C c := by unfold iot; rw [aeval_C]; rfl
  have hiN : iot N6 = ∑ i : Fin 6, X i.succ * X i.succ := by
    unfold N6; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hio]
  rw [h, map_mul, hiC, hiN] at hg
  have hgh : ∃ l : Fin 7 → ℂ, ∀ v, eval v g = ∑ i, l i * v i := by
    by_cases h0 : g = 0
    · exact ⟨0, fun v => by simp [h0]⟩
    · have h1 : (X 0 * g : MvPolynomial (Fin 7) ℂ).IsHomogeneous 2 := by
        rw [← hg]
        exact hq.sub ((IsHomogeneous.sum _ _ _ fun i _ =>
          (isHomogeneous_X ℂ i.succ).mul (isHomogeneous_X ℂ i.succ)).C_mul c)
      obtain ⟨k, l, hkl, hk, hl⟩ := hom_fac h1 (mul_ne_zero (X_ne_zero _) h0)
      have := hk.inj_right (isHomogeneous_X ℂ (0 : Fin 7)) (X_ne_zero _)
      exact lin_form (by rwa [show l = 1 by omega] at hl)
  obtain ⟨l, hl⟩ := hgh
  refine ⟨![(l 0 - c) / 2, Complex.I * (c + (l 0 - c) / 2), l 1 / 2, l 2 / 2, l 3 / 2, l 4 / 2, l 5 / 2, l 6 / 2],
    fun v => ?_⟩
  have e := congrArg (eval v) hg
  rw [map_sub, map_mul, map_mul, eval_C, eval_X, hl, map_sum] at e
  simp only [map_mul, eval_X, Fin.sum_univ_six, Fin.sum_univ_seven] at e
  simp only [dotProduct, Fin.sum_univ_eight, phi, n7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have f1 : (Fin.succ 0 : Fin 7) = 1 := rfl
  have f2 : (Fin.succ 1 : Fin 7) = 2 := rfl
  have f3 : (Fin.succ 2 : Fin 7) = 3 := rfl
  have f4 : (Fin.succ 3 : Fin 7) = 4 := rfl
  have f5 : (Fin.succ 4 : Fin 7) = 5 := rfl
  have f6 : (Fin.succ 5 : Fin 7) = 6 := rfl
  rw [f1, f2, f3, f4, f5, f6] at e
  linear_combination e + (c + (l 0 - c) / 2) * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 + v 4 * v 4 +
    v 5 * v 5 + v 6 * v 6) * hI

/-- Conjugate linear form. -/
noncomputable def cj (m : Fin 8 → ℂ) : Fin 8 → ℂ := fun k => starRingEnd ℂ (m k)

noncomputable def dotP (m : Fin 8 → ℂ) : MvPolynomial (Fin 7) ℂ := ∑ i, C (m i) * PH i
lemma dotP_eval (m : Fin 8 → ℂ) (v : Fin 7 → ℂ) : eval v (dotP m) = m ⬝ᵥ phi v := by
  simp [dotP, PH_eval, dotProduct]

lemma cj_dot (m y : Fin 8 → ℂ) : starRingEnd ℂ (m ⬝ᵥ cj y) = cj m ⬝ᵥ y := by
  simp [cj, dotProduct]

/-- The conjugate of a parametrized vector is again parametrized for generic parameters. -/
lemma conj_param : ∃ Z : MvPolynomial (Fin 7) ℂ, Z ≠ 0 ∧ ∀ v, eval v Z ≠ 0 →
    ∃ (v' : Fin 7 → ℂ) (s : ℂ), s ≠ 0 ∧ phi v' = fun i => s * cj (phi v) i := by
  refine ⟨PH 0 - C Complex.I * PH 1, fun h => ?_, fun v hv => ?_⟩
  · have := congrArg (eval (![0, 1, 0, 0, 0, 0, 0] : Fin 7 → ℂ)) h
    rw [map_sub, map_mul, PH_eval, PH_eval, eval_C, map_zero] at this
    simp [phi, n7] at this
    norm_num at this
  · refine gen ?_ ?_
    · have := congrArg (starRingEnd ℂ) (phi_null v)
      simpa [cj, dotProduct] using this
    · intro h
      apply hv
      rw [map_sub, map_mul, PH_eval, PH_eval, eval_C]
      have := congrArg (starRingEnd ℂ) h
      simp only [cj, map_add, map_mul, Complex.conj_conj, Complex.conj_I, map_zero] at this
      linear_combination this

/-- The contradiction on the null cone. -/
lemma core (F : Fin 7 → Fin 8 → MvPolynomial (Fin 8) ℂ) (hF : ∀ a i, (F a i).IsHomogeneous 3)
    (hc : ∀ a i z, eval (cj z) (F a i) = starRingEnd ℂ (eval z (F a i)))
    (hM : ∀ z : Fin 8 → ℂ, z ⬝ᵥ z = 0 → ∀ a b i j,
      eval z (F a i) * eval z (F b j) = eval z (F a j) * eval z (F b i))
    (hS : ∀ z : Fin 8 → ℂ, z ⬝ᵥ z = 0 → ∀ i, ∑ a, eval z (F a i) * eval z (F a i) = 0)
    (hO : ∀ z : Fin 8 → ℂ, z ⬝ᵥ z = 0 → ∀ a, ∑ i, eval z (F a i) * eval z (F a i) = 0)
    (hT : ∀ z : Fin 8 → ℂ, z ⬝ᵥ z = 0 → ∀ a, ∑ i, eval z (F a i) * z i = 0)
    (hD : ∀ z : Fin 8 → ℂ, z ⬝ᵥ z = 0 → ∀ a i, eval (fun j => eval z (F a j)) (F a i) = 0)
    (a0 : Fin 7) (i0 : Fin 8) : eval ee (F a0 i0) = 0 := by
  by_contra he
  let p : Fin 7 → Fin 8 → MvPolynomial (Fin 7) ℂ := fun a i => aeval PH (F a i)
  have hpe : ∀ a i v, eval v (p a i) = eval (phi v) (F a i) := by
    intro a i v
    show eval v (aeval PH (F a i)) = _
    have : ∀ q : MvPolynomial (Fin 8) ℂ, eval v (aeval PH q) = eval (phi v) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C r => rw [aeval_C, eval_C]; exact eval_C r
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X, PH_eval]
    exact this _
  have hph : ∀ a i, (p a i).IsHomogeneous 6 := fun a i => (hF a i).aeval _ PH_hom
  have hrho : ∀ a i, rho (p a i) = C (-eval ee (F a i)) * N6 ^ 3 := by
    intro a i
    refine MvPolynomial.funext fun r => ?_
    rw [rho_eval, hpe, map_mul, eval_C, map_pow, N6_eval]
    have : phi (Fin.cons 0 r : Fin 7 → ℂ) = fun i => -(∑ i, r i * r i) * ee i := by
      have h0 : (Fin.cons 0 r : Fin 7 → ℂ) 0 = 0 := rfl
      have hs : ∀ j : Fin 6, (Fin.cons 0 r : Fin 7 → ℂ) j.succ = r j := fun j => rfl
      have hn : n7 (Fin.cons 0 r : Fin 7 → ℂ) = ∑ i, r i * r i := by
        rw [Fin.sum_univ_six]
        show 0 * 0 + r 0 * r 0 + r 1 * r 1 + r 2 * r 2 + r 3 * r 3 + r 4 * r 4 + r 5 * r 5 = _
        ring
      funext i
      fin_cases i <;> simp [phi, hn, ee, h0]
    rw [this, eval_scaleC (hF a i)]
    ring
  have hrne : rho (p a0 i0) ≠ 0 := by
    rw [hrho]
    exact mul_ne_zero (by simpa using he) (pow_ne_zero _ irr6.ne_zero)
  have hp0 : p a0 i0 ≠ 0 := fun h => hrne (by rw [h, map_zero])
  obtain ⟨g, u, hgu⟩ := fac p (fun a b i j => MvPolynomial.funext fun v => by
    simp only [map_mul, hpe]; exact hM _ (phi_null v) a b i j) hp0
  have hg0 : g a0 ≠ 0 := fun h => hp0 (by rw [hgu, h, zero_mul])
  have hu0 : u i0 ≠ 0 := fun h => hp0 (by rw [hgu, h, mul_zero])
  obtain ⟨l, m, hlm, hgl, hum⟩ := hom_fac (hgu a0 i0 ▸ hph a0 i0) (hgu a0 i0 ▸ hp0)
  have huh : ∀ j, (u j).IsHomogeneous m := by
    intro j
    by_cases h : u j = 0
    · rw [h]; exact isHomogeneous_zero _ _ _
    · obtain ⟨l', m', h1, h2, h3⟩ := hom_fac (hgu a0 j ▸ hph a0 j) (mul_ne_zero hg0 h)
      have := h2.inj_right hgl hg0
      rwa [show m' = m by omega] at h3
  have hgh : ∀ a, (g a).IsHomogeneous l := by
    intro a
    by_cases h : g a = 0
    · rw [h]; exact isHomogeneous_zero _ _ _
    · obtain ⟨l', m', h1, h2, h3⟩ := hom_fac (hgu a i0 ▸ hph a i0) (mul_ne_zero h hu0)
      have := h3.inj_right hum hu0
      rwa [show l' = l by omega] at h2
  have hN6 : Prime N6 := UniqueFactorizationMonoid.irreducible_iff_prime.1 irr6
  obtain ⟨c0, hc0⟩ : ∃ c, c = -eval ee (F a0 i0) := ⟨_, rfl⟩
  have hc00 : c0 ≠ 0 := by rw [hc0]; simpa using he
  have hr1 : rho (g a0) * rho (u i0) = C c0 * N6 ^ 3 := by rw [← map_mul, ← hgu, hrho, hc0]
  have hCu : IsUnit (C c0 : MvPolynomial (Fin 6) ℂ) := (isUnit_iff_ne_zero.2 hc00).map C
  have hru : rho (u i0) ≠ 0 := fun h => hrne (by rw [hgu, map_mul, h, mul_zero])
  have hrg : rho (g a0) ≠ 0 := fun h => hrne (by rw [hgu, map_mul, h, zero_mul])
  have hdv : ∀ q, q ≠ 0 → q ∣ C c0 * N6 ^ 3 → ∃ k ≤ 3, ∃ c : ℂ, q = C c * N6 ^ k := by
    intro q hq h
    obtain ⟨k, hk, hA⟩ := (dvd_prime_pow hN6 3).1 ((hCu.dvd_mul_left).1 h)
    obtain ⟨w, hw⟩ := hA.symm
    obtain ⟨c, -, hc⟩ := (isUnit_iff_eq_C_of_isReduced).1 w.isUnit
    exact ⟨k, hk, c, by rw [← hw, hc]; ring⟩
  obtain ⟨k, hk3, c1, hk⟩ := hdv _ hru ⟨rho (g a0), by rw [← hr1]; ring⟩
  obtain ⟨k', hk3', c2, hk'⟩ := hdv _ hrg ⟨rho (u i0), by rw [← hr1]⟩
  have hNk : ∀ k, (N6 ^ k).IsHomogeneous (2 * k) := fun k => N6_hom.pow k
  have hmk : m = 2 * k := (rho_hom hum).inj_right (hk ▸ (hNk k).C_mul c1) hru
  have hlk : l = 2 * k' := (rho_hom hgl).inj_right (hk' ▸ (hNk k').C_mul c2) hrg
  -- restrictions of all factors
  have hruj : ∀ j, ∃ d : ℂ, rho (u j) = C d * N6 ^ k := by
    intro j
    refine ⟨-eval ee (F a0 j) / c0 * c1, ?_⟩
    have e : rho (g a0) * rho (u j) = C (-eval ee (F a0 j)) * N6 ^ 3 := by rw [← map_mul, ← hgu, hrho]
    apply mul_left_cancel₀ (mul_ne_zero hrg hCu.ne_zero)
    have e2 : (C c0 * C (-eval ee (F a0 j) / c0 * c1) : MvPolynomial (Fin 6) ℂ) = C (-eval ee (F a0 j)) * C c1 := by
      rw [← C_mul, ← C_mul]; congr 1; field_simp
    rw [hk] at hr1
    linear_combination C c0 * e - C (-eval ee (F a0 j)) * hr1 - rho (g a0) * N6 ^ k * e2
  have hrga : ∀ a, ∃ d : ℂ, rho (g a) = C d * N6 ^ k' := by
    intro a
    refine ⟨-eval ee (F a i0) / c0 * c2, ?_⟩
    have e : rho (g a) * rho (u i0) = C (-eval ee (F a i0)) * N6 ^ 3 := by rw [← map_mul, ← hgu, hrho]
    apply mul_left_cancel₀ (mul_ne_zero hru hCu.ne_zero)
    have e2 : (C c0 * C (-eval ee (F a i0) / c0 * c2) : MvPolynomial (Fin 6) ℂ) = C (-eval ee (F a i0)) * C c2 := by
      rw [← C_mul, ← C_mul]; congr 1; field_simp
    rw [hk'] at hr1
    linear_combination C c0 * e - C (-eval ee (F a i0)) * hr1 - rho (u i0) * N6 ^ k' * e2
  have hFe : ∀ a i v, eval (phi v) (F a i) = eval v (g a) * eval v (u i) := fun a i v => by
    rw [← hpe, hgu, map_mul]
  obtain ⟨Z, hZ0, hZ⟩ := conj_param
  have hconj : ∀ v v' s, s ≠ 0 → phi v' = (fun i => s * cj (phi v) i) → ∀ a i,
      starRingEnd ℂ s ^ 3 * eval (phi v) (F a i) = starRingEnd ℂ (eval v' (g a)) * starRingEnd ℂ (eval v' (u i)) := by
    intro v v' s _ hv a i
    have := hFe a i v'
    rw [hv, eval_scaleC (hF a i), hc] at this
    have := congrArg (starRingEnd ℂ) this
    simpa only [map_mul, map_pow, Complex.conj_conj] using this
  have hsg : ∀ v, ∑ a, eval v (g a) * eval v (g a) = 0 := by
    have : ∑ a, g a * g a = 0 := by
      refine dens hu0 fun v hv => ?_
      have := hS _ (phi_null v) i0
      simp only [hFe] at this
      rw [map_sum]
      apply mul_left_cancel₀ (mul_ne_zero hv hv)
      rw [mul_zero, ← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_mul]; ring
    intro v
    have := congrArg (eval v) this
    simpa using this
  have hsu : ∀ v, ∑ i, eval v (u i) * eval v (u i) = 0 := by
    have : ∑ i, u i * u i = 0 := by
      refine dens hg0 fun v hv => ?_
      have := hO _ (phi_null v) a0
      simp only [hFe] at this
      rw [map_sum]
      apply mul_left_cancel₀ (mul_ne_zero hv hv)
      rw [mul_zero, ← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_mul]; ring
    intro v
    have := congrArg (eval v) this
    simpa using this
  have hkk : k + k' = 3 := by omega
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with hk0 | hk0 | hk0 | hk0
  · -- the direction is constant
    have hcst : ∀ j, ∃ d, u j = C d := fun j =>
      ⟨_, (totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (by
        have := (huh j).totalDegree_le; rwa [hmk, hk0] at this)))⟩
    choose d hd using hcst
    have h1 : dotP d = 0 := by
      refine dens hg0 fun v hv => ?_
      have := hT _ (phi_null v) a0
      simp only [hFe, hd, eval_C] at this
      rw [dotP_eval, dotProduct]
      apply mul_left_cancel₀ hv
      rw [mul_zero, ← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h2 := linQ (m := d) fun v => by rw [← dotP_eval, h1, map_zero]
    exact hu0 (by rw [hd, h2]; simp)
  · -- the direction is linear
    have hlin : ∀ j, ∃ m : Fin 8 → ℂ, ∀ v, eval v (u j) = m ⬝ᵥ phi v := by
      intro j
      obtain ⟨d, hd⟩ := hruj j
      exact lin2 (by have := huh j; rwa [hmk, hk0] at this) (c := d) (by rw [hd, hk0, pow_one])
    choose L hL using hlin
    let M : Matrix (Fin 8) (Fin 8) ℂ := Matrix.of L
    have hMv : ∀ y i, M.mulVec y i = L i ⬝ᵥ y := fun y i => rfl
    have hMM : ∀ y, y ⬝ᵥ (Mᵀ * M).mulVec y = ∑ i, (L i ⬝ᵥ y) * (L i ⬝ᵥ y) := by
      intro y
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    obtain ⟨c, hcc⟩ := quadQ (S := Mᵀ * M) fun v => by
      rw [hMM, ← hsu v]; exact Finset.sum_congr rfl fun i _ => by rw [hL]
    have hre : ∀ v i j, (L i ⬝ᵥ phi v) * (cj (L j) ⬝ᵥ phi v) = (L j ⬝ᵥ phi v) * (cj (L i) ⬝ᵥ phi v) := by
      intro v i j
      have h1 : u i * dotP (cj (L j)) - u j * dotP (cj (L i)) = 0 := by
        refine dens (mul_ne_zero hg0 hZ0) fun v hv => ?_
        rw [map_mul] at hv
        obtain ⟨v', s, hs, hv'⟩ := hZ v (right_ne_zero_of_mul hv)
        have hcs : starRingEnd ℂ s ≠ 0 := by simpa using hs
        have e : ∀ i, starRingEnd ℂ (eval v' (u i)) = starRingEnd ℂ s * (cj (L i) ⬝ᵥ phi v) := by
          intro i
          rw [hL, hv', show (fun i => s * cj (phi v) i) = s • cj (phi v) from rfl, dotProduct_smul, smul_eq_mul,
            map_mul, cj_dot]
        have q1 := hconj v v' s hs hv' a0 i
        have q2 := hconj v v' s hs hv' a0 j
        rw [e, hFe] at q1 q2
        rw [map_sub, map_mul, map_mul, dotP_eval, dotP_eval]
        apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hcs) (left_ne_zero_of_mul hv))
        linear_combination (cj (L j) ⬝ᵥ phi v) * q1 - (cj (L i) ⬝ᵥ phi v) * q2
      have := congrArg (eval v) h1
      rw [map_sub, map_mul, map_mul, dotP_eval, dotP_eval, hL, hL, map_zero] at this
      exact sub_eq_zero.1 this
    by_cases hc1 : c = 0
    · have h2 := fam (L := L) hre (fun y => by rw [← hMM, quad_eval hcc, hc1, zero_mul]) i0
      exact hu0 (MvPolynomial.funext fun v => by rw [hL, h2]; simp)
    · have hMc : Mᵀ * M = c • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
        have hsy : (Mᵀ * M)ᵀ = Mᵀ * M := by rw [transpose_mul, transpose_transpose]
        ext i j
        have h1 := hcc i j
        have h2 : (Mᵀ * M) j i = (Mᵀ * M) i j := congrFun (congrFun hsy i) j
        rw [h2] at h1
        rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs at h1 ⊢
        · linear_combination (1 / 2) * h1
        · linear_combination (1 / 2) * h1
      have hMc' : M * Mᵀ = c • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
        have h1 : (c⁻¹ • Mᵀ) * M = 1 := by rw [smul_mul, hMc, smul_smul, inv_mul_cancel₀ hc1, one_smul]
        have h2 := mul_eq_one_comm.1 h1
        rw [Matrix.mul_smul] at h2
        rw [← h2, smul_smul, mul_inv_cancel₀ hc1, one_smul]
      have hz1 : ∀ v, eval (M.mulVec (phi v)) (F a0 i0) = 0 := by
        have h1 : aeval u (F a0 i0) = 0 := by
          have hev : ∀ (v : Fin 7 → ℂ) (q : MvPolynomial (Fin 8) ℂ),
              eval v (aeval u q) = eval (fun i => eval v (u i)) q := by
            intro v q
            induction q using MvPolynomial.induction_on with
            | C r => rw [aeval_C, eval_C]; exact eval_C r
            | add p q hp hq => simp only [map_add, hp, hq]
            | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]
          refine dens hg0 fun v hv => ?_
          have := hD _ (phi_null v) a0 i0
          simp only [hFe] at this
          rw [eval_scaleC (hF a0 i0) (eval v (g a0)) (fun j => eval v (u j))] at this
          rw [hev]
          exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 3 hv)
        intro v
        have hev : ∀ (q : MvPolynomial (Fin 8) ℂ),
            eval v (aeval u q) = eval (fun i => eval v (u i)) q := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C r => rw [aeval_C, eval_C]; exact eval_C r
          | add p q hp hq => simp only [map_add, hp, hq]
          | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]
        have h2 := hev (F a0 i0)
        rw [h1, map_zero] at h2
        rw [h2]
        congr 2
        funext i
        rw [hL]; rfl
      have hee : ∀ y, ee ⬝ᵥ y = y 0 + Complex.I * y 1 := fun y => by
        simp [ee, dotProduct, Fin.sum_univ_eight]
      have h3 : dotP (M.mulVec ee) = 0 := by
        refine dens hp0 fun w hw => ?_
        by_contra h4
        rw [dotP_eval] at h4
        have h5 : M.mulVec ee ⬝ᵥ phi w = ee ⬝ᵥ Mᵀ.mulVec (phi w) := by
          rw [dotProduct_mulVec, vecMul_transpose]
        rw [h5, hee] at h4
        obtain ⟨v, s, hs, hv⟩ := gen (y := Mᵀ.mulVec (phi w)) (by
          rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hMc', smul_mulVec, one_mulVec, smul_dotProduct,
            phi_null, smul_zero]) h4
        have h6 := hz1 v
        rw [hv, show (fun i => s * (Mᵀ.mulVec (phi w)) i) = s • Mᵀ.mulVec (phi w) from rfl, mulVec_smul,
          mulVec_mulVec, hMc', smul_mulVec, one_mulVec, smul_smul,
          show (s * c) • phi w = fun i => (s * c) * phi w i from rfl, eval_scaleC (hF a0 i0)] at h6
        rw [hpe] at hw
        exact hw ((mul_eq_zero.1 h6).resolve_left (pow_ne_zero 3 (mul_ne_zero hs hc1)))
      have h4 := linQ (m := M.mulVec ee) fun v => by rw [← dotP_eval, h3, map_zero]
      have h5 : (Mᵀ * M).mulVec ee = 0 := by rw [← mulVec_mulVec, h4, mulVec_zero]
      rw [hMc, smul_mulVec, one_mulVec] at h5
      have h6 := congrFun h5 0
      simp [ee, hc1] at h6
  · -- the coefficients are linear
    have hlin : ∀ a, ∃ m : Fin 8 → ℂ, ∀ v, eval v (g a) = m ⬝ᵥ phi v := by
      intro a
      obtain ⟨d, hd⟩ := hrga a
      have hk1 : k' = 1 := by omega
      exact lin2 (by have := hgh a; rwa [hlk, hk1] at this) (c := d) (by rw [hd, hk1, pow_one])
    choose L hL using hlin
    let M : Matrix (Fin 7) (Fin 8) ℂ := Matrix.of L
    have hMM : ∀ y, y ⬝ᵥ (Mᵀ * M).mulVec y = ∑ i, (L i ⬝ᵥ y) * (L i ⬝ᵥ y) := by
      intro y
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    obtain ⟨c, hcc⟩ := quadQ (S := Mᵀ * M) fun v => by
      rw [hMM, ← hsg v]; exact Finset.sum_congr rfl fun i _ => by rw [hL]
    obtain ⟨y, hy, hy1⟩ := ker_few (by norm_num) M
    have hc1 : c = 0 := rk hcc hy (by rw [← mulVec_mulVec, hy1, mulVec_zero])
      (by rw [transpose_mul, transpose_transpose, ← mulVec_mulVec, hy1, mulVec_zero])
    have hre : ∀ v i j, (L i ⬝ᵥ phi v) * (cj (L j) ⬝ᵥ phi v) = (L j ⬝ᵥ phi v) * (cj (L i) ⬝ᵥ phi v) := by
      intro v i j
      have h1 : g i * dotP (cj (L j)) - g j * dotP (cj (L i)) = 0 := by
        refine dens (mul_ne_zero hu0 hZ0) fun v hv => ?_
        rw [map_mul] at hv
        obtain ⟨v', s, hs, hv'⟩ := hZ v (right_ne_zero_of_mul hv)
        have hcs : starRingEnd ℂ s ≠ 0 := by simpa using hs
        have e : ∀ i, starRingEnd ℂ (eval v' (g i)) = starRingEnd ℂ s * (cj (L i) ⬝ᵥ phi v) := by
          intro i
          rw [hL, hv', show (fun i => s * cj (phi v) i) = s • cj (phi v) from rfl, dotProduct_smul, smul_eq_mul,
            map_mul, cj_dot]
        have q1 := hconj v v' s hs hv' i i0
        have q2 := hconj v v' s hs hv' j i0
        rw [e, hFe] at q1 q2
        rw [map_sub, map_mul, map_mul, dotP_eval, dotP_eval]
        apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hcs) (left_ne_zero_of_mul hv))
        linear_combination (cj (L j) ⬝ᵥ phi v) * q1 - (cj (L i) ⬝ᵥ phi v) * q2
      have := congrArg (eval v) h1
      rw [map_sub, map_mul, map_mul, dotP_eval, dotP_eval, hL, hL, map_zero] at this
      exact sub_eq_zero.1 this
    have h2 := fam (L := L) hre (fun y => by rw [← hMM, quad_eval hcc, hc1, zero_mul]) a0
    exact hg0 (MvPolynomial.funext fun v => by rw [hL, h2]; simp)
  · -- the coefficients are constant
    have hcst : ∀ a, ∃ d, g a = C d := fun a =>
      ⟨_, (totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (by
        have := (hgh a).totalDegree_le; rwa [hlk, show k' = 0 by omega] at this)))⟩
    choose d hd using hcst
    have hre : ∀ i j, d i * starRingEnd ℂ (d j) = d j * starRingEnd ℂ (d i) := by
      intro i j
      have h1 : (C (d i * starRingEnd ℂ (d j) - d j * starRingEnd ℂ (d i)) : MvPolynomial (Fin 7) ℂ) = 0 := by
        refine dens (mul_ne_zero hu0 hZ0) fun v hv => ?_
        rw [map_mul] at hv
        obtain ⟨v', s, hs, hv'⟩ := hZ v (right_ne_zero_of_mul hv)
        have hcs : starRingEnd ℂ s ≠ 0 := by simpa using hs
        have q1 := hconj v v' s hs hv' i i0
        have q2 := hconj v v' s hs hv' j i0
        rw [hFe, hd, eval_C, eval_C] at q1 q2
        rw [eval_C]
        apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hcs) (left_ne_zero_of_mul hv))
        linear_combination starRingEnd ℂ (d j) * q1 - starRingEnd ℂ (d i) * q2
      exact sub_eq_zero.1 (C_injective _ _ (h1.trans C_0.symm))
    have h2 := realfam hre (by have := hsg 0; simpa only [hd, eval_C] using this) a0
    exact hg0 (by rw [hd, h2, C_0])

end E4
end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.U1

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.U1
section E5
open MvPolynomial Matrix

lemma evC (p : MvPolynomial (Fin 8) ℝ) (z : Fin 8 → ℂ) :
    eval (cj z) (map Complex.ofRealHom p) = starRingEnd ℂ (eval z (map Complex.ofRealHom p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [map_C, eval_C, eval_C]; exact (Complex.conj_ofReal a).symm
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, eval_X]; rfl

/-- A null vector is the image of the standard null vector under a scaled real rotation. -/
lemma frame {z : Fin 8 → ℂ} (hz : z ⬝ᵥ z = 0) (h0 : z ≠ 0) : ∃ (O : Matrix (Fin 8) (Fin 8) ℝ) (r : ℝ), r ≠ 0 ∧
    Oᵀ * O = 1 ∧ ∀ i, z i = r * (O.map Complex.ofReal).mulVec ee i := by
  have h1 : ∑ i, ((z i).re * (z i).re - (z i).im * (z i).im) = 0 := by
    have := congrArg Complex.re hz
    simpa [dotProduct] using this
  have h2 : ∑ i, (z i).re * (z i).im = 0 := by
    have := congrArg Complex.im hz
    simp only [dotProduct, Complex.im_sum, Complex.mul_im, Complex.zero_im] at this
    have e : ∑ i, ((z i).re * (z i).im + (z i).im * (z i).re) = 2 * ∑ i, (z i).re * (z i).im := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e] at this
    linarith
  rw [Finset.sum_sub_distrib] at h1
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ i, (z i).re * (z i).re := ⟨_, rfl⟩
  have hq' : ∑ i, (z i).im * (z i).im = q := by linarith
  have hqp : 0 < q := by
    refine lt_of_le_of_ne (hq ▸ Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => h0 ?_
    rw [← h] at hq hq'
    funext i
    have a := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 hq.symm i (Finset.mem_univ i)
    have b := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 hq' i (Finset.mem_univ i)
    exact Complex.ext (mul_self_eq_zero.1 a) (mul_self_eq_zero.1 b)
  have hr := Real.sqrt_pos.2 hqp
  have hrr := Real.mul_self_sqrt hqp.le
  obtain ⟨r, hrd⟩ : ∃ r, r = √q := ⟨_, rfl⟩
  rw [← hrd] at hr hrr
  have hr2 : r⁻¹ * r⁻¹ * q = 1 := by rw [← hrr]; field_simp
  let w : Fin 8 → EuclideanSpace ℝ (Fin 8) := fun k =>
    if k = 0 then WithLp.toLp 2 fun i => r⁻¹ * (z i).re else WithLp.toLp 2 fun i => r⁻¹ * (z i).im
  have hin : ∀ a b : Fin 8 → ℝ, inner ℝ (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin 8)) (WithLp.toLp 2 b) =
      ∑ i, a i * b i := fun a b => by
    simp [PiLp.inner_apply, mul_comm]
  have hon : Orthonormal ℝ (({0, 1} : Set (Fin 8)).restrict w) := by
    have e1 : ∑ i, r⁻¹ * (z i).re * (r⁻¹ * (z i).re) = 1 := by
      rw [← hr2, hq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, r⁻¹ * (z i).im * (r⁻¹ * (z i).im) = 1 := by
      rw [← hr2, ← hq', Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e3 : ∑ i, r⁻¹ * (z i).re * (r⁻¹ * (z i).im) = 0 := by
      rw [show (0 : ℝ) = r⁻¹ * r⁻¹ * ∑ i, (z i).re * (z i).im by rw [h2, mul_zero], Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e4 : ∑ i, r⁻¹ * (z i).im * (r⁻¹ * (z i).re) = 0 := by
      rw [← e3]; exact Finset.sum_congr rfl fun i _ => by ring
    have w0 : w 0 = WithLp.toLp 2 fun i => r⁻¹ * (z i).re := rfl
    have w1 : w 1 = WithLp.toLp 2 fun i => r⁻¹ * (z i).im := rfl
    rw [orthonormal_iff_ite]
    rintro ⟨a, rfl | rfl⟩ ⟨b, rfl | rfl⟩
    · show inner ℝ (w 0) (w 0) = _
      rw [w0, hin, e1]; simp
    · show inner ℝ (w 0) (w 1) = _
      rw [w0, w1, hin, e3, if_neg (by simp [Subtype.ext_iff])]
    · show inner ℝ (w 1) (w 0) = _
      rw [w0, w1, hin, e4, if_neg (by simp [Subtype.ext_iff])]
    · show inner ℝ (w 1) (w 1) = _
      rw [w1, hin, e2]; simp
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨Matrix.of fun i k => (b k) i, r, hr.ne', ?_, fun i => ?_⟩
  · ext a c
    have := (orthonormal_iff_ite.1 b.orthonormal) a c
    rw [Matrix.mul_apply, Matrix.one_apply, ← this, PiLp.inner_apply]
    simp [mul_comm]
  · have b0 : (b 0) i = r⁻¹ * (z i).re := by rw [hb 0 (by simp)]; rfl
    have b1 : (b 1) i = r⁻¹ * (z i).im := by rw [hb 1 (by simp)]; rfl
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have e : (Matrix.map (Matrix.of fun i k => (b k) i) Complex.ofReal).mulVec ee i =
        ((b 0) i : ℂ) + ((b 1) i : ℂ) * Complex.I := by
      simp [mulVec, dotProduct, Fin.sum_univ_eight, ee]
    rw [e, b0, b1]
    push_cast
    conv_lhs => rw [← Complex.re_add_im (z i)]
    field_simp

/-- All fields vanish on the null cone. -/
lemma null_zero {R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ} {t : Fin 7 → ℝ}
    {P : Fin 7 → Fin 8 → MvPolynomial (Fin 8) ℝ}
    (hR : ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))) (hD : Dat R t P)
    (h3 : ∀ a i, (P a i).IsHomogeneous 3) (ht : Function.Injective t) (z : Fin 8 → ℂ) (hz : z ⬝ᵥ z = 0)
    (a : Fin 7) (i : Fin 8) : eval z (map Complex.ofRealHom (P a i)) = 0 := by
  let G : Fin 7 → Fin 8 → MvPolynomial (Fin 8) ℂ := fun a i => map Complex.ofRealHom (P a i)
  have hG : ∀ a i, (G a i).IsHomogeneous 3 := fun a i => (h3 a i).map _
  have hN0 : ∀ z : Fin 8 → ℂ, z ⬝ᵥ z = 0 →
      eval z (map Complex.ofRealHom (∑ i, X i * X i : MvPolynomial (Fin 8) ℝ)) = 0 := by
    intro z hz
    simpa [dotProduct] using hz
  have hdv : ∀ (z : Fin 8 → ℂ), z ⬝ᵥ z = 0 → ∀ q : MvPolynomial (Fin 8) ℝ, (∑ i, X i * X i) ∣ q →
      eval z (map Complex.ofRealHom q) = 0 := by
    rintro z hz q ⟨g, rfl⟩
    rw [map_mul, map_mul, hN0 z hz, zero_mul]
  by_cases h0 : z = 0
  · subst h0
    have := eval_scaleC (hG a i) 0 0
    rw [show (fun i : Fin 8 => (0 : ℂ) * (0 : Fin 8 → ℂ) i) = 0 by funext i; simp] at this
    exact this.trans (by rw [zero_pow three_ne_zero, zero_mul])
  -- facts on the null cone
  have gM : ∀ z : Fin 8 → ℂ, z ⬝ᵥ z = 0 → ∀ a b i j, eval z (G a i) * eval z (G b j) = eval z (G a j) * eval z (G b i) := by
    intro z hz a b i j
    have := hdv z hz _ (minors hD h3 ht a b i j)
    simp only [map_sub, map_mul] at this
    exact sub_eq_zero.1 this
  have gS : ∀ z : Fin 8 → ℂ, z ⬝ᵥ z = 0 → ∀ i j, ∑ a, eval z (G a i) * eval z (G a j) = 0 := by
    intro z hz i j
    have e : ∑ a, P a i * P a j = (∑ i, X i * X i : MvPolynomial (Fin 8) ℝ) ^ 2 *
        (C (if i = j then 1 else 0) * (∑ i, X i * X i) - X i * X j) := by
      refine OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.hom_ext (n := 6) (IsHomogeneous.sum _ _ _ fun a _ => (h3 a i).mul (h3 a j))
        ((OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.N_hom.pow 2).mul ((OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.N_hom.C_mul _).sub ((isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ j))))
        fun u hu => ?_
      have k4 := congrFun (congrFun (hD u hu).2.2.2 i) j
      rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply] at k4
      rw [map_mul, map_pow, map_sub, map_mul, OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.N_eval, hu, eval_C, map_mul, eval_X, eval_X, one_pow, one_mul,
        mul_one, ← k4, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_mul]; rfl
    have := hdv z hz _ (Dvd.dvd.trans (dvd_pow_self _ two_ne_zero) (Dvd.intro _ e.symm))
    simpa only [map_sum, map_mul] using this
  have gO : ∀ z : Fin 8 → ℂ, z ⬝ᵥ z = 0 → ∀ a, ∑ i, eval z (G a i) * eval z (G a i) = 0 := by
    intro z hz a
    have e : ∑ i, P a i * P a i = (∑ i, X i * X i : MvPolynomial (Fin 8) ℝ) ^ 3 := by
      refine OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.hom_ext (n := 6) (IsHomogeneous.sum _ _ _ fun i _ => (h3 a i).mul (h3 a i)) (OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.N_hom.pow 3)
        fun u hu => ?_
      have k1 := congrFun (congrFun (hD u hu).1 a) a
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at k1
      rw [map_pow, OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.N_eval, hu, one_pow, ← k1, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_mul]; rfl
    have := hdv z hz _ (e ▸ dvd_pow_self _ three_ne_zero)
    simpa only [map_sum, map_mul] using this
  have gT : ∀ z : Fin 8 → ℂ, ∀ a, ∑ i, eval z (G a i) * z i = 0 := by
    intro z a
    have e : ∑ i, P a i * X i = 0 := by
      refine OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.hom_ext (n := 4) (IsHomogeneous.sum _ _ _ fun i _ => (h3 a i).mul (isHomogeneous_X ℝ i))
        (isHomogeneous_zero _ _ _) fun u hu => ?_
      rw [map_zero, ← (hD u hu).2.1 a, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_mul, eval_X, mul_comm]
    have := congrArg (fun q => eval z (map Complex.ofRealHom q)) e
    simpa only [map_sum, map_mul, map_X, eval_X, map_zero] using this
  have hcomp : ∀ (z : Fin 8 → ℂ) (f : Fin 8 → MvPolynomial (Fin 8) ℝ) (q : MvPolynomial (Fin 8) ℝ),
      eval z (map Complex.ofRealHom (aeval f q)) =
        eval (fun i => eval z (map Complex.ofRealHom (f i))) (map Complex.ofRealHom q) := by
    intro z f q
    induction q using MvPolynomial.induction_on with
    | C r => rw [aeval_C, map_C, eval_C]; show eval z (map Complex.ofRealHom (C r)) = _; rw [map_C, eval_C]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X, map_X, eval_X]
  have gD : ∀ z : Fin 8 → ℂ, z ⬝ᵥ z = 0 → ∀ a i, eval (fun j => eval z (G a j)) (G a i) = 0 := by
    intro z hz a i
    have := congrArg (fun q => eval z (map Complex.ofRealHom q)) (iter hR hD h3 ht a i)
    simp only [map_mul, map_pow, hN0 z hz, hcomp] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (this.trans (by simp))
  -- rotation
  obtain ⟨O, r, hr, hO, hzO⟩ := frame hz h0
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.1 hO
  let Oc : Matrix (Fin 8) (Fin 8) ℂ := O.map Complex.ofReal
  have hOc : Ocᵀ * Oc = 1 := by
    have := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M.map Complex.ofRealHom) hO
    simp only [Matrix.map_mul, Matrix.transpose_map] at this
    rw [show Oc = O.map Complex.ofRealHom from rfl, ← Matrix.transpose_map] at *
    simpa using this
  have hOc' : Oc * Ocᵀ = 1 := mul_eq_one_comm.1 hOc
  let rot : Fin 8 → MvPolynomial (Fin 8) ℂ := fun i => ∑ j, C (Oc i j) * X j
  let F : Fin 7 → Fin 8 → MvPolynomial (Fin 8) ℂ := fun a l => ∑ i, C (Oc i l) * aeval rot (G a i)
  have hrote : ∀ (y : Fin 8 → ℂ) (q : MvPolynomial (Fin 8) ℂ), eval y (aeval rot q) = eval (Oc.mulVec y) q := by
    intro y q
    induction q using MvPolynomial.induction_on with
    | C r => rw [aeval_C, eval_C]; exact eval_C r
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp, aeval_X, eval_X, rot, map_sum, eval_C]
      rfl
  have hFe : ∀ y a, (fun l => eval y (F a l)) = Ocᵀ.mulVec fun i => eval (Oc.mulVec y) (G a i) := by
    intro y a
    funext l
    simp only [F, map_sum, map_mul, eval_C, hrote]
    rfl
  have hFe' : ∀ y a l, eval y (F a l) = ∑ i, Oc i l * eval (Oc.mulVec y) (G a i) := fun y a l =>
    congrFun (hFe y a) l
  have hnull : ∀ y : Fin 8 → ℂ, y ⬝ᵥ y = 0 → Oc.mulVec y ⬝ᵥ Oc.mulVec y = 0 := by
    intro y hy
    rw [dotProduct_mulVec, vecMul_mulVec, hOc, vecMul_one, hy]
  have hcO : ∀ y, Oc.mulVec (cj y) = cj (Oc.mulVec y) := by
    intro y
    funext i
    simp [mulVec, dotProduct, cj, Oc]
  have hcore : ∀ i, eval ee (F a i) = 0 := fun i => core F
    (fun a l => IsHomogeneous.sum _ _ _ fun i _ => by
      have := (hG a i).aeval (S := ℂ) (n := 1) rot (fun i => IsHomogeneous.sum _ _ _ fun j _ =>
        (isHomogeneous_X ℂ j).C_mul _)
      rw [one_mul] at this
      exact this.C_mul _)
    (fun a i z => by
      rw [hFe', hFe', map_sum, hcO]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [evC, map_mul]
      congr 1
      exact (Complex.conj_ofReal _).symm)
    (fun y hy a b i j => by
      simp only [hFe', Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      linear_combination Oc l i * Oc k j * gM _ (hnull y hy) a b l k)
    (fun y hy i => by
      simp only [hFe', Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [show (0 : ℂ) = Oc k i * Oc l i * ∑ a, eval (Oc.mulVec y) (G a k) * eval (Oc.mulVec y) (G a l) by
        rw [gS _ (hnull y hy), mul_zero], Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring)
    (fun y hy a => by
      show (fun l => eval y (F a l)) ⬝ᵥ (fun l => eval y (F a l)) = 0
      rw [hFe, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hOc', one_mulVec]
      exact gO _ (hnull y hy) a)
    (fun y hy a => by
      show (fun l => eval y (F a l)) ⬝ᵥ y = 0
      rw [hFe, dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      exact gT _ a)
    (fun y hy a i => by
      rw [hFe', hFe, mulVec_mulVec, hOc', one_mulVec]
      exact Finset.sum_eq_zero fun j _ => by rw [gD _ (hnull y hy) a j, mul_zero])
    a i
  have h5 : (fun i => eval (Oc.mulVec ee) (G a i)) = 0 := by
    have h6 : Ocᵀ.mulVec (fun i => eval (Oc.mulVec ee) (G a i)) = 0 := by
      rw [← hFe]; funext i; exact hcore i
    have := congrArg Oc.mulVec h6
    rwa [mulVec_mulVec, hOc', one_mulVec, mulVec_zero] at this
  have h7 : z = fun i => (r : ℂ) * Oc.mulVec ee i := funext hzO
  rw [h7]
  exact (eval_scaleC (hG a i) _ _).trans (by rw [show eval (Oc.mulVec ee) (G a i) = 0 from congrFun h5 i, mul_zero])

/-- A real polynomial that vanishes on the complex null cone is divisible by the squared norm. -/
lemma nulls {q : MvPolynomial (Fin 8) ℝ}
    (h : ∀ z : Fin 8 → ℂ, z ⬝ᵥ z = 0 → eval z (map Complex.ofRealHom q) = 0) : (∑ i, X i * X i) ∣ q := by
  have hp : (Ideal.span {(∑ i, X i * X i : MvPolynomial (Fin 8) ℂ)}).IsPrime :=
    (Ideal.span_singleton_prime OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.T2.irrC.ne_zero).2
      (UniqueFactorizationMonoid.irreducible_iff_prime.1 OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.T2.irrC)
  have h1 : map Complex.ofRealHom q ∈
      vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {(∑ i, X i * X i : MvPolynomial (Fin 8) ℂ)})) := by
    rw [mem_vanishingIdeal_iff]
    intro z hz
    have h2 := (mem_zeroLocus_iff.1 hz) _ (Ideal.mem_span_singleton_self _)
    have h3 := h z (by simpa [dotProduct] using h2)
    simpa [aeval_eq_eval] using h3
  rw [vanishingIdeal_zeroLocus_eq_radical, hp.radical, Ideal.mem_span_singleton] at h1
  obtain ⟨g, hg⟩ := h1
  have hre : ∀ g : MvPolynomial (Fin 8) ℂ, ∃ A : MvPolynomial (Fin 8) ℝ, ∃ B : MvPolynomial (Fin 8) ℝ,
      ∀ x : Fin 8 → ℝ, eval (fun i => ((x i : ℝ) : ℂ)) g = ((eval x A : ℝ) : ℂ) + ((eval x B : ℝ) : ℂ) * Complex.I := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨C a.re, C a.im, fun x => by simp only [eval_C]; exact (Complex.re_add_im a).symm⟩
    | add p q hp hq =>
      obtain ⟨A, B, h⟩ := hp
      obtain ⟨A', B', h'⟩ := hq
      exact ⟨A + A', B + B', fun x => by rw [map_add, h, h', map_add, map_add]; push_cast; ring⟩
    | mul_X p i hp =>
      obtain ⟨A, B, h⟩ := hp
      exact ⟨A * X i, B * X i, fun x => by rw [map_mul, h, map_mul, map_mul, eval_X, eval_X]; push_cast; ring⟩
  obtain ⟨A, B, hAB⟩ := hre g
  refine ⟨A, MvPolynomial.funext fun x => ?_⟩
  have h2 := congrArg (eval fun i => ((x i : ℝ) : ℂ)) hg
  rw [OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.T2.ev_real, map_mul, hAB] at h2
  have h3 : eval (fun i => ((x i : ℝ) : ℂ)) (∑ i, X i * X i : MvPolynomial (Fin 8) ℂ) =
      ((eval x (∑ i, X i * X i : MvPolynomial (Fin 8) ℝ) : ℝ) : ℂ) := by simp
  rw [h3] at h2
  have h4 := congrArg Complex.re h2
  rw [Complex.re_ofReal_mul] at h4
  rw [map_mul]
  simpa using h4

theorem main : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro R t P hR ht h3 hU
  exact ⟨0, fun i => nulls fun z hz => null_zero hR (dat hU) h3 ht z hz 0 i⟩

end E5
end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.U1

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 :=
  OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3.U1.main
