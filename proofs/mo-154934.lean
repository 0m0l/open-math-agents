import OMAStatements.S_mo_154934
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Proof of MathOverflow 154934: Frobenius Rank of $S^3$

We prove that the Frobenius rank of the $3$-sphere $S^3 \subset \mathbb{R}^4$ is $2$ by
explicitly constructing two globally defined smooth vector fields $X_1, X_2 : \mathbb{R}^4 \to \mathbb{R}^4$
tangent to $S^3$ that span the tangent distribution of a Reeb foliation on $S^3$:
- Let $r(p) = p_0^2 + p_1^2$, $a(r) = \psi(r - 1/2)$, $b(r) = \psi(1/2 - r)$ where
  $\psi = \mathrm{expNegInvGlue} \in C^\infty(\mathbb{R})$ vanishes on $(-\infty, 0]$
  and is strictly positive on $(0, \infty)$.
- Define the smooth Reeb normal field $W(p) = R(p) + a(r(p)) J_1(p) + b(r(p)) J_2(p)$,
  which is tangent to $S^3$, nowhere vanishing on $S^3$, and satisfies $\langle W(p), E_1(p) \rangle \ge 0$
  everywhere against the left-invariant quaternion orthonormal frame $(E_1, E_2, E_3)$.
- Because the normalized normal $n(p) = (n_1, n_2, n_3) \in S^2$ satisfies $n_1(p) \ge 0$
  everywhere, the Householder/stereographic framing
  $$X_1 = -n_2 E_1 + \left(1 - \frac{n_2^2}{1+n_1}\right) E_2 - \frac{n_2 n_3}{1+n_1} E_3,$$
  $$X_2 = -n_3 E_1 - \frac{n_2 n_3}{1+n_1} E_2 + \left(1 - \frac{n_3^2}{1+n_1}\right) E_3$$
  gives two globally smooth, pointwise orthonormal tangent vector fields on $S^3$ spanning
  $T_p S^3 \cap W(p)^\perp$.
- Differentiating $\langle X_i, p \rangle = 0$ and $\langle X_i, W \rangle = 0$ along curves on
  $S^3$ reduces involutivity $[X_1, X_2](p) \in \mathrm{Span}(X_1(p), X_2(p))$ to the
  integrability identity $\langle u, DW_p(v) \rangle - \langle v, DW_p(u) \rangle = 0$ for
  $u, v \in T_p S^3 \cap W(p)^\perp$, which holds identically on $\{r < 1/2\}$, $\{r = 1/2\}$,
  and $\{r > 1/2\}$.
-/

namespace OMA.S_mo_154934

section Helpers

private def dot4 (u v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, u i * v i

private lemma dot4_eq (u v : Fin 4 → ℝ) :
    dot4 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp only [dot4, Fin.sum_univ_four]

private lemma dot4_comm (u v : Fin 4 → ℝ) : dot4 u v = dot4 v u := by
  simp only [dot4_eq]; ring

private lemma dot4_self_nonneg (u : Fin 4 → ℝ) : 0 ≤ dot4 u u := by
  rw [dot4_eq]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]

private lemma dot4_self_eq_sum_sq (u : Fin 4 → ℝ) :
    dot4 u u = ∑ r : Fin 4, u r ^ 2 := by
  simp only [dot4, sq]

private def rFun (p : Fin 4 → ℝ) : ℝ := p 0 ^ 2 + p 1 ^ 2

private noncomputable def aFun (r : ℝ) : ℝ := expNegInvGlue (r - 1 / 2)

private noncomputable def bFun (r : ℝ) : ℝ := expNegInvGlue (1 / 2 - r)

private def E1 (p : Fin 4 → ℝ) : Fin 4 → ℝ := ![-p 1, p 0, -p 3, p 2]
private def E2 (p : Fin 4 → ℝ) : Fin 4 → ℝ := ![-p 2, p 3, p 0, -p 1]
private def E3 (p : Fin 4 → ℝ) : Fin 4 → ℝ := ![-p 3, -p 2, p 1, p 0]

private def Rvec (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(1 - rFun p) * p 0, (1 - rFun p) * p 1, -rFun p * p 2, -rFun p * p 3]

private def J1 (p : Fin 4 → ℝ) : Fin 4 → ℝ := ![-p 1, p 0, 0, 0]
private def J2 (p : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 0, -p 3, p 2]

private noncomputable def Wvec (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => Rvec p i + aFun (rFun p) * J1 p i + bFun (rFun p) * J2 p i

private noncomputable def w1 (p : Fin 4 → ℝ) : ℝ := dot4 (Wvec p) (E1 p)
private noncomputable def w2 (p : Fin 4 → ℝ) : ℝ := dot4 (Wvec p) (E2 p)
private noncomputable def w3 (p : Fin 4 → ℝ) : ℝ := dot4 (Wvec p) (E3 p)

private noncomputable def denomSq (p : Fin 4 → ℝ) : ℝ :=
  dot4 (Wvec p) (Wvec p) + (1 - dot4 p p) ^ 2

private noncomputable def sFun (p : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (denomSq p)

private noncomputable def n1 (p : Fin 4 → ℝ) : ℝ := w1 p / sFun p
private noncomputable def n2 (p : Fin 4 → ℝ) : ℝ := w2 p / sFun p
private noncomputable def n3 (p : Fin 4 → ℝ) : ℝ := w3 p / sFun p

private noncomputable def X1 (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i =>
    (-n2 p) * E1 p i +
    (1 - n2 p ^ 2 / (1 + n1 p)) * E2 p i +
    (-(n2 p * n3 p) / (1 + n1 p)) * E3 p i

private noncomputable def X2 (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i =>
    (-n3 p) * E1 p i +
    (-(n2 p * n3 p) / (1 + n1 p)) * E2 p i +
    (1 - n3 p ^ 2 / (1 + n1 p)) * E3 p i

/-! ### Section 1: Pointwise Algebra on $\mathbb{R}^4$ and $S^3$ -/

private lemma w1_eq (p : Fin 4 → ℝ) :
    w1 p = aFun (rFun p) * (p 0 ^ 2 + p 1 ^ 2) + bFun (rFun p) * (p 2 ^ 2 + p 3 ^ 2) := by
  simp only [w1, dot4_eq, Wvec, Rvec, J1, J2, E1, rFun, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma w1_nonneg (p : Fin 4 → ℝ) : 0 ≤ w1 p := by
  rw [w1_eq]
  have ha : 0 ≤ aFun (rFun p) := expNegInvGlue.nonneg _
  have hb : 0 ≤ bFun (rFun p) := expNegInvGlue.nonneg _
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]

private lemma Wvec_norm_sq_on_sphere {p : Fin 4 → ℝ} (hp : dot4 p p = 1) :
    dot4 (Wvec p) (Wvec p) =
      rFun p * (1 - rFun p) + aFun (rFun p) ^ 2 * rFun p +
      bFun (rFun p) ^ 2 * (1 - rFun p) := by
  rw [dot4_eq] at hp
  simp only [dot4_eq, Wvec, Rvec, J1, J2, rFun, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination ((p 0 ^ 2 + p 1 ^ 2) ^ 2 + bFun (p 0 ^ 2 + p 1 ^ 2) ^ 2) * hp

private lemma denomSq_pos (p : Fin 4 → ℝ) : 0 < denomSq p := by
  unfold denomSq
  by_cases hp : dot4 p p = 1
  · rw [hp, sub_self, zero_pow two_ne_zero, add_zero, Wvec_norm_sq_on_sphere hp]
    set r := rFun p
    have hr0 : 0 ≤ r := by unfold r rFun; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hr1 : r ≤ 1 := by
      rw [dot4_eq] at hp
      unfold r rFun
      nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
    by_cases h0 : r = 0
    · rw [h0]
      have hb : 0 < bFun 0 := expNegInvGlue.pos_of_pos (by norm_num)
      nlinarith [sq_nonneg (aFun 0)]
    · by_cases h1 : r = 1
      · rw [h1]
        have ha : 0 < aFun 1 := expNegInvGlue.pos_of_pos (by norm_num)
        nlinarith [sq_nonneg (bFun 1)]
      · have hpos : 0 < r * (1 - r) := mul_pos (lt_of_le_of_ne hr0 (Ne.symm h0)) (sub_pos.mpr (lt_of_le_of_ne hr1 h1))
        nlinarith [sq_nonneg (aFun r), sq_nonneg (bFun r)]
  · have hsq : 0 < (1 - dot4 p p) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hp))
    linarith [dot4_self_nonneg (Wvec p)]

private lemma sFun_pos (p : Fin 4 → ℝ) : 0 < sFun p :=
  Real.sqrt_pos.mpr (denomSq_pos p)

private lemma n1_nonneg (p : Fin 4 → ℝ) : 0 ≤ n1 p :=
  div_nonneg (w1_nonneg p) (le_of_lt (sFun_pos p))

private lemma one_add_n1_pos (p : Fin 4 → ℝ) : 0 < 1 + n1 p := by
  linarith [n1_nonneg p]

private lemma Wvec_dot_p_on_sphere {p : Fin 4 → ℝ} (hp : dot4 p p = 1) :
    dot4 (Wvec p) p = 0 := by
  rw [dot4_eq] at hp
  simp only [dot4_eq, Wvec, Rvec, J1, J2, rFun, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination -(p 0 ^ 2 + p 1 ^ 2) * hp

private lemma E_basis_expand {p : Fin 4 → ℝ} (hp : dot4 p p = 1) (v : Fin 4 → ℝ) (i : Fin 4) :
    v i = dot4 v p * p i + dot4 v (E1 p) * E1 p i +
      dot4 v (E2 p) * E2 p i + dot4 v (E3 p) * E3 p i := by
  rw [dot4_eq] at hp
  fin_cases i
  · change v 0 = dot4 v p * p 0 + dot4 v (E1 p) * E1 p 0 + dot4 v (E2 p) * E2 p 0 + dot4 v (E3 p) * E3 p 0
    simp only [dot4_eq, E1, E2, E3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -v 0 * hp
  · change v 1 = dot4 v p * p 1 + dot4 v (E1 p) * E1 p 1 + dot4 v (E2 p) * E2 p 1 + dot4 v (E3 p) * E3 p 1
    simp only [dot4_eq, E1, E2, E3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -v 1 * hp
  · change v 2 = dot4 v p * p 2 + dot4 v (E1 p) * E1 p 2 + dot4 v (E2 p) * E2 p 2 + dot4 v (E3 p) * E3 p 2
    simp only [dot4_eq, E1, E2, E3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -v 2 * hp
  · change v 3 = dot4 v p * p 3 + dot4 v (E1 p) * E1 p 3 + dot4 v (E2 p) * E2 p 3 + dot4 v (E3 p) * E3 p 3
    simp only [dot4_eq, E1, E2, E3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -v 3 * hp

private lemma dot4_eq_E_coords {p : Fin 4 → ℝ} (hp : dot4 p p = 1) (u v : Fin 4 → ℝ) :
    dot4 u v = dot4 u p * dot4 v p + dot4 u (E1 p) * dot4 v (E1 p) +
      dot4 u (E2 p) * dot4 v (E2 p) + dot4 u (E3 p) * dot4 v (E3 p) := by
  rw [dot4_eq] at hp
  simp only [dot4_eq, E1, E2, E3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination -(u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) * hp

private lemma n_sq_sum_on_sphere {p : Fin 4 → ℝ} (hp : dot4 p p = 1) :
    n1 p ^ 2 + n2 p ^ 2 + n3 p ^ 2 = 1 := by
  have hs : sFun p ≠ 0 := ne_of_gt (sFun_pos p)
  have hs2 : sFun p ^ 2 = dot4 (Wvec p) (Wvec p) := by
    rw [sFun, Real.sq_sqrt (le_of_lt (denomSq_pos p)), denomSq, hp, sub_self,
      zero_pow two_ne_zero, add_zero]
  have hw := dot4_eq_E_coords hp (Wvec p) (Wvec p)
  rw [Wvec_dot_p_on_sphere hp] at hw
  have hsum : w1 p ^ 2 + w2 p ^ 2 + w3 p ^ 2 = sFun p ^ 2 := by
    unfold w1 w2 w3
    linarith [hw, hs2]
  unfold n1 n2 n3
  field_simp [hs]
  exact hsum

private lemma X1_dot_p (p : Fin 4 → ℝ) : dot4 (X1 p) p = 0 := by
  simp only [dot4_eq, X1, E1, E2, E3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma X2_dot_p (p : Fin 4 → ℝ) : dot4 (X2 p) p = 0 := by
  simp only [dot4_eq, X2, E1, E2, E3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma dot4_lincomb_E {p : Fin 4 → ℝ} (hp : dot4 p p = 1)
    (a1 a2 a3 b1 b2 b3 : ℝ) :
    dot4 (fun i => a1 * E1 p i + a2 * E2 p i + a3 * E3 p i)
         (fun i => b1 * E1 p i + b2 * E2 p i + b3 * E3 p i) =
      a1 * b1 + a2 * b2 + a3 * b3 := by
  rw [dot4_eq] at hp
  simp only [dot4_eq, E1, E2, E3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (a1 * b1 + a2 * b2 + a3 * b3) * hp

private lemma X1_dot_Wvec_on_sphere {p : Fin 4 → ℝ} (hp : dot4 p p = 1) :
    dot4 (X1 p) (Wvec p) = 0 := by
  have hW : Wvec p = fun i => w1 p * E1 p i + w2 p * E2 p i + w3 p * E3 p i := by
    ext i
    have h := E_basis_expand hp (Wvec p) i
    rw [Wvec_dot_p_on_sphere hp, zero_mul, zero_add] at h
    exact h
  rw [hW]
  change dot4 (fun i => (-n2 p) * E1 p i + (1 - n2 p ^ 2 / (1 + n1 p)) * E2 p i +
      (-(n2 p * n3 p) / (1 + n1 p)) * E3 p i) _ = 0
  rw [dot4_lincomb_E hp]
  have hs : sFun p ≠ 0 := ne_of_gt (sFun_pos p)
  have h1n : 1 + n1 p ≠ 0 := ne_of_gt (one_add_n1_pos p)
  have hnsq := n_sq_sum_on_sphere hp
  have hw1 : w1 p = n1 p * sFun p := (div_mul_cancel₀ _ hs).symm
  have hw2 : w2 p = n2 p * sFun p := (div_mul_cancel₀ _ hs).symm
  have hw3 : w3 p = n3 p * sFun p := (div_mul_cancel₀ _ hs).symm
  rw [hw1, hw2, hw3]
  field_simp [h1n]
  linear_combination -sFun p * n2 p * hnsq

private lemma X2_dot_Wvec_on_sphere {p : Fin 4 → ℝ} (hp : dot4 p p = 1) :
    dot4 (X2 p) (Wvec p) = 0 := by
  have hW : Wvec p = fun i => w1 p * E1 p i + w2 p * E2 p i + w3 p * E3 p i := by
    ext i
    have h := E_basis_expand hp (Wvec p) i
    rw [Wvec_dot_p_on_sphere hp, zero_mul, zero_add] at h
    exact h
  rw [hW]
  change dot4 (fun i => (-n3 p) * E1 p i + (-(n2 p * n3 p) / (1 + n1 p)) * E2 p i +
      (1 - n3 p ^ 2 / (1 + n1 p)) * E3 p i) _ = 0
  rw [dot4_lincomb_E hp]
  have hs : sFun p ≠ 0 := ne_of_gt (sFun_pos p)
  have h1n : 1 + n1 p ≠ 0 := ne_of_gt (one_add_n1_pos p)
  have hnsq := n_sq_sum_on_sphere hp
  have hw1 : w1 p = n1 p * sFun p := (div_mul_cancel₀ _ hs).symm
  have hw2 : w2 p = n2 p * sFun p := (div_mul_cancel₀ _ hs).symm
  have hw3 : w3 p = n3 p * sFun p := (div_mul_cancel₀ _ hs).symm
  rw [hw1, hw2, hw3]
  field_simp [h1n]
  linear_combination -sFun p * n3 p * hnsq

private lemma X1_X2_orthonormal_on_sphere {p : Fin 4 → ℝ} (hp : dot4 p p = 1) :
    dot4 (X1 p) (X1 p) = 1 ∧ dot4 (X2 p) (X2 p) = 1 ∧ dot4 (X1 p) (X2 p) = 0 := by
  have h1n : 1 + n1 p ≠ 0 := ne_of_gt (one_add_n1_pos p)
  have hnsq := n_sq_sum_on_sphere hp
  refine ⟨?_, ?_, ?_⟩
  · unfold X1
    rw [dot4_lincomb_E hp]
    field_simp [h1n]
    linear_combination n2 p ^ 2 * hnsq
  · unfold X2
    rw [dot4_lincomb_E hp]
    field_simp [h1n]
    linear_combination n3 p ^ 2 * hnsq
  · change dot4 (fun i => (-n2 p) * E1 p i + (1 - n2 p ^ 2 / (1 + n1 p)) * E2 p i +
        (-(n2 p * n3 p) / (1 + n1 p)) * E3 p i)
        (fun i => (-n3 p) * E1 p i + (-(n2 p * n3 p) / (1 + n1 p)) * E2 p i +
        (1 - n3 p ^ 2 / (1 + n1 p)) * E3 p i) = 0
    rw [dot4_lincomb_E hp]
    field_simp [h1n]
    linear_combination n2 p * n3 p * hnsq

private lemma mem_span_X1_X2_of_ortho {p v : Fin 4 → ℝ} (hp : dot4 p p = 1)
    (hvp : dot4 v p = 0) (hvW : dot4 v (Wvec p) = 0) :
    v ∈ Submodule.span ℝ (Set.range (![X1 p, X2 p] : Fin 2 → Fin 4 → ℝ)) := by
  have hlin : v = dot4 v (X1 p) • X1 p + dot4 v (X2 p) • X2 p := by
    have hs : sFun p ≠ 0 := ne_of_gt (sFun_pos p)
    have h1n : 1 + n1 p ≠ 0 := ne_of_gt (one_add_n1_pos p)
    have hnsq := n_sq_sum_on_sphere hp
    have hW_v : dot4 v (E1 p) * n1 p + dot4 v (E2 p) * n2 p + dot4 v (E3 p) * n3 p = 0 := by
      have h := dot4_eq_E_coords hp v (Wvec p)
      rw [hvW, hvp, zero_mul, zero_add] at h
      have hw1 : dot4 (Wvec p) (E1 p) = n1 p * sFun p := (div_mul_cancel₀ _ hs).symm
      have hw2 : dot4 (Wvec p) (E2 p) = n2 p * sFun p := (div_mul_cancel₀ _ hs).symm
      have hw3 : dot4 (Wvec p) (E3 p) = n3 p * sFun p := (div_mul_cancel₀ _ hs).symm
      have hmul : (dot4 v (E1 p) * n1 p + dot4 v (E2 p) * n2 p + dot4 v (E3 p) * n3 p) * sFun p = 0 := by
        rw [hw1, hw2, hw3] at h
        linear_combination -h
      exact (mul_eq_zero.mp hmul).resolve_right hs
    have hE : ∀ i, v i = dot4 v (E1 p) * E1 p i + dot4 v (E2 p) * E2 p i + dot4 v (E3 p) * E3 p i := by
      intro i
      have := E_basis_expand hp v i
      rw [hvp, zero_mul, zero_add] at this
      exact this
    have hvX1 : dot4 v (X1 p) =
        dot4 v (E1 p) * (-n2 p) + dot4 v (E2 p) * (1 - n2 p ^ 2 / (1 + n1 p)) +
        dot4 v (E3 p) * (-(n2 p * n3 p) / (1 + n1 p)) := by
      have hv_eq : v = fun i => dot4 v (E1 p) * E1 p i + dot4 v (E2 p) * E2 p i + dot4 v (E3 p) * E3 p i :=
        funext hE
      conv_lhs => rw [hv_eq]
      exact dot4_lincomb_E hp _ _ _ _ _ _
    have hvX2 : dot4 v (X2 p) =
        dot4 v (E1 p) * (-n3 p) + dot4 v (E2 p) * (-(n2 p * n3 p) / (1 + n1 p)) +
        dot4 v (E3 p) * (1 - n3 p ^ 2 / (1 + n1 p)) := by
      have hv_eq : v = fun i => dot4 v (E1 p) * E1 p i + dot4 v (E2 p) * E2 p i + dot4 v (E3 p) * E3 p i :=
        funext hE
      conv_lhs => rw [hv_eq]
      exact dot4_lincomb_E hp _ _ _ _ _ _
    ext i
    rw [hE i]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvX1, hvX2, X1, X2]
    have hc1 :
        (dot4 v (E1 p) * -n2 p + dot4 v (E2 p) * (1 - n2 p ^ 2 / (1 + n1 p)) +
          dot4 v (E3 p) * (-(n2 p * n3 p) / (1 + n1 p))) * -n2 p +
        (dot4 v (E1 p) * -n3 p + dot4 v (E2 p) * (-(n2 p * n3 p) / (1 + n1 p)) +
          dot4 v (E3 p) * (1 - n3 p ^ 2 / (1 + n1 p))) * -n3 p = dot4 v (E1 p) := by
      field_simp [h1n]
      linear_combination (dot4 v (E1 p) * (1 + n1 p) + dot4 v (E2 p) * n2 p + dot4 v (E3 p) * n3 p) * hnsq
        - (1 + n1 p) * n1 p * hW_v
    have hc2 :
        (dot4 v (E1 p) * -n2 p + dot4 v (E2 p) * (1 - n2 p ^ 2 / (1 + n1 p)) +
          dot4 v (E3 p) * (-(n2 p * n3 p) / (1 + n1 p))) * (1 - n2 p ^ 2 / (1 + n1 p)) +
        (dot4 v (E1 p) * -n3 p + dot4 v (E2 p) * (-(n2 p * n3 p) / (1 + n1 p)) +
          dot4 v (E3 p) * (1 - n3 p ^ 2 / (1 + n1 p))) * (-(n2 p * n3 p) / (1 + n1 p)) = dot4 v (E2 p) := by
      field_simp [h1n]
      linear_combination (dot4 v (E2 p) * n2 p ^ 2 + dot4 v (E3 p) * n2 p * n3 p + dot4 v (E1 p) * n2 p * (1 + n1 p)) * hnsq
        - n2 p * (1 + n1 p) ^ 2 * hW_v
    have hc3 :
        (dot4 v (E1 p) * -n2 p + dot4 v (E2 p) * (1 - n2 p ^ 2 / (1 + n1 p)) +
          dot4 v (E3 p) * (-(n2 p * n3 p) / (1 + n1 p))) * (-(n2 p * n3 p) / (1 + n1 p)) +
        (dot4 v (E1 p) * -n3 p + dot4 v (E2 p) * (-(n2 p * n3 p) / (1 + n1 p)) +
          dot4 v (E3 p) * (1 - n3 p ^ 2 / (1 + n1 p))) * (1 - n3 p ^ 2 / (1 + n1 p)) = dot4 v (E3 p) := by
      field_simp [h1n]
      linear_combination (dot4 v (E3 p) * n3 p ^ 2 + dot4 v (E2 p) * n2 p * n3 p + dot4 v (E1 p) * n3 p * (1 + n1 p)) * hnsq
        - n3 p * (1 + n1 p) ^ 2 * hW_v
    linear_combination -(E1 p i * hc1 + E2 p i * hc2 + E3 p i * hc3)
  rw [hlin]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-! ### Section 2: Smoothness ($C^\infty$) of $W, X_1, X_2$ -/

private lemma contDiff_rFun : ContDiff ℝ (⊤ : ℕ∞) rFun := by
  unfold rFun
  exact ((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2)

private lemma contDiff_aFun : ContDiff ℝ (⊤ : ℕ∞) aFun :=
  expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)

private lemma contDiff_bFun : ContDiff ℝ (⊤ : ℕ∞) bFun :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

private lemma contDiff_E1 : ContDiff ℝ (⊤ : ℕ∞) E1 := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (contDiff_apply ℝ ℝ 1).neg
  · exact contDiff_apply ℝ ℝ 0
  · exact (contDiff_apply ℝ ℝ 3).neg
  · exact contDiff_apply ℝ ℝ 2

private lemma contDiff_E2 : ContDiff ℝ (⊤ : ℕ∞) E2 := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (contDiff_apply ℝ ℝ 2).neg
  · exact contDiff_apply ℝ ℝ 3
  · exact contDiff_apply ℝ ℝ 0
  · exact (contDiff_apply ℝ ℝ 1).neg

private lemma contDiff_E3 : ContDiff ℝ (⊤ : ℕ∞) E3 := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (contDiff_apply ℝ ℝ 3).neg
  · exact (contDiff_apply ℝ ℝ 2).neg
  · exact contDiff_apply ℝ ℝ 1
  · exact contDiff_apply ℝ ℝ 0

private lemma contDiff_Rvec : ContDiff ℝ (⊤ : ℕ∞) Rvec := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (contDiff_const.sub contDiff_rFun).mul (contDiff_apply ℝ ℝ 0)
  · exact (contDiff_const.sub contDiff_rFun).mul (contDiff_apply ℝ ℝ 1)
  · exact contDiff_rFun.neg.mul (contDiff_apply ℝ ℝ 2)
  · exact contDiff_rFun.neg.mul (contDiff_apply ℝ ℝ 3)

private lemma contDiff_J1 : ContDiff ℝ (⊤ : ℕ∞) J1 := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (contDiff_apply ℝ ℝ 1).neg
  · exact contDiff_apply ℝ ℝ 0
  · exact contDiff_const
  · exact contDiff_const

private lemma contDiff_J2 : ContDiff ℝ (⊤ : ℕ∞) J2 := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact (contDiff_apply ℝ ℝ 3).neg
  · exact contDiff_apply ℝ ℝ 2

private lemma contDiff_Wvec : ContDiff ℝ (⊤ : ℕ∞) Wvec := by
  rw [contDiff_pi]
  intro i
  exact (((contDiff_pi.mp contDiff_Rvec i).add
    ((contDiff_aFun.comp contDiff_rFun).mul (contDiff_pi.mp contDiff_J1 i))).add
    ((contDiff_bFun.comp contDiff_rFun).mul (contDiff_pi.mp contDiff_J2 i)))

private lemma contDiff_dot4 {F G : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => dot4 (F p) (G p)) := by
  unfold dot4
  exact ContDiff.sum fun i _ => (contDiff_pi.mp hF i).mul (contDiff_pi.mp hG i)

private lemma contDiff_sFun : ContDiff ℝ (⊤ : ℕ∞) sFun := by
  unfold sFun denomSq
  refine ContDiff.sqrt ?_ (fun p => ne_of_gt (denomSq_pos p))
  exact (contDiff_dot4 contDiff_Wvec contDiff_Wvec).add
    ((contDiff_const.sub (contDiff_dot4 contDiff_id contDiff_id)).pow 2)

private lemma contDiff_n1 : ContDiff ℝ (⊤ : ℕ∞) n1 :=
  (contDiff_dot4 contDiff_Wvec contDiff_E1).div contDiff_sFun (fun p => ne_of_gt (sFun_pos p))

private lemma contDiff_n2 : ContDiff ℝ (⊤ : ℕ∞) n2 :=
  (contDiff_dot4 contDiff_Wvec contDiff_E2).div contDiff_sFun (fun p => ne_of_gt (sFun_pos p))

private lemma contDiff_n3 : ContDiff ℝ (⊤ : ℕ∞) n3 :=
  (contDiff_dot4 contDiff_Wvec contDiff_E3).div contDiff_sFun (fun p => ne_of_gt (sFun_pos p))

private lemma contDiff_X1 : ContDiff ℝ (⊤ : ℕ∞) X1 := by
  rw [contDiff_pi]
  intro i
  have h1n : ContDiff ℝ (⊤ : ℕ∞) (fun p => 1 + n1 p) := contDiff_const.add contDiff_n1
  have h1n_ne : ∀ p, 1 + n1 p ≠ 0 := fun p => ne_of_gt (one_add_n1_pos p)
  exact ((contDiff_n2.neg.mul (contDiff_pi.mp contDiff_E1 i)).add
    ((contDiff_const.sub ((contDiff_n2.pow 2).div h1n h1n_ne)).mul (contDiff_pi.mp contDiff_E2 i))).add
    (((contDiff_n2.mul contDiff_n3).neg.div h1n h1n_ne).mul (contDiff_pi.mp contDiff_E3 i))

private lemma contDiff_X2 : ContDiff ℝ (⊤ : ℕ∞) X2 := by
  rw [contDiff_pi]
  intro i
  have h1n : ContDiff ℝ (⊤ : ℕ∞) (fun p => 1 + n1 p) := contDiff_const.add contDiff_n1
  have h1n_ne : ∀ p, 1 + n1 p ≠ 0 := fun p => ne_of_gt (one_add_n1_pos p)
  exact ((contDiff_n3.neg.mul (contDiff_pi.mp contDiff_E1 i)).add
    (((contDiff_n2.mul contDiff_n3).neg.div h1n h1n_ne).mul (contDiff_pi.mp contDiff_E2 i))).add
    ((contDiff_const.sub ((contDiff_n3.pow 2).div h1n h1n_ne)).mul (contDiff_pi.mp contDiff_E3 i))

/-! ### Section 3: Tangential Differentiation and Frobenius Integrability -/

private lemma fderiv_eq_zero_of_eq_zero_on_sphere {g : (Fin 4 → ℝ) → ℝ} {p v : Fin 4 → ℝ}
    (hg : DifferentiableAt ℝ g p) (hp : dot4 p p = 1) (hvp : dot4 v p = 0)
    (hzero : ∀ q : Fin 4 → ℝ, dot4 q q = 1 → g q = 0) :
    fderiv ℝ g p v = 0 := by
  let c : ℝ := dot4 v v
  let φ : ℝ → ℝ := fun t => (Real.sqrt (1 + t ^ 2 * c))⁻¹
  let γ : ℝ → (Fin 4 → ℝ) := fun t i => φ t * (p i + t * v i)
  have hden_pos : ∀ t : ℝ, 0 < 1 + t ^ 2 * c := fun t => by
    have hc : 0 ≤ c := dot4_self_nonneg v
    nlinarith [sq_nonneg t]
  have hγ_sphere : ∀ t : ℝ, dot4 (γ t) (γ t) = 1 := by
    intro t
    have hsq : Real.sqrt (1 + t ^ 2 * c) ^ 2 = 1 + t ^ 2 * c :=
      Real.sq_sqrt (le_of_lt (hden_pos t))
    have hne : 1 + t ^ 2 * c ≠ 0 := ne_of_gt (hden_pos t)
    have hdot : dot4 (fun i => p i + t * v i) (fun i => p i + t * v i) = 1 + t ^ 2 * c := by
      rw [dot4_eq] at hp hvp ⊢
      change _ = 1 + t ^ 2 * dot4 v v
      rw [dot4_eq]
      linear_combination hp + 2 * t * hvp
    have hpull : dot4 (γ t) (γ t) = φ t ^ 2 * dot4 (fun i => p i + t * v i) (fun i => p i + t * v i) := by
      simp only [dot4_eq, γ]; ring
    rw [hpull, hdot]
    unfold φ
    rw [inv_pow, hsq, inv_mul_cancel₀ hne]
  have hφ_deriv : HasDerivAt φ 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * c) 0 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
        (((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const c)
      rwa [id_eq, show (0 : ℝ) + ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * 1 * c = 0 by norm_num] at h
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2 * c)) 0 0 := by
      have h := h1.sqrt (by norm_num : (1 : ℝ) + 0 ^ 2 * c ≠ 0)
      rwa [show (0 : ℝ) / (2 * Real.sqrt (1 + 0 ^ 2 * c)) = 0 by simp] at h
    have h3 := h2.fun_inv (by norm_num : Real.sqrt ((1 : ℝ) + 0 ^ 2 * c) ≠ 0)
    rwa [show -(0 : ℝ) / Real.sqrt (1 + 0 ^ 2 * c) ^ 2 = 0 by simp] at h3
  have hγ_deriv : HasDerivAt γ v 0 := by
    have hlin : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      have h := (hasDerivAt_const (0 : ℝ) p).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      rwa [zero_add, one_smul] at h
    have hsmul := hφ_deriv.fun_smul hlin
    have hφ0 : φ 0 = 1 := by simp [φ]
    have hγ_eq : γ = fun t => φ t • (p + t • v) := rfl
    rw [hγ_eq]
    rwa [zero_smul, add_zero, hφ0, one_smul] at hsmul
  have hγ0 : γ 0 = p := by
    ext i
    simp [γ, φ]
  have hcomp : HasDerivAt (g ∘ γ) (fderiv ℝ g p v) 0 := by
    have hg' : HasFDerivAt g (fderiv ℝ g p) (γ 0) := hγ0.symm ▸ hg.hasFDerivAt
    exact hg'.comp_hasDerivAt 0 hγ_deriv
  have hconst : g ∘ γ = fun _ => (0 : ℝ) := funext fun t => hzero (γ t) (hγ_sphere t)
  rw [hconst] at hcomp
  exact hcomp.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

private lemma fderiv_dot4 {F G : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {p : Fin 4 → ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) (v : Fin 4 → ℝ) :
    fderiv ℝ (fun q => dot4 (F q) (G q)) p v =
      dot4 (fderiv ℝ F p v) (G p) + dot4 (F p) (fderiv ℝ G p v) := by
  have hF_coord : ∀ i : Fin 4, HasFDerivAt (fun q => F q i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp (fderiv ℝ F p)) p :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp p hF.hasFDerivAt
  have hG_coord : ∀ i : Fin 4, HasFDerivAt (fun q => G q i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp (fderiv ℝ G p)) p :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp p hG.hasFDerivAt
  have hterm : ∀ i : Fin 4,
      HasFDerivAt (fun q => F q i * G q i)
        (F p i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp (fderiv ℝ G p)) +
         G p i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp (fderiv ℝ F p))) p :=
    fun i => (hF_coord i).mul (hG_coord i)
  have hsum : HasFDerivAt (fun q => dot4 (F q) (G q))
      (∑ i : Fin 4, (F p i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp (fderiv ℝ G p)) +
        G p i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp (fderiv ℝ F p)))) p := by
    exact HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dot4, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma deriv_expNegInvGlue_zero : deriv expNegInvGlue 0 = 0 := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 0
  simpa using h.deriv

private lemma deriv_aFun_eq_zero_of_le {r : ℝ} (hr : r ≤ 1 / 2) : deriv aFun r = 0 := by
  by_cases hlt : r < 1 / 2
  · have hev : aFun =ᶠ[nhds r] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact expNegInvGlue.zero_of_nonpos (by linarith [Set.mem_Iio.mp ht])
    rw [hev.deriv_eq, deriv_const]
  · have heq : r = 1 / 2 := by linarith
    subst heq
    let f : ℝ → ℝ := fun t => t - 1 / 2
    have h1 : HasDerivAt f 1 (1 / 2) := by
      simpa [f] using (hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)
    have h2 : HasDerivAt expNegInvGlue 0 (f (1 / 2)) := by
      simpa [f] using ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).differentiable (by decide) 0).hasDerivAt.congr_deriv
        deriv_expNegInvGlue_zero
    have h3 : HasDerivAt (expNegInvGlue ∘ f) (0 * 1) (1 / 2) :=
      HasDerivAt.comp (1 / 2) h2 h1
    have h4 : deriv (expNegInvGlue ∘ f) (1 / 2) = 0 := by
      simpa using h3.deriv
    exact h4

private lemma deriv_bFun_eq_zero_of_ge {r : ℝ} (hr : 1 / 2 ≤ r) : deriv bFun r = 0 := by
  by_cases hgt : 1 / 2 < r
  · have hev : bFun =ᶠ[nhds r] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact expNegInvGlue.zero_of_nonpos (by linarith [Set.mem_Ioi.mp ht])
    rw [hev.deriv_eq, deriv_const]
  · have heq : r = 1 / 2 := by linarith
    subst heq
    have h1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) - t) (-1) (1 / 2) := by
      have hsub : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) - t) (0 - 1) (1 / 2) :=
        (hasDerivAt_const (1 / 2 : ℝ) (1 / 2 : ℝ)).sub (hasDerivAt_id (1 / 2 : ℝ))
      simpa using hsub
    have h2 : HasDerivAt expNegInvGlue 0 ((1 / 2 : ℝ) - 1 / 2) := by
      simpa using ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).differentiable (by decide) 0).hasDerivAt.congr_deriv
        deriv_expNegInvGlue_zero
    have h3 : HasDerivAt (fun t : ℝ => expNegInvGlue ((1 / 2 : ℝ) - t)) (0 * -1) (1 / 2) :=
      HasDerivAt.comp (1 / 2) h2 h1
    change deriv (fun t : ℝ => expNegInvGlue ((1 / 2 : ℝ) - t)) (1 / 2) = 0
    simpa using h3.deriv

private lemma fderiv_Wvec_apply (p v : Fin 4 → ℝ) :
    let dr := 2 * (p 0 * v 0 + p 1 * v 1)
    fderiv ℝ Wvec p v = fun i =>
      (![(1 - rFun p) * v 0 - dr * p 0,
         (1 - rFun p) * v 1 - dr * p 1,
         -rFun p * v 2 - dr * p 2,
         -rFun p * v 3 - dr * p 3] : Fin 4 → ℝ) i +
      (deriv aFun (rFun p) * dr * J1 p i + aFun (rFun p) * J1 v i) +
      (deriv bFun (rFun p) * dr * J2 p i + bFun (rFun p) * J2 v i) := by
  intro dr
  have hproj : ∀ k : Fin 4, HasFDerivAt (fun q : Fin 4 → ℝ => q k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k) p :=
    fun k => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).hasFDerivAt
  have hr : HasFDerivAt rFun
      ((2 * p 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 +
       (2 * p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) p := by
    have h0 := (hproj 0).pow 2
    have h1 := (hproj 1).pow 2
    have h01 := h0.fun_add h1
    have heq :
        ((2 : ℕ) • (p 0) ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 +
        ((2 : ℕ) • (p 1) ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 =
        (2 * p 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 +
        (2 * p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 := by
      ext w
      simp [smul_eq_mul]
    exact heq ▸ h01
  have ha_diff : HasDerivAt aFun (deriv aFun (rFun p)) (rFun p) :=
    (contDiff_aFun.differentiable (by decide) (rFun p)).hasDerivAt
  have hb_diff : HasDerivAt bFun (deriv bFun (rFun p)) (rFun p) :=
    (contDiff_bFun.differentiable (by decide) (rFun p)).hasDerivAt
  have ha_comp := ha_diff.comp_hasFDerivAt p hr
  have hb_comp := hb_diff.comp_hasFDerivAt p hr
  have hR_coord : ∀ i : Fin 4,
      fderiv ℝ (fun q => Rvec q i) p v =
        (![(1 - rFun p) * v 0 - dr * p 0,
           (1 - rFun p) * v 1 - dr * p 1,
           -rFun p * v 2 - dr * p 2,
           -rFun p * v 3 - dr * p 3] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i
    · have h := ((hasFDerivAt_const (1 : ℝ) p).sub hr).mul (hproj 0)
      change fderiv ℝ (((fun _ => (1 : ℝ)) - rFun) * fun q => q 0) p v = (1 - rFun p) * v 0 - dr * p 0
      rw [h.fderiv]
      simp [dr]; ring
    · have h := ((hasFDerivAt_const (1 : ℝ) p).sub hr).mul (hproj 1)
      change fderiv ℝ (((fun _ => (1 : ℝ)) - rFun) * fun q => q 1) p v = (1 - rFun p) * v 1 - dr * p 1
      rw [h.fderiv]
      simp [dr]; ring
    · have h := hr.neg.mul (hproj 2)
      change fderiv ℝ ((-rFun) * fun q => q 2) p v = -rFun p * v 2 - dr * p 2
      rw [h.fderiv]
      simp [dr]; ring
    · have h := hr.neg.mul (hproj 3)
      change fderiv ℝ ((-rFun) * fun q => q 3) p v = -rFun p * v 3 - dr * p 3
      rw [h.fderiv]
      simp [dr]; ring
  have hJ1_coord : ∀ i : Fin 4, fderiv ℝ (fun q => J1 q i) p v = J1 v i := by
    intro i
    fin_cases i
    · change fderiv ℝ (-(fun q : Fin 4 → ℝ => q 1)) p v = -v 1
      rw [(hproj 1).neg.fderiv]; simp
    · change fderiv ℝ (fun q : Fin 4 → ℝ => q 0) p v = v 0
      rw [(hproj 0).fderiv]; simp
    · change fderiv ℝ (fun _ : Fin 4 → ℝ => (0 : ℝ)) p v = 0
      rw [(hasFDerivAt_const (0 : ℝ) p).fderiv]; simp
    · change fderiv ℝ (fun _ : Fin 4 → ℝ => (0 : ℝ)) p v = 0
      rw [(hasFDerivAt_const (0 : ℝ) p).fderiv]; simp
  have hJ2_coord : ∀ i : Fin 4, fderiv ℝ (fun q => J2 q i) p v = J2 v i := by
    intro i
    fin_cases i
    · change fderiv ℝ (fun _ : Fin 4 → ℝ => (0 : ℝ)) p v = 0
      rw [(hasFDerivAt_const (0 : ℝ) p).fderiv]; simp
    · change fderiv ℝ (fun _ : Fin 4 → ℝ => (0 : ℝ)) p v = 0
      rw [(hasFDerivAt_const (0 : ℝ) p).fderiv]; simp
    · change fderiv ℝ (-(fun q : Fin 4 → ℝ => q 3)) p v = -v 3
      rw [(hproj 3).neg.fderiv]; simp
    · change fderiv ℝ (fun q : Fin 4 → ℝ => q 2) p v = v 2
      rw [(hproj 2).fderiv]; simp
  have hW_diff : DifferentiableAt ℝ Wvec p := contDiff_Wvec.differentiable (by decide) p
  ext i
  have hcoord : fderiv ℝ Wvec p v i = fderiv ℝ (fun q => Wvec q i) p v := by
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp p
      hW_diff.hasFDerivAt
    change (fderiv ℝ Wvec p v) i =
      fderiv ℝ (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) ∘ Wvec) p v
    rw [h.fderiv]
    rfl
  rw [hcoord]
  have hR_d : DifferentiableAt ℝ (fun q => Rvec q i) p :=
    (contDiff_pi.mp contDiff_Rvec i).differentiable (by decide) p
  have hJ1_d : DifferentiableAt ℝ (fun q => J1 q i) p :=
    (contDiff_pi.mp contDiff_J1 i).differentiable (by decide) p
  have hJ2_d : DifferentiableAt ℝ (fun q => J2 q i) p :=
    (contDiff_pi.mp contDiff_J2 i).differentiable (by decide) p
  have h1 := ha_comp.mul hJ1_d.hasFDerivAt
  have h2 := hb_comp.mul hJ2_d.hasFDerivAt
  have htot := (hR_d.hasFDerivAt.add h1).add h2
  have hW_eq : (fun q => Wvec q i) =
      ((fun q => Rvec q i) + aFun ∘ rFun * fun q => J1 q i) + bFun ∘ rFun * fun q => J2 q i := rfl
  rw [hW_eq, htot.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Function.comp_apply, ContinuousLinearMap.proj_apply,
    hR_coord i, hJ1_coord i, hJ2_coord i, dr]
  ring

private lemma det2_eq_zero_of_ortho {x y u0 u1 v0 v1 : ℝ}
    (hxy : x ^ 2 + y ^ 2 ≠ 0)
    (hu : u0 * x + u1 * y = 0) (hv : v0 * x + v1 * y = 0) :
    u1 * v0 - u0 * v1 = 0 := by
  have hprod : (x ^ 2 + y ^ 2) * (u1 * v0 - u0 * v1) = 0 := by
    linear_combination (v0 * y - v1 * x) * hu + (u1 * x - u0 * y) * hv
  exact (mul_eq_zero.mp hprod).resolve_left hxy

private lemma frobenius_Wvec {p u v : Fin 4 → ℝ} (hp : dot4 p p = 1)
    (hup : dot4 u p = 0) (hvp : dot4 v p = 0)
    (huW : dot4 u (Wvec p) = 0) (hvW : dot4 v (Wvec p) = 0) :
    dot4 u (fderiv ℝ Wvec p v) - dot4 v (fderiv ℝ Wvec p u) = 0 := by
  rw [fderiv_Wvec_apply p v, fderiv_Wvec_apply p u]
  rw [dot4_eq] at hp hup hvp huW hvW
  have hmain :
      dot4 u (fun i =>
        (![(1 - rFun p) * v 0 - 2 * (p 0 * v 0 + p 1 * v 1) * p 0,
           (1 - rFun p) * v 1 - 2 * (p 0 * v 0 + p 1 * v 1) * p 1,
           -rFun p * v 2 - 2 * (p 0 * v 0 + p 1 * v 1) * p 2,
           -rFun p * v 3 - 2 * (p 0 * v 0 + p 1 * v 1) * p 3] : Fin 4 → ℝ) i +
        (deriv aFun (rFun p) * (2 * (p 0 * v 0 + p 1 * v 1)) * J1 p i + aFun (rFun p) * J1 v i) +
        (deriv bFun (rFun p) * (2 * (p 0 * v 0 + p 1 * v 1)) * J2 p i + bFun (rFun p) * J2 v i)) -
      dot4 v (fun i =>
        (![(1 - rFun p) * u 0 - 2 * (p 0 * u 0 + p 1 * u 1) * p 0,
           (1 - rFun p) * u 1 - 2 * (p 0 * u 0 + p 1 * u 1) * p 1,
           -rFun p * u 2 - 2 * (p 0 * u 0 + p 1 * u 1) * p 2,
           -rFun p * u 3 - 2 * (p 0 * u 0 + p 1 * u 1) * p 3] : Fin 4 → ℝ) i +
        (deriv aFun (rFun p) * (2 * (p 0 * u 0 + p 1 * u 1)) * J1 p i + aFun (rFun p) * J1 u i) +
        (deriv bFun (rFun p) * (2 * (p 0 * u 0 + p 1 * u 1)) * J2 p i + bFun (rFun p) * J2 u i)) =
      2 * deriv aFun (rFun p) *
        ((p 0 * v 0 + p 1 * v 1) * (-u 0 * p 1 + u 1 * p 0) -
         (p 0 * u 0 + p 1 * u 1) * (-v 0 * p 1 + v 1 * p 0)) +
      2 * aFun (rFun p) * (u 1 * v 0 - u 0 * v 1) +
      2 * deriv bFun (rFun p) *
        ((p 0 * v 0 + p 1 * v 1) * (-u 2 * p 3 + u 3 * p 2) -
         (p 0 * u 0 + p 1 * u 1) * (-v 2 * p 3 + v 3 * p 2)) +
      2 * bFun (rFun p) * (u 3 * v 2 - u 2 * v 3) := by
    simp only [dot4_eq, J1, J2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -2 * (p 0 * v 0 + p 1 * v 1) * hup + 2 * (p 0 * u 0 + p 1 * u 1) * hvp
  rw [hmain]
  simp only [Wvec, Rvec, J1, J2, rFun, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at huW hvW
  rcases lt_trichotomy (rFun p) (1 / 2) with hlt | heq | hgt
  · have ha0 : aFun (rFun p) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    have hda0 : deriv aFun (rFun p) = 0 := deriv_aFun_eq_zero_of_le (le_of_lt hlt)
    rw [ha0, hda0]
    have ha0' : aFun (p 0 ^ 2 + p 1 ^ 2) = 0 := ha0
    rw [ha0'] at huW hvW
    set B : ℝ := bFun (rFun p)
    have hBeq : bFun (p 0 ^ 2 + p 1 ^ 2) = B := rfl
    rw [hBeq] at huW hvW
    have hRu : p 0 * u 0 + p 1 * u 1 = -B * (-u 2 * p 3 + u 3 * p 2) := by
      linear_combination huW + (p 0 ^ 2 + p 1 ^ 2) * hup
    have hRv : p 0 * v 0 + p 1 * v 1 = -B * (-v 2 * p 3 + v 3 * p 2) := by
      linear_combination hvW + (p 0 ^ 2 + p 1 ^ 2) * hvp
    have h23 : u 3 * v 2 - u 2 * v 3 = 0 := by
      have hpos : 0 < p 2 ^ 2 + p 3 ^ 2 := by
        unfold rFun at hlt
        nlinarith
      have hdet_ne : (p 2 + B * p 3) ^ 2 + (p 3 - B * p 2) ^ 2 ≠ 0 := by
        have : (p 2 + B * p 3) ^ 2 + (p 3 - B * p 2) ^ 2 = (1 + B ^ 2) * (p 2 ^ 2 + p 3 ^ 2) := by ring
        rw [this]
        exact ne_of_gt (mul_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg B)) hpos)
      have hu23 : u 2 * (p 2 + B * p 3) + u 3 * (p 3 - B * p 2) = 0 := by
        linear_combination hup - hRu
      have hv23 : v 2 * (p 2 + B * p 3) + v 3 * (p 3 - B * p 2) = 0 := by
        linear_combination hvp - hRv
      exact det2_eq_zero_of_ortho hdet_ne hu23 hv23
    rw [hRu, hRv, h23]
    ring
  · have ha0 : aFun (rFun p) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    have hb0 : bFun (rFun p) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    have hda0 : deriv aFun (rFun p) = 0 := deriv_aFun_eq_zero_of_le (le_of_eq heq)
    have hdb0 : deriv bFun (rFun p) = 0 := deriv_bFun_eq_zero_of_ge (le_of_eq heq.symm)
    rw [ha0, hb0, hda0, hdb0]
    ring
  · have hb0 : bFun (rFun p) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    have hdb0 : deriv bFun (rFun p) = 0 := deriv_bFun_eq_zero_of_ge (le_of_lt hgt)
    rw [hb0, hdb0]
    have hb0' : bFun (p 0 ^ 2 + p 1 ^ 2) = 0 := hb0
    rw [hb0'] at huW hvW
    set A : ℝ := aFun (rFun p)
    have hAeq : aFun (p 0 ^ 2 + p 1 ^ 2) = A := rfl
    rw [hAeq] at huW hvW
    have hRu : p 0 * u 0 + p 1 * u 1 = -A * (-u 0 * p 1 + u 1 * p 0) := by
      linear_combination huW + (p 0 ^ 2 + p 1 ^ 2) * hup
    have hRv : p 0 * v 0 + p 1 * v 1 = -A * (-v 0 * p 1 + v 1 * p 0) := by
      linear_combination hvW + (p 0 ^ 2 + p 1 ^ 2) * hvp
    have h01 : u 1 * v 0 - u 0 * v 1 = 0 := by
      have hpos : 0 < p 0 ^ 2 + p 1 ^ 2 := by
        unfold rFun at hgt
        linarith
      have hdet_ne : (p 0 - A * p 1) ^ 2 + (p 1 + A * p 0) ^ 2 ≠ 0 := by
        have : (p 0 - A * p 1) ^ 2 + (p 1 + A * p 0) ^ 2 = (1 + A ^ 2) * (p 0 ^ 2 + p 1 ^ 2) := by ring
        rw [this]
        exact ne_of_gt (mul_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg A)) hpos)
      have hu01 : u 0 * (p 0 - A * p 1) + u 1 * (p 1 + A * p 0) = 0 := by
        linear_combination hRu
      have hv01 : v 0 * (p 0 - A * p 1) + v 1 * (p 1 + A * p 0) = 0 := by
        linear_combination hRv
      exact det2_eq_zero_of_ortho hdet_ne hu01 hv01
    rw [hRu, hRv, h01]
    ring

private lemma hasInvolutiveFrame_three_two : HasInvolutiveFrame 3 2 := by
  refine ⟨![X1, X2], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact contDiff_X1
    · exact contDiff_X2
  · intro i p hp
    fin_cases i
    · exact X1_dot_p p
    · exact X2_dot_p p
  · intro p hp
    rw [← dot4_self_eq_sum_sq] at hp
    obtain ⟨h11, h22, h12⟩ := X1_X2_orthonormal_on_sphere hp
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hg0 : g 0 = 0 := by
      have h := congr_arg (fun v => dot4 v (X1 p)) hg
      simp only [dot4_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [dot4_eq] at h11 h12
      linear_combination h - g 0 * h11 - g 1 * h12
    have hg1 : g 1 = 0 := by
      have h := congr_arg (fun v => dot4 v (X2 p)) hg
      simp only [dot4_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [dot4_eq] at h22 h12
      linear_combination h - g 0 * h12 - g 1 * h22
    intro i
    fin_cases i <;> assumption
  · intro i j p hp
    rw [← dot4_self_eq_sum_sq] at hp
    have hX1d : DifferentiableAt ℝ X1 p := contDiff_X1.differentiable (by decide) p
    have hX2d : DifferentiableAt ℝ X2 p := contDiff_X2.differentiable (by decide) p
    have hWd : DifferentiableAt ℝ Wvec p := contDiff_Wvec.differentiable (by decide) p
    have hidd : DifferentiableAt ℝ (id : (Fin 4 → ℝ) → (Fin 4 → ℝ)) p := differentiableAt_id
    have hbr_mem :
        (fderiv ℝ X2 p (X1 p) - fderiv ℝ X1 p (X2 p)) ∈
          Submodule.span ℝ (Set.range (![X1 p, X2 p] : Fin 2 → Fin 4 → ℝ)) := by
      refine mem_span_X1_X2_of_ortho hp ?_ ?_
      · have h1 := fderiv_eq_zero_of_eq_zero_on_sphere
            ((contDiff_dot4 contDiff_X2 contDiff_id).differentiable (by decide) p)
            hp (X1_dot_p p) (fun q _ => X2_dot_p q)
        have h2 := fderiv_eq_zero_of_eq_zero_on_sphere
            ((contDiff_dot4 contDiff_X1 contDiff_id).differentiable (by decide) p)
            hp (X2_dot_p p) (fun q _ => X1_dot_p q)
        rw [fderiv_dot4 hX2d hidd (X1 p), fderiv_id, ContinuousLinearMap.id_apply] at h1
        rw [fderiv_dot4 hX1d hidd (X2 p), fderiv_id, ContinuousLinearMap.id_apply] at h2
        have hcomm := dot4_comm (X2 p) (X1 p)
        simp only [dot4_eq, Pi.sub_apply, id_eq] at h1 h2 hcomm ⊢
        linear_combination h1 - h2 - hcomm
      · have h1 := fderiv_eq_zero_of_eq_zero_on_sphere
            ((contDiff_dot4 contDiff_X2 contDiff_Wvec).differentiable (by decide) p)
            hp (X1_dot_p p) (fun q hq => X2_dot_Wvec_on_sphere hq)
        have h2 := fderiv_eq_zero_of_eq_zero_on_sphere
            ((contDiff_dot4 contDiff_X1 contDiff_Wvec).differentiable (by decide) p)
            hp (X2_dot_p p) (fun q hq => X1_dot_Wvec_on_sphere hq)
        rw [fderiv_dot4 hX2d hWd (X1 p)] at h1
        rw [fderiv_dot4 hX1d hWd (X2 p)] at h2
        have hfrob := frobenius_Wvec hp (X1_dot_p p) (X2_dot_p p)
          (X1_dot_Wvec_on_sphere hp) (X2_dot_Wvec_on_sphere hp)
        simp only [dot4_eq, Pi.sub_apply] at h1 h2 hfrob ⊢
        linear_combination h1 - h2 + hfrob
    have hrange : (Set.range fun l : Fin 2 => (![X1, X2] : Fin 2 → (Fin 4 → ℝ) → (Fin 4 → ℝ)) l p) =
        Set.range (![X1 p, X2 p] : Fin 2 → Fin 4 → ℝ) := by
      congr 1; ext l; fin_cases l <;> rfl
    rw [hrange]
    fin_cases i <;> fin_cases j
    · simp only [sub_self, Submodule.zero_mem]
    · exact hbr_mem
    · change (fderiv ℝ X1 p (X2 p) - fderiv ℝ X2 p (X1 p)) ∈ _
      rw [← neg_sub]
      exact Submodule.neg_mem _ hbr_mem
    · simp only [sub_self, Submodule.zero_mem]

end Helpers

end OMA.S_mo_154934

theorem OMA.solution : type_of% @OMA.S_mo_154934.main := by
  refine ⟨⟨by decide, OMA.S_mo_154934.hasInvolutiveFrame_three_two⟩, ?_⟩
  intro k hk
  exact Nat.le_of_lt_succ hk.1
