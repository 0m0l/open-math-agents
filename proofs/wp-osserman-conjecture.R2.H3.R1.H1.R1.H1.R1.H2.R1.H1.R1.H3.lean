import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Recover a curvature tensor from the quadratic matrix on the unit sphere.
The definitions and normalization argument are adapted from the imported reduction.
-- Credit: @bigdegenenergy
-/

namespace OssermanPolar

private abbrev V := Fin 16 → ℝ
private abbrev M := Matrix (Fin 16) (Fin 16) ℝ
private abbrev Tensor := Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ

private def q (u : V) : ℝ := ∑ i, u i * u i

private noncomputable def jac (R : Tensor) (u : V) : M :=
  Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l

private def Curv (R : Tensor) : Prop :=
  (∀ i j k l, R i j k l = -R j i k l) ∧
  (∀ i j k l, R i j k l = -R i j l k) ∧
  (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)

private noncomputable def quad (B : Tensor) (u : V) : M :=
  Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k

private theorem q_scale (a : ℝ) (u : V) : q (a • u) = a * a * q u := by
  simp only [q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem q_pos {u : V} (hu : u ≠ 0) : 0 < q u := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  exact lt_of_lt_of_le (mul_self_pos.2 hi)
    (Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i))

/-- A nonzero vector can be rescaled onto the unit sphere. -/
theorem exists_unit_scale {u : V} (h : u ≠ 0) : ∃ a : ℝ, a ≠ 0 ∧ q (a • u) = 1 := by
  let a := (Real.sqrt (q u))⁻¹
  have hq := q_pos h
  refine ⟨a, inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 hq)), ?_⟩
  rw [q_scale]
  dsimp [a]
  field_simp
  rw [Real.sq_sqrt hq.le]


private def C (B : Tensor) : Tensor := fun i l j k => B i l j k + B i l k j

private noncomputable def D (B : Tensor) (x y : V) : M :=
  Matrix.of fun l i => ∑ j, ∑ k, x j * y k * C B i l j k

private lemma quad_scale (B : Tensor) (u : V) (a : ℝ) :
    quad B (a • u) = (a*a) • quad B u := by
  ext l i
  simp only [quad, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma polarization (B : Tensor) (x y : V) :
    quad B (x + y) = quad B x + quad B y + D B x y := by
  ext l i
  simp only [quad, D, C, Matrix.add_apply, Matrix.of_apply, Pi.add_apply, mul_add,
    add_mul, Finset.sum_add_distrib]
  rw [show (∑ j, ∑ k, x j * y k * B i l k j) = ∑ j, ∑ k, y j * x k * B i l j k by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring]
  ring

private lemma D_add (B : Tensor) (x y z : V) :
    D B (x + y) z = D B x z + D B y z := by
  ext l i
  simp [D, add_mul, Finset.sum_add_distrib]

private noncomputable def e (i : Fin 16) : V := Pi.single i 1

private lemma D_basis (B : Tensor) (i l j k : Fin 16) :
    D B (e j) (e k) l i = C B i l j k := by
  simp [D, e, Pi.single_apply, ite_mul, mul_ite]

private theorem global_hyp (B : Tensor)
    (hs : ∀ u, q u = 1 → (quad B u).transpose = quad B u)
    (ht : ∀ u, q u = 1 → (quad B u).mulVec u = 0) (x : V) :
    (quad B x).transpose = quad B x ∧ (quad B x).mulVec x = 0 := by
  by_cases h : x = 0
  · subst x
    constructor
    · ext; simp [quad]
    · simp
  obtain ⟨a, ha, hu⟩ := exists_unit_scale h
  have he := hs _ hu
  have hz := ht _ hu
  rw [quad_scale, Matrix.transpose_smul] at he
  rw [quad_scale, Matrix.smul_mulVec, Matrix.mulVec_smul] at hz
  exact ⟨smul_right_injective _ (mul_ne_zero ha ha) he,
    (smul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (mul_ne_zero ha ha))).resolve_left ha⟩

private theorem mixed (B : Tensor) (ht : ∀ u, (quad B u).mulVec u = 0)
    (x y z : V) (l : Fin 16) :
    (D B y z).mulVec x l + (D B x z).mulVec y l + (D B x y).mulVec z l = 0 := by
  have h (u : V) : (quad B u).mulVec u l = 0 := congrFun (ht u) l
  have h1 := h (x+y+z)
  have h2 := h (x+y)
  have h3 := h (x+z)
  have h4 := h (y+z)
  simp only [polarization, D_add, Matrix.add_mulVec, Matrix.mulVec_add, Pi.add_apply] at h1 h2 h3 h4
  linear_combination h1 - h2 - h3 - h4 + h x + h y + h z

/-- Polarize the symmetric matrix identity and the cubic identity, then take
the alternating part in i,j. The cyclic relation fixes the factor of 1/3. -/
theorem reconstruct (B : Tensor)
    (hs : ∀ u, q u = 1 → (quad B u).transpose = quad B u)
    (ht : ∀ u, q u = 1 → (quad B u).mulVec u = 0) :
    ∃ S, Curv S ∧ ∀ u, jac S u = quad B u := by
  have sym (x : V) (i l : Fin 16) : quad B x l i = quad B x i l :=
    congrArg (fun m : M => m i l) (global_hyp B hs ht x).1
  have first (i l j k : Fin 16) : C B i l j k = C B l i j k := by
    have h := sym (e j + e k) i l
    rw [polarization] at h
    simp only [Matrix.add_apply, D_basis] at h
    linear_combination h - sym (e j) i l - sym (e k) i l
  have last (i l j k : Fin 16) : C B i l j k = C B i l k j := add_comm _ _
  have cyclic (i j k l : Fin 16) :
      C B i l j k + C B j l i k + C B k l i j = 0 := by
    have h := mixed B (fun u => (global_hyp B hs ht u).2) (e i) (e j) (e k) l
    have ev (A : M) (r : Fin 16) : A.mulVec (e r) l = A l r := by
      rw [e, Matrix.mulVec_single_one]
      rfl
    simpa only [ev, D_basis] using h
  let S : Tensor := fun i j k l => (C B i l j k - C B j l i k) / 3
  refine ⟨S, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j k l
    dsimp [S]
    ring
  · intro i j k l
    have a := cyclic j k l i
    have b := cyclic i k l j
    rw [first j i, first k i, first l i] at a
    rw [first k j, first l j] at b
    dsimp [S]
    linarith only [a, b]
  · intro i j k l
    dsimp [S]
    rw [last i l k j, last j l k i, last k l j i]
    ring
  · intro u
    ext l i
    simp only [jac, quad, Matrix.of_apply]
    have symm_part (j k : Fin 16) :
        S i j k l + S i k j l = B i l j k + B i l k j := by
      change S i j k l + S i k j l = C B i l j k
      dsimp [S]
      rw [last i l k j]
      linarith only [cyclic i j k l]
    let w (j k : Fin 16) := u j * u k * S i j k l - u j * u k * B i l j k
    have hz : (∑ j, ∑ k, w j k) = -(∑ j, ∑ k, w j k) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpart := symm_part j k
      dsimp [w, S]
      dsimp [S] at hpart
      linear_combination (u j * u k) * hpart
    simp only [w, Finset.sum_sub_distrib] at hz
    linarith only [hz]

end OssermanPolar

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 :=
  OssermanPolar.reconstruct
