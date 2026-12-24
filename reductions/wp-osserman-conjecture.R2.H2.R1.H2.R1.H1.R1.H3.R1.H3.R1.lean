import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-
Rank-three splitting of an algebraic curvature tensor S on R^8 whose Jacobi operators J(u) are
projections of rank 3 on the unit sphere. Write E(u) for the image of J(u).

Proved here: if u + E(u) is a closed block, that is E(v) + v = E(u) + u for every unit v in E(u),
then S splits. With an orthonormal frame v1, v2, v3 of E(u) and b orthogonal to the block, the
columns J(u,b) v1, J(u,b) v2, J(u,b) v3 are orthogonal and span E(b). One global sign relates
J(v1,b) v2 to J(u,b) v3, and it is kept by cyclic shifts of the frame. Three linear fields given by
quaternion multiplication on the block and by the columns outside it are orthonormal and span E(x)
at every unit vector x.

Remaining hypotheses:
* H1: there is one matching pair: a unit vector u and a unit vector v in E(u) with
  E(v) + v = E(u) + u.
* H2: one matching pair closes the block at u in every direction of E(u).
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

open scoped BigOperators

/-- Some unit vector u and some unit vector v in the image of the Jacobi operator at u span with
their images the same 4-dimensional space. -/
def H1 : Prop :=
  ∀ S : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) *
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).trace = 3) →
    ∃ u v : Fin 8 → ℝ, ∑ i, u i * u i = 1 ∧ ∑ i, v i * v i = 1 ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).mulVec v = v ∧
      (Matrix.of fun l i => ∑ j, ∑ k, v j * v k * S i j k l) + Matrix.vecMulVec v v =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) + Matrix.vecMulVec u u

/-- If one unit vector v in the image of the Jacobi operator at u gives the same 4-dimensional space
as u, then every unit vector w in that image does. -/
def H2 : Prop :=
  ∀ S : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) *
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).trace = 3) →
    ∀ u v w : Fin 8 → ℝ, ∑ i, u i * u i = 1 → ∑ i, v i * v i = 1 → ∑ i, w i * w i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).mulVec v = v →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).mulVec w = w →
      (Matrix.of fun l i => ∑ j, ∑ k, v j * v k * S i j k l) + Matrix.vecMulVec v v =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) + Matrix.vecMulVec u u →
      (Matrix.of fun l i => ∑ j, ∑ k, w j * w k * S i j k l) + Matrix.vecMulVec w w =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) + Matrix.vecMulVec u u

open Matrix

variable {n : ℕ}

lemma sq_mv (p x : Fin n → ℝ) : (vecMulVec p p) *ᵥ x = (p ⬝ᵥ x) • p := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma sq_t (p : Fin n → ℝ) : ((vecMulVec p p))ᵀ = (vecMulVec p p) := by
  ext i j; simp [vecMulVec_apply, mul_comm]

lemma sq_tr (p : Fin n → ℝ) : ((vecMulVec p p)).trace = p ⬝ᵥ p := by
  simp [Matrix.trace, vecMulVec_apply, dotProduct]

lemma sq_smul (c : ℝ) (p : Fin n → ℝ) : (vecMulVec (c • p) (c • p)) = (c * c) • (vecMulVec p p) := by
  ext i j; simp [vecMulVec_apply]; ring

lemma mul_sq (Q : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    Q * (vecMulVec p p) = vecMulVec (Q *ᵥ p) p := by
  rw [mul_vecMulVec]

lemma mv_symm {Q : Matrix (Fin n) (Fin n) ℝ} (h : Qᵀ = Q) (x y : Fin n → ℝ) :
    (Q *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Q *ᵥ y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h]

lemma sq_mul {Q : Matrix (Fin n) (Fin n) ℝ} (h : Qᵀ = Q) (p : Fin n → ℝ) :
    (vecMulVec p p) * Q = vecMulVec p (Q *ᵥ p) := by
  rw [vecMulVec_mul, ← mulVec_transpose, h]

lemma vz (p : Fin n → ℝ) : vecMulVec p (0 : Fin n → ℝ) = 0 := by ext; simp [vecMulVec_apply]
lemma zv (p : Fin n → ℝ) : vecMulVec (0 : Fin n → ℝ) p = 0 := by ext; simp [vecMulVec_apply]

lemma sq_idem {p : Fin n → ℝ} (hp : p ⬝ᵥ p = 1) : (vecMulVec p p) * (vecMulVec p p) = (vecMulVec p p) := by
  rw [mul_sq, sq_mv, hp, one_smul]

lemma dz {x : Fin n → ℝ} (h : x ⬝ᵥ x = 0) : x = 0 := dotProduct_self_eq_zero.1 h

lemma mat_ext {A B : Matrix (Fin n) (Fin n) ℝ} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa using this

lemma sym_sq_zero {C : Matrix (Fin n) (Fin n) ℝ} (h : Cᵀ = C) {x : Fin n → ℝ}
    (h2 : C *ᵥ (C *ᵥ x) = 0) : C *ᵥ x = 0 := by
  apply dz
  rw [mv_symm h, h2, dotProduct_zero]

lemma pr_add {Q : Matrix (Fin n) (Fin n) ℝ} (h : (Qᵀ = Q ∧ Q * Q = Q)) {p : Fin n → ℝ} (hp : p ⬝ᵥ p = 1)
    (hq : Q *ᵥ p = 0) : ((Q + (vecMulVec p p))ᵀ = (Q + (vecMulVec p p)) ∧ (Q + (vecMulVec p p)) * (Q + (vecMulVec p p)) = (Q + (vecMulVec p p))) ∧ (Q + (vecMulVec p p)).trace = Q.trace + 1 := by
  refine ⟨⟨by rw [transpose_add, h.1, sq_t], ?_⟩, by rw [trace_add, sq_tr, hp]⟩
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h.2, mul_sq, sq_mul h.1, hq, vz, zv,
    sq_idem hp]
  simp

lemma pr_sub {Q : Matrix (Fin n) (Fin n) ℝ} (h : (Qᵀ = Q ∧ Q * Q = Q)) {p : Fin n → ℝ} (hp : p ⬝ᵥ p = 1)
    (hq : Q *ᵥ p = p) : ((Q - (vecMulVec p p))ᵀ = (Q - (vecMulVec p p)) ∧ (Q - (vecMulVec p p)) * (Q - (vecMulVec p p)) = (Q - (vecMulVec p p))) ∧ (Q - (vecMulVec p p)).trace = Q.trace - 1 := by
  refine ⟨⟨by rw [transpose_sub, h.1, sq_t], ?_⟩, by rw [trace_sub, sq_tr, hp]⟩
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h.2, mul_sq, sq_mul h.1, hq,
    sq_idem hp]
  simp

lemma pr_trace {Q : Matrix (Fin n) (Fin n) ℝ} (h : (Qᵀ = Q ∧ Q * Q = Q)) : 0 ≤ Q.trace := by
  rw [OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1.trace_sq h.1 h.2]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

lemma pr_zero {Q : Matrix (Fin n) (Fin n) ℝ} (h : (Qᵀ = Q ∧ Q * Q = Q)) (ht : Q.trace = 0) : Q = 0 :=
  OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1.eq_zero_of_proj_trace_zero h.1 h.2 ht

lemma pr_compl {Q : Matrix (Fin n) (Fin n) ℝ} (h : (Qᵀ = Q ∧ Q * Q = Q)) :
    ((1 - Q)ᵀ = (1 - Q) ∧ (1 - Q) * (1 - Q) = (1 - Q)) ∧ (1 - Q).trace = n - Q.trace := by
  refine ⟨⟨by rw [transpose_sub, h.1, transpose_one], ?_⟩, by
    rw [trace_sub, trace_one, Fintype.card_fin]⟩
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h.2]; simp

/-- A symmetric projection of nonzero trace fixes a unit vector. -/
lemma pr_unit {Q : Matrix (Fin n) (Fin n) ℝ} (h : (Qᵀ = Q ∧ Q * Q = Q)) (ht : Q.trace ≠ 0) :
    ∃ p : Fin n → ℝ, p ⬝ᵥ p = 1 ∧ Q *ᵥ p = p := by
  have hex : ∃ x, Q *ᵥ x ≠ 0 := by
    by_contra hno
    push Not at hno
    exact ht (by rw [mat_ext (A := Q) (B := 0) (fun x => by rw [hno x, zero_mulVec]), trace_zero])
  obtain ⟨x, hx⟩ := hex
  set y := Q *ᵥ x with hy
  have hQy : Q *ᵥ y = y := by rw [hy, mulVec_mulVec, h.2]
  have hpos : 0 < y ⬝ᵥ y := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)) (fun h0 => hx (dz h0.symm))
  refine ⟨(Real.sqrt (y ⬝ᵥ y))⁻¹ • y, ?_, by rw [mulVec_smul, hQy]⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Rank two with two known fixed vectors. -/
lemma pr_two {Q : Matrix (Fin n) (Fin n) ℝ} (h : (Qᵀ = Q ∧ Q * Q = Q)) (ht : Q.trace = 2) {v w : Fin n → ℝ}
    (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0) (h1 : Q *ᵥ v = v) (h2 : Q *ᵥ w = w) :
    Q = (vecMulVec v v) + (vecMulVec w w) := by
  have a := pr_sub h hv h1
  have b := pr_sub a.1 hw (by rw [sub_mulVec, h2, sq_mv, hvw, zero_smul, sub_zero])
  have c := pr_zero b.1 (by rw [b.2, a.2, ht]; norm_num)
  rw [sub_sub, sub_eq_zero] at c
  exact c

/-- Rank two with one known fixed vector. -/
lemma pr_one {Q : Matrix (Fin n) (Fin n) ℝ} (h : (Qᵀ = Q ∧ Q * Q = Q)) (ht : Q.trace = 2) {v : Fin n → ℝ}
    (hv : v ⬝ᵥ v = 1) (h1 : Q *ᵥ v = v) :
    ∃ w : Fin n → ℝ, w ⬝ᵥ w = 1 ∧ v ⬝ᵥ w = 0 ∧ Q = (vecMulVec v v) + (vecMulVec w w) := by
  have a := pr_sub h hv h1
  obtain ⟨w, hw, hw'⟩ := pr_unit a.1 (by rw [a.2, ht]; norm_num)
  have h0 : (Q - (vecMulVec v v)) *ᵥ v = 0 := by rw [sub_mulVec, h1, sq_mv, hv, one_smul, sub_self]
  have hvw : v ⬝ᵥ w = 0 := by rw [← hw', ← mv_symm a.1.1, h0, zero_dotProduct]
  refine ⟨w, hw, hvw, pr_two h ht hv hw hvw h1 ?_⟩
  rw [sub_mulVec, sq_mv, hvw, zero_smul, sub_zero] at hw'
  exact hw'

section S

variable {j : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (H : ((∀ x y, j x y = j y x) ∧ (∀ (r : ℝ) x y, j (r • x) y = r • j x y) ∧
    (∀ x y z, j (x + y) z = j x z + j y z) ∧ (∀ x, (j x x)ᵀ = j x x) ∧
    (∀ x, j x x * j x x = (x ⬝ᵥ x) • j x x) ∧ (∀ x, j x x *ᵥ x = 0) ∧
    (∀ x y, (j x x *ᵥ y) ⬝ᵥ y = (j y y *ᵥ x) ⬝ᵥ x)))
include H

lemma y_comm (x y : Fin n → ℝ) : j x y = j y x := H.1 x y

lemma y_smul (r : ℝ) (x y : Fin n → ℝ) : j (r • x) y = r • j x y := H.2.1 r x y

lemma y_add (x y z : Fin n → ℝ) : j (x + y) z = j x z + j y z := H.2.2.1 x y z

lemma y_symm (x : Fin n → ℝ) : (j x x)ᵀ = j x x := H.2.2.2.1 x

lemma y_proj (x : Fin n → ℝ) : j x x * j x x = (x ⬝ᵥ x) • j x x := H.2.2.2.2.1 x

lemma y_self (x : Fin n → ℝ) : j x x *ᵥ x = 0 := H.2.2.2.2.2.1 x

lemma y_pair (x y : Fin n → ℝ) : (j x x *ᵥ y) ⬝ᵥ y = (j y y *ᵥ x) ⬝ᵥ x := H.2.2.2.2.2.2 x y

lemma y_smul_r (r : ℝ) (x y : Fin n → ℝ) : j x (r • y) = r • j x y := by
  rw [y_comm H, y_smul H, y_comm H]

lemma y_add_r (x y z : Fin n → ℝ) : j x (y + z) = j x y + j x z := by
  rw [y_comm H, y_add H, y_comm H y, y_comm H z]

lemma y_exp2 (x y : Fin n → ℝ) : j (x + y) (x + y) = j x x + (2 : ℝ) • j x y + j y y := by
  rw [y_add H, y_add_r H, y_add_r H, y_comm H y x, two_smul]; abel

lemma y_exp3 (x y : Fin n → ℝ) :
    j (x + (-1 : ℝ) • y) (x + (-1 : ℝ) • y) = j x x - (2 : ℝ) • j x y + j y y := by
  rw [y_exp2 H, y_smul_r H, y_smul_r H, y_smul H]; module

lemma y_symm2 (x y : Fin n → ℝ) : (j x y)ᵀ = j x y := by
  have h := y_symm H (x + y)
  rw [y_exp2 H, transpose_add, transpose_add, y_symm H, y_symm H, transpose_smul] at h
  have h2 : (2 : ℝ) • (j x y)ᵀ = (2 : ℝ) • j x y := by simpa using h
  exact smul_right_injective _ (two_ne_zero) h2

lemma y_P2 {x y : Fin n → ℝ} (h : x ⬝ᵥ y = 0) :
    j x x * j y y + j y y * j x x + (4 : ℝ) • (j x y * j x y) =
      (x ⬝ᵥ x) • j y y + (y ⬝ᵥ y) • j x x := by
  have h1 := y_proj H (x + y)
  have h2 := y_proj H (x + (-1 : ℝ) • y)
  have hx := y_proj H x
  have hy := y_proj H y
  have h' : y ⬝ᵥ x = 0 := by rw [dotProduct_comm, h]
  rw [y_exp2 H] at h1
  rw [y_exp3 H] at h2
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, h, h', smul_eq_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_smul, hx, hy] at h1 h2
  linear_combination (norm := module) (1 / 2 : ℝ) • h1 + (1 / 2 : ℝ) • h2

lemma y_E1 {x y : Fin n → ℝ} (h : x ⬝ᵥ y = 0) :
    j x x * j x y + j x y * j x x + (j y y * j x y + j x y * j y y) =
      (x ⬝ᵥ x + y ⬝ᵥ y) • j x y := by
  have h1 := y_proj H (x + y)
  have h2 := y_proj H (x + (-1 : ℝ) • y)
  have hx := y_proj H x
  have hy := y_proj H y
  have h' : y ⬝ᵥ x = 0 := by rw [dotProduct_comm, h]
  rw [y_exp2 H] at h1
  rw [y_exp3 H] at h2
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, h, h', smul_eq_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_smul, hx, hy] at h1 h2
  linear_combination (norm := module) (1 / 4 : ℝ) • h1 - (1 / 4 : ℝ) • h2

lemma y_P1 {x y : Fin n → ℝ} (h : x ⬝ᵥ y = 0) :
    j x x * j x y + j x y * j x x = (x ⬝ᵥ x) • j x y := by
  have h1 := y_E1 H h
  have h2 := y_E1 H (x := x) (y := (2 : ℝ) • y) (by rw [dotProduct_smul, h, smul_zero])
  simp only [y_smul_r H, y_smul H, Matrix.smul_mul, Matrix.mul_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul] at h2
  linear_combination (norm := module) (4 / 3 : ℝ) • h1 - (1 / 6 : ℝ) • h2

lemma y_P1v {x y : Fin n → ℝ} (h : x ⬝ᵥ y = 0) (z : Fin n → ℝ) :
    j x x *ᵥ (j x y *ᵥ z) + j x y *ᵥ (j x x *ᵥ z) = (x ⬝ᵥ x) • (j x y *ᵥ z) := by
  have := congrArg (fun M => M *ᵥ z) (y_P1 H h)
  simpa only [add_mulVec, mulVec_mulVec, smul_mulVec] using this

lemma y_P2v {x y : Fin n → ℝ} (h : x ⬝ᵥ y = 0) (z : Fin n → ℝ) :
    j x x *ᵥ (j y y *ᵥ z) + j y y *ᵥ (j x x *ᵥ z) + (4 : ℝ) • (j x y *ᵥ (j x y *ᵥ z)) =
      (x ⬝ᵥ x) • (j y y *ᵥ z) + (y ⬝ᵥ y) • (j x x *ᵥ z) := by
  have := congrArg (fun M => M *ᵥ z) (y_P2 H h)
  simpa only [add_mulVec, mulVec_mulVec, smul_mulVec] using this

lemma y_P3 (x y : Fin n → ℝ) : j x x *ᵥ y + (2 : ℝ) • (j x y *ᵥ x) = 0 := by
  have h1 := y_self H (x + y)
  have h2 := y_self H (x + (-1 : ℝ) • y)
  have hx := y_self H x
  have hy := y_self H y
  rw [y_exp2 H] at h1
  rw [y_exp3 H] at h2
  simp only [mulVec_add, add_mulVec, sub_mulVec, mulVec_smul, smul_mulVec, hx, hy] at h1 h2
  linear_combination (norm := module) (1 / 2 : ℝ) • h1 - (1 / 2 : ℝ) • h2

lemma y_cyc (x y z : Fin n → ℝ) : j x y *ᵥ z + j x z *ᵥ y + j y z *ᵥ x = 0 := by
  have h1 := y_P3 H (y + z) x
  have h2 := y_P3 H y x
  have h3 := y_P3 H z x
  rw [y_exp2 H, y_add H] at h1
  simp only [mulVec_add, add_mulVec, smul_mulVec] at h1
  rw [y_comm H x y, y_comm H x z]
  linear_combination (norm := module) (1 / 2 : ℝ) • h1 - (1 / 2 : ℝ) • h2 -
    (1 / 2 : ℝ) • h3

lemma y_P4 {x y b : Fin n → ℝ} (h1 : x ⬝ᵥ b = 0) (h2 : y ⬝ᵥ b = 0) (h3 : x ⬝ᵥ y = 0)
    (h4 : j x y = 0) : j x b * j y b + j y b * j x b = 0 := by
  have a := y_P2 H (x := x + y) (y := b) (by rw [add_dotProduct, h1, h2, add_zero])
  have b1 := y_P2 H h1
  have b2 := y_P2 H h2
  have h3' : y ⬝ᵥ x = 0 := by rw [dotProduct_comm, h3]
  rw [y_exp2 H, h4, smul_zero, add_zero, y_add H] at a
  simp only [dotProduct_add, add_dotProduct, h3, h3', Matrix.mul_add, Matrix.add_mul] at a
  linear_combination (norm := module) (1 / 4 : ℝ) • a - (1 / 4 : ℝ) • b1 -
    (1 / 4 : ℝ) • b2

lemma y_pr {x : Fin n → ℝ} (h : x ⬝ᵥ x = 1) : ((j x x)ᵀ = (j x x) ∧ (j x x) * (j x x) = (j x x)) :=
  ⟨y_symm H x, by rw [y_proj H, h, one_smul]⟩

lemma y_nrm (x y : Fin n → ℝ) :
    (j x x *ᵥ y) ⬝ᵥ (j x x *ᵥ y) = (x ⬝ᵥ x) * ((j x x *ᵥ y) ⬝ᵥ y) := by
  rw [mv_symm (y_symm H x), mulVec_mulVec, y_proj H, smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_comm y]

lemma y_dual0 {x y : Fin n → ℝ} (h : j x x *ᵥ y = 0) : j y y *ᵥ x = 0 := by
  apply dz
  rw [y_nrm H, ← y_pair H, h, zero_dotProduct, mul_zero]

lemma y_dual1 {x y : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (h : j x x *ᵥ y = y) :
    j y y *ᵥ x = x := by
  have a : (j y y *ᵥ x) ⬝ᵥ x = 1 := by rw [← y_pair H, h, hy]
  have b := y_nrm H y x
  rw [hy, a] at b
  have c : (j y y *ᵥ x - x) ⬝ᵥ (j y y *ᵥ x - x) = 0 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, b, dotProduct_comm x, a, hx]; norm_num
  exact sub_eq_zero.1 (dz c)

end S

section S

variable {j : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (H : ((∀ x y, j x y = j y x) ∧ (∀ (r : ℝ) x y, j (r • x) y = r • j x y) ∧
    (∀ x y z, j (x + y) z = j x z + j y z) ∧ (∀ x, (j x x)ᵀ = j x x) ∧
    (∀ x, j x x * j x x = (x ⬝ᵥ x) • j x x) ∧ (∀ x, j x x *ᵥ x = 0) ∧
    (∀ x y, (j x x *ᵥ y) ⬝ᵥ y = (j y y *ᵥ x) ⬝ᵥ x)))
include H

lemma y_col {x p b : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) (hxb : x ⬝ᵥ b = 0) (hp : j x x *ᵥ p = p)
    (hb : j b b *ᵥ p = 0) :
    j x x *ᵥ ((2 : ℝ) • (j x b *ᵥ p)) = 0 ∧
    j b b *ᵥ ((2 : ℝ) • (j x b *ᵥ p)) = (b ⬝ᵥ b) • ((2 : ℝ) • (j x b *ᵥ p)) ∧
    (2 : ℝ) • (j x b *ᵥ ((2 : ℝ) • (j x b *ᵥ p))) = (b ⬝ᵥ b) • p := by
  have a1 := y_P1v H hxb p
  have a2 := y_P1v H (x := b) (y := x) (by rw [dotProduct_comm, hxb]) p
  have a3 := y_P2v H hxb p
  rw [hp, hx, one_smul] at a1
  rw [hb, mulVec_zero, add_zero, y_comm H b x] at a2
  rw [hp, hb, mulVec_zero, hx, smul_zero] at a3
  refine ⟨?_, ?_, ?_⟩
  · rw [mulVec_smul]
    linear_combination (norm := module) (2 : ℝ) • a1
  · rw [mulVec_smul, a2]; module
  · rw [mulVec_smul]
    linear_combination (norm := module) a3

lemma y_colip {x p q b : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) (hxb : x ⬝ᵥ b = 0) (hq : j x x *ᵥ q = q)
    (hb : j b b *ᵥ q = 0) :
    ((2 : ℝ) • (j x b *ᵥ p)) ⬝ᵥ ((2 : ℝ) • (j x b *ᵥ q)) = (b ⬝ᵥ b) * (p ⬝ᵥ q) := by
  have h := (y_col H hx hxb hq hb).2.2
  rw [smul_dotProduct, mv_symm (y_symm2 H x b), ← dotProduct_smul, h, dotProduct_smul, smul_eq_mul]

end S


/-- Rank three with three known fixed vectors. -/
lemma pr_three {Q : Matrix (Fin n) (Fin n) ℝ} (h : (Qᵀ = Q ∧ Q * Q = Q)) (ht : Q.trace = 3) {a b c : Fin n → ℝ}
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hc : c ⬝ᵥ c = 1) (hab : a ⬝ᵥ b = 0) (hac : a ⬝ᵥ c = 0)
    (hbc : b ⬝ᵥ c = 0) (h1 : Q *ᵥ a = a) (h2 : Q *ᵥ b = b) (h3 : Q *ᵥ c = c) :
    Q = (vecMulVec a a) + (vecMulVec b b) + (vecMulVec c c) := by
  have k := pr_sub h ha h1
  have k2 := pr_two k.1 (by rw [k.2, ht]; norm_num) hb hc hbc
    (by rw [sub_mulVec, h2, sq_mv, hab, zero_smul, sub_zero])
    (by rw [sub_mulVec, h3, sq_mv, hac, zero_smul, sub_zero])
  rw [sub_eq_iff_eq_add] at k2
  rw [k2]; abel

/-- Two linear maps that agree up to sign at every unit vector agree up to one global sign. -/
lemma lin_sign (V : (Fin n → ℝ) → Prop) (v1 : ∀ x y, V x → V y → V (x + y))
    (v2 : ∀ (c : ℝ) x, V x → V (c • x)) (F G : (Fin n → ℝ) → (Fin n → ℝ))
    (f1 : ∀ x y, F (x + y) = F x + F y) (f2 : ∀ (c : ℝ) x, F (c • x) = c • F x)
    (g1 : ∀ x y, G (x + y) = G x + G y) (g2 : ∀ (c : ℝ) x, G (c • x) = c • G x)
    (h : ∀ b, V b → b ⬝ᵥ b = 1 → G b = F b ∨ G b = -F b) :
    ∃ ε : ℝ, ε * ε = 1 ∧ ∀ b, V b → G b = ε • F b := by
  have all : ∀ b, V b → G b = F b ∨ G b = -F b := by
    intro b hV
    by_cases hb : b ⬝ᵥ b = 0
    · left
      have a := f2 0 b
      have c := g2 0 b
      rw [dz hb] at a c ⊢
      simp only [zero_smul] at a c
      rw [a, c]
    · have hpos : 0 < b ⬝ᵥ b := lt_of_le_of_ne
        (Finset.sum_nonneg fun i _ => mul_self_nonneg (b i)) (Ne.symm hb)
      set c := (Real.sqrt (b ⬝ᵥ b))⁻¹ with hc
      have hc0 : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hpos).ne'
      have k := h (c • b) (v2 c b hV) (by
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc,
            ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne'])
      rw [f2, g2, ← smul_neg] at k
      exact k.imp (fun h => smul_right_injective _ hc0 h) (fun h => smul_right_injective _ hc0 h)
  by_cases hA : ∀ b, V b → G b = F b
  · exact ⟨1, by norm_num, fun b hb => by rw [hA b hb, one_smul]⟩
  · push Not at hA
    obtain ⟨b1, h1, hne⟩ := hA
    have e1 := (all b1 h1).resolve_left hne
    refine ⟨-1, by norm_num, fun b hb => ?_⟩
    rw [neg_one_smul]
    rcases all b hb with k | k
    · rcases all (b1 + b) (v1 _ _ h1 hb) with k3 | k3
      · exfalso
        rw [f1, g1, k] at k3
        exact hne (add_right_cancel k3)
      · rw [f1, g1, e1, neg_add] at k3
        exact add_left_cancel k3
    · exact k

section S

variable {j : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (H : ((∀ x y, j x y = j y x) ∧ (∀ (r : ℝ) x y, j (r • x) y = r • j x y) ∧
    (∀ x y z, j (x + y) z = j x z + j y z) ∧ (∀ x, (j x x)ᵀ = j x x) ∧
    (∀ x, j x x * j x x = (x ⬝ᵥ x) • j x x) ∧ (∀ x, j x x *ᵥ x = 0) ∧
    (∀ x y, (j x x *ᵥ y) ⬝ᵥ y = (j y y *ᵥ x) ⬝ᵥ x)))
include H

/-- The mixed operator kills common fixed vectors. -/
lemma y_mixz {x y z : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0)
    (h1 : j x x *ᵥ z = z) (h2 : j y y *ᵥ z = z) : j x y *ᵥ z = 0 := by
  refine sym_sq_zero (y_symm2 H x y) ?_
  have h := y_P2v H hxy z
  simp only [h1, h2, hx, hy, one_smul] at h
  have h4 : (4 : ℝ) • (j x y *ᵥ (j x y *ᵥ z)) = 0 := by simpa using h
  exact (smul_eq_zero.1 h4).resolve_left (by norm_num)

/-- The mixed operator kills common kernel vectors. -/
lemma y_mix0 {x y z : Fin n → ℝ} (hxy : x ⬝ᵥ y = 0)
    (h1 : j x x *ᵥ z = 0) (h2 : j y y *ᵥ z = 0) : j x y *ᵥ z = 0 := by
  refine sym_sq_zero (y_symm2 H x y) ?_
  have h := y_P2v H hxy z
  rw [h1, h2, mulVec_zero, mulVec_zero, smul_zero, smul_zero] at h
  have h4 : (4 : ℝ) • (j x y *ᵥ (j x y *ᵥ z)) = 0 := by simpa using h
  exact (smul_eq_zero.1 h4).resolve_left (by norm_num)

lemma y_P3' {x y : Fin n → ℝ} (h : j x x *ᵥ y = y) : (2 : ℝ) • (j x y *ᵥ x) = -y := by
  have k := y_P3 H x y
  rw [h] at k
  exact (neg_eq_of_add_eq_zero_right k).symm

lemma y_P3'' {x y : Fin n → ℝ} (h : j y y *ᵥ x = x) : (2 : ℝ) • (j x y *ᵥ y) = -x := by
  rw [y_comm H]; exact y_P3' H h

/-- Skew symmetry of the columns. -/
lemma y_skw {x y b : Fin n → ℝ} (hxy : x ⬝ᵥ y = 0) (h1 : j x x *ᵥ b = 0) (h2 : j y y *ᵥ b = 0) :
    j x b *ᵥ y = -(j y b *ᵥ x) := by
  have h := y_cyc H x b y
  rw [y_mix0 H hxy h1 h2, add_zero, y_comm H b y] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Anticommutation on a common fixed vector. -/
lemma y_P5 {x y b z : Fin n → ℝ} (h1 : x ⬝ᵥ b = 0) (h2 : y ⬝ᵥ b = 0) (h3 : x ⬝ᵥ y = 0)
    (h4 : j x y *ᵥ z = 0) (h5 : j b b *ᵥ z = 0) :
    j x b *ᵥ (j y b *ᵥ z) + j y b *ᵥ (j x b *ᵥ z) = 0 := by
  have a := y_P2v H (x := x + y) (y := b) (by rw [add_dotProduct, h1, h2, add_zero]) z
  have b1 := y_P2v H h1 z
  have b2 := y_P2v H h2 z
  have h3' : y ⬝ᵥ x = 0 := by rw [dotProduct_comm, h3]
  rw [y_exp2 H, y_add H] at a
  simp only [dotProduct_add, add_dotProduct, h3, h3', add_mulVec, mulVec_add, smul_mulVec, h4, h5,
    mulVec_zero, smul_zero, add_zero, zero_add] at a b1 b2
  linear_combination (norm := module) (1 / 4 : ℝ) • a - (1 / 4 : ℝ) • b1 - (1 / 4 : ℝ) • b2

/-- The first of three linear column fields attached to a closed block u, v1, v2, v3. -/
lemma y_core3 {u v1 v2 v3 b : Fin n → ℝ} {ε : ℝ} (hε : ε * ε = 1) (a0 a1 a2 a3 : ℝ)
    (hu : u ⬝ᵥ u = 1) (h1 : v1 ⬝ᵥ v1 = 1) (h2 : v2 ⬝ᵥ v2 = 1) (h3 : v3 ⬝ᵥ v3 = 1)
    (u1 : u ⬝ᵥ v1 = 0) (u2 : u ⬝ᵥ v2 = 0) (u3 : u ⬝ᵥ v3 = 0)
    (h12 : v1 ⬝ᵥ v2 = 0) (h13 : v1 ⬝ᵥ v3 = 0) (h23 : v2 ⬝ᵥ v3 = 0)
    (ub : u ⬝ᵥ b = 0) (b1 : v1 ⬝ᵥ b = 0) (b2 : v2 ⬝ᵥ b = 0) (b3 : v3 ⬝ᵥ b = 0)
    (Eu : j u u = (vecMulVec v1 v1) + (vecMulVec v2 v2) + (vecMulVec v3 v3)) (E1 : j v1 v1 = (vecMulVec u u) + (vecMulVec v2 v2) + (vecMulVec v3 v3))
    (E2 : j v2 v2 = (vecMulVec u u) + (vecMulVec v1 v1) + (vecMulVec v3 v3)) (E3 : j v3 v3 = (vecMulVec u u) + (vecMulVec v1 v1) + (vecMulVec v2 v2))
    (s3 : j v1 b *ᵥ v2 = ε • (j u b *ᵥ v3)) (s1 : j v2 b *ᵥ v3 = ε • (j u b *ᵥ v1))
    (s2 : j v3 b *ᵥ v1 = ε • (j u b *ᵥ v2)) :
    j (a0 • u + a1 • v1 + a2 • v2 + a3 • v3 + b) (a0 • u + a1 • v1 + a2 • v2 + a3 • v3 + b) *ᵥ
        (a0 • v1 - a1 • u + ε • (a2 • v3 - a3 • v2) + (2 : ℝ) • (j u b *ᵥ v1)) =
      (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + b ⬝ᵥ b) •
        (a0 • v1 - a1 • u + ε • (a2 • v3 - a3 • v2) + (2 : ℝ) • (j u b *ᵥ v1)) ∧
    (a0 • v1 - a1 • u + ε • (a2 • v3 - a3 • v2) + (2 : ℝ) • (j u b *ᵥ v1)) ⬝ᵥ
        (a0 • v1 - a1 • u + ε • (a2 • v3 - a3 • v2) + (2 : ℝ) • (j u b *ᵥ v1)) =
      a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + b ⬝ᵥ b ∧
    (a0 • v1 - a1 • u + ε • (a2 • v3 - a3 • v2) + (2 : ℝ) • (j u b *ᵥ v1)) ⬝ᵥ
        (a0 • v2 - a2 • u + ε • (a3 • v1 - a1 • v3) + (2 : ℝ) • (j u b *ᵥ v2)) = 0 := by
  have u1' : v1 ⬝ᵥ u = 0 := by rw [dotProduct_comm, u1]
  have u2' : v2 ⬝ᵥ u = 0 := by rw [dotProduct_comm, u2]
  have u3' : v3 ⬝ᵥ u = 0 := by rw [dotProduct_comm, u3]
  have h21 : v2 ⬝ᵥ v1 = 0 := by rw [dotProduct_comm, h12]
  have h31 : v3 ⬝ᵥ v1 = 0 := by rw [dotProduct_comm, h13]
  have h32 : v3 ⬝ᵥ v2 = 0 := by rw [dotProduct_comm, h23]
  -- diagonal table
  have eu : ∀ x, j u u *ᵥ x = (v1 ⬝ᵥ x) • v1 + (v2 ⬝ᵥ x) • v2 + (v3 ⬝ᵥ x) • v3 := fun x => by
    rw [Eu, add_mulVec, add_mulVec, sq_mv, sq_mv, sq_mv]
  have e1 : ∀ x, j v1 v1 *ᵥ x = (u ⬝ᵥ x) • u + (v2 ⬝ᵥ x) • v2 + (v3 ⬝ᵥ x) • v3 := fun x => by
    rw [E1, add_mulVec, add_mulVec, sq_mv, sq_mv, sq_mv]
  have e2 : ∀ x, j v2 v2 *ᵥ x = (u ⬝ᵥ x) • u + (v1 ⬝ᵥ x) • v1 + (v3 ⬝ᵥ x) • v3 := fun x => by
    rw [E2, add_mulVec, add_mulVec, sq_mv, sq_mv, sq_mv]
  have e3 : ∀ x, j v3 v3 *ᵥ x = (u ⬝ᵥ x) • u + (v1 ⬝ᵥ x) • v1 + (v2 ⬝ᵥ x) • v2 := fun x => by
    rw [E3, add_mulVec, add_mulVec, sq_mv, sq_mv, sq_mv]
  have du1 : j u u *ᵥ v1 = v1 := by simp [eu, h1, h21, h31]
  have du2 : j u u *ᵥ v2 = v2 := by simp [eu, h2, h12, h32]
  have du3 : j u u *ᵥ v3 = v3 := by simp [eu, h3, h13, h23]
  have d1u : j v1 v1 *ᵥ u = u := by simp [e1, hu, u2', u3']
  have d12 : j v1 v1 *ᵥ v2 = v2 := by simp [e1, h2, u2, h32]
  have d13 : j v1 v1 *ᵥ v3 = v3 := by simp [e1, h3, u3, h23]
  have d2u : j v2 v2 *ᵥ u = u := by simp [e2, hu, u1', u3']
  have d21 : j v2 v2 *ᵥ v1 = v1 := by simp [e2, h1, u1, h31]
  have d23 : j v2 v2 *ᵥ v3 = v3 := by simp [e2, h3, u3, h13]
  have d3u : j v3 v3 *ᵥ u = u := by simp [e3, hu, u1', u2']
  have d31 : j v3 v3 *ᵥ v1 = v1 := by simp [e3, h1, u1, h21]
  have d32 : j v3 v3 *ᵥ v2 = v2 := by simp [e3, h2, u2, h12]
  have zu := y_self H u
  have z1 := y_self H v1
  have z2 := y_self H v2
  have z3 := y_self H v3
  have kub : j u u *ᵥ b = 0 := by simp [eu, b1, b2, b3]
  have k1b : j v1 v1 *ᵥ b = 0 := by simp [e1, ub, b2, b3]
  have k2b : j v2 v2 *ᵥ b = 0 := by simp [e2, ub, b1, b3]
  have k3b : j v3 v3 *ᵥ b = 0 := by simp [e3, ub, b1, b2]
  have kbu := y_dual0 H kub
  have kb1 := y_dual0 H k1b
  have kb2 := y_dual0 H k2b
  have kb3 := y_dual0 H k3b
  -- columns
  obtain ⟨p1, q1, r1⟩ := y_col H hu ub du1 kb1
  obtain ⟨p2, q2, r2⟩ := y_col H hu ub du2 kb2
  have n11 := y_colip H (p := v1) hu ub du1 kb1
  have n12 := y_colip H (p := v1) hu ub du2 kb2
  have t1 : j v1 b *ᵥ u = -(j u b *ᵥ v1) := by rw [y_skw H u1 kub k1b, neg_neg]
  have t2 : j v2 b *ᵥ u = -(j u b *ᵥ v2) := by rw [y_skw H u2 kub k2b, neg_neg]
  have t3 : j v3 b *ᵥ u = -(j u b *ᵥ v3) := by rw [y_skw H u3 kub k3b, neg_neg]
  have s3' : j v2 b *ᵥ v1 = -(ε • (j u b *ᵥ v3)) := by rw [y_skw H h21 k2b k1b, s3]
  have s1' : j v3 b *ᵥ v2 = -(ε • (j u b *ᵥ v1)) := by rw [y_skw H h32 k3b k2b, s1]
  have s2' : j v1 b *ᵥ v3 = -(ε • (j u b *ᵥ v2)) := by rw [y_skw H h13 k1b k3b, s2]
  have m0 : j u b *ᵥ u = 0 := by
    have h := y_P3 H u b
    rw [kub, zero_add] at h
    exact (smul_eq_zero.1 h).resolve_left (by norm_num)
  have m1 : j v1 b *ᵥ v1 = 0 := by
    have h := y_P3 H v1 b
    rw [k1b, zero_add] at h
    exact (smul_eq_zero.1 h).resolve_left (by norm_num)
  have m2 : j v2 b *ᵥ v2 = 0 := by
    have h := y_P3 H v2 b
    rw [k2b, zero_add] at h
    exact (smul_eq_zero.1 h).resolve_left (by norm_num)
  have m3 : j v3 b *ᵥ v3 = 0 := by
    have h := y_P3 H v3 b
    rw [k3b, zero_add] at h
    exact (smul_eq_zero.1 h).resolve_left (by norm_num)
  set β := b ⬝ᵥ b with hβ
  set f1 := j u b *ᵥ v1 with hf1
  set f2 := j u b *ᵥ v2 with hf2
  set f3 := j u b *ᵥ v3 with hf3
  -- the second application of the columns to f1
  have w0 : (4 : ℝ) • (j u b *ᵥ f1) = β • v1 := by
    rw [← r1, mulVec_smul, smul_smul]; norm_num
  have w1 : (4 : ℝ) • (j v1 b *ᵥ f1) = -(β • u) := by
    have h := (y_col H h1 b1 d1u kbu).2.2
    rw [t1, mulVec_smul, mulVec_neg, smul_smul] at h
    rw [← h, smul_neg, neg_neg]; norm_num
  have w2 : (4 : ℝ) • (j v2 b *ᵥ f1) = (ε * β) • v3 := by
    have h := (y_col H h2 b2 d23 kb3).2.2
    rw [s1, mulVec_smul, mulVec_smul, smul_smul, smul_smul] at h
    rw [← smul_smul, ← h, smul_smul]
    congr 1; linear_combination (-4 : ℝ) * hε
  have w3 : (4 : ℝ) • (j v3 b *ᵥ f1) = -((ε * β) • v2) := by
    have h := (y_col H h3 b3 d32 kb2).2.2
    rw [s1', mulVec_smul, mulVec_neg, mulVec_smul, smul_neg, smul_smul, smul_neg, smul_smul] at h
    rw [← smul_smul, ← h, smul_neg, neg_neg, smul_smul]
    congr 1; linear_combination (-4 : ℝ) * hε
  have o : ∀ {a c : Fin n → ℝ}, j u u *ᵥ a = a → j u u *ᵥ c = 0 → a ⬝ᵥ c = 0 := by
    intro a c h h'
    rw [← h, mv_symm (y_symm H u), h', dotProduct_zero]
  have ju1 : j u u *ᵥ f1 = 0 := by
    rw [mulVec_smul] at p1; exact (smul_eq_zero.1 p1).resolve_left (by norm_num)
  have ju2 : j u u *ᵥ f2 = 0 := by
    rw [mulVec_smul] at p2; exact (smul_eq_zero.1 p2).resolve_left (by norm_num)
  have jb1 : j b b *ᵥ f1 = β • f1 := by
    rw [mulVec_smul, smul_comm] at q1; exact smul_right_injective _ (two_ne_zero' ℝ) q1
  have o11 := o du1 ju1
  have o21 := o du2 ju1
  have o31 := o du3 ju1
  have o12 := o du1 ju2
  have o22 := o du2 ju2
  have o32 := o du3 ju2
  have ou1 : u ⬝ᵥ f1 = 0 := by rw [hf1, ← mv_symm (y_symm2 H u b), m0, zero_dotProduct]
  have ou2 : u ⬝ᵥ f2 = 0 := by rw [hf2, ← mv_symm (y_symm2 H u b), m0, zero_dotProduct]
  have o11' : f1 ⬝ᵥ v1 = 0 := by rw [dotProduct_comm, o11]
  have o21' : f1 ⬝ᵥ v2 = 0 := by rw [dotProduct_comm, o21]
  have o31' : f1 ⬝ᵥ v3 = 0 := by rw [dotProduct_comm, o31]
  have ou1' : f1 ⬝ᵥ u = 0 := by rw [dotProduct_comm, ou1]
  have j11 : j v1 v1 *ᵥ f1 = 0 := by simp [e1, ou1, o21, o31]
  have j21 : j v2 v2 *ᵥ f1 = 0 := by simp [e2, ou1, o11, o31]
  have j31 : j v3 v3 *ᵥ f1 = 0 := by simp [e3, ou1, o11, o21]
  have sx : j (a0 • u + a1 • v1 + a2 • v2 + a3 • v3 + b)
      (a0 • u + a1 • v1 + a2 • v2 + a3 • v3 + b) =
      (a0 * a0) • j u u + (a1 * a1) • j v1 v1 + (a2 * a2) • j v2 v2 + (a3 * a3) • j v3 v3 +
      (a0 * a1) • ((2 : ℝ) • j u v1) + (a0 * a2) • ((2 : ℝ) • j u v2) +
      (a0 * a3) • ((2 : ℝ) • j u v3) + (a1 * a2) • ((2 : ℝ) • j v1 v2) +
      (a1 * a3) • ((2 : ℝ) • j v1 v3) + (a2 * a3) • ((2 : ℝ) • j v2 v3) + j b b +
      (2 * a0) • j u b + (2 * a1) • j v1 b + (2 * a2) • j v2 b + (2 * a3) • j v3 b := by
    simp only [y_add H, y_add_r H, y_smul H, y_smul_r H, y_comm H v1 u, y_comm H v2 u, y_comm H v3 u,
      y_comm H v2 v1, y_comm H v3 v1, y_comm H v3 v2, y_comm H b u, y_comm H b v1, y_comm H b v2, y_comm H b v3]
    module
  have y1 : (ε * ε) • f1 = f1 := by rw [hε, one_smul]
  have y2 : (ε * ε) • f2 = f2 := by rw [hε, one_smul]
  have y3 : (ε * ε) • f3 = f3 := by rw [hε, one_smul]
  have x01u := y_P3' H du1
  have x01v := y_P3'' H d1u
  have x02u := y_P3' H du2
  have x02v := y_P3'' H d2u
  have x03u := y_P3' H du3
  have x03v := y_P3'' H d3u
  have x12u := y_P3' H d12
  have x12v := y_P3'' H d21
  have x13u := y_P3' H d13
  have x13v := y_P3'' H d31
  have x23u := y_P3' H d23
  have x23v := y_P3'' H d32
  refine ⟨?_, ?_, ?_⟩
  · rw [sx]
    simp only [add_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, zu, z1, z2, z3, du1,
      du2, du3, d1u, d12, d13, d2u, d21, d23, d3u, d31, d32, x01u, x01v, x02u, x02v, x03u, x03v,
      x12u, x12v, x13u, x13v, x23u, x23v, ← hf1, ← hf2, ← hf3, kbu, kb1, kb2, kb3, jb1, ju1, j11,
      j21, j31, y_mix0 H u1 ju1 j11, y_mix0 H u2 ju1 j21, y_mix0 H u3 ju1 j31, y_mix0 H h12 j11 j21,
      y_mix0 H h13 j11 j31, y_mix0 H h23 j21 j31, y_mixz H hu h1 u1 du2 d12, y_mixz H hu h1 u1 du3 d13,
      y_mixz H hu h2 u2 du1 d21, y_mixz H hu h2 u2 du3 d23, y_mixz H hu h3 u3 du1 d31,
      y_mixz H hu h3 u3 du2 d32, y_mixz H h1 h2 h12 d1u d2u, y_mixz H h1 h2 h12 d13 d23,
      y_mixz H h1 h3 h13 d1u d3u, y_mixz H h1 h3 h13 d12 d32, y_mixz H h2 h3 h23 d2u d3u,
      y_mixz H h2 h3 h23 d21 d31, t1, t2, t3, s1, s2, s3, s1', s2', s3', m0, m1, m2, m3, smul_zero,
      add_zero, zero_add, zero_sub]
    linear_combination (norm := module) a0 • w0 + a1 • w1 + a2 • w2 + a3 • w3 +
      (2 * (a2 * a2 + a3 * a3)) • y1 - (2 * (a1 * a2)) • y2 - (2 * (a1 * a3)) • y3
  · simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hu, h1, h2, h3, u1, u2, u3, h12, h13, h23, u1', u2', u3', h21,
      h31, h32, o11, o21, o31, ou1, o11', o21', o31', ou1'] at n11 ⊢
    linear_combination n11 + (a2 * a2 + a3 * a3) * hε
  · simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hu, h1, h2, h3, u1, u2, u3, h12, h13, h23, u1', u2', u3', h21,
      h31, h32, o12, o22, o32, ou2, o11', o21', o31', ou1'] at n12 ⊢
    linear_combination n12 - (a1 * a2) * hε

end S


section S

variable {j : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (H : ((∀ x y, j x y = j y x) ∧ (∀ (r : ℝ) x y, j (r • x) y = r • j x y) ∧
    (∀ x y z, j (x + y) z = j x z + j y z) ∧ (∀ x, (j x x)ᵀ = j x x) ∧
    (∀ x, j x x * j x x = (x ⬝ᵥ x) • j x x) ∧ (∀ x, j x x *ᵥ x = 0) ∧
    (∀ x y, (j x x *ᵥ y) ⬝ᵥ y = (j y y *ᵥ x) ⬝ᵥ x)))
include H

/-- The sign is carried over by the cyclic shift of the frame. -/
lemma y_nxt {u x y z b : Fin n → ℝ} {ε : ℝ} (hε : ε * ε = 1)
    (hu : u ⬝ᵥ u = 1) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hz : z ⬝ᵥ z = 1)
    (uy : u ⬝ᵥ y = 0) (xy : x ⬝ᵥ y = 0)
    (ub : u ⬝ᵥ b = 0) (yb : y ⬝ᵥ b = 0)
    (ux' : j u u *ᵥ x = x) (uz' : j u u *ᵥ z = z) (yx' : j y y *ᵥ x = x) (yz' : j y y *ᵥ z = z)
    (kx : j x x *ᵥ b = 0) (ky : j y y *ᵥ b = 0) (bx : j b b *ᵥ x = 0) (bz : j b b *ᵥ z = 0)
    (s : j x b *ᵥ y = ε • (j u b *ᵥ z)) : j y b *ᵥ z = ε • (j u b *ᵥ x) := by
  have yu : y ⬝ᵥ u = 0 := by rw [dotProduct_comm, uy]
  have yx : y ⬝ᵥ x = 0 := by rw [dotProduct_comm, xy]
  have m := y_mixz H hy hu yu yx' ux'
  have h := congrArg (fun w => z ⬝ᵥ w) (y_P5 H yb ub yu m bx)
  simp only [dotProduct_add, dotProduct_zero] at h
  rw [← mv_symm (y_symm2 H y b) z (j u b *ᵥ x), ← mv_symm (y_symm2 H u b) z (j y b *ᵥ x),
    y_skw H yx ky kx, s, dotProduct_neg, dotProduct_smul, smul_eq_mul] at h
  have n1 := y_colip H (p := z) hu ub uz' bz
  have n2 := y_colip H (p := z) hy yb yz' bz
  have n3 := y_colip H (p := x) hu ub ux' bx
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hz, hx] at n1 n2 n3
  rw [← sub_eq_zero]
  apply dz
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (j u b *ᵥ x) (j y b *ᵥ z)]
  linear_combination (1 / 4 : ℝ) * n2 + (ε * ε / 4) * n3 - (2 * ε) * h - (ε * ε / 2) * n1 -
    (b ⬝ᵥ b / 4) * hε

/-- Three linear column fields from one closed block. -/
lemma y_fields3 (tr : ∀ x, x ⬝ᵥ x = 1 → (j x x).trace = 3) {u : Fin n → ℝ} (hu : u ⬝ᵥ u = 1)
    (hbl : ∀ v, v ⬝ᵥ v = 1 → j u u *ᵥ v = v → j v v + (vecMulVec v v) = j u u + (vecMulVec u u)) :
    ∃ K : Fin 3 → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ s (c : ℝ) x, K s (c • x) = c • K s x) ∧ (∀ s x y, K s (x + y) = K s x + K s y) ∧
      ∀ x, x ⬝ᵥ x = 1 → (∀ s, K s x ⬝ᵥ K s x = 1) ∧ (∀ s t, s ≠ t → K s x ⬝ᵥ K t x = 0) ∧
        j x x = ∑ s, (vecMulVec (K s x) (K s x)) := by
  obtain ⟨v1, h1, du1⟩ := pr_unit (y_pr H hu) (by rw [tr u hu]; norm_num)
  have pr1 := pr_sub (y_pr H hu) h1 du1
  obtain ⟨v2, v3, h2, h3, h23, Eu⟩ : ∃ v2 v3 : Fin n → ℝ, v2 ⬝ᵥ v2 = 1 ∧ v3 ⬝ᵥ v3 = 1 ∧
      v2 ⬝ᵥ v3 = 0 ∧ j u u - (vecMulVec v1 v1) = (vecMulVec v2 v2) + (vecMulVec v3 v3) := by
    obtain ⟨v2, h2, e2⟩ := pr_unit pr1.1 (by rw [pr1.2, tr u hu]; norm_num)
    obtain ⟨v3, h3, h23, e⟩ := pr_one pr1.1 (by rw [pr1.2, tr u hu]; norm_num) h2 e2
    exact ⟨v2, v3, h2, h3, h23, e⟩
  have h32 : v3 ⬝ᵥ v2 = 0 := by rw [dotProduct_comm, h23]
  have z1 : (j u u - (vecMulVec v1 v1)) *ᵥ v1 = 0 := by rw [sub_mulVec, du1, sq_mv, h1, one_smul, sub_self]
  have f2 : (j u u - (vecMulVec v1 v1)) *ᵥ v2 = v2 := by simp [Eu, add_mulVec, sq_mv, h2, h32]
  have f3 : (j u u - (vecMulVec v1 v1)) *ᵥ v3 = v3 := by simp [Eu, add_mulVec, sq_mv, h3, h23]
  have h12 : v1 ⬝ᵥ v2 = 0 := by rw [← f2, ← mv_symm pr1.1.1, z1, zero_dotProduct]
  have h13 : v1 ⬝ᵥ v3 = 0 := by rw [← f3, ← mv_symm pr1.1.1, z1, zero_dotProduct]
  have h21 : v2 ⬝ᵥ v1 = 0 := by rw [dotProduct_comm, h12]
  have h31 : v3 ⬝ᵥ v1 = 0 := by rw [dotProduct_comm, h13]
  have du2 : j u u *ᵥ v2 = v2 := by
    rw [sub_mulVec, sq_mv, h12, zero_smul, sub_zero] at f2; exact f2
  have du3 : j u u *ᵥ v3 = v3 := by
    rw [sub_mulVec, sq_mv, h13, zero_smul, sub_zero] at f3; exact f3
  replace Eu : j u u = (vecMulVec v1 v1) + (vecMulVec v2 v2) + (vecMulVec v3 v3) := by
    rw [sub_eq_iff_eq_add] at Eu; rw [Eu]; abel
  have ux : ∀ {x}, j u u *ᵥ x = x → u ⬝ᵥ x = 0 := fun {x} hx => by
    rw [← hx, ← mv_symm (y_symm H u), y_self H, zero_dotProduct]
  have u1 := ux du1
  have u2 := ux du2
  have u3 := ux du3
  have u1' : v1 ⬝ᵥ u = 0 := by rw [dotProduct_comm, u1]
  have u2' : v2 ⬝ᵥ u = 0 := by rw [dotProduct_comm, u2]
  have u3' : v3 ⬝ᵥ u = 0 := by rw [dotProduct_comm, u3]
  have E1 : j v1 v1 = (vecMulVec u u) + (vecMulVec v2 v2) + (vecMulVec v3 v3) := by
    have h := hbl v1 h1 du1
    rw [Eu, ← eq_sub_iff_add_eq] at h
    rw [h]; abel
  have E2 : j v2 v2 = (vecMulVec u u) + (vecMulVec v1 v1) + (vecMulVec v3 v3) := by
    have h := hbl v2 h2 du2
    rw [Eu, ← eq_sub_iff_add_eq] at h
    rw [h]; abel
  have E3 : j v3 v3 = (vecMulVec u u) + (vecMulVec v1 v1) + (vecMulVec v2 v2) := by
    have h := hbl v3 h3 du3
    rw [Eu, ← eq_sub_iff_add_eq] at h
    rw [h]; abel
  have d1u : j v1 v1 *ᵥ u = u := by simp [E1, add_mulVec, sq_mv, hu, u2', u3']
  have d12 : j v1 v1 *ᵥ v2 = v2 := by simp [E1, add_mulVec, sq_mv, h2, u2, h32]
  have d13 : j v1 v1 *ᵥ v3 = v3 := by simp [E1, add_mulVec, sq_mv, h3, u3, h23]
  have d2u : j v2 v2 *ᵥ u = u := by simp [E2, add_mulVec, sq_mv, hu, u1', u3']
  have d21 : j v2 v2 *ᵥ v1 = v1 := by simp [E2, add_mulVec, sq_mv, h1, u1, h31]
  have d23 : j v2 v2 *ᵥ v3 = v3 := by simp [E2, add_mulVec, sq_mv, h3, u3, h13]
  have d31 : j v3 v3 *ᵥ v1 = v1 := by simp [E3, add_mulVec, sq_mv, h1, u1, h21]
  let V : (Fin n → ℝ) → Prop := fun b => u ⬝ᵥ b = 0 ∧ v1 ⬝ᵥ b = 0 ∧ v2 ⬝ᵥ b = 0 ∧ v3 ⬝ᵥ b = 0
  have kk : ∀ b, V b → j u u *ᵥ b = 0 ∧ j v1 v1 *ᵥ b = 0 ∧ j v2 v2 *ᵥ b = 0 ∧
      j v3 v3 *ᵥ b = 0 := by
    rintro b ⟨a0, a1, a2, a3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Eu, add_mulVec, sq_mv, a1, a2, a3]
    · simp [E1, add_mulVec, sq_mv, a0, a2, a3]
    · simp [E2, add_mulVec, sq_mv, a0, a1, a3]
    · simp [E3, add_mulVec, sq_mv, a0, a1, a2]
  obtain ⟨ε, hε, hs⟩ := lin_sign V
    (fun x y hx hy => ⟨by rw [dotProduct_add, hx.1, hy.1, add_zero],
      by rw [dotProduct_add, hx.2.1, hy.2.1, add_zero],
      by rw [dotProduct_add, hx.2.2.1, hy.2.2.1, add_zero],
      by rw [dotProduct_add, hx.2.2.2, hy.2.2.2, add_zero]⟩)
    (fun c x hx => ⟨by rw [dotProduct_smul, hx.1, smul_zero],
      by rw [dotProduct_smul, hx.2.1, smul_zero], by rw [dotProduct_smul, hx.2.2.1, smul_zero],
      by rw [dotProduct_smul, hx.2.2.2, smul_zero]⟩)
    (fun b => j u b *ᵥ v3) (fun b => j v1 b *ᵥ v2)
    (fun x y => by simp only [y_add_r H, add_mulVec]) (fun c x => by simp only [y_smul_r H, smul_mulVec])
    (fun x y => by simp only [y_add_r H, add_mulVec]) (fun c x => by simp only [y_smul_r H, smul_mulVec])
    (by
      intro b hV hb
      obtain ⟨k0, k1, k2, k3⟩ := kk b hV
      obtain ⟨ub, b1, b2, b3⟩ := hV
      have kbu := y_dual0 H k0
      have kb1 := y_dual0 H k1
      have kb2 := y_dual0 H k2
      have kb3 := y_dual0 H k3
      have q1 := (y_col H hu ub du1 kb1).2.1
      have q2 := (y_col H hu ub du2 kb2).2.1
      have q3 := (y_col H hu ub du3 kb3).2.1
      have qg := (y_col H h1 b1 d12 kb2).2.1
      have n11 := y_colip H (p := v1) hu ub du1 kb1
      have n22 := y_colip H (p := v2) hu ub du2 kb2
      have n33 := y_colip H (p := v3) hu ub du3 kb3
      have n12 := y_colip H (p := v1) hu ub du2 kb2
      have n13 := y_colip H (p := v1) hu ub du3 kb3
      have n23 := y_colip H (p := v2) hu ub du3 kb3
      have ngg := y_colip H (p := v2) h1 b1 d12 kb2
      have g1 := y_colip H (p := v2) h1 b1 d1u kbu
      have g2 := y_colip H (p := v1) h2 b2 d2u kbu
      rw [← neg_eq_iff_eq_neg.2 (y_skw H u1 k0 k1)] at g1
      rw [← neg_eq_iff_eq_neg.2 (y_skw H u2 k0 k2), ← neg_eq_iff_eq_neg.2 (y_skw H h12 k1 k2)] at g2
      rw [hb] at q1 q2 q3 qg
      simp only [hb, h1, h2, h3, h12, h13, h23, u1', u2', one_smul, one_mul, mul_zero, smul_neg,
        neg_dotProduct, dotProduct_neg, neg_neg, neg_eq_zero]
        at q1 q2 q3 qg n11 n22 n33 n12 n13 n23 ngg g1 g2
      set f1 := (2 : ℝ) • (j u b *ᵥ v1) with hf1
      set f2 := (2 : ℝ) • (j u b *ᵥ v2) with hf2
      set f3 := (2 : ℝ) • (j u b *ᵥ v3) with hf3
      set g := (2 : ℝ) • (j v1 b *ᵥ v2) with hg
      have hJ := pr_three (y_pr H hb) (tr b hb) n11 n22 n33 n12 n13 n23 q1 q2 q3
      have hgf : g = (f3 ⬝ᵥ g) • f3 := by
        conv_lhs => rw [← qg, hJ, add_mulVec, add_mulVec, sq_mv, sq_mv, sq_mv,
          dotProduct_comm f1, dotProduct_comm f2, g1, g2, zero_smul, zero_smul, zero_add, zero_add]
      have hc : (f3 ⬝ᵥ g) * (f3 ⬝ᵥ g) = 1 := by
        rw [← smul_eq_mul, ← smul_dotProduct (f3 ⬝ᵥ g) f3 g, ← hgf, ngg]
      rcases mul_self_eq_one_iff.1 hc with h | h
      · left
        rw [h, one_smul, hf3, hg] at hgf
        exact smul_right_injective _ (two_ne_zero' ℝ) hgf
      · right
        rw [h, hf3, hg, neg_one_smul, ← smul_neg] at hgf
        exact smul_right_injective _ (two_ne_zero' ℝ) hgf)
  let π : (Fin n → ℝ) → (Fin n → ℝ) := fun x =>
    x - (u ⬝ᵥ x) • u - (v1 ⬝ᵥ x) • v1 - (v2 ⬝ᵥ x) • v2 - (v3 ⬝ᵥ x) • v3
  have π1 : ∀ x, V (π x) := fun x => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [π, dotProduct_sub, dotProduct_smul, hu, h1, h2, h3, u1, u2, u3, u1', u2', u3', h12,
        h13, h23, h21, h31, h32]
  have π3 : ∀ x, x = (u ⬝ᵥ x) • u + (v1 ⬝ᵥ x) • v1 + (v2 ⬝ᵥ x) • v2 + (v3 ⬝ᵥ x) • v3 + π x :=
    fun x => by simp only [π]; abel
  have π4 : ∀ (c : ℝ) x, π (c • x) = c • π x := fun c x => by
    simp only [π, dotProduct_smul, smul_eq_mul]; module
  have π5 : ∀ x y, π (x + y) = π x + π y := fun x y => by
    simp only [π, dotProduct_add]; module
  have π6 : ∀ x, x ⬝ᵥ x = (u ⬝ᵥ x) * (u ⬝ᵥ x) + (v1 ⬝ᵥ x) * (v1 ⬝ᵥ x) +
      (v2 ⬝ᵥ x) * (v2 ⬝ᵥ x) + (v3 ⬝ᵥ x) * (v3 ⬝ᵥ x) + π x ⬝ᵥ π x := fun x => by
    obtain ⟨a0, a1, a2, a3⟩ := π1 x
    have a0' : π x ⬝ᵥ u = 0 := by rw [dotProduct_comm, a0]
    have a1' : π x ⬝ᵥ v1 = 0 := by rw [dotProduct_comm, a1]
    have a2' : π x ⬝ᵥ v2 = 0 := by rw [dotProduct_comm, a2]
    have a3' : π x ⬝ᵥ v3 = 0 := by rw [dotProduct_comm, a3]
    have h := congrArg (fun y => y ⬝ᵥ y) (π3 x)
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hu,
      h1, h2, h3, u1, u2, u3, u1', u2', u3', h12, h13, h23, h21, h31, h32, a0, a1, a2, a3, a0',
      a1', a2', a3'] at h
    linarith
  -- the generic field for a cyclic frame (a, b, c)
  let F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) := fun a b c x =>
    (u ⬝ᵥ x) • a - (a ⬝ᵥ x) • u + ε • ((b ⬝ᵥ x) • c - (c ⬝ᵥ x) • b) +
      (2 : ℝ) • (j u (π x) *ᵥ a)
  have F1 : ∀ a b c (r : ℝ) x, F a b c (r • x) = r • F a b c x := by
    intro a b c r x
    simp only [F, π4, y_smul_r H, dotProduct_smul, smul_eq_mul, smul_mulVec]; module
  have F2 : ∀ a b c x y, F a b c (x + y) = F a b c x + F a b c y := by
    intro a b c x y
    simp only [F, π5, y_add_r H, dotProduct_add, add_mulVec]; module
  have hK : ∀ x, x ⬝ᵥ x = 1 →
      (j x x *ᵥ F v1 v2 v3 x = F v1 v2 v3 x ∧ F v1 v2 v3 x ⬝ᵥ F v1 v2 v3 x = 1 ∧
        F v1 v2 v3 x ⬝ᵥ F v2 v3 v1 x = 0) ∧
      (j x x *ᵥ F v2 v3 v1 x = F v2 v3 v1 x ∧ F v2 v3 v1 x ⬝ᵥ F v2 v3 v1 x = 1 ∧
        F v2 v3 v1 x ⬝ᵥ F v3 v1 v2 x = 0) ∧
      (j x x *ᵥ F v3 v1 v2 x = F v3 v1 v2 x ∧ F v3 v1 v2 x ⬝ᵥ F v3 v1 v2 x = 1 ∧
        F v3 v1 v2 x ⬝ᵥ F v1 v2 v3 x = 0) := by
    intro x hx
    have hV := π1 x
    obtain ⟨k0, k1, k2, k3⟩ := kk _ hV
    have s3 := hs _ hV
    obtain ⟨ub, b1, b2, b3⟩ := hV
    have s1 := y_nxt H hε hu h1 h2 h3 u2 h12 ub b2 du1 du3 d21 d23 k1 k2 (y_dual0 H k1) (y_dual0 H k3) s3
    have s2 := y_nxt H hε hu h2 h3 h1 u3 h23 ub b3 du2 du1 (by
      simp [E3, add_mulVec, sq_mv, h2, u2, h12]) d31 k2 k3 (y_dual0 H k2) (y_dual0 H k1) s1
    have a := y_core3 H hε (u ⬝ᵥ x) (v1 ⬝ᵥ x) (v2 ⬝ᵥ x) (v3 ⬝ᵥ x) hu h1 h2 h3 u1 u2 u3 h12 h13 h23
      ub b1 b2 b3 Eu E1 E2 E3 s3 s1 s2
    have b := y_core3 H hε (u ⬝ᵥ x) (v2 ⬝ᵥ x) (v3 ⬝ᵥ x) (v1 ⬝ᵥ x) hu h2 h3 h1 u2 u3 u1 h23 h21 h31
      ub b2 b3 b1 (by rw [Eu]; abel) (by rw [E2]; abel) (by rw [E3]; abel) (by rw [E1]) s1 s2 s3
    have c := y_core3 H hε (u ⬝ᵥ x) (v3 ⬝ᵥ x) (v1 ⬝ᵥ x) (v2 ⬝ᵥ x) hu h3 h1 h2 u3 u1 u2 h31 h32 h12
      ub b3 b1 b2 (by rw [Eu]; abel) (by rw [E3]) (by rw [E1]; abel) (by rw [E2]; abel) s2 s3 s1
    have e2 : (u ⬝ᵥ x) • u + (v2 ⬝ᵥ x) • v2 + (v3 ⬝ᵥ x) • v3 + (v1 ⬝ᵥ x) • v1 + π x = x := by
      conv_rhs => rw [π3 x]
      abel
    have e3 : (u ⬝ᵥ x) • u + (v3 ⬝ᵥ x) • v3 + (v1 ⬝ᵥ x) • v1 + (v2 ⬝ᵥ x) • v2 + π x = x := by
      conv_rhs => rw [π3 x]
      abel
    have hx' := π6 x
    rw [hx] at hx'
    have g2 : (u ⬝ᵥ x) * (u ⬝ᵥ x) + (v2 ⬝ᵥ x) * (v2 ⬝ᵥ x) + (v3 ⬝ᵥ x) * (v3 ⬝ᵥ x) +
        (v1 ⬝ᵥ x) * (v1 ⬝ᵥ x) + π x ⬝ᵥ π x = 1 := by linarith
    have g3 : (u ⬝ᵥ x) * (u ⬝ᵥ x) + (v3 ⬝ᵥ x) * (v3 ⬝ᵥ x) + (v1 ⬝ᵥ x) * (v1 ⬝ᵥ x) +
        (v2 ⬝ᵥ x) * (v2 ⬝ᵥ x) + π x ⬝ᵥ π x = 1 := by linarith
    rw [← π3 x, ← hx', one_smul] at a
    rw [e2, g2, one_smul] at b
    rw [e3, g3, one_smul] at c
    exact ⟨a, b, c⟩
  refine ⟨![F v1 v2 v3, F v2 v3 v1, F v3 v1 v2], ?_, ?_, fun x hx => ?_⟩
  · intro s c x
    fin_cases s
    · exact F1 _ _ _ c x
    · exact F1 _ _ _ c x
    · exact F1 _ _ _ c x
  · intro s x y
    fin_cases s
    · exact F2 _ _ _ x y
    · exact F2 _ _ _ x y
    · exact F2 _ _ _ x y
  · obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩ := hK x hx
    refine ⟨?_, ?_, ?_⟩
    · intro s; fin_cases s
      · exact a2
      · exact b2
      · exact c2
    · intro s t hst
      fin_cases s <;> fin_cases t
      · exact absurd rfl hst
      · exact a3
      · exact (dotProduct_comm _ _).trans c3
      · exact (dotProduct_comm _ _).trans a3
      · exact absurd rfl hst
      · exact b3
      · exact c3
      · exact (dotProduct_comm _ _).trans b3
      · exact absurd rfl hst
    · rw [Fin.sum_univ_three]
      exact pr_three (y_pr H hx) (tr x hx) a2 b2 c2 a3 ((dotProduct_comm _ _).trans c3) b3 a1 b1 c1

end S

/-- An algebraic curvature tensor whose Jacobi operators are projections gives such a system. -/
lemma sys_of (S : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h : (∀ i j k l, S i j k l = -S j i k l) ∧ (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0))
    (hp : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) *
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)) :
    ∃ J : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, ((∀ x y, J x y = J y x) ∧ (∀ (r : ℝ) x y, J (r • x) y = r • J x y) ∧
    (∀ x y z, J (x + y) z = J x z + J y z) ∧ (∀ x, (J x x)ᵀ = J x x) ∧
    (∀ x, J x x * J x x = (x ⬝ᵥ x) • J x x) ∧ (∀ x, J x x *ᵥ x = 0) ∧
    (∀ x y, (J x x *ᵥ y) ⬝ᵥ y = (J y y *ᵥ x) ⬝ᵥ x)) ∧
      ∀ u, J u u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l := by
  let J : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun x y =>
    Matrix.of fun l i => (1 / 2 : ℝ) * ∑ j, ∑ k, (x j * y k + y j * x k) * S i j k l
  have hJ : ∀ u, J u u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l := by
    intro u
    ext l i
    simp only [J, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hsm : ∀ (r : ℝ) x y, J (r • x) y = r • J x y := by
    intro r x y
    ext l i
    simp only [J, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hco : ∀ x y, J x y = J y x := by
    intro x y
    ext l i
    simp only [J, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  refine ⟨J, ⟨hco, hsm, ?_, ?_, ?_, ?_, ?_⟩, hJ⟩
  · intro x y z
    ext l i
    simp only [J, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · intro x
    rw [hJ]
    exact OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1.jac_symm
      (Jac := fun S u => Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
      (fun _ _ => rfl) h x
  · intro x
    by_cases hx : x ⬝ᵥ x = 0
    · have hz : J x x = 0 := by
        have := hsm 0 0 x
        rw [dz hx]
        simpa [dz hx] using this
      rw [hz]; simp
    · have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne
        (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) (Ne.symm hx)
      set c := Real.sqrt (x ⬝ᵥ x) with hc
      have hcc : c * c = x ⬝ᵥ x := Real.mul_self_sqrt hpos.le
      have hc0 : c ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      have hy : ((c⁻¹) • x) ⬝ᵥ ((c⁻¹) • x) = 1 := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hcc]
        field_simp
      have h1 := hp (c⁻¹ • x) hy
      rw [← hJ] at h1
      have h2 : J x x = (c * c) • J (c⁻¹ • x) (c⁻¹ • x) := by
        rw [hsm, hco x (c⁻¹ • x), hsm, smul_smul, smul_smul]
        have : c * c * c⁻¹ * c⁻¹ = 1 := by field_simp
        rw [this, one_smul]
      rw [← hcc, h2, Matrix.smul_mul, Matrix.mul_smul, h1]
  · intro x
    rw [hJ]
    exact OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1.jac_self
      (Jac := fun S u => Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
      (fun _ _ => rfl) h x
  · intro x y
    have e : ∀ x y : Fin n → ℝ, (J x x *ᵥ y) ⬝ᵥ y =
        ∑ l, ∑ i, ∑ j, ∑ k, x j * x k * y i * y l * S i j k l := by
      intro x y
      rw [hJ]
      simp only [mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e, e]
    calc ∑ l, ∑ i, ∑ j, ∑ k, x j * x k * y i * y l * S i j k l
        = ∑ l, ∑ i, ∑ k, ∑ j, x j * x k * y i * y l * S i j k l :=
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ l, ∑ k, ∑ i, ∑ j, x j * x k * y i * y l * S i j k l :=
          Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ i, ∑ j, x j * x k * y i * y l * S i j k l := Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ j, ∑ i, x j * x k * y i * y l * S i j k l :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ l, ∑ i, x j * x k * y i * y l * S i j k l :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, ∑ l, x j * x k * y i * y l * S i j k l :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ l, ∑ i, ∑ j, ∑ k, y j * y k * x i * x l * S i j k l :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
              rw [h.1 i j k l, h.2.1 j i k l]; ring

/-- Linear column fields give the quadratic rank-one projections. -/
lemma glue {r : ℕ} {j : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (H : ((∀ x y, j x y = j y x) ∧ (∀ (r : ℝ) x y, j (r • x) y = r • j x y) ∧
    (∀ x y z, j (x + y) z = j x z + j y z) ∧ (∀ x, (j x x)ᵀ = j x x) ∧
    (∀ x, j x x * j x x = (x ⬝ᵥ x) • j x x) ∧ (∀ x, j x x *ᵥ x = 0) ∧
    (∀ x y, (j x x *ᵥ y) ⬝ᵥ y = (j y y *ᵥ x) ⬝ᵥ x)))
    (K : Fin r → (Fin n → ℝ) → (Fin n → ℝ))
    (k1 : ∀ s (c : ℝ) x, K s (c • x) = c • K s x) (k2 : ∀ s x y, K s (x + y) = K s x + K s y)
    (k3 : ∀ x, x ⬝ᵥ x = 1 → (∀ s, K s x ⬝ᵥ K s x = 1) ∧ (∀ s t, s ≠ t → K s x ⬝ᵥ K t x = 0) ∧
        j x x = ∑ s, (vecMulVec (K s x) (K s x))) :
    ∃ B : Fin r → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
      (∀ s x y, B s x y = B s y x) ∧
      (∀ s (c : ℝ) x y, B s (fun i => c * x i) y = c • B s x y) ∧
      (∀ s x y z, B s (fun i => x i + y i) z = B s x z + B s y z) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).transpose = B s u u) ∧
      (∀ s u, ∑ i, u i * u i = 1 → B s u u * B s u u = B s u u) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).mulVec u = 0) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).trace = 1) ∧
      (∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → B s u u * B t u u = 0) ∧
      ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 → j u u = ∑ s, B s u u := by
  let B : Fin r → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun s x y =>
    (1 / 2 : ℝ) • (vecMulVec (K s x) (K s y) + vecMulVec (K s y) (K s x))
  have hB : ∀ s u, B s u u = (vecMulVec (K s u) (K s u)) := fun s u => by
    simp only [B]; module
  have k1' : ∀ s (c : ℝ) (x : Fin n → ℝ), K s (fun i => c * x i) = c • K s x := k1
  have k2' : ∀ s (x y : Fin n → ℝ), K s (fun i => x i + y i) = K s x + K s y := k2
  refine ⟨B, fun s x y => ?_, fun s c x y => ?_, fun s x y z => ?_, fun s u hu => ?_,
    fun s u hu => ?_, fun s u hu => ?_, fun s u hu => ?_, fun s t u hst hu => ?_, fun u hu => ?_⟩
  · simp only [B]; rw [add_comm]
  · simp only [B, k1', smul_vecMulVec, vecMulVec_smul]; module
  · simp only [B, k2', add_vecMulVec, vecMulVec_add]; module
  · rw [hB, sq_t]
  · rw [hB, sq_idem ((k3 u hu).1 s)]
  · rw [hB, sq_mv]
    have h0 : K s u ⬝ᵥ u = 0 := by
      have h := y_self H u
      have h' : j u u *ᵥ K s u = K s u := by
        rw [(k3 u hu).2.2, sum_mulVec, Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
        · rw [sq_mv, (k3 u hu).1 s, one_smul]
        · intro t _ hts
          rw [sq_mv, (k3 u hu).2.1 t s hts, zero_smul]
      rw [← h', mv_symm (y_symm H u), h, dotProduct_zero]
    rw [h0, zero_smul]
  · rw [hB, sq_tr, (k3 u hu).1 s]
  · rw [hB, hB, mul_sq, sq_mv, (k3 u hu).2.1 s t hst, zero_smul, zv]
  · rw [(k3 u hu).2.2]
    exact Finset.sum_congr rfl fun s _ => (hB s u).symm

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro hA hB S hS hp ht
  obtain ⟨u, v, hu, hv, e1, e2⟩ := hA S hS hp ht
  have hbl := fun w hw e3 => hB S hS hp ht u v w hu hv hw e1 e3 e2
  obtain ⟨J, H, hJ⟩ := sys_of S hS hp
  simp only [← hJ] at hbl
  obtain ⟨K, k1, k2, k3⟩ := y_fields3 H (fun x hx => by rw [hJ]; exact ht x hx) hu hbl
  obtain ⟨B, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := glue H K k1 k2 k3
  exact ⟨B, b1, b2, b3, b4, b5, b6, b7, b8, fun u hu => by rw [← hJ, b9 u hu]⟩

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
