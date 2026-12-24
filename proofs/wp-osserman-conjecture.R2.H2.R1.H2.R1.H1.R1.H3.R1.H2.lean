import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-
Rank-two splitting of an algebraic curvature tensor S on R^8 whose Jacobi operators J(u) are
projections of rank 2 on the unit sphere. Write E(u) for the image of J(u).
* Polarization of J(u)^2 = |u|^2 J(u) and the Bianchi identity give a dichotomy at every unit u:
  the planes E(v), for v in E(u), all agree, or span(u, E(u)) is closed under E.
* The second shape everywhere would split R^8 into orthogonal blocks of dimension 3.
* At a point u of the first shape with E(u) = <v, v'> and E(v) = <u, w>, the columns J(u,b) v and
  J(u,b) v' for b orthogonal to u and w, with one global sign, give two linear orthogonal fields.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H2

open Matrix
open scoped BigOperators

variable {n : ℕ}

/-- Symmetric projections. -/
def Pr (Q : Matrix (Fin n) (Fin n) ℝ) : Prop := Qᵀ = Q ∧ Q * Q = Q

/-- The rank-one matrix p p^T. -/
def sq (p : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := vecMulVec p p

lemma sq_mv (p x : Fin n → ℝ) : sq p *ᵥ x = (p ⬝ᵥ x) • p := by
  ext i
  simp only [sq, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma sq_t (p : Fin n → ℝ) : (sq p)ᵀ = sq p := by
  ext i j; simp [sq, vecMulVec_apply, mul_comm]

lemma sq_tr (p : Fin n → ℝ) : (sq p).trace = p ⬝ᵥ p := by
  simp [sq, Matrix.trace, vecMulVec_apply, dotProduct]

lemma sq_smul (c : ℝ) (p : Fin n → ℝ) : sq (c • p) = (c * c) • sq p := by
  ext i j; simp [sq, vecMulVec_apply]; ring

lemma mul_sq (Q : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    Q * sq p = vecMulVec (Q *ᵥ p) p := by
  rw [sq, mul_vecMulVec]

lemma mv_symm {Q : Matrix (Fin n) (Fin n) ℝ} (h : Qᵀ = Q) (x y : Fin n → ℝ) :
    (Q *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Q *ᵥ y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h]

lemma sq_mul {Q : Matrix (Fin n) (Fin n) ℝ} (h : Qᵀ = Q) (p : Fin n → ℝ) :
    sq p * Q = vecMulVec p (Q *ᵥ p) := by
  rw [sq, vecMulVec_mul, ← mulVec_transpose, h]

lemma vz (p : Fin n → ℝ) : vecMulVec p (0 : Fin n → ℝ) = 0 := by ext; simp [vecMulVec_apply]
lemma zv (p : Fin n → ℝ) : vecMulVec (0 : Fin n → ℝ) p = 0 := by ext; simp [vecMulVec_apply]

lemma sq_idem {p : Fin n → ℝ} (hp : p ⬝ᵥ p = 1) : sq p * sq p = sq p := by
  rw [mul_sq, sq_mv, hp, one_smul]; rfl

lemma dz {x : Fin n → ℝ} (h : x ⬝ᵥ x = 0) : x = 0 := dotProduct_self_eq_zero.1 h

lemma mat_ext {A B : Matrix (Fin n) (Fin n) ℝ} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa using this

lemma sym_sq_zero {C : Matrix (Fin n) (Fin n) ℝ} (h : Cᵀ = C) {x : Fin n → ℝ}
    (h2 : C *ᵥ (C *ᵥ x) = 0) : C *ᵥ x = 0 := by
  apply dz
  rw [mv_symm h, h2, dotProduct_zero]

lemma pr_add {Q : Matrix (Fin n) (Fin n) ℝ} (h : Pr Q) {p : Fin n → ℝ} (hp : p ⬝ᵥ p = 1)
    (hq : Q *ᵥ p = 0) : Pr (Q + sq p) ∧ (Q + sq p).trace = Q.trace + 1 := by
  refine ⟨⟨by rw [transpose_add, h.1, sq_t], ?_⟩, by rw [trace_add, sq_tr, hp]⟩
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h.2, mul_sq, sq_mul h.1, hq, vz, zv,
    sq_idem hp]
  simp

lemma pr_sub {Q : Matrix (Fin n) (Fin n) ℝ} (h : Pr Q) {p : Fin n → ℝ} (hp : p ⬝ᵥ p = 1)
    (hq : Q *ᵥ p = p) : Pr (Q - sq p) ∧ (Q - sq p).trace = Q.trace - 1 := by
  refine ⟨⟨by rw [transpose_sub, h.1, sq_t], ?_⟩, by rw [trace_sub, sq_tr, hp]⟩
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h.2, mul_sq, sq_mul h.1, hq,
    sq_idem hp]
  simp [sq]

lemma pr_trace {Q : Matrix (Fin n) (Fin n) ℝ} (h : Pr Q) : 0 ≤ Q.trace := by
  rw [OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1.trace_sq h.1 h.2]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

lemma pr_zero {Q : Matrix (Fin n) (Fin n) ℝ} (h : Pr Q) (ht : Q.trace = 0) : Q = 0 :=
  OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1.eq_zero_of_proj_trace_zero h.1 h.2 ht

lemma pr_compl {Q : Matrix (Fin n) (Fin n) ℝ} (h : Pr Q) :
    Pr (1 - Q) ∧ (1 - Q).trace = n - Q.trace := by
  refine ⟨⟨by rw [transpose_sub, h.1, transpose_one], ?_⟩, by
    rw [trace_sub, trace_one, Fintype.card_fin]⟩
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h.2]; simp

/-- A symmetric projection of nonzero trace fixes a unit vector. -/
lemma pr_unit {Q : Matrix (Fin n) (Fin n) ℝ} (h : Pr Q) (ht : Q.trace ≠ 0) :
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
lemma pr_two {Q : Matrix (Fin n) (Fin n) ℝ} (h : Pr Q) (ht : Q.trace = 2) {v w : Fin n → ℝ}
    (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0) (h1 : Q *ᵥ v = v) (h2 : Q *ᵥ w = w) :
    Q = sq v + sq w := by
  have a := pr_sub h hv h1
  have b := pr_sub a.1 hw (by rw [sub_mulVec, h2, sq_mv, hvw, zero_smul, sub_zero])
  have c := pr_zero b.1 (by rw [b.2, a.2, ht]; norm_num)
  rw [sub_sub, sub_eq_zero] at c
  exact c

/-- Rank two with one known fixed vector. -/
lemma pr_one {Q : Matrix (Fin n) (Fin n) ℝ} (h : Pr Q) (ht : Q.trace = 2) {v : Fin n → ℝ}
    (hv : v ⬝ᵥ v = 1) (h1 : Q *ᵥ v = v) :
    ∃ w : Fin n → ℝ, w ⬝ᵥ w = 1 ∧ v ⬝ᵥ w = 0 ∧ Q = sq v + sq w := by
  have a := pr_sub h hv h1
  obtain ⟨w, hw, hw'⟩ := pr_unit a.1 (by rw [a.2, ht]; norm_num)
  have h0 : (Q - sq v) *ᵥ v = 0 := by rw [sub_mulVec, h1, sq_mv, hv, one_smul, sub_self]
  have hvw : v ⬝ᵥ w = 0 := by rw [← hw', ← mv_symm a.1.1, h0, zero_dotProduct]
  refine ⟨w, hw, hvw, pr_two h ht hv hw hvw h1 ?_⟩
  rw [sub_mulVec, sq_mv, hvw, zero_smul, sub_zero] at hw'
  exact hw'

/-- Polarized Jacobi operators that are multiples of projections. -/
structure Sys (j : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop where
  comm : ∀ x y, j x y = j y x
  smul : ∀ (r : ℝ) x y, j (r • x) y = r • j x y
  add : ∀ x y z, j (x + y) z = j x z + j y z
  symm : ∀ x, (j x x)ᵀ = j x x
  proj : ∀ x, j x x * j x x = (x ⬝ᵥ x) • j x x
  self : ∀ x, j x x *ᵥ x = 0
  pair : ∀ x y, (j x x *ᵥ y) ⬝ᵥ y = (j y y *ᵥ x) ⬝ᵥ x

namespace Sys

variable {j : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (H : Sys j)
include H

lemma smul_r (r : ℝ) (x y : Fin n → ℝ) : j x (r • y) = r • j x y := by
  rw [H.comm, H.smul, H.comm]

lemma add_r (x y z : Fin n → ℝ) : j x (y + z) = j x y + j x z := by
  rw [H.comm, H.add, H.comm y, H.comm z]

lemma exp2 (x y : Fin n → ℝ) : j (x + y) (x + y) = j x x + (2 : ℝ) • j x y + j y y := by
  rw [H.add, H.add_r, H.add_r, H.comm y x, two_smul]; abel

lemma exp3 (x y : Fin n → ℝ) :
    j (x + (-1 : ℝ) • y) (x + (-1 : ℝ) • y) = j x x - (2 : ℝ) • j x y + j y y := by
  rw [H.exp2, H.smul_r, H.smul_r, H.smul]; module

lemma symm2 (x y : Fin n → ℝ) : (j x y)ᵀ = j x y := by
  have h := H.symm (x + y)
  rw [H.exp2, transpose_add, transpose_add, H.symm, H.symm, transpose_smul] at h
  have h2 : (2 : ℝ) • (j x y)ᵀ = (2 : ℝ) • j x y := by simpa using h
  exact smul_right_injective _ (two_ne_zero) h2

lemma P2 {x y : Fin n → ℝ} (h : x ⬝ᵥ y = 0) :
    j x x * j y y + j y y * j x x + (4 : ℝ) • (j x y * j x y) =
      (x ⬝ᵥ x) • j y y + (y ⬝ᵥ y) • j x x := by
  have h1 := H.proj (x + y)
  have h2 := H.proj (x + (-1 : ℝ) • y)
  have hx := H.proj x
  have hy := H.proj y
  have h' : y ⬝ᵥ x = 0 := by rw [dotProduct_comm, h]
  rw [H.exp2] at h1
  rw [H.exp3] at h2
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, h, h', smul_eq_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_smul, hx, hy] at h1 h2
  linear_combination (norm := module) (1 / 2 : ℝ) • h1 + (1 / 2 : ℝ) • h2

lemma E1 {x y : Fin n → ℝ} (h : x ⬝ᵥ y = 0) :
    j x x * j x y + j x y * j x x + (j y y * j x y + j x y * j y y) =
      (x ⬝ᵥ x + y ⬝ᵥ y) • j x y := by
  have h1 := H.proj (x + y)
  have h2 := H.proj (x + (-1 : ℝ) • y)
  have hx := H.proj x
  have hy := H.proj y
  have h' : y ⬝ᵥ x = 0 := by rw [dotProduct_comm, h]
  rw [H.exp2] at h1
  rw [H.exp3] at h2
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, h, h', smul_eq_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_smul, hx, hy] at h1 h2
  linear_combination (norm := module) (1 / 4 : ℝ) • h1 - (1 / 4 : ℝ) • h2

lemma P1 {x y : Fin n → ℝ} (h : x ⬝ᵥ y = 0) :
    j x x * j x y + j x y * j x x = (x ⬝ᵥ x) • j x y := by
  have h1 := H.E1 h
  have h2 := H.E1 (x := x) (y := (2 : ℝ) • y) (by rw [dotProduct_smul, h, smul_zero])
  simp only [H.smul_r, H.smul, Matrix.smul_mul, Matrix.mul_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul] at h2
  linear_combination (norm := module) (4 / 3 : ℝ) • h1 - (1 / 6 : ℝ) • h2

lemma P1v {x y : Fin n → ℝ} (h : x ⬝ᵥ y = 0) (z : Fin n → ℝ) :
    j x x *ᵥ (j x y *ᵥ z) + j x y *ᵥ (j x x *ᵥ z) = (x ⬝ᵥ x) • (j x y *ᵥ z) := by
  have := congrArg (fun M => M *ᵥ z) (H.P1 h)
  simpa only [add_mulVec, mulVec_mulVec, smul_mulVec] using this

lemma P2v {x y : Fin n → ℝ} (h : x ⬝ᵥ y = 0) (z : Fin n → ℝ) :
    j x x *ᵥ (j y y *ᵥ z) + j y y *ᵥ (j x x *ᵥ z) + (4 : ℝ) • (j x y *ᵥ (j x y *ᵥ z)) =
      (x ⬝ᵥ x) • (j y y *ᵥ z) + (y ⬝ᵥ y) • (j x x *ᵥ z) := by
  have := congrArg (fun M => M *ᵥ z) (H.P2 h)
  simpa only [add_mulVec, mulVec_mulVec, smul_mulVec] using this

lemma P3 (x y : Fin n → ℝ) : j x x *ᵥ y + (2 : ℝ) • (j x y *ᵥ x) = 0 := by
  have h1 := H.self (x + y)
  have h2 := H.self (x + (-1 : ℝ) • y)
  have hx := H.self x
  have hy := H.self y
  rw [H.exp2] at h1
  rw [H.exp3] at h2
  simp only [mulVec_add, add_mulVec, sub_mulVec, mulVec_smul, smul_mulVec, hx, hy] at h1 h2
  linear_combination (norm := module) (1 / 2 : ℝ) • h1 - (1 / 2 : ℝ) • h2

lemma cyc (x y z : Fin n → ℝ) : j x y *ᵥ z + j x z *ᵥ y + j y z *ᵥ x = 0 := by
  have h1 := H.P3 (y + z) x
  have h2 := H.P3 y x
  have h3 := H.P3 z x
  rw [H.exp2, H.add] at h1
  simp only [mulVec_add, add_mulVec, smul_mulVec] at h1
  rw [H.comm x y, H.comm x z]
  linear_combination (norm := module) (1 / 2 : ℝ) • h1 - (1 / 2 : ℝ) • h2 -
    (1 / 2 : ℝ) • h3

lemma P4 {x y b : Fin n → ℝ} (h1 : x ⬝ᵥ b = 0) (h2 : y ⬝ᵥ b = 0) (h3 : x ⬝ᵥ y = 0)
    (h4 : j x y = 0) : j x b * j y b + j y b * j x b = 0 := by
  have a := H.P2 (x := x + y) (y := b) (by rw [add_dotProduct, h1, h2, add_zero])
  have b1 := H.P2 h1
  have b2 := H.P2 h2
  have h3' : y ⬝ᵥ x = 0 := by rw [dotProduct_comm, h3]
  rw [H.exp2, h4, smul_zero, add_zero, H.add] at a
  simp only [dotProduct_add, add_dotProduct, h3, h3', Matrix.mul_add, Matrix.add_mul] at a
  linear_combination (norm := module) (1 / 4 : ℝ) • a - (1 / 4 : ℝ) • b1 -
    (1 / 4 : ℝ) • b2

lemma pr {x : Fin n → ℝ} (h : x ⬝ᵥ x = 1) : Pr (j x x) :=
  ⟨H.symm x, by rw [H.proj, h, one_smul]⟩

lemma nrm (x y : Fin n → ℝ) :
    (j x x *ᵥ y) ⬝ᵥ (j x x *ᵥ y) = (x ⬝ᵥ x) * ((j x x *ᵥ y) ⬝ᵥ y) := by
  rw [mv_symm (H.symm x), mulVec_mulVec, H.proj, smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_comm y]

lemma dual0 {x y : Fin n → ℝ} (h : j x x *ᵥ y = 0) : j y y *ᵥ x = 0 := by
  apply dz
  rw [H.nrm, ← H.pair, h, zero_dotProduct, mul_zero]

lemma dual1 {x y : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (h : j x x *ᵥ y = y) :
    j y y *ᵥ x = x := by
  have a : (j y y *ᵥ x) ⬝ᵥ x = 1 := by rw [← H.pair, h, hy]
  have b := H.nrm y x
  rw [hy, a] at b
  have c : (j y y *ᵥ x - x) ⬝ᵥ (j y y *ᵥ x - x) = 0 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, b, dotProduct_comm x, a, hx]; norm_num
  exact sub_eq_zero.1 (dz c)

end Sys


namespace Sys

variable {j : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (H : Sys j)
include H

/-- The angle between the planes E(v) and E(u) is 0 or a right angle. -/
lemma half {u v v' w : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hv' : v' ⬝ᵥ v' = 1)
    (hw : w ⬝ᵥ w = 1) (huv : u ⬝ᵥ v = 0) (huv' : u ⬝ᵥ v' = 0) (hvv' : v ⬝ᵥ v' = 0)
    (huw : u ⬝ᵥ w = 0) (hvw : v ⬝ᵥ w = 0)
    (h1 : j u u = sq v + sq v') (h2 : j v v = sq u + sq w) :
    (w ⬝ᵥ v' = 0 ∧ ∃ σ : ℝ, σ * σ = 1 ∧ (2 : ℝ) • (j u v *ᵥ v') = σ • w) ∨
      (w ⬝ᵥ v') * (w ⬝ᵥ v') = 1 := by
  have c1 : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv]
  have c2 : v' ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv']
  have c3 : v' ⬝ᵥ v = 0 := by rw [dotProduct_comm, hvv']
  have c4 : w ⬝ᵥ u = 0 := by rw [dotProduct_comm, huw]
  have c5 : w ⬝ᵥ v = 0 := by rw [dotProduct_comm, hvw]
  have c6 : v' ⬝ᵥ w = w ⬝ᵥ v' := dotProduct_comm _ _
  set α := w ⬝ᵥ v' with hα
  have mu : ∀ x, j u u *ᵥ x = (v ⬝ᵥ x) • v + (v' ⬝ᵥ x) • v' := fun x => by
    rw [h1, add_mulVec, sq_mv, sq_mv]
  have mv : ∀ x, j v v *ᵥ x = (u ⬝ᵥ x) • u + (w ⬝ᵥ x) • w := fun x => by
    rw [h2, add_mulVec, sq_mv, sq_mv]
  set y := (2 : ℝ) • (j u v *ᵥ v') with hy
  set z := (2 : ℝ) • (j u v *ᵥ w) with hz
  have eu : (2 : ℝ) • (j u v *ᵥ u) = -v := by
    have h := H.P3 u v
    rw [mu, hv, c3, zero_smul, one_smul, add_zero] at h
    exact (neg_eq_of_add_eq_zero_right h).symm
  have ev : (2 : ℝ) • (j u v *ᵥ v) = -u := by
    have h := H.P3 v u
    rw [mv, hu, c4, zero_smul, one_smul, add_zero, H.comm] at h
    exact (neg_eq_of_add_eq_zero_right h).symm
  have sy : ∀ a b, (j u v *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (j u v *ᵥ b) := mv_symm (H.symm2 u v)
  have p1 := H.P1v huv v'
  have p1w := H.P1v huv w
  have p2 := H.P1v c1 v'
  rw [H.comm v u] at p2
  have hyu : u ⬝ᵥ y = 0 := by
    rw [hy, dotProduct_smul, ← sy, ← smul_dotProduct, eu, neg_dotProduct, hvv', neg_zero]
  have hzv : v ⬝ᵥ z = 0 := by
    rw [hz, dotProduct_smul, ← sy, ← smul_dotProduct, ev, neg_dotProduct, huw, neg_zero]
  have hσ : v' ⬝ᵥ z = w ⬝ᵥ y := by
    rw [hz, hy, dotProduct_smul, dotProduct_smul, ← sy, dotProduct_comm]
  set σ := w ⬝ᵥ y with hσd
  -- J(u) y = 0
  have e2 : j u u *ᵥ y = 0 := by
    rw [mu v', hvv', hv', zero_smul, zero_add, one_smul, hu, one_smul] at p1
    rw [hy, mulVec_smul]
    have : j u u *ᵥ (j u v *ᵥ v') = 0 := by simpa using p1
    rw [this, smul_zero]
  have e1 : y = σ • w + α • z := by
    rw [mv v', huv', zero_smul, zero_add, hv, one_smul, mulVec_smul] at p2
    have : (2 : ℝ) • (j v v *ᵥ (j u v *ᵥ v')) + α • z = y := by
      rw [← hα] at p2
      rw [hz, hy]; linear_combination (norm := module) (2 : ℝ) • p2
    rw [← mulVec_smul, ← hy, mv, hyu, zero_smul, zero_add] at this
    exact this.symm
  have e3 : z = σ • v' + α • y := by
    rw [mu w, hvw, zero_smul, zero_add, hu, one_smul, mulVec_smul, c6] at p1w
    have : (2 : ℝ) • (j u u *ᵥ (j u v *ᵥ w)) + α • y = z := by
      rw [hz, hy]; linear_combination (norm := module) (2 : ℝ) • p1w
    rw [← mulVec_smul, ← hz, mu, hzv, zero_smul, zero_add, hσ] at this
    exact this.symm
  have hyv' : v' ⬝ᵥ y = 0 := by
    have h : (j u u *ᵥ v') ⬝ᵥ y = 0 := by rw [mv_symm (H.symm u), e2, dotProduct_zero]
    rwa [mu, hvv', hv', zero_smul, zero_add, one_smul] at h
  have hασ : α * σ = 0 := by
    have h := congrArg (fun x => v' ⬝ᵥ x) e1
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hyv', hσ, c6] at h
    linarith
  have hyy : y ⬝ᵥ y = 1 - α * α := by
    have h := congrArg (fun x => v' ⬝ᵥ x) (H.P2v huv v')
    simp only [mu, mv, hvv', hv', huv', hu, hv, hvw, c6, zero_smul, zero_add, one_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul, ← hα] at h
    rw [hy, smul_dotProduct, dotProduct_smul, sy, smul_eq_mul, smul_eq_mul]
    linarith
  rcases mul_eq_zero.1 hασ with h0 | h0
  · left
    refine ⟨h0, σ, ?_, by rw [e1, h0, zero_smul, add_zero]⟩
    rw [h0, zero_smul, add_zero] at e1
    rw [e1, h0, smul_dotProduct, dotProduct_smul, hw] at hyy
    simpa using hyy
  · right
    rw [h0, zero_smul, zero_add] at e1 e3
    have h : y = (α * α) • y := by
      conv_lhs => rw [e1, e3, smul_smul]
    have h' := congrArg (fun x => x ⬝ᵥ y) h
    simp only [smul_dotProduct, smul_eq_mul, hyy] at h'
    nlinarith [sq_nonneg (1 - α * α)]

/-- Two possible local shapes at a unit vector u. -/
lemma dich (tr : ∀ x, x ⬝ᵥ x = 1 → (j x x).trace = 2) {u v v' : Fin n → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hv' : v' ⬝ᵥ v' = 1) (hvv' : v ⬝ᵥ v' = 0)
    (h1 : j u u = sq v + sq v') :
    (∃ w, w ⬝ᵥ w = 1 ∧ u ⬝ᵥ w = 0 ∧ j v v = sq u + sq w ∧ j v' v' = sq u + sq w) ∨
      (j v v = sq u + sq v' ∧ j v' v' = sq u + sq v) := by
  have c3 : v' ⬝ᵥ v = 0 := by rw [dotProduct_comm, hvv']
  have m1 : j u u *ᵥ v = v := by
    rw [h1, add_mulVec, sq_mv, sq_mv, hv, c3, one_smul, zero_smul, add_zero]
  have m2 : j u u *ᵥ v' = v' := by
    rw [h1, add_mulVec, sq_mv, sq_mv, hv', hvv', one_smul, zero_smul, zero_add]
  have fx : ∀ {x y : Fin n → ℝ}, x ⬝ᵥ x = 1 → j x x *ᵥ y = y → x ⬝ᵥ y = 0 := by
    intro x y _ h
    rw [← h, ← mv_symm (H.symm x), H.self, zero_dotProduct]
  have huv := fx hu m1
  have huv' := fx hu m2
  have d1 := H.dual1 hu hv m1
  have d2 := H.dual1 hu hv' m2
  obtain ⟨w, hw, huw, h2⟩ := pr_one (H.pr hv) (tr v hv) hu d1
  obtain ⟨w', hw', huw', h2'⟩ := pr_one (H.pr hv') (tr v' hv') hu d2
  have c4 : w ⬝ᵥ u = 0 := by rw [dotProduct_comm, huw]
  have c4' : w' ⬝ᵥ u = 0 := by rw [dotProduct_comm, huw']
  have hvw : v ⬝ᵥ w = 0 := fx hv (by
    rw [h2, add_mulVec, sq_mv, sq_mv, huw, hw, zero_smul, one_smul, zero_add])
  have hvw' : v' ⬝ᵥ w' = 0 := fx hv' (by
    rw [h2', add_mulVec, sq_mv, sq_mv, huw', hw', zero_smul, one_smul, zero_add])
  have pp : (w ⬝ᵥ v') * (w ⬝ᵥ v') = (w' ⬝ᵥ v) * (w' ⬝ᵥ v) := by
    have h := H.pair v v'
    rw [h2, h2', add_mulVec, add_mulVec, sq_mv, sq_mv, sq_mv, sq_mv, huv', huv] at h
    simpa using h
  rcases H.half hu hv hv' hw huv huv' hvv' huw hvw h1 h2 with ⟨a0, σ, hσ, hy⟩ | hα
  · rcases H.half hu hv' hv hw' huv' huv c3 huw' hvw' (by rw [h1, add_comm]) h2' with
      ⟨a0', σ', hσ', hy'⟩ | hα'
    · left
      refine ⟨w, hw, huw, h2, ?_⟩
      have hM : j v v' *ᵥ u = 0 := by
        apply sym_sq_zero (H.symm2 v v')
        have h := H.P2v hvv' u
        rw [d1, d2, d1, hv, hv', one_smul] at h
        have h4 : (4 : ℝ) • (j v v' *ᵥ (j v v' *ᵥ u)) = 0 := by
          simpa using h
        exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
      have hc := H.cyc u v v'
      rw [hM, add_zero] at hc
      have hs : σ • w + σ' • w' = 0 := by
        rw [← hy, ← hy', ← smul_add, hc, smul_zero]
      have hw'' : w' = (-(σ' * σ)) • w := by
        have : w' = (σ' * σ') • w' := by rw [hσ', one_smul]
        rw [this, ← smul_smul, eq_neg_of_add_eq_zero_right hs, smul_neg, smul_smul, neg_smul]
      rw [h2', hw'', sq_smul]
      have : -(σ' * σ) * -(σ' * σ) = (σ' * σ') * (σ * σ) := by ring
      rw [this, hσ, hσ', one_mul, one_smul]
    · rw [← pp, a0] at hα'; norm_num at hα'
  · right
    have key : ∀ {a b : Fin n → ℝ}, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → (a ⬝ᵥ b) * (a ⬝ᵥ b) = 1 →
        sq a = sq b := by
      intro a b ha hb hab
      have : a = (a ⬝ᵥ b) • b := by
        rw [← sub_eq_zero]
        apply dz
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, ha, hb,
          smul_eq_mul, dotProduct_comm b a]
        linarith
      conv_lhs => rw [this, sq_smul, hab, one_smul]
    rw [pp] at hα
    exact ⟨by rw [h2, key hw hv' (by rw [pp, hα])], by rw [h2', key hw' hv hα]⟩

/-- In dimension 8 the second shape cannot occur everywhere. -/
lemma exists_quat (hn : (n : ℝ) = 8) (tr : ∀ x, x ⬝ᵥ x = 1 → (j x x).trace = 2) :
    ∃ u v v' w : Fin n → ℝ, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ v' ⬝ᵥ v' = 1 ∧ v ⬝ᵥ v' = 0 ∧
      w ⬝ᵥ w = 1 ∧ u ⬝ᵥ w = 0 ∧ j u u = sq v + sq v' ∧ j v v = sq u + sq w ∧
      j v' v' = sq u + sq w := by
  by_contra hno
  have step : ∀ Q : Matrix (Fin n) (Fin n) ℝ, Pr Q → Q.trace < 8 →
      (∀ z, Q *ᵥ z = 0 → j z z * Q = 0) →
      ∃ Q' : Matrix (Fin n) (Fin n) ℝ, Pr Q' ∧ Q'.trace = Q.trace + 3 ∧
        ∀ z, Q' *ᵥ z = 0 → j z z * Q' = 0 := by
    intro Q hQ ht hz
    have hc := pr_compl hQ
    obtain ⟨u, hu, hu1⟩ := pr_unit hc.1 (by rw [hc.2, hn]; linarith)
    have hQu : Q *ᵥ u = 0 := by
      rw [sub_mulVec, one_mulVec] at hu1
      simpa using hu1
    obtain ⟨v, hv, hv1⟩ := pr_unit (H.pr hu) (by rw [tr u hu]; norm_num)
    obtain ⟨v', hv', hvv', h1⟩ := pr_one (H.pr hu) (tr u hu) hv hv1
    rcases H.dich tr hu hv hv' hvv' h1 with ⟨w, hw, huw, h2, h3⟩ | ⟨h2, h3⟩
    · exact absurd (hno ⟨u, v, v', w, hu, hv, hv', hvv', hw, huw, h1, h2, h3⟩) id
    · have hv1' : j u u *ᵥ v' = v' := by
        rw [h1, add_mulVec, sq_mv, sq_mv, hv', hvv', one_smul, zero_smul, zero_add]
      have hQj : Q * j u u = 0 := by
        have h := congrArg Matrix.transpose (hz u hQu)
        rwa [transpose_mul, H.symm, hQ.1, transpose_zero] at h
      have k : ∀ {x}, j u u *ᵥ x = x → Q *ᵥ x = 0 := fun {x} hx => by
        rw [← hx, mulVec_mulVec, hQj, zero_mulVec]
      have k' : ∀ {x}, j u u *ᵥ x = x → u ⬝ᵥ x = 0 := fun {x} hx => by
        rw [← hx, ← mv_symm (H.symm u), H.self, zero_dotProduct]
      have a1 := pr_add hQ hu hQu
      have a2 := pr_add a1.1 hv (by rw [add_mulVec, k hv1, sq_mv, k' hv1, zero_smul, add_zero])
      have a3 := pr_add a2.1 hv' (by
        rw [add_mulVec, add_mulVec, k hv1', sq_mv, sq_mv, k' hv1', hvv', zero_smul, zero_smul,
          add_zero, add_zero])
      refine ⟨_, a3.1, by rw [a3.2, a2.2, a1.2]; ring, fun z hz' => ?_⟩
      have r : ∀ {x : Fin n → ℝ}, x ⬝ᵥ x = 1 → (Q + sq u + sq v + sq v') *ᵥ x = x →
          x ⬝ᵥ z = 0 := fun {x} _ hx => by
        rw [← hx, mv_symm a3.1.1, hz', dotProduct_zero]
      have c1 : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, k' hv1]
      have c2 : v' ⬝ᵥ u = 0 := by rw [dotProduct_comm, k' hv1']
      have c3 : v' ⬝ᵥ v = 0 := by rw [dotProduct_comm, hvv']
      have ru := r hu (by simp [add_mulVec, sq_mv, hQu, hu, c1, c2])
      have rv := r hv (by simp [add_mulVec, sq_mv, k hv1, k' hv1, hv, c3])
      have rv' := r hv' (by simp [add_mulVec, sq_mv, k hv1', k' hv1', hv', hvv'])
      have hQz : Q *ᵥ z = 0 := by
        simpa [add_mulVec, sq_mv, ru, rv, rv'] using hz'
      have q1 : j z z *ᵥ u = 0 := H.dual0 (by simp [h1, add_mulVec, sq_mv, rv, rv'])
      have q2 : j z z *ᵥ v = 0 := H.dual0 (by simp [h2, add_mulVec, sq_mv, ru, rv'])
      have q3 : j z z *ᵥ v' = 0 := H.dual0 (by simp [h3, add_mulVec, sq_mv, ru, rv])
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, hz z hQz, mul_sq, mul_sq, mul_sq, q1,
        q2, q3, zv, zv, zv]
      simp
  obtain ⟨Q1, p1, t1, z1⟩ := step 0 ⟨by simp, by simp⟩ (by simp) (fun z _ => by simp)
  rw [trace_zero] at t1
  obtain ⟨Q2, p2, t2, z2⟩ := step Q1 p1 (by rw [t1]; norm_num) z1
  obtain ⟨Q3, p3, t3, z3⟩ := step Q2 p2 (by rw [t2, t1]; norm_num) z2
  have h := pr_trace (pr_compl p3).1
  rw [(pr_compl p3).2, t3, t2, t1, hn] at h
  norm_num at h

end Sys


namespace Sys

variable {j : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (H : Sys j)
include H

lemma col {x p b : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) (hxb : x ⬝ᵥ b = 0) (hp : j x x *ᵥ p = p)
    (hb : j b b *ᵥ p = 0) :
    j x x *ᵥ ((2 : ℝ) • (j x b *ᵥ p)) = 0 ∧
    j b b *ᵥ ((2 : ℝ) • (j x b *ᵥ p)) = (b ⬝ᵥ b) • ((2 : ℝ) • (j x b *ᵥ p)) ∧
    (2 : ℝ) • (j x b *ᵥ ((2 : ℝ) • (j x b *ᵥ p))) = (b ⬝ᵥ b) • p := by
  have a1 := H.P1v hxb p
  have a2 := H.P1v (x := b) (y := x) (by rw [dotProduct_comm, hxb]) p
  have a3 := H.P2v hxb p
  rw [hp, hx, one_smul] at a1
  rw [hb, mulVec_zero, add_zero, H.comm b x] at a2
  rw [hp, hb, mulVec_zero, hx, smul_zero] at a3
  refine ⟨?_, ?_, ?_⟩
  · rw [mulVec_smul]
    linear_combination (norm := module) (2 : ℝ) • a1
  · rw [mulVec_smul, a2]; module
  · rw [mulVec_smul]
    linear_combination (norm := module) a3

lemma colip {x p q b : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) (hxb : x ⬝ᵥ b = 0) (hq : j x x *ᵥ q = q)
    (hb : j b b *ᵥ q = 0) :
    ((2 : ℝ) • (j x b *ᵥ p)) ⬝ᵥ ((2 : ℝ) • (j x b *ᵥ q)) = (b ⬝ᵥ b) * (p ⬝ᵥ q) := by
  have h := (H.col hx hxb hq hb).2.2
  rw [smul_dotProduct, mv_symm (H.symm2 x b), ← dotProduct_smul, h, dotProduct_smul, smul_eq_mul]

/-- A global sign relates the two families of columns. -/
lemma sgn (tr : ∀ x, x ⬝ᵥ x = 1 → (j x x).trace = 2) {u v v' w : Fin n → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hv' : v' ⬝ᵥ v' = 1) (hw : w ⬝ᵥ w = 1)
    (hvv' : v ⬝ᵥ v' = 0) (huw : u ⬝ᵥ w = 0) (huv : j u u *ᵥ v = v) (huv' : j u u *ᵥ v' = v')
    (hwv : j w w *ᵥ v = v) (h0 : j u w = 0)
    (kv : ∀ b, u ⬝ᵥ b = 0 → w ⬝ᵥ b = 0 → j b b *ᵥ v = 0)
    (kv' : ∀ b, u ⬝ᵥ b = 0 → w ⬝ᵥ b = 0 → j b b *ᵥ v' = 0) :
    ∃ δ : ℝ, δ * δ = 1 ∧ ∀ b, u ⬝ᵥ b = 0 → w ⬝ᵥ b = 0 →
      (2 : ℝ) • (j w b *ᵥ v) = (-δ) • ((2 : ℝ) • (j u b *ᵥ v')) := by
  have unit : ∀ b, u ⬝ᵥ b = 0 → w ⬝ᵥ b = 0 → b ⬝ᵥ b = 1 →
      j w b *ᵥ v = j u b *ᵥ v' ∨ j w b *ᵥ v = -(j u b *ᵥ v') := by
    intro b hub hwb hb
    obtain ⟨f1, f2, f3⟩ := H.col hu hub huv (kv b hub hwb)
    obtain ⟨f1', f2', f3'⟩ := H.col hu hub huv' (kv' b hub hwb)
    obtain ⟨g1, g2, g3⟩ := H.col hw hwb hwv (kv b hub hwb)
    have n1 := H.colip (p := v) hu hub huv (kv b hub hwb)
    have n2 := H.colip (p := v') hu hub huv' (kv' b hub hwb)
    have n3 := H.colip (p := v) hu hub huv' (kv' b hub hwb)
    have n4 := H.colip (p := v) hw hwb hwv (kv b hub hwb)
    set f := (2 : ℝ) • (j u b *ᵥ v) with hf
    set f' := (2 : ℝ) • (j u b *ᵥ v') with hf'
    set g := (2 : ℝ) • (j w b *ᵥ v) with hg
    rw [hb] at n1 n2 n3 n4 f2 f2' g2
    simp only [hv, hv', hvv', one_mul, mul_zero, one_smul] at n1 n2 n3 n4 f2 f2' g2
    have hfg : f ⬝ᵥ g = 0 := by
      have e1 : v ⬝ᵥ (j u b *ᵥ (j w b *ᵥ v)) = (j u b *ᵥ v) ⬝ᵥ (j w b *ᵥ v) :=
        (mv_symm (H.symm2 u b) _ _).symm
      have e2 : v ⬝ᵥ (j w b *ᵥ (j u b *ᵥ v)) = (j u b *ᵥ v) ⬝ᵥ (j w b *ᵥ v) := by
        rw [← mv_symm (H.symm2 w b), dotProduct_comm]
      have ac' := congrArg (fun M => v ⬝ᵥ (M *ᵥ v)) (H.P4 hub hwb huw h0)
      simp only [add_mulVec, ← mulVec_mulVec, dotProduct_add, zero_mulVec, dotProduct_zero, e1,
        e2] at ac'
      rw [hf, hg, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      linarith
    have hJ := pr_two (H.pr hb) (tr b hb) n1 n2 n3 f2 f2'
    have hgf : g = (f' ⬝ᵥ g) • f' := by
      conv_lhs => rw [← g2, hJ, add_mulVec, sq_mv, sq_mv, hfg, zero_smul, zero_add]
    have hc : (f' ⬝ᵥ g) * (f' ⬝ᵥ g) = 1 := by
      rw [← smul_eq_mul, ← smul_dotProduct (f' ⬝ᵥ g) f' g, ← hgf, n4]
    rcases mul_self_eq_one_iff.1 hc with h | h
    · left
      rw [h, one_smul, hf', hg] at hgf
      exact smul_right_injective _ (two_ne_zero' ℝ) hgf
    · right
      rw [h, hf', hg, neg_one_smul, ← smul_neg] at hgf
      exact smul_right_injective _ (two_ne_zero' ℝ) hgf
  have all : ∀ b, u ⬝ᵥ b = 0 → w ⬝ᵥ b = 0 →
      j w b *ᵥ v = j u b *ᵥ v' ∨ j w b *ᵥ v = -(j u b *ᵥ v') := by
    intro b hub hwb
    by_cases hb : b ⬝ᵥ b = 0
    · left
      have hb0 := dz hb
      have hz : ∀ x, j x (0 : Fin n → ℝ) = 0 := fun x => by
        have := H.smul_r 0 x 0
        simpa using this
      rw [hb0, hz, hz, zero_mulVec, zero_mulVec]
    · have hpos : 0 < b ⬝ᵥ b := lt_of_le_of_ne
        (Finset.sum_nonneg fun i _ => mul_self_nonneg (b i)) (Ne.symm hb)
      set c := (Real.sqrt (b ⬝ᵥ b))⁻¹ with hc
      have hc0 : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hpos).ne'
      have h := unit (c • b) (by rw [dotProduct_smul, hub, smul_zero])
        (by rw [dotProduct_smul, hwb, smul_zero]) (by
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc,
            ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne'])
      rw [H.smul_r, H.smul_r, smul_mulVec, smul_mulVec, ← smul_neg] at h
      exact h.imp (fun h => smul_right_injective _ hc0 h) (fun h => smul_right_injective _ hc0 h)
  by_cases hA : ∀ b, u ⬝ᵥ b = 0 → w ⬝ᵥ b = 0 → j w b *ᵥ v = j u b *ᵥ v'
  · exact ⟨-1, by norm_num, fun b h1 h2 => by rw [hA b h1 h2]; simp⟩
  · push Not at hA
    obtain ⟨b1, h1, h1', hne⟩ := hA
    have e1 := (all b1 h1 h1').resolve_left hne
    refine ⟨1, by norm_num, fun b h2 h2' => ?_⟩
    have goal : j w b *ᵥ v = -(j u b *ᵥ v') := by
      rcases all b h2 h2' with h | h
      · rcases all (b1 + b) (by rw [dotProduct_add, h1, h2, add_zero])
          (by rw [dotProduct_add, h1', h2', add_zero]) with h3 | h3
        · exfalso
          rw [H.add_r, H.add_r, add_mulVec, add_mulVec, h] at h3
          exact hne (add_right_cancel h3)
        · rw [H.add_r, H.add_r, add_mulVec, add_mulVec, e1, neg_add] at h3
          exact add_left_cancel h3
      · exact h
    rw [goal]; module

/-- The eigenvector equation for one linear column field. -/
lemma core {u v v' w b : Fin n → ℝ} {δ : ℝ} (hδ : δ * δ = 1) (p q : ℝ)
    (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1) (huw : u ⬝ᵥ w = 0)
    (hv : v ⬝ᵥ v = 1) (hv' : v' ⬝ᵥ v' = 1) (hvv' : v ⬝ᵥ v' = 0)
    (hub : u ⬝ᵥ b = 0) (hwb : w ⬝ᵥ b = 0) (h0 : j u w = 0) (hjw : j w w = j u u)
    (huv : j u u *ᵥ v = v) (huv' : j u u *ᵥ v' = v')
    (kv : j b b *ᵥ v = 0) (kv' : j b b *ᵥ v' = 0)
    (s1 : (2 : ℝ) • (j w b *ᵥ v) = (-δ) • ((2 : ℝ) • (j u b *ᵥ v')))
    (s2 : (2 : ℝ) • (j w b *ᵥ v') = δ • ((2 : ℝ) • (j u b *ᵥ v))) :
    j (p • u + q • w + b) (p • u + q • w + b) *ᵥ
        (p • v + (δ * q) • v' + (2 : ℝ) • (j u b *ᵥ v)) =
      (p * p + q * q + b ⬝ᵥ b) • (p • v + (δ * q) • v' + (2 : ℝ) • (j u b *ᵥ v)) ∧
    (p • v + (δ * q) • v' + (2 : ℝ) • (j u b *ᵥ v)) ⬝ᵥ
        (p • v + (δ * q) • v' + (2 : ℝ) • (j u b *ᵥ v)) = p * p + q * q + b ⬝ᵥ b ∧
    (p • v + (δ * q) • v' + (2 : ℝ) • (j u b *ᵥ v)) ⬝ᵥ
        (p • v' + (-δ * q) • v + (2 : ℝ) • (j u b *ᵥ v')) = 0 := by
  obtain ⟨f1, f2, f3⟩ := H.col hu hub huv kv
  obtain ⟨f1', f2', f3'⟩ := H.col hu hub huv' kv'
  have n1 := H.colip (p := v) hu hub huv kv
  have n3 := H.colip (p := v) hu hub huv' kv'
  have ac : (2 : ℝ) • (j w b *ᵥ ((2 : ℝ) • (j u b *ᵥ v))) = (δ * (b ⬝ᵥ b)) • v' := by
    have h := congrArg (fun M => M *ᵥ v) (H.P4 hub hwb huw h0)
    simp only [add_mulVec, ← mulVec_mulVec, zero_mulVec] at h
    have h2 := congrArg (fun x => (2 : ℝ) • (j u b *ᵥ x)) s1
    simp only [mulVec_smul] at h2 f3' ⊢
    linear_combination (norm := module) (4 : ℝ) • h - h2 + δ • f3'
  have sx : j (p • u + q • w + b) (p • u + q • w + b) =
      (p * p + q * q) • j u u + j b b + p • ((2 : ℝ) • j u b) + q • ((2 : ℝ) • j w b) := by
    rw [H.exp2, H.exp2, H.add, H.smul, H.smul, H.smul, H.smul, H.smul, H.smul_r, H.smul_r,
      H.smul_r, h0, hjw]
    module
  have o : ∀ {a c : Fin n → ℝ}, j u u *ᵥ a = a → j u u *ᵥ c = 0 → a ⬝ᵥ c = 0 := by
    intro a c h h'
    rw [← h, mv_symm (H.symm u), h', dotProduct_zero]
  have o1 := o huv f1
  have o2 := o huv' f1
  have o3 := o huv f1'
  have o4 := o huv' f1'
  have c1 : v' ⬝ᵥ v = 0 := by rw [dotProduct_comm, hvv']
  set f := (2 : ℝ) • (j u b *ᵥ v) with hf
  set f' := (2 : ℝ) • (j u b *ᵥ v') with hf'
  have o1' : f ⬝ᵥ v = 0 := by rw [dotProduct_comm, o1]
  have o2' : f ⬝ᵥ v' = 0 := by rw [dotProduct_comm, o2]
  have z1 : (δ * δ) • f = f := by rw [hδ, one_smul]
  have z2 : (δ * δ) • v = v := by rw [hδ, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [sx]
    simp only [add_mulVec, smul_mulVec, mulVec_add, mulVec_smul _ p, mulVec_smul _ (δ * q), huv,
      huv', kv, kv', f1, f2]
    rw [← hf, ← hf', f3, s1, s2, ac]
    linear_combination (norm := module) (q * q) • z1
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv,
      hv', hvv', c1, o1, o2, o1', o2', n1]
    linear_combination (q * q) * hδ
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv,
      hv', hvv', c1, o3, o4, o1', o2', n3]
    ring

/-- Two linear column fields that span the image of the Jacobi operator. -/
lemma fields (hn : (n : ℝ) = 8) (tr : ∀ x, x ⬝ᵥ x = 1 → (j x x).trace = 2) :
    ∃ K : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ s (c : ℝ) x, K s (c • x) = c • K s x) ∧ (∀ s x y, K s (x + y) = K s x + K s y) ∧
      ∀ x, x ⬝ᵥ x = 1 → (∀ s, K s x ⬝ᵥ K s x = 1) ∧ (∀ s t, s ≠ t → K s x ⬝ᵥ K t x = 0) ∧
        j x x = ∑ s, sq (K s x) := by
  obtain ⟨u, v, v', w, hu, hv, hv', hvv', hw, huw, h1, h2, h3⟩ := H.exists_quat hn tr
  have c1 : v' ⬝ᵥ v = 0 := by rw [dotProduct_comm, hvv']
  have c2 : w ⬝ᵥ u = 0 := by rw [dotProduct_comm, huw]
  have huv : j u u *ᵥ v = v := by simp [h1, add_mulVec, sq_mv, hv, c1]
  have huv' : j u u *ᵥ v' = v' := by simp [h1, add_mulVec, sq_mv, hv', hvv']
  have hwv : j w w *ᵥ v = v := H.dual1 hv hw (by simp [h2, add_mulVec, sq_mv, hw, huw])
  have hwv' : j w w *ᵥ v' = v' := H.dual1 hv' hw (by simp [h3, add_mulVec, sq_mv, hw, huw])
  have hjw : j w w = j u u := by
    rw [h1]; exact pr_two (H.pr hw) (tr w hw) hv hv' hvv' hwv hwv'
  have h0 : j u w = 0 := by
    refine mat_ext fun x => ?_
    rw [zero_mulVec]
    refine sym_sq_zero (H.symm2 u w) ?_
    have h := H.P2v huw x
    rw [hjw, hu, hw, one_smul, mulVec_mulVec, (H.pr hu).2] at h
    have h4 : (4 : ℝ) • (j u w *ᵥ (j u w *ᵥ x)) = 0 := by simpa using h
    exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
  have kv : ∀ b, u ⬝ᵥ b = 0 → w ⬝ᵥ b = 0 → j b b *ᵥ v = 0 := fun b a c =>
    H.dual0 (by simp [h2, add_mulVec, sq_mv, a, c])
  have kv' : ∀ b, u ⬝ᵥ b = 0 → w ⬝ᵥ b = 0 → j b b *ᵥ v' = 0 := fun b a c =>
    H.dual0 (by simp [h3, add_mulVec, sq_mv, a, c])
  obtain ⟨δ, hδ, s1⟩ := H.sgn tr hu hv hv' hw hvv' huw huv huv' hwv h0 kv kv'
  have s2 : ∀ b, u ⬝ᵥ b = 0 → w ⬝ᵥ b = 0 →
      (2 : ℝ) • (j w b *ᵥ v') = δ • ((2 : ℝ) • (j u b *ᵥ v)) := by
    intro b hub hwb
    have n1 := H.colip (p := v) hu hub huv (kv b hub hwb)
    have n2 := H.colip (p := v') hw hwb hwv' (kv' b hub hwb)
    have n3 := H.colip (p := v') hu hub huv' (kv' b hub hwb)
    have t1 := s1 b hub hwb
    have h := congrArg (fun M => v ⬝ᵥ (M *ᵥ v')) (H.P4 hub hwb huw h0)
    simp only [add_mulVec, ← mulVec_mulVec, dotProduct_add, zero_mulVec, dotProduct_zero] at h
    rw [← mv_symm (H.symm2 u b) v (j w b *ᵥ v'), ← mv_symm (H.symm2 w b) v (j u b *ᵥ v')] at h
    set f := (2 : ℝ) • (j u b *ᵥ v) with hf
    set f' := (2 : ℝ) • (j u b *ᵥ v') with hf'
    set g := (2 : ℝ) • (j w b *ᵥ v) with hg
    set g' := (2 : ℝ) • (j w b *ᵥ v') with hg'
    have h' : f ⬝ᵥ g' + g ⬝ᵥ f' = 0 := by
      rw [hf, hf', hg, hg']
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      linarith
    rw [t1, smul_dotProduct (-δ) f' f', n3, hv', smul_eq_mul] at h'
    rw [hv] at n1
    rw [hv'] at n2
    rw [← sub_eq_zero]
    apply dz
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, n1,
      n2, dotProduct_comm g' f]
    linear_combination (-2 * δ) * h' - (b ⬝ᵥ b) * hδ
  let π : (Fin n → ℝ) → (Fin n → ℝ) := fun x => x - (u ⬝ᵥ x) • u - (w ⬝ᵥ x) • w
  have π1 : ∀ x, u ⬝ᵥ π x = 0 := fun x => by
    simp [π, dotProduct_sub, dotProduct_smul, hu, huw]
  have π2 : ∀ x, w ⬝ᵥ π x = 0 := fun x => by
    simp [π, dotProduct_sub, dotProduct_smul, hw, c2]
  have π3 : ∀ x, x = (u ⬝ᵥ x) • u + (w ⬝ᵥ x) • w + π x := fun x => by
    simp only [π]; abel
  have π4 : ∀ (c : ℝ) x, π (c • x) = c • π x := fun c x => by
    simp only [π, dotProduct_smul, smul_eq_mul]; module
  have π5 : ∀ x y, π (x + y) = π x + π y := fun x y => by
    simp only [π, dotProduct_add]; module
  have π6 : ∀ x, x ⬝ᵥ x = (u ⬝ᵥ x) * (u ⬝ᵥ x) + (w ⬝ᵥ x) * (w ⬝ᵥ x) + π x ⬝ᵥ π x := fun x => by
    have a1 := π1 x
    have a2 := π2 x
    have a1' : π x ⬝ᵥ u = 0 := by rw [dotProduct_comm, a1]
    have a2' : π x ⬝ᵥ w = 0 := by rw [dotProduct_comm, a2]
    have h := congrArg (fun y => y ⬝ᵥ y) (π3 x)
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hu,
      hw, huw, c2, a1, a2, a1', a2'] at h
    linarith
  let K1 : (Fin n → ℝ) → (Fin n → ℝ) := fun x =>
    (u ⬝ᵥ x) • v + (δ * (w ⬝ᵥ x)) • v' + (2 : ℝ) • (j u (π x) *ᵥ v)
  let K2 : (Fin n → ℝ) → (Fin n → ℝ) := fun x =>
    (u ⬝ᵥ x) • v' + (-δ * (w ⬝ᵥ x)) • v + (2 : ℝ) • (j u (π x) *ᵥ v')
  have hK : ∀ x, x ⬝ᵥ x = 1 → j x x *ᵥ K1 x = K1 x ∧ K1 x ⬝ᵥ K1 x = 1 ∧ K1 x ⬝ᵥ K2 x = 0 ∧
      j x x *ᵥ K2 x = K2 x ∧ K2 x ⬝ᵥ K2 x = 1 := by
    intro x hx
    have a := H.core hδ (u ⬝ᵥ x) (w ⬝ᵥ x) hu hw huw hv hv' hvv' (π1 x) (π2 x) h0 hjw huv huv'
      (kv _ (π1 x) (π2 x)) (kv' _ (π1 x) (π2 x)) (s1 _ (π1 x) (π2 x)) (s2 _ (π1 x) (π2 x))
    have b := H.core (δ := -δ) (by rw [neg_mul_neg, hδ]) (u ⬝ᵥ x) (w ⬝ᵥ x) hu hw huw hv' hv c1
      (π1 x) (π2 x) h0 hjw huv' huv
      (kv' _ (π1 x) (π2 x)) (kv _ (π1 x) (π2 x)) (by rw [neg_neg]; exact s2 _ (π1 x) (π2 x))
      (s1 _ (π1 x) (π2 x))
    rw [← π3 x, ← π6 x, hx] at a b
    rw [one_smul] at a b
    exact ⟨a.1, a.2.1, a.2.2, b.1, b.2.1⟩
  refine ⟨![K1, K2], ?_, ?_, fun x hx => ?_⟩
  · intro s c x
    fin_cases s
    · simp only [Fin.zero_eta, cons_val_zero, K1, π4, H.smul_r, dotProduct_smul, smul_eq_mul,
        smul_mulVec]
      module
    · simp only [Fin.mk_one, cons_val_one, K2, π4, H.smul_r, dotProduct_smul, smul_eq_mul,
        smul_mulVec, cons_val_fin_one]
      module
  · intro s x y
    fin_cases s
    · simp only [Fin.zero_eta, cons_val_zero, K1, π5, H.add_r, dotProduct_add, add_mulVec]
      module
    · simp only [Fin.mk_one, cons_val_one, K2, π5, H.add_r, dotProduct_add, add_mulVec,
        cons_val_fin_one]
      module
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hK x hx
    refine ⟨?_, ?_, ?_⟩
    · intro s; fin_cases s
      · exact a2
      · exact a5
    · intro s t hst
      fin_cases s <;> fin_cases t
      · exact absurd rfl hst
      · exact a3
      · exact (dotProduct_comm _ _).trans a3
      · exact absurd rfl hst
    · rw [Fin.sum_univ_two]
      exact pr_two (H.pr hx) (tr x hx) a2 a5 a3 a1 a4

end Sys


/-- An algebraic curvature tensor whose Jacobi operators are projections gives such a system. -/
lemma sys_of (S : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h : (∀ i j k l, S i j k l = -S j i k l) ∧ (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0))
    (hp : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) *
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)) :
    ∃ J : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, Sys J ∧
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
lemma glue {r : ℕ} {j : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (H : Sys j)
    (K : Fin r → (Fin n → ℝ) → (Fin n → ℝ))
    (k1 : ∀ s (c : ℝ) x, K s (c • x) = c • K s x) (k2 : ∀ s x y, K s (x + y) = K s x + K s y)
    (k3 : ∀ x, x ⬝ᵥ x = 1 → (∀ s, K s x ⬝ᵥ K s x = 1) ∧ (∀ s t, s ≠ t → K s x ⬝ᵥ K t x = 0) ∧
        j x x = ∑ s, sq (K s x)) :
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
  have hB : ∀ s u, B s u u = sq (K s u) := fun s u => by
    simp only [B, sq]; module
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
      have h := H.self u
      have h' : j u u *ᵥ K s u = K s u := by
        rw [(k3 u hu).2.2, sum_mulVec, Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
        · rw [sq_mv, (k3 u hu).1 s, one_smul]
        · intro t _ hts
          rw [sq_mv, (k3 u hu).2.1 t s hts, zero_smul]
      rw [← h', mv_symm (H.symm u), h, dotProduct_zero]
    rw [h0, zero_smul]
  · rw [hB, sq_tr, (k3 u hu).1 s]
  · rw [hB, hB, mul_sq, sq_mv, (k3 u hu).2.1 s t hst, zero_smul, zv]
  · rw [(k3 u hu).2.2]
    exact Finset.sum_congr rfl fun s _ => (hB s u).symm

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro S hS hp ht
  obtain ⟨J, H, hJ⟩ := OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H2.sys_of S hS hp
  obtain ⟨K, k1, k2, k3⟩ := H.fields (by norm_num) (fun x hx => by rw [hJ]; exact ht x hx)
  obtain ⟨B, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ :=
    OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H2.glue H K k1 k2 k3
  exact ⟨B, b1, b2, b3, b4, b5, b6, b7, b8, fun u hu => by rw [← hJ, b9 u hu]⟩
