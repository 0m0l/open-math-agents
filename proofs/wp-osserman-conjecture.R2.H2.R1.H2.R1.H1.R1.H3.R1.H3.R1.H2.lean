import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-
Closing a block. Let E(u) = <v, w, p> and E(v) = <u, w, p>. Polarization forces E(w) = <u, v, x>
with x = p up to sign or x orthogonal to p. In the second case E(p) = <u, v, x> as well, and
E(x) = <w, p, z>, E(z) contains x and a direction r orthogonal to u, v, w, p, x, z. Then E(r) is
orthogonal to u, v, w, p, x, r, which leaves only two dimensions of R^8 for a rank-three image.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2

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

end Sys


/-- Rank three with three known fixed vectors. -/
lemma pr_three {Q : Matrix (Fin n) (Fin n) ℝ} (h : Pr Q) (ht : Q.trace = 3) {a b c : Fin n → ℝ}
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hc : c ⬝ᵥ c = 1) (hab : a ⬝ᵥ b = 0) (hac : a ⬝ᵥ c = 0)
    (hbc : b ⬝ᵥ c = 0) (h1 : Q *ᵥ a = a) (h2 : Q *ᵥ b = b) (h3 : Q *ᵥ c = c) :
    Q = sq a + sq b + sq c := by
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

namespace Sys

variable {j : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (H : Sys j)
include H

/-- The mixed operator kills common fixed vectors. -/
lemma mixz {x y z : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0)
    (h1 : j x x *ᵥ z = z) (h2 : j y y *ᵥ z = z) : j x y *ᵥ z = 0 := by
  refine sym_sq_zero (H.symm2 x y) ?_
  have h := H.P2v hxy z
  simp only [h1, h2, hx, hy, one_smul] at h
  have h4 : (4 : ℝ) • (j x y *ᵥ (j x y *ᵥ z)) = 0 := by simpa using h
  exact (smul_eq_zero.1 h4).resolve_left (by norm_num)

/-- The mixed operator kills common kernel vectors. -/
lemma mix0 {x y z : Fin n → ℝ} (hxy : x ⬝ᵥ y = 0)
    (h1 : j x x *ᵥ z = 0) (h2 : j y y *ᵥ z = 0) : j x y *ᵥ z = 0 := by
  refine sym_sq_zero (H.symm2 x y) ?_
  have h := H.P2v hxy z
  rw [h1, h2, mulVec_zero, mulVec_zero, smul_zero, smul_zero] at h
  have h4 : (4 : ℝ) • (j x y *ᵥ (j x y *ᵥ z)) = 0 := by simpa using h
  exact (smul_eq_zero.1 h4).resolve_left (by norm_num)

lemma P3' {x y : Fin n → ℝ} (h : j x x *ᵥ y = y) : (2 : ℝ) • (j x y *ᵥ x) = -y := by
  have k := H.P3 x y
  rw [h] at k
  exact (neg_eq_of_add_eq_zero_right k).symm

lemma P3'' {x y : Fin n → ℝ} (h : j y y *ᵥ x = x) : (2 : ℝ) • (j x y *ᵥ y) = -x := by
  rw [H.comm]; exact H.P3' h

/-- Skew symmetry of the columns. -/
lemma skw {x y b : Fin n → ℝ} (hxy : x ⬝ᵥ y = 0) (h1 : j x x *ᵥ b = 0) (h2 : j y y *ᵥ b = 0) :
    j x b *ᵥ y = -(j y b *ᵥ x) := by
  have h := H.cyc x b y
  rw [H.mix0 hxy h1 h2, add_zero, H.comm b y] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Anticommutation on a common fixed vector. -/
lemma P5 {x y b z : Fin n → ℝ} (h1 : x ⬝ᵥ b = 0) (h2 : y ⬝ᵥ b = 0) (h3 : x ⬝ᵥ y = 0)
    (h4 : j x y *ᵥ z = 0) (h5 : j b b *ᵥ z = 0) :
    j x b *ᵥ (j y b *ᵥ z) + j y b *ᵥ (j x b *ᵥ z) = 0 := by
  have a := H.P2v (x := x + y) (y := b) (by rw [add_dotProduct, h1, h2, add_zero]) z
  have b1 := H.P2v h1 z
  have b2 := H.P2v h2 z
  have h3' : y ⬝ᵥ x = 0 := by rw [dotProduct_comm, h3]
  rw [H.exp2, H.add] at a
  simp only [dotProduct_add, add_dotProduct, h3, h3', add_mulVec, mulVec_add, smul_mulVec, h4, h5,
    mulVec_zero, smul_zero, add_zero, zero_add] at a b1 b2
  linear_combination (norm := module) (1 / 4 : ℝ) • a - (1 / 4 : ℝ) • b1 - (1 / 4 : ℝ) • b2

end Sys


lemma sq_eq {a b : Fin n → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hab : (a ⬝ᵥ b) * (a ⬝ᵥ b) = 1) : sq a = sq b := by
  have : a = (a ⬝ᵥ b) • b := by
    rw [← sub_eq_zero]
    apply dz
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, ha, hb,
      smul_eq_mul, dotProduct_comm b a]
    linarith
  conv_lhs => rw [this, sq_smul, hab, one_smul]

/-- Rank three with two known fixed vectors. -/
lemma pr_third {Q : Matrix (Fin n) (Fin n) ℝ} (h : Pr Q) (ht : Q.trace = 3) {a b : Fin n → ℝ}
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) (h1 : Q *ᵥ a = a) (h2 : Q *ᵥ b = b) :
    ∃ c : Fin n → ℝ, c ⬝ᵥ c = 1 ∧ a ⬝ᵥ c = 0 ∧ b ⬝ᵥ c = 0 ∧ Q *ᵥ c = c ∧
      Q = sq a + sq b + sq c := by
  have k := pr_sub h ha h1
  have k0 : (Q - sq a) *ᵥ a = 0 := by rw [sub_mulVec, h1, sq_mv, ha, one_smul, sub_self]
  obtain ⟨c, hc, hbc, e⟩ := pr_one k.1 (by rw [k.2, ht]; norm_num) hb
    (by rw [sub_mulVec, h2, sq_mv, hab, zero_smul, sub_zero])
  have hcb : c ⬝ᵥ b = 0 := by rw [dotProduct_comm, hbc]
  have kc : (Q - sq a) *ᵥ c = c := by simp [e, add_mulVec, sq_mv, hc, hbc]
  have hac : a ⬝ᵥ c = 0 := by rw [← kc, ← mv_symm k.1.1, k0, zero_dotProduct]
  have hQ : Q = sq a + sq b + sq c := by
    rw [sub_eq_iff_eq_add] at e; rw [e]; abel
  refine ⟨c, hc, hac, hbc, ?_, hQ⟩
  rw [sub_mulVec, sq_mv, hac, zero_smul, sub_zero] at kc
  exact kc

namespace Sys

variable {j : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (H : Sys j)
include H

/-- The angle between the last directions of E(u) and E(w) when they share the direction v. -/
lemma half3 {u v w p x : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1)
    (hp : p ⬝ᵥ p = 1) (hx : x ⬝ᵥ x = 1) (uw : u ⬝ᵥ w = 0)
    (up : u ⬝ᵥ p = 0) (vp : v ⬝ᵥ p = 0) (wp : w ⬝ᵥ p = 0)
    (ux : u ⬝ᵥ x = 0) (vx : v ⬝ᵥ x = 0) (wx : w ⬝ᵥ x = 0) (hv : v ⬝ᵥ v = 1) (uv : u ⬝ᵥ v = 0)
    (vw : v ⬝ᵥ w = 0)
    (h1 : j u u = sq v + sq w + sq p) (h2 : j w w = sq u + sq v + sq x) :
    (x ⬝ᵥ p = 0 ∧ ∃ σ : ℝ, σ * σ = 1 ∧ (2 : ℝ) • (j u w *ᵥ p) = σ • x) ∨
      (x ⬝ᵥ p) * (x ⬝ᵥ p) = 1 := by
  have c1 : w ⬝ᵥ u = 0 := by rw [dotProduct_comm, uw]
  have c2 : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, uv]
  have c3 : p ⬝ᵥ u = 0 := by rw [dotProduct_comm, up]
  have c4 : p ⬝ᵥ v = 0 := by rw [dotProduct_comm, vp]
  have c5 : p ⬝ᵥ w = 0 := by rw [dotProduct_comm, wp]
  have c6 : p ⬝ᵥ x = x ⬝ᵥ p := dotProduct_comm _ _
  have c7 : x ⬝ᵥ u = 0 := by rw [dotProduct_comm, ux]
  have c8 : x ⬝ᵥ v = 0 := by rw [dotProduct_comm, vx]
  have c9 : w ⬝ᵥ v = 0 := by rw [dotProduct_comm, vw]
  have mu : ∀ y, j u u *ᵥ y = (v ⬝ᵥ y) • v + (w ⬝ᵥ y) • w + (p ⬝ᵥ y) • p := fun y => by
    rw [h1, add_mulVec, add_mulVec, sq_mv, sq_mv, sq_mv]
  have mw : ∀ y, j w w *ᵥ y = (u ⬝ᵥ y) • u + (v ⬝ᵥ y) • v + (x ⬝ᵥ y) • x := fun y => by
    rw [h2, add_mulVec, add_mulVec, sq_mv, sq_mv, sq_mv]
  have uuw : j u u *ᵥ w = w := by simp [mu, vw, hw, c5]
  have wwu : j w w *ᵥ u = u := by simp [mw, hu, c2, c7]
  have uuv : j u u *ᵥ v = v := by simp [mu, hv, c9, c4]
  have wwv : j w w *ᵥ v = v := by simp [mw, hv, uv, c8]
  have uup : j u u *ᵥ p = p := by simp [mu, hp, vp, wp]
  have uux : j u u *ᵥ x = (x ⬝ᵥ p) • p := by simp [mu, vx, wx, c6]
  have wwp : j w w *ᵥ p = (x ⬝ᵥ p) • x := by simp [mw, up, vp]
  have wwx : j w w *ᵥ x = x := by simp [mw, ux, vx, hx]
  have eu := H.P3' uuw
  have ew := H.P3'' wwu
  have ev := H.mixz hu hw uw uuv wwv
  have sy : ∀ a b, (j u w *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (j u w *ᵥ b) := mv_symm (H.symm2 u w)
  have p1 := H.P1v uw p
  have p1x := H.P1v uw x
  have p2 := H.P1v c1 p
  rw [H.comm w u, wwp, hw, one_smul, mulVec_smul] at p2
  rw [uup, hu, one_smul] at p1
  rw [uux, hu, one_smul, mulVec_smul] at p1x
  have hP2 := congrArg (fun y => p ⬝ᵥ y) (H.P2v uw p)
  simp only [uup, wwp, uux, mulVec_smul, hu, hw, one_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hp, c6] at hP2
  set c := x ⬝ᵥ p with hc
  set y := (2 : ℝ) • (j u w *ᵥ p) with hy
  set z := (2 : ℝ) • (j u w *ᵥ x) with hz
  have uy : u ⬝ᵥ y = 0 := by
    rw [hy, dotProduct_smul, ← sy, ← smul_dotProduct, eu, neg_dotProduct, wp, neg_zero]
  have vy : v ⬝ᵥ y = 0 := by
    rw [hy, dotProduct_smul, ← sy, ev, zero_dotProduct, smul_zero]
  have vz : v ⬝ᵥ z = 0 := by
    rw [hz, dotProduct_smul, ← sy, ev, zero_dotProduct, smul_zero]
  have wz : w ⬝ᵥ z = 0 := by
    rw [hz, dotProduct_smul, ← sy, ← smul_dotProduct, ew, neg_dotProduct, ux, neg_zero]
  have hσ : p ⬝ᵥ z = x ⬝ᵥ y := by
    rw [hz, hy, dotProduct_smul, dotProduct_smul, ← sy, dotProduct_comm]
  set σ := x ⬝ᵥ y with hσd
  have e2 : j u u *ᵥ y = 0 := by
    rw [hy, mulVec_smul]
    have : j u u *ᵥ (j u w *ᵥ p) = 0 := by simpa using p1
    rw [this, smul_zero]
  have e1 : y = σ • x + c • z := by
    have : j w w *ᵥ y + c • z = y := by
      rw [hz, hy, mulVec_smul]; linear_combination (norm := module) (2 : ℝ) • p2
    rw [mw, uy, vy, zero_smul, zero_smul, zero_add, zero_add] at this
    exact this.symm
  have e3 : z = σ • p + c • y := by
    have : j u u *ᵥ z + c • y = z := by
      rw [hz, hy, mulVec_smul]; linear_combination (norm := module) (2 : ℝ) • p1x
    rw [mu, vz, wz, zero_smul, zero_smul, zero_add, zero_add, hσ] at this
    exact this.symm
  have py : p ⬝ᵥ y = 0 := by rw [← uup, mv_symm (H.symm u), e2, dotProduct_zero]
  have hcσ : c * σ = 0 := by
    have h := congrArg (fun q => p ⬝ᵥ q) e1
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, py, hσ, c6] at h
    linarith
  have hyy : y ⬝ᵥ y = 1 - c * c := by
    rw [hy, smul_dotProduct, dotProduct_smul, sy, smul_eq_mul, smul_eq_mul]
    linarith
  rcases mul_eq_zero.1 hcσ with h0 | h0
  · left
    refine ⟨h0, σ, ?_, by rw [e1, h0, zero_smul, add_zero]⟩
    rw [h0, zero_smul, add_zero] at e1
    rw [e1, h0, smul_dotProduct, dotProduct_smul, hx] at hyy
    simpa using hyy
  · right
    rw [h0, zero_smul, zero_add] at e1 e3
    have h : y = (c * c) • y := by
      conv_lhs => rw [e1, e3, smul_smul]
    have h' := congrArg (fun q => q ⬝ᵥ y) h
    simp only [smul_dotProduct, smul_eq_mul, hyy] at h'
    nlinarith [sq_nonneg (1 - c * c)]

/-- One matching pair closes the block in every orthogonal direction, in dimension 8. -/
lemma orth_close (hn : (n : ℝ) = 8) (tr : ∀ x, x ⬝ᵥ x = 1 → (j x x).trace = 3)
    {u v w : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (vw : v ⬝ᵥ w = 0)
    (uuv : j u u *ᵥ v = v) (uuw : j u u *ᵥ w = w) (hb : j v v + sq v = j u u + sq u) :
    j w w + sq w = j u u + sq u := by
  have fx : ∀ {x y : Fin n → ℝ}, j x x *ᵥ y = y → x ⬝ᵥ y = 0 := by
    intro x y h
    rw [← h, ← mv_symm (H.symm x), H.self, zero_dotProduct]
  have uv := fx uuv
  have uw := fx uuw
  obtain ⟨p, hp, vp, wp, uup, Eu⟩ := pr_third (H.pr hu) (tr u hu) hv hw vw uuv uuw
  have up := fx uup
  have wv : w ⬝ᵥ v = 0 := by rw [dotProduct_comm, vw]
  have vu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, uv]
  have wu : w ⬝ᵥ u = 0 := by rw [dotProduct_comm, uw]
  have pu : p ⬝ᵥ u = 0 := by rw [dotProduct_comm, up]
  have pv : p ⬝ᵥ v = 0 := by rw [dotProduct_comm, vp]
  have pw : p ⬝ᵥ w = 0 := by rw [dotProduct_comm, wp]
  have Ev : j v v = sq u + sq w + sq p := by
    rw [Eu, ← eq_sub_iff_add_eq] at hb
    rw [hb]; abel
  have vvw : j v v *ᵥ w = w := by simp [Ev, add_mulVec, sq_mv, hw, uw, pw]
  have vvp : j v v *ᵥ p = p := by simp [Ev, add_mulVec, sq_mv, hp, up, wp]
  obtain ⟨x, hx, ux, vx, wwx, Ew⟩ := pr_third (H.pr hw) (tr w hw) hu hv uv
    (H.dual1 hu hw uuw) (H.dual1 hv hw vvw)
  have wx := fx wwx
  obtain ⟨x', hx', ux', vx', ppx', Ep⟩ := pr_third (H.pr hp) (tr p hp) hu hv uv
    (H.dual1 hu hp uup) (H.dual1 hv hp vvp)
  have px' := fx ppx'
  have fin1 : (x ⬝ᵥ p) * (x ⬝ᵥ p) = 1 → j w w + sq w = j u u + sq u := by
    intro h
    rw [Ew, Eu, sq_eq hx hp h]; abel
  have cc : (x ⬝ᵥ p) * (x ⬝ᵥ p) = (x' ⬝ᵥ w) * (x' ⬝ᵥ w) := by
    have h := H.pair w p
    rw [Ew, Ep] at h
    simpa [add_mulVec, sq_mv, up, vp, uw, vw] using h
  rcases H.half3 hu hw hp hx uw up vp wp ux vx wx hv uv vw Eu Ew with ⟨a0, σ, hσ, hy⟩ | h
  swap
  · exact fin1 h
  rcases H.half3 hu hp hw hx' up uw vw pw ux' vx' px' hv uv vp (by rw [Eu]; abel) Ep with
    ⟨a0', σ', hσ', hy'⟩ | h
  swap
  · exact fin1 (by rw [cc, h])
  exfalso
  have hM : j w p *ᵥ u = 0 := H.mixz hw hp wp (H.dual1 hu hw uuw) (H.dual1 hu hp uup)
  have hc := H.cyc u w p
  rw [hM, add_zero] at hc
  have hs : σ • x + σ' • x' = 0 := by rw [← hy, ← hy', ← smul_add, hc, smul_zero]
  have hw'' : x' = (-(σ' * σ)) • x := by
    have : x' = (σ' * σ') • x' := by rw [hσ', one_smul]
    rw [this, ← smul_smul, eq_neg_of_add_eq_zero_right hs, smul_neg, smul_smul, neg_smul]
  have Ep' : j p p = sq u + sq v + sq x := by
    rw [Ep, hw'', sq_smul]
    have : -(σ' * σ) * -(σ' * σ) = (σ' * σ') * (σ * σ) := by ring
    rw [this, hσ, hσ', one_mul, one_smul]
  have px : p ⬝ᵥ x = 0 := by rw [dotProduct_comm, a0]
  have xu : x ⬝ᵥ u = 0 := by rw [dotProduct_comm, ux]
  have xv : x ⬝ᵥ v = 0 := by rw [dotProduct_comm, vx]
  have xw : x ⬝ᵥ w = 0 := by rw [dotProduct_comm, wx]
  have ppx : j p p *ᵥ x = x := by simp [Ep', add_mulVec, sq_mv, hx, ux, vx]
  -- E(x) = <w, p, z>
  obtain ⟨z, hz, wz, pz, xxz, Ex⟩ := pr_third (H.pr hx) (tr x hx) hw hp wp
    (H.dual1 hw hx wwx) (H.dual1 hp hx ppx)
  have xz := fx xxz
  have ker : ∀ {a y : Fin n → ℝ}, j x x *ᵥ a = 0 → j x x *ᵥ y = y → a ⬝ᵥ y = 0 := by
    intro a y h h'
    rw [← h', ← mv_symm (H.symm x), h, zero_dotProduct]
  have uz : u ⬝ᵥ z = 0 := ker (H.dual0 (by simp [Eu, add_mulVec, sq_mv, vx, wx, px])) xxz
  have vz : v ⬝ᵥ z = 0 := ker (H.dual0 (by simp [Ev, add_mulVec, sq_mv, ux, wx, px])) xxz
  have zz := H.dual1 hx hz xxz
  -- a second direction r of E(z)
  have k := pr_sub (H.pr hz) hx zz
  obtain ⟨r, hr, er⟩ := pr_unit k.1 (by rw [k.2, tr z hz]; norm_num)
  have kx : (j z z - sq x) *ᵥ x = 0 := by rw [sub_mulVec, zz, sq_mv, hx, one_smul, sub_self]
  have xr : x ⬝ᵥ r = 0 := by rw [← er, ← mv_symm k.1.1, kx, zero_dotProduct]
  have zzr : j z z *ᵥ r = r := by
    rw [sub_mulVec, sq_mv, xr, zero_smul, sub_zero] at er; exact er
  have zr := fx zzr
  have kerz : ∀ {a : Fin n → ℝ}, j a a *ᵥ z = 0 → a ⬝ᵥ r = 0 := by
    intro a h
    rw [← zzr, ← mv_symm (H.symm z), H.dual0 h, zero_dotProduct]
  have ur : u ⬝ᵥ r = 0 := kerz (by simp [Eu, add_mulVec, sq_mv, vz, wz, pz])
  have vr : v ⬝ᵥ r = 0 := kerz (by simp [Ev, add_mulVec, sq_mv, uz, wz, pz])
  have wr : w ⬝ᵥ r = 0 := kerz (by simp [Ew, add_mulVec, sq_mv, uz, vz, xz])
  have pr' : p ⬝ᵥ r = 0 := kerz (by simp [Ep', add_mulVec, sq_mv, uz, vz, xz])
  have ru := H.dual0 (x := u) (y := r) (by simp [Eu, add_mulVec, sq_mv, vr, wr, pr'])
  have rv := H.dual0 (x := v) (y := r) (by simp [Ev, add_mulVec, sq_mv, ur, wr, pr'])
  have rw' := H.dual0 (x := w) (y := r) (by simp [Ew, add_mulVec, sq_mv, ur, vr, xr])
  have rp := H.dual0 (x := p) (y := r) (by simp [Ep', add_mulVec, sq_mv, ur, vr, xr])
  have rx := H.dual0 (x := x) (y := r) (by simp [Ex, add_mulVec, sq_mv, wr, pr', zr])
  have a1 := pr_add (H.pr hr) hu ru
  have a2 := pr_add a1.1 hv (by simp [add_mulVec, sq_mv, rv, uv])
  have a3 := pr_add a2.1 hw (by simp [add_mulVec, sq_mv, rw', uw, vw])
  have a4 := pr_add a3.1 hp (by simp [add_mulVec, sq_mv, rp, up, vp, wp])
  have a5 := pr_add a4.1 hx (by simp [add_mulVec, sq_mv, rx, ux, vx, wx, px])
  have a6 := pr_add a5.1 hr (by simp [add_mulVec, sq_mv, H.self r, ur, vr, wr, pr', xr])
  have h := pr_trace (pr_compl a6.1).1
  rw [(pr_compl a6.1).2, a6.2, a5.2, a4.2, a3.2, a2.2, a1.2, tr r hr, hn] at h
  norm_num at h

/-- One matching pair closes the whole block. -/
lemma close (hn : (n : ℝ) = 8) (tr : ∀ x, x ⬝ᵥ x = 1 → (j x x).trace = 3)
    {u v v' : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hv' : v' ⬝ᵥ v' = 1)
    (uuv : j u u *ᵥ v = v) (uuv' : j u u *ᵥ v' = v') (hb : j v v + sq v = j u u + sq u) :
    j v' v' + sq v' = j u u + sq u := by
  have k := pr_sub (H.pr hu) hv uuv
  have k0 : (j u u - sq v) *ᵥ v = 0 := by rw [sub_mulVec, uuv, sq_mv, hv, one_smul, sub_self]
  have key : ∃ w : Fin n → ℝ, w ⬝ᵥ w = 1 ∧ (j u u - sq v) *ᵥ w = w ∧ w ⬝ᵥ v' = 0 := by
    set y := (j u u - sq v) *ᵥ v' with hy
    by_cases h0 : y ⬝ᵥ y = 0
    · obtain ⟨w, hw, ew⟩ := pr_unit k.1 (by rw [k.2, tr u hu]; norm_num)
      refine ⟨w, hw, ew, ?_⟩
      rw [← ew, mv_symm k.1.1, ← hy, dz h0, dotProduct_zero]
    · have hpos : 0 < y ⬝ᵥ y := lt_of_le_of_ne
        (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)) (Ne.symm h0)
      have ey : (j u u - sq v) *ᵥ y = y := by rw [hy, mulVec_mulVec, k.1.2]
      set c := (Real.sqrt (y ⬝ᵥ y))⁻¹ with hc
      have hc0 : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hpos).ne'
      obtain ⟨w, hw, aw, e⟩ := pr_one k.1 (v := c • y) (by rw [k.2, tr u hu]; norm_num) (by
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc,
            ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne'])
        (by rw [mulVec_smul, ey])
      have ew : (j u u - sq v) *ᵥ w = w := by
        rw [e, add_mulVec, sq_mv, sq_mv, aw, hw, zero_smul, one_smul, zero_add]
      refine ⟨w, hw, ew, ?_⟩
      rw [smul_dotProduct, smul_eq_mul] at aw
      rw [← ew, mv_symm k.1.1, ← hy, dotProduct_comm]
      exact (mul_eq_zero.1 aw).resolve_left hc0
  obtain ⟨w, hw, ew, wv'⟩ := key
  have vw : v ⬝ᵥ w = 0 := by rw [← ew, ← mv_symm k.1.1, k0, zero_dotProduct]
  have uuw : j u u *ᵥ w = w := by
    rw [sub_mulVec, sq_mv, vw, zero_smul, sub_zero] at ew; exact ew
  exact H.orth_close hn tr hu hw hv' wv' uuw uuv' (H.orth_close hn tr hu hv hw vw uuv uuw hb)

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

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro S hS hp ht u v w hu hv hw e1 e2 e3
  obtain ⟨J, H, hJ⟩ := OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2.sys_of S hS hp
  rw [← hJ] at e1 e2 e3
  rw [← hJ] at e3 ⊢
  rw [← hJ u]
  exact H.close (by norm_num) (fun x hx => by rw [hJ]; exact ht x hx) hu hv hw e1 e2 e3
