import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Jac (R : ι → ι → ι → ι → ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l

/-- The polar form of the Jacobi operators. -/
def Pol (R : ι → ι → ι → ι → ℝ) (u v : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun l i => ∑ j, ∑ k, (u j * v k + v j * u k) * R i j k l

lemma Jac_add (R : ι → ι → ι → ι → ℝ) (t : ℝ) (u v : ι → ℝ) :
    Jac R (u + t • v) = Jac R u + t • Pol R u v + (t * t) • Jac R v := by
  ext l i
  simp only [Jac, Pol, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma Jac_smul (R : ι → ι → ι → ι → ℝ) (t : ℝ) (u : ι → ℝ) : Jac R (t • u) = (t * t) • Jac R u := by
  ext l i
  simp only [Jac, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Pi.smul_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma homog {R : ι → ι → ι → ι → ℝ}
    (hP : ∀ u : ι → ℝ, ∑ i, u i * u i = 1 → Jac R u * Jac R u = Jac R u) (u : ι → ℝ) :
    Jac R u * Jac R u = (u ⬝ᵥ u) • Jac R u := by
  by_cases h0 : u ⬝ᵥ u = 0
  · have : u = 0 := dotProduct_self_eq_zero.1 h0
    subst this
    have : Jac R 0 = 0 := by have := Jac_smul R 0 0; simpa using this
    rw [this]; simp
  · have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)) (Ne.symm h0)
    obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (u ⬝ᵥ u) := ⟨_, rfl⟩
    have r0 : 0 < r := hr ▸ Real.sqrt_pos.2 hp
    have r2 : r * r = u ⬝ᵥ u := hr ▸ Real.mul_self_sqrt hp.le
    have hw : ∑ i, (r⁻¹ • u) i * (r⁻¹ • u) i = 1 := by
      change (r⁻¹ • u) ⬝ᵥ (r⁻¹ • u) = 1
      rw [smul_dotProduct, dotProduct_smul, ← r2, smul_eq_mul, smul_eq_mul]
      field_simp
    have e := hP _ hw
    rw [Jac_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at e
    have e2 := congrArg (fun X => (r * r * (r * r)) • X) e
    simp only [smul_smul] at e2
    have a1 : r * r * (r * r) * (r⁻¹ * r⁻¹ * (r⁻¹ * r⁻¹)) = 1 := by field_simp
    have a2 : r * r * (r * r) * (r⁻¹ * r⁻¹) = r * r := by field_simp
    rw [a1, a2, one_smul, r2] at e2
    exact e2

lemma polar_facts {R : ι → ι → ι → ι → ℝ} (h : ∀ u, Jac R u * Jac R u = (u ⬝ᵥ u) • Jac R u)
    (a b : ι → ℝ) (hab : a ⬝ᵥ b = 0) :
    Jac R a * Pol R a b + Pol R a b * Jac R a = (a ⬝ᵥ a) • Pol R a b ∧
    Pol R a b * Pol R a b + Jac R a * Jac R b + Jac R b * Jac R a = (a ⬝ᵥ a) • Jac R b + (b ⬝ᵥ b) • Jac R a := by
  have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hab
  have E : ∀ t : ℝ, (Jac R a + t • Pol R a b + (t * t) • Jac R b) * (Jac R a + t • Pol R a b + (t * t) • Jac R b) =
      (a ⬝ᵥ a + t * t * (b ⬝ᵥ b)) • (Jac R a + t • Pol R a b + (t * t) • Jac R b) := by
    intro t
    rw [← Jac_add, h]
    congr 1
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hab, hba]; ring
  have ha := h a
  have hb := h b
  obtain ⟨A, hA⟩ : ∃ A, A = Jac R a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Jac R b := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Pol R a b := ⟨_, rfl⟩
  rw [← hA] at ha; rw [← hB] at hb
  simp only [← hA, ← hB, ← hC] at E ⊢
  have X : ∀ t : ℝ, (A + t • C + (t * t) • B) * (A + t • C + (t * t) • B) =
      A * A + t • (A * C + C * A) + (t * t) • (C * C + A * B + B * A) + (t * t * t) • (B * C + C * B) +
        (t * t * t * t) • (B * B) := by
    intro t
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    module
  have e1 := E 1
  have e2 := E (-1)
  have e3 := E 2
  have e4 := E (-2)
  rw [X, ha, hb] at e1 e2 e3 e4
  constructor
  · linear_combination (norm := module) (2/3 : ℝ) • e1 - (2/3 : ℝ) • e2 - (1/12 : ℝ) • e3 + (1/12 : ℝ) • e4
  · linear_combination (norm := module) (1/2 : ℝ) • e1 + (1/2 : ℝ) • e2

lemma Jac_polar (R : ι → ι → ι → ι → ℝ) (u v : ι → ℝ) : Jac R (u + v) = Jac R u + Pol R u v + Jac R v := by
  have := Jac_add R 1 u v
  simpa using this

lemma Pol_comm (R : ι → ι → ι → ι → ℝ) (u v : ι → ℝ) : Pol R u v = Pol R v u := by
  ext l i
  simp only [Pol, of_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma Pol_add (R : ι → ι → ι → ι → ℝ) (u w v : ι → ℝ) : Pol R (u + w) v = Pol R u v + Pol R w v := by
  ext l i
  simp only [Pol, of_apply, Matrix.add_apply, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- Curvature data in terms of the Jacobi operators, which are projections of rank seven. -/
structure Cur (R : ι → ι → ι → ι → ℝ) : Prop where
  sy : ∀ u, (Jac R u)ᵀ = Jac R u
  zr : ∀ u, Jac R u *ᵥ u = 0
  ks : ∀ u v, (Jac R u *ᵥ v) ⬝ᵥ v = (Jac R v *ᵥ u) ⬝ᵥ u
  sq : ∀ u, Jac R u * Jac R u = (u ⬝ᵥ u) • Jac R u
  tr : ∀ u, u ⬝ᵥ u = 1 → (Jac R u).trace = 7

lemma quad (R : ι → ι → ι → ι → ℝ) (u v : ι → ℝ) :
    (Jac R u *ᵥ v) ⬝ᵥ v = ∑ i, ∑ j, ∑ k, ∑ l, v i * u j * u k * v l * R i j k l := by
  simp only [mulVec, dotProduct, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma mkCur {R : ι → ι → ι → ι → ℝ} (r1 : ∀ i j k l, R i j k l = -R j i k l)
    (r2 : ∀ i j k l, R i j k l = -R i j l k) (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (hP : ∀ u : ι → ℝ, ∑ i, u i * u i = 1 → Jac R u * Jac R u = Jac R u ∧ (Jac R u).trace = 7) : Cur R := by
  have pr : ∀ i j k l, R i j k l = R k l i j := by
    intro i j k l
    linarith [r3 i j k l, r3 j k l i, r3 k l i j, r3 l i j k, r1 i j k l, r2 i j k l, r1 j k i l,
      r2 j k i l, r1 k i j l, r2 k i j l, r1 j k l i, r2 j k l i, r1 k l j i, r2 k l j i,
      r1 l j k i, r2 l j k i, r1 k l i j, r2 k l i j, r1 l i k j, r2 l i k j, r1 i k l j,
      r2 i k l j, r1 l i j k, r2 l i j k, r1 i j l k, r2 i j l k, r1 j l i k, r2 j l i k]
  have fl : ∀ i j k l, R i j k l = R j i l k := fun i j k l => by rw [r1, r2, neg_neg]
  refine ⟨?_, ?_, ?_, homog fun u hu => (hP u hu).1, fun u hu => (hP u hu).2⟩
  · intro u
    ext l i
    simp only [transpose_apply, of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [fl l k j i, pr k l i j]; ring
  · intro u
    ext l
    simp only [mulVec, dotProduct, of_apply, Finset.sum_mul, Pi.zero_apply]
    have e : ∑ i, ∑ j, ∑ k, u j * u k * R i j k l * u i = -∑ i, ∑ j, ∑ k, u j * u k * R i j k l * u i := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [r1 j i k l]; ring
    linarith
  · intro u v
    rw [quad, quad, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [fl j i l k]; ring

variable {R : ι → ι → ι → ι → ℝ}

lemma Cur.psy (h : Cur R) (u v : ι → ℝ) : (Pol R u v)ᵀ = Pol R u v := by
  have e := Jac_polar R u v
  have e' : Pol R u v = Jac R (u + v) - Jac R u - Jac R v := by rw [e]; abel
  rw [e', transpose_sub, transpose_sub, h.sy, h.sy, h.sy]

lemma Cur.pu (h : Cur R) (u v : ι → ℝ) : Pol R u v *ᵥ u = -(Jac R u *ᵥ v) := by
  have e1 := h.zr (u + (1 : ℝ) • v)
  have e2 := h.zr (u + (-1 : ℝ) • v)
  rw [Jac_add] at e1 e2
  simp only [add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, h.zr] at e1 e2
  linear_combination (norm := module) (1/2 : ℝ) • e1 - (1/2 : ℝ) • e2

lemma Cur.pv (h : Cur R) (u v : ι → ℝ) : Pol R u v *ᵥ v = -(Jac R v *ᵥ u) := by
  rw [Pol_comm, h.pu]

lemma Cur.cyc (h : Cur R) (u v w : ι → ℝ) : Pol R u v *ᵥ w + Pol R w v *ᵥ u + Pol R u w *ᵥ v = 0 := by
  have e := h.pu (u + w) v
  rw [Pol_add, Jac_polar] at e
  simp only [add_mulVec, mulVec_add, h.pu] at e
  linear_combination (norm := module) e

lemma sd {M : Matrix ι ι ℝ} (h : Mᵀ = M) (a b : ι → ℝ) : (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (M *ᵥ b) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h]

lemma zero_of_sq {a : ι → ℝ} (h : a ⬝ᵥ a = 0) : a = 0 := dotProduct_self_eq_zero.1 h
lemma nn (a : ι → ℝ) : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

/-- The value of the quadratic form of a projection is the squared length of the image. -/
lemma Cur.val (h : Cur R) {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) (v : ι → ℝ) :
    (Jac R u *ᵥ v) ⬝ᵥ (Jac R u *ᵥ v) = (Jac R u *ᵥ v) ⬝ᵥ v := by
  rw [← sd (h.sy u), mulVec_mulVec, h.sq, hu, one_smul]

lemma Cur.jj (h : Cur R) {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) (v : ι → ℝ) : Jac R u *ᵥ (Jac R u *ᵥ v) = Jac R u *ᵥ v := by
  rw [mulVec_mulVec, h.sq, hu, one_smul]

lemma Cur.k0 (h : Cur R) {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) (v : ι → ℝ) : 0 ≤ (Jac R u *ᵥ v) ⬝ᵥ v := by
  rw [← h.val hu]; exact nn _

lemma Cur.zero_of (h : Cur R) {u v : ι → ℝ} (hu : u ⬝ᵥ u = 1) (h0 : (Jac R u *ᵥ v) ⬝ᵥ v = 0) : Jac R u *ᵥ v = 0 :=
  zero_of_sq (by rw [h.val hu, h0])

lemma Cur.def1 (h : Cur R) {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) (v : ι → ℝ) :
    (Jac R u *ᵥ v - v) ⬝ᵥ (Jac R u *ᵥ v - v) = v ⬝ᵥ v - (Jac R u *ᵥ v) ⬝ᵥ v := by
  simp only [sub_dotProduct, dotProduct_sub, h.val hu, dotProduct_comm v (Jac R u *ᵥ v)]; ring

lemma Cur.k1 (h : Cur R) {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) (v : ι → ℝ) : (Jac R u *ᵥ v) ⬝ᵥ v ≤ v ⬝ᵥ v := by
  have := h.def1 hu v
  linarith [nn (Jac R u *ᵥ v - v)]

lemma Cur.one_of (h : Cur R) {u v : ι → ℝ} (hu : u ⬝ᵥ u = 1) (h0 : (Jac R u *ᵥ v) ⬝ᵥ v = v ⬝ᵥ v) :
    Jac R u *ᵥ v = v :=
  sub_eq_zero.1 (zero_of_sq (by rw [h.def1 hu, h0, sub_self]))

lemma scale {v : ι → ℝ} (hv : v ≠ 0) : ∃ r : ℝ, r ≠ 0 ∧ (r • v) ⬝ᵥ (r • v) = 1 := by
  have hp : 0 < v ⬝ᵥ v := lt_of_le_of_ne (nn v) fun e => hv (zero_of_sq e.symm)
  refine ⟨(Real.sqrt (v ⬝ᵥ v))⁻¹, inv_ne_zero (Real.sqrt_pos.2 hp).ne', ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le,
    inv_mul_cancel₀ hp.ne']

def Comp (R : ι → ι → ι → ι → ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  (u ⬝ᵥ u) • 1 - vecMulVec u u - Jac R u

lemma Comp_apply (u v : ι → ℝ) :
    Comp R u *ᵥ v = (u ⬝ᵥ u) • v - (u ⬝ᵥ v) • u - Jac R u *ᵥ v := by
  simp [Comp, sub_mulVec, smul_mulVec, vecMulVec_mulVec]

lemma Comp_sy (h : Cur R) (u : ι → ℝ) : (Comp R u)ᵀ = Comp R u := by
  simp [Comp, h.sy, transpose_vecMulVec]

lemma Comp_self (h : Cur R) (u : ι → ℝ) : Comp R u *ᵥ u = 0 := by
  simp [Comp_apply, h.zr]

lemma Comp_ks (h : Cur R) (u v : ι → ℝ) :
    (Comp R u *ᵥ v) ⬝ᵥ v = (Comp R v *ᵥ u) ⬝ᵥ u := by
  simp only [Comp_apply, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [h.ks u v, dotProduct_comm u v]
  ring

lemma Comp_sq (h : Cur R) (u : ι → ℝ) :
    Comp R u * Comp R u = (u ⬝ᵥ u) • Comp R u := by
  have hh : vecMulVec u u * vecMulVec u u = (u ⬝ᵥ u) • vecMulVec u u := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  simp only [Comp, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    hh, h.sq, smul_sub, mul_vecMulVec, h.zr, zero_vecMulVec, vecMulVec_mul,
    ← mulVec_transpose, h.sy, vecMulVec_zero, sub_zero, smul_mulVec, one_mulVec, smul_vecMulVec]
  module
lemma Comp_norm (h : Cur R) (u v : ι → ℝ) :
    (Comp R u *ᵥ v) ⬝ᵥ (Comp R u *ᵥ v) = (u ⬝ᵥ u) * ((Comp R u *ᵥ v) ⬝ᵥ v) := by
  rw [← sd (Comp_sy h u), mulVec_mulVec, Comp_sq h, smul_mulVec, smul_dotProduct, smul_eq_mul]

lemma Comp_rev (h : Cur R) {u v : ι → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hh : Comp R u *ᵥ v = 0) : Comp R v *ᵥ u = 0 := by
  apply zero_of_sq
  rw [Comp_norm h, hv, ← Comp_ks h, hh, zero_dotProduct, mul_zero]

lemma Comp_rev_any (h : Cur R) {u v : ι → ℝ} (hh : Comp R u *ᵥ v = 0) :
    Comp R v *ᵥ u = 0 := by
  apply zero_of_sq
  rw [Comp_norm h, ← Comp_ks h, hh, zero_dotProduct, mul_zero]

def CPol (R : ι → ι → ι → ι → ℝ) (u v : ι → ℝ) : Matrix ι ι ℝ :=
  (2 * (u ⬝ᵥ v)) • 1 - vecMulVec u v - vecMulVec v u - Pol R u v

lemma Comp_add (t : ℝ) (u v : ι → ℝ) :
    Comp R (u + t • v) = Comp R u + t • CPol R u v + (t * t) • Comp R v := by
  simp only [Comp, CPol, Jac_add, add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
     add_vecMulVec, vecMulVec_add, smul_vecMulVec, vecMulVec_smul, dotProduct_comm v u]
  module

lemma CPol_sy (h : Cur R) (u v : ι → ℝ) : (CPol R u v)ᵀ = CPol R u v := by
  simp [CPol, h.psy, transpose_vecMulVec]
  abel

lemma CPol_comm (u v : ι → ℝ) : CPol R u v = CPol R v u := by
  simp only [CPol, dotProduct_comm v u, Pol_comm R v u]
  abel

lemma CPol_apply_self (h : Cur R) (u v : ι → ℝ) : CPol R u v *ᵥ u = -(Comp R u *ᵥ v) := by
  simp only [CPol, Comp_apply, sub_mulVec, smul_mulVec, one_mulVec, h.pu,
    vecMulVec_mulVec, op_smul_eq_smul, dotProduct_comm v u]
  module

lemma CPol_cyc (h : Cur R) (u v w : ι → ℝ) :
    CPol R u v *ᵥ w + CPol R w v *ᵥ u + CPol R u w *ᵥ v = 0 := by
  simp only [CPol, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_comm w u, dotProduct_comm w v, dotProduct_comm v u]
  linear_combination (norm := module) -(h.cyc u v w)

lemma CPol_facts (h : Cur R) (u v : ι → ℝ) (huv : u ⬝ᵥ v = 0) :
    Comp R u * CPol R u v + CPol R u v * Comp R u = (u ⬝ᵥ u) • CPol R u v ∧
    CPol R u v * CPol R u v + Comp R u * Comp R v + Comp R v * Comp R u =
      (u ⬝ᵥ u) • Comp R v + (v ⬝ᵥ v) • Comp R u := by
  have hvu : v ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
  have E : ∀ t : ℝ, (Comp R u + t • CPol R u v + (t * t) • Comp R v) *
      (Comp R u + t • CPol R u v + (t * t) • Comp R v) =
      (u ⬝ᵥ u + (t * t) * (v ⬝ᵥ v)) • (Comp R u + t • CPol R u v + (t * t) • Comp R v) := by
    intro t
    rw [← Comp_add, Comp_sq h]
    congr 1
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, huv, hvu]
    ring
  constructor
  · have e1 := E 1
    have e2 := E (-1)
    have e3 := E 2
    have e4 := E (-2)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Comp_sq h] at e1 e2 e3 e4
    linear_combination (norm := module) (2/3 : ℝ) • e1 - (2/3 : ℝ) • e2 -
      (1/12 : ℝ) • e3 + (1/12 : ℝ) • e4
  · have e1 := E 1
    have e2 := E (-1)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Comp_sq h] at e1 e2
    linear_combination (norm := module) (1/2 : ℝ) • e1 + (1/2 : ℝ) • e2

lemma Comp_eq_of_pair (h : Cur R) {w x : ι → ℝ} (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1)
    (ha : Jac R w *ᵥ x = x)
    (he : ∀ v, v ⬝ᵥ w = 0 → v ⬝ᵥ x = 0 → Jac R w *ᵥ v = Jac R x *ᵥ v) :
    w ⬝ᵥ x = 0 ∧ Comp R w = Comp R x := by
  have orth : w ⬝ᵥ x = 0 := by
    rw [← ha, ← sd (h.sy w), h.zr, zero_dotProduct]
  have orth' : x ⬝ᵥ w = 0 := by rwa [dotProduct_comm]
  have zw : Comp R w *ᵥ x = 0 := by simp [Comp_apply, hw, orth, ha]
  have zx := Comp_rev_any h zw
  constructor
  · exact orth
  · apply Matrix.ext_of_mulVec_single
    intro i
    let v : ι → ℝ := Pi.single i (1 : ℝ)
    let z := v - (v ⬝ᵥ w) • w - (v ⬝ᵥ x) • x
    have z1 : z ⬝ᵥ w = 0 := by simp [z, sub_dotProduct, smul_dotProduct, hw, orth']
    have z2 : z ⬝ᵥ x = 0 := by simp [z, sub_dotProduct, smul_dotProduct, hx, orth]
    have z1' : w ⬝ᵥ z = 0 := by rwa [dotProduct_comm]
    have z2' : x ⬝ᵥ z = 0 := by rwa [dotProduct_comm]
    have ze : Comp R w *ᵥ z = Comp R x *ᵥ z := by simp [Comp_apply, z1', z2', hw, hx, he _ z1 z2]
    have ve : v = z + (v ⬝ᵥ w) • w + (v ⬝ᵥ x) • x := by dsimp [z]; abel
    change Comp R w *ᵥ v = Comp R x *ᵥ v
    conv_lhs => rw [ve]
    conv_rhs => rw [ve]
    simp [mulVec_add, mulVec_smul, Comp_self h, zw, zx, ze]

lemma CPol_eq_zero_of_same (h : Cur R) {w x : ι → ℝ} (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1)
    (horth : w ⬝ᵥ x = 0) (he : Comp R w = Comp R x) : CPol R w x = 0 := by
  have hsq := (CPol_facts h w x horth).2
  rw [← he, Comp_sq h, hw, hx, one_smul] at hsq
  have hzero : CPol R w x * CPol R w x = 0 := by
    linear_combination (norm := abel) hsq
  apply Matrix.ext_of_mulVec_single
  intro i
  simp only [zero_mulVec]
  apply zero_of_sq
  rw [← sd (CPol_sy h w x), mulVec_mulVec, hzero, zero_mulVec, zero_dotProduct]


lemma CPol_add (u v z : ι → ℝ) : CPol R (u + v) z = CPol R u z + CPol R v z := by
  simp only [CPol, add_dotProduct, Pol_add, add_vecMulVec, vecMulVec_add]
  module

lemma CPol_smul (t : ℝ) (u v : ι → ℝ) : CPol R (t • u) v = t • CPol R u v := by
  have pol : Pol R (t • u) v = t • Pol R u v := by
    ext l i
    simp only [Pol, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [CPol, pol, smul_dotProduct, smul_eq_mul, smul_vecMulVec, vecMulVec_smul]
  module

lemma same_plane (h : Cur R) {w x : ι → ℝ} (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1)
    (hwx : w ⬝ᵥ x = 0) (he : Comp R w = Comp R x) (a b : ℝ) :
    Comp R (a • w + b • x) = (a * a + b * b) • Comp R w := by
  have hscale : ∀ (t : ℝ) (u : ι → ℝ), Comp R (t • u) = (t * t) • Comp R u := by
    intro t u
    simp only [Comp, smul_dotProduct, dotProduct_smul, smul_eq_mul, Jac_smul, smul_vecMulVec,
      vecMulVec_smul]
    module
  rw [show a • w + b • x = a • w + (1 : ℝ) • (b • x) by rw [one_smul], Comp_add]
  rw [CPol_smul, CPol_comm w (b • x), CPol_smul, CPol_comm x w]
  all_goals
    simp [CPol_comm (a • w) x, CPol_smul, CPol_eq_zero_of_same h hw hx hwx he, hscale, ← he, add_smul]

lemma polar_offdiag {P B : Matrix ι ι ℝ} (hP : P * P = P) (hB : P * B + B * P = B) :
    P * B * P = 0 ∧ (1 - P) * B * (1 - P) = 0 := by
  have e := congrArg (fun M => P * M * P) hB
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hP] at e
  rw [Matrix.mul_assoc (P * B) P P, hP] at e
  have hzero : P * B * P = 0 := by linear_combination (norm := abel) e
  constructor
  · exact hzero
  · simp only [sub_mul, mul_sub, one_mul, mul_one, hzero, sub_zero]
    linear_combination (norm := abel) -hB

lemma polar_compressions {P B Q : Matrix ι ι ℝ} {s : ℝ}
    (hP : P * P = P)
    (h : B * B + P * Q + Q * P = Q + s • P) :
    (1 - P) * (B * B) * (1 - P) = (1 - P) * Q * (1 - P) ∧
    P * (B * B) * P = s • P - P * Q * P := by
  have he : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have he' : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  constructor
  · have d := congrArg (fun M => (1 - P) * M * (1 - P)) h
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      he, zero_mul, zero_add, smul_zero, add_zero] at d ⊢
    have z : (1 - P) * Q * P * (1 - P) = 0 := by rw [Matrix.mul_assoc _ P, he', mul_zero]
    simpa [z] using d
  · have d := congrArg (fun M => P * M * P) h
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hP,
      Matrix.smul_mul] at d ⊢
    have e : P * Q * P * P = P * Q * P := by rw [Matrix.mul_assoc _ P, hP]
    rw [e] at d
    linear_combination (norm := abel) d

lemma Comp_same_polar_compressions (h : Cur R) {w x v : ι → ℝ}
    (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1) (hwx : w ⬝ᵥ x = 0)
    (hwv : w ⬝ᵥ v = 0) (hxv : x ⬝ᵥ v = 0) (he : Comp R w = Comp R x) :
    let P := Comp R w
    let A := CPol R w v
    let B := CPol R x v
    (1 - P) * (A * A) * (1 - P) = (1 - P) * (B * B) * (1 - P) ∧
    P * (A * A) * P = P * (B * B) * P ∧ A * B + B * A = 0 := by
  dsimp
  have hP : Comp R w * Comp R w = Comp R w := by rw [Comp_sq h, hw, one_smul]
  have a := (CPol_facts h w v hwv).2
  have b := (CPol_facts h x v hxv).2
  rw [hw, one_smul] at a
  rw [hx, one_smul, ← he] at b
  have ea := polar_compressions hP a
  have eb := polar_compressions hP b
  refine ⟨ea.1.trans eb.1.symm, ea.2.trans eb.2.symm, ?_⟩
  have e := (CPol_facts h (w + x) v (by rw [add_dotProduct, hwv, hxv, add_zero])).2
  have n : (w + x) ⬝ᵥ (w + x) = 2 := by
    simp only [add_dotProduct, dotProduct_add, hw, hx, hwx, dotProduct_comm x w]
    norm_num
  have p : Comp R (w + x) = (2 : ℝ) • Comp R w := by
    have e := same_plane h hw hx hwx he 1 1
    norm_num at e
    exact e
  rw [n, p, CPol_add] at e
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul] at e
  linear_combination (norm := module) e - a - b


lemma comp_annihilates_same_kernel (h : Cur R) {u v z : ι → ℝ}
    (hu : u ⬝ᵥ u = 1) (huv : u ⬝ᵥ v = 0) (hz : Comp R u *ᵥ z = 0)
    (hp : CPol R u v = 0) : Comp R v *ᵥ z = 0 := by
  have e := (CPol_facts h u v huv).2
  rw [hp, zero_mul, zero_add, hu, one_smul] at e
  have ee := congrArg (fun M => (M *ᵥ z) ⬝ᵥ z) e
  simp only [add_mulVec, ← mulVec_mulVec, add_dotProduct, hz, mulVec_zero, zero_dotProduct,
    smul_mulVec, smul_zero, add_zero] at ee
  rw [sd (Comp_sy h u), hz, dotProduct_zero] at ee
  exact zero_of_sq (by rw [Comp_norm h, ← ee, mul_zero])

lemma block_polar {n m : Type} [Fintype n] [Fintype m] [DecidableEq m]
    {C Q : Matrix (n ⊕ m) (n ⊕ m) ℝ} {s : ℝ}
    (hC : Cᵀ = C)
    (h1 : fromBlocks 0 0 0 1 * C + C * fromBlocks 0 0 0 1 = C)
    (h2 : C * C + fromBlocks 0 0 0 1 * Q + Q * fromBlocks 0 0 0 1 =
      Q + s • fromBlocks 0 0 0 1) :
    C = fromBlocks 0 C.toBlocks₂₁ᵀ C.toBlocks₂₁ 0 ∧
    Q.toBlocks₁₁ = C.toBlocks₂₁ᵀ * C.toBlocks₂₁ ∧
    Q.toBlocks₂₂ = s • 1 - C.toBlocks₂₁ * C.toBlocks₂₁ᵀ := by
  have hCd : C.toBlocks₁₂ = C.toBlocks₂₁ᵀ := by
    ext i j
    exact (congrFun (congrFun hC (.inl i)) (.inr j)).symm
  have hc := C.fromBlocks_toBlocks
  conv_lhs at h1 => rw [← hc]
  simp only [fromBlocks_multiply, fromBlocks_add, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero] at h1
  have a : C.toBlocks₁₁ = 0 := by simpa using (congrArg toBlocks₁₁ h1).symm
  have d : C.toBlocks₂₂ = 0 := by
    have e : C.toBlocks₂₂ + C.toBlocks₂₂ = C.toBlocks₂₂ := by simpa using congrArg toBlocks₂₂ h1
    exact add_right_cancel (e.trans (zero_add _).symm)
  have cr : C = fromBlocks 0 C.toBlocks₂₁ᵀ C.toBlocks₂₁ 0 := by
    conv_lhs => rw [← hc]
    rw [a, d, hCd]
  refine ⟨cr, ?_, ?_⟩
  · have e := congrArg toBlocks₁₁ h2
    rw [cr, ← Q.fromBlocks_toBlocks] at e
    simpa only [fromBlocks_multiply, fromBlocks_add, fromBlocks_smul, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, Matrix.mul_one, zero_add, add_zero, toBlocks_fromBlocks₁₁, smul_zero] using e.symm
  · have e := congrArg toBlocks₂₂ h2
    rw [cr, ← Q.fromBlocks_toBlocks] at e
    simp only [fromBlocks_multiply, fromBlocks_add, fromBlocks_smul, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, Matrix.mul_one, zero_add, add_zero, toBlocks_fromBlocks₂₂, smul_zero] at e
    linear_combination (norm := abel) e

section Graph
variable {n : Type} [Fintype n] [DecidableEq n]

def graphVec (s t : ℝ) (z : n → ℝ) : n ⊕ n → ℝ := Sum.elim (s • z) ((-t) • z)

lemma graph_dot (s t : ℝ) (u v : n → ℝ) :
    graphVec s t u ⬝ᵥ graphVec s t v = (s * s + t * t) * (u ⬝ᵥ v) := by
  simp only [graphVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  simp_rw [show ∀ (a b c : ℝ), (a * b) * (a * c) = (a * a) * (b * c) by intros; ring,
    ← Finset.mul_sum]
  ring_nf
  rw [show (∑ x, t ^ 2 * u x * v x) = (∑ x, u x * v x) * t ^ 2 by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring]

def graphProj (s t : ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks ((t * t) • 1) ((s * t) • 1) ((s * t) • 1) ((s * s) • 1)

lemma graph_kernel (s t : ℝ) (z : n → ℝ) : graphProj s t *ᵥ graphVec s t z = 0 := by
  simp only [graphProj, graphVec, fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    smul_mulVec, one_mulVec]
  have h1 : (t * t) • (s • z) + (s * t) • ((-t) • z) = 0 := by module
  have h2 : (s * t) • (s • z) + (s * s) • ((-t) • z) = 0 := by module
  rw [h1, h2]
  ext i
  cases i <;> rfl

lemma graph_clique (R : (n ⊕ n) → (n ⊕ n) → (n ⊕ n) → (n ⊕ n) → ℝ)
    (h : Cur R) {s t : ℝ} (hn : s * s + t * t = 1) {e : Fin 5 → n → ℝ}
    (he : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (hproj : Comp R (graphVec s t (e 0)) = graphProj s t)
    (hpol : ∀ i, i ≠ 0 → CPol R (graphVec s t (e 0)) (graphVec s t (e i)) = 0) :
    ∃ g : Fin 5 → n ⊕ n → ℝ, (∀ i j, g i ⬝ᵥ g j = if i = j then 1 else 0) ∧
      ∀ i j, i ≠ j → Jac R (g i) *ᵥ g j = g j := by
  let g := fun i => graphVec s t (e i)
  have hg (i j : Fin 5) : g i ⬝ᵥ g j = if i = j then 1 else 0 := by
    simp [g, graph_dot, hn, he]
  have p0 (j : Fin 5) : Comp R (g 0) *ᵥ g j = 0 := by
    exact hproj ▸ graph_kernel s t _
  refine ⟨g, hg, fun i j hij => ?_⟩
  have hi : g i ⬝ᵥ g i = 1 := by simp [hg]
  have hj : g i ⬝ᵥ g j = 0 := by simp [hg, hij]
  have hc : Comp R (g i) *ᵥ g j = 0 := by
    by_cases hh : i = 0
    · subst i
      exact p0 j
    have horth : g 0 ⬝ᵥ g i = 0 := by simp [hg, Ne.symm hh]
    exact comp_annihilates_same_kernel h (by simp [hg]) horth (p0 j) (hpol i hh)
  rw [Comp_apply, hi, hj, one_smul, zero_smul, sub_zero, sub_eq_zero] at hc
  exact hc.symm

end Graph

def vleft {n m : Type} (u : n → ℝ) : n ⊕ m → ℝ := Sum.elim u 0
def vright {n m : Type} (v : m → ℝ) : n ⊕ m → ℝ := Sum.elim 0 v

lemma dot_left {n m : Type} [Fintype n] [Fintype m] (u v : n → ℝ) :
    (vleft u : n ⊕ m → ℝ) ⬝ᵥ vleft v = u ⬝ᵥ v := by
  simp [vleft, dotProduct, Fintype.sum_sum_type]

lemma dot_right {n m : Type} [Fintype n] [Fintype m] (u v : m → ℝ) :
    (vright u : n ⊕ m → ℝ) ⬝ᵥ vright v = u ⬝ᵥ v := by
  simp [vright, dotProduct, Fintype.sum_sum_type]

lemma comp_trace (R : Fin 8 ⊕ Fin 8 → Fin 8 ⊕ Fin 8 → Fin 8 ⊕ Fin 8 → Fin 8 ⊕ Fin 8 → ℝ)
    (h : Cur R) {u : Fin 8 ⊕ Fin 8 → ℝ} (hu : u ⬝ᵥ u = 1) :
    (Comp R u).trace = 8 := by
  simp [Comp, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_vecMulVec, h.tr u hu, hu]
  norm_num

lemma comp_fixed_of_dot (h : Cur R) {u v : ι → ℝ} (hu : u ⬝ᵥ u = 1)
    (e : (Comp R u *ᵥ v) ⬝ᵥ v = v ⬝ᵥ v) : Comp R u *ᵥ v = v := by
  apply sub_eq_zero.mp
  apply zero_of_sq
  simp only [sub_dotProduct, dotProduct_sub, Comp_norm h, hu, one_mul,
    dotProduct_comm v (Comp R u *ᵥ v), e, sub_self]

lemma eq_proj_of_fixed_left
    (R : (Fin 8 ⊕ Fin 8) → (Fin 8 ⊕ Fin 8) → (Fin 8 ⊕ Fin 8) → (Fin 8 ⊕ Fin 8) → ℝ)
    (h : Cur R) {u : Fin 8 ⊕ Fin 8 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hf : ∀ i : Fin 8, Comp R u *ᵥ vleft (Pi.single i 1) = vleft (Pi.single i 1)) :
    Comp R u = fromBlocks 1 0 0 0 := by
  let Q := Comp R u
  have sv (i : Fin 8) : vleft (Pi.single i 1) = (Pi.single (Sum.inl i) 1 : Fin 8 ⊕ Fin 8 → ℝ) := by
    ext j; cases j <;> simp [vleft, Pi.single_apply]
  have a (i : Fin 8) : Q.col (.inl i) = Pi.single (.inl i) 1 := by
    have e := hf i
    rwa [sv, mulVec_single_one] at e
  have b : Q.toBlocks₁₁ = 1 := by
    ext i j
    have e := congrFun (a j) (.inl i)
    simpa [Matrix.toBlocks₁₁, Matrix.col, Pi.single_apply, Matrix.one_apply, eq_comm] using e
  have c : Q.toBlocks₂₁ = 0 := by
    ext i j
    have e := congrFun (a j) (.inr i)
    simpa [Matrix.toBlocks₂₁, Matrix.col, Pi.single_apply] using e
  have d : Q.toBlocks₁₂ = 0 := by
    ext i j
    have e := congrFun (congrFun (Comp_sy h u) (.inr j)) (.inl i)
    have e0 := congrFun (congrFun c j) i
    change Q (.inr j) (.inl i) = 0 at e0
    change Q (.inl i) (.inr j) = 0
    exact (show Q (.inl i) (.inr j) = Q (.inr j) (.inl i) from e).trans e0
  let F := Q.toBlocks₂₂
  have qr : Q = fromBlocks 1 0 0 F := by
    conv_lhs => rw [← Q.fromBlocks_toBlocks]
    rw [b, c, d]
  have hsq : F * F = F := by
    have e := Comp_sq h u
    rw [hu, one_smul] at e
    change Q * Q = Q at e
    rw [qr] at e
    simpa [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, fromBlocks_inj] using e
  have tt : F.trace = 0 := by
    have e := comp_trace R h hu
    change Q.trace = 8 at e
    have es : (fromBlocks (1 : Matrix (Fin 8) (Fin 8) ℝ) 0 0 F).trace = 8 + F.trace := by
      simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.one_apply, fromBlocks]
    rw [qr, es] at e
    linarith
  have iF : IsIdempotentElem F.toLin' := by
    change F.toLin' ∘ₗ F.toLin' = F.toLin'
    rw [← Matrix.toLin'_mul, hsq]
  have eF := (LinearMap.IsIdempotentElem.trace_eq_zero_iff iF).mp (by simpa using tt)
  have h0 : F = 0 := Matrix.toLin'.injective (eF.trans (map_zero _).symm)
  exact qr.trans (by rw [h0])

lemma comp_fixed_right_of_block
    (R : (Fin 8 ⊕ Fin 8) → (Fin 8 ⊕ Fin 8) → (Fin 8 ⊕ Fin 8) → (Fin 8 ⊕ Fin 8) → ℝ)
    (h : Cur R) {u : Fin 8 ⊕ Fin 8 → ℝ} (hu : u ⬝ᵥ u = 1)
    {f : Fin 8 → ℝ} {B : Matrix (Fin 8) (Fin 8) ℝ}
    (hq : (Comp R u).toBlocks₂₂ = 1 - B * Bᵀ) (hf : Bᵀ *ᵥ f = 0) :
    Comp R u *ᵥ vright f = vright f := by
  apply comp_fixed_of_dot h hu
  rw [← (Comp R u).fromBlocks_toBlocks]
  simp only [vright, fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr, mulVec_zero,
    zero_add, dotProduct, Fintype.sum_sum_type, mul_zero, Finset.sum_const_zero, hq,
    sub_mulVec, one_mulVec, ← mulVec_mulVec, hf, sub_zero]
  simp
 
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix LinearMap

variable {K n : Type} [Field K] [CharZero K] [Fintype n] [DecidableEq n]

lemma skew_dot {A : Matrix n n K} (h : Aᵀ = -A) (u v : n → K) :
    u ⬝ᵥ (A *ᵥ v) = -(v ⬝ᵥ (A *ᵥ u)) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec, neg_dotProduct, dotProduct_comm]

lemma skew_rank_even {A : Matrix n n K} (hA : Aᵀ = -A) : Even A.rank := by
  let F := A.toLin'
  let U := F.ker
  obtain ⟨W, hW⟩ := U.exists_isCompl
  let B := A.toBilin'.restrict W
  let e := Module.finBasis K W
  let G := LinearMap.BilinForm.toMatrix e B
  have gval (v w : W) : B v w = (v : n → K) ⬝ᵥ (A *ᵥ (w : n → K)) := by
    exact Matrix.toBilin'_apply' A _ _
  have skew (v w : W) : B v w = -B w v := by
    rw [gval, gval, skew_dot hA]
  have gskew : Gᵀ = -G := by
    ext i j
    change G j i = -(G i j)
    simp only [G, LinearMap.BilinForm.toMatrix_apply]
    exact skew _ _
  have ker (v : W) (hv : ∀ w : W, B w v = 0) : v = 0 := by
    have q (w : n → K) : w ⬝ᵥ (A *ᵥ (v : n → K)) = 0 := by
      have hw : w ∈ U ⊔ W := hW.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
      rw [add_dotProduct, skew_dot hA u]
      change A *ᵥ u = 0 at hu
      rw [hu, dotProduct_zero, neg_zero, zero_add]
      simpa only [gval] using hv ⟨z, hz⟩
    have q2 : A *ᵥ (v : n → K) = 0 := by
      ext i
      simpa using q (Pi.single i 1)
    apply Subtype.ext
    exact Submodule.disjoint_def.1 hW.disjoint _ q2 v.property
  have hB : B.Nondegenerate := by
    change LinearMap.Nondegenerate B
    refine ⟨?_, ker⟩
    intro v hv
    apply ker
    intro w
    rw [skew, hv, neg_zero]
  have nd : G.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero e).mp hB
  have h_even : Even (Module.finrank K W) := by
    by_contra he
    have ho : Odd (Module.finrank K W) := Nat.not_even_iff_odd.mp he
    have t := congrArg Matrix.det gskew
    have t0 : G.det = -G.det := by simpa [Matrix.det_transpose, Matrix.det_neg, ho.neg_pow] using t
    apply nd
    have e0 : (2 : K) * G.det = 0 := by calc
      (2 : K) * G.det = G.det + -G.det := by rw [two_mul, ← t0]
      _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp e0).resolve_left two_ne_zero
  suffices hr : A.rank = Module.finrank K W by rwa [hr]
  have r := LinearMap.finrank_range_add_finrank_ker F
  have s := Submodule.finrank_add_eq_of_isCompl hW
  have eRank : A.rank = Module.finrank K F.range :=
    A.rank_eq_finrank_range_toLin (Pi.basisFun K n) (Pi.basisFun K n)
  change Module.finrank K F.range + Module.finrank K U = _ at r
  omega

lemma skew_sqzero_rank_le_two {A : Matrix (Fin 6) (Fin 6) K}
    (hs : Aᵀ = -A) (hz : A * A = 0) : A.rank ≤ 2 := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  norm_num at h
  obtain ⟨r, hr⟩ := skew_rank_even hs
  omega

lemma skew_rank_ge_two {A : Matrix n n K} (hs : Aᵀ = -A) (ha : A ≠ 0) : 2 ≤ A.rank := by
  have hr : A.rank ≠ 0 := by
    intro h
    apply ha
    let F := A.toLin'
    have eRank : A.rank = Module.finrank K F.range :=
      A.rank_eq_finrank_range_toLin (Pi.basisFun K n) (Pi.basisFun K n)
    have hz : F.range = ⊥ := Submodule.finrank_eq_zero.mp (eRank.symm.trans h)
    apply Matrix.toLin'.injective
    rw [map_zero, ← LinearMap.range_eq_bot, hz]
  obtain ⟨r, hh⟩ := skew_rank_even hs
  omega

lemma skew_sqzero_prod {A B : Matrix (Fin 6) (Fin 6) K}
    (ha : Aᵀ = -A) (hb : Bᵀ = -B) (qa : A * A = 0) (qb : B * B = 0)
    (hp : A * B + B * A = 0) : A * B = 0 := by
  by_contra hz
  have hc : (A * B)ᵀ = -(A * B) := by
    rw [transpose_mul, ha, hb, neg_mul_neg]
    exact eq_neg_of_add_eq_zero_right (add_comm (A * B) (B * A) ▸ hp)
  let F := A.toLin'
  let G := (A * B).toLin'
  have hFG : G.range ≤ F.range := by
    rw [show G = F ∘ₗ B.toLin' from Matrix.toLin'_mul _ _]
    exact LinearMap.range_comp_le_range .. 
  have e1 : A.rank = Module.finrank K F.range :=
    A.rank_eq_finrank_range_toLin (Pi.basisFun K _) (Pi.basisFun K _)
  have e2 : (A * B).rank = Module.finrank K G.range :=
    (A * B).rank_eq_finrank_range_toLin (Pi.basisFun K _) (Pi.basisFun K _)
  have e := Submodule.finrank_mono hFG
  have a := skew_sqzero_rank_le_two ha qa
  have b := skew_rank_ge_two hc hz
  have eFG := Submodule.eq_of_le_of_finrank_le hFG (by omega)
  let L := B.toLin'
  have hLG : G.range ≤ L.range := by
    have he : A * B = -(B * A) := eq_neg_of_add_eq_zero_left hp
    rw [show G = -(L ∘ₗ F) by dsimp [G, L, F]; rw [he, map_neg, Matrix.toLin'_mul]]
    simpa using LinearMap.range_comp_le_range F L
  have rL : B.rank = Module.finrank K L.range :=
    B.rank_eq_finrank_range_toLin (Pi.basisFun K _) (Pi.basisFun K _)
  have rL' := skew_sqzero_rank_le_two hb qb
  have eGL := Submodule.eq_of_le_of_finrank_le hLG (by omega)
  have hFker : F.range ≤ F.ker := by
    rw [LinearMap.range_le_ker_iff, ← Matrix.toLin'_mul, qa, map_zero]
  apply hz
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, map_zero, ← LinearMap.range_le_ker_iff]
  exact (eGL.symm.trans eFG) ▸ hFker


lemma skew_family_isotropic {κ : Type} (A : κ → Matrix (Fin 6) (Fin 6) K)
    (hs : ∀ a, (A a)ᵀ = -A a) (hz : ∀ a, A a * A a = 0)
    (hp : ∀ a b, A a * A b + A b * A a = 0) :
    ∃ W : Submodule K (Fin 6 → K), Module.finrank K W ≤ 3 ∧ ∀ a, (A a).toLin'.range ≤ W := by
  classical
  let W : Submodule K (Fin 6 → K) := ⨆ a, (A a).toLin'.range
  have mem : ∀ a, (A a).toLin'.range ≤ W := fun a => le_iSup (fun a => (A a).toLin'.range) a
  have orth : ∀ a, W ≤ (A a).toLin'.ker := by
    intro a
    apply iSup_le
    intro b
    rw [LinearMap.range_le_ker_iff, ← Matrix.toLin'_mul, skew_sqzero_prod (hs a) (hs b) (hz a) (hz b) (hp a b),
      map_zero]
  let D : Matrix (Fin 6) (Fin (Module.finrank K W)) K :=
    Matrix.of fun i j => ((Module.finBasis K W j : W) : Fin 6 → K) i
  have dcol (j : Fin (Module.finrank K W)) : D.col j = (Module.finBasis K W j : W) := rfl
  have hd : D.rank = Module.finrank K W := by
    rw [← Matrix.rank_transpose]
    refine (LinearIndependent.rank_matrix ?_).trans (Fintype.card_fin _)
    change LinearIndependent K D.col
    change LinearIndependent K (fun j => D.col j)
    simp_rw [dcol]
    exact (Module.finBasis K W).linearIndependent.map' W.subtype (by simp)
  have dz : Dᵀ * D = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
    change D.col i ⬝ᵥ D.col j = 0
    have all (u : Fin 6 → K) (hu : u ∈ W) : u ⬝ᵥ D.col j = 0 := by
      let E : Submodule K (Fin 6 → K) := (Matrix.toLin' (vecMulVec (1 : Fin 1 → K) (D.col j))).ker
      have go : W ≤ E := by
        apply iSup_le
        intro a u hu
        obtain ⟨v, rfl⟩ := hu
        have dv : (A a).toLin' (D.col j) = 0 := orth a (by rw [dcol]; exact (Module.finBasis K W j).property)
        have eq0 : ((A a) *ᵥ v) ⬝ᵥ D.col j = 0 := by
          rw [dotProduct_comm, skew_dot (hs a)]
          change -(v ⬝ᵥ (A a).toLin' (D.col j)) = 0
          rw [dv, dotProduct_zero, neg_zero]
        show (vecMulVec (1 : Fin 1 → K) (D.col j)) *ᵥ ((A a) *ᵥ v) = 0
        rw [vecMulVec_mulVec, dotProduct_comm, eq0, MulOpposite.op_zero, zero_smul]
      have e0 : vecMulVec (1 : Fin 1 → K) (D.col j) *ᵥ u = 0 := go hu
      rw [vecMulVec_mulVec, op_smul_eq_smul] at e0
      have e1 := congrFun e0 0
      simpa [Pi.smul_apply, smul_eq_mul, dotProduct_comm] using e1
    exact all _ (by rw [dcol]; exact (Module.finBasis K W i).property)
  have hsum := Matrix.rank_add_rank_le_card_of_mul_eq_zero dz
  rw [Matrix.rank_transpose, hd, Fintype.card_fin] at hsum
  exact ⟨W, by omega, mem⟩


lemma skew_possibly_singular_compress {W : Submodule ℂ (Fin 6 → ℂ)} (hd : Module.finrank ℂ W ≤ 3) :
    ∃ D : Matrix (Fin 3) (Fin 6) ℂ, ∀ v ∈ W, D *ᵥ v = 0 → v = 0 := by
  obtain ⟨U, hu⟩ := W.exists_isCompl
  let e := Module.finBasis ℂ W
  let z : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := LinearMap.pi fun i =>
    if h : i.val < Module.finrank ℂ W then
      (e.coord ⟨i.val, h⟩).comp (W.projectionOnto U hu) else 0
  refine ⟨LinearMap.toMatrix' z, ?_⟩
  intro v hv hh
  have hz : z v = 0 := by rwa [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix'] at hh
  have he : e.repr ⟨v, hv⟩ = 0 := by
    ext j
    have hj : (Fin.castLE hd j).val < Module.finrank ℂ W := j.isLt
    have eq := congrFun hz (Fin.castLE hd j)
    have hw := Submodule.projectionOnto_apply_left hu (⟨v, hv⟩ : W)
    simpa [z, hj, Module.Basis.coord_apply, hw] using eq
  have h0 : (⟨v, hv⟩ : W) = 0 := e.repr.injective (he.trans (map_zero _).symm)
  exact congrArg Subtype.val h0

lemma skew_compress_inj {D : Matrix (Fin 3) (Fin 6) ℂ} {W : Submodule ℂ (Fin 6 → ℂ)}
    (hD : ∀ v ∈ W, D *ᵥ v = 0 → v = 0) {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hs : Aᵀ = -A) (hr : A.toLin'.range ≤ W) (hDA : D * A * Dᵀ = 0) : A = 0 := by
  have dl : ∀ u, D *ᵥ (A *ᵥ u) = 0 → A *ᵥ u = 0 := by
    intro u
    exact hD _ (hr ⟨u, rfl⟩)
  have zer : A * Dᵀ = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [zero_mulVec, ← mulVec_mulVec]
    apply dl
    rw [mulVec_mulVec, mulVec_mulVec, hDA, zero_mulVec]
  have tr := congrArg Matrix.transpose zer
  rw [transpose_mul, transpose_transpose, hs] at tr
  have tr0 : D * A = 0 := by simpa only [Matrix.mul_neg, Matrix.transpose_zero, neg_eq_zero] using tr
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  apply dl
  rw [mulVec_mulVec, tr0, zero_mulVec]

lemma skew_three_zero {X : Matrix (Fin 3) (Fin 3) ℂ} (h : Xᵀ = -X)
    (a : X 0 1 = 0) (b : X 0 2 = 0) (c : X 1 2 = 0) : X = 0 := by
  have h' (i j : Fin 3) : X j i = -X i j := congrFun (congrFun h i) j
  have hdiag (i : Fin 3) : X i i = 0 := by
    have e : (2 : ℂ) * X i i = 0 := calc
      (2 : ℂ) * X i i = X i i + -X i i := by rw [two_mul, ← h' i i]
      _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp e).resolve_left two_ne_zero
  have ha : X 1 0 = 0 := by rw [h' 0 1, a, neg_zero]
  have hb : X 2 0 = 0 := by rw [h' 0 2, b, neg_zero]
  have hc : X 2 1 = 0 := by rw [h' 1 2, c, neg_zero]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals first | exact hdiag _ | exact a | exact b | exact c | exact ha | exact hb | exact hc

lemma real_skew_family_has_kernel
    (A : (Fin 8 → ℝ) →ₗ[ℝ] Matrix (Fin 6) (Fin 6) ℂ)
    (hS : ∀ v, (A v)ᵀ = -A v) (hZ : ∀ v, A v * A v = 0) :
    ∃ f : Fin 8 → ℝ, f ≠ 0 ∧ A f = 0 := by
  have all (a b : Fin 8 → ℝ) : A a * A b + A b * A a = 0 := by
    have e := hZ (a + b)
    rw [map_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hZ, hZ, zero_add, add_zero] at e
    exact e
  obtain ⟨W, hd, hp⟩ := skew_family_isotropic A hS hZ all
  obtain ⟨D, hD⟩ := skew_possibly_singular_compress hd
  let C : (Fin 8 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun v => D * A v * Dᵀ
      map_add' := fun v w => by simp only [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun t v => by simp only [LinearMap.map_smulₛₗ, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
  have cval (v : Fin 8 → ℝ) : C v = D * A v * Dᵀ := rfl
  let coord : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] (Fin 3 → ℂ) :=
    LinearMap.pi fun i => LinearMap.proj (![1, 2, 2] i) ∘ₗ LinearMap.proj (![0, 0, 1] i)
  let q := coord.comp C
  have rk := LinearMap.finrank_range_add_finrank_ker q
  have rge := Submodule.finrank_le q.range
  rw [finrank_real_of_complex, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at rge
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at rk
  have hkn : 0 < Module.finrank ℝ q.ker := by omega
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hkn
  refine ⟨f, fun hn => hf (Subtype.ext hn), ?_⟩
  have s : (C f)ᵀ = -C f := by
    rw [cval, transpose_mul, transpose_mul, transpose_transpose, hS, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have fz : q f = 0 := f.property
  have f0 : C f 0 1 = 0 := congrFun fz 0
  have f1 : C f 0 2 = 0 := congrFun fz 1
  have f2 : C f 1 2 = 0 := congrFun fz 2
  exact skew_compress_inj hD (hS _) (hp _) ((cval _).symm.trans (skew_three_zero s f0 f1 f2))


abbrev cv (x : Fin 6 → ℝ) : Fin 6 → ℂ := fun i => (x i : ℂ)
abbrev sb (i : Fin 6) : Fin 6 → ℝ := Pi.single i 1

def twoParts (A B : Matrix (Fin 8) (Fin 6) ℝ) : Matrix (Fin 8) (Fin 6) ℂ :=
  A.map Complex.ofReal + Complex.I • B.map Complex.ofReal

lemma twoParts_gram {A B : Matrix (Fin 8) (Fin 6) ℝ}
    (ha : A * Aᵀ = B * Bᵀ) (hb : A * Bᵀ + B * Aᵀ = 0) :
    twoParts A B * (twoParts A B)ᵀ = 0 := by
  let A' := A.map Complex.ofRealHom
  let B' := B.map Complex.ofRealHom
  have e1 : A' * A'ᵀ = B' * B'ᵀ := by
    have e := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M.map Complex.ofRealHom) ha
    simpa only [Matrix.map_mul, Matrix.transpose_map] using e
  have e2 : A' * B'ᵀ + B' * A'ᵀ = 0 := by
    have e : (A * Bᵀ).map Complex.ofRealHom + (B * Aᵀ).map Complex.ofRealHom = 0 := by
      ext i j
      have q := congrArg Complex.ofReal (congrFun (congrFun hb i) j)
      change ((A * Bᵀ) i j : ℂ) + ((B * Aᵀ) i j : ℂ) = 0
      simpa only [Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply, Complex.ofReal_add,
        Complex.ofReal_zero] using q
    simpa only [Matrix.map_mul, Matrix.transpose_map] using e
  change (A' + Complex.I • B') * (A' + Complex.I • B')ᵀ = 0
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, Complex.I_mul_I]
  linear_combination (norm := module) e1 + Complex.I • e2

lemma form_square_zero {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hA : Aᵀ = -A) (h : ∀ v : Fin 6 → ℝ, (A *ᵥ cv v) ⬝ᵥ (A *ᵥ cv v) = 0) : A * A = 0 := by
  have hn (i j : Fin 6) : A.col i ⬝ᵥ A.col j = 0 := by
    have hv (k : Fin 6) : cv (sb k) = Pi.single k 1 := by
      ext i
      by_cases e : i = k <;> simp [cv, sb, Pi.single_apply, e]
    have ha : cv (sb i + sb j) = Pi.single i 1 + Pi.single j 1 := by
      ext k
      change ((sb i k + sb j k : ℝ) : ℂ) = _
      rw [Complex.ofReal_add]
      exact congrFun (congrArg₂ (· + ·) (hv i) (hv j)) k
    have q := h (sb i + sb j)
    have q1 := h (sb i)
    have q2 := h (sb j)
    rw [ha, mulVec_add, mulVec_single_one, mulVec_single_one, add_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_comm (A.col j) (A.col i)] at q
    rw [hv, mulVec_single_one] at q1 q2
    linear_combination (1/2 : ℂ) * (q - q1 - q2)
  have he : Aᵀ * A = 0 := by
    ext k l
    exact hn k l
  simpa only [hA, Matrix.neg_mul, neg_eq_zero] using he

lemma twoParts_annihilator
    (X Y : (Fin 6 → ℝ) →ₗ[ℝ] Matrix (Fin 8) (Fin 6) ℝ)
    (hx : ∀ i j k, X (sb i) k j = -X (sb j) k i)
    (hy : ∀ i j k, Y (sb i) k j = -Y (sb j) k i)
    (h1 : ∀ v, X v * (X v)ᵀ = Y v * (Y v)ᵀ)
    (h2 : ∀ v, X v * (Y v)ᵀ + Y v * (X v)ᵀ = 0) :
    ∃ f : Fin 8 → ℝ, f ≠ 0 ∧ ∀ i j, ∑ k, f k * X (sb i) k j = 0 := by
  let M := fun v => twoParts (X v) (Y v)
  let A : (Fin 8 → ℝ) →ₗ[ℝ] Matrix (Fin 6) (Fin 6) ℂ :=
    { toFun := fun f => Matrix.of fun j i => ∑ k, (f k : ℂ) * M (sb i) k j
      map_add' := fun f g => by
        ext j i
        simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun t f => by
        ext j i
        simp [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, Complex.real_smul] }
  have sk (f : Fin 8 → ℝ) : (A f)ᵀ = - A f := by
    ext i j
    change ∑ k, (f k : ℂ) * M (sb i) k j = - ∑ k, (f k : ℂ) * M (sb j) k i
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [M, twoParts, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hx i j k, hy i j k, Complex.ofReal_neg, Complex.ofReal_neg]
    ring
  have mlin (v : Fin 6 → ℝ) (k : Fin 8) (j : Fin 6) :
      ∑ i, (v i : ℂ) * M (sb i) k j = M v k j := by
    have eq : ∑ i, (v i) • sb i = v := by
      ext i
      simp [sb, Pi.single_apply, Finset.sum_apply]
    conv_rhs => rw [← eq]
    simp only [M, twoParts, map_sum, map_smul, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, Complex.ofReal_sum, Complex.ofReal_mul, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, mul_add]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have eval (f : Fin 8 → ℝ) (v : Fin 6 → ℝ) :
      A f *ᵥ cv v = (M v)ᵀ *ᵥ (fun k => (f k : ℂ)) := by
    ext j
    change (∑ i, (∑ k, (f k : ℂ) * M (sb i) k j) * (v i : ℂ)) = ∑ k, M v k j * (f k : ℂ)
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mlin v k j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have sq (f : Fin 8 → ℝ) : A f * A f = 0 := by
    apply form_square_zero (sk f)
    intro v
    rw [eval, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec,
      twoParts_gram (h1 _) (h2 _), zero_mulVec, zero_dotProduct]
  obtain ⟨f, hf, hf0⟩ := real_skew_family_has_kernel A sk sq
  refine ⟨f, hf, fun i j => ?_⟩
  have e : ∑ k, (f k : ℂ) * M (sb i) k j = 0 := congrFun (congrFun hf0 j) i
  have eq := congrArg Complex.re e
  simpa [M, twoParts, Complex.mul_re] using eq

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix

abbrev VV := Fin 8 ⊕ Fin 8
abbrev RR := VV → VV → VV → VV → ℝ
abbrev Lp (i : Fin 8) : VV → ℝ := vleft (Pi.single i 1)
abbrev P₀ : Matrix VV VV ℝ := fromBlocks 0 0 0 1

def emb (v : Fin 6 → ℝ) : VV → ℝ :=
  vleft (Fin.append (0 : Fin 2 → ℝ) v)

lemma emb_add (a b : Fin 6 → ℝ) : emb (a + b) = emb a + emb b := by
  ext i
  cases i with
  | inr i => simp [emb, vleft]
  | inl i => exact Fin.addCases (m := 2) (n := 6) (fun j => by simp [emb, vleft]) (fun j => by simp [emb, vleft]) i

lemma emb_smul (t : ℝ) (a : Fin 6 → ℝ) : emb (t • a) = t • emb a := by
  ext i
  cases i with
  | inr i => simp [emb, vleft]
  | inl i => exact Fin.addCases (m := 2) (n := 6) (fun j => by simp [emb, vleft]) (fun j => by simp [emb, vleft]) i

lemma lp_single (i : Fin 8) : Lp i = (Pi.single (Sum.inl i) 1 : VV → ℝ) := by
  ext j; cases j <;> simp [Lp, vleft, Pi.single_apply]

lemma lp_dot (i j : Fin 8) : Lp i ⬝ᵥ Lp j = if i = j then 1 else 0 := by
  rw [dot_left]
  rw [single_dotProduct]
  simp [Pi.single_apply, eq_comm]

lemma lp_emb_dot (i : Fin 2) (v : Fin 6 → ℝ) : Lp (Fin.castAdd 6 i) ⬝ᵥ emb v = 0 := by
  change vleft (Pi.single (Fin.castAdd 6 i) 1) ⬝ᵥ vleft (Fin.append (0 : Fin 2 → ℝ) v) = 0
  rw [dot_left, single_dotProduct]
  simp

lemma emb_sb (i : Fin 6) : emb (sb i) = Lp (Fin.natAdd 2 i) := by
  ext j
  cases j with
  | inr j => rfl
  | inl j =>
      exact Fin.addCases (m := 2) (n := 6) (fun k => by
        have h : Fin.castAdd 6 k ≠ Fin.natAdd 2 i := by
          intro h
          have e := congrArg Fin.val h
          simp at e
          omega
        simp [emb, vleft, Lp, Pi.single_apply, h])
        (fun k => by
          have e : Fin.natAdd 2 k = Fin.natAdd 2 i ↔ k = i := ⟨fun h => Fin.ext (by
            have h0 := congrArg Fin.val h
            simp at h0
            omega), congrArg _⟩
          simp [emb, vleft, Lp, sb, Pi.single_apply, e]) j

lemma p_emb (u : Fin 8 → ℝ) : P₀ *ᵥ vleft u = 0 := by
  ext (i | i) <;> simp [P₀, vleft, fromBlocks_mulVec, Function.comp_def]

lemma p_right (u : Fin 8 → ℝ) : P₀ *ᵥ vright u = vright u := by
  simp [P₀, vright, fromBlocks_mulVec, Function.comp_def]

lemma Tfirst {R : RR} (h : Cur R) {w z v : VV → ℝ}
    (hw : w ⬝ᵥ w = 1) (hwv : w ⬝ᵥ v = 0)
    (hz : Comp R w *ᵥ z = 0) (hz' : Comp R v *ᵥ z = 0) :
    CPol R w v *ᵥ z = 0 := by
  have e := (CPol_facts h w v hwv).2
  have ev := congrArg (fun M => M *ᵥ z) e
  have ez : (CPol R w v * CPol R w v) *ᵥ z = 0 := by
    simpa [add_mulVec, ← mulVec_mulVec, hz, hz', smul_mulVec, mulVec_zero] using ev
  apply zero_of_sq
  rw [← sd (CPol_sy h w v), mulVec_mulVec, ez, zero_dotProduct]

set_option maxHeartbeats 1000000 in
lemma complementary_after_frame {R : RR} (h : Cur R)
    (hwQ : Comp R (Lp 0) = P₀) (hxQ : Comp R (Lp 1) = P₀) :
    ∃ f : Fin 8 → ℝ, f ⬝ᵥ f = 1 ∧ Comp R (vright f) = fromBlocks 1 0 0 0 := by
  let C := fun y => CPol R (Lp 0) y
  let D := fun y => CPol R (Lp 1) y
  have hw1 : Lp 0 ⬝ᵥ Lp 0 = 1 := by simp [lp_dot]
  have hx1 : Lp 1 ⬝ᵥ Lp 1 = 1 := by simp [lp_dot]
  have hwx : Lp 0 ⬝ᵥ Lp 1 = 0 := by simp [lp_dot]
  have dp0 (v : Fin 6 → ℝ) : Lp 0 ⬝ᵥ emb v = 0 := lp_emb_dot 0 v
  have dp1 (v : Fin 6 → ℝ) : Lp 1 ⬝ᵥ emb v = 0 := lp_emb_dot 1 v
  have compP (v : Fin 8 → ℝ) (i : Fin 2) : Comp R (vleft v) *ᵥ Lp (Fin.castAdd 6 i) = 0 := by
    apply Comp_rev_any h
    fin_cases i
    · exact hwQ ▸ p_emb v
    · exact hxQ ▸ p_emb v
  have alt (i j : Fin 6) (k : Fin 2) :
      CPol R (emb (sb i)) (emb (sb j)) *ᵥ Lp (Fin.castAdd 6 k) = 0 := by
    have e := compP (Fin.append (0 : Fin 2 → ℝ) (sb i) + Fin.append (0 : Fin 2 → ℝ) (sb j)) k
    have e0 : vleft (Fin.append (0 : Fin 2 → ℝ) (sb i) + Fin.append (0 : Fin 2 → ℝ) (sb j)) =
        emb (sb i) + emb (sb j) := by ext (a | a) <;> simp [emb, vleft]
    rw [e0] at e
    rw [show emb (sb i) + emb (sb j) = emb (sb i) + (1 : ℝ) • emb (sb j) by rw [one_smul],
      Comp_add] at e
    have i0 := compP (Fin.append (0 : Fin 2 → ℝ) (sb i)) k
    have j0 := compP (Fin.append (0 : Fin 2 → ℝ) (sb j)) k
    change Comp R (emb (sb i)) *ᵥ Lp (Fin.castAdd 6 k) = 0 at i0
    change Comp R (emb (sb j)) *ᵥ Lp (Fin.castAdd 6 k) = 0 at j0
    simpa [add_mulVec, smul_mulVec, i0, j0] using e
  have cb (v : Fin 6 → ℝ) :
      C (emb v) = fromBlocks 0 (C (emb v)).toBlocks₂₁ᵀ (C (emb v)).toBlocks₂₁ 0 ∧
      (Comp R (emb v)).toBlocks₁₁ = (C (emb v)).toBlocks₂₁ᵀ * (C (emb v)).toBlocks₂₁ ∧
      (Comp R (emb v)).toBlocks₂₂ = (emb v ⬝ᵥ emb v) • 1 -
        (C (emb v)).toBlocks₂₁ * (C (emb v)).toBlocks₂₁ᵀ := by
    have p := CPol_facts h (Lp 0) (emb v) (dp0 v)
    rw [hwQ, hw1, one_smul, one_smul] at p
    exact block_polar (CPol_sy h _ _) p.1 p.2
  have db (v : Fin 6 → ℝ) :
      D (emb v) = fromBlocks 0 (D (emb v)).toBlocks₂₁ᵀ (D (emb v)).toBlocks₂₁ 0 ∧
      (Comp R (emb v)).toBlocks₁₁ = (D (emb v)).toBlocks₂₁ᵀ * (D (emb v)).toBlocks₂₁ ∧
      (Comp R (emb v)).toBlocks₂₂ = (emb v ⬝ᵥ emb v) • 1 -
        (D (emb v)).toBlocks₂₁ * (D (emb v)).toBlocks₂₁ᵀ := by
    have p := CPol_facts h (Lp 1) (emb v) (dp1 v)
    rw [hxQ, hx1, one_smul, one_smul] at p
    exact block_polar (CPol_sy h _ _) p.1 p.2
  have cz (v : Fin 6 → ℝ) (k : Fin 2) : (C (emb v)).toBlocks₂₁.col (Fin.castAdd 6 k) = 0 := by
    have h0 : C (emb v) *ᵥ Lp (Fin.castAdd 6 k) = 0 := by
      apply Tfirst h hw1 (dp0 v)
      · rw [hwQ]; exact p_emb _
      · exact compP _ k
    rw [lp_single, mulVec_single_one] at h0
    exact congrArg (fun z : VV → ℝ => z ∘ Sum.inr) h0
  have dz (v : Fin 6 → ℝ) (k : Fin 2) : (D (emb v)).toBlocks₂₁.col (Fin.castAdd 6 k) = 0 := by
    have h0 : D (emb v) *ᵥ Lp (Fin.castAdd 6 k) = 0 := by
      apply Tfirst h hx1 (dp1 v)
      · rw [hxQ]; exact p_emb _
      · exact compP _ k
    rw [lp_single, mulVec_single_one] at h0
    exact congrArg (fun z : VV → ℝ => z ∘ Sum.inr) h0
  let X : (Fin 6 → ℝ) →ₗ[ℝ] Matrix (Fin 8) (Fin 6) ℝ :=
    { toFun := fun v => (C (emb v)).toBlocks₂₁.submatrix id ((Fin.natAdd 2 : Fin 6 → Fin 8))
      map_add' := fun v z => by
        have e : C (emb (v + z)) = C (emb v) + C (emb z) := by
          dsimp [C]
          rw [emb_add, CPol_comm, CPol_add, CPol_comm (emb v), CPol_comm (emb z)]
        ext i j
        change C (emb (v + z)) (.inr i) (.inl (Fin.natAdd 2 j)) = _
        rw [e]
        rfl
      map_smul' := fun t v => by
        have e : C (emb (t • v)) = t • C (emb v) := by
          dsimp [C]
          rw [emb_smul, CPol_comm, CPol_smul, CPol_comm (emb v)]
        ext i j
        change C (emb (t • v)) (.inr i) (.inl (Fin.natAdd 2 j)) = _
        rw [e]
        rfl }
  let Y : (Fin 6 → ℝ) →ₗ[ℝ] Matrix (Fin 8) (Fin 6) ℝ :=
    { toFun := fun v => (D (emb v)).toBlocks₂₁.submatrix id ((Fin.natAdd 2 : Fin 6 → Fin 8))
      map_add' := fun v z => by
        have e : D (emb (v + z)) = D (emb v) + D (emb z) := by
          dsimp [D]
          rw [emb_add, CPol_comm, CPol_add, CPol_comm (emb v), CPol_comm (emb z)]
        ext i j
        change D (emb (v + z)) (.inr i) (.inl (Fin.natAdd 2 j)) = _
        rw [e]
        rfl
      map_smul' := fun t v => by
        have e : D (emb (t • v)) = t • D (emb v) := by
          dsimp [D]
          rw [emb_smul, CPol_comm, CPol_smul, CPol_comm (emb v)]
        ext i j
        change D (emb (t • v)) (.inr i) (.inl (Fin.natAdd 2 j)) = _
        rw [e]
        rfl }
  have xalt (i j : Fin 6) (k : Fin 8) : X (sb i) k j = - X (sb j) k i := by
    have e := CPol_cyc h (Lp 0) (emb (sb i)) (emb (sb j))
    rw [show Lp 0 = Lp (Fin.castAdd 6 (0 : Fin 2)) by rfl, alt, add_zero] at e
    rw [show Lp (Fin.castAdd 6 (0 : Fin 2)) = Lp 0 by rfl, emb_sb i, emb_sb j, lp_single (Fin.natAdd 2 i),
      lp_single (Fin.natAdd 2 j), mulVec_single_one, mulVec_single_one] at e
    have e0 := congrFun e (.inr k)
    exact eq_neg_of_add_eq_zero_left (by simpa [X, C, ← lp_single, ← emb_sb, Matrix.col, Matrix.toBlocks₂₁] using e0)
  have yalt (i j : Fin 6) (k : Fin 8) : Y (sb i) k j = - Y (sb j) k i := by
    have e := CPol_cyc h (Lp 1) (emb (sb i)) (emb (sb j))
    rw [show Lp 1 = Lp (Fin.castAdd 6 (1 : Fin 2)) by rfl, alt, add_zero] at e
    rw [show Lp (Fin.castAdd 6 (1 : Fin 2)) = Lp 1 by rfl, emb_sb i, emb_sb j, lp_single (Fin.natAdd 2 i),
      lp_single (Fin.natAdd 2 j), mulVec_single_one, mulVec_single_one] at e
    exact eq_neg_of_add_eq_zero_left (by simpa [Y, D, ← lp_single, ← emb_sb, Matrix.col, Matrix.toBlocks₂₁] using congrFun e (.inr k))
  have prod (v : Fin 6 → ℝ) (A B : Matrix (Fin 8) (Fin 8) ℝ)
      (A0 : ∀ i : Fin 2, A.col (Fin.castAdd 6 i) = 0) :
      A.submatrix id ((Fin.natAdd 2 : Fin 6 → Fin 8)) * (B.submatrix id ((Fin.natAdd 2 : Fin 6 → Fin 8)))ᵀ = A * Bᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    have es := Fin.sum_univ_add (a := 2) (b := 6) (fun k => A i k * B j k)
    rw [es]
    have e : ∑ x : Fin 2, A i (Fin.castAdd 6 x) * B j (Fin.castAdd 6 x) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [show A i (Fin.castAdd 6 k) = 0 from congrFun (A0 k) i, zero_mul]
    rw [e, zero_add]
  have gram₁ (v : Fin 6 → ℝ) : X v * (X v)ᵀ = Y v * (Y v)ᵀ := by
    change _ = _
    have e := (cb v).2.2.symm.trans (db v).2.2
    change (C (emb v)).toBlocks₂₁.submatrix id ((Fin.natAdd 2 : Fin 6 → Fin 8)) *
        ((C (emb v)).toBlocks₂₁.submatrix id ((Fin.natAdd 2 : Fin 6 → Fin 8)))ᵀ =
      (D (emb v)).toBlocks₂₁.submatrix id ((Fin.natAdd 2 : Fin 6 → Fin 8)) *
        ((D (emb v)).toBlocks₂₁.submatrix id ((Fin.natAdd 2 : Fin 6 → Fin 8)))ᵀ
    rw [prod v _ _ (cz v), prod v _ _ (dz v)]
    exact neg_injective (add_left_cancel (by simpa only [sub_eq_add_neg] using e))
  have gram₂ (v : Fin 6 → ℝ) : X v * (Y v)ᵀ + Y v * (X v)ᵀ = 0 := by
    have e := (Comp_same_polar_compressions h hw1 hx1 hwx (dp0 v) (dp1 v) (hwQ.trans hxQ.symm)).2.2
    change C (emb v) * D (emb v) + D (emb v) * C (emb v) = 0 at e
    have ez := congrArg Matrix.toBlocks₂₂ e
    rw [(cb v).1, (db v).1] at ez
    simp only [fromBlocks_multiply, fromBlocks_add, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero, toBlocks_fromBlocks₂₂] at ez
    change (C (emb v)).toBlocks₂₁.submatrix id (Fin.natAdd 2 : Fin 6 → Fin 8) *
        ((D (emb v)).toBlocks₂₁.submatrix id (Fin.natAdd 2 : Fin 6 → Fin 8))ᵀ +
      (D (emb v)).toBlocks₂₁.submatrix id (Fin.natAdd 2 : Fin 6 → Fin 8) *
        ((C (emb v)).toBlocks₂₁.submatrix id (Fin.natAdd 2 : Fin 6 → Fin 8))ᵀ = 0
    rw [prod v _ _ (cz v), prod v _ _ (dz v)]
    exact ez
  obtain ⟨f, hf, hfX⟩ := twoParts_annihilator X Y xalt yalt gram₁ gram₂
  obtain ⟨r, hr, hrf⟩ := scale hf
  refine ⟨r • f, hrf, ?_⟩
  apply eq_proj_of_fixed_left R h (by rwa [dot_right])
  intro i
  have fixed : Comp R (Lp i) *ᵥ vright (r • f) = vright (r • f) := by
    refine Fin.addCases (motive := fun k : Fin 8 => Comp R (Lp k) *ᵥ vright (r • f) = vright (r • f))
      (fun k : Fin 2 => ?_) (fun k : Fin 6 => ?_) i
    · fin_cases k
      · change Comp R (Lp 0) *ᵥ vright (r • f) = _
        rw [hwQ, p_right]
      · change Comp R (Lp 1) *ᵥ vright (r • f) = _
        rw [hxQ, p_right]
    · rw [← emb_sb]
      have unit : emb (sb k) ⬝ᵥ emb (sb k) = 1 := by rw [emb_sb, lp_dot, if_pos rfl]
      apply comp_fixed_right_of_block R h unit (by simpa [unit] using (cb (sb k)).2.2)
      rw [mulVec_smul]
      suffices e : (C (emb (sb k))).toBlocks₂₁ᵀ *ᵥ f = 0 by rw [e, smul_zero]
      ext j
      exact Fin.addCases (motive := fun j : Fin 8 => ((C (emb (sb k))).toBlocks₂₁ᵀ *ᵥ f) j = (0 : Fin 8 → ℝ) j) (fun i : Fin 2 => by
          change ((C (emb (sb k))).toBlocks₂₁.col (Fin.castAdd 6 i)) ⬝ᵥ f = 0
          rw [cz, zero_dotProduct])
        (fun i : Fin 6 => by
          change ∑ a, X (sb k) a i * f a = 0
          simpa only [mul_comm] using hfX k i) j
  apply comp_fixed_of_dot h (by rwa [dot_right])
  rw [Comp_ks h, fixed, dot_right, hrf, lp_dot, if_pos rfl]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix LinearMap
open scoped InnerProductSpace

abbrev I8 := Fin 8 ⊕ Fin 8

lemma rank_proj {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n ℝ)
    (hp : P * P = P) : (P.rank : ℝ) = P.trace := by
  let T := P.toLin'
  have ht : IsIdempotentElem T := by
    change P.toLin' ∘ₗ P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hp]
  have e := ht.isProj_range.trace
  have hr : P.rank = Module.finrank ℝ T.range :=
    P.rank_eq_finrank_range_toLin (Pi.basisFun ℝ n) (Pi.basisFun ℝ n)
  rw [← hr] at e
  simpa [T] using e.symm

lemma matrix_projection_frame (P : Matrix (Fin 16) (Fin 16) ℝ)
    (hP : Pᵀ = P) (hp : P * P = P) (ht : P.trace = 8) (w x : Fin 16 → ℝ)
    (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1) (hwx : w ⬝ᵥ x = 0)
    (hPw : P *ᵥ w = 0) (hPx : P *ᵥ x = 0) :
    ∃ M : Matrix (Fin 16) I8 ℝ, Mᵀ * M = 1 ∧ M * Mᵀ = 1 ∧
      P * M = M * (fromBlocks 0 0 0 1) ∧
      M.col (.inl 0) = w ∧ M.col (.inl 1) = x := by
  classical
  let V := EuclideanSpace ℝ (Fin 16)
  let T : V →ₗ[ℝ] V := P.toLpLin 2 2
  let U := T.ker
  let F := T.range
  have hT : IsIdempotentElem T := by
    change T ∘ₗ T = T
    exact (Matrix.toLpLin_mul 2 2 2 P P).symm.trans (congrArg (Matrix.toLpLin 2 2) hp)
  have htr : LinearMap.trace ℝ V T = 8 := by
    change LinearMap.trace ℝ V
      ((WithLp.linearEquiv 2 ℝ (Fin 16 → ℝ)).symm.conj P.toLin') = 8
    rw [LinearMap.trace_conj', Matrix.trace_toLin'_eq, ht]
  have hrF' : (Module.finrank ℝ F : ℝ) = 8 := hT.isProj_range.trace.symm.trans htr
  have hrF : Module.finrank ℝ F = 8 := by exact_mod_cast hrF'
  have hrU : Module.finrank ℝ U = 8 := by
    have e := LinearMap.finrank_range_add_finrank_ker T
    change Module.finrank ℝ F + Module.finrank ℝ U = Module.finrank ℝ V at e
    rw [hrF] at e
    have hdim : Module.finrank ℝ V = 16 := by simp [V]
    omega
  have f_i (v : F) : T v = v := hT.isProj_range.map_id v v.property
  have u_i (v : U) : T v = 0 := v.property
  have symm (u v : V) : ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := by
    change (v.ofLp ⬝ᵥ (P *ᵥ u.ofLp)) = (P *ᵥ v.ofLp) ⬝ᵥ u.ofLp
    rw [dotProduct_mulVec, ← mulVec_transpose, hP]
  have orth (u : U) (v : F) : ⟪(u : V), (v : V)⟫_ℝ = 0 := by
    have e := symm u v
    rwa [u_i, f_i, inner_zero_left, eq_comm] at e
  let W : U := ⟨WithLp.toLp 2 w, by
    change T (WithLp.toLp 2 w) = 0
    apply WithLp.ofLp_injective
    exact hPw⟩
  let X : U := ⟨WithLp.toLp 2 x, by
    change T (WithLp.toLp 2 x) = 0
    apply WithLp.ofLp_injective
    exact hPx⟩
  let v : Fin 8 → U := fun i => if i = 0 then W else X
  have hXW : x ⬝ᵥ w = 0 := by rwa [dotProduct_comm]
  let s : Set (Fin 8) := {i | i = 0 ∨ i = 1}
  have horth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases i.property with hi | hi <;> rcases j.property with hj | hj
    all_goals
      change ⟪((v i : U) : V), ((v j : U) : V)⟫_ℝ = _
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [Set.domRestrict_apply, v, hi, hj, W, X, Subtype.ext_iff, hw, hx, hwx, hXW]
  obtain ⟨bU, hbU⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp [hrU])
  let bF : OrthonormalBasis (Fin 8) ℝ F := (stdOrthonormalBasis ℝ F).reindex (finCongr hrF)
  let b : I8 → V := Sum.elim (fun i => bU i) (fun i => bF i)
  have hb : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i <;> cases j
    · simpa [b] using (orthonormal_iff_ite.mp bU.orthonormal _ _)
    · simpa [b] using orth (bU _) (bF _)
    · rw [real_inner_comm]
      simpa [b] using orth (bU _) (bF _)
    · simpa [b] using (orthonormal_iff_ite.mp bF.orthonormal _ _)
  let M : Matrix (Fin 16) I8 ℝ := Matrix.of fun i j => (b j).ofLp i
  have q1 : Mᵀ * M = 1 := by
    ext r t
    have e := orthonormal_iff_ite.1 hb t r
    rw [EuclideanSpace.inner_eq_star_dotProduct] at e
    rw [mul_apply, one_apply]
    simp only [M, of_apply, transpose_apply]
    simp only [dotProduct, star_trivial] at e
    rw [e]
    simp [eq_comm]
  have q2 := (Matrix.mul_eq_one_comm_of_card_eq I8 (Fin 16) ℝ (by simp [I8])).1 q1
  refine ⟨M, q1, q2, ?_, ?_, ?_⟩
  · have col (i : I8) : M.col i = WithLp.ofLp (b i) := rfl
    apply Matrix.ext_of_mulVec_single
    intro i
    have eq : (M * (fromBlocks 0 0 0 1 : Matrix I8 I8 ℝ)) *ᵥ Pi.single i 1 =
        M *ᵥ ((fromBlocks 0 0 0 1 : Matrix I8 I8 ℝ) *ᵥ Pi.single i 1) := (mulVec_mulVec _ _ _).symm
    change (P * M) *ᵥ Pi.single i 1 = (M * (fromBlocks 0 0 0 1 : Matrix I8 I8 ℝ)) *ᵥ Pi.single i 1
    rw [eq, ← mulVec_mulVec, mulVec_single_one, col]
    cases i with
    | inl i =>
        have h0 : (fromBlocks 0 0 0 1 : Matrix I8 I8 ℝ) *ᵥ Pi.single (.inl i) 1 = 0 := by
          rw [mulVec_single_one]
          ext j; cases j <;> rfl
        rw [h0, mulVec_zero]
        exact congrArg WithLp.ofLp (u_i (bU i))
    | inr i =>
        have h1 : (fromBlocks 0 0 0 1 : Matrix I8 I8 ℝ) *ᵥ Pi.single (.inr i) 1 = Pi.single (.inr i) 1 := by
          rw [mulVec_single_one]
          ext j; cases j <;> simp [Matrix.col, one_apply, Pi.single_apply]
        rw [h1, mulVec_single_one, col]
        exact congrArg WithLp.ofLp (f_i (bF i))
  · have hb0 := hbU 0 (Or.inl rfl)
    change ((bU 0 : U) : V).ofLp = w
    rw [hb0]
    rfl
  · have hb1 := hbU 1 (Or.inr rfl)
    change ((bU 1 : U) : V).ofLp = x
    rw [hb1]
    rfl

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

lemma epsilon_certificate {a b c t : ℝ} (ha : 0 < a) (hn : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (h42 : -2 * a ^ 4 + 6 * a ^ 2 * b ^ 2 - 2 * a ^ 2 * c ^ 2 - 2 * a ^ 2 = 0)
    (hd : -4 * a ^ 2 * b ^ 2 - 2 * a ^ 2 * t + 4 * b ^ 4 + 4 * b ^ 2 * c ^ 2 -
      2 * b ^ 2 * t - 4 * b ^ 2 - 2 * c ^ 2 * t + 2 * t = 0) : False := by
  have hd' : a ^ 2 * b ^ 2 = 0 := by
    linear_combination (-1/8 : ℝ) * hd + (b ^ 2 / 2 - t / 4) * hn
  have hb : b = 0 := by
    by_contra h
    exact (pow_ne_zero 2 h) ((mul_eq_zero.mp hd').resolve_left (pow_ne_zero _ ha.ne'))
  have hz : a ^ 2 = 0 := by
    have e : -4 * a ^ 2 = 0 := by
      subst b
      linear_combination h42 + 2 * a ^ 2 * hn
    linarith
  exact (pow_ne_zero 2 ha.ne') hz

lemma rotate_zero (a b : ℝ) (ha : 0 < a) :
    ∃ s t : ℝ, s * s + t * t = 1 ∧ a * (s * s - t * t) - 2 * b * (s * t) = 0 := by
  let r := (Real.sqrt (a ^ 2 + b ^ 2) - b) / a
  have e : a * (1 - r * r) - 2 * b * r = 0 := by
    have h : 0 ≤ a ^ 2 + b ^ 2 := by positivity
    have hr := Real.sq_sqrt h
    dsimp [r]
    field_simp
    nlinarith
  have n : 0 < 1 + r ^ 2 := by positivity
  let s := (Real.sqrt (1 + r ^ 2))⁻¹
  let t := r * s
  have es : s * s * (1 + r ^ 2) = 1 := by
    have m := Real.mul_self_sqrt n.le
    dsimp [s]
    have hs : Real.sqrt (1 + r ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 n
    field_simp
    linarith
  refine ⟨s, t, ?_, ?_⟩
  · dsimp [t]
    linear_combination es
  · dsimp [t]
    linear_combination (s * s) * e


open Matrix

def negSignT (a b c : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j => match i.val, j.val with
  | 0, 4 => 1
  | 1, 5 => 1
  | 2, 6 => b
  | 2, 7 => -c
  | 3, 6 => -c
  | 3, 7 => -b
  | 4, 0 => -1
  | 4, 6 => -a
  | 5, 1 => -1
  | 5, 7 => a
  | 6, 2 => -b
  | 6, 3 => c
  | 6, 4 => a
  | 7, 2 => c
  | 7, 3 => b
  | 7, 5 => -a
  | _, _ => 0

def negSignS (a b c : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j => match i.val, j.val with
  | 0, 2 => 1
  | 1, 3 => -1
  | 2, 0 => -1
  | 2, 6 => -a
  | 3, 1 => 1
  | 3, 7 => a
  | 4, 6 => -b
  | 4, 7 => -c
  | 5, 6 => -c
  | 5, 7 => b
  | 6, 2 => a
  | 6, 4 => b
  | 6, 5 => c
  | 7, 3 => -a
  | 7, 4 => c
  | 7, 5 => -b
  | _, _ => 0

set_option maxHeartbeats 1000000 in
lemma neg_sign_table {a b c : ℝ} (ha : 0 < a) (hn : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    {L : Matrix (Fin 8) (Fin 8) ℝ}
    (h22 : L 2 2 = -a * b) (h32 : L 3 2 = -a * c) (h42 : L 4 2 = -a ^ 2 + 2*b^2 - 1)
    (h44 : L 4 4 = a * b) (h45 : L 4 5 = -a * c)
    (h33 : L 3 3 = -a * b) (h55 : L 5 5 = a * b) (h23 : L 2 3 = a * c) (h54 : L 5 4 = a * c)
    (h35 : L 3 5 + L 5 3 = -a ^ 2 + b ^ 2 - c ^ 2 + 1)
    (hp : -(negSignT a b c * negSignT a b c) * L + L * -(negSignS a b c * negSignS a b c) =
      (2 : ℝ) • L) : False := by
  let A := -(negSignT a b c * negSignT a b c)
  let B := -(negSignS a b c * negSignS a b c)
  have A4 : A.row 4 = (fun i : Fin 8 => match i.val with
    | 2 => -a*b
    | 3 => a*c
    | 4 => a^2+1
    | _ => 0) := by
    ext i
    fin_cases i <;> norm_num [A, negSignT, Matrix.row, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring
  have A3 : A.row 3 = (fun i : Fin 8 => match i.val with
    | 3 => b^2+c^2
    | 4 => a*c
    | 5 => -a*b
    | _ => 0) := by
    ext i
    fin_cases i <;> norm_num [A, negSignT, Matrix.row, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring
  have A5 : A.row 5 = (fun i : Fin 8 => match i.val with
    | 2 => -a*c
    | 3 => -a*b
    | 5 => a^2+1
    | _ => 0) := by
    ext i
    fin_cases i <;> norm_num [A, negSignT, Matrix.row, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring
  have B2 : B.col 2 = (fun i : Fin 8 => match i.val with
    | 2 => a^2+1
    | 4 => a*b
    | 5 => a*c
    | _ => 0) := by
    ext i
    fin_cases i <;> norm_num [B, negSignS, Matrix.col, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring
  have B5 : B.col 5 = (fun i : Fin 8 => match i.val with
    | 2 => a*c
    | 3 => a*b
    | 5 => b^2+c^2
    | _ => 0) := by
    ext i
    fin_cases i <;> norm_num [B, negSignS, Matrix.col, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring
  have B3 : B.col 3 = (fun i : Fin 8 => match i.val with
    | 3 => a^2+1
    | 4 => -a*c
    | 5 => a*b
    | _ => 0) := by
    ext i
    fin_cases i <;> norm_num [B, negSignS, Matrix.col, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring
  have entry (i j : Fin 8) : A.row i ⬝ᵥ L.col j + L.row i ⬝ᵥ B.col j = 2 * L i j :=
    congrFun (congrFun hp i) j
  have e42 := entry 4 2
  have e35 := entry 3 5
  have e53 := entry 5 3
  rw [A4,B2] at e42
  rw [A3,B5] at e35
  rw [A5,B3] at e53
  norm_num [dotProduct, Fin.sum_univ_eight, Matrix.row, Matrix.col, h22, h32, h42,
    h44, h45, h33, h55, h23, h54] at e42 e35 e53
  have hh42 : -2*a^4 + 6*a^2*b^2 - 2*a^2*c^2 - 2*a^2 = 0 := by
    linear_combination e42
  have hh : a ^ 2 * b ^ 2 = 0 := by
    linear_combination (-1/8 : ℝ) * e35 + (1/8 : ℝ) * e53 +
      ((L 3 5 + a ^ 2) / 4) * hn - (a ^ 2 / 4) * h35
  have hb : b = 0 := by
    by_contra hne
    exact (pow_ne_zero 2 hne) ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 ha.ne'))
  subst b
  have e : -4 * a ^ 2 = 0 := by linear_combination hh42 + 2 * a ^ 2 * hn
  exact (pow_ne_zero 2 ha.ne') (by linarith)

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix

abbrev P₁ : Matrix VV VV ℝ := fromBlocks 1 0 0 0
abbrev flipProj : Matrix VV VV ℝ := fromBlocks 0 1 1 0

lemma pcb_add : P₀ + P₁ = 1 := by
  ext (i | i) (j | j) <;> simp [P₀, P₁, Matrix.one_apply]

lemma skew_block_of_flip {A : Matrix (Fin 8) (Fin 8) ℝ}
    (h : flipProj * fromBlocks 0 Aᵀ A 0 + fromBlocks 0 Aᵀ A 0 * flipProj = 0) :
    Aᵀ = -A := by
  have e := congrArg toBlocks₁₁ h
  simp only [flipProj, fromBlocks_multiply, fromBlocks_add, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.one_mul, Matrix.mul_one, zero_add, add_zero, toBlocks_fromBlocks₁₁] at e
  change A + Aᵀ = 0 at e
  exact eq_neg_of_add_eq_zero_right e

set_option maxHeartbeats 750000 in
lemma complementary_forms {R : RR} (h : Cur R) {w f v : VV → ℝ}
    (hw : w ⬝ᵥ w = 1) (hf : f ⬝ᵥ f = 1) (hwf : w ⬝ᵥ f = 0)
    (hwv : w ⬝ᵥ v = 0) (hfv : f ⬝ᵥ v = 0)
    (hW : Comp R w = P₀) (hF : Comp R f = P₁) (hL : CPol R w f = flipProj) :
    let T := (CPol R w v).toBlocks₂₁
    let S := (CPol R f v).toBlocks₂₁
    Tᵀ = -T ∧ Sᵀ = -S ∧ T * T + S * S = -(v ⬝ᵥ v) • 1 := by
  dsimp
  have bW := CPol_facts h w v hwv
  have bF := CPol_facts h f v hfv
  rw [hW, hw, one_smul, one_smul] at bW
  rw [hF, hf, one_smul, one_smul] at bF
  have wr := block_polar (CPol_sy h w v) bW.1 bW.2
  have fr : CPol R f v =
      fromBlocks 0 (CPol R f v).toBlocks₂₁ᵀ (CPol R f v).toBlocks₂₁ 0 ∧
      (Comp R v).toBlocks₂₂ = (CPol R f v).toBlocks₂₁ * (CPol R f v).toBlocks₂₁ᵀ := by
    let D := CPol R f v
    let Q := Comp R v
    have form : D = fromBlocks D.toBlocks₁₁ D.toBlocks₁₂ D.toBlocks₂₁ D.toBlocks₂₂ :=
      D.fromBlocks_toBlocks.symm
    have quad : Q = fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₁ Q.toBlocks₂₂ :=
      Q.fromBlocks_toBlocks.symm
    have sym : D.toBlocks₁₂ = D.toBlocks₂₁ᵀ := by
      ext i j
      exact (congrFun (congrFun (CPol_sy h f v) (.inl i)) (.inr j)).symm
    have p : P₁ * D + D * P₁ = D := bF.1
    conv_lhs at p => rw [form]
    simp only [P₁, fromBlocks_multiply, fromBlocks_add, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, Matrix.mul_one, zero_add, add_zero] at p
    have h11 : D.toBlocks₁₁ = 0 := by
      have e := congrArg Matrix.toBlocks₁₁ p
      simp only [toBlocks_fromBlocks₁₁] at e
      exact add_right_cancel (e.trans (zero_add _).symm)
    have h22 : D.toBlocks₂₂ = 0 := by
      have e := congrArg Matrix.toBlocks₂₂ p
      simpa only [toBlocks_fromBlocks₂₂] using e.symm
    have hd : D = fromBlocks 0 D.toBlocks₂₁ᵀ D.toBlocks₂₁ 0 := by
      conv_lhs => rw [form]
      rw [h11, sym, h22]
    refine ⟨hd, ?_⟩
    have q := bF.2
    change D * D + P₁ * Q + Q * P₁ = Q + (v ⬝ᵥ v) • P₁ at q
    rw [hd, quad] at q
    have e := congrArg toBlocks₂₂ q
    simpa only [P₁, fromBlocks_multiply, fromBlocks_add, fromBlocks_smul,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add,
      smul_zero, toBlocks_fromBlocks₂₂] using e.symm
  have p (t : ℝ) : Comp R (w + t • f) = P₀ + t • flipProj + (t * t) • P₁ := by
    rw [Comp_add, hW, hF, hL]
  have n (t : ℝ) : (w + t • f) ⬝ᵥ (w + t • f) = 1 + t * t := by
    have hfw : f ⬝ᵥ w = 0 := by rwa [dotProduct_comm]
    simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hw, hf, hwf, hfw]
  have o (t : ℝ) : (w + t • f) ⬝ᵥ v = 0 := by simp [add_dotProduct, smul_dotProduct, hwv, hfv]
  have q (t : ℝ) :
      (P₀ + t • flipProj + (t * t) • P₁) * (CPol R w v + t • CPol R f v) +
      (CPol R w v + t • CPol R f v) * (P₀ + t • flipProj + (t * t) • P₁) =
      (1 + t * t) • (CPol R w v + t • CPol R f v) := by
    have e := (CPol_facts h (w + t • f) v (o t)).1
    rwa [p, n, CPol_add, CPol_smul] at e
  have e1 := q 1
  have e2 := q (-1)
  have eP : P₁ = 1 - P₀ := by
    linear_combination (norm := abel) pcb_add
  simp only [eP, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at e1 e2
  have c0 : flipProj * CPol R w v + CPol R w v * flipProj = 0 := by
    linear_combination (norm := module) (1/2 : ℝ) • e1 - (1/2 : ℝ) • e2
  have c1 : flipProj * CPol R f v + CPol R f v * flipProj = 0 := by
    linear_combination (norm := module) (1/2 : ℝ) • e1 + (1/2 : ℝ) • e2
  have st : (CPol R w v).toBlocks₂₁ᵀ = -(CPol R w v).toBlocks₂₁ := by
    apply skew_block_of_flip
    rw [← wr.1]
    exact c0
  have ss : (CPol R f v).toBlocks₂₁ᵀ = -(CPol R f v).toBlocks₂₁ := by
    apply skew_block_of_flip
    rw [← fr.1]
    exact c1
  refine ⟨st, ss, ?_⟩
  have eq := wr.2.2.symm.trans fr.2
  rw [st, ss, Matrix.mul_neg, Matrix.mul_neg] at eq
  linear_combination (norm := module) eq


lemma Comp_smul (R : ι → ι → ι → ι → ℝ) (s : ℝ) (v : ι → ℝ) [Fintype ι] [DecidableEq ι] :
    Comp R (s • v) = (s * s) • Comp R v := by
  simp only [Comp, Jac_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_vecMulVec, vecMulVec_smul]
  module

lemma graph_projection_from_axes {R : RR} (s t : ℝ)
    (hw : Comp R (Lp 0) = P₀) (hf : Comp R (vright (-(Pi.single 0 1) : Fin 8 → ℝ)) = P₁)
    (hp : CPol R (Lp 0) (vright (-(Pi.single 0 1) : Fin 8 → ℝ)) = flipProj) :
    Comp R (graphVec s t (Pi.single 0 1)) = graphProj s t := by
  let w := Lp 0
  let f := (vright (-(Pi.single 0 1) : Fin 8 → ℝ) : VV → ℝ)
  have eq : graphVec s t (Pi.single 0 1) = s • w + t • f := by
    ext (i | i) <;> simp [graphVec, w, f, Lp, vleft, vright, Pi.smul_apply, smul_eq_mul, Pi.single_apply] <;> ring
  rw [eq, Comp_add, Comp_smul, CPol_smul]
  change (s * s) • Comp R w + t • s • CPol R w f + (t * t) • Comp R f = _
  rw [hw, hf, hp, smul_smul]
  simp only [P₀, P₁, flipProj, graphProj, fromBlocks_smul, fromBlocks_add, smul_zero, zero_add,
    add_zero, mul_comm t s]

lemma five_from_polar_normal_form {R : RR} (h : Cur R) {a b : ℝ} (ha : 0 < a)
    (hw : Comp R (Lp 0) = P₀) (hf : Comp R (vright (-(Pi.single 0 1) : Fin 8 → ℝ)) = P₁)
    (hp : CPol R (Lp 0) (vright (-(Pi.single 0 1) : Fin 8 → ℝ)) = flipProj)
    (hpol : ∀ (s t : ℝ) (i : Fin 5), i ≠ 0 → ∃ A : Matrix VV VV ℝ,
      CPol R (graphVec s t (Pi.single 0 1)) (graphVec s t (Pi.single (Fin.castLE (by decide : 5 ≤ 8) i) 1)) =
        (a * (s * s - t * t) - 2 * b * (s * t)) • A) :
    ∃ e : Fin 5 → VV → ℝ, (∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) ∧
      ∀ i j, i ≠ j → Jac R (e i) *ᵥ e j = e j := by
  obtain ⟨s, t, hs, ht⟩ := rotate_zero a b ha
  let e : Fin 5 → Fin 8 → ℝ := fun i => Pi.single (Fin.castLE (by decide : 5 ≤ 8) i) 1
  have he (i j : Fin 5) : e i ⬝ᵥ e j = if i = j then 1 else 0 := by
    simp only [e, single_dotProduct, one_mul, Pi.single_apply]
    congr 1
    exact propext ⟨fun h => Fin.ext (congrArg (fun x : Fin 8 => x.val) h), congrArg _⟩
  refine graph_clique R h hs he (graph_projection_from_axes s t hw hf hp) fun i hi => ?_
  obtain ⟨A, hA⟩ := hpol s t i hi
  exact hA.trans (by rw [ht, zero_smul])


lemma norm_from_skew_sum {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} {s : ℝ} (ha : Aᵀ = -A) (hb : Bᵀ = -B)
    (h : A * A + B * B = (-s) • 1) (z : n → ℝ) :
    (A *ᵥ z) ⬝ᵥ (A *ᵥ z) + (B *ᵥ z) ⬝ᵥ (B *ᵥ z) = s * (z ⬝ᵥ z) := by
  have hA : (A *ᵥ z) ⬝ᵥ (A *ᵥ z) = -((A * A) *ᵥ z ⬝ᵥ z) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ha, neg_mulVec, neg_dotProduct, mulVec_mulVec]
  have hB : (B *ᵥ z) ⬝ᵥ (B *ᵥ z) = -((B * B) *ᵥ z ⬝ᵥ z) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hb, neg_mulVec, neg_dotProduct, mulVec_mulVec]
  rw [hA, hB, ← neg_add, ← add_dotProduct, ← add_mulVec, h, smul_mulVec, one_mulVec, smul_dotProduct,
    smul_eq_mul, neg_mul, neg_neg]

lemma skew_turns_back {n : Type} [Fintype n] [DecidableEq n]
    {T : Matrix n n ℝ} {e u : n → ℝ} (hs : Tᵀ = -T) (he : e ⬝ᵥ e = 1)
    (hTe : T *ᵥ e = -u) (hTu : (T * T) *ᵥ u = -(u ⬝ᵥ u) • u) :
    T *ᵥ u = (u ⬝ᵥ u) • e := by
  have h0 : (T *ᵥ u) ⬝ᵥ e = u ⬝ᵥ u := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hs, neg_mulVec,
      hTe, neg_neg]
  have h1 : (T *ᵥ u) ⬝ᵥ (T *ᵥ u) = (u ⬝ᵥ u) * (u ⬝ᵥ u) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, neg_mulVec, neg_dotProduct, mulVec_mulVec,
      hTu, smul_dotProduct, smul_eq_mul, neg_mul, neg_neg]
  apply sub_eq_zero.mp
  apply zero_of_sq
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    h0, h1, he, dotProduct_comm e (T *ᵥ u)]
  ring

lemma pure_complement_blocks {R : RR} (h : Cur R)
    (hw : Comp R (Lp 0) = P₀)
    (hf : Comp R (vright (-(Pi.single 0 1) : Fin 8 → ℝ)) = P₁)
    (hp : CPol R (Lp 0) (vright (-(Pi.single 0 1) : Fin 8 → ℝ)) = flipProj)
    (u : Fin 8 → ℝ) (hu : u 0 = 0) :
    let T := (CPol R (Lp 0) (vright u)).toBlocks₂₁
    let S := (CPol R (Lp 0) (vleft u)).toBlocks₂₁
    T *ᵥ u = (u ⬝ᵥ u) • Pi.single 0 1 ∧ S *ᵥ u = 0 := by
  let e : Fin 8 → ℝ := Pi.single 0 1
  let f : VV → ℝ := vright (-e)
  have hw1 : Lp 0 ⬝ᵥ Lp 0 = 1 := by simp [lp_dot]
  have he : e ⬝ᵥ e = 1 := by simp [e, single_dotProduct]
  have hf1 : f ⬝ᵥ f = 1 := by change vright (-e) ⬝ᵥ vright (-e) = _; rw [dot_right]; simp [he]
  have hcross (u v : Fin 8 → ℝ) : vleft u ⬝ᵥ vright v = 0 := by
    simp [vleft, vright, dotProduct, Fintype.sum_sum_type]
  have hwf : Lp 0 ⬝ᵥ f = 0 := hcross _ _
  have hright : Lp 0 ⬝ᵥ vright u = 0 := hcross _ _
  have hfr : f ⬝ᵥ vright u = 0 := by
    change vright (-e) ⬝ᵥ vright u = _
    rw [dot_right, neg_dotProduct]
    simp [e, hu, single_dotProduct]
  have hh := complementary_forms h hw1 hf1 hwf hright hfr hw hf hp
  let C := CPol R (Lp 0) (vright u)
  let T := C.toBlocks₂₁
  have hT : Tᵀ = -T := hh.1
  have q := CPol_facts h (Lp 0) (vright u) hright
  rw [hw, hw1, one_smul, one_smul] at q
  have pb := block_polar (CPol_sy h _ _) q.1 q.2
  have eC : C *ᵥ Lp 0 = -(vright u) := by
    change CPol R (Lp 0) (vright u) *ᵥ Lp 0 = _
    rw [CPol_apply_self h, hw, p_right]
  have eq1 : T *ᵥ e = -u := by
    have er := congrArg (fun z : VV → ℝ => z ∘ Sum.inr) eC
    dsimp [C] at er
    conv_lhs at er => rw [pb.1]
    ext j
    simpa [T, C, e, Lp, Matrix.col, vleft, vright, fromBlocks_mulVec, Function.comp_def] using congrFun er j
  have eq2 : (T * T) *ᵥ u = -(u ⬝ᵥ u) • u := by
    have ee := congrArg (fun z : VV → ℝ => z ∘ Sum.inr) (Comp_self h (vright u))
    rw [← (Comp R (vright u)).fromBlocks_toBlocks] at ee
    have ex : ((Comp R (vright u)).toBlocks₂₂) *ᵥ u = 0 := by
      ext j
      have ej := congrFun ee j
      simp only [vright, fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr] at ej
      change ((((Comp R (vright u)).toBlocks₂₁) *ᵥ (0 : Fin 8 → ℝ)) +
        (Comp R (vright u)).toBlocks₂₂ *ᵥ u) j = 0 at ej
      simpa only [mulVec_zero, zero_add, Pi.zero_apply] using ej
    rw [pb.2.2, dot_right, show (CPol R (Lp 0) (vright u)).toBlocks₂₁ = T from rfl,
      hT, Matrix.mul_neg, sub_neg_eq_add] at ex
    rw [add_mulVec, smul_mulVec, one_mulVec] at ex
    simpa only [neg_smul] using eq_neg_of_add_eq_zero_right ex
  refine ⟨skew_turns_back hT he eq1 eq2, ?_⟩
  have qz : Comp R (vleft u) *ᵥ Lp 0 = 0 := by
    apply Comp_rev_any h
    rw [hw, p_emb]
  have ec : CPol R (Lp 0) (vleft u) *ᵥ vleft u = 0 := by
    rw [CPol_comm, CPol_apply_self h, qz, neg_zero]
  have cb := CPol_facts h (Lp 0) (vleft u) (by
    change vleft e ⬝ᵥ vleft u = 0
    rw [dot_left]
    simp [e, hu, single_dotProduct])
  rw [hw, hw1, one_smul, one_smul] at cb
  have r := (block_polar (CPol_sy h _ _) cb.1 cb.2).1
  conv_lhs at ec => rw [r]
  have ff := congrArg (fun z : VV → ℝ => z ∘ Sum.inr) ec
  ext j
  simpa [fromBlocks_mulVec, vleft, Function.comp_def] using congrFun ff j


lemma CPol_add_right {R : RR} (u v w : VV → ℝ) :
    CPol R u (v + w) = CPol R u v + CPol R u w := by
  rw [CPol_comm u (v + w), CPol_add, CPol_comm v u, CPol_comm w u]

lemma CPol_smul_right {R : RR} (u v : VV → ℝ) (s : ℝ) :
    CPol R u (s • v) = s • CPol R u v := by
  rw [CPol_comm u (s • v), CPol_smul, CPol_comm v u]

lemma five_from_polar_coefficients {R : RR} (h : Cur R) {a b : ℝ} (ha : 0 < a)
    (hw : Comp R (Lp 0) = P₀) (hf : Comp R (vright (-(Pi.single 0 1) : Fin 8 → ℝ)) = P₁)
    (hp : CPol R (Lp 0) (vright (-(Pi.single 0 1) : Fin 8 → ℝ)) = flipProj)
    (hc : ∀ i : Fin 5, i ≠ 0 → ∃ Ω : Matrix VV VV ℝ,
      let k := Fin.castLE (by decide : 5 ≤ 8) i
      let f := vright (-(Pi.single 0 1) : Fin 8 → ℝ)
      let r := vright (Pi.single k (1 : ℝ))
      CPol R (Lp 0) (Lp k) = a • Ω ∧ CPol R f r = a • Ω ∧
        CPol R f (Lp k) - CPol R (Lp 0) r = (-2 * b) • Ω) :
    ∃ e : Fin 5 → VV → ℝ, (∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) ∧
      ∀ i j, i ≠ j → Jac R (e i) *ᵥ e j = e j := by
  refine five_from_polar_normal_form (b := b) h ha hw hf hp fun s t i hi => ?_
  obtain ⟨Ω, h1, h2, h3⟩ := hc i hi
  let k := Fin.castLE (by decide : 5 ≤ 8) i
  let f := (vright (-(Pi.single 0 1) : Fin 8 → ℝ) : VV → ℝ)
  let r := (vright (Pi.single k (1 : ℝ)) : VV → ℝ)
  have eq0 : graphVec s t (Pi.single 0 1) = s • Lp 0 + t • f := by
    ext (j | j) <;> simp [graphVec, f, Lp, vleft, vright, Pi.smul_apply, smul_eq_mul, Pi.single_apply] <;> ring
  have eq1 : graphVec s t (Pi.single k 1) = s • Lp k + (-t) • r := by
    ext (j | j) <;> simp [graphVec, r, Lp, vleft, vright, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  refine ⟨Ω, ?_⟩
  change CPol R (graphVec s t (Pi.single 0 1)) (graphVec s t (Pi.single k 1)) = _
  rw [eq0, eq1, CPol_add, CPol_smul, CPol_smul, CPol_add_right, CPol_add_right]
  simp only [CPol_smul_right]
  change CPol R (Lp 0) (Lp k) = a • Ω at h1
  change CPol R f r = a • Ω at h2
  change CPol R f (Lp k) - CPol R (Lp 0) r = (-2 * b) • Ω at h3
  rw [h1, h2]
  linear_combination (norm := module) (s * t) • h3

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

open Matrix
open scoped BigOperators

abbrev Rp (i : Fin 8) : VV → ℝ := vright (Pi.single i 1)

lemma lr_dot (u v : Fin 8 → ℝ) : (vleft u : VV → ℝ) ⬝ᵥ vright v = 0 := by
  simp [dotProduct, Fintype.sum_sum_type, vleft, vright]

lemma p1_left (u : Fin 8 → ℝ) : P₁ *ᵥ vleft u = vleft u := by
  simp [P₁, vleft, fromBlocks_mulVec, Function.comp_def]

lemma projection_mixed_square {R : RR} (h : Cur R) {w f : VV → ℝ}
    (hw : w ⬝ᵥ w = 1) (hf : f ⬝ᵥ f = 1) (hwf : w ⬝ᵥ f = 0)
    (hW : Comp R w = P₀) (hF : Comp R f = P₁) :
    CPol R w f * CPol R w f = 1 := by
  have eq := (CPol_facts h w f hwf).2
  rw [hW, hF, hw, hf, one_smul, one_smul] at eq
  have e₁ : P₀ * P₁ = 0 := by simp [P₀, P₁, fromBlocks_multiply]
  have e₂ : P₁ * P₀ = 0 := by simp [P₀, P₁, fromBlocks_multiply]
  rw [e₁, e₂, add_zero, add_zero, add_comm, pcb_add] at eq
  exact eq

lemma CPol_zero_of_fixed {R : RR} (h : Cur R) {u v z : VV → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    (huz : Comp R u *ᵥ z = z) (hvz : Comp R v *ᵥ z = z) :
    CPol R u v *ᵥ z = 0 := by
  have e := congrArg (fun M => M *ᵥ z) (CPol_facts h u v huv).2
  simp only [hu, hv, one_smul, add_mulVec, ← mulVec_mulVec, huz, hvz] at e
  have ez : CPol R u v *ᵥ (CPol R u v *ᵥ z) = 0 := by
    linear_combination (norm := abel) e
  apply zero_of_sq
  rw [← sd (CPol_sy h u v), ez, zero_dotProduct]

lemma comp_fixed_of_CPol_zero {R : RR} (h : Cur R) {u v z : VV → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    (huz : Comp R u *ᵥ z = z) (hz : CPol R u v *ᵥ z = 0) :
    Comp R v *ᵥ z = z := by
  have e := congrArg (fun M => (M *ᵥ z) ⬝ᵥ z) (CPol_facts h u v huv).2
  simp only [hu, hv, one_smul, add_mulVec, ← mulVec_mulVec, huz, hz, mulVec_zero,
    zero_add, add_dotProduct] at e
  rw [sd (Comp_sy h u), huz] at e
  exact comp_fixed_of_dot h hv (by linarith)

lemma CPol_mixed_anticommute {R : RR} (h : Cur R) {w x u v : VV → ℝ}
    (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1) (hwx : w ⬝ᵥ x = 0)
    (hQ : Comp R w = Comp R x)
    (hwu : w ⬝ᵥ u = 0) (hxu : x ⬝ᵥ u = 0)
    (hwv : w ⬝ᵥ v = 0) (hxv : x ⬝ᵥ v = 0) :
    CPol R w u * CPol R x v + CPol R x v * CPol R w u +
      (CPol R w v * CPol R x u + CPol R x u * CPol R w v) = 0 := by
  have e (z : VV → ℝ) (h₁ : w ⬝ᵥ z = 0) (h₂ : x ⬝ᵥ z = 0) :=
    (Comp_same_polar_compressions h hw hx hwx h₁ h₂ hQ).2.2
  have e₃ := e (u + v) (by rw [dotProduct_add, hwu, hwv, add_zero])
    (by rw [dotProduct_add, hxu, hxv, add_zero])
  simp only [CPol_add_right, Matrix.add_mul, Matrix.mul_add] at e₃
  linear_combination (norm := abel) e₃ - e u hwu hxu - e v hwv hxv

set_option maxHeartbeats 800000 in
lemma second_complement {R : RR} (h : Cur R)
    (hwQ : Comp R (Lp 0) = P₀) (hxQ : Comp R (Lp 1) = P₀)
    {f : Fin 8 → ℝ} (hf : f ⬝ᵥ f = 1) (hfQ : Comp R (vright f) = P₁) :
    ∃ g : Fin 8 → ℝ, g ⬝ᵥ g = 1 ∧ f ⬝ᵥ g = 0 ∧ Comp R (vright g) = P₁ ∧
      CPol R (Lp 0) (vright f) *ᵥ Lp 1 = vright g := by
  let w := Lp 0
  let x := Lp 1
  let z : VV → ℝ := vright f
  let T := CPol R w z
  have hw : w ⬝ᵥ w = 1 := by simp [w, lp_dot]
  have hx : x ⬝ᵥ x = 1 := by simp [x, lp_dot]
  have hwx : w ⬝ᵥ x = 0 := by simp [w, x, lp_dot]
  have hz : z ⬝ᵥ z = 1 := (dot_right f f).trans hf
  have hwz : w ⬝ᵥ z = 0 := lr_dot _ _
  have hxz : x ⬝ᵥ z = 0 := lr_dot _ _
  have ht := CPol_facts h w z hwz
  change Comp R w = P₀ at hwQ
  change Comp R x = P₀ at hxQ
  change Comp R z = P₁ at hfQ
  rw [hwQ, hw, one_smul] at ht
  have TG : P₀ *ᵥ (T *ᵥ x) = T *ᵥ x := by
    have e := congrArg (fun M => M *ᵥ x) ht.1
    simpa only [add_mulVec, ← mulVec_mulVec, show P₀ *ᵥ x = 0 from p_emb _,
      mulVec_zero, add_zero, T] using e
  let g : Fin 8 → ℝ := (T *ᵥ x) ∘ Sum.inr
  have hg : T *ᵥ x = vright g := by
    ext (i | i)
    · have e := congrFun TG (.inl i)
      rw [show (P₀ *ᵥ (T *ᵥ x)) (.inl i) = 0 by simp only [P₀, ← mulVec_mulVec, fromBlocks_mulVec,
        Function.comp_def, Sum.elim_inl, zero_mulVec, add_zero, Pi.zero_apply]] at e
      exact e.symm
    · rfl
  have gg : (vright g : VV → ℝ) ⬝ᵥ vright g = 1 := by
    rw [← hg, ← sd (CPol_sy h w z), mulVec_mulVec,
      projection_mixed_square h hw hz hwz hwQ hfQ, one_mulVec, hx]
  have fg : z ⬝ᵥ vright g = 0 := by
    rw [← hg, dotProduct_comm z, sd (CPol_sy h w z)]
    change x ⬝ᵥ (CPol R w z *ᵥ z) = 0
    rw [CPol_comm, CPol_apply_self h, hfQ, p1_left, dotProduct_neg, dotProduct_comm x w, hwx, neg_zero]
  refine ⟨g, (dot_right g g).symm.trans gg, (dot_right f g).symm.trans fg, ?_, hg⟩
  apply eq_proj_of_fixed_left R h gg
  intro i
  change Comp R (vright g) *ᵥ Lp i = Lp i
  by_cases h0 : i = 0
  · subst i
    apply comp_fixed_of_dot h gg
    rw [Comp_ks h, hwQ, p_right, gg, hw]
  by_cases h1 : i = 1
  · subst i
    apply comp_fixed_of_dot h gg
    rw [Comp_ks h, hxQ, p_right, gg, hx]
  let y := Lp i
  have hy : y ⬝ᵥ y = 1 := by simp [y, lp_dot]
  have hwy : w ⬝ᵥ y = 0 := by simp [w, y, lp_dot, Ne.symm h0]
  have hxy : x ⬝ᵥ y = 0 := by simp [x, y, lp_dot, Ne.symm h1]
  have hyw : Comp R y *ᵥ w = 0 := Comp_rev_any h (hwQ ▸ p_emb _)
  have Cw : CPol R w y *ᵥ w = 0 := by rw [CPol_apply_self h, hwQ, p_emb, neg_zero]
  have Dw : CPol R x y *ᵥ w = 0 := Tfirst h hx hxy (hxQ ▸ p_emb _) hyw
  have Dy : Comp R y *ᵥ z = z := by
    apply comp_fixed_of_dot h hy
    rw [Comp_ks h, hfQ, p1_left, hy, hz]
  have Dz : CPol R x y *ᵥ z = 0 :=
    CPol_zero_of_fixed h hx hy hxy (hxQ ▸ p_right _) Dy
  have Tz : T *ᵥ w = -z := by
    change CPol R w z *ᵥ w = _
    rw [CPol_apply_self h, hwQ, p_right]
  have Fw : CPol R x z *ᵥ w = -vright g := by
    have cc := CPol_cyc h w x z
    rw [CPol_eq_zero_of_same h hw hx hwx (hwQ.trans hxQ.symm),
      zero_mulVec, zero_add, hg] at cc
    rw [CPol_comm x z]
    exact eq_neg_of_add_eq_zero_left cc
  have anti := CPol_mixed_anticommute h hw hx hwx (hwQ.trans hxQ.symm) hwy hxy hwz hxz
  have e := congrArg (fun M => M *ᵥ w) anti
  simp only [add_mulVec, ← mulVec_mulVec, Cw, Dw, Fw, show CPol R w z *ᵥ w = -z from Tz,
    mulVec_zero, mulVec_neg, Dz, neg_zero, add_zero, zero_mulVec] at e
  have Cg : CPol R w y *ᵥ vright g = 0 := by simpa using e
  have yg : Comp R y *ᵥ vright g = vright g :=
    comp_fixed_of_CPol_zero h hw hy hwy (hwQ ▸ p_right _) Cg
  exact comp_fixed_of_dot h gg (by rw [Comp_ks h, yg, hy, gg])

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix
open scoped BigOperators
section
open Matrix
variable {κ ν : Type} [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]
/-- The curvature tensor as a form in four vectors. -/
def transport_F (R : κ → κ → κ → κ → ℝ) (a b c d : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, a i * b j * c k * d l * R i j k l

section form
variable (R : κ → κ → κ → κ → ℝ)

lemma transport_F_congr {f g : κ → κ → κ → κ → ℝ} (h : ∀ i j k l, f i j k l = g i j k l) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, g i j k l :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => h i j k l

lemma transport_F_add1 (a a' b c d : κ → ℝ) : transport_F R (a + a') b c d = transport_F R a b c d + transport_F R a' b c d := by
  simp only [transport_F, ← Finset.sum_add_distrib]
  exact transport_F_congr fun i j k l => by simp only [Pi.add_apply]; ring
lemma transport_F_add2 (a b b' c d : κ → ℝ) : transport_F R a (b + b') c d = transport_F R a b c d + transport_F R a b' c d := by
  simp only [transport_F, ← Finset.sum_add_distrib]
  exact transport_F_congr fun i j k l => by simp only [Pi.add_apply]; ring
lemma transport_F_add3 (a b c c' d : κ → ℝ) : transport_F R a b (c + c') d = transport_F R a b c d + transport_F R a b c' d := by
  simp only [transport_F, ← Finset.sum_add_distrib]
  exact transport_F_congr fun i j k l => by simp only [Pi.add_apply]; ring
lemma transport_F_smul1 (t : ℝ) (a b c d : κ → ℝ) : transport_F R (t • a) b c d = t * transport_F R a b c d := by
  simp only [transport_F, Finset.mul_sum]
  exact transport_F_congr fun i j k l => by simp only [Pi.smul_apply, smul_eq_mul]; ring
lemma transport_F_smul2 (t : ℝ) (a b c d : κ → ℝ) : transport_F R a (t • b) c d = t * transport_F R a b c d := by
  simp only [transport_F, Finset.mul_sum]
  exact transport_F_congr fun i j k l => by simp only [Pi.smul_apply, smul_eq_mul]; ring
lemma transport_F_smul3 (t : ℝ) (a b c d : κ → ℝ) : transport_F R a b (t • c) d = t * transport_F R a b c d := by
  simp only [transport_F, Finset.mul_sum]
  exact transport_F_congr fun i j k l => by simp only [Pi.smul_apply, smul_eq_mul]; ring
lemma transport_F_smul4 (t : ℝ) (a b c d : κ → ℝ) : transport_F R a b c (t • d) = t * transport_F R a b c d := by
  simp only [transport_F, Finset.mul_sum]
  exact transport_F_congr fun i j k l => by simp only [Pi.smul_apply, smul_eq_mul]; ring

variable {R}

lemma transport_pair_symm (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : κ) :
    R i j k l = R k l i j := by
  linarith [r3 i j k l, r3 j k l i, r3 k l i j, r3 l i j k, r1 i j k l, r2 i j k l, r1 j k i l,
    r2 j k i l, r1 k i j l, r2 k i j l, r1 j k l i, r2 j k l i, r1 k l j i, r2 k l j i,
    r1 l j k i, r2 l j k i, r1 k l i j, r2 k l i j, r1 l i k j, r2 l i k j, r1 i k l j,
    r2 i k l j, r1 l i j k, r2 l i j k, r1 i j l k, r2 i j l k, r1 j l i k, r2 j l i k]

lemma transport_F_flip (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (a b c d : κ → ℝ) : transport_F R a b c d = transport_F R b a d c := by
  have e : transport_F R b a d c = ∑ j, ∑ i, ∑ l, ∑ k, b j * a i * d l * c k * R j i l k := rfl
  rw [e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [r1 i j k l, r2 j i k l]
  ring

lemma transport_F_pair (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (a b c d : κ → ℝ) : transport_F R a b c d = transport_F R c d a b := by
  have h : ∀ f : κ → κ → κ → κ → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    intro f
    have := Finset.sum_comm (s := (Finset.univ : Finset (κ × κ)))
      (t := (Finset.univ : Finset (κ × κ))) (f := fun p q => f p.1 p.2 q.1 q.2)
    simpa only [Fintype.sum_prod_type] using this
  rw [transport_F, h, transport_F]
  exact transport_F_congr fun k l i j => by rw [transport_pair_symm r1 r2 r3 i j k l]; ring

lemma transport_F_jac (u x y : κ → ℝ) : transport_F R x u u y = y ⬝ᵥ (Jac R u).mulVec x := by
  have e : y ⬝ᵥ (Jac R u).mulVec x = ∑ l, ∑ i, ∑ j, ∑ k, x i * u j * u k * y l * R i j k l := by
    simp only [dotProduct, mulVec, of_apply, Finset.sum_mul, Finset.mul_sum]
    exact transport_F_congr fun l i j k => by ring
  rw [e, transport_F]
  exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun j _ => Finset.sum_comm))).symm

end form


section transport
variable (R : κ → κ → κ → κ → ℝ)

lemma transport_F_n1 {R : κ → κ → κ → κ → ℝ} (r1 : ∀ i j k l, R i j k l = -R j i k l)
    (a b c d : κ → ℝ) : transport_F R a b c d = -transport_F R b a c d := by
  have e : transport_F R b a c d = ∑ j, ∑ i, ∑ k, ∑ l, b j * a i * c k * d l * R j i k l := rfl
  rw [e, Finset.sum_comm]
  simp only [transport_F, ← Finset.sum_neg_distrib]
  exact transport_F_congr fun i j k l => by rw [r1 i j k l]; ring

lemma transport_F_n2 {R : κ → κ → κ → κ → ℝ} (r1 : ∀ i j k l, R i j k l = -R j i k l)
    (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (a b c d : κ → ℝ) : transport_F R a b c d = -transport_F R a b d c := by
  rw [transport_F_flip r1 r2, transport_F_n1 r1]

lemma transport_F_cyc {R : κ → κ → κ → κ → ℝ} (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (a b c d : κ → ℝ) : transport_F R a b c d + transport_F R b c a d + transport_F R c a b d = 0 := by
  have e1 : transport_F R b c a d = ∑ i, ∑ j, ∑ k, ∑ l, a i * b j * c k * d l * R j k i l := by
    have : transport_F R b c a d = ∑ j, ∑ k, ∑ i, ∑ l, b j * c k * a i * d l * R j k i l := rfl
    rw [this, Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
    exact transport_F_congr fun i j k l => by ring
  have e2 : transport_F R c a b d = ∑ i, ∑ j, ∑ k, ∑ l, a i * b j * c k * d l * R k i j l := by
    have : transport_F R c a b d = ∑ k, ∑ i, ∑ j, ∑ l, c k * a i * b j * d l * R k i j l := rfl
    rw [this, Finset.sum_comm, Finset.sum_congr rfl fun i _ => Finset.sum_comm]
    exact transport_F_congr fun i j k l => by ring
  rw [e1, e2, transport_F]
  simp only [← Finset.sum_add_distrib, ← mul_add, r3, mul_zero, Finset.sum_const_zero]

lemma transport_F_sum2 {ι : Type} (s : Finset ι) (a c d : κ → ℝ) (b : ι → κ → ℝ) :
    transport_F R a (∑ j ∈ s, b j) c d = ∑ j ∈ s, transport_F R a (b j) c d :=
  map_sum (IsLinearMap.mk' (fun b => transport_F R a b c d) ⟨fun x y => transport_F_add2 R a x y c d, fun t x => transport_F_smul2 R t a x c d⟩) b s
lemma transport_F_sum3 {ι : Type} (s : Finset ι) (a b d : κ → ℝ) (c : ι → κ → ℝ) :
    transport_F R a b (∑ j ∈ s, c j) d = ∑ j ∈ s, transport_F R a b (c j) d :=
  map_sum (IsLinearMap.mk' (fun c => transport_F R a b c d) ⟨fun x y => transport_F_add3 R a b x y d, fun t x => transport_F_smul3 R t a b x d⟩) c s

/-- The tensor in an orthonormal frame. -/
def transport_Fr (Q : Matrix (κ) ν ℝ) (a b c d : ν) : ℝ := transport_F R (Qᵀ a) (Qᵀ b) (Qᵀ c) (Qᵀ d)

lemma transport_Jac_Fr (Q : Matrix (κ) ν ℝ) (u : ν → ℝ) : Jac (transport_Fr R Q) u = Qᵀ * Jac R (Q *ᵥ u) * Q := by
  ext l i
  have e : (Qᵀ * Jac R (Q *ᵥ u) * Q) l i = Qᵀ l ⬝ᵥ (Jac R (Q *ᵥ u) *ᵥ Qᵀ i) := by
    rw [Matrix.mul_assoc]; rfl
  have q : Q *ᵥ u = ∑ j, u j • Qᵀ j := by
    ext a; simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e, ← transport_F_jac]
  nth_rewrite 1 [q]
  rw [q, transport_F_sum2]
  simp only [Jac, of_apply, transport_Fr, transport_F_smul2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transport_F_sum3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [transport_F_smul3]; ring
end transport
end

variable {κ ν : Type} [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]
variable {R : κ → κ → κ → κ → ℝ}

lemma transport_frame_dot (M : Matrix (κ) ν ℝ) (hM : Mᵀ * M = 1) (u v : ν → ℝ) :
    (M *ᵥ u) ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hM, one_mulVec]

lemma transport_Comp_Fr (M : Matrix (κ) ν ℝ) (hM : Mᵀ * M = 1) (u : ν → ℝ) :
    Comp (transport_Fr R M) u = Mᵀ * Comp R (M *ᵥ u) * M := by
  rw [Comp, Comp, transport_Jac_Fr]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hM, transport_frame_dot M hM, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.transpose_transpose]
  have e : Mᵀ *ᵥ (M *ᵥ u) = u := by rw [mulVec_mulVec, hM, one_mulVec]
  simp [e]

lemma transport_Cur_Fr (h : Cur R) (M : Matrix (κ) ν ℝ) (h1 : Mᵀ * M = 1) (h2 : M * Mᵀ = 1) :
    Cur (transport_Fr R M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    simp [transport_Jac_Fr, transpose_mul, h.sy, Matrix.mul_assoc]
  · intro u
    rw [transport_Jac_Fr, ← mulVec_mulVec, ← mulVec_mulVec, h.zr, mulVec_zero]
  · intro u v
    have eq (a : κ → ℝ) (b : ν → ℝ) : (Mᵀ *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (M *ᵥ b) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    simp only [transport_Jac_Fr, ← mulVec_mulVec, eq]
    exact h.ks _ _
  · intro u
    rw [transport_Jac_Fr]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc M Mᵀ, h2, Matrix.one_mul, ← Matrix.mul_assoc (Jac R (M *ᵥ u)),
      h.sq, transport_frame_dot M h1, Matrix.smul_mul, Matrix.mul_smul]
  · intro u hu
    rw [transport_Jac_Fr, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, one_mul]
    exact h.tr _ ((transport_frame_dot M h1 u u).trans hu)


end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

open Matrix

variable {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
variable {R : κ → κ → κ → κ → ℝ}

lemma transport_polar (M : Matrix κ ν ℝ) (hM : Mᵀ * M = 1) (u v : ν → ℝ) :
    CPol (transport_Fr R M) u v = Mᵀ * CPol R (M *ᵥ u) (M *ᵥ v) * M := by
  have cp {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → ι → ι → ι → ℝ) (x y : ι → ℝ) :
      CPol S x y = Comp S (x + y) - Comp S x - Comp S y := by
    have eq := Comp_add (R := S) 1 x y
    simp only [one_smul, one_mul] at eq
    linear_combination (norm := abel) -eq
  rw [cp, cp]
  simp only [transport_Comp_Fr M hM, mulVec_add, Matrix.mul_sub, Matrix.sub_mul]

def HasFive {κ : Type} [Fintype κ] (R : κ → κ → κ → κ → ℝ) : Prop :=
  ∃ e : Fin 5 → κ → ℝ, (∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) ∧
    ∀ i j, i ≠ j → Jac R (e i) *ᵥ e j = e j

lemma five_transport (M : Matrix κ ν ℝ) (hM : Mᵀ * M = 1) (hN : M * Mᵀ = 1)
    (h : HasFive (transport_Fr R M)) : HasFive R := by
  obtain ⟨e, hd, hj⟩ := h
  refine ⟨fun i => M *ᵥ e i, fun i j => (transport_frame_dot M hM _ _).trans (hd i j), ?_⟩
  intro i j hij
  have eq := congrArg (fun x => M *ᵥ x) (hj i j hij)
  rw [transport_Jac_Fr, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hN, one_mul,
    ← mulVec_mulVec] at eq
  exact eq

abbrev e0 : Fin 8 → ℝ := Pi.single 0 1
abbrev minusR0 : VV → ℝ := vright (-e0)

structure Axes (R : RR) : Prop where
  w : Comp R (Lp 0) = P₀
  x : Comp R (Lp 1) = P₀
  f : Comp R minusR0 = P₁
  g : Comp R (Rp 1) = P₁
  cross : CPol R (Lp 0) minusR0 = flipProj

set_option maxHeartbeats 800000 in
lemma normalize_axes {R : RR} (h : Cur R) (hw : Comp R (Lp 0) = P₀)
    (hx : Comp R (Lp 1) = P₀) :
    ∃ (A : Matrix VV VV ℝ), Aᵀ * A = 1 ∧ A * Aᵀ = 1 ∧ Axes (transport_Fr R A) := by
  obtain ⟨f, hf, hfP⟩ := complementary_after_frame h hw hx
  change Comp R (vright f) = P₁ at hfP
  obtain ⟨g, hg, _, hgP, hTg⟩ := second_complement h hw hx hf hfP
  let z : VV → ℝ := vright f
  let T := CPol R (Lp 0) z
  let B := T.toBlocks₂₁
  have hw1 : Lp 0 ⬝ᵥ Lp 0 = 1 := by simp [lp_dot]
  have hz : z ⬝ᵥ z = 1 := (dot_right _ _).trans hf
  have hwz : Lp 0 ⬝ᵥ z = 0 := lr_dot _ _
  have hT := CPol_facts h (Lp 0) z hwz
  simp only [hw1, hw, one_smul] at hT
  have hTb : T = fromBlocks 0 Bᵀ B 0 := (block_polar (CPol_sy h _ _) hT.1 hT.2).1
  have hTT : T * T = 1 := projection_mixed_square h hw1 hz hwz hw hfP
  have hbb : Bᵀ * B = 1 ∧ B * Bᵀ = 1 := by
    rw [hTb, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at hTT
    have hI : (1 : Matrix VV VV ℝ) = fromBlocks 1 0 0 1 := by
      ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    rw [hI, fromBlocks_inj] at hTT
    exact ⟨hTT.1, by simpa only [add_zero] using hTT.2.2.2⟩
  have ht0 : T *ᵥ Lp 0 = -z := by
    change CPol R (Lp 0) z *ᵥ Lp 0 = _
    rw [CPol_apply_self h, hw, p_right]
  have ht1 : T *ᵥ Lp 1 = vright g := hTg
  have B0 : B *ᵥ e0 = -f := by
    rw [hTb] at ht0
    ext i
    simpa [Lp, z, vleft, vright, e0, fromBlocks_mulVec, Function.comp_def] using congrFun ht0 (.inr i)
  have B1 : B *ᵥ Pi.single (1 : Fin 8) 1 = g := by
    rw [hTb] at ht1
    ext i
    simpa [Lp, vleft, vright, fromBlocks_mulVec, Function.comp_def] using congrFun ht1 (.inr i)
  let A : Matrix VV VV ℝ := fromBlocks 1 0 0 B
  have transpose_A : Aᵀ = fromBlocks 1 0 0 Bᵀ := by simp [A, fromBlocks_transpose]
  have A0 : Aᵀ * A = 1 := by
    rw [transpose_A]
    simp [A, fromBlocks_multiply, hbb.1, fromBlocks_one]
  have A1 : A * Aᵀ = 1 := by
    rw [transpose_A]
    simp [A, fromBlocks_multiply, hbb.2, fromBlocks_one]
  have left (i : Fin 8) : A *ᵥ Lp i = Lp i := by
    ext (j | j) <;> simp [A, Lp, vleft, Matrix.one_apply, Pi.single_apply, eq_comm]
  have on_right (u : Fin 8 → ℝ) : A *ᵥ vright u = vright (B *ᵥ u) := by
    ext (i | i) <;> simp only [A, fromBlocks_mulVec, vright, Function.comp_def, Sum.elim_inl,
      Sum.elim_inr, one_mulVec, mulVec_zero, add_zero, zero_add, Pi.zero_apply]
    all_goals simp
  have f0 : A *ᵥ minusR0 = z := by
    change A *ᵥ vright (-e0) = vright f
    rw [on_right, mulVec_neg, B0, neg_neg]
  have g0 : A *ᵥ Rp 1 = vright g := by
    change A *ᵥ vright (Pi.single 1 1) = vright g
    rw [on_right, B1]
  have proj0 : Aᵀ * P₀ * A = P₀ := by
    rw [transpose_A]
    simp [A, P₀, fromBlocks_multiply, hbb.1]
  have proj1 : Aᵀ * P₁ * A = P₁ := by
    rw [transpose_A]
    simp [A, P₁, fromBlocks_multiply]
  refine ⟨A, A0, A1, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [transport_Comp_Fr A A0, left, hw, proj0]
  · rw [transport_Comp_Fr A A0, left, hx, proj0]
  · rw [transport_Comp_Fr A A0, f0, hfP, proj1]
  · rw [transport_Comp_Fr A A0, g0, hgP, proj1]
  · rw [transport_polar A A0, left, f0]
    change Aᵀ * T * A = flipProj
    rw [transpose_A, hTb]
    simp [A, flipProj, fromBlocks_multiply, hbb.1]

lemma five_of_normalized
    (bridge : ∀ R : RR, Cur R → Axes R → HasFive R)
    {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} (h : Cur R)
    {w x : Fin 16 → ℝ} (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1)
    (ha : Jac R w *ᵥ x = x)
    (he : ∀ v, v ⬝ᵥ w = 0 → v ⬝ᵥ x = 0 → Jac R w *ᵥ v = Jac R x *ᵥ v) :
    HasFive R := by
  obtain ⟨horth, heq⟩ := Comp_eq_of_pair h hw hx ha he
  have hp : Comp R w * Comp R w = Comp R w := by rw [Comp_sq h, hw, one_smul]
  have ht : (Comp R w).trace = 8 := by
    simp [Comp, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_vecMulVec, h.tr w hw, hw]
    norm_num
  have hz : Comp R w *ᵥ x = 0 := heq.symm ▸ Comp_self h x
  obtain ⟨M, h1, h2, hm, mw, mx⟩ :=
    matrix_projection_frame (Comp R w) (Comp_sy h w) hp ht w x hw hx horth (Comp_self h w) hz
  have mw0 : M *ᵥ Lp 0 = w := by rwa [lp_single, mulVec_single_one]
  have mx1 : M *ᵥ Lp 1 = x := by rwa [lp_single, mulVec_single_one]
  change Comp R w * M = M * P₀ at hm
  have wp : Comp (transport_Fr R M) (Lp 0) = P₀ := by
    rw [transport_Comp_Fr M h1, mw0, Matrix.mul_assoc, hm, ← Matrix.mul_assoc, h1, one_mul]
  have xp : Comp (transport_Fr R M) (Lp 1) = P₀ := by
    rw [transport_Comp_Fr M h1, mx1, ← heq, Matrix.mul_assoc, hm, ← Matrix.mul_assoc, h1, one_mul]
  have hFr := transport_Cur_Fr h M h1 h2
  obtain ⟨A, a1, a2, haxes⟩ := normalize_axes hFr wp xp
  exact five_transport M h1 h2 (five_transport A a1 a2 (bridge _ (transport_Cur_Fr hFr A a1 a2) haxes))

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix

abbrev V8 := Fin 8 → ℝ
abbrev M8 := Matrix (Fin 8) (Fin 8) ℝ
abbrev L (u : V8) : VV → ℝ := vleft u
abbrev Rt (u : V8) : VV → ℝ := vright u
abbrev e1 : V8 := Pi.single 1 1
abbrev T (R : RR) (v : VV → ℝ) : M8 := (CPol R (Lp 0) v).toBlocks₂₁
abbrev S (R : RR) (v : VV → ℝ) : M8 := (CPol R minusR0 v).toBlocks₂₁
abbrev UU (R : RR) (u : V8) := T R (L u)
abbrev UF (R : RR) (u : V8) := T R (Rt u)
abbrev FU (R : RR) (u : V8) := S R (L u)
abbrev FF (R : RR) (u : V8) := S R (Rt u)

def offDiag (A : M8) : Matrix VV VV ℝ := fromBlocks 0 Aᵀ A 0

variable {R : RR}

lemma offDiag_left (A : M8) (u : V8) : offDiag A *ᵥ L u = Rt (A *ᵥ u) := by
  ext (i | i) <;> simp [offDiag, vleft, vright, fromBlocks_mulVec, Function.comp_def, show (fun _ : Fin 8 => (0 : ℝ)) = 0 from rfl]
lemma offDiag_right (A : M8) (u : V8) : offDiag A *ᵥ Rt u = L (Aᵀ *ᵥ u) := by
  ext (i | i) <;> simp [offDiag, vleft, vright, fromBlocks_mulVec, Function.comp_def, show (fun _ : Fin 8 => (0 : ℝ)) = 0 from rfl]

lemma left_inj : Function.Injective L := fun _ _ h => funext fun i => congrFun h (.inl i)
lemma right_inj : Function.Injective Rt := fun _ _ h => funext fun i => congrFun h (.inr i)

lemma axes_norms : Lp 0 ⬝ᵥ Lp 0 = 1 ∧ minusR0 ⬝ᵥ minusR0 = 1 := by
  constructor
  · simp [lp_dot]
  · rw [dot_right]; simp [e0, single_dotProduct]

lemma ax_left_dot (u : V8) (hu : u 0 = 0) : Lp 0 ⬝ᵥ L u = 0 := by
  rw [dot_left, single_dotProduct, one_mul, hu]

lemma ax_right_dot (u : V8) (hu : u 0 = 0) : minusR0 ⬝ᵥ Rt u = 0 := by
  rw [dot_right, neg_dotProduct, single_dotProduct, one_mul, hu, neg_zero]

lemma rl_dot (u v : V8) : Rt u ⬝ᵥ L v = 0 := by rw [dotProduct_comm, lr_dot]

lemma component_shape {A : Matrix VV VV ℝ} (hs : Aᵀ = A)
    (hp : P₀ * A + A * P₀ = A) : A = offDiag A.toBlocks₂₁ := by
  have e := A.fromBlocks_toBlocks
  have hb : A.toBlocks₁₂ = A.toBlocks₂₁ᵀ := by
    ext i j
    exact (congrFun (congrFun hs (.inl i)) (.inr j)).symm
  conv_lhs at hp => rw [← e]
  simp only [P₀, fromBlocks_multiply, fromBlocks_add, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.one_mul, Matrix.mul_one, zero_add, add_zero] at hp
  have aa : A.toBlocks₁₁ = 0 := by
    simpa only [toBlocks_fromBlocks₁₁] using (congrArg toBlocks₁₁ hp).symm
  have dd : A.toBlocks₂₂ = 0 := by
    have ed : A.toBlocks₂₂ + A.toBlocks₂₂ = A.toBlocks₂₂ := congrArg toBlocks₂₂ hp
    exact add_left_cancel (ed.trans (add_zero _).symm)
  conv_lhs => rw [← e]
  rw [aa, hb, dd, offDiag]

lemma comp_blocks (h : Cur R) (ha : Axes R) (v : VV → ℝ)
    (hwv : Lp 0 ⬝ᵥ v = 0) (hfv : minusR0 ⬝ᵥ v = 0) :
    CPol R (Lp 0) v = offDiag (T R v) ∧
    CPol R minusR0 v = offDiag (S R v) ∧
    (T R v)ᵀ = -T R v ∧ (S R v)ᵀ = -S R v ∧
    (Comp R v).toBlocks₁₁ = -(T R v * T R v) ∧
    (Comp R v).toBlocks₂₂ = -(S R v * S R v) ∧
    T R v * T R v + S R v * S R v = -(v ⬝ᵥ v) • 1 := by
  have herr := complementary_forms h axes_norms.1 axes_norms.2 (lr_dot _ _) hwv hfv ha.w ha.f ha.cross
  dsimp only at herr
  have bw := CPol_facts h (Lp 0) v hwv
  have bf := CPol_facts h minusR0 v hfv
  simp only [ha.w, axes_norms.1, one_smul] at bw
  simp only [ha.f, axes_norms.2, one_smul] at bf
  have pb := block_polar (CPol_sy h (Lp 0) v) bw.1 bw.2
  have hh : P₁ = 1 - P₀ := by
    linear_combination (norm := abel) pcb_add
  have sf : P₀ * CPol R minusR0 v + CPol R minusR0 v * P₀ = CPol R minusR0 v := by
    have bb := bf.1
    simp only [hh, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one] at bb
    linear_combination (norm := abel) -bb
  refine ⟨pb.1, component_shape (CPol_sy h _ _) sf, herr.1, herr.2.1, ?_, ?_, herr.2.2⟩
  · rw [pb.2.1, herr.1, Matrix.neg_mul]
  · rw [pb.2.2, herr.1, Matrix.mul_neg]
    linear_combination (norm := module) herr.2.2

lemma UU_add (u v : V8) : UU R (u + v) = UU R u + UU R v := by
  have e : L (u + v) = L u + L v := by ext (i | i) <;> simp [vleft, vright]
  rw [show UU R (u + v) = T R (L (u + v)) by rfl, e, show
      T R (L u + L v) = T R (L u) + T R (L v) from congrArg toBlocks₂₁ (CPol_add_right _ _ _)]
lemma FF_add (u v : V8) : FF R (u + v) = FF R u + FF R v := by
  have e : Rt (u + v) = Rt u + Rt v := by ext (i | i) <;> simp [vleft, vright]
  rw [show FF R (u + v) = S R (Rt (u + v)) by rfl, e, show
      S R (Rt u + Rt v) = S R (Rt u) + S R (Rt v) from congrArg toBlocks₂₁ (CPol_add_right _ _ _)]
lemma UF_add (u v : V8) : UF R (u + v) = UF R u + UF R v := by
  have e : Rt (u + v) = Rt u + Rt v := by ext (i | i) <;> simp [vleft, vright]
  rw [show UF R (u + v) = T R (Rt (u + v)) by rfl, e, show
      T R (Rt u + Rt v) = T R (Rt u) + T R (Rt v) from congrArg toBlocks₂₁ (CPol_add_right _ _ _)]
lemma FU_add (u v : V8) : FU R (u + v) = FU R u + FU R v := by
  have e : L (u + v) = L u + L v := by ext (i | i) <;> simp [vleft, vright]
  rw [show FU R (u + v) = S R (L (u + v)) by rfl, e, show
      S R (L u + L v) = S R (L u) + S R (L v) from congrArg toBlocks₂₁ (CPol_add_right _ _ _)]

lemma polar_e0 (h : Cur R) (ha : Axes R) (u : V8) (hu : u 0 = 0) :
    UU R u *ᵥ e0 = 0 ∧ UF R u *ᵥ e0 = -u ∧
    FU R u *ᵥ e0 = -u ∧ FF R u *ᵥ e0 = 0 := by
  have bl := comp_blocks h ha (L u) (ax_left_dot u hu) (rl_dot _ _)
  have br := comp_blocks h ha (Rt u) (lr_dot _ _) (ax_right_dot u hu)
  have eq (v : VV → ℝ) :
      CPol R (Lp 0) v *ᵥ Lp 0 = -(P₀ *ᵥ v) := by rw [CPol_apply_self h, ha.w]
  have a := eq (L u)
  have b := eq (Rt u)
  rw [bl.1, offDiag_left, p_emb, neg_zero] at a
  rw [br.1, offDiag_left, p_right] at b
  have eq' (v : VV → ℝ) :
      CPol R minusR0 v *ᵥ minusR0 = -(P₁ *ᵥ v) := by rw [CPol_apply_self h, ha.f]
  have c := eq' (L u)
  have d := eq' (Rt u)
  rw [bl.2.1, offDiag_right, bl.2.2.2.1, neg_mulVec, mulVec_neg, neg_neg, p1_left] at c
  rw [br.2.1, offDiag_right, br.2.2.2.1, neg_mulVec, mulVec_neg, neg_neg] at d
  have z : P₁ *ᵥ Rt u = 0 := by
    ext (i | i) <;> simp [P₁, vright, fromBlocks_mulVec, Function.comp_def]
  rw [z, neg_zero] at d
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    exact congrFun a (.inr i)
  · ext i
    exact congrFun b (.inr i)
  · ext i
    exact congrFun c (.inl i)
  · ext i
    exact congrFun d (.inl i)

lemma lower_self (M : Matrix VV VV ℝ) (u : V8) (h : M *ᵥ Rt u = 0) :
    M.toBlocks₂₂ *ᵥ u = 0 := by
  rw [← M.fromBlocks_toBlocks] at h
  ext i
  simpa [fromBlocks_mulVec, Function.comp_def, vright, show (fun _ : Fin 8 => (0 : ℝ)) = 0 from rfl] using congrFun h (.inr i)

lemma upper_self (M : Matrix VV VV ℝ) (u : V8) (h : M *ᵥ L u = 0) :
    M.toBlocks₁₁ *ᵥ u = 0 := by
  rw [← M.fromBlocks_toBlocks] at h
  ext i
  simpa [fromBlocks_mulVec, Function.comp_def, vleft, show (fun _ : Fin 8 => (0 : ℝ)) = 0 from rfl] using congrFun h (.inl i)

lemma polar_turn (h : Cur R) (ha : Axes R) (u : V8) (hu : u 0 = 0) :
    UU R u *ᵥ u = 0 ∧ UF R u *ᵥ u = (u ⬝ᵥ u) • e0 ∧
    FU R u *ᵥ u = (u ⬝ᵥ u) • e0 ∧ FF R u *ᵥ u = 0 := by
  obtain ⟨b, a⟩ := pure_complement_blocks h ha.w ha.f ha.cross u hu
  have bl := comp_blocks h ha (L u) (ax_left_dot u hu) (rl_dot _ _)
  have br := comp_blocks h ha (Rt u) (lr_dot _ _) (ax_right_dot u hu)
  have e := polar_e0 h ha u hu
  have en : e0 ⬝ᵥ e0 = 1 := by simp [e0, single_dotProduct]
  have eq : (UU R u * UU R u) *ᵥ u = 0 := by rw [← mulVec_mulVec, a, mulVec_zero]
  have ed : (FU R u * FU R u) *ᵥ u = -(u ⬝ᵥ u) • u := by
    have em := bl.2.2.2.2.2.2
    rw [dot_left] at em
    have xx := congrArg (fun M => M *ᵥ u) em
    simp only [add_mulVec, eq, zero_add, smul_mulVec, one_mulVec] at xx
    exact xx
  have d0 : Comp R (Rt u) *ᵥ minusR0 = 0 := by
    apply Comp_rev_any h
    rw [ha.f]
    ext (i | i) <;> simp [P₁, vright, fromBlocks_mulVec, Function.comp_def]
  have dn : CPol R minusR0 (Rt u) *ᵥ Rt u = 0 := by
    rw [CPol_comm, CPol_apply_self h, d0, neg_zero]
  rw [br.2.1, offDiag_right, br.2.2.2.1, neg_mulVec] at dn
  refine ⟨a, b, skew_turns_back bl.2.2.2.1 en e.2.2.1 ed, ?_⟩
  ext i
  have de : -((FF R u *ᵥ u) i) = 0 := congrFun dn (.inl i)
  exact neg_eq_zero.mp de

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix

variable {R : RR}

lemma e1_zero : e1 0 = 0 := by norm_num [e1, Pi.single_apply]
lemma e1_unit : e1 ⬝ᵥ e1 = 1 := by simp [e1]
lemma e1_dot (u : V8) : e1 ⬝ᵥ u = u 1 := by simp [e1]
lemma e0_dot (u : V8) : e0 ⬝ᵥ u = u 0 := by simp [e0]

lemma AU_e1 (h : Cur R) (ha : Axes R) : UU R e1 = 0 :=
  congrArg toBlocks₂₁ (CPol_eq_zero_of_same h axes_norms.1
    (by simpa only [dot_left] using e1_unit)
    (ax_left_dot _ e1_zero) (ha.w.trans ha.x.symm))

lemma DF_e1 (h : Cur R) (ha : Axes R) : FF R e1 = 0 :=
  congrArg toBlocks₂₁ (CPol_eq_zero_of_same h axes_norms.2
    (by simpa only [dot_right] using e1_unit)
    (ax_right_dot _ e1_zero) (ha.f.trans ha.g.symm))

abbrev JJ (R : RR) := UF R e1
abbrev II (R : RR) := FU R e1

lemma axis_structures (h : Cur R) (ha : Axes R) :
    (JJ R)ᵀ = -JJ R ∧ (II R)ᵀ = -II R ∧
    JJ R * JJ R = -1 ∧ II R * II R = -1 ∧
    JJ R *ᵥ e0 = -e1 ∧ II R *ᵥ e0 = -e1 ∧
    JJ R *ᵥ e1 = e0 ∧ II R *ᵥ e1 = e0 := by
  have bl := comp_blocks h ha (L e1) (ax_left_dot _ e1_zero) (rl_dot _ _)
  have br := comp_blocks h ha (Rt e1) (lr_dot _ _) (ax_right_dot _ e1_zero)
  have U := bl.2.2.2.2.2.2
  have V := br.2.2.2.2.2.2
  change UU R e1 * UU R e1 + II R * II R = _ at U
  change JJ R * JJ R + FF R e1 * FF R e1 = _ at V
  simp only [AU_e1 h ha, Matrix.zero_mul, zero_add, dot_left, e1_unit, neg_smul, one_smul] at U
  simp only [DF_e1 h ha, Matrix.zero_mul, add_zero, dot_right, e1_unit, neg_smul, one_smul] at V
  obtain ⟨_, a, b, _⟩ := polar_e0 h ha e1 e1_zero
  obtain ⟨_, c, d, _⟩ := polar_turn h ha e1 e1_zero
  rw [e1_unit, one_smul] at c d
  exact ⟨br.2.2.1, bl.2.2.2.1, V, U, a, b, c, d⟩

def anti8 (A B : M8) : M8 := A * B + B * A

lemma norm_mixed (h : Cur R) (ha : Axes R) (u v : V8) (hu : u 0 = 0) (hv : v 0 = 0) :
    anti8 (UU R u) (UF R v) + anti8 (FU R u) (FF R v) = 0 := by
  have p := (comp_blocks h ha (L u + Rt v) (by rw [dotProduct_add, ax_left_dot _ hu, lr_dot, add_zero])
    (by rw [dotProduct_add, rl_dot, ax_right_dot _ hv, zero_add])).2.2.2.2.2.2
  have a := (comp_blocks h ha (L u) (ax_left_dot _ hu) (rl_dot _ _)).2.2.2.2.2.2
  have b := (comp_blocks h ha (Rt v) (lr_dot _ _) (ax_right_dot _ hv)).2.2.2.2.2.2
  have t : T R (L u + Rt v) = UU R u + UF R v := congrArg toBlocks₂₁ (CPol_add_right _ _ _)
  have s : S R (L u + Rt v) = FU R u + FF R v := congrArg toBlocks₂₁ (CPol_add_right _ _ _)
  rw [t, s] at p
  simp only [Matrix.add_mul, Matrix.mul_add, dotProduct_add, add_dotProduct, lr_dot, rl_dot, add_zero,
    zero_add, neg_add, add_smul] at p
  unfold anti8
  linear_combination (norm := abel) p - a - b

lemma norm_left (h : Cur R) (ha : Axes R) (u v : V8) (hu : u 0 = 0) (hv : v 0 = 0) :
    anti8 (UU R u) (UU R v) + anti8 (FU R u) (FU R v) = -(2 * (u ⬝ᵥ v)) • 1 := by
  have b (z : V8) (hz : z 0 = 0) :
      UU R z * UU R z + FU R z * FU R z = -(z ⬝ᵥ z) • 1 := by
    simpa only [dot_left] using (comp_blocks h ha (L z) (ax_left_dot _ hz) (rl_dot _ _)).2.2.2.2.2.2
  have p := b (u+v) (by simp [hu,hv])
  rw [UU_add, FU_add] at p
  simp only [Matrix.add_mul, Matrix.mul_add, add_dotProduct, dotProduct_add, dotProduct_comm v u,
    neg_add, add_smul] at p
  unfold anti8
  linear_combination (norm := module) p - b u hu - b v hv

lemma norm_right (h : Cur R) (ha : Axes R) (u v : V8) (hu : u 0 = 0) (hv : v 0 = 0) :
    anti8 (UF R u) (UF R v) + anti8 (FF R u) (FF R v) = -(2 * (u ⬝ᵥ v)) • 1 := by
  have b (z : V8) (hz : z 0 = 0) :
      UF R z * UF R z + FF R z * FF R z = -(z ⬝ᵥ z) • 1 := by
    simpa only [dot_right] using (comp_blocks h ha (Rt z) (lr_dot _ _) (ax_right_dot _ hz)).2.2.2.2.2.2
  have p := b (u+v) (by simp [hu,hv])
  rw [UF_add, FF_add] at p
  simp only [Matrix.add_mul, Matrix.mul_add, add_dotProduct, dotProduct_add, dotProduct_comm v u,
    neg_add, add_smul] at p
  unfold anti8
  linear_combination (norm := module) p - b u hu - b v hv

lemma anti8_comm (A B : M8) : anti8 A B = anti8 B A := by
  unfold anti8
  rw [add_comm]

lemma axis_anticommutes (h : Cur R) (ha : Axes R) (u : V8) (hu : u 0 = 0) (hx : u 1 = 0) :
    anti8 (UU R u) (JJ R) = 0 ∧ anti8 (UF R u) (JJ R) = 0 ∧
    anti8 (FU R u) (II R) = 0 ∧ anti8 (FF R u) (II R) = 0 := by
  have a := norm_mixed h ha u e1 hu e1_zero
  have b := norm_right h ha u e1 hu e1_zero
  have c := norm_left h ha u e1 hu e1_zero
  have d := norm_mixed h ha e1 u e1_zero hu
  have eq : u ⬝ᵥ e1 = 0 := by rw [dotProduct_comm, e1_dot, hx]
  simp only [anti8, DF_e1 h ha, Matrix.mul_zero, Matrix.zero_mul, add_zero] at a b
  simp only [anti8, AU_e1 h ha, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at c d
  simp only [eq, mul_zero, neg_zero, zero_smul] at b c
  exact ⟨a, b, c, (anti8_comm _ _).trans d⟩

lemma axis_relation (h : Cur R) (ha : Axes R) (u : V8) (hu : u 0 = 0) (hx : u 1 = 0) :
    UU R u *ᵥ e1 = 0 ∧ UF R u *ᵥ e1 = -(JJ R *ᵥ u) ∧
    FU R u *ᵥ e1 = -(II R *ᵥ u) ∧ FF R u *ᵥ e1 = 0 := by
  obtain ⟨a,b,c,d⟩ := axis_anticommutes h ha u hu hx
  obtain ⟨A,B,C,D⟩ := polar_e0 h ha u hu
  obtain ⟨_,_,_,_,j,i,_,_⟩ := axis_structures h ha
  have elim {P Q : M8} (e : anti8 P Q = 0) (q : Q *ᵥ e0 = -e1) :
      P *ᵥ e1 = Q *ᵥ (P *ᵥ e0) := by
    have eq := congrArg (fun M => M *ᵥ e0) e
    simp only [anti8, add_mulVec, ← mulVec_mulVec, q, mulVec_neg, zero_mulVec] at eq
    linear_combination (norm := abel) -eq
  exact ⟨by rw [elim a j, A, mulVec_zero], by rw [elim b j, B, mulVec_neg],
    by rw [elim c i, C, mulVec_neg], by rw [elim d i, D, mulVec_zero]⟩

lemma five_of_zero_polar (h : Cur R) (ha : Axes R)
    (hz : ∀ u : V8, u 0 = 0 → UU R u = 0) : HasFive R := by
  let e : Fin 5 → V8 := fun i => Pi.single (Fin.castLE (by decide : 5 ≤ 8) i) 1
  have he (i j : Fin 5) : e i ⬝ᵥ e j = if i = j then 1 else 0 := by
    simp only [e, single_dotProduct, one_mul, Pi.single_apply]
    congr 1
    exact propext ⟨fun h => Fin.ext (congrArg (fun x : Fin 8 => x.val) h), congrArg _⟩
  have aux (u : V8) : graphVec 1 0 u = L u := by
    ext (i | i) <;> simp [graphVec, vleft]
  refine graph_clique R h (by norm_num : (1 : ℝ) * 1 + 0 * 0 = 1) he ?_ ?_
  · rw [show e 0 = e0 by rfl]
    exact graph_projection_from_axes 1 0 ha.w ha.f ha.cross
  · intro i hi
    rw [aux, aux]
    change CPol R (Lp 0) (L (e i)) = 0
    have hn : (e i) 0 = 0 := by
      simp only [e, Pi.single_apply]
      have hh : 0 ≠ Fin.castLE (by decide : 5 ≤ 8) i := by
        intro h
        apply hi
        exact Fin.ext (congrArg Fin.val h).symm
      rw [if_neg hh]
    have b := (comp_blocks h ha (L (e i)) (ax_left_dot _ hn) (rl_dot _ _)).1
    rw [b, show T R (L (e i)) = UU R (e i) by rfl, hz _ hn]
    simp [offDiag]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix

lemma orth_unit {n : ℕ} (hn : n < 8) (v : Fin n → V8) :
    ∃ u : V8, u ⬝ᵥ u = 1 ∧ ∀ i, v i ⬝ᵥ u = 0 := by
  let B : Matrix (Fin n) (Fin 8) ℝ := Matrix.of v
  have hr : Module.finrank ℝ B.toLin'.range ≤ n := by
    have hh := Submodule.finrank_le B.toLin'.range
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hh
  have e := B.toLin'.finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at e
  have hk : 0 < Module.finrank ℝ B.toLin'.ker := by omega
  have hnt : Nontrivial B.toLin'.ker := Module.finrank_pos_iff.mp hk
  letI := hnt
  obtain ⟨u, hu⟩ := exists_ne (0 : B.toLin'.ker)
  have hu0 : (u : V8) ≠ 0 := by
    intro h
    exact hu (Subtype.ext h)
  obtain ⟨r, _, hunit⟩ := scale hu0
  refine ⟨r • (u : V8), hunit, fun i => ?_⟩
  have ez : B *ᵥ (u : V8) = 0 := LinearMap.mem_ker.mp u.property
  change (B *ᵥ (r • (u : V8))) i = 0
  rw [mulVec_smul, ez, smul_zero, Pi.zero_apply]

lemma J_ortho {J : M8} (hs : Jᵀ = -J) (hj : J * J = -1) (u v : V8) :
    (J *ᵥ u) ⬝ᵥ (J *ᵥ v) = u ⬝ᵥ v := by
  have e : Jᵀ * J = 1 := by rw [hs, Matrix.neg_mul, hj, neg_neg]
  exact transport_frame_dot J e u v

lemma J_move {J : M8} (hs : Jᵀ = -J) (u v : V8) :
    (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ (J *ᵥ v)) := by
  rw [dotProduct_comm (J *ᵥ u) v]
  exact skew_dot hs v u

lemma J_self {J : M8} (hs : Jᵀ = -J) (u : V8) : u ⬝ᵥ (J *ᵥ u) = 0 := by
  have e := J_move hs u u
  rw [dotProduct_comm (J *ᵥ u) u] at e
  linarith

lemma J_vec_sq {J : M8} (hJ : J * J = -1) (u : V8) :
    J *ᵥ (J *ᵥ u) = -u := by rw [mulVec_mulVec, hJ, neg_mulVec, one_mulVec]

set_option maxHeartbeats 1200000 in
lemma unit_basis {J : M8} (hs : Jᵀ = -J) (hj : J * J = -1)
    (h0 : J *ᵥ e0 = -e1) (h1 : J *ᵥ e1 = e0) :
    ∃ a b c : V8,
      let v : Fin 8 → V8 := ![e0, e1, a, J *ᵥ a, b, J *ᵥ b, c, J *ᵥ c]
      ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0 := by
  obtain ⟨a, ha, haP⟩ := orth_unit (by decide : 2 < 8) ![e0,e1]
  obtain ⟨b, hb, hbP⟩ := orth_unit (by decide : 4 < 8) ![e0,e1,a,J *ᵥ a]
  obtain ⟨c, hc, hcP⟩ := orth_unit (by decide : 6 < 8) ![e0,e1,a,J *ᵥ a,b,J *ᵥ b]
  have ha0 : e0 ⬝ᵥ a = 0 := haP 0
  have ha1 : e1 ⬝ᵥ a = 0 := haP 1
  have hb0 : e0 ⬝ᵥ b = 0 := hbP 0
  have hb1 : e1 ⬝ᵥ b = 0 := hbP 1
  have hab : a ⬝ᵥ b = 0 := hbP 2
  have hJab : (J *ᵥ a) ⬝ᵥ b = 0 := hbP 3
  have hc0 : e0 ⬝ᵥ c = 0 := hcP 0
  have hc1 : e1 ⬝ᵥ c = 0 := hcP 1
  have hac : a ⬝ᵥ c = 0 := hcP 2
  have hJac : (J *ᵥ a) ⬝ᵥ c = 0 := hcP 3
  have hbc : b ⬝ᵥ c = 0 := hcP 4
  have hJbc : (J *ᵥ b) ⬝ᵥ c = 0 := hcP 5
  have h00 : e0 ⬝ᵥ e0 = 1 := by simp [e0]
  have h01 : e0 ⬝ᵥ e1 = 0 := by rw [e0_dot, e1_zero]
  have move (u v : V8) : u ⬝ᵥ (J *ᵥ v) = -((J *ᵥ u) ⬝ᵥ v) := by rw [J_move hs, neg_neg]
  refine ⟨a,b,c,?_⟩
  dsimp only
  have solve_sym : ∀ i j : Fin 8, (i ≤ j →
      (![e0, e1, a, J *ᵥ a, b, J *ᵥ b, c, J *ᵥ c] i) ⬝ᵥ
      (![e0, e1, a, J *ᵥ a, b, J *ᵥ b, c, J *ᵥ c] j) = if i = j then 1 else 0) →
      (j ≤ i → (![e0, e1, a, J *ᵥ a, b, J *ᵥ b, c, J *ᵥ c] j) ⬝ᵥ
      (![e0, e1, a, J *ᵥ a, b, J *ᵥ b, c, J *ᵥ c] i) = if j = i then 1 else 0) →
      (![e0, e1, a, J *ᵥ a, b, J *ᵥ b, c, J *ᵥ c] i) ⬝ᵥ
      (![e0, e1, a, J *ᵥ a, b, J *ᵥ b, c, J *ᵥ c] j) = if i = j then 1 else 0 := by
    intro i j h h'
    rcases le_total i j with e | e
    · exact h e
    · simpa only [dotProduct_comm, eq_comm] using h' e
  intro i j
  apply solve_sym <;> clear solve_sym
  all_goals
    fin_cases i <;> fin_cases j <;>
      norm_num only [Fin.ext_iff, Fin.le_def, Fin.lt_def, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ',
        if_true, if_false]
  all_goals
    first
    | decide
    | rintro hle; exfalso; exact (by decide : ¬ _) hle
    | intro _
      first
      | exact h00
      | exact e1_unit
      | exact ha
      | exact hb
      | exact hc
      | exact ha0
      | exact ha1
      | exact hb0
      | exact hb1
      | exact hc0
      | exact hc1
      | exact h01
      | exact hab
      | exact hac
      | exact hbc
      | exact hJab
      | exact hJac
      | exact hJbc
      | exact J_self hs _
      | rw [J_ortho hs hj]; assumption
      | rw [move, h0, neg_dotProduct, neg_neg]; assumption
      | rw [move, h1, neg_eq_zero]; assumption
      | rw [move, neg_eq_zero]; assumption

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix

abbrev E8 (i : Fin 8) : V8 := Pi.single i 1

def mate8 (i : Fin 8) : Fin 8 := ![1,0,3,2,5,4,7,6] i
def sgn8 (i : Fin 8) : ℝ := ![-1,1,1,-1,1,-1,1,-1] i

def StandardJ (J : M8) : Prop := ∀ i, J *ᵥ E8 i = sgn8 i • E8 (mate8 i)

lemma left_block_action (Q P : M8) (u : V8) :
    fromBlocks Q 0 0 P *ᵥ L u = L (Q *ᵥ u) := by
  ext (i | i) <;> simp [fromBlocks_mulVec, Function.comp_def, vleft,
    show (fun _ : Fin 8 => (0 : ℝ)) = 0 from rfl]

lemma right_block_action (Q P : M8) (u : V8) :
    fromBlocks Q 0 0 P *ᵥ Rt u = Rt (P *ᵥ u) := by
  ext (i | i) <;> simp [fromBlocks_mulVec, Function.comp_def, vright,
    show (fun _ : Fin 8 => (0 : ℝ)) = 0 from rfl]

lemma diag_pair_orth (Q : M8) (h : Qᵀ * Q = 1) (h' : Q * Qᵀ = 1) :
    let M : Matrix VV VV ℝ := fromBlocks Q 0 0 Q
    Mᵀ * M = 1 ∧ M * Mᵀ = 1 := by
  dsimp only
  simp [fromBlocks_transpose, fromBlocks_multiply, h, h', fromBlocks_one]

lemma diag_axes {R : RR} (ha : Axes R) (Q : M8) (hQ : Qᵀ * Q = 1)
    (he0 : Q *ᵥ e0 = e0) (he1 : Q *ᵥ e1 = e1) :
    Axes (transport_Fr R (fromBlocks Q 0 0 Q)) := by
  let M : Matrix VV VV ℝ := fromBlocks Q 0 0 Q
  have hM : Mᵀ * M = 1 := (diag_pair_orth Q hQ (_root_.mul_eq_one_comm.mp hQ)).1
  have mw : M *ᵥ Lp 0 = Lp 0 := by
    change fromBlocks Q 0 0 Q *ᵥ L e0 = L e0
    rw [left_block_action, he0]
  have mx : M *ᵥ Lp 1 = Lp 1 := by
    change fromBlocks Q 0 0 Q *ᵥ L e1 = L e1
    rw [left_block_action, he1]
  have mf : M *ᵥ minusR0 = minusR0 := by
    change fromBlocks Q 0 0 Q *ᵥ Rt (-e0) = Rt (-e0)
    rw [right_block_action, mulVec_neg, he0]
  have mg : M *ᵥ Rp 1 = Rp 1 := by
    change fromBlocks Q 0 0 Q *ᵥ Rt e1 = Rt e1
    rw [right_block_action, he1]
  have t0 : Mᵀ * P₀ * M = P₀ := by simp [M, P₀, fromBlocks_transpose, fromBlocks_multiply, hQ]
  have t1 : Mᵀ * P₁ * M = P₁ := by simp [M, P₁, fromBlocks_transpose, fromBlocks_multiply, hQ]
  have t2 : Mᵀ * flipProj * M = flipProj := by
    simp [M, flipProj, fromBlocks_transpose, fromBlocks_multiply, hQ]
  change Axes (transport_Fr R M)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [transport_Comp_Fr M hM, mw, ha.w, t0]
  · rw [transport_Comp_Fr M hM, mx, ha.x, t0]
  · rw [transport_Comp_Fr M hM, mf, ha.f, t1]
  · rw [transport_Comp_Fr M hM, mg, ha.g, t1]
  · rw [transport_polar M hM, mw, mf, ha.cross, t2]

lemma diag_lower (Q : M8) (A : Matrix VV VV ℝ) :
    let M : Matrix VV VV ℝ := fromBlocks Q 0 0 Q
    (Mᵀ * A * M).toBlocks₂₁ = Qᵀ * A.toBlocks₂₁ * Q := by
  dsimp only
  conv_lhs => rw [← A.fromBlocks_toBlocks]
  simp [fromBlocks_transpose, fromBlocks_multiply]

lemma diag_JJ {R : RR} (Q : M8) (hQ : Qᵀ * Q = 1)
    (he0 : Q *ᵥ e0 = e0) (he1 : Q *ᵥ e1 = e1) :
    JJ (transport_Fr R (fromBlocks Q 0 0 Q)) = Qᵀ * JJ R * Q := by
  let M : Matrix VV VV ℝ := fromBlocks Q 0 0 Q
  have hM : Mᵀ * M = 1 := (diag_pair_orth Q hQ (_root_.mul_eq_one_comm.mp hQ)).1
  change (CPol (transport_Fr R M) (L e0) (Rt e1)).toBlocks₂₁ = _
  rw [transport_polar M hM]
  change ((fromBlocks Q 0 0 Q)ᵀ * CPol R (fromBlocks Q 0 0 Q *ᵥ L e0)
    (fromBlocks Q 0 0 Q *ᵥ Rt e1) * fromBlocks Q 0 0 Q).toBlocks₂₁ = _
  rw [left_block_action, right_block_action, he0, he1]
  exact diag_lower _ _

lemma ortho_matrix (v : Fin 8 → V8)
    (hv : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) :
    ∃ Q : M8, Qᵀ * Q = 1 ∧ ∀ i, Q *ᵥ E8 i = v i := by
  let A : M8 := Matrix.of v
  refine ⟨Aᵀ, ?_, fun i => ?_⟩
  · rw [transpose_transpose]
    ext i j
    change v i ⬝ᵥ v j = (1 : M8) i j
    rw [hv, Matrix.one_apply]
  · rw [mulVec_single_one]
    rfl

lemma standard_axes {R : RR} (h : Cur R) (ha : Axes R) :
    ∃ Q : M8, Qᵀ * Q = 1 ∧ Q *ᵥ e0 = e0 ∧ Q *ᵥ e1 = e1 ∧
      StandardJ (JJ (transport_Fr R (fromBlocks Q 0 0 Q))) := by
  obtain ⟨hj, _, hjsq, _, h0, _, h1, _⟩ := axis_structures h ha
  obtain ⟨a,b,c,hv⟩ := unit_basis hj hjsq h0 h1
  let J := JJ R
  let v : Fin 8 → V8 := ![e0,e1,a,J *ᵥ a,b,J *ᵥ b,c,J *ᵥ c]
  obtain ⟨Q,hQ,Qv⟩ := ortho_matrix v hv
  have Q0 : Q *ᵥ e0 = e0 := Qv 0
  have Q1 : Q *ᵥ e1 = e1 := Qv 1
  refine ⟨Q,hQ,Q0,Q1,?_⟩
  intro i
  rw [diag_JJ Q hQ Q0 Q1, ← mulVec_mulVec, Qv, ← mulVec_mulVec]
  have Jv : J *ᵥ v i = sgn8 i • v (mate8 i) := by
    fin_cases i
    · change J *ᵥ e0 = (-1 : ℝ) • e1
      simpa only [neg_smul, one_smul] using h0
    · change J *ᵥ e1 = (1 : ℝ) • e0
      simpa only [one_smul] using h1
    · change J *ᵥ a = (1 : ℝ) • (J *ᵥ a)
      rw [one_smul]
    · change J *ᵥ (J *ᵥ a) = (-1 : ℝ) • a
      rw [J_vec_sq hjsq, neg_smul, one_smul]
    · change J *ᵥ b = (1 : ℝ) • (J *ᵥ b)
      rw [one_smul]
    · change J *ᵥ (J *ᵥ b) = (-1 : ℝ) • b
      rw [J_vec_sq hjsq, neg_smul, one_smul]
    · change J *ᵥ c = (1 : ℝ) • (J *ᵥ c)
      rw [one_smul]
    · change J *ᵥ (J *ᵥ c) = (-1 : ℝ) • c
      rw [J_vec_sq hjsq, neg_smul, one_smul]
  rw [Jv, ← Qv, mulVec_smul, mulVec_mulVec, hQ, one_mulVec]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix

def mate6 (i : Fin 6) : Fin 6 := match i.val with
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | _ => 4
def sign6 (i : Fin 6) : ℝ := if i.val % 2 = 0 then 1 else -1

def volCoeff6 (i j k : Fin 6) : ℤ × ℤ :=
  let x := i.val / 2
  let y := j.val / 2
  let z := k.val / 2
  if x = y ∨ y = z ∨ x = z then (0,0) else
    let inversions := (if y < x then 1 else 0) + (if z < x then 1 else 0) + (if z < y then 1 else 0)
    let s : ℤ := if inversions % 2 = 0 then 1 else -1
    match i.val % 2 + j.val % 2 + k.val % 2 with
    | 0 => (s,0)
    | 1 => (0,s)
    | 2 => (-s,0)
    | _ => (0,-s)

def vol6 (a b : ℝ) (i j k : Fin 6) : ℝ :=
  ((volCoeff6 i j k).1 : ℝ) * a + ((volCoeff6 i j k).2 : ℝ) * b

private lemma volCoeff6_flip12 : ∀ i j k : Fin 6,
    volCoeff6 j i k = (-(volCoeff6 i j k).1, -(volCoeff6 i j k).2) := by
  intro i
  fin_cases i <;> decide +kernel

private lemma volCoeff6_flip23 : ∀ i j k : Fin 6,
    volCoeff6 i k j = (-(volCoeff6 i j k).1, -(volCoeff6 i j k).2) := by
  intro i
  fin_cases i <;> decide +kernel

lemma vol6_flip12 (a b : ℝ) (i j k : Fin 6) : vol6 a b i j k = -vol6 a b j i k := by
  unfold vol6
  rw [volCoeff6_flip12 i j k]
  push_cast
  ring

lemma vol6_flip23 (a b : ℝ) (i j k : Fin 6) : vol6 a b i j k = -vol6 a b i k j := by
  unfold vol6
  rw [volCoeff6_flip23 i j k]
  push_cast
  ring

set_option maxHeartbeats 2000000 in
lemma vol6_shape (t : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (p : ∀ i j k, t i j k = -t j i k) (q : ∀ i j k, t i j k = -t i k j)
    (r : ∀ i j k, sign6 j * t i (mate6 j) k = sign6 k * t i j (mate6 k)) :
    ∀ i j k, t i j k = vol6 (t 0 2 4) (t 1 2 4) i j k := by
  let V := vol6 (t 0 2 4) (t 1 2 4)
  have pV : ∀ i j k, V i j k = -V j i k := vol6_flip12 _ _
  have qV : ∀ i j k, V i j k = -V i k j := vol6_flip23 _ _
  have zz₁ (i k : Fin 6) : t i i k = 0 := by linarith [p i i k]
  have zz₂ (i j : Fin 6) : t i j j = 0 := by linarith [q i j j]
  have case_012 : t 0 1 2 = V 0 1 2 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := r 0 0 2
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq0
    linarith [eq0, zz₁ 0 3]
  have case_013 : t 0 1 3 = V 0 1 3 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := r 0 0 3
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq0
    linarith [eq0, zz₁ 0 2]
  have case_014 : t 0 1 4 = V 0 1 4 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := r 0 0 4
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq0
    linarith [eq0, zz₁ 0 5]
  have case_015 : t 0 1 5 = V 0 1 5 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := r 0 0 5
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq0
    linarith [eq0, zz₁ 0 4]
  have case_023 : t 0 2 3 = V 0 2 3 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := p 0 2 3
    have eq1 := r 2 0 2
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq1
    have eq2 := p 2 1 2
    linarith [eq0, eq1, eq2, zz₂ 1 2]
  have case_024 : t 0 2 4 = V 0 2 4 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
  have case_025 : t 0 2 5 = V 0 2 5 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := p 0 2 5
    have eq1 := r 2 0 4
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq1
    have eq2 := p 2 1 4
    linarith [eq0, eq1, eq2]
  have case_034 : t 0 3 4 = V 0 3 4 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := r 0 2 4
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq0
    have eq1 := p 0 2 5
    have eq2 := r 2 0 4
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq2
    have eq3 := p 2 1 4
    linarith [eq0, eq1, eq2, eq3]
  have case_035 : t 0 3 5 = V 0 3 5 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := r 0 2 5
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq0
    linarith [eq0]
  have case_045 : t 0 4 5 = V 0 4 5 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := p 0 4 5
    have eq1 := r 4 0 4
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq1
    have eq2 := p 4 1 4
    linarith [eq0, eq1, eq2, zz₂ 1 4]
  have case_123 : t 1 2 3 = V 1 2 3 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := p 1 2 3
    have eq1 := r 2 0 3
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq1
    have eq2 := p 2 0 2
    linarith [eq0, eq1, eq2, zz₂ 0 2]
  have case_124 : t 1 2 4 = V 1 2 4 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
  have case_125 : t 1 2 5 = V 1 2 5 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := p 1 2 5
    have eq1 := r 2 0 5
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq1
    have eq2 := p 2 0 4
    linarith [eq0, eq1, eq2]
  have case_134 : t 1 3 4 = V 1 3 4 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := r 1 2 4
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq0
    have eq1 := p 1 2 5
    have eq2 := r 2 0 5
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq2
    have eq3 := p 2 0 4
    linarith [eq0, eq1, eq2, eq3]
  have case_135 : t 1 3 5 = V 1 3 5 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := r 1 2 5
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq0
    linarith [eq0]
  have case_145 : t 1 4 5 = V 1 4 5 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := p 1 4 5
    have eq1 := r 4 0 5
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq1
    have eq2 := p 4 0 4
    linarith [eq0, eq1, eq2, zz₂ 0 4]
  have case_234 : t 2 3 4 = V 2 3 4 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := r 2 2 4
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq0
    linarith [eq0, zz₁ 2 5]
  have case_235 : t 2 3 5 = V 2 3 5 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := r 2 2 5
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq0
    linarith [eq0, zz₁ 2 4]
  have case_245 : t 2 4 5 = V 2 4 5 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := p 2 4 5
    have eq1 := r 4 2 4
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq1
    have eq2 := p 4 3 4
    linarith [eq0, eq1, eq2, zz₂ 3 4]
  have case_345 : t 3 4 5 = V 3 4 5 := by
    dsimp only [V]
    norm_num [vol6, volCoeff6]
    have eq0 := p 3 4 5
    have eq1 := r 4 2 5
    norm_num [sign6, mate6, Matrix.cons_val_succ'] at eq1
    have eq2 := p 4 2 4
    linarith [eq0, eq1, eq2, zz₂ 2 4]
  have strict (i j k : Fin 6) (hij : i < j) (hjk : j < k) : t i j k = V i j k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact False.elim ((by decide : ¬ _) hij) |
        exact False.elim ((by decide : ¬ _) hjk) | assumption
  have ordered (i j k : Fin 6) (hij : i ≤ j) (hjk : j ≤ k) : t i j k = V i j k := by
    rcases lt_or_eq_of_le hij with h | rfl
    · rcases lt_or_eq_of_le hjk with h' | rfl
      · exact strict _ _ _ h h'
      · have e := qV i j j
        linarith [zz₂ i j]
    · have e := pV i i k
      linarith [zz₁ i k]
  have orderedFirst (i j k : Fin 6) (hij : i ≤ j) : t i j k = V i j k := by
    by_cases hjk : j ≤ k
    · exact ordered _ _ _ hij hjk
    have hkj := le_of_not_ge hjk
    by_cases hik : i ≤ k
    · rw [q i j k, qV i j k, ordered i k j hik hkj]
    · have hki := le_of_not_ge hik
      rw [q i j k, qV i j k, p i k j, pV i k j, ordered k i j hki hij]
  intro i j k
  change t i j k = V i j k
  by_cases hij : i ≤ j
  · exact orderedFirst _ _ _ hij
  · rw [p i j k, pV i j k, orderedFirst j i k (le_of_not_ge hij)]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix

variable {R : RR}

lemma comp_add_one (u v : VV → ℝ) :
    Comp R (u + v) = Comp R u + CPol R u v + Comp R v := by
  simpa only [one_smul, one_mul] using (Comp_add (R := R) 1 u v)

lemma quad_polar (h : Cur R) (u v x : VV → ℝ) :
    (CPol R u v *ᵥ x) ⬝ᵥ x = 2 * ((Comp R x *ᵥ u) ⬝ᵥ v) := by
  have e := Comp_ks h (u + v) x
  rw [comp_add_one] at e
  simp only [add_mulVec, add_dotProduct, dotProduct_add, Comp_ks h u x, Comp_ks h v x] at e
  simp only [mulVec_add, add_dotProduct] at e
  rw [sd (Comp_sy h x) v u, dotProduct_comm v] at e
  linarith

lemma quad_exchange (h : Cur R) (u v x y : VV → ℝ) :
    (CPol R u v *ᵥ x) ⬝ᵥ y = (CPol R x y *ᵥ u) ⬝ᵥ v := by
  have e := quad_polar h u v (x+y)
  rw [comp_add_one] at e
  simp only [add_mulVec, add_dotProduct, dotProduct_add, quad_polar h u v x, quad_polar h u v y] at e
  simp only [mulVec_add, add_dotProduct, quad_polar h u v x, quad_polar h u v y] at e
  rw [sd (CPol_sy h u v) y x, dotProduct_comm y] at e
  linarith

lemma axis_swap_blocks (h : Cur R) (ha : Axes R) (v : VV → ℝ)
    (hwv : Lp 0 ⬝ᵥ v = 0) (hfv : minusR0 ⬝ᵥ v = 0) :
    (Comp R v).toBlocks₁₂ + ((Comp R v).toBlocks₁₂)ᵀ = anti8 (T R v) (S R v) := by
  let w := Lp 0
  let f := minusR0
  let Q := Comp R v
  have bt := comp_blocks h ha v hwv hfv
  have eq : Comp R (w + f) = 1 + flipProj := by
    rw [comp_add_one, ha.w, ha.f, ha.cross]
    linear_combination (norm := abel) pcb_add
  have eqn : (w + f) ⬝ᵥ (w + f) = 2 := by
    simp only [add_dotProduct, dotProduct_add, w, f, axes_norms.1, axes_norms.2, lr_dot, rl_dot]
    norm_num
  have d := (CPol_facts h (w + f) v (by simpa [w, f, add_dotProduct, hwv, hfv])).2
  rw [eq, eqn, CPol_add, bt.1, bt.2.1] at d
  have hQ : Q.toBlocks₂₁ = Q.toBlocks₁₂ᵀ := by
    ext i j
    exact congrFun (congrFun (Comp_sy h v) (.inl j)) (.inr i)
  have hsym :
      flipProj * Q + Q * flipProj +
         (offDiag (T R v) + offDiag (S R v)) * (offDiag (T R v) + offDiag (S R v)) =
        (v ⬝ᵥ v) • (1 + flipProj) := by
    change _ = _ at d
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, two_smul] at d ⊢
    linear_combination (norm := abel) d
  have c := congrArg toBlocks₁₁ hsym
  rw [show (1 : Matrix VV VV ℝ) = fromBlocks 1 0 0 1 from fromBlocks_one.symm,
      ← Q.fromBlocks_toBlocks] at c
  simp only [flipProj, offDiag, fromBlocks_multiply, fromBlocks_add, fromBlocks_smul,
    toBlocks_fromBlocks₁₁, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    zero_add, add_zero, hQ, bt.2.2.1, bt.2.2.2.1, ← neg_add, Matrix.neg_mul, Matrix.add_mul,
    Matrix.mul_add] at c
  have hsum := bt.2.2.2.2.2.2
  unfold anti8
  linear_combination (norm := module) c + hsum

lemma pure_polar_left (h : Cur R) (ha : Axes R) (u v : V8) (hu : u 0 = 0) (hv : v 0 = 0) :
    (CPol R (L u) (L v)).toBlocks₂₂ = -anti8 (FU R u) (FU R v) := by
  have ez (z : V8) (hz : z 0 = 0) :
      (Comp R (L z)).toBlocks₂₂ = -(FU R z * FU R z) :=
    (comp_blocks h ha (L z) (ax_left_dot _ hz) (rl_dot _ _)).2.2.2.2.2.1
  have e : L (u + v) = L u + L v := by ext (i | i) <;> simp [vleft]
  have ex := ez (u+v) (by simp [hu,hv])
  rw [e, comp_add_one, FU_add] at ex
  simp only [Matrix.toBlocks₂₂, Matrix.add_mul, Matrix.mul_add] at ex
  have ea := ez u hu
  have eb := ez v hv
  unfold anti8
  change (Comp R (L u)).toBlocks₂₂ + (CPol R (L u) (L v)).toBlocks₂₂ + (Comp R (L v)).toBlocks₂₂ = _ at ex
  rw [ea, eb] at ex
  linear_combination (norm := abel) ex

lemma pure_polar_right (h : Cur R) (ha : Axes R) (u v : V8) (hu : u 0 = 0) (hv : v 0 = 0) :
    (CPol R (Rt u) (Rt v)).toBlocks₁₁ = -anti8 (UF R u) (UF R v) := by
  have ez (z : V8) (hz : z 0 = 0) :
      (Comp R (Rt z)).toBlocks₁₁ = -(UF R z * UF R z) :=
    (comp_blocks h ha (Rt z) (lr_dot _ _) (ax_right_dot _ hz)).2.2.2.2.1
  have e : Rt (u + v) = Rt u + Rt v := by ext (i | i) <;> simp [vright]
  have ex := ez (u+v) (by simp [hu,hv])
  rw [e, comp_add_one, UF_add] at ex
  simp only [Matrix.toBlocks₁₁, Matrix.add_mul, Matrix.mul_add] at ex
  have ea := ez u hu
  have eb := ez v hv
  unfold anti8
  change (Comp R (Rt u)).toBlocks₁₁ + (CPol R (Rt u) (Rt v)).toBlocks₁₁ + (Comp R (Rt v)).toBlocks₁₁ = _ at ex
  rw [ea, eb] at ex
  linear_combination (norm := abel) ex

lemma mixed_shape (h : Cur R) (ha : Axes R) (u v : V8) (hu : u 0 = 0) (hv : v 0 = 0) :
    (CPol R (L u) (Rt v)).toBlocks₁₁ = -anti8 (UU R u) (UF R v) ∧
    (CPol R (L u) (Rt v)).toBlocks₂₂ = -anti8 (FU R u) (FF R v) ∧
    (CPol R (L u) (Rt v)).toBlocks₁₂ + ((CPol R (L u) (Rt v)).toBlocks₁₂)ᵀ =
      anti8 (UU R u) (FF R v) + anti8 (UF R v) (FU R u) := by
  have hwv : Lp 0 ⬝ᵥ (L u + Rt v) = 0 := by rw [dotProduct_add, ax_left_dot _ hu, lr_dot, add_zero]
  have hfv : minusR0 ⬝ᵥ (L u + Rt v) = 0 := by rw [dotProduct_add, rl_dot, ax_right_dot _ hv, zero_add]
  have a := comp_blocks h ha (L u) (ax_left_dot _ hu) (rl_dot _ _)
  have b := comp_blocks h ha (Rt v) (lr_dot _ _) (ax_right_dot _ hv)
  have c := comp_blocks h ha (L u + Rt v) hwv hfv
  have t : T R (L u + Rt v) = UU R u + UF R v := congrArg toBlocks₂₁ (CPol_add_right _ _ _)
  have s : S R (L u + Rt v) = FU R u + FF R v := congrArg toBlocks₂₁ (CPol_add_right _ _ _)
  have c11 := c.2.2.2.2.1
  have c22 := c.2.2.2.2.2.1
  have e := axis_swap_blocks h ha (L u + Rt v) hwv hfv
  have ea := axis_swap_blocks h ha (L u) (ax_left_dot _ hu) (rl_dot _ _)
  have eb := axis_swap_blocks h ha (Rt v) (lr_dot _ _) (ax_right_dot _ hv)
  rw [t, comp_add_one] at c11
  rw [s, comp_add_one] at c22
  rw [t, s, comp_add_one] at e
  simp only [toBlocks₁₁, toBlocks₂₂, Matrix.add_mul, Matrix.mul_add] at c11 c22
  change (Comp R (L u)).toBlocks₁₁ + (CPol R (L u) (Rt v)).toBlocks₁₁ +
    (Comp R (Rt v)).toBlocks₁₁ = _ at c11
  change (Comp R (L u)).toBlocks₂₂ + (CPol R (L u) (Rt v)).toBlocks₂₂ +
    (Comp R (Rt v)).toBlocks₂₂ = _ at c22
  rw [a.2.2.2.2.1, b.2.2.2.2.1] at c11
  rw [a.2.2.2.2.2.1, b.2.2.2.2.2.1] at c22
  change ((Comp R (L u)).toBlocks₁₂ + (CPol R (L u) (Rt v)).toBlocks₁₂ + (Comp R (Rt v)).toBlocks₁₂) +
    ((Comp R (L u)).toBlocks₁₂ + (CPol R (L u) (Rt v)).toBlocks₁₂ + (Comp R (Rt v)).toBlocks₁₂)ᵀ = _ at e
  simp only [transpose_add, anti8, Matrix.add_mul, Matrix.mul_add] at e
  unfold anti8 at ea eb ⊢
  exact ⟨by linear_combination (norm := abel) c11, by linear_combination (norm := abel) c22,
    by linear_combination (norm := abel) e - ea - eb⟩

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix

abbrev tail8 (i : Fin 6) : Fin 8 := Fin.natAdd 2 i
abbrev unitE (i : Fin 6) : V8 := E8 (tail8 i)
def InE (u : V8) : Prop := u 0 = 0 ∧ u 1 = 0

lemma unitE_in (i : Fin 6) : InE (unitE i) := by
  have h0 : (0 : Fin 8) ≠ tail8 i := by intro e; have := congrArg Fin.val e; simp at this; omega
  have h1 : (1 : Fin 8) ≠ tail8 i := by
    intro e
    have hh := congrArg Fin.val e
    simp at hh; omega
  exact ⟨by simp [Pi.single_apply, h0], by simp [Pi.single_apply, h1]⟩

lemma basis_dot_right (u : V8) (i : Fin 8) : u ⬝ᵥ E8 i = u i := by
  rw [dotProduct_comm, single_dotProduct, one_mul]

lemma E_test {a b : V8} (ha : InE a) (hb : InE b)
    (h : ∀ u, InE u → a ⬝ᵥ u = b ⬝ᵥ u) : a = b := by
  ext i
  refine Fin.addCases (m := 2) (n := 6) (motive := fun i : Fin 8 => a i = b i) ?_ ?_ i
  · intro k
    fin_cases k
    · exact ha.1.trans hb.1.symm
    · exact ha.2.trans hb.2.symm
  · intro k
    simpa only [basis_dot_right] using h (unitE k) (unitE_in k)

lemma J_inE {J : M8} (hs : Jᵀ = -J) (h0 : J *ᵥ e0 = -e1) (h1 : J *ᵥ e1 = e0)
    {u : V8} (hu : InE u) : InE (J *ᵥ u) := by
  constructor
  · have e := J_move hs u e0
    simpa only [basis_dot_right, h0, dotProduct_neg, neg_neg, hu.2] using e
  · have e := J_move hs u e1
    simpa only [basis_dot_right, h1, hu.1, neg_zero] using e

lemma alternating_first (F : V8 → M8) (d : ℝ)
    (ha : ∀ u v, F (u+v) = F u + F v)
    (hf : ∀ u : V8, u 0 = 0 → F u *ᵥ u = (d * (u ⬝ᵥ u)) • e0)
    (u v : V8) (hu : u 0 = 0) (hv : v 0 = 0) :
    F u *ᵥ v + F v *ᵥ u = (2 * d * (u ⬝ᵥ v)) • e0 := by
  have e := hf (u+v) (by simp [hu,hv])
  simp only [ha, add_mulVec, mulVec_add, hf u hu, hf v hv, add_dotProduct, dotProduct_add,
    dotProduct_comm v u, mul_add, add_smul] at e
  linear_combination (norm := module) e

lemma polar_transfer {B J : M8} (hJ : Jᵀ = -J) (ha : anti8 B J = 0) (z u : V8) :
    (B *ᵥ z) ⬝ᵥ (J *ᵥ u) = (B *ᵥ (J *ᵥ z)) ⬝ᵥ u := by
  have e := congrArg (fun M => M *ᵥ z) ha
  simp only [anti8, add_mulVec, ← mulVec_mulVec, zero_mulVec] at e
  rw [eq_neg_of_add_eq_zero_left e, neg_dotProduct, J_move hJ, neg_neg]

lemma unitE_standard {J : M8} (hJ : StandardJ J) (i : Fin 6) :
    J *ᵥ unitE i = sign6 i • unitE (mate6 i) := by
  fin_cases i <;> exact hJ _

def volEntry (F : V8 → M8) (i j k : Fin 6) : ℝ :=
  (F (unitE i) *ᵥ unitE j) ⬝ᵥ unitE k

lemma polars_volume (F : V8 → M8) (d : ℝ) {J : M8}
    (hJ : StandardJ J) (hs : Jᵀ = -J)
    (hF : ∀ u v, F (u+v) = F u + F v)
    (hsk : ∀ u : V8, u 0 = 0 → (F u)ᵀ = -F u)
    (hD : ∀ u : V8, u 0 = 0 → F u *ᵥ u = (d * (u ⬝ᵥ u)) • e0)
    (hA : ∀ u, InE u → anti8 (F u) J = 0) :
    ∀ i j k, volEntry F i j k = vol6 (volEntry F 0 2 4) (volEntry F 1 2 4) i j k := by
  apply vol6_shape
  · intro i j k
    have e := alternating_first F d hF hD (unitE i) (unitE j) (unitE_in i).1 (unitE_in j).1
    have z := congrArg (fun x => x ⬝ᵥ unitE k) e
    simp only [add_dotProduct, smul_dotProduct, e0_dot, (unitE_in k).1, smul_zero] at z
    exact eq_neg_of_add_eq_zero_left z
  · intro i j k
    exact J_move (hsk _ (unitE_in i).1) _ _
      |>.trans (congrArg Neg.neg (dotProduct_comm _ _))
  · intro i j k
    have e := polar_transfer hs (hA _ (unitE_in i)) (unitE j) (unitE k)
    rw [unitE_standard hJ j, unitE_standard hJ k, dotProduct_smul,
      mulVec_smul, smul_dotProduct] at e
    exact e.symm

lemma UU_alt {R : RR} (h : Cur R) (ha : Axes R) (u v : V8) (hu : u 0 = 0) (hv : v 0 = 0) :
    UU R u *ᵥ v = -(UU R v *ᵥ u) := by
  have e := alternating_first (UU R) 0 UU_add
    (fun y hy => by simpa using (polar_turn h ha y hy).1) u v hu hv
  exact eq_neg_of_add_eq_zero_left (by simpa only [mul_zero, zero_mul, zero_smul] using e)

lemma FF_alt {R : RR} (h : Cur R) (ha : Axes R) (u v : V8) (hu : u 0 = 0) (hv : v 0 = 0) :
    FF R u *ᵥ v = -(FF R v *ᵥ u) := by
  have e := alternating_first (FF R) 0 FF_add
    (fun y hy => by simpa using (polar_turn h ha y hy).2.2.2) u v hu hv
  exact eq_neg_of_add_eq_zero_left (by simpa only [mul_zero, zero_mul, zero_smul] using e)

lemma mixed_orthogonality {R : RR} (h : Cur R) (ha : Axes R)
    (u v : V8) (hu : u 0 = 0) (hv : v 0 = 0) (z : V8) :
    (UU R u *ᵥ z) ⬝ᵥ (UF R v *ᵥ z) + (FU R u *ᵥ z) ⬝ᵥ (FF R v *ᵥ z) = 0 := by
  have calc8 {A B : M8} (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
      (anti8 A B *ᵥ z) ⬝ᵥ z = -2 * ((A *ᵥ z) ⬝ᵥ (B *ᵥ z)) := by
    simp only [anti8, add_mulVec, ← mulVec_mulVec, add_dotProduct]
    rw [J_move hA (B *ᵥ z) z, J_move hB (A *ᵥ z) z, dotProduct_comm (B *ᵥ z)]
    ring
  have a := comp_blocks h ha (L u) (ax_left_dot _ hu) (rl_dot _ _)
  have b := comp_blocks h ha (Rt v) (lr_dot _ _) (ax_right_dot _ hv)
  have e := congrArg (fun M => (M *ᵥ z) ⬝ᵥ z) (norm_mixed h ha u v hu hv)
  simp only [add_mulVec, add_dotProduct, zero_mulVec, zero_dotProduct,
    calc8 a.2.2.1 b.2.2.1, calc8 a.2.2.2.1 b.2.2.2.1] at e
  linarith

lemma cross_relation {R : RR} (h : Cur R) (ha : Axes R)
    (u v : V8) (hu : InE u) (hv : InE v) (z : V8) :
    (UU R u *ᵥ z) ⬝ᵥ (JJ R *ᵥ v) + (II R *ᵥ u) ⬝ᵥ (FF R v *ᵥ z) = 0 := by
  have e := mixed_orthogonality h ha u v hu.1 hv.1 (z + e1)
  obtain ⟨a,_,b,_⟩ := axis_relation h ha u hu.1 hu.2
  obtain ⟨_,c,_,d⟩ := axis_relation h ha v hv.1 hv.2
  simp only [mulVec_add, a,b,c,d, add_zero, dotProduct_add, add_dotProduct,
    dotProduct_neg, neg_dotProduct] at e
  linarith [mixed_orthogonality h ha u v hu.1 hv.1 z]

lemma AA_inE {R : RR} (h : Cur R) (ha : Axes R) {u z : V8} (hu : InE u) :
    InE (UU R u *ᵥ z) := by
  have eq := polar_e0 h ha u hu.1
  have eq' := axis_relation h ha u hu.1 hu.2
  have sk := (comp_blocks h ha (L u) (ax_left_dot _ hu.1) (rl_dot _ _)).2.2.1
  exact ⟨by simpa only [basis_dot_right, eq.1, dotProduct_zero, neg_zero] using J_move sk z e0,
    by simpa only [basis_dot_right, eq'.1, dotProduct_zero, neg_zero] using J_move sk z e1⟩

lemma DD_inE {R : RR} (h : Cur R) (ha : Axes R) {u z : V8} (hu : InE u) :
    InE (FF R u *ᵥ z) := by
  have eq := polar_e0 h ha u hu.1
  have eq' := axis_relation h ha u hu.1 hu.2
  have sk := (comp_blocks h ha (Rt u) (lr_dot _ _) (ax_right_dot _ hu.1)).2.2.2.1
  exact ⟨by simpa only [basis_dot_right, eq.2.2.2, dotProduct_zero, neg_zero] using J_move sk z e0,
    by simpa only [basis_dot_right, eq'.2.2.2, dotProduct_zero, neg_zero] using J_move sk z e1⟩

lemma ID_eq_JA {R : RR} (h : Cur R) (ha : Axes R) {v z : V8} (hv : InE v) (hz : InE z) :
    II R *ᵥ (FF R v *ᵥ z) = JJ R *ᵥ (UU R v *ᵥ z) := by
  obtain ⟨j,i,_,_,j0,i0,j1,i1⟩ := axis_structures h ha
  apply E_test (J_inE i i0 i1 (DD_inE h ha hv)) (J_inE j j0 j1 (AA_inE h ha hv))
  intro u hu
  have zJ := J_inE j j0 j1 hz
  have cr := cross_relation h ha u v hu hv z
  have e (a b : V8) (ea : InE a) :
      (UU R a *ᵥ z) ⬝ᵥ (JJ R *ᵥ b) = -((UU R (JJ R *ᵥ z) *ᵥ a) ⬝ᵥ b) := by
    rw [polar_transfer j (axis_anticommutes h ha a ea.1 ea.2).1,
      UU_alt h ha a _ ea.1 zJ.1, neg_dotProduct]
  have n := e u v hu
  have m := e v u hv
  have skewZ := (comp_blocks h ha (L (JJ R *ᵥ z)) (ax_left_dot _ zJ.1) (rl_dot _ _)).2.2.1
  have w := J_move skewZ u v
  rw [dotProduct_comm u] at w
  rw [J_move i, J_move j, dotProduct_comm (FF R v *ᵥ z)]
  linarith

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix
open scoped BigOperators

variable {R : RR}

lemma UU_smul (t : ℝ) (u : V8) : UU R (t • u) = t • UU R u := by
  have e : L (t • u) = t • L u := by ext (i | i) <;> simp [vleft]
  have hh := congrArg toBlocks₂₁ (CPol_smul_right (R := R) (Lp 0) (L u) t)
  change T R (t • L u) = t • T R (L u) at hh
  exact (congrArg (T R) e).trans hh

def Alinear (R : RR) : V8 →ₗ[ℝ] M8 where
  toFun := UU R
  map_add' := UU_add
  map_smul' := UU_smul

lemma UU_volume (h : Cur R) (ha : Axes R) (j : StandardJ (JJ R)) :
    ∀ i k l, volEntry (UU R) i k l =
      vol6 (volEntry (UU R) 0 2 4) (volEntry (UU R) 1 2 4) i k l := by
  apply polars_volume (UU R) 0 j (axis_structures h ha).1 UU_add
  · exact fun u hu => (comp_blocks h ha (L u) (ax_left_dot _ hu) (rl_dot _ _)).2.2.1
  · intro u hu
    simpa using (polar_turn h ha u hu).1
  · exact fun u hu => (axis_anticommutes h ha u hu.1 hu.2).1

lemma zero_volume (h : Cur R) (ha : Axes R) (j : StandardJ (JJ R))
    (a0 : volEntry (UU R) 0 2 4 = 0) (a1 : volEntry (UU R) 1 2 4 = 0) :
    HasFive R := by
  apply five_of_zero_polar h ha
  intro u hu
  have Z (i : Fin 6) : UU R (unitE i) = 0 := by
    ext k l
    change (UU R (unitE i)) k l = 0
    refine Fin.addCases (m := 2) (n := 6) (motive := fun l : Fin 8 =>
      (UU R (unitE i)) k l = 0) ?_ ?_ l
    · intro a
      fin_cases a
      · have a0 := congrFun (polar_e0 h ha (unitE i) (unitE_in i).1).1 k
        change UU R (unitE i) k 0 = 0
        simpa only [e0, mulVec_single_one, Matrix.col, transpose_apply, Pi.zero_apply] using a0
      · have a1 := congrFun (axis_relation h ha (unitE i) (unitE_in i).1 (unitE_in i).2).1 k
        change UU R (unitE i) k 1 = 0
        simpa only [e1, mulVec_single_one, Matrix.col, transpose_apply, Pi.zero_apply] using a1
    · intro z
      have eq : UU R (unitE i) *ᵥ unitE z = 0 := by
        apply E_test (AA_inE h ha (unitE_in i)) (by simp [InE])
        intro y hy
        have all (k : Fin 6) : (UU R (unitE i) *ᵥ unitE z) ⬝ᵥ unitE k = 0 := by
          change volEntry (UU R) i z k = 0
          rw [UU_volume h ha j, a0, a1]
          simp [vol6]
        have ez : UU R (unitE i) *ᵥ unitE z = 0 := by
          ext k
          refine Fin.addCases (m := 2) (n := 6) (motive := fun k : Fin 8 =>
            (UU R (unitE i) *ᵥ unitE z) k = 0) ?_ ?_ k
          · intro b
            fin_cases b
            · exact (AA_inE h ha (unitE_in i)).1
            · exact (AA_inE h ha (unitE_in i)).2
          · intro b
            simpa only [basis_dot_right] using all b
        rw [ez, zero_dotProduct]
      simpa only [mulVec_single_one, Matrix.col, transpose_apply, Pi.zero_apply] using congrFun eq k
  have our : ∑ i : Fin 8, u i • E8 i = u := by
    ext l
    simp [Pi.single_apply, eq_comm, mul_ite]
  change Alinear R u = 0
  rw [← our, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  refine Fin.addCases (m := 2) (n := 6) (motive := fun i : Fin 8 => u i • Alinear R (E8 i) = 0) ?_ ?_ i
  · intro k
    fin_cases k
    · exact show u 0 • Alinear R e0 = 0 by rw [hu, zero_smul]
    · change u 1 • UU R e1 = _
      rw [AU_e1 h ha, smul_zero]
  · intro k
    change u (tail8 k) • UU R (unitE k) = 0
    rw [Z, smul_zero]

lemma transport_A (Q : M8) (hQ : Qᵀ * Q = 1) (he0 : Q *ᵥ e0 = e0) (u : V8) :
    UU (transport_Fr R (fromBlocks Q 0 0 Q)) u = Qᵀ * UU R (Q *ᵥ u) * Q := by
  let M : Matrix VV VV ℝ := fromBlocks Q 0 0 Q
  have hM : Mᵀ * M = 1 := (diag_pair_orth Q hQ (_root_.mul_eq_one_comm.mp hQ)).1
  change (CPol (transport_Fr R M) (L e0) (L u)).toBlocks₂₁ = _
  rw [transport_polar M hM]
  change ((fromBlocks Q 0 0 Q)ᵀ * CPol R (fromBlocks Q 0 0 Q *ᵥ L e0)
    (fromBlocks Q 0 0 Q *ᵥ L u) * fromBlocks Q 0 0 Q).toBlocks₂₁ = _
  rw [left_block_action, left_block_action, he0]
  exact diag_lower _ _

lemma transport_trilinear (Q : M8) (hQ : Qᵀ * Q = 1) (he0 : Q *ᵥ e0 = e0) (u v w : V8) :
    (UU (transport_Fr R (fromBlocks Q 0 0 Q)) u *ᵥ v) ⬝ᵥ w =
      (UU R (Q *ᵥ u) *ᵥ (Q *ᵥ v)) ⬝ᵥ (Q *ᵥ w) := by
  rw [transport_A Q hQ he0, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]

def phaseVec (s t : ℝ) : Fin 8 → V8 :=
  ![e0,e1,s • E8 2 + t • E8 3,(-t) • E8 2 + s • E8 3,E8 4,E8 5,E8 6,E8 7]

set_option maxHeartbeats 2000000 in
lemma phaseVec_orth (s t : ℝ) (h : s ^ 2 + t ^ 2 = 1) (i j : Fin 8) :
    phaseVec s t i ⬝ᵥ phaseVec s t j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseVec, Matrix.cons_val_succ', add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, basis_dot_right, e0, e1, Pi.single_apply] <;>
    (try norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def]) <;>
    nlinarith only [h]

lemma phase_commutes {J : M8} (j : StandardJ J) (s t : ℝ) (i : Fin 8) :
    J *ᵥ phaseVec s t i = sgn8 i • phaseVec s t (mate8 i) := by
  fin_cases i
  · exact j 0
  · exact j 1
  · change J *ᵥ (s • E8 2 + t • E8 3) = (1 : ℝ) • ((-t) • E8 2 + s • E8 3)
    rw [mulVec_add, mulVec_smul, mulVec_smul, j 2, j 3]
    change s • ((1 : ℝ) • E8 3) + t • ((-1 : ℝ) • E8 2) = _
    module
  · change J *ᵥ ((-t) • E8 2 + s • E8 3) = (-1 : ℝ) • (s • E8 2 + t • E8 3)
    rw [mulVec_add, mulVec_smul, mulVec_smul, j 2, j 3]
    change (-t) • ((1 : ℝ) • E8 3) + s • ((-1 : ℝ) • E8 2) = _
    module
  · exact j 4
  · exact j 5
  · exact j 6
  · exact j 7

lemma phase_basis (h : Cur R) (ha : Axes R) (j : StandardJ (JJ R))
    (hn : volEntry (UU R) 0 2 4 ≠ 0 ∨ volEntry (UU R) 1 2 4 ≠ 0) :
    ∃ Q : M8, Qᵀ * Q = 1 ∧ Q *ᵥ e0 = e0 ∧ Q *ᵥ e1 = e1 ∧
      let R' := transport_Fr R (fromBlocks Q 0 0 Q)
      StandardJ (JJ R') ∧ 0 < volEntry (UU R') 0 2 4 ∧ volEntry (UU R') 1 2 4 = 0 := by
  let a := volEntry (UU R) 0 2 4
  let d := volEntry (UU R) 1 2 4
  let q := Real.sqrt (a ^ 2 + d ^ 2)
  have hq : 0 < q := by
    apply Real.sqrt_pos.2
    rcases hn with hn | hn
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)
  have qq : q ^ 2 = a ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  let s := a / q
  let t := d / q
  have st : s ^ 2 + t ^ 2 = 1 := by
    dsimp only [s,t]
    field_simp
    nlinarith only [qq]
  obtain ⟨Q,hQ,Qv⟩ := ortho_matrix (phaseVec s t) (phaseVec_orth s t st)
  have Q0 : Q *ᵥ e0 = e0 := Qv 0
  have Q1 : Q *ᵥ e1 = e1 := Qv 1
  refine ⟨Q,hQ,Q0,Q1,?_⟩
  let R' := transport_Fr R (fromBlocks Q 0 0 Q)
  have j' : StandardJ (JJ R') := by
    intro i
    rw [diag_JJ Q hQ Q0 Q1, ← mulVec_mulVec, Qv, ← mulVec_mulVec, phase_commutes j,
      ← Qv, mulVec_smul, mulVec_mulVec, hQ, one_mulVec]
  have V (i : Fin 6) : volEntry (UU R') i 2 4 =
      (UU R (phaseVec s t (tail8 i)) *ᵥ E8 4) ⬝ᵥ E8 6 := by
    unfold volEntry
    rw [transport_trilinear Q hQ Q0, Qv, Qv, Qv]
    rfl
  refine ⟨j', ?_, ?_⟩
  · rw [V]
    change 0 < (UU R (s • E8 2 + t • E8 3) *ᵥ E8 4) ⬝ᵥ E8 6
    simp only [UU_add, UU_smul, add_mulVec, smul_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul]
    change 0 < s * a + t * d
    have eq : s * a + t * d = q := by
      dsimp only [s,t]
      field_simp
      nlinarith only [qq]
    exact eq ▸ hq
  · rw [V]
    change (UU R ((-t) • E8 2 + s • E8 3) *ᵥ E8 4) ⬝ᵥ E8 6 = 0
    simp only [UU_add, UU_smul, add_mulVec, smul_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul]
    change -t * a + s * d = 0
    dsimp only [s,t]
    ring

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix

def cut6 (i : Fin 8) : Fin 6 := ⟨i.val - 2, by omega⟩

lemma cut6_tail8 (i : Fin 6) : cut6 (tail8 i) = i := by
  apply Fin.ext
  simp [cut6]

lemma tail8_ge2 (i : Fin 6) : 2 ≤ (tail8 i).val := by simp

def modelForm (d e a b : ℝ) (i : Fin 6) : M8 := Matrix.of fun r c =>
  if c = 0 then -(d * unitE i r)
  else if r = 0 then d * unitE i c
  else if c = 1 then -(e * sign6 i * unitE (mate6 i) r)
  else if r = 1 then e * sign6 i * unitE (mate6 i) c
  else vol6 a b i (cut6 c) (cut6 r)

lemma model_entry {F : V8 → M8} {d e a b : ℝ} (i : Fin 6)
    (hs : (F (unitE i))ᵀ = -F (unitE i))
    (h0 : F (unitE i) *ᵥ e0 = (-d) • unitE i)
    (h1 : F (unitE i) *ᵥ e1 = (-(e * sign6 i)) • unitE (mate6 i))
    (hV : ∀ j k, volEntry F i j k = vol6 a b i j k) :
    F (unitE i) = modelForm d e a b i := by
  have C0 (r : Fin 8) : F (unitE i) r 0 = -(d * unitE i r) := by
    simpa only [e0, mulVec_single_one, Matrix.col, transpose_apply, Pi.smul_apply, smul_eq_mul,
      neg_mul] using congrFun h0 r
  have C1 (r : Fin 8) : F (unitE i) r 1 = -(e * sign6 i * unitE (mate6 i) r) := by
    simpa only [e1, mulVec_single_one, Matrix.col, transpose_apply, Pi.smul_apply, smul_eq_mul,
      neg_mul] using congrFun h1 r
  have ent (j k : Fin 6) : F (unitE i) (tail8 k) (tail8 j) = vol6 a b i j k := by
    simpa only [volEntry, basis_dot_right, mulVec_single_one, Matrix.col, transpose_apply] using hV j k
  have sk (r c : Fin 8) : F (unitE i) r c = -F (unitE i) c r :=
    congrFun (congrFun hs c) r
  ext r c
  refine Fin.addCases (m := 2) (n := 6) (motive := fun c : Fin 8 =>
    F (unitE i) r c = modelForm d e a b i r c) ?_ ?_ c
  · intro j
    fin_cases j
    · change F (unitE i) r 0 = modelForm d e a b i r 0
      simpa only [modelForm, Matrix.of_apply, if_true] using C0 r
    · change F (unitE i) r 1 = modelForm d e a b i r 1
      by_cases e0 : r = 0
      · subst r
        rw [C1]
        simp [modelForm, (unitE_in i).2, (unitE_in (mate6 i)).1]
      · simpa only [modelForm, Matrix.of_apply, show (1 : Fin 8) ≠ 0 by decide, if_false,
          if_neg e0, if_true] using C1 r
  · intro j
    refine Fin.addCases (m := 2) (n := 6) (motive := fun r : Fin 8 =>
      F (unitE i) r (tail8 j) = modelForm d e a b i r (tail8 j)) ?_ ?_ r
    · intro k
      fin_cases k
      · change F (unitE i) 0 (tail8 j) = modelForm d e a b i 0 (tail8 j)
        rw [sk, C0, neg_neg]
        simp [modelForm, Ne.symm (show (0 : Fin 8) ≠ tail8 j by
          intro e; have := congrArg Fin.val e; simp at this <;> omega)]
      · change F (unitE i) 1 (tail8 j) = modelForm d e a b i 1 (tail8 j)
        rw [sk, C1, neg_neg]
        have z₀ : tail8 j ≠ 0 := by intro e; have := congrArg Fin.val e; simp at this <;> omega
        have z₁ : tail8 j ≠ 1 := by intro e; have := congrArg Fin.val e; simp at this <;> omega
        simp [modelForm, z₀, z₁]
    · intro k
      have zz (l : Fin 6) (m : Fin 2) : tail8 l ≠ Fin.castAdd 6 m := by
        intro e
        have en := congrArg Fin.val e
        simp at en
        omega
      change F (unitE i) (tail8 k) (tail8 j) = modelForm d e a b i (tail8 k) (tail8 j)
      have z₀ (l : Fin 6) : tail8 l ≠ 0 := zz l 0
      have z₁ (l : Fin 6) : tail8 l ≠ 1 := zz l 1
      simpa only [modelForm, Matrix.of_apply, if_neg (z₀ j), if_neg (z₀ k),
        if_neg (z₁ j), if_neg (z₁ k), cut6_tail8] using ent j k

variable {R : RR}

lemma AA_model (h : Cur R) (ha : Axes R) (j : StandardJ (JJ R))
    {a : ℝ} (ea : volEntry (UU R) 0 2 4 = a) (ep : volEntry (UU R) 1 2 4 = 0) (i : Fin 6) :
    UU R (unitE i) = modelForm 0 0 a 0 i := by
  have hi := unitE_in i
  apply model_entry i (comp_blocks h ha (L (unitE i)) (ax_left_dot _ hi.1) (rl_dot _ _)).2.2.1
  · simpa using (polar_e0 h ha (unitE i) hi.1).1
  · simpa using (axis_relation h ha (unitE i) hi.1 hi.2).1
  · intro j' k
    rw [UU_volume h ha j, ea, ep]

lemma BB_model (h : Cur R) (ha : Axes R) (j : StandardJ (JJ R)) (i : Fin 6) :
    UF R (unitE i) = modelForm 1 1 (volEntry (UF R) 0 2 4) (volEntry (UF R) 1 2 4) i := by
  have hi := unitE_in i
  apply model_entry i (comp_blocks h ha (Rt (unitE i)) (lr_dot _ _) (ax_right_dot _ hi.1)).2.2.1
  · simpa using (polar_e0 h ha (unitE i) hi.1).2.1
  · rw [(axis_relation h ha (unitE i) hi.1 hi.2).2.1, unitE_standard j i]
    simp
  · apply polars_volume (UF R) 1 j (axis_structures h ha).1 UF_add
    · exact fun u hu => (comp_blocks h ha (Rt u) (lr_dot _ _) (ax_right_dot _ hu)).2.2.1
    · intro u hu
      simpa using (polar_turn h ha u hu).2.1
    · exact fun u hu => (axis_anticommutes h ha u hu.1 hu.2).2.1

lemma I_mem_kernel (h : Cur R) (ha : Axes R) {u : V8} (hu : InE u) :
    UU R u *ᵥ (II R *ᵥ u) = 0 := by
  obtain ⟨j,i,jj,ii,j0,i0,j1,i1⟩ := axis_structures h ha
  apply E_test (AA_inE h ha hu) (by simp [InE])
  intro z hz
  have hzJ := J_inE j j0 j1 hz
  have e := congrArg (fun v => v ⬝ᵥ (II R *ᵥ u)) (ID_eq_JA h ha hu hzJ)
  rw [J_ortho i ii] at e
  have dd := (comp_blocks h ha (Rt u) (lr_dot _ _) (ax_right_dot _ hu.1)).2.2.2.1
  rw [J_move dd _ u, (polar_turn h ha u hu.1).2.2.2, dotProduct_zero, neg_zero] at e
  have anti := congrArg (fun M => M *ᵥ z) (axis_anticommutes h ha u hu.1 hu.2).1
  simp only [anti8, add_mulVec, ← mulVec_mulVec, zero_mulVec] at anti
  rw [eq_neg_of_add_eq_zero_left anti, mulVec_neg, J_vec_sq jj, neg_neg] at e
  rw [zero_dotProduct, J_move (comp_blocks h ha (L u) (ax_left_dot _ hu.1) (rl_dot _ _)).2.2.1,
    dotProduct_comm (II R *ᵥ u), ← e, neg_zero]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix

set_option maxHeartbeats 1500000 in
lemma kernel_even {a : ℝ} (ha : a ≠ 0) (i : Fin 3) (z : V8)
    (hz : InE z)
    (hi : z (tail8 ⟨2 * i.val, by omega⟩) = 0)
    (hk : modelForm 0 0 a 0 ⟨2 * i.val, by omega⟩ *ᵥ z = 0) :
    z = z (tail8 ⟨2 * i.val + 1, by omega⟩) • unitE ⟨2 * i.val + 1, by omega⟩ := by
  fin_cases i
  · ext k
    fin_cases k
    · norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact hz.1
    · norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact hz.2
    · norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact hi
    · norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
    · have e := congrFun hk (6 : Fin 8)
      change (modelForm 0 0 a 0 (0 : Fin 6) *ᵥ z) 6 = 0 at e
      norm_num [modelForm, vol6, volCoeff6, cut6, mulVec, dotProduct, Fin.sum_univ_eight] at e
      norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at e
      norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact e.resolve_left ha
    · have e := congrFun hk (7 : Fin 8)
      change (modelForm 0 0 a 0 (0 : Fin 6) *ᵥ z) 7 = 0 at e
      norm_num [modelForm, vol6, volCoeff6, cut6, mulVec, dotProduct, Fin.sum_univ_eight] at e
      norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at e
      norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact e.resolve_left ha
    · have e := congrFun hk (4 : Fin 8)
      change (modelForm 0 0 a 0 (0 : Fin 6) *ᵥ z) 4 = 0 at e
      norm_num [modelForm, vol6, volCoeff6, cut6, mulVec, dotProduct, Fin.sum_univ_eight] at e
      norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at e
      norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact e.resolve_left ha
    · have e := congrFun hk (5 : Fin 8)
      change (modelForm 0 0 a 0 (0 : Fin 6) *ᵥ z) 5 = 0 at e
      norm_num [modelForm, vol6, volCoeff6, cut6, mulVec, dotProduct, Fin.sum_univ_eight] at e
      norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at e
      norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact e.resolve_left ha
  · ext k
    fin_cases k
    · norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact hz.1
    · norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact hz.2
    · have e := congrFun hk (6 : Fin 8)
      change (modelForm 0 0 a 0 (2 : Fin 6) *ᵥ z) 6 = 0 at e
      norm_num [modelForm, vol6, volCoeff6, cut6, mulVec, dotProduct, Fin.sum_univ_eight] at e
      norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at e
      norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact e.resolve_left ha
    · have e := congrFun hk (7 : Fin 8)
      change (modelForm 0 0 a 0 (2 : Fin 6) *ᵥ z) 7 = 0 at e
      norm_num [modelForm, vol6, volCoeff6, cut6, mulVec, dotProduct, Fin.sum_univ_eight] at e
      norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at e
      norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact e.resolve_left ha
    · norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact hi
    · norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
    · have e := congrFun hk (2 : Fin 8)
      change (modelForm 0 0 a 0 (2 : Fin 6) *ᵥ z) 2 = 0 at e
      norm_num [modelForm, vol6, volCoeff6, cut6, mulVec, dotProduct, Fin.sum_univ_eight] at e
      norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at e
      norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact e.resolve_left ha
    · have e := congrFun hk (3 : Fin 8)
      change (modelForm 0 0 a 0 (2 : Fin 6) *ᵥ z) 3 = 0 at e
      norm_num [modelForm, vol6, volCoeff6, cut6, mulVec, dotProduct, Fin.sum_univ_eight] at e
      norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at e
      norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact e.resolve_left ha
  · ext k
    fin_cases k
    · norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact hz.1
    · norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact hz.2
    · have e := congrFun hk (4 : Fin 8)
      change (modelForm 0 0 a 0 (4 : Fin 6) *ᵥ z) 4 = 0 at e
      norm_num [modelForm, vol6, volCoeff6, cut6, mulVec, dotProduct, Fin.sum_univ_eight] at e
      norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at e
      norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact e.resolve_left ha
    · have e := congrFun hk (5 : Fin 8)
      change (modelForm 0 0 a 0 (4 : Fin 6) *ᵥ z) 5 = 0 at e
      norm_num [modelForm, vol6, volCoeff6, cut6, mulVec, dotProduct, Fin.sum_univ_eight] at e
      norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at e
      norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact e.resolve_left ha
    · have e := congrFun hk (2 : Fin 8)
      change (modelForm 0 0 a 0 (4 : Fin 6) *ᵥ z) 2 = 0 at e
      norm_num [modelForm, vol6, volCoeff6, cut6, mulVec, dotProduct, Fin.sum_univ_eight] at e
      norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at e
      norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact e.resolve_left ha
    · have e := congrFun hk (3 : Fin 8)
      change (modelForm 0 0 a 0 (4 : Fin 6) *ᵥ z) 3 = 0 at e
      norm_num [modelForm, vol6, volCoeff6, cut6, mulVec, dotProduct, Fin.sum_univ_eight] at e
      norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at e
      norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact e.resolve_left ha
    · norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]
      exact hi
    · norm_num [Pi.smul_apply, Pi.single_apply, smul_eq_mul, tail8, Fin.natAdd]

lemma form_on_pair (a : ℝ) :
    modelForm 0 0 a 0 0 *ᵥ unitE 2 = a • unitE 4 ∧
    modelForm 0 0 a 0 2 *ᵥ unitE 4 = a • unitE 0 ∧
    modelForm 0 0 a 0 4 *ᵥ unitE 0 = a • unitE 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;>
    norm_num [modelForm, vol6, volCoeff6, cut6, Matrix.col, Pi.single_apply, Pi.smul_apply,
      smul_eq_mul] <;> norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def]

variable {R : RR}

lemma D_matrix_vec (h : Cur R) (ha : Axes R) {v z : V8} (hv : InE v) (hz : InE z) :
    FF R v *ᵥ z = -(II R *ᵥ (JJ R *ᵥ (UU R v *ᵥ z))) := by
  rw [← ID_eq_JA h ha hv hz, J_vec_sq (axis_structures h ha).2.2.2.1, neg_neg]

lemma sign_pairs (h : Cur R) (ha : Axes R) (j : StandardJ (JJ R))
    {a : ℝ} (ea : volEntry (UU R) 0 2 4 = a) (ep : volEntry (UU R) 1 2 4 = 0)
    (ap : 0 < a) :
    ∃ e : ℝ, e ^ 2 = 1 ∧ ∀ i : Fin 6, II R *ᵥ unitE i = e • (JJ R *ᵥ unitE i) := by
  obtain ⟨js,is,jj,ii,j0,i0,j1,i1⟩ := axis_structures h ha
  have col (i : Fin 3) :
      ∃ e : ℝ, e ^ 2 = 1 ∧
        II R *ᵥ unitE ⟨2*i.val, by omega⟩ = e • unitE ⟨2*i.val+1, by omega⟩ ∧
        II R *ᵥ unitE ⟨2*i.val+1, by omega⟩ = (-e) • unitE ⟨2*i.val, by omega⟩ := by
    let u : Fin 6 := ⟨2 * i.val, by omega⟩
    let v : Fin 6 := ⟨2 * i.val + 1, by omega⟩
    let z := II R *ᵥ unitE u
    let e := z (tail8 v)
    have hu := unitE_in u
    have ez : z (tail8 u) = 0 := by
      have t := J_self is (unitE u)
      rwa [dotProduct_comm, basis_dot_right] at t
    have k := I_mem_kernel h ha hu
    rw [AA_model h ha j ea ep] at k
    have ek : z = e • unitE v := kernel_even ap.ne' i z (J_inE is i0 i1 hu) ez k
    have n := J_ortho is ii (unitE u) (unitE u)
    change z ⬝ᵥ z = _ at n
    rw [ek] at n
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, basis_dot_right,
      Pi.single_eq_same, mul_one] at n
    have ne : e ^ 2 = 1 := by nlinarith only [n]
    have e' := congrArg (fun y => II R *ᵥ y) ek
    change II R *ᵥ (II R *ᵥ unitE u) = _ at e'
    rw [J_vec_sq ii, mulVec_smul] at e'
    have e'' := congrArg (fun y => e • y) e'
    simp only [smul_smul, ← sq, ne, one_smul, smul_neg, neg_smul] at e''
    exact ⟨e, ne, ek, by simpa only [neg_smul] using e''.symm⟩
  obtain ⟨p,p2,p0,p1⟩ := col 0
  obtain ⟨q,q2,q0,q1⟩ := col 1
  obtain ⟨r,r2,r0,r1⟩ := col 2
  change II R *ᵥ unitE 0 = p • unitE 1 at p0
  change II R *ᵥ unitE 1 = (-p) • unitE 0 at p1
  change II R *ᵥ unitE 2 = q • unitE 3 at q0
  change II R *ᵥ unitE 3 = (-q) • unitE 2 at q1
  change II R *ᵥ unitE 4 = r • unitE 5 at r0
  change II R *ᵥ unitE 5 = (-r) • unitE 4 at r1
  have d024 : FF R (unitE 0) *ᵥ unitE 2 = (r * a) • unitE 4 := by
    rw [D_matrix_vec h ha (unitE_in 0) (unitE_in 2), AA_model h ha j ea ep, (form_on_pair a).1,
      mulVec_smul, unitE_standard j 4]
    change -(II R *ᵥ (a • ((1 : ℝ) • unitE 5))) = _
    rw [one_smul, mulVec_smul, r1]
    module
  have d240 : FF R (unitE 2) *ᵥ unitE 4 = (p * a) • unitE 0 := by
    rw [D_matrix_vec h ha (unitE_in 2) (unitE_in 4), AA_model h ha j ea ep, (form_on_pair a).2.1,
      mulVec_smul, unitE_standard j 0]
    change -(II R *ᵥ (a • ((1 : ℝ) • unitE 1))) = _
    rw [one_smul, mulVec_smul, p1]
    module
  have d402 : FF R (unitE 4) *ᵥ unitE 0 = (q * a) • unitE 2 := by
    rw [D_matrix_vec h ha (unitE_in 4) (unitE_in 0), AA_model h ha j ea ep, (form_on_pair a).2.2,
      mulVec_smul, unitE_standard j 2]
    change -(II R *ᵥ (a • ((1 : ℝ) • unitE 3))) = _
    rw [one_smul, mulVec_smul, q1]
    module
  have cyc (i j k : Fin 6) :
      (FF R (unitE i) *ᵥ unitE j) ⬝ᵥ unitE k =
      (FF R (unitE j) *ᵥ unitE k) ⬝ᵥ unitE i := by
    rw [FF_alt h ha _ _ (unitE_in i).1 (unitE_in j).1, neg_dotProduct,
      J_move (comp_blocks h ha (Rt (unitE j)) (lr_dot _ _) (ax_right_dot _ (unitE_in j).1)).2.2.2.1,
      neg_neg, dotProduct_comm (unitE i)]
  have t₁ := cyc 0 2 4
  have t₂ := cyc 2 4 0
  rw [d024,d240] at t₁
  rw [d240,d402] at t₂
  simp only [smul_dotProduct, smul_eq_mul, basis_dot_right, Pi.single_eq_same, mul_one] at t₁ t₂
  have rp : r = p := mul_right_cancel₀ ap.ne' t₁
  have pq : p = q := mul_right_cancel₀ ap.ne' t₂
  refine ⟨p, p2, ?_⟩
  intro i
  rw [unitE_standard j i]
  fin_cases i
  · simpa [sign6, mate6] using p0
  · simpa [sign6, mate6, smul_neg, neg_smul] using p1
  · simpa [sign6, mate6, ← pq] using q0
  · simpa [sign6, mate6, ← pq, smul_neg, neg_smul] using q1
  · simpa [sign6, mate6, rp] using r0
  · simpa [sign6, mate6, rp, smul_neg, neg_smul] using r1

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix

variable {R : RR}

lemma E_test_basis {a b : V8} (ha : InE a) (hb : InE b)
    (h : ∀ k : Fin 6, a ⬝ᵥ unitE k = b ⬝ᵥ unitE k) : a = b := by
  ext i
  refine Fin.addCases (m := 2) (n := 6) (motive := fun i : Fin 8 => a i = b i) ?_ ?_ i
  · intro k
    fin_cases k
    · exact ha.1.trans hb.1.symm
    · exact ha.2.trans hb.2.symm
  · intro k
    simpa only [basis_dot_right] using h k

lemma extend_sign (h : Cur R) (ha : Axes R) {e : ℝ}
    (he : ∀ i, II R *ᵥ unitE i = e • (JJ R *ᵥ unitE i)) {v : V8} (hv : InE v) :
    II R *ᵥ v = e • (JJ R *ᵥ v) := by
  obtain ⟨j,i,_,_,j0,i0,j1,i1⟩ := axis_structures h ha
  have hj := J_inE j j0 j1 hv
  apply E_test_basis (J_inE i i0 i1 hv)
    (by exact ⟨by simp [hj.1], by simp [hj.2]⟩)
  intro k
  rw [J_move i, he, dotProduct_smul, smul_eq_mul, smul_dotProduct, smul_eq_mul, J_move j]
  ring

lemma Dm_model (h : Cur R) (ha : Axes R) (j : StandardJ (JJ R))
    {a e : ℝ} (ea : volEntry (UU R) 0 2 4 = a) (ep : volEntry (UU R) 1 2 4 = 0)
    (he : ∀ i, II R *ᵥ unitE i = e • (JJ R *ᵥ unitE i)) (i : Fin 6) :
    FF R (unitE i) = modelForm 0 0 (e * a) 0 i := by
  have hi := unitE_in i
  apply model_entry i (comp_blocks h ha (Rt (unitE i)) (lr_dot _ _) (ax_right_dot _ hi.1)).2.2.2.1
  · simpa using (polar_e0 h ha (unitE i) hi.1).2.2.2
  · simpa using (axis_relation h ha (unitE i) hi.1 hi.2).2.2.2
  · intro k l
    unfold volEntry
    rw [D_matrix_vec h ha hi (unitE_in k)]
    obtain ⟨js,_,jj,_,j0,_,j1,_⟩ := axis_structures h ha
    rw [extend_sign h ha he (J_inE js j0 j1 (AA_inE h ha hi)), J_vec_sq jj, smul_neg, neg_neg,
      smul_dotProduct, smul_eq_mul]
    change e * volEntry (UU R) i k l = _
    rw [UU_volume h ha j, ea, ep]
    unfold vol6
    ring

lemma scaled_polar_volume (F : V8 → M8) (d : ℝ) {J : M8} {e : ℝ}
    (he : e ≠ 0)
    (hJ : ∀ i, J *ᵥ unitE i = (e * sign6 i) • unitE (mate6 i))
    (hs : Jᵀ = -J)
    (hF : ∀ u v, F (u+v) = F u + F v)
    (hsk : ∀ u : V8, u 0 = 0 → (F u)ᵀ = -F u)
    (hD : ∀ u : V8, u 0 = 0 → F u *ᵥ u = (d * (u ⬝ᵥ u)) • e0)
    (hA : ∀ u, InE u → anti8 (F u) J = 0) :
    ∀ i j k, volEntry F i j k = vol6 (volEntry F 0 2 4) (volEntry F 1 2 4) i j k := by
  apply vol6_shape
  · intro i j k
    have x := alternating_first F d hF hD (unitE i) (unitE j) (unitE_in i).1 (unitE_in j).1
    have z := congrArg (fun x => x ⬝ᵥ unitE k) x
    simp only [add_dotProduct, smul_dotProduct, e0_dot, (unitE_in k).1, smul_zero] at z
    exact eq_neg_of_add_eq_zero_left z
  · intro i j k
    exact J_move (hsk _ (unitE_in i).1) _ _
      |>.trans (congrArg Neg.neg (dotProduct_comm _ _))
  · intro i j k
    have r := polar_transfer hs (hA _ (unitE_in i)) (unitE j) (unitE k)
    rw [hJ j, hJ k, dotProduct_smul, mulVec_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      mul_assoc, mul_assoc] at r
    exact mul_left_cancel₀ he r.symm

lemma Cm_model (h : Cur R) (ha : Axes R) (j : StandardJ (JJ R))
    {e : ℝ} (en : e ≠ 0) (he : ∀ i, II R *ᵥ unitE i = e • (JJ R *ᵥ unitE i)) (i : Fin 6) :
    FU R (unitE i) = modelForm 1 e (volEntry (FU R) 0 2 4) (volEntry (FU R) 1 2 4) i := by
  have hi := unitE_in i
  have hm (k : Fin 6) : II R *ᵥ unitE k = (e * sign6 k) • unitE (mate6 k) := by
    rw [he, unitE_standard j, smul_smul]
  apply model_entry i (comp_blocks h ha (L (unitE i)) (ax_left_dot _ hi.1) (rl_dot _ _)).2.2.2.1
  · simpa using (polar_e0 h ha (unitE i) hi.1).2.2.1
  · rw [(axis_relation h ha (unitE i) hi.1 hi.2).2.2.1, hm]
    simp
  · apply scaled_polar_volume (FU R) 1 en hm (axis_structures h ha).2.1 FU_add
    · exact fun u hu => (comp_blocks h ha (L u) (ax_left_dot _ hu) (rl_dot _ _)).2.2.2.1
    · intro u hu
      simpa using (polar_turn h ha u hu).2.2.1
    · exact fun u hu => (axis_anticommutes h ha u hu.1 hu.2).2.2.1

lemma special_actions (d e a b : ℝ) :
    modelForm d e a b 0 *ᵥ unitE 2 = a • unitE 4 + b • unitE 5 ∧
    modelForm d e a b 1 *ᵥ unitE 2 = b • unitE 4 + (-a) • unitE 5 := by
  refine ⟨?_,?_⟩ <;> ext k <;> fin_cases k <;>
    norm_num [modelForm, vol6, volCoeff6, cut6, Matrix.col, Pi.single_apply, Pi.smul_apply,
      smul_eq_mul, sign6, mate6] <;> norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def]

lemma unitE_dot (i j : Fin 6) : unitE i ⬝ᵥ unitE j = if i = j then 1 else 0 := by
  rw [basis_dot_right]
  change (Pi.single (tail8 i) (1 : ℝ) : V8) (tail8 j) = _
  rw [Pi.single_apply]
  congr 1
  apply propext
  constructor
  · intro h
    exact Fin.ext (by have e := congrArg Fin.val h; simp at e; omega)
  · intro h
    rw [h]

lemma combined_forms (h : Cur R) (ha : Axes R) (j : StandardJ (JJ R))
    {a : ℝ} (ea : volEntry (UU R) 0 2 4 = a) (ep : volEntry (UU R) 1 2 4 = 0)
    (ap : 0 < a) :
    ∃ e b c : ℝ, e ^ 2 = 1 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧
      (∀ i, II R *ᵥ unitE i = e • (JJ R *ᵥ unitE i)) ∧
      ∀ i : Fin 6, UU R (unitE i) = modelForm 0 0 a 0 i ∧
        UF R (unitE i) = modelForm 1 1 b c i ∧
        FU R (unitE i) = modelForm 1 e (-e*b) (e*c) i ∧
        FF R (unitE i) = modelForm 0 0 (e*a) 0 i := by
  obtain ⟨e,e2,he⟩ := sign_pairs h ha j ea ep ap
  have en : e ≠ 0 := by intro hz; rw [hz] at e2; norm_num at e2
  let b := volEntry (UF R) 0 2 4
  let c := volEntry (UF R) 1 2 4
  let p := volEntry (FU R) 0 2 4
  let q := volEntry (FU R) 1 2 4
  have aa := AA_model h ha j ea ep
  have bb := BB_model h ha j
  have cc := Cm_model h ha j en he
  have dd := Dm_model h ha j ea ep he
  have dot (a b c d : ℝ) :
      (a • unitE 4 + b • unitE 5) ⬝ᵥ (c • unitE 4 + d • unitE 5) = a*c+b*d := by
    simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      unitE_dot, show (4 : Fin 6) ≠ 5 by decide, show (5 : Fin 6) ≠ 4 by decide, if_neg, if_pos, mul_zero, mul_one, add_zero, zero_add]
    simp
    ring
  have e₁ := mixed_orthogonality h ha (unitE 0) (unitE 0) (unitE_in 0).1 (unitE_in 0).1 (unitE 2)
  have e₂ := mixed_orthogonality h ha (unitE 0) (unitE 1) (unitE_in 0).1 (unitE_in 1).1 (unitE 2)
  rw [aa, bb, cc, dd, (special_actions 0 0 a 0).1,
    (special_actions 1 1 b c).1, (special_actions 1 e p q).1,
    (special_actions 0 0 (e*a) 0).1, dot, dot] at e₁
  rw [aa, bb, cc, dd, (special_actions 0 0 a 0).1,
    (special_actions 1 1 b c).2, (special_actions 1 e p q).1,
    (special_actions 0 0 (e*a) 0).2, dot, dot] at e₂
  have bp : b + e*p = 0 := by
    apply (mul_eq_zero.mp (show a * (b + e*p) = 0 by linear_combination e₁)).resolve_left ap.ne'
  have cq : c - e*q = 0 := by
    apply (mul_eq_zero.mp (show a * (c - e*q) = 0 by linear_combination e₂)).resolve_left ap.ne'
  have hp : p = -e*b := by linear_combination e * bp - p * e2
  have hq : q = e*c := by linear_combination -e * cq - q * e2
  have bs := comp_blocks h ha (L (unitE 0)) (ax_left_dot _ (unitE_in 0).1) (rl_dot _ _)
  have N := norm_from_skew_sum bs.2.2.1 bs.2.2.2.1 bs.2.2.2.2.2.2 (unitE 2)
  change (UU R (unitE 0) *ᵥ unitE 2) ⬝ᵥ (UU R (unitE 0) *ᵥ unitE 2) +
    (FU R (unitE 0) *ᵥ unitE 2) ⬝ᵥ (FU R (unitE 0) *ᵥ unitE 2) =
    _ at N
  rw [aa, cc, (special_actions 0 0 a 0).1, (special_actions 1 e p q).1,
    dot, dot, dot_left, unitE_dot, unitE_dot, hp, hq] at N
  norm_num at N
  refine ⟨e,b,c,e2,by linear_combination N - (b^2+c^2) * e2,he,fun i => ?_⟩
  refine ⟨aa i,bb i,?_,dd i⟩
  have E := cc i
  change FU R (unitE i) = modelForm 1 e p q i at E
  rwa [hp,hq] at E

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix

variable {R : RR}

abbrev edL (i : Fin 6) : VV → ℝ := L (unitE i)
abbrev edR (i : Fin 6) : VV → ℝ := Rt (unitE i)

lemma edL_single (i : Fin 6) : edL i = Pi.single (.inl (tail8 i)) 1 := lp_single _
lemma edR_single (i : Fin 6) : edR i = Pi.single (.inr (tail8 i)) 1 := by
  ext (j | j) <;> simp [edR, vright, Pi.single_apply]

lemma vv_matrix_dot (B : Matrix VV VV ℝ) (i j : VV) :
    (B *ᵥ Pi.single j 1) ⬝ᵥ Pi.single i 1 = B i j := by
  rw [mulVec_single_one, dotProduct_comm, single_dotProduct, one_mul]
  rfl

abbrev mix (R : RR) (i j k l : Fin 6) : ℝ :=
  (CPol R (edL i) (edR j)).toBlocks₁₂ (tail8 k) (tail8 l)
abbrev rblock (R : RR) (i j : Fin 6) : M8 :=
  (Comp R (edL i + edR j)).toBlocks₁₂

lemma mix_exchange (h : Cur R) (i j k l : Fin 6) : mix R i j k l = mix R k l i j := by
  have eq := quad_exchange h (edL i) (edR j) (edR l) (edL k)
  rw [CPol_comm (edR l) (edL k)] at eq
  rw [edR_single l, edL_single k, edR_single j, edL_single i, vv_matrix_dot, vv_matrix_dot] at eq
  have s := congrFun (congrFun (CPol_sy h (edL k) (edR l)) (.inl (tail8 i))) (.inr (tail8 j))
  simp only [← edL_single, ← edR_single] at eq
  exact eq.trans s

lemma mix_reverse (h : Cur R) (ha : Axes R) (i j k l : Fin 6) :
    mix R i j k l + mix R i j l k =
      (anti8 (UU R (unitE i)) (FF R (unitE j)) +
       anti8 (UF R (unitE j)) (FU R (unitE i))) (tail8 k) (tail8 l) :=
  congrFun (congrFun (mixed_shape h ha (unitE i) (unitE j) (unitE_in i).1 (unitE_in j).1).2.2
    (tail8 k)) (tail8 l)

lemma mix_cycF (h : Cur R) (ha : Axes R) (i j k l : Fin 6) :
    mix R i j k l + mix R i l k j = anti8 (UF R (unitE j)) (UF R (unitE l)) (tail8 k) (tail8 i) := by
  have eq := CPol_cyc h (edL i) (edR j) (edR l)
  rw [CPol_comm (edR l) (edR j)] at eq
  have e := congrFun eq (.inl (tail8 k))
  have p := congrFun (congrFun (pure_polar_right h ha (unitE j) (unitE l)
    (unitE_in j).1 (unitE_in l).1) (tail8 k)) (tail8 i)
  have ee : mix R i j k l + (CPol R (edR j) (edR l)).toBlocks₁₁ (tail8 k) (tail8 i) + mix R i l k j = 0 := by
    conv_lhs at e => rw [edR_single l, edL_single i, edR_single j]
    simp only [Pi.add_apply, mulVec_single_one, Matrix.col, transpose_apply, Pi.zero_apply] at e
    simpa only [← edL_single, ← edR_single, mix, toBlocks₁₁, toBlocks₁₂, toBlocks₂₂, Matrix.of_apply] using e
  change (CPol R (edR j) (edR l)).toBlocks₁₁ (tail8 k) (tail8 i) = -_ at p
  linarith

lemma mix_cycU (h : Cur R) (ha : Axes R) (i j k l : Fin 6) :
    mix R i j k l + mix R k j i l = anti8 (FU R (unitE i)) (FU R (unitE k)) (tail8 l) (tail8 j) := by
  have eq := CPol_cyc h (edL i) (edR j) (edL k)
  have e := congrFun eq (.inr (tail8 l))
  have p := congrFun (congrFun (pure_polar_left h ha (unitE i) (unitE k)
    (unitE_in i).1 (unitE_in k).1) (tail8 l)) (tail8 j)
  have ee : mix R i j k l + mix R k j i l + (CPol R (edL i) (edL k)).toBlocks₂₂ (tail8 l) (tail8 j) = 0 := by
    conv_lhs at e => rw [edL_single k, edL_single i, edR_single j]
    simp only [Pi.add_apply, mulVec_single_one, Matrix.col, transpose_apply, Pi.zero_apply] at e
    have s₁ := congrFun (congrFun (CPol_sy h (edL i) (edR j)) (.inl (tail8 k))) (.inr (tail8 l))
    have s₂ := congrFun (congrFun (CPol_sy h (edL k) (edR j)) (.inl (tail8 i))) (.inr (tail8 l))
    symm at s₁ s₂
    change mix R i j k l = (CPol R (edL i) (edR j)) (.inr (tail8 l)) (.inl (tail8 k)) at s₁
    change mix R k j i l = (CPol R (edL k) (edR j)) (.inr (tail8 l)) (.inl (tail8 i)) at s₂
    rw [s₁, s₂]
    simpa only [← edL_single, ← edR_single, mix, toBlocks₁₁, toBlocks₁₂, toBlocks₂₂, Matrix.of_apply] using e
  change (CPol R (edL i) (edL k)).toBlocks₂₂ (tail8 l) (tail8 j) = -_ at p
  linarith

lemma mixed_entry (h : Cur R) (ha : Axes R) (i j k l : Fin 6) :
    rblock R i j (tail8 k) (tail8 l) =
      -anti8 (UU R (unitE k)) (UF R (unitE l)) (tail8 i) (tail8 i) / 2 -
        anti8 (FU R (unitE k)) (FF R (unitE l)) (tail8 j) (tail8 j) / 2 + mix R i j k l := by
  have eL := quad_polar h (edL k) (edR l) (edL i)
  have eR := quad_polar h (edL k) (edR l) (edR j)
  rw [edL_single i, edL_single k, edR_single l, vv_matrix_dot, vv_matrix_dot] at eL
  rw [edR_single j, edL_single k, edR_single l, vv_matrix_dot, vv_matrix_dot] at eR
  have sL := congrFun (congrFun (Comp_sy h (edL i)) (.inl (tail8 k))) (.inr (tail8 l))
  have sR := congrFun (congrFun (Comp_sy h (edR j)) (.inl (tail8 k))) (.inr (tail8 l))
  change (Comp R (edL i)) (.inr (tail8 l)) (.inl (tail8 k)) =
    (Comp R (edL i)).toBlocks₁₂ (tail8 k) (tail8 l) at sL
  change (Comp R (edR j)) (.inr (tail8 l)) (.inl (tail8 k)) =
    (Comp R (edR j)).toBlocks₁₂ (tail8 k) (tail8 l) at sR
  rw [← edL_single i, sL] at eL
  rw [← edR_single j, sR] at eR
  simp only [← edL_single, ← edR_single] at eL eR
  change (CPol R (edL k) (edR l)).toBlocks₁₁ (tail8 i) (tail8 i) = _ at eL
  change (CPol R (edL k) (edR l)).toBlocks₂₂ (tail8 j) (tail8 j) = _ at eR
  have m := mixed_shape h ha (unitE k) (unitE l) (unitE_in k).1 (unitE_in l).1
  rw [m.1, neg_apply] at eL
  rw [m.2.1, neg_apply] at eR
  have eq := congrFun (congrFun (comp_add_one (R := R) (edL i) (edR j)) (.inl (tail8 k))) (.inr (tail8 l))
  change rblock R i j (tail8 k) (tail8 l) = (Comp R (edL i)).toBlocks₁₂ (tail8 k) (tail8 l) +
    mix R i j k l + (Comp R (edR j)).toBlocks₁₂ (tail8 k) (tail8 l) at eq
  linarith

lemma rblock_projection (h : Cur R) (ha : Axes R) (i j : Fin 6) :
    (-((UU R (unitE i) + UF R (unitE j)) * (UU R (unitE i) + UF R (unitE j)))) * rblock R i j +
      rblock R i j * (-((FU R (unitE i) + FF R (unitE j)) * (FU R (unitE i) + FF R (unitE j)))) =
        (2 : ℝ) • rblock R i j := by
  let v := edL i + edR j
  let Q := Comp R v
  have hv : v ⬝ᵥ v = 2 := by
    simp only [v, add_dotProduct, dotProduct_add, lr_dot, rl_dot, dot_left, dot_right, add_zero, zero_add,
      basis_dot_right, Pi.single_eq_same]
    norm_num
  have wv : Lp 0 ⬝ᵥ v = 0 := by
    rw [show v = edL i + edR j from rfl, dotProduct_add, ax_left_dot _ (unitE_in i).1, lr_dot, add_zero]
  have fv : minusR0 ⬝ᵥ v = 0 := by
    rw [show v = edL i + edR j from rfl, dotProduct_add, rl_dot, ax_right_dot _ (unitE_in j).1, zero_add]
  have bt := comp_blocks h ha v wv fv
  have e := Comp_sq h v
  change Q * Q = _ at e
  rw [hv] at e
  have eo := congrArg toBlocks₁₂ e
  rw [← Q.fromBlocks_toBlocks] at eo
  simp only [fromBlocks_multiply, fromBlocks_smul, toBlocks_fromBlocks₁₂] at eo
  rw [bt.2.2.2.2.1, bt.2.2.2.2.2.1] at eo
  have et : T R v = UU R (unitE i) + UF R (unitE j) :=
    congrArg toBlocks₂₁ (CPol_add_right _ _ _)
  have es : S R v = FU R (unitE i) + FF R (unitE j) :=
    congrArg toBlocks₂₁ (CPol_add_right _ _ _)
  rwa [et,es] at eo

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix

variable {R : RR}

structure NegativeModel (R : RR) (a b c : ℝ) : Prop where
  au : ∀ i : Fin 6, UU R (unitE i) = modelForm 0 0 a 0 i
  bf : ∀ i : Fin 6, UF R (unitE i) = modelForm 1 1 b (-c) i
  cu : ∀ i : Fin 6, FU R (unitE i) = modelForm 1 (-1) b c i
  df : ∀ i : Fin 6, FF R (unitE i) = modelForm 0 0 (-a) 0 i

set_option maxHeartbeats 1000000 in
lemma neg_entry_0 (h : Cur R) (ha : Axes R) {a b c : ℝ}
    (hm : NegativeModel R a b c) :
    let L := rblock R 0 2; L 2 2 = -a * b := by
  dsimp only
  have l0 := mixed_entry h ha 0 2 0 0
  change rblock R 0 2 2 2 = _ at l0
  have e0 := mix_exchange h 0 0 0 2
  have e1 := mix_cycF h ha 0 0 0 2
  simp only [hm.au, hm.bf, hm.cu, hm.df] at l0 e0 e1
  norm_num [anti8, Matrix.mul_apply, Fin.sum_univ_eight, modelForm, vol6, volCoeff6,
    cut6, tail8, Fin.natAdd, sign6, mate6, Pi.single_apply] at l0 e0 e1
  try norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at l0 e0 e1
  linear_combination l0 - (1/2 : ℝ) * e0 + (1/2 : ℝ) * e1

set_option maxHeartbeats 1000000 in
lemma neg_entry_1 (h : Cur R) (ha : Axes R) {a b c : ℝ}
    (hm : NegativeModel R a b c) :
    let L := rblock R 0 2; L 3 2 = -a * c := by
  dsimp only
  have l0 := mixed_entry h ha 0 2 1 0
  change rblock R 0 2 3 2 = _ at l0
  have e0 := mix_reverse h ha 0 0 1 2
  have e1 := mix_cycF h ha 0 0 1 2
  have e2 := mix_cycF h ha 0 0 2 1
  have e3 := mix_exchange h 0 1 0 2
  have e4 := mix_reverse h ha 0 1 0 2
  have e5 := mix_cycF h ha 0 1 0 2
  simp only [hm.au, hm.bf, hm.cu, hm.df] at l0 e0 e1 e2 e3 e4 e5
  norm_num [anti8, Matrix.mul_apply, Fin.sum_univ_eight, modelForm, vol6, volCoeff6,
    cut6, tail8, Fin.natAdd, sign6, mate6, Pi.single_apply] at l0 e0 e1 e2 e3 e4 e5
  try norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at l0 e0 e1 e2 e3 e4 e5
  linear_combination l0 - e0 + e1 + e2 + (1/2 : ℝ) * e3 - e4 + (1/2 : ℝ) * e5

set_option maxHeartbeats 1000000 in
lemma neg_entry_2 (h : Cur R) (ha : Axes R) {a b c : ℝ}
    (hm : NegativeModel R a b c) :
    let L := rblock R 0 2; L 4 2 = -a ^ 2 + 2*b^2 - 1 := by
  dsimp only
  have l0 := mixed_entry h ha 0 2 2 0
  change rblock R 0 2 4 2 = _ at l0
  have e0 := mix_reverse h ha 0 0 2 2
  have e1 := mix_cycF h ha 0 0 2 2
  simp only [hm.au, hm.bf, hm.cu, hm.df] at l0 e0 e1
  norm_num [anti8, Matrix.mul_apply, Fin.sum_univ_eight, modelForm, vol6, volCoeff6,
    cut6, tail8, Fin.natAdd, sign6, mate6, Pi.single_apply] at l0 e0 e1
  try norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at l0 e0 e1
  linear_combination l0 - (1/2 : ℝ) * e0 + e1

set_option maxHeartbeats 1000000 in
lemma neg_entry_3 (h : Cur R) (ha : Axes R) {a b c : ℝ}
    (hm : NegativeModel R a b c) :
    let L := rblock R 0 2; L 4 4 = a * b := by
  dsimp only
  have l0 := mixed_entry h ha 0 2 2 2
  change rblock R 0 2 4 4 = _ at l0
  have e0 := mix_reverse h ha 0 2 2 2
  simp only [hm.au, hm.bf, hm.cu, hm.df] at l0 e0
  norm_num [anti8, Matrix.mul_apply, Fin.sum_univ_eight, modelForm, vol6, volCoeff6,
    cut6, tail8, Fin.natAdd, sign6, mate6, Pi.single_apply] at l0 e0
  try norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at l0 e0
  linear_combination l0 + e0

set_option maxHeartbeats 1000000 in
lemma neg_entry_4 (h : Cur R) (ha : Axes R) {a b c : ℝ}
    (hm : NegativeModel R a b c) :
    let L := rblock R 0 2; L 4 5 = -a * c := by
  dsimp only
  have l0 := mixed_entry h ha 0 2 2 3
  change rblock R 0 2 4 5 = _ at l0
  have e0 := mix_reverse h ha 0 2 2 3
  have e1 := mix_cycF h ha 0 2 3 2
  simp only [hm.au, hm.bf, hm.cu, hm.df] at l0 e0 e1
  norm_num [anti8, Matrix.mul_apply, Fin.sum_univ_eight, modelForm, vol6, volCoeff6,
    cut6, tail8, Fin.natAdd, sign6, mate6, Pi.single_apply] at l0 e0 e1
  try norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at l0 e0 e1
  linear_combination l0 + e0 - e1

set_option maxHeartbeats 1000000 in
lemma neg_entry_5 (h : Cur R) (ha : Axes R) {a b c : ℝ}
    (hm : NegativeModel R a b c) :
    let L := rblock R 0 2; L 3 3 = -a * b := by
  dsimp only
  have l0 := mixed_entry h ha 0 2 1 1
  change rblock R 0 2 3 3 = _ at l0
  have e0 := mix_reverse h ha 0 1 1 2
  have e1 := mix_cycF h ha 0 1 1 2
  have e2 := mix_cycF h ha 0 1 2 1
  simp only [hm.au, hm.bf, hm.cu, hm.df] at l0 e0 e1 e2
  norm_num [anti8, Matrix.mul_apply, Fin.sum_univ_eight, modelForm, vol6, volCoeff6,
    cut6, tail8, Fin.natAdd, sign6, mate6, Pi.single_apply] at l0 e0 e1 e2
  try norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at l0 e0 e1 e2
  linear_combination l0 - e0 + e1 + e2

set_option maxHeartbeats 1000000 in
lemma neg_entry_6 (h : Cur R) (ha : Axes R) {a b c : ℝ}
    (hm : NegativeModel R a b c) :
    let L := rblock R 0 2; L 5 5 = a * b := by
  dsimp only
  have l0 := mixed_entry h ha 0 2 3 3
  change rblock R 0 2 5 5 = _ at l0
  have e0 := mix_reverse h ha 0 2 3 3
  simp only [hm.au, hm.bf, hm.cu, hm.df] at l0 e0
  norm_num [anti8, Matrix.mul_apply, Fin.sum_univ_eight, modelForm, vol6, volCoeff6,
    cut6, tail8, Fin.natAdd, sign6, mate6, Pi.single_apply] at l0 e0
  try norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at l0 e0
  linear_combination l0 + e0

set_option maxHeartbeats 1000000 in
lemma neg_entry_7 (h : Cur R) (ha : Axes R) {a b c : ℝ}
    (hm : NegativeModel R a b c) :
    let L := rblock R 0 2; L 2 3 = a * c := by
  dsimp only
  have l0 := mixed_entry h ha 0 2 0 1
  change rblock R 0 2 2 3 = _ at l0
  have e0 := mix_exchange h 0 1 0 2
  have e1 := mix_cycF h ha 0 1 0 2
  simp only [hm.au, hm.bf, hm.cu, hm.df] at l0 e0 e1
  norm_num [anti8, Matrix.mul_apply, Fin.sum_univ_eight, modelForm, vol6, volCoeff6,
    cut6, tail8, Fin.natAdd, sign6, mate6, Pi.single_apply] at l0 e0 e1
  try norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at l0 e0 e1
  linear_combination l0 - (1/2 : ℝ) * e0 + (1/2 : ℝ) * e1

set_option maxHeartbeats 1000000 in
lemma neg_entry_8 (h : Cur R) (ha : Axes R) {a b c : ℝ}
    (hm : NegativeModel R a b c) :
    let L := rblock R 0 2; L 5 4 = a * c := by
  dsimp only
  have l0 := mixed_entry h ha 0 2 3 2
  change rblock R 0 2 5 4 = _ at l0
  have e0 := mix_cycF h ha 0 2 3 2
  simp only [hm.au, hm.bf, hm.cu, hm.df] at l0 e0
  norm_num [anti8, Matrix.mul_apply, Fin.sum_univ_eight, modelForm, vol6, volCoeff6,
    cut6, tail8, Fin.natAdd, sign6, mate6, Pi.single_apply] at l0 e0
  try norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at l0 e0
  linear_combination l0 + e0

set_option maxHeartbeats 1000000 in
lemma neg_entry_9 (h : Cur R) (ha : Axes R) {a b c : ℝ}
    (hm : NegativeModel R a b c) :
    let L := rblock R 0 2; L 3 5 + L 5 3 = -a ^ 2 + b ^ 2 - c ^ 2 + 1 := by
  dsimp only
  have l0 := mixed_entry h ha 0 2 1 3
  change rblock R 0 2 3 5 = _ at l0
  have l1 := mixed_entry h ha 0 2 3 1
  change rblock R 0 2 5 3 = _ at l1
  have e0 := mix_reverse h ha 0 2 1 3
  simp only [hm.au, hm.bf, hm.cu, hm.df] at l0 l1 e0
  norm_num [anti8, Matrix.mul_apply, Fin.sum_univ_eight, modelForm, vol6, volCoeff6,
    cut6, tail8, Fin.natAdd, sign6, mate6, Pi.single_apply] at l0 l1 e0
  try norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def] at l0 l1 e0
  linear_combination l0 + l1 + e0

set_option maxHeartbeats 1600000 in
lemma neg_projection_form (h : Cur R) (ha : Axes R) {a b c : ℝ}
    (hm : NegativeModel R a b c) :
    let L := rblock R 0 2;
    (-(negSignT a b c * negSignT a b c)) * L + L * (-(negSignS a b c * negSignS a b c)) =
      (2 : ℝ) • L := by
  have p := rblock_projection h ha 0 2
  rw [hm.au,hm.bf,hm.cu,hm.df] at p
  have t : modelForm 0 0 a 0 0 + modelForm 1 1 b (-c) 2 = negSignT a b c := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [negSignT, modelForm, vol6, volCoeff6, cut6, sign6, mate6, tail8,
        Fin.natAdd, Pi.single_apply] <;> norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def]
  have s : modelForm 1 (-1) b c 0 + modelForm 0 0 (-a) 0 2 = negSignS a b c := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [negSignS, modelForm, vol6, volCoeff6, cut6, sign6, mate6, tail8,
        Fin.natAdd, Pi.single_apply] <;> norm_num [Fin.ext_iff, Fin.le_def, Fin.lt_def]
  rwa [t,s] at p

lemma negative_model_impossible (h : Cur R) (ha : Axes R) {a b c : ℝ}
    (ap : 0 < a) (norm : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hm : NegativeModel R a b c) : False := by
  exact neg_sign_table ap norm (neg_entry_0 h ha hm) (neg_entry_1 h ha hm)
    (neg_entry_2 h ha hm) (neg_entry_3 h ha hm) (neg_entry_4 h ha hm)
    (neg_entry_5 h ha hm) (neg_entry_6 h ha hm) (neg_entry_7 h ha hm)
    (neg_entry_8 h ha hm) (neg_entry_9 h ha hm) (neg_projection_form h ha hm)

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2



namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
open Matrix

variable {R : RR}

lemma model_change (a b c : ℝ) (i : Fin 6) :
    modelForm 0 0 a 0 i = a • modelForm 0 0 1 0 i ∧
    modelForm 1 1 (-b) c i - modelForm 1 1 b c i = (-2 * b) • modelForm 0 0 1 0 i := by
  constructor <;> ext r s <;> simp only [modelForm, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply] <;> split_ifs <;> simp [vol6] <;> ring

lemma off_smul (t : ℝ) (A : M8) : offDiag (t • A) = t • offDiag A := by
  simp [offDiag, fromBlocks_smul, transpose_smul]
lemma off_sub (A B : M8) : offDiag A - offDiag B = offDiag (A-B) := by
  ext (i | i) (j | j) <;> simp [offDiag, transpose_sub]

lemma equal_axis_structs (h : Cur R) (ha : Axes R)
    (he : ∀ i, II R *ᵥ unitE i = JJ R *ᵥ unitE i) : II R = JJ R := by
  obtain ⟨j,i,_,_,j0,i0,j1,i1⟩ := axis_structures h ha
  ext r s
  refine Fin.addCases (m := 2) (n := 6) (motive := fun s : Fin 8 => II R r s = JJ R r s) ?_ ?_ s
  · intro s
    fin_cases s
    · change II R r 0 = JJ R r 0
      have e := congrFun (i0.trans j0.symm) r
      simpa only [e0, mulVec_single_one, Matrix.col, transpose_apply] using e
    · change II R r 1 = JJ R r 1
      have e := congrFun (i1.trans j1.symm) r
      simpa only [e1, mulVec_single_one, Matrix.col, transpose_apply] using e
  · intro s
    simpa only [mulVec_single_one, Matrix.col, transpose_apply] using congrFun (he s) r

lemma positive_model_clique (h : Cur R) (ha : Axes R)
    {a b c : ℝ} (ap : 0 < a)
    (he : ∀ i, II R *ᵥ unitE i = JJ R *ᵥ unitE i)
    (hm : ∀ i : Fin 6, UU R (unitE i) = modelForm 0 0 a 0 i ∧
        UF R (unitE i) = modelForm 1 1 b c i ∧
        FU R (unitE i) = modelForm 1 1 (-b) c i ∧
        FF R (unitE i) = modelForm 0 0 a 0 i) : HasFive R := by
  refine five_from_polar_coefficients h ap ha.w ha.f ha.cross (b := b) ?_
  have e (k : Fin 8) (hk : k ≠ 0) :
      ∃ Ω : Matrix VV VV ℝ, CPol R (Lp 0) (Lp k) = a • Ω ∧
        CPol R minusR0 (Rp k) = a • Ω ∧
        CPol R minusR0 (Lp k) - CPol R (Lp 0) (Rp k) = (-2 * b) • Ω := by
    revert hk
    refine Fin.addCases (m := 2) (n := 6) (motive := fun k : Fin 8 => k ≠ 0 →
      ∃ Ω : Matrix VV VV ℝ, CPol R (Lp 0) (Lp k) = a • Ω ∧ CPol R minusR0 (Rp k) = a • Ω ∧
        CPol R minusR0 (Lp k) - CPol R (Lp 0) (Rp k) = (-2 * b) • Ω) ?_ ?_ k
    · intro k
      fin_cases k
      · intro hn
        exact (hn rfl).elim
      · intro _
        change ∃ Ω : Matrix VV VV ℝ, CPol R (Lp 0) (Lp 1) = a • Ω ∧
          CPol R minusR0 (Rp 1) = a • Ω ∧
          CPol R minusR0 (Lp 1) - CPol R (Lp 0) (Rp 1) = (-2 * b) • Ω
        have bl := comp_blocks h ha (L e1) (ax_left_dot _ e1_zero) (rl_dot _ _)
        have br := comp_blocks h ha (Rt e1) (lr_dot _ _) (ax_right_dot _ e1_zero)
        refine ⟨0, ?_, ?_, ?_⟩
        · rw [bl.1, show T R (L e1) = UU R e1 by rfl, AU_e1 h ha]
          simp [offDiag]
        · rw [br.2.1, show S R (Rt e1) = FF R e1 by rfl, DF_e1 h ha]
          simp [offDiag]
        · rw [bl.2.1, br.1, show S R (L e1) = II R by rfl, show T R (Rt e1) = JJ R by rfl,
            equal_axis_structs h ha he, sub_self, smul_zero]
    · intro k _
      change ∃ Ω : Matrix VV VV ℝ, CPol R (Lp 0) (L (unitE k)) = a • Ω ∧
        CPol R minusR0 (Rt (unitE k)) = a • Ω ∧
        CPol R minusR0 (L (unitE k)) - CPol R (Lp 0) (Rt (unitE k)) = (-2 * b) • Ω
      have bl := comp_blocks h ha (L (unitE k)) (ax_left_dot _ (unitE_in k).1) (rl_dot _ _)
      have br := comp_blocks h ha (Rt (unitE k)) (lr_dot _ _) (ax_right_dot _ (unitE_in k).1)
      obtain ⟨u,v,w,x⟩ := hm k
      obtain ⟨d,q⟩ := model_change a b c k
      refine ⟨offDiag (modelForm 0 0 1 0 k), ?_, ?_, ?_⟩
      · rw [bl.1, show T R (L (unitE k)) = UU R (unitE k) by rfl, u, d, off_smul]
      · rw [br.2.1, show S R (Rt (unitE k)) = FF R (unitE k) by rfl, x, d, off_smul]
      · rw [bl.2.1, br.1, show S R (L (unitE k)) = FU R (unitE k) by rfl,
          show T R (Rt (unitE k)) = UF R (unitE k) by rfl, w, v, off_sub, q, off_smul]
  intro i hi
  apply e
  intro hz
  apply hi
  exact Fin.ext (congrArg (fun j : Fin 8 => j.val) hz)

lemma phased_clique (h : Cur R) (ha : Axes R) (j : StandardJ (JJ R))
    (ap : 0 < volEntry (UU R) 0 2 4) (ep : volEntry (UU R) 1 2 4 = 0) : HasFive R := by
  let a := volEntry (UU R) 0 2 4
  obtain ⟨e,b,c,e2,n,he,hm⟩ := combined_forms h ha j (a := a) rfl ep ap
  have ee : e = 1 ∨ e = -1 := by
    have eq : (e-1)*(e+1) = 0 := by linear_combination e2
    rcases mul_eq_zero.mp eq with eq | eq
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases ee with rfl | rfl
  · simp only [one_smul] at he
    apply positive_model_clique h ha ap he (b := b) (c := c)
    simpa only [neg_one_mul, one_mul] using hm
  · exfalso
    refine negative_model_impossible h ha ap (c := -c) (by simpa only [neg_sq] using n)
      ⟨fun i => (hm i).1, ?_, ?_, ?_⟩
    · intro i
      simpa only [neg_neg] using (hm i).2.1
    · intro i
      simpa only [neg_neg, one_mul, neg_one_mul] using (hm i).2.2.1
    · intro i
      simpa only [neg_one_mul] using (hm i).2.2.2

lemma canonical_clique (h : Cur R) (ha : Axes R) (j : StandardJ (JJ R)) : HasFive R := by
  by_cases h0 : volEntry (UU R) 0 2 4 = 0
  · by_cases h1 : volEntry (UU R) 1 2 4 = 0
    · exact zero_volume h ha j h0 h1
    · obtain ⟨Q,hQ,Q0,Q1,j',pos,ph⟩ := phase_basis h ha j (Or.inr h1)
      obtain ⟨hM,hM'⟩ := diag_pair_orth Q hQ (_root_.mul_eq_one_comm.mp hQ)
      exact five_transport _ hM hM' (phased_clique (transport_Cur_Fr h _ hM hM') (diag_axes ha Q hQ Q0 Q1) j' pos ph)
  · obtain ⟨Q,hQ,Q0,Q1,j',pos,ph⟩ := phase_basis h ha j (Or.inl h0)
    obtain ⟨hM,hM'⟩ := diag_pair_orth Q hQ (_root_.mul_eq_one_comm.mp hQ)
    exact five_transport _ hM hM' (phased_clique (transport_Cur_Fr h _ hM hM') (diag_axes ha Q hQ Q0 Q1) j' pos ph)

lemma axes_clique (h : Cur R) (ha : Axes R) : HasFive R := by
  obtain ⟨Q,hQ,Q0,Q1,j⟩ := standard_axes h ha
  obtain ⟨hM,hM'⟩ := diag_pair_orth Q hQ (_root_.mul_eq_one_comm.mp hQ)
  exact five_transport _ hM hM' (canonical_clique (transport_Cur_Fr h _ hM hM') (diag_axes ha Q hQ Q0 Q1) j)

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro R r1 r2 r3 hP hpair
  obtain ⟨w, x, hw, hx, ha, he⟩ := hpair
  exact five_of_normalized (fun _ h haxes => axes_clique h haxes)
    (mkCur r1 r2 r3 hP) hw hx ha he
