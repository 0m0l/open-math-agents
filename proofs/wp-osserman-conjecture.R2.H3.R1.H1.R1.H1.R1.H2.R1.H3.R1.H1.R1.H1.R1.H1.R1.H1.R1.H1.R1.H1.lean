import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-
Existence of a clique of three vectors for a curvature tensor in dimension 16 whose Jacobi operators J(u)
are projections of rank 7. K(a, b) = ⟨J(a) b, b⟩.

1. Take orthonormal w, x, y with x and y in the image of J(w), and maximize c = K(x, y) over such paths.
2. The first variation at a maximum forces c = 0 or c = 1 (`Cur.crit`).
3. If c = 0 then the image of each J(w) is flat. Polarization then gives J(x) = J(y) for orthogonal x, y in the
   image of J(w) (`Cur.move'`, `same`), and a trace count in dimension 16 gives a contradiction (`not_flat`).
4. So c = 1, and w, x, y is a clique.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

section
open Matrix
section formA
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

/-- The bound for a normalized triple, written for a triple of orthogonal vectors. -/
def Bd (R : ι → ι → ι → ι → ℝ) (m : ℝ) : Prop :=
  ∀ a b c : ι → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → c ⬝ᵥ c = 1 → a ⬝ᵥ b = 0 → a ⬝ᵥ c = 0 → b ⬝ᵥ c = 0 →
    (Jac R a *ᵥ b) ⬝ᵥ b + (Jac R a *ᵥ c) ⬝ᵥ c + (Jac R b *ᵥ c) ⬝ᵥ c ≤ m

lemma Bd.hom {m : ℝ} (hB : Bd R m) {a b c : ι → ℝ} (hc : c ⬝ᵥ c = 1) (ab : a ⬝ᵥ b = 0) (ac : a ⬝ᵥ c = 0)
    (bc : b ⬝ᵥ c = 0) (ha : 0 < a ⬝ᵥ a) (hb : 0 < b ⬝ᵥ b) :
    (Jac R a *ᵥ b) ⬝ᵥ b + (Jac R a *ᵥ c) ⬝ᵥ c * (b ⬝ᵥ b) + (Jac R b *ᵥ c) ⬝ᵥ c * (a ⬝ᵥ a) ≤
      m * ((a ⬝ᵥ a) * (b ⬝ᵥ b)) := by
  obtain ⟨r, r0, hr⟩ := scale (v := a) (by rintro rfl; simp at ha)
  obtain ⟨s, s0, hs⟩ := scale (v := b) (by rintro rfl; simp at hb)
  have := hB (r • a) (s • b) c hr hs hc (by simp [smul_dotProduct, dotProduct_smul, ab]) (by simp [smul_dotProduct, ac])
    (by simp [smul_dotProduct, bc])
  simp only [Jac_smul, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this hr hs
  obtain ⟨A, hA⟩ : ∃ A, A = a ⬝ᵥ a := ⟨_, rfl⟩
  obtain ⟨B, hB'⟩ : ∃ B, B = b ⬝ᵥ b := ⟨_, rfl⟩
  rw [← hA] at hr ha ⊢; rw [← hB'] at hs hb ⊢
  have e1 : r * r = A⁻¹ := by field_simp; linarith
  have e2 : s * s = B⁻¹ := by field_simp; linarith
  have t := mul_le_mul_of_nonneg_right this (mul_pos ha hb).le
  refine le_trans (le_of_eq ?_) t
  have x1 : r * r * A = 1 := by linarith
  have x2 : s * s * B = 1 := by linarith
  generalize (Jac R a *ᵥ b) ⬝ᵥ b = p at *
  generalize (Jac R a *ᵥ c) ⬝ᵥ c = q at *
  generalize (Jac R b *ᵥ c) ⬝ᵥ c = o at *
  linear_combination (-p * (s * s * B) - q * B) * x1 - (p + o * A) * x2
end formA
end

section
open Matrix
section pol4
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → ι → ι → ι → ℝ}

lemma Pol_add' (R : ι → ι → ι → ι → ℝ) (u v w : ι → ℝ) : Pol R u (v + w) = Pol R u v + Pol R u w := by
  rw [Pol_comm, Pol_add, Pol_comm R v, Pol_comm R w]
lemma Pol_smul' (R : ι → ι → ι → ι → ℝ) (t : ℝ) (u v : ι → ℝ) : Pol R u (t • v) = t • Pol R u v := by
  ext l i
  simp only [Pol, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Pi.smul_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- value of the polar form on the diagonal -/
lemma Cur.dd (h : Cur R) (a b c : ι → ℝ) : (Pol R a b *ᵥ c) ⬝ᵥ c = 2 * (Jac R c *ᵥ a) ⬝ᵥ b := by
  have e := h.ks (a + b) c
  have s : (Jac R c *ᵥ b) ⬝ᵥ a = (Jac R c *ᵥ a) ⬝ᵥ b := by rw [sd (h.sy c), dotProduct_comm]
  rw [Jac_polar] at e
  simp only [add_mulVec, mulVec_add, add_dotProduct, dotProduct_add, s] at e
  linarith [h.ks a c, h.ks b c]

lemma Cur.ps (h : Cur R) (a b c d : ι → ℝ) : (Pol R a b *ᵥ c) ⬝ᵥ d = (Pol R c d *ᵥ a) ⬝ᵥ b := by
  have e := h.dd a b (c + d)
  have s : (Pol R a b *ᵥ d) ⬝ᵥ c = (Pol R a b *ᵥ c) ⬝ᵥ d := by rw [sd (h.psy a b), dotProduct_comm]
  rw [Jac_polar] at e
  simp only [add_mulVec, mulVec_add, add_dotProduct, dotProduct_add, s] at e
  linarith [h.dd a b c, h.dd a b d]

lemma Cur.n1 (h : Cur R) {a b : ι → ℝ} (ab : a ⬝ᵥ b = 0) (z : ι → ℝ) :
    (Pol R a b *ᵥ z) ⬝ᵥ (Pol R a b *ᵥ z) + 2 * (Jac R a *ᵥ z) ⬝ᵥ (Jac R b *ᵥ z) =
      (a ⬝ᵥ a) * (Jac R b *ᵥ z) ⬝ᵥ z + (b ⬝ᵥ b) * (Jac R a *ᵥ z) ⬝ᵥ z := by
  have e := congrArg (fun M => (M *ᵥ z) ⬝ᵥ z) (polar_facts h.sq a b ab).2
  simp only [add_mulVec, ← mulVec_mulVec, smul_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul] at e
  rw [sd (h.psy a b), sd (h.sy a) (Jac R b *ᵥ z), sd (h.sy b) (Jac R a *ᵥ z), dotProduct_comm (Jac R b *ᵥ z)] at e
  linarith

lemma Cur.m2 (h : Cur R) {a b d : ι → ℝ} (ab : a ⬝ᵥ b = 0) (ad : a ⬝ᵥ d = 0) (bd : b ⬝ᵥ d = 0) :
    Pol R a b * Pol R a d + Pol R a d * Pol R a b + Jac R a * Pol R b d + Pol R b d * Jac R a = (a ⬝ᵥ a) • Pol R b d := by
  have e := (polar_facts h.sq a (b + d) (by rw [dotProduct_add, ab, ad, add_zero])).2
  have e1 := (polar_facts h.sq a b ab).2
  have e2 := (polar_facts h.sq a d ad).2
  have n : (b + d) ⬝ᵥ (b + d) = b ⬝ᵥ b + d ⬝ᵥ d := by
    simp only [add_dotProduct, dotProduct_add, bd, dotProduct_comm d b]; ring
  rw [n, Pol_add', Jac_polar] at e
  simp only [Matrix.add_mul, Matrix.mul_add, smul_add, add_smul] at e
  linear_combination (norm := module) e - e1 - e2

lemma Cur.n2 (h : Cur R) {a b d : ι → ℝ} (ab : a ⬝ᵥ b = 0) (ad : a ⬝ᵥ d = 0) (bd : b ⬝ᵥ d = 0) (z : ι → ℝ) :
    2 * (Pol R a b *ᵥ z) ⬝ᵥ (Pol R a d *ᵥ z) + 2 * (Jac R a *ᵥ z) ⬝ᵥ (Pol R b d *ᵥ z) =
      (a ⬝ᵥ a) * (Pol R b d *ᵥ z) ⬝ᵥ z := by
  have e := congrArg (fun M => (M *ᵥ z) ⬝ᵥ z) (h.m2 ab ad bd)
  simp only [add_mulVec, ← mulVec_mulVec, smul_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul] at e
  rw [sd (h.psy a b) (Pol R a d *ᵥ z), sd (h.psy a d) (Pol R a b *ᵥ z), sd (h.sy a) (Pol R b d *ᵥ z),
    sd (h.psy b d) (Jac R a *ᵥ z), dotProduct_comm (Pol R a d *ᵥ z), dotProduct_comm (Pol R b d *ᵥ z)] at e
  linarith

lemma Cur.n4 (h : Cur R) {a b c d : ι → ℝ} (ab : a ⬝ᵥ b = 0) (ac : a ⬝ᵥ c = 0) (ad : a ⬝ᵥ d = 0) (bc : b ⬝ᵥ c = 0)
    (bd : b ⬝ᵥ d = 0) (cd : c ⬝ᵥ d = 0) (z : ι → ℝ) :
    (Pol R a b *ᵥ z) ⬝ᵥ (Pol R c d *ᵥ z) + (Pol R a c *ᵥ z) ⬝ᵥ (Pol R b d *ᵥ z) +
      (Pol R a d *ᵥ z) ⬝ᵥ (Pol R b c *ᵥ z) = 0 := by
  have cb : c ⬝ᵥ b = 0 := by rw [dotProduct_comm, bc]
  have ca : c ⬝ᵥ a = 0 := by rw [dotProduct_comm, ac]
  have e := h.n2 (a := a + c) (b := b) (d := d) (by rw [add_dotProduct, ab, cb, add_zero])
    (by rw [add_dotProduct, ad, cd, add_zero]) bd z
  have n : (a + c) ⬝ᵥ (a + c) = a ⬝ᵥ a + c ⬝ᵥ c := by
    simp only [add_dotProduct, dotProduct_add, ac, ca]; ring
  rw [n, Pol_add, Pol_add, Jac_polar] at e
  simp only [add_mulVec, add_dotProduct, dotProduct_add] at e
  have e1 := h.n2 ab ad bd z
  have e2 := h.n2 cb cd bd z
  rw [Pol_comm R b c, dotProduct_comm (Pol R a d *ᵥ z)]
  linarith

lemma lin0G {A : ℝ} {G : ℝ → ℝ} (hG : Continuous G) (h : ∀ t : ℝ, A * t + t ^ 2 * G t ≤ 0) : A = 0 := by
  have hc : ContinuousAt (fun t => A + t * G t) 0 := by fun_prop
  rcases lt_trichotomy A 0 with hA | hA | hA
  · have ev : ∀ᶠ t in nhds (0 : ℝ), A + t * G t < 0 := hc.eventually_lt continuousAt_const (by simpa using hA)
    obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff.1 ev
    have h1 := he (y := -(ε / 2)) (by rw [Real.dist_eq]; rw [sub_zero, abs_neg, abs_of_pos (by positivity)]; linarith)
    have h2 := h (-(ε / 2))
    nlinarith
  · exact hA
  · have ev : ∀ᶠ t in nhds (0 : ℝ), 0 < A + t * G t := continuousAt_const.eventually_lt hc (by simpa using hA)
    obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff.1 ev
    have h1 := he (y := ε / 2) (by rw [Real.dist_eq]; rw [sub_zero, abs_of_pos (by positivity)]; linarith)
    have h2 := h (ε / 2)
    nlinarith

lemma expand (y x g β α γ β' α' γ' : ι → ℝ) : ∃ G : ℝ → ℝ, Continuous G ∧ ∀ t : ℝ,
    (Jac R (y + t • β + (t * t) • β') *ᵥ (x + t • α + (t * t) • α')) ⬝ᵥ (g + t • γ + (t * t) • γ') =
      (Jac R y *ᵥ x) ⬝ᵥ g + t * ((Jac R y *ᵥ x) ⬝ᵥ γ + (Jac R y *ᵥ α) ⬝ᵥ g + (Pol R y β *ᵥ x) ⬝ᵥ g) + t ^ 2 * G t := by
  refine ⟨fun t => (Jac R y *ᵥ x) ⬝ᵥ γ' + (Jac R y *ᵥ α') ⬝ᵥ g + (Pol R y β' *ᵥ x) ⬝ᵥ g +
    (Pol R y (β + t • β') *ᵥ x) ⬝ᵥ (γ + t • γ') + (Pol R y (β + t • β') *ᵥ (α + t • α')) ⬝ᵥ g +
    t * (Pol R y (β + t • β') *ᵥ (α + t • α')) ⬝ᵥ (γ + t • γ') + (Jac R y *ᵥ (α + t • α')) ⬝ᵥ (γ + t • γ') +
    (Jac R (β + t • β') *ᵥ (x + t • (α + t • α'))) ⬝ᵥ (g + t • (γ + t • γ')), ?_, fun t => ?_⟩
  · simp only [Jac, Pol, mulVec, dotProduct, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · have e : ∀ a b c : ι → ℝ, a + t • b + (t * t) • c = a + t • (b + t • c) := fun a b c => by module
    rw [e, e, e, Jac_add]
    simp only [Pol_add', Pol_smul', add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring

/-- For vectors in the image of J(y): the skew product. -/
lemma Cur.sk (h : Cur R) {y a b : ι → ℝ} (hy : y ⬝ᵥ y = 1) (ha : Jac R y *ᵥ a = a) (hb : Jac R y *ᵥ b = b) :
    Pol R y a *ᵥ b + Pol R y b *ᵥ a = -(2 * (a ⬝ᵥ b)) • y := by
  have f : ∀ a, Jac R y *ᵥ a = a → Pol R y a *ᵥ a = -(a ⬝ᵥ a) • y := by
    intro a ha
    have k : (Jac R a *ᵥ y) ⬝ᵥ y = a ⬝ᵥ a := by rw [h.ks, ha]
    have n : (Jac R a *ᵥ y) ⬝ᵥ (Jac R a *ᵥ y) = (a ⬝ᵥ a) * (a ⬝ᵥ a) := by
      rw [← sd (h.sy a), mulVec_mulVec, h.sq, smul_mulVec, smul_dotProduct, k, smul_eq_mul]
    have : Jac R a *ᵥ y - (a ⬝ᵥ a) • y = 0 := zero_of_sq (by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, n, k, hy,
        dotProduct_comm y (Jac R a *ᵥ y)]; ring)
    rw [h.pv, sub_eq_zero.1 this, neg_smul]
  have e := f (a + b) (by rw [mulVec_add, ha, hb])
  have e1 := f a ha
  have e2 := f b hb
  rw [Pol_add'] at e
  simp only [add_mulVec, mulVec_add, e1, e2, add_dotProduct, dotProduct_add, dotProduct_comm b a] at e
  linear_combination (norm := module) e
end pol4
end

section
open Matrix
section first
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → ι → ι → ι → ℝ}

/-- First-order conditions at a path x - w - y force the value to be zero or one. -/
lemma Cur.crit (h : Cur R) {w x y : ι → ℝ} {c : ℝ} (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (xy : x ⬝ᵥ y = 0) (xw : x ⬝ᵥ w = 0) (yw : y ⬝ᵥ w = 0) (wx : Jac R w *ᵥ x = x) (wy : Jac R w *ᵥ y = y)
    (hc : (Jac R x *ᵥ y) ⬝ᵥ y = c) (hu : Jac R w *ᵥ (Jac R y *ᵥ x) = c • x) (hv : Jac R w *ᵥ (Jac R x *ᵥ y) = c • y)
    (hT : ∀ s, s ⬝ᵥ w = 0 → (Jac R y *ᵥ x) ⬝ᵥ (Pol R w s *ᵥ x) + (Jac R x *ᵥ y) ⬝ᵥ (Pol R w s *ᵥ y) = 0) :
    c = 0 ∨ c = 1 := by
  have wx0 : w ⬝ᵥ x = 0 := by rw [dotProduct_comm, xw]
  have wy0 : w ⬝ᵥ y = 0 := by rw [dotProduct_comm, yw]
  have yx : y ⬝ᵥ x = 0 := by rw [dotProduct_comm, xy]
  have xw1 : Jac R x *ᵥ w = w := h.one_of hx (by rw [h.ks, wx, hx, hw])
  have yw1 : Jac R y *ᵥ w = w := h.one_of hy (by rw [h.ks, wy, hy, hw])
  have hc' : (Jac R y *ᵥ x) ⬝ᵥ x = c := by rw [h.ks, hc]
  obtain ⟨u, eu⟩ : ∃ u, u = Jac R y *ᵥ x := ⟨_, rfl⟩
  obtain ⟨v, ev⟩ : ∃ v, v = Jac R x *ᵥ y := ⟨_, rfl⟩
  have yu : Jac R y *ᵥ u = u := by rw [eu, h.jj hy]
  have xv : Jac R x *ᵥ v = v := by rw [ev, h.jj hx]
  have uy : u ⬝ᵥ y = 0 := by rw [eu, sd (h.sy y), h.zr, dotProduct_zero]
  have vx : v ⬝ᵥ x = 0 := by rw [ev, sd (h.sy x), h.zr, dotProduct_zero]
  have uw : u ⬝ᵥ w = 0 := by rw [eu, sd (h.sy y), yw1, xw]
  have vw : v ⬝ᵥ w = 0 := by rw [ev, sd (h.sy x), xw1, yw]
  have uu : u ⬝ᵥ u = c := by rw [eu, h.val hy, hc']
  have vv : v ⬝ᵥ v = c := by rw [ev, h.val hx, hc]
  rw [← eu] at hc' hu hT; rw [← ev] at hc hv; simp only [← ev] at hT
  have pxy : Pol R x y *ᵥ w = 0 := zero_of_sq (by
    have := h.n1 xy w
    rw [xw1, yw1, hx, hy, hw] at this; linarith)
  have uv : u ⬝ᵥ v = 0 := by
    have e := congrArg (fun M => (M *ᵥ x) ⬝ᵥ y) (polar_facts h.sq x y xy).2
    simp only [add_mulVec, ← mulVec_mulVec, smul_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul, h.zr, hx, hy,
      mulVec_zero, zero_dotProduct] at e
    rw [sd (h.psy x y), h.pu, h.pv, sd (h.sy x) (Jac R y *ᵥ x), ← eu, ← ev, uy] at e
    simp only [neg_dotProduct, dotProduct_neg, neg_neg] at e
    rw [dotProduct_comm v u] at e
    linarith
  obtain ⟨n, en⟩ : ∃ n, n = u - c • x := ⟨_, rfl⟩
  obtain ⟨m, em⟩ : ∃ m, m = v - c • y := ⟨_, rfl⟩
  have xn : x ⬝ᵥ n = 0 := by rw [en, dotProduct_sub, dotProduct_smul, hx, dotProduct_comm, hc']; simp
  have ym : y ⬝ᵥ m = 0 := by rw [em, dotProduct_sub, dotProduct_smul, hy, dotProduct_comm, hc]; simp
  have yn : y ⬝ᵥ n = 0 := by rw [en, dotProduct_sub, dotProduct_smul, yx, dotProduct_comm, uy]; simp
  have xm : x ⬝ᵥ m = 0 := by rw [em, dotProduct_sub, dotProduct_smul, xy, dotProduct_comm, vx]; simp
  have nm : n ⬝ᵥ m = 0 := by
    rw [en, em]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, uv, uy, xy,
      dotProduct_comm x v, vx]; ring
  have nn' : n ⬝ᵥ n = c - c * c := by
    rw [en]; simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, uu, hc', hx,
      dotProduct_comm x u]; ring
  have mm' : m ⬝ᵥ m = c - c * c := by
    rw [em]; simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, vv, hc, hy,
      dotProduct_comm y v]; ring
  have wn : Jac R w *ᵥ n = 0 := by rw [en, mulVec_sub, mulVec_smul, hu, wx, sub_self]
  have wm : Jac R w *ᵥ m = 0 := by rw [em, mulVec_sub, mulVec_smul, hv, wy, sub_self]
  have kz : ∀ n, Jac R w *ᵥ n = 0 → Jac R n *ᵥ w = 0 := by
    intro n hn
    refine zero_of_sq ?_
    rw [← sd (h.sy n), mulVec_mulVec, h.sq, smul_mulVec, smul_dotProduct, h.ks, hn]; simp
  have nw := kz n wn
  have mw := kz m wm
  -- norms
  have N : ∀ a n, a ⬝ᵥ a = 1 → Jac R a *ᵥ w = w → a ⬝ᵥ n = 0 → Jac R n *ᵥ w = 0 →
      (Pol R a n *ᵥ w) ⬝ᵥ (Pol R a n *ᵥ w) = n ⬝ᵥ n := by
    intro a n ha haw han hn
    have := h.n1 han w
    rw [haw, hn, ha, hw] at this; simpa using this
  have Z : Pol R x n *ᵥ w + Pol R y m *ᵥ w = 0 := by
    obtain ⟨z, ez⟩ : ∃ z, z = Pol R x n *ᵥ w + Pol R y m *ᵥ w := ⟨_, rfl⟩
    have a1 : (Pol R x n *ᵥ w) ⬝ᵥ w = 0 := by
      rw [h.dd, wx, xn, mul_zero]
    have a2 : (Pol R y m *ᵥ w) ⬝ᵥ w = 0 := by
      rw [h.dd, wy, ym, mul_zero]
    have zw : z ⬝ᵥ w = 0 := by rw [ez, add_dotProduct, a1, a2, add_zero]
    have t := hT z zw
    have b1 : ∀ x, Jac R w *ᵥ x = x → x ⬝ᵥ x = 1 → (Pol R w z *ᵥ x) ⬝ᵥ x = 0 := by
      intro x hx1 hx2
      have : Jac R x *ᵥ w = w := h.one_of hx2 (by rw [h.ks, hx1, hx2, hw])
      rw [h.dd, this, dotProduct_comm, zw, mul_zero]
    have c1 : (Pol R x n *ᵥ w) ⬝ᵥ z = u ⬝ᵥ (Pol R w z *ᵥ x) := by
      rw [h.ps, en, dotProduct_sub, dotProduct_smul, b1 x wx hx, dotProduct_comm]; simp
    have c2 : (Pol R y m *ᵥ w) ⬝ᵥ z = v ⬝ᵥ (Pol R w z *ᵥ y) := by
      rw [h.ps, em, dotProduct_sub, dotProduct_smul, b1 y wy hy, dotProduct_comm]; simp
    rw [← ez]
    refine zero_of_sq ?_
    conv_lhs => rw [ez]
    rw [add_dotProduct, ← ez, c1, c2, t]
  have Q := h.n4 xn xy xm (by rw [dotProduct_comm, yn]) nm ym w
  rw [pxy, zero_dotProduct, add_zero, eq_neg_of_add_eq_zero_left Z, neg_dotProduct, N y m hy yw1 ym mw, mm',
    Pol_comm R n y] at Q
  have D : Pol R x m *ᵥ w - Pol R y n *ᵥ w = 0 := zero_of_sq (by
    simp only [sub_dotProduct, dotProduct_sub, N x m hx xw1 xm mw, N y n hy yw1 yn nw, nn', mm',
      dotProduct_comm (Pol R y n *ᵥ w)]
    linarith)
  -- the part in the kernel of J(w)
  have cy := h.cyc x y w
  rw [pxy, zero_add] at cy
  -- cy : Pol w y x + Pol x w y = 0
  obtain ⟨F, -⟩ := polar_facts h.sq w x wx0
  obtain ⟨F', -⟩ := polar_facts h.sq w y wy0
  rw [hw, one_smul] at F F'
  have E1 : Pol R x m *ᵥ w = -(c • (Pol R w x *ᵥ y) + Pol R w x *ᵥ m) := by
    have s := h.sk hx xw1 xv
    rw [dotProduct_comm w v, vw] at s
    have e : Pol R x m *ᵥ w = Pol R x v *ᵥ w := by
      rw [em, sub_eq_add_neg, Pol_add', ← neg_smul, Pol_smul', add_mulVec, smul_mulVec, pxy]; simp
    have e2 : Pol R x w *ᵥ v = c • (Pol R w x *ᵥ y) + Pol R w x *ᵥ m := by
      rw [Pol_comm R x w, em, mulVec_sub, mulVec_smul]; abel
    rw [e, ← e2]
    linear_combination (norm := module) s
  have E2 : Pol R y n *ᵥ w = -(c • (Pol R w y *ᵥ x) + Pol R w y *ᵥ n) := by
    have s := h.sk hy yw1 yu
    rw [dotProduct_comm w u, uw] at s
    have e : Pol R y n *ᵥ w = Pol R y u *ᵥ w := by
      rw [en, sub_eq_add_neg, Pol_add', ← neg_smul, Pol_smul', add_mulVec, smul_mulVec, Pol_comm R y x, pxy]; simp
    have e2 : Pol R y w *ᵥ u = c • (Pol R w y *ᵥ x) + Pol R w y *ᵥ n := by
      rw [Pol_comm R y w, en, mulVec_sub, mulVec_smul]; abel
    rw [e, ← e2]
    linear_combination (norm := module) s
  have G1 : Jac R w *ᵥ (Pol R w x *ᵥ m) = Pol R w x *ᵥ m := by
    have := congrArg (fun M => M *ᵥ m) F
    simpa only [add_mulVec, ← mulVec_mulVec, wm, mulVec_zero, add_zero] using this
  have G2 : Jac R w *ᵥ (Pol R w y *ᵥ n) = Pol R w y *ᵥ n := by
    have := congrArg (fun M => M *ᵥ n) F'
    simpa only [add_mulVec, ← mulVec_mulVec, wn, mulVec_zero, add_zero] using this
  have G3 : Jac R w *ᵥ (Pol R w y *ᵥ x) = 0 := by
    have := congrArg (fun M => M *ᵥ x) F'
    simpa only [add_mulVec, ← mulVec_mulVec, wx, add_eq_right] using this
  rw [Pol_comm R x w] at cy
  have cy' : Pol R w x *ᵥ y = -(Pol R w y *ᵥ x) := by linear_combination (norm := module) cy
  rw [E1, E2, cy'] at D
  have D2 := congrArg (fun z => Jac R w *ᵥ z) D
  simp only [mulVec_sub, mulVec_neg, mulVec_add, mulVec_smul, G1, G2, G3, mulVec_zero] at D2
  have D3 : c • (Pol R w y *ᵥ x) = 0 := by linear_combination (norm := module) (1/2 : ℝ) • D - (1/2 : ℝ) • D2
  have L : (Pol R w y *ᵥ x) ⬝ᵥ (Pol R w y *ᵥ x) = 1 - c := by
    have := h.n1 wy0 x
    rw [wx, hw, hy, ← eu, dotProduct_comm x u, hc', hx] at this; linarith
  rcases smul_eq_zero.1 D3 with q | q
  · exact Or.inl q
  · right
    rw [q, zero_dotProduct] at L; linarith
end first
end

section
open Matrix
section flat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → ι → ι → ι → ℝ}

/-- All images are flat. -/
def Fl (R : ι → ι → ι → ι → ℝ) : Prop := ∀ w a b : ι → ℝ, Jac R (Jac R w *ᵥ a) *ᵥ (Jac R w *ᵥ b) = 0

lemma Fl.zz (hF : Fl R) {w a b : ι → ℝ} (ha : Jac R w *ᵥ a = a) (hb : Jac R w *ᵥ b = b) : Jac R a *ᵥ b = 0 := by
  have := hF w a b; rwa [ha, hb] at this

/-- First-order form of flatness. -/
lemma Fl.d1 (hF : Fl R) {w x y : ι → ℝ} (wx : Jac R w *ᵥ x = x) (wy : Jac R w *ᵥ y = y) (s : ι → ℝ) :
    Jac R y *ᵥ (Pol R w s *ᵥ x) + Pol R y (Pol R w s *ᵥ y) *ᵥ x = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, g = Jac R y *ᵥ (Pol R w s *ᵥ x) + Pol R y (Pol R w s *ᵥ y) *ᵥ x := ⟨_, rfl⟩
  obtain ⟨G, cG, e⟩ := expand (R := R) y x g (Pol R w s *ᵥ y) (Pol R w s *ᵥ x) 0 (Jac R s *ᵥ y) (Jac R s *ᵥ x) 0
  have key := lin0G (A := g ⬝ᵥ g) cG fun t => by
    have z := hF (w + t • s) y x
    rw [Jac_add] at z
    simp only [add_mulVec, smul_mulVec, wx, wy] at z
    have := e t
    rw [z, hF.zz wy wx] at this
    simp only [zero_dotProduct, dotProduct_zero, smul_zero, add_zero, zero_add] at this
    have h2 : g ⬝ᵥ g = (Jac R y *ᵥ (Pol R w s *ᵥ x)) ⬝ᵥ g + (Pol R y (Pol R w s *ᵥ y) *ᵥ x) ⬝ᵥ g := by
      conv_lhs => rw [hg]
      rw [add_dotProduct, ← hg]
    rw [h2]; linarith
  rw [← hg]; exact zero_of_sq key

lemma Cur.move' (h : Cur R) (hF : Fl R) {w x y p : ι → ℝ} (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (xy : x ⬝ᵥ y = 0) (xw : x ⬝ᵥ w = 0) (yw : y ⬝ᵥ w = 0) (wx : Jac R w *ᵥ x = x) (wy : Jac R w *ᵥ y = y)
    (hp : p ⬝ᵥ p = 1) (pw : p ⬝ᵥ w = 0) (yp : Jac R y *ᵥ p = p) :
    Jac R x *ᵥ y = 0 ∧ Jac R x *ᵥ p = p := by
  have wx0 : w ⬝ᵥ x = 0 := by rw [dotProduct_comm, xw]
  have wy0 : w ⬝ᵥ y = 0 := by rw [dotProduct_comm, yw]
  have wp0 : w ⬝ᵥ p = 0 := by rw [dotProduct_comm, pw]
  have xw1 : Jac R x *ᵥ w = w := h.one_of hx (by rw [h.ks, wx, hx, hw])
  have yw1 : Jac R y *ᵥ w = w := h.one_of hy (by rw [h.ks, wy, hy, hw])
  have xy0 : Jac R x *ᵥ y = 0 := hF.zz wx wy
  have yx0 : Jac R y *ᵥ x = 0 := hF.zz wy wx
  refine ⟨xy0, ?_⟩
  have wp : Jac R w *ᵥ p = 0 := hF.zz yw1 yp
  have wj : Jac R w *ᵥ (Jac R x *ᵥ p) = 0 := hF.zz xw1 (h.jj hx p)
  have px : p ⬝ᵥ x = 0 := by rw [← yp, sd (h.sy y), yx0, dotProduct_zero]
  have py : p ⬝ᵥ y = 0 := by rw [← yp, sd (h.sy y), h.zr, dotProduct_zero]
  have wpy : Pol R w p *ᵥ y = 0 := by
    have a := h.sk hy yw1 yp
    have b := h.cyc y w p
    have b' := h.cyc w p y
    rw [wp0] at a
    rw [Pol_comm R w y] at b'
    linear_combination (norm := module) b' - a
  obtain ⟨r, hr⟩ : ∃ r, r = Pol R w p *ᵥ x := ⟨_, rfl⟩
  have yr : Jac R y *ᵥ r = 0 := by
    have := hF.d1 wx wy p
    have P0 : Pol R y 0 = 0 := by have := Pol_smul' R 0 y 0; simpa using this
    rw [wpy, P0, zero_mulVec, add_zero] at this
    rw [hr, this]
  have rx : r ⬝ᵥ x = 0 := by rw [hr, h.dd, xw1, wp0, mul_zero]
  have rw0 : r ⬝ᵥ w = 0 := by rw [hr, sd (h.psy w p), h.pu, wp]; simp
  have rp : r ⬝ᵥ p = 0 := by rw [← yp, ← sd (h.sy y), yr, zero_dotProduct]
  have rr : r ⬝ᵥ r = 1 - (Jac R p *ᵥ x) ⬝ᵥ x := by
    have := h.n1 wp0 x
    rw [← hr, wx, hw, hp, hx, dotProduct_comm x (Jac R p *ᵥ x)] at this; linarith
  have wxr : Pol R w x *ᵥ r = 0 := by
    have e := congrArg (fun M => M *ᵥ x) (h.m2 wp0 wx0 px)
    simp only [add_mulVec, ← mulVec_mulVec, smul_mulVec, h.pv, wx, xw1, mulVec_neg, h.pu, wp, wj, ← hr, hw] at e
    linear_combination (norm := module) e
  have gp : (Pol R w r *ᵥ x) ⬝ᵥ p = -(r ⬝ᵥ r) := by
    have e := congrArg (fun v => v ⬝ᵥ p) (h.cyc w r x)
    simp only [add_dotProduct, zero_dotProduct, wxr] at e
    rw [h.ps x r w p, ← hr] at e
    linarith
  have A1 : (Pol R y (Pol R w r *ᵥ y) *ᵥ x) ⬝ᵥ p = r ⬝ᵥ r := by
    have e := congrArg (fun v => v ⬝ᵥ p) (hF.d1 wx wy r)
    simp only [add_dotProduct, zero_dotProduct] at e
    rw [sd (h.sy y), yp, gp] at e
    linarith
  obtain ⟨s, hs⟩ : ∃ s, s = Pol R w x *ᵥ y := ⟨_, rfl⟩
  have pxy : Pol R x y *ᵥ w = 0 := zero_of_sq (by
    have := h.n1 xy w
    rw [xw1, yw1, hx, hy, hw] at this; linarith)
  have hs' : s = -(Pol R w y *ᵥ x) := by
    have e := h.cyc x y w
    rw [pxy, zero_add, Pol_comm R x w, ← hs] at e
    linear_combination (norm := module) e
  obtain ⟨F, -⟩ := polar_facts h.sq y w yw
  have ry : r ⬝ᵥ y = 0 := by rw [hr, sd (h.psy w p), wpy, dotProduct_zero]
  obtain ⟨F', -⟩ := polar_facts h.sq y r (by rw [dotProduct_comm, ry])
  rw [hy, one_smul] at F F'
  have ys : Jac R y *ᵥ s = s := by
    have e := congrArg (fun M => M *ᵥ x) F
    simp only [add_mulVec, ← mulVec_mulVec, yx0, mulVec_zero, add_zero] at e
    rw [hs', mulVec_neg, Pol_comm R w y, e]
  have yrp : Jac R y *ᵥ (Pol R r y *ᵥ p) = 0 := by
    have e := congrArg (fun M => M *ᵥ p) F'
    simp only [add_mulVec, ← mulVec_mulVec, yp, add_eq_right] at e
    rw [Pol_comm R r y, e]
  have wys : Pol R w y *ᵥ s = -x := by
    have e := congrArg (fun M => M *ᵥ x) (polar_facts h.sq w y wy0).2
    simp only [add_mulVec, ← mulVec_mulVec, smul_mulVec, yx0, wx, mulVec_zero, hw, hy, one_smul, add_zero, zero_add] at e
    rw [hs', mulVec_neg, e]
  have ps0 : Jac R p *ᵥ s = 0 := hF.zz yp ys
  have ws0 : Jac R w *ᵥ s = 0 := hF.zz yw1 ys
  have pws : Pol R p w *ᵥ s = 0 := zero_of_sq (by
    have := h.n1 pw s
    rw [ps0, ws0] at this; simpa using this)
  have B1 : s ⬝ᵥ (Pol R y p *ᵥ r) = -(r ⬝ᵥ r) := by
    have e := congrArg (fun M => (M *ᵥ s) ⬝ᵥ x) (h.m2 pw py wy0)
    simp only [add_mulVec, ← mulVec_mulVec, smul_mulVec, ps0, pws, wys, mulVec_zero, mulVec_neg, add_dotProduct,
      neg_dotProduct, zero_dotProduct, hp, one_smul, hx] at e
    rw [sd (h.psy p w), Pol_comm R p w, ← hr] at e
    rw [← sd (h.psy y p), Pol_comm R y p, rr]
    linarith
  have B2 : s ⬝ᵥ (Pol R r p *ᵥ y) = r ⬝ᵥ r := by
    have e := congrArg (fun v => s ⬝ᵥ v) (h.cyc r p y)
    simp only [dotProduct_add, dotProduct_zero] at e
    have z : s ⬝ᵥ (Pol R r y *ᵥ p) = 0 := by rw [← ys, sd (h.sy y), yrp, dotProduct_zero]
    rw [B1, z] at e; linarith
  have C := h.n4 (a := w) (b := r) (c := x) (d := p) (by rw [dotProduct_comm, rw0]) wx0 wp0 rx rp (by rw [dotProduct_comm, px]) y
  rw [wpy, zero_dotProduct, ← hs, B2] at C
  rw [h.ps, dotProduct_comm] at A1
  have r0 : r ⬝ᵥ r = 0 := by linarith
  exact h.one_of hx (by rw [h.ks, hp]; linarith)
end flat
end

section
open Matrix
section caseA2
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → ι → ι → ι → ℝ}

lemma half (h : Cur R) (hF : Fl R) {w x y : ι → ℝ} (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (xy : x ⬝ᵥ y = 0) (xw : x ⬝ᵥ w = 0) (yw : y ⬝ᵥ w = 0) (wx : Jac R w *ᵥ x = x) (wy : Jac R w *ᵥ y = y) :
    Jac R x * Jac R y = Jac R y := by
  have xw1 : Jac R x *ᵥ w = w := h.one_of hx (by rw [h.ks, wx, hx, hw])
  have yw1 : Jac R y *ᵥ w = w := h.one_of hy (by rw [h.ks, wy, hy, hw])
  have main : ∀ v, Jac R x *ᵥ (Jac R y *ᵥ v) = Jac R y *ᵥ v := by
    intro v
    obtain ⟨z, hz⟩ : ∃ z, z = Jac R y *ᵥ v := ⟨_, rfl⟩
    rw [← hz]
    have yz : Jac R y *ᵥ z = z := by rw [hz, h.jj hy]
    obtain ⟨p, hp⟩ : ∃ p, p = z - (z ⬝ᵥ w) • w := ⟨_, rfl⟩
    have yp : Jac R y *ᵥ p = p := by rw [hp, mulVec_sub, mulVec_smul, yz, yw1]
    have pw : p ⬝ᵥ w = 0 := by rw [hp, sub_dotProduct, smul_dotProduct, hw]; simp
    have xp : Jac R x *ᵥ p = p := by
      by_cases h0 : p = 0
      · rw [h0, mulVec_zero]
      · obtain ⟨r, r0, hr⟩ := scale h0
        have := (h.move' hF hw hx hy xy xw yw wx wy hr (by rw [smul_dotProduct, pw, smul_zero])
          (by rw [mulVec_smul, yp])).2
        rw [mulVec_smul] at this
        exact smul_right_injective _ r0 this
    have : z = p + (z ⬝ᵥ w) • w := by rw [hp]; abel
    rw [this, mulVec_add, mulVec_smul, xp, xw1]
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, main]

lemma same (h : Cur R) (hF : Fl R) {w x y : ι → ℝ} (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (xy : x ⬝ᵥ y = 0) (xw : x ⬝ᵥ w = 0) (yw : y ⬝ᵥ w = 0) (wx : Jac R w *ᵥ x = x) (wy : Jac R w *ᵥ y = y) :
    Jac R x = Jac R y := by
  have e1 := half h hF hw hx hy xy xw yw wx wy
  have e2 := half h hF hw hy hx (by rw [dotProduct_comm, xy]) yw xw wy wx
  have e3 := congrArg transpose e2
  rw [transpose_mul, h.sy, h.sy] at e3
  rw [← e1, e3]

lemma fix_ex (h : Cur R) {w : ι → ℝ} (hw : w ⬝ᵥ w = 1) : ∃ x, x ⬝ᵥ x = 1 ∧ Jac R w *ᵥ x = x ∧ x ⬝ᵥ w = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, Jac R w *ᵥ Pi.single i 1 ≠ 0 := by
    by_contra hn
    push Not at hn
    have : Jac R w = 0 := by
      ext l i
      have := congrFun (hn i) l
      simpa using this
    have t := h.tr w hw
    rw [this] at t
    simp at t
  obtain ⟨r, r0, hr⟩ := scale hi
  have f : Jac R w *ᵥ (r • (Jac R w *ᵥ Pi.single i 1)) = r • (Jac R w *ᵥ Pi.single i 1) := by
    rw [mulVec_smul, h.jj hw]
  exact ⟨_, hr, f, by rw [← f, sd (h.sy w), h.zr, dotProduct_zero]⟩

/-- Operators that vanish on the unit vectors of the image orthogonal to one fixed vector. -/
lemma kill (h : Cur R) {w x : ι → ℝ} (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1) (wx : Jac R w *ᵥ x = x)
    {C : Matrix ι ι ℝ} (Cx : C *ᵥ x = 0)
    (hC : ∀ z, z ⬝ᵥ z = 1 → z ⬝ᵥ x = 0 → Jac R w *ᵥ z = z → C *ᵥ z = 0) (v : ι → ℝ) :
    C *ᵥ (Jac R w *ᵥ v) = 0 := by
  obtain ⟨z, hz⟩ : ∃ z, z = Jac R w *ᵥ v := ⟨_, rfl⟩
  rw [← hz]
  have yz : Jac R w *ᵥ z = z := by rw [hz, h.jj hw]
  obtain ⟨p, hp⟩ : ∃ p, p = z - (z ⬝ᵥ x) • x := ⟨_, rfl⟩
  have yp : Jac R w *ᵥ p = p := by rw [hp, mulVec_sub, mulVec_smul, yz, wx]
  have pw : p ⬝ᵥ x = 0 := by rw [hp, sub_dotProduct, smul_dotProduct, hx]; simp
  have Cp : C *ᵥ p = 0 := by
    by_cases h0 : p = 0
    · rw [h0, mulVec_zero]
    · obtain ⟨r, r0, hr⟩ := scale h0
      have := hC _ hr (by rw [smul_dotProduct, pw, smul_zero]) (by rw [mulVec_smul, yp])
      rw [mulVec_smul] at this
      exact (smul_eq_zero.1 this).resolve_left r0
  have : z = p + (z ⬝ᵥ x) • x := by rw [hp]; abel
  rw [this, mulVec_add, mulVec_smul, Cp, Cx]; simp

lemma tr_sum (M : Matrix ι ι ℝ) : M.trace = ∑ i, (M *ᵥ Pi.single i 1) ⬝ᵥ Pi.single i 1 := by
  simp [Matrix.trace]

/-- Not all images are flat. -/
theorem not_flat (h : Cur R) (hc : Fintype.card ι = 16) : ¬ Fl R := by
  intro hF
  haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨w, hw⟩ : ∃ w : ι → ℝ, w ⬝ᵥ w = 1 := ⟨Pi.single (Classical.arbitrary ι) 1, by simp⟩
  obtain ⟨x, hx, wx, xw⟩ := fix_ex h hw
  have wx' : w ⬝ᵥ x = 0 := by rw [dotProduct_comm, xw]
  have xw1 : Jac R x *ᵥ w = w := h.one_of hx (by rw [h.ks, wx, hx, hw])
  have zw : ∀ z, Jac R w *ᵥ z = z → z ⬝ᵥ w = 0 := fun z e => by rw [← e, sd (h.sy w), h.zr, dotProduct_zero]
  have zx : ∀ z, Jac R x *ᵥ z = z → z ⬝ᵥ x = 0 := fun z e => by rw [← e, sd (h.sy x), h.zr, dotProduct_zero]
  have J1 : ∀ z, z ⬝ᵥ z = 1 → z ⬝ᵥ x = 0 → Jac R w *ᵥ z = z → Jac R z = Jac R x := fun z hz zx' wz =>
    same h hF hw hz hx zx' (zw z wz) xw wz wx
  have J2 : ∀ z, z ⬝ᵥ z = 1 → z ⬝ᵥ w = 0 → Jac R x *ᵥ z = z → Jac R z = Jac R w := fun z hz zw' xz =>
    same h hF hx hz hw zw' (zx z xz) wx' xz xw1
  have XW : ∀ v, Jac R x *ᵥ (Jac R w *ᵥ v) = 0 := kill h hw hx wx (h.zr x) fun z hz z1 wz => by
    rw [← J1 z hz z1 wz, h.zr]
  have WX : ∀ v, Jac R w *ᵥ (Jac R x *ᵥ v) = 0 := kill h hx hw xw1 (h.zr w) fun z hz z1 xz => by
    rw [← J2 z hz z1 xz, h.zr]
  have hD : (1 - Jac R w - Jac R x).trace = 2 := by
    rw [trace_sub, trace_sub, h.tr w hw, h.tr x hx, trace_one, hc]; norm_num
  obtain ⟨i, hi⟩ : ∃ i, (1 - Jac R w - Jac R x) *ᵥ Pi.single i 1 ≠ 0 := by
    by_contra hn
    push Not at hn
    rw [tr_sum] at hD
    simp only [hn, zero_dotProduct, Finset.sum_const_zero] at hD
    norm_num at hD
  obtain ⟨r, r0, hr⟩ := scale hi
  obtain ⟨c, hc'⟩ : ∃ c, c = r • ((1 - Jac R w - Jac R x) *ᵥ Pi.single i 1) := ⟨_, rfl⟩
  rw [← hc'] at hr
  have wc : Jac R w *ᵥ c = 0 := by
    rw [hc', mulVec_smul]; simp only [sub_mulVec, one_mulVec, mulVec_sub, h.jj hw, WX]; simp
  have xc : Jac R x *ᵥ c = 0 := by
    rw [hc', mulVec_smul]; simp only [sub_mulVec, one_mulVec, mulVec_sub, h.jj hx, XW]; simp
  have CW : ∀ v, Jac R c *ᵥ (Jac R w *ᵥ v) = 0 := kill h hw hx wx
    (h.zero_of hr (by rw [h.ks, xc, zero_dotProduct])) fun z hz z1 wz =>
      h.zero_of hr (by rw [h.ks, J1 z hz z1 wz, xc, zero_dotProduct])
  have CX : ∀ v, Jac R c *ᵥ (Jac R x *ᵥ v) = 0 := kill h hx hw xw1
    (h.zero_of hr (by rw [h.ks, wc, zero_dotProduct])) fun z hz z1 xz =>
      h.zero_of hr (by rw [h.ks, J2 z hz z1 xz, wc, zero_dotProduct])
  have le : ∀ v, (Jac R c *ᵥ v) ⬝ᵥ v ≤ ((1 - Jac R w - Jac R x) *ᵥ v) ⬝ᵥ v := by
    intro v
    have a := h.k1 hr (v - Jac R w *ᵥ v - Jac R x *ᵥ v)
    have a1 : (Jac R c *ᵥ v) ⬝ᵥ (Jac R w *ᵥ v) = 0 := by rw [sd (h.sy c), CW, dotProduct_zero]
    have a2 : (Jac R c *ᵥ v) ⬝ᵥ (Jac R x *ᵥ v) = 0 := by rw [sd (h.sy c), CX, dotProduct_zero]
    have a3 : (Jac R w *ᵥ v) ⬝ᵥ (Jac R x *ᵥ v) = 0 := by rw [sd (h.sy w), WX, dotProduct_zero]
    have a4 : (Jac R x *ᵥ v) ⬝ᵥ (Jac R w *ᵥ v) = 0 := by rw [sd (h.sy x), XW, dotProduct_zero]
    simp only [mulVec_sub, CW, CX, sub_zero, sub_dotProduct, dotProduct_sub, a1, a2, a3, a4, h.val hw, h.val hx,
      dotProduct_comm v (Jac R w *ᵥ v), dotProduct_comm v (Jac R x *ᵥ v)] at a
    simp only [sub_mulVec, one_mulVec, sub_dotProduct]
    linarith
  have t := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => le (Pi.single i 1)
  rw [← tr_sum, ← tr_sum, hD, h.tr c hr] at t
  norm_num at t
end caseA2
end

section
open Matrix
section eqtri
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → ι → ι → ι → ℝ}

def Tri (a b c : ι → ℝ) : Prop :=
  a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ c ⬝ᵥ c = 1 ∧ a ⬝ᵥ b = 0 ∧ a ⬝ᵥ c = 0 ∧ b ⬝ᵥ c = 0

lemma tri_compact : IsCompact {p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) | Tri p.1 p.2.1 p.2.2} := by
  have c : ∀ f g : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) → ι → ℝ, Continuous f → Continuous g → Continuous fun p => f p ⬝ᵥ g p :=
    fun f g hf hg => by simp only [dotProduct]; fun_prop
  have f1 : Continuous fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => p.1 := by fun_prop
  have f2 : Continuous fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => p.2.1 := by fun_prop
  have f3 : Continuous fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => p.2.2 := by fun_prop
  have b : ∀ a : ι → ℝ, a ⬝ᵥ a = 1 → a ∈ Set.univ.pi fun _ : ι => Set.Icc (-1 : ℝ) 1 := by
    intro a ha i _
    have := Finset.single_le_sum (f := fun i => a i * a i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
    have h2 : a i * a i ≤ 1 := this.trans (le_of_eq ha)
    constructor <;> nlinarith
  have K := isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (-1 : ℝ)) (b := 1)
  refine (K.prod (K.prod K)).of_isClosed_subset ?_ fun p hp => ⟨b _ hp.1, b _ hp.2.1, b _ hp.2.2.1⟩
  simp only [Tri]
  exact (isClosed_eq (c _ _ f1 f1) continuous_const).inter ((isClosed_eq (c _ _ f2 f2) continuous_const).inter
    ((isClosed_eq (c _ _ f3 f3) continuous_const).inter ((isClosed_eq (c _ _ f1 f2) continuous_const).inter
      ((isClosed_eq (c _ _ f1 f3) continuous_const).inter (isClosed_eq (c _ _ f2 f3) continuous_const)))))

end eqtri
end

section
open Matrix
section fin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → ι → ι → ι → ℝ}

/-- The bound for paths. -/
def Pb (R : ι → ι → ι → ι → ℝ) (c : ℝ) : Prop :=
  ∀ w x y : ι → ℝ, Tri w x y → Jac R w *ᵥ x = x → Jac R w *ᵥ y = y → (Jac R x *ᵥ y) ⬝ᵥ y ≤ c

lemma Pb.gen1 (h : Cur R) {c : ℝ} (hP : Pb R c) {w a b : ι → ℝ} (hw : w ⬝ᵥ w = 1) (wa : Jac R w *ᵥ a = a)
    (wb : Jac R w *ᵥ b = b) : (Jac R b *ᵥ a) ⬝ᵥ a ≤ c * ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2) := by
  rw [h.ks]
  have orth : ∀ z, Jac R w *ᵥ z = z → w ⬝ᵥ z = 0 := fun z e => by
    rw [dotProduct_comm, ← e, sd (h.sy w), h.zr, dotProduct_zero]
  by_cases a0 : a = 0
  · subst a0
    have := h.ks 0 b
    rw [this]; simp
  obtain ⟨r, r0, hr⟩ := scale a0
  have hr' : r ^ 2 * (a ⬝ᵥ a) = 1 := by
    rw [← hr, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨d, hd⟩ : ∃ d, d = b - (r ^ 2 * (a ⬝ᵥ b)) • a := ⟨_, rfl⟩
  have ad : a ⬝ᵥ d = 0 := by
    rw [hd, dotProduct_sub, dotProduct_smul, smul_eq_mul]; linear_combination (-(a ⬝ᵥ b)) * hr'
  have bd : b = d + (r ^ 2 * (a ⬝ᵥ b)) • a := by rw [hd]; abel
  have wd : Jac R w *ᵥ d = d := by rw [hd, mulVec_sub, mulVec_smul, wa, wb]
  have e1 : (Jac R a *ᵥ b) ⬝ᵥ b = (Jac R a *ᵥ d) ⬝ᵥ d := by
    have : (Jac R a *ᵥ d) ⬝ᵥ a = 0 := by rw [sd (h.sy a), h.zr, dotProduct_zero]
    conv_lhs => rw [bd]
    simp only [mulVec_add, mulVec_smul, h.zr, smul_zero, add_zero, dotProduct_add, dotProduct_smul, this]
  have e2 : (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 = (a ⬝ᵥ a) * (d ⬝ᵥ d) := by
    have : d ⬝ᵥ d = b ⬝ᵥ b - r ^ 2 * (a ⬝ᵥ b) ^ 2 := by
      conv_lhs => rw [hd]
      rw [sub_dotProduct, smul_dotProduct, ← hd, ad, hd, dotProduct_sub, dotProduct_smul, dotProduct_comm b a]
      simp only [smul_eq_mul]; ring
    rw [this]; linear_combination (a ⬝ᵥ b) ^ 2 * hr'
  rw [e1, e2]
  by_cases d0 : d = 0
  · rw [d0]; simp
  obtain ⟨q, q0, hq⟩ := scale d0
  have hq' : q ^ 2 * (d ⬝ᵥ d) = 1 := by
    rw [← hq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have k := hP w (r • a) (q • d) ⟨hw, hr, hq, by rw [dotProduct_smul, orth a wa, smul_zero],
    by rw [dotProduct_smul, orth d wd, smul_zero], by rw [smul_dotProduct, dotProduct_smul, ad]; simp⟩
    (by rw [mulVec_smul, wa]) (by rw [mulVec_smul, wd])
  simp only [Jac_smul, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at k
  have t := mul_le_mul_of_nonneg_right k (mul_nonneg (nn a) (nn d))
  refine le_trans (le_of_eq ?_) t
  generalize (Jac R a *ᵥ d) ⬝ᵥ d = o
  linear_combination (-o * (q ^ 2 * (d ⬝ᵥ d))) * hr' - o * hq'

lemma Pb.gen (h : Cur R) {c : ℝ} (hP : Pb R c) {w : ι → ℝ} (hw : w ≠ 0) (a0 b0 : ι → ℝ) :
    (Jac R (Jac R w *ᵥ b0) *ᵥ (Jac R w *ᵥ a0)) ⬝ᵥ (Jac R w *ᵥ a0) ≤
      c * (((Jac R w *ᵥ a0) ⬝ᵥ (Jac R w *ᵥ a0)) * ((Jac R w *ᵥ b0) ⬝ᵥ (Jac R w *ᵥ b0)) -
        ((Jac R w *ᵥ a0) ⬝ᵥ (Jac R w *ᵥ b0)) ^ 2) := by
  obtain ⟨r, r0, hr⟩ := scale hw
  have hr' : r * r * (w ⬝ᵥ w) = 1 := by
    rw [← hr, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have f : ∀ v, Jac R (r • w) *ᵥ (Jac R w *ᵥ v) = Jac R w *ᵥ v := fun v => by
    rw [Jac_smul, smul_mulVec, mulVec_mulVec, h.sq, smul_mulVec, smul_smul, hr', one_smul]
  exact hP.gen1 h hr (f a0) (f b0)

/-- First variation inside one image. -/
lemma Pb.v1 (h : Cur R) {c : ℝ} (hP : Pb R c) {w x y : ι → ℝ} (T : Tri w x y) (wx : Jac R w *ᵥ x = x)
    (wy : Jac R w *ᵥ y = y) (e : (Jac R y *ᵥ x) ⬝ᵥ x = c) : Jac R w *ᵥ (Jac R y *ᵥ x) = c • x := by
  obtain ⟨hw, hx, hy, wx0, wy0, xy⟩ := T
  obtain ⟨z, hz⟩ : ∃ z, z = Jac R w *ᵥ (Jac R y *ᵥ x) - c • x := ⟨_, rfl⟩
  have wz : Jac R w *ᵥ z = z := by rw [hz, mulVec_sub, mulVec_smul, h.jj hw, wx]
  have key := lin0G (A := 2 * ((Jac R y *ᵥ x) ⬝ᵥ z - c * (x ⬝ᵥ z)))
    (G := fun _ => (Jac R y *ᵥ z) ⬝ᵥ z - c * (z ⬝ᵥ z - (z ⬝ᵥ y) ^ 2)) continuous_const fun t => by
    have k := hP.gen1 h (a := x + t • z) hw (by rw [mulVec_add, mulVec_smul, wx, wz]) wy
    have s : (Jac R y *ᵥ z) ⬝ᵥ x = (Jac R y *ᵥ x) ⬝ᵥ z := by rw [sd (h.sy y), dotProduct_comm]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      s, e, hx, hy, xy, dotProduct_comm z x] at k
    linarith
  have zz : z ⬝ᵥ z = (Jac R y *ᵥ x) ⬝ᵥ z - c * (x ⬝ᵥ z) := by
    have q := congrArg (fun v => v ⬝ᵥ z) hz
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul] at q
    rw [sd (h.sy w), wz] at q
    exact q
  exact sub_eq_zero.1 (hz.symm.trans (zero_of_sq (by rw [zz]; linarith)))

/-- First variation of the middle vector. -/
lemma Pb.v2 (h : Cur R) {c : ℝ} (hP : Pb R c) {w x y : ι → ℝ} (T : Tri w x y) (wx : Jac R w *ᵥ x = x)
    (wy : Jac R w *ᵥ y = y) (e : (Jac R y *ᵥ x) ⬝ᵥ x = c) (s : ι → ℝ) (sw : s ⬝ᵥ w = 0) :
    (Jac R y *ᵥ x) ⬝ᵥ (Pol R w s *ᵥ x) + (Jac R x *ᵥ y) ⬝ᵥ (Pol R w s *ᵥ y) = 0 := by
  obtain ⟨hw, hx, hy, wx0, wy0, xy⟩ := T
  have ws : w ⬝ᵥ s = 0 := by rw [dotProduct_comm, sw]
  have xw1 : Jac R x *ᵥ w = w := h.one_of hx (by rw [h.ks, wx, hx, hw])
  have yw1 : Jac R y *ᵥ w = w := h.one_of hy (by rw [h.ks, wy, hy, hw])
  obtain ⟨α, hα⟩ : ∃ α, α = Pol R w s *ᵥ x := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = Pol R w s *ᵥ y := ⟨_, rfl⟩
  obtain ⟨α', hα'⟩ : ∃ α', α' = Jac R s *ᵥ x := ⟨_, rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β', β' = Jac R s *ᵥ y := ⟨_, rfl⟩
  have xα : α ⬝ᵥ x = 0 := by rw [hα, h.dd, xw1, ws, mul_zero]
  have yβ : β ⬝ᵥ y = 0 := by rw [hβ, h.dd, yw1, ws, mul_zero]
  obtain ⟨G, cG, eG⟩ := expand (R := R) y x x β α α β' α' α'
  have key := lin0G (A := 2 * ((Jac R y *ᵥ x) ⬝ᵥ α + (Jac R x *ᵥ y) ⬝ᵥ β))
    (G := fun t => G t - c * ((α ⬝ᵥ α + 2 * (α' ⬝ᵥ x) + 2 * t * (α ⬝ᵥ α') + t ^ 2 * (α' ⬝ᵥ α')) +
      (β ⬝ᵥ β + 2 * (β' ⬝ᵥ y) + 2 * t * (β ⬝ᵥ β') + t ^ 2 * (β' ⬝ᵥ β')) +
      t ^ 2 * (α ⬝ᵥ α + 2 * (α' ⬝ᵥ x) + 2 * t * (α ⬝ᵥ α') + t ^ 2 * (α' ⬝ᵥ α')) *
        (β ⬝ᵥ β + 2 * (β' ⬝ᵥ y) + 2 * t * (β ⬝ᵥ β') + t ^ 2 * (β' ⬝ᵥ β')) -
      (x ⬝ᵥ β + α ⬝ᵥ y + t * (x ⬝ᵥ β' + α ⬝ᵥ β + α' ⬝ᵥ y) + t ^ 2 * (α ⬝ᵥ β' + α' ⬝ᵥ β) + t ^ 3 * (α' ⬝ᵥ β')) ^ 2))
    (by fun_prop) fun t => by
    have n : (w + t • s) ≠ 0 := by
      intro h0
      have := congrArg (fun v => v ⬝ᵥ w) h0
      simp only [add_dotProduct, smul_dotProduct, hw, sw, zero_dotProduct, smul_zero, add_zero] at this
      norm_num at this
    have k := hP.gen h n x y
    rw [Jac_add] at k
    simp only [add_mulVec, smul_mulVec, wx, wy, ← hα, ← hβ, ← hα', ← hβ'] at k
    rw [eG t, e] at k
    have s1 : (Jac R y *ᵥ α) ⬝ᵥ x = (Jac R y *ᵥ x) ⬝ᵥ α := by rw [sd (h.sy y), dotProduct_comm]
    rw [h.dd y β x, s1] at k
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hx, hy, xy, xα, yβ,
      dotProduct_comm x α, dotProduct_comm y β, dotProduct_comm x α', dotProduct_comm y β', dotProduct_comm α' α,
      dotProduct_comm β' β] at k
    linarith
  rw [← hα, ← hβ]; linarith

theorem clique3 (h : Cur R) (hc : Fintype.card ι = 16) : ∃ w x y : ι → ℝ, Tri w x y ∧ Jac R w *ᵥ x = x ∧
    Jac R w *ᵥ y = y ∧ Jac R x *ᵥ y = y := by
  -- a path with a positive value
  obtain ⟨w0, x0, y0, T0, wx0, wy0, p0⟩ : ∃ w x y : ι → ℝ, Tri w x y ∧ Jac R w *ᵥ x = x ∧ Jac R w *ᵥ y = y ∧
      0 < (Jac R x *ᵥ y) ⬝ᵥ y := by
    by_contra hn
    push Not at hn
    refine not_flat h hc fun w a b => ?_
    by_cases w0 : w = 0
    · subst w0
      have : Jac R 0 = 0 := by have := Jac_smul R 0 0; simpa using this
      simp only [this, zero_mulVec, mulVec_zero]
    have k := Pb.gen h (c := 0) (fun w x y T h1 h2 => hn w x y T h1 h2) w0 b a
    rw [zero_mul] at k
    obtain ⟨u, hu⟩ : ∃ u, u = Jac R w *ᵥ a := ⟨_, rfl⟩
    rw [← hu] at k ⊢
    by_cases u0 : u = 0
    · subst u0
      have : Jac R 0 = 0 := by have := Jac_smul R 0 0; simpa using this
      rw [this, zero_mulVec]
    obtain ⟨r, r0, hr⟩ := scale u0
    have z := h.zero_of hr (v := Jac R w *ᵥ b) (le_antisymm (by
      rw [Jac_smul, smul_mulVec, smul_dotProduct, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg r) k) (h.k0 hr _))
    rw [Jac_smul, smul_mulVec] at z
    exact (smul_eq_zero.1 z).resolve_left (mul_ne_zero r0 r0)
  have cJ : Continuous fun p : (ι → ℝ) × (ι → ℝ) => Jac R p.1 *ᵥ p.2 := by
    refine continuous_pi fun l => ?_
    simp only [Jac, mulVec, dotProduct, of_apply]
    fun_prop
  have c1 : Continuous fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => Jac R p.1 *ᵥ p.2.1 :=
    cJ.comp (f := fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => (p.1, p.2.1)) (by fun_prop)
  have c2 : Continuous fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => Jac R p.1 *ᵥ p.2.2 :=
    cJ.comp (f := fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => (p.1, p.2.2)) (by fun_prop)
  have c3 : Continuous fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => (Jac R p.2.1 *ᵥ p.2.2) ⬝ᵥ p.2.2 := by
    simp only [Jac, mulVec, dotProduct, of_apply]
    fun_prop
  have K := (tri_compact (ι := ι)).inter_right ((isClosed_eq c1 (by fun_prop : Continuous fun p :
    (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => p.2.1)).inter (isClosed_eq c2 (by fun_prop : Continuous fun p :
    (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => p.2.2)))
  obtain ⟨⟨w, x, y⟩, ⟨T, wx, wy⟩, hm⟩ := K.exists_isMaxOn ⟨(w0, x0, y0), T0, wx0, wy0⟩ c3.continuousOn
  change Tri w x y at T
  change Jac R w *ᵥ x = x at wx
  change Jac R w *ᵥ y = y at wy
  have hP : Pb R ((Jac R x *ᵥ y) ⬝ᵥ y) := fun w' x' y' T' h1 h2 => hm (a := (w', x', y')) ⟨T', h1, h2⟩
  have pos : 0 < (Jac R x *ᵥ y) ⬝ᵥ y := p0.trans_le (hP w0 x0 y0 T0 wx0 wy0)
  have T1 := T
  obtain ⟨hw, hx, hy, a1, a2, a3⟩ := T1
  have T' : Tri w y x := ⟨hw, hy, hx, a2, a1, by rw [dotProduct_comm, a3]⟩
  obtain ⟨c, ec⟩ : ∃ c, c = (Jac R x *ᵥ y) ⬝ᵥ y := ⟨_, rfl⟩
  rw [← ec] at hP pos
  have ec' : (Jac R y *ᵥ x) ⬝ᵥ x = c := by rw [h.ks, ec]
  rcases h.crit hw hx hy a3 (by rw [dotProduct_comm, a1]) (by rw [dotProduct_comm, a2]) wx wy ec.symm
    (hP.v1 h T wx wy ec') (hP.v1 h T' wy wx ec.symm) (hP.v2 h T wx wy ec') with q | q
  · linarith
  · exact ⟨w, x, y, T, wx, wy, h.one_of hx (by rw [← ec, q, hy])⟩
end fin
end

section
open Matrix
lemma o3 {a b c : Fin 16 → ℝ} (h1 : a ⬝ᵥ a = 1) (h2 : b ⬝ᵥ b = 1) (h3 : c ⬝ᵥ c = 1) (h4 : a ⬝ᵥ b = 0)
    (h5 : a ⬝ᵥ c = 0) (h6 : b ⬝ᵥ c = 0) :
    ∀ i j : Fin 3, ∑ l, (![a, b, c] : Fin 3 → Fin 16 → ℝ) i l * (![a, b, c] : Fin 3 → Fin 16 → ℝ) j l =
      if i = j then 1 else 0 := by
  intro i j
  change (![a, b, c] : Fin 3 → Fin 16 → ℝ) i ⬝ᵥ (![a, b, c] : Fin 3 → Fin 16 → ℝ) j = _
  fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4, h5, h6, dotProduct_comm b a, dotProduct_comm c a, dotProduct_comm c b]
end

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

open Matrix in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro R r1 r2 r3 hP _
  have h := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.mkCur r1 r2 r3 hP
  obtain ⟨w, x, y, ⟨h1, h2, h3, h4, h5, h6⟩, e1, e2, e3⟩ := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.clique3 h (by simp)
  have g : ∀ u v : Fin 16 → ℝ, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.Jac R u *ᵥ v = v → OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.Jac R v *ᵥ u = u :=
    fun u v hu hv e => h.one_of hv (by rw [h.ks, e, hu, hv])
  have f1 := g w x h1 h2 e1
  have f2 := g w y h1 h3 e2
  have f3 := g x y h2 h3 e3
  refine ⟨![w, x, y], OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.o3 h1 h2 h3 h4 h5 h6, fun s t hst => ?_⟩
  fin_cases s <;> fin_cases t <;>
    first | exact absurd rfl hst | exact e1 | exact e2 | exact e3 | exact f1 | exact f2 | exact f3
