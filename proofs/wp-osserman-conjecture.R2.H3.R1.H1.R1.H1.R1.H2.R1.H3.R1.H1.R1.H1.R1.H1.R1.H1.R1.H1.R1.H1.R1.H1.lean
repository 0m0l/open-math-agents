import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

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
section caseA
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → ι → ι → ι → ℝ}

lemma pol_le {a b c : ℝ} (h : ∀ t : ℝ, a * t ^ 2 + b * t ^ 3 + c * t ^ 4 ≤ 0) : a ≤ 0 := by
  by_contra hn
  push Not at hn
  have hs : ∀ t : ℝ, a * t ^ 2 + c * t ^ 4 ≤ 0 := fun t => by
    have h1 := h t
    have h2 := h (-t)
    nlinarith
  have hd : 0 < a / (|c| + 1) := by positivity
  have h1 := hs (Real.sqrt (a / (|c| + 1)))
  have h2 : Real.sqrt (a / (|c| + 1)) ^ 2 = a / (|c| + 1) := Real.sq_sqrt hd.le
  obtain ⟨s, hs'⟩ : ∃ s, s = a / (|c| + 1) := ⟨_, rfl⟩
  have h3 : Real.sqrt (a / (|c| + 1)) ^ 4 = s ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, hs']
  rw [h2, h3, ← hs'] at h1
  rw [← hs'] at hd
  have h4 : s * (|c| + 1) = a := by rw [hs']; field_simp
  have h5 : a + c * s ≤ 0 := by
    by_contra h6
    push Not at h6
    nlinarith [mul_pos hd h6]
  nlinarith [neg_abs_le c, mul_le_mul_of_nonneg_right (neg_abs_le c) hd.le]

/-- Second variation at a path x - w - y, when the value of the functional is at most two. -/
lemma Cur.move (h : Cur R) (hB : Bd R 2) {w x y p : ι → ℝ} (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (xy : x ⬝ᵥ y = 0) (xw : x ⬝ᵥ w = 0) (yw : y ⬝ᵥ w = 0) (wx : Jac R w *ᵥ x = x) (wy : Jac R w *ᵥ y = y)
    (hp : p ⬝ᵥ p = 1) (pw : p ⬝ᵥ w = 0) (yp : Jac R y *ᵥ p = p) :
    Jac R x *ᵥ y = 0 ∧ Jac R x *ᵥ p = p := by
  have kxw : (Jac R x *ᵥ w) ⬝ᵥ w = 1 := by rw [h.ks, wx, hx]
  have kyw : (Jac R y *ᵥ w) ⬝ᵥ w = 1 := by rw [h.ks, wy, hy]
  have xw1 : Jac R x *ᵥ w = w := h.one_of hx (by rw [kxw, hw])
  have yw1 : Jac R y *ᵥ w = w := h.one_of hy (by rw [kyw, hw])
  have k0 : (Jac R x *ᵥ y) ⬝ᵥ y = 0 := by
    have := hB x y w hx hy hw xy xw yw
    linarith [h.k0 hx y]
  have xy0 : Jac R x *ᵥ y = 0 := h.zero_of hx k0
  have yx0 : Jac R y *ᵥ x = 0 := h.zero_of hy (by rw [h.ks, k0])
  refine ⟨xy0, ?_⟩
  have px : p ⬝ᵥ x = 0 := by rw [← yp, sd (h.sy y), yx0, dotProduct_zero]
  have py : p ⬝ᵥ y = 0 := by rw [← yp, sd (h.sy y), h.zr, dotProduct_zero]
  obtain ⟨F1, F2⟩ := polar_facts h.sq y x (by rw [dotProduct_comm, xy])
  obtain ⟨-, G2⟩ := polar_facts h.sq x y xy
  obtain ⟨E1, -⟩ := polar_facts h.sq y p (by rw [dotProduct_comm, py])
  rw [hy, one_smul] at F1 E1
  obtain ⟨q, hq⟩ : ∃ q, q = -(Pol R x y *ᵥ p) := ⟨_, rfl⟩
  have yq : Jac R y *ᵥ q = 0 := by
    have := congrArg (fun M => M *ᵥ p) F1
    simp only [add_mulVec, ← mulVec_mulVec, yp] at this
    rw [hq, mulVec_neg, Pol_comm R x y]
    simpa using this
  have qp : q ⬝ᵥ p = 0 := by rw [← yp, ← sd (h.sy y), yq, zero_dotProduct]
  have qx : q ⬝ᵥ x = 0 := by
    rw [hq, neg_dotProduct, sd (h.psy x y), h.pu, xy0]; simp
  have qy : q ⬝ᵥ y = 0 := by
    rw [hq, neg_dotProduct, sd (h.psy x y), h.pv, yx0]; simp
  have pw0 : Pol R x y *ᵥ w = 0 := by
    refine zero_of_sq ?_
    have := congrArg (fun M => (M *ᵥ w) ⬝ᵥ w) G2
    simp only [add_mulVec, ← mulVec_mulVec, xw1, yw1, smul_mulVec, hx, hy, one_smul, add_dotProduct] at this
    rw [sd (h.psy x y)] at this
    linarith
  have qw : q ⬝ᵥ w = 0 := by
    rw [hq, neg_dotProduct, sd (h.psy x y), pw0]; simp
  have z1 : Jac R y *ᵥ (Pol R y p *ᵥ x) = Pol R y p *ᵥ x := by
    have := congrArg (fun M => M *ᵥ x) E1
    simp only [add_mulVec, ← mulVec_mulVec, yx0, mulVec_zero, add_zero] at this
    exact this
  have z2 : (Pol R y p *ᵥ x) ⬝ᵥ q = 0 := by rw [← z1, sd (h.sy y), yq, dotProduct_zero]
  have z3 : (Pol R x p *ᵥ y) ⬝ᵥ q = q ⬝ᵥ q := by
    have := congrArg (fun M => M ⬝ᵥ q) (h.cyc x p y)
    simp only [add_dotProduct, z2, zero_dotProduct] at this
    have e : (Pol R x y *ᵥ p) ⬝ᵥ q = -(q ⬝ᵥ q) := by
      conv_rhs => rw [hq]
      rw [neg_dotProduct, ← hq, neg_neg]
    linarith
  have kpy : (Jac R p *ᵥ y) ⬝ᵥ y = 1 := by rw [h.ks, yp, hp]
  obtain ⟨β, hβ⟩ : ∃ β, β = q ⬝ᵥ q := ⟨_, rfl⟩
  have β0 : 0 ≤ β := hβ ▸ nn q
  have wp' := h.k0 hw p
  have wq' := h.k0 hw q
  have xq' := h.k0 hx q
  have key : ∀ t : ℝ, (β + (Jac R x *ᵥ q) ⬝ᵥ q) * t ^ 2 +
      ((Pol R x p *ᵥ q) ⬝ᵥ q + 2 * (Jac R p *ᵥ y) ⬝ᵥ q) * t ^ 3 +
      ((Jac R p *ᵥ q) ⬝ᵥ q - 2 * β) * t ^ 4 ≤ 0 := by
    intro t
    have na : (x + t • p) ⬝ᵥ (x + t • p) = 1 + t ^ 2 := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hx, hp, px,
        dotProduct_comm x p]; ring
    have nb : (y + t • q) ⬝ᵥ (y + t • q) = 1 + t ^ 2 * β := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hy, ← hβ, qy,
        dotProduct_comm y q]; ring
    have b := hB.hom (a := x + t • p) (b := y + t • q) hw
      (by simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, xy, py,
            dotProduct_comm x q, dotProduct_comm p q, qx, qp]; ring)
      (by simp [add_dotProduct, smul_dotProduct, xw, pw]) (by simp [add_dotProduct, smul_dotProduct, yw, qw])
      (by rw [na]; positivity) (by rw [nb]; positivity)
    rw [na, nb, h.ks _ w, h.ks _ w] at b
    have c1 : (Jac R w *ᵥ (x + t • p)) ⬝ᵥ (x + t • p) = 1 + t ^ 2 * (Jac R w *ᵥ p) ⬝ᵥ p := by
      have : (Jac R w *ᵥ p) ⬝ᵥ x = 0 := by rw [sd (h.sy w), wx, px]
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, wx, hx, this, dotProduct_comm x p, px]; ring
    have c2 : (Jac R w *ᵥ (y + t • q)) ⬝ᵥ (y + t • q) = 1 + t ^ 2 * (Jac R w *ᵥ q) ⬝ᵥ q := by
      have : (Jac R w *ᵥ q) ⬝ᵥ y = 0 := by rw [sd (h.sy w), wy, qy]
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, wy, hy, this, dotProduct_comm y q, qy]; ring
    have c3 : (Jac R (x + t • p) *ᵥ (y + t • q)) ⬝ᵥ (y + t • q) =
        t ^ 2 * ((Jac R x *ᵥ q) ⬝ᵥ q + 2 * β + 1) + t ^ 3 * ((Pol R x p *ᵥ q) ⬝ᵥ q + 2 * (Jac R p *ᵥ y) ⬝ᵥ q) +
          t ^ 4 * (Jac R p *ᵥ q) ⬝ᵥ q := by
      have a1 : (Jac R x *ᵥ q) ⬝ᵥ y = 0 := by rw [sd (h.sy x), xy0, dotProduct_zero]
      have a2 : (Pol R x p *ᵥ q) ⬝ᵥ y = β := by rw [sd (h.psy x p), dotProduct_comm, z3, hβ]
      have a3 : (Jac R p *ᵥ q) ⬝ᵥ y = (Jac R p *ᵥ y) ⬝ᵥ q := by rw [sd (h.sy p), dotProduct_comm]
      have a4 : (Pol R x p *ᵥ y) ⬝ᵥ y = 0 := by
        have := congrArg (fun M => M ⬝ᵥ y) (h.cyc x p y)
        simp only [add_dotProduct, zero_dotProduct] at this
        rw [sd (h.psy y p), h.pu, sd (h.psy x y), h.pv, yx0, dotProduct_neg, dotProduct_comm x, sd (h.sy y), yx0] at this
        simpa using this
      rw [Jac_add]
      simp only [add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, xy0, zero_dotProduct, a1, a2, a3, a4, z3, ← hβ, kpy]; ring
    rw [c1, c2, c3] at b
    nlinarith [mul_nonneg (sq_nonneg t) wp', mul_nonneg (sq_nonneg t) wq',
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg t)) β0) wp',
      mul_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg t)) wq']
  have hb0 : β = 0 := by linarith [pol_le key]
  have q0 : q = 0 := zero_of_sq (by rw [← hβ, hb0])
  have P0 : Pol R x y *ᵥ p = 0 := by rw [← neg_eq_zero, ← hq, q0]
  have e := congrArg (fun M => M *ᵥ p) G2
  simp only [add_mulVec, ← mulVec_mulVec, yp, P0, mulVec_zero, zero_add, smul_mulVec, hx, hy, one_smul] at e
  have e' : Jac R y *ᵥ (Jac R x *ᵥ p) = p := by linear_combination (norm := module) e
  refine h.one_of hx ?_
  conv_lhs => rw [← yp, ← sd (h.sy y), yp, e']
end caseA
end

section
open Matrix
section caseA2
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → ι → ι → ι → ℝ}

lemma half (h : Cur R) (hB : Bd R 2) {w x y : ι → ℝ} (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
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
        have := (h.move hB hw hx hy xy xw yw wx wy hr (by rw [smul_dotProduct, pw, smul_zero])
          (by rw [mulVec_smul, yp])).2
        rw [mulVec_smul] at this
        exact smul_right_injective _ r0 this
    have : z = p + (z ⬝ᵥ w) • w := by rw [hp]; abel
    rw [this, mulVec_add, mulVec_smul, xp, xw1]
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, main]

lemma same (h : Cur R) (hB : Bd R 2) {w x y : ι → ℝ} (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (xy : x ⬝ᵥ y = 0) (xw : x ⬝ᵥ w = 0) (yw : y ⬝ᵥ w = 0) (wx : Jac R w *ᵥ x = x) (wy : Jac R w *ᵥ y = y) :
    Jac R x = Jac R y := by
  have e1 := half h hB hw hx hy xy xw yw wx wy
  have e2 := half h hB hw hy hx (by rw [dotProduct_comm, xy]) yw xw wy wx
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

/-- The value of the functional exceeds two for some triple. -/
theorem not_two (h : Cur R) (hc : Fintype.card ι = 16) : ¬ Bd R 2 := by
  intro hB
  haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨w, hw⟩ : ∃ w : ι → ℝ, w ⬝ᵥ w = 1 := ⟨Pi.single (Classical.arbitrary ι) 1, by simp⟩
  obtain ⟨x, hx, wx, xw⟩ := fix_ex h hw
  have wx' : w ⬝ᵥ x = 0 := by rw [dotProduct_comm, xw]
  have xw1 : Jac R x *ᵥ w = w := h.one_of hx (by rw [h.ks, wx, hx, hw])
  have zw : ∀ z, Jac R w *ᵥ z = z → z ⬝ᵥ w = 0 := fun z e => by rw [← e, sd (h.sy w), h.zr, dotProduct_zero]
  have zx : ∀ z, Jac R x *ᵥ z = z → z ⬝ᵥ x = 0 := fun z e => by rw [← e, sd (h.sy x), h.zr, dotProduct_zero]
  have J1 : ∀ z, z ⬝ᵥ z = 1 → z ⬝ᵥ x = 0 → Jac R w *ᵥ z = z → Jac R z = Jac R x := fun z hz zx' wz =>
    same h hB hw hz hx zx' (zw z wz) xw wz wx
  have J2 : ∀ z, z ⬝ᵥ z = 1 → z ⬝ᵥ w = 0 → Jac R x *ᵥ z = z → Jac R z = Jac R w := fun z hz zw' xz =>
    same h hB hx hz hw zw' (zx z xz) wx' xz xw1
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

lemma o3 {a b c : Fin 16 → ℝ} (h1 : a ⬝ᵥ a = 1) (h2 : b ⬝ᵥ b = 1) (h3 : c ⬝ᵥ c = 1) (h4 : a ⬝ᵥ b = 0)
    (h5 : a ⬝ᵥ c = 0) (h6 : b ⬝ᵥ c = 0) :
    ∀ i j : Fin 3, ∑ l, (![a, b, c] : Fin 3 → Fin 16 → ℝ) i l * (![a, b, c] : Fin 3 → Fin 16 → ℝ) j l =
      if i = j then 1 else 0 := by
  intro i j
  change (![a, b, c] : Fin 3 → Fin 16 → ℝ) i ⬝ᵥ (![a, b, c] : Fin 3 → Fin 16 → ℝ) j = _
  fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4, h5, h6, dotProduct_comm b a, dotProduct_comm c a, dotProduct_comm c b]
end

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

open Matrix in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro R r1 r2 r3 hP
  have h := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.mkCur r1 r2 r3 hP
  have n := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.not_two h (by simp)
  simp only [OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.Bd] at n
  push Not at n
  obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7⟩ := n
  exact ⟨![a, b, c], OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.o3 h1 h2 h3 h4 h5 h6, h7⟩
