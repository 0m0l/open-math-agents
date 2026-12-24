import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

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
section eqtri
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → ι → ι → ι → ℝ}

def kk (R : ι → ι → ι → ι → ℝ) (a b : ι → ℝ) : ℝ := (Jac R a *ᵥ b) ⬝ᵥ b

def Tri (a b c : ι → ℝ) : Prop :=
  a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ c ⬝ᵥ c = 1 ∧ a ⬝ᵥ b = 0 ∧ a ⬝ᵥ c = 0 ∧ b ⬝ᵥ c = 0

lemma lin0 {a b : ℝ} (h : ∀ t : ℝ, a * t + b * t ^ 2 ≤ 0) : a = 0 := by
  by_contra hn
  have h1 := h (a / (|b| + 1))
  have hp : 0 < |b| + 1 := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = a / (|b| + 1) := ⟨_, rfl⟩
  have e : a = s * (|b| + 1) := by rw [hs]; field_simp
  rw [← hs] at h1
  have s0 : s ≠ 0 := by rintro rfl; simp at e; exact hn e
  have : 0 < s ^ 2 := by positivity
  have h3 : a * s = s ^ 2 * (|b| + 1) := by linear_combination s * e
  have h2 : s ^ 2 * (|b| + 1 + b) ≤ 0 := by linarith
  nlinarith [neg_abs_le b]

lemma cont_kk : Continuous fun p : (ι → ℝ) × (ι → ℝ) => kk R p.1 p.2 := by
  simp only [kk, mulVec, dotProduct, of_apply]
  fun_prop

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

def FF (R : ι → ι → ι → ι → ℝ) (a b c : ι → ℝ) : ℝ := kk R a b + kk R a c + kk R b c
def GG (R : ι → ι → ι → ι → ℝ) (a b c : ι → ℝ) : ℝ := 3 * kk R a b + 2 * kk R a c + kk R b c

/-- A maximal triple which also maximizes a weighted sum. -/
lemma max_ex (hn : ∃ a b c : ι → ℝ, Tri a b c) : ∃ a b c : ι → ℝ, Tri a b c ∧
    (∀ a' b' c' : ι → ℝ, Tri a' b' c' → FF R a' b' c' ≤ FF R a b c) ∧
    (∀ a' b' c' : ι → ℝ, Tri a' b' c' → FF R a' b' c' = FF R a b c → GG R a' b' c' ≤ GG R a b c) := by
  have k1 : Continuous fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => kk R p.1 p.2.1 :=
    cont_kk.comp (f := fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => (p.1, p.2.1)) (by fun_prop)
  have k2 : Continuous fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => kk R p.1 p.2.2 :=
    cont_kk.comp (f := fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => (p.1, p.2.2)) (by fun_prop)
  have k3 : Continuous fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => kk R p.2.1 p.2.2 :=
    cont_kk.comp (f := fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => (p.2.1, p.2.2)) (by fun_prop)
  have cF : Continuous fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => FF R p.1 p.2.1 p.2.2 := (k1.add k2).add k3
  have cG : Continuous fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => GG R p.1 p.2.1 p.2.2 :=
    ((k1.const_mul 3).add (k2.const_mul 2)).add k3
  obtain ⟨a, b, c, h⟩ := hn
  obtain ⟨p, hp, hm⟩ := tri_compact.exists_isMaxOn ⟨(a, b, c), h⟩ cF.continuousOn
  obtain ⟨q, hq, hM⟩ := (tri_compact.inter_right (isClosed_eq cF (continuous_const (y := FF R p.1 p.2.1 p.2.2)))).exists_isMaxOn
    ⟨p, hp, rfl⟩ cG.continuousOn
  have e : FF R q.1 q.2.1 q.2.2 = FF R p.1 p.2.1 p.2.2 := hq.2
  refine ⟨q.1, q.2.1, q.2.2, hq.1, fun a' b' c' h' => ?_, fun a' b' c' h' h2 => ?_⟩
  · rw [e]; exact hm (a := (a', b', c')) h'
  · exact hM (a := (a', b', c')) ⟨h', by change FF R a' b' c' = _; rw [h2, e]⟩

lemma kk_smul (r s : ℝ) (a b : ι → ℝ) : kk R (r • a) (s • b) = r ^ 2 * s ^ 2 * kk R a b := by
  simp only [kk, Jac_smul, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

lemma kk_rot (h : Cur R) (a b : ι → ℝ) (t : ℝ) : kk R (a + t • b) (b - t • a) = (1 + t ^ 2) ^ 2 * kk R a b := by
  have e : Jac R (a + t • b) *ᵥ (b - t • a) = (1 + t ^ 2) • (Jac R a *ᵥ b - t • (Jac R b *ᵥ a)) := by
    rw [Jac_add]
    simp only [add_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, h.pu, h.pv, h.zr]
    module
  have e1 : (Jac R a *ᵥ b) ⬝ᵥ a = 0 := by rw [sd (h.sy a), h.zr, dotProduct_zero]
  have e2 : (Jac R b *ᵥ a) ⬝ᵥ b = 0 := by rw [sd (h.sy b), h.zr, dotProduct_zero]
  rw [kk, e]
  simp only [smul_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul, e1, e2, h.ks b a, kk]; ring

lemma kk_add (h : Cur R) (c a b : ι → ℝ) (t : ℝ) :
    kk R c (a + t • b) = kk R c a + 2 * t * (Jac R c *ᵥ a) ⬝ᵥ b + t ^ 2 * kk R c b := by
  have : (Jac R c *ᵥ b) ⬝ᵥ a = (Jac R c *ᵥ a) ⬝ᵥ b := by rw [sd (h.sy c), dotProduct_comm]
  simp only [kk, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, this]
  ring

lemma rtri {a b c : ι → ℝ} (h : Tri a b c) (t : ℝ) : ∃ r : ℝ, r ^ 2 * (1 + t ^ 2) = 1 ∧
    Tri (r • (a + t • b)) (r • (b - t • a)) c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h4' : b ⬝ᵥ a = 0 := by rw [dotProduct_comm, h4]
  have hr : (Real.sqrt (1 + t ^ 2))⁻¹ ^ 2 * (1 + t ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]; field_simp
  refine ⟨_, hr, ?_⟩
  generalize (Real.sqrt (1 + t ^ 2))⁻¹ = r at hr ⊢
  refine ⟨?_, ?_, h3, ?_, ?_, ?_⟩ <;>
  simp only [smul_dotProduct, dotProduct_smul, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_eq_mul,
    h1, h2, h4, h4', h5, h6] <;> first | linear_combination hr | ring

/-- Invariance under rotation, and the stationarity for a weighted sum. -/
lemma rot0 (h : Cur R) {a b c : ι → ℝ} {α β : ℝ} (ne : α ≠ β) (T : Tri a b c)
    (H : ∀ a' b' : ι → ℝ, Tri a' b' c → kk R a' b' = kk R a b → kk R c a' + kk R c b' = kk R c a + kk R c b →
      α * kk R c a' + β * kk R c b' ≤ α * kk R c a + β * kk R c b) : (Jac R c *ᵥ a) ⬝ᵥ b = 0 := by
  have key : ∀ t : ℝ, (2 * (α - β) * (Jac R c *ᵥ a) ⬝ᵥ b) * t + ((α - β) * (kk R c b - kk R c a)) * t ^ 2 ≤ 0 := by
    intro t
    obtain ⟨r, hr, T'⟩ := rtri T t
    have e0 : kk R (r • (a + t • b)) (r • (b - t • a)) = kk R a b := by
      rw [kk_smul, kk_rot h]; linear_combination (kk R a b * (r ^ 2 * (1 + t ^ 2)) + kk R a b) * hr
    have s1 : ∀ v, kk R c (r • v) = r ^ 2 * kk R c v := fun v => by
      have := kk_smul (R := R) 1 r c v; rw [one_smul] at this; rw [this]; ring
    have e1 : kk R c (r • (a + t • b)) = r ^ 2 * (kk R c a + 2 * t * (Jac R c *ᵥ a) ⬝ᵥ b + t ^ 2 * kk R c b) := by
      rw [s1, kk_add h]
    have e2 : kk R c (r • (b - t • a)) = r ^ 2 * (kk R c b - 2 * t * (Jac R c *ᵥ a) ⬝ᵥ b + t ^ 2 * kk R c a) := by
      rw [s1, sub_eq_add_neg, ← neg_smul, kk_add h, sd (h.sy c), dotProduct_comm b]; ring
    have := H _ _ T' e0 (by rw [e1, e2]; linear_combination (kk R c a + kk R c b) * hr)
    rw [e1, e2] at this
    have p : 0 < 1 + t ^ 2 := by positivity
    have q := mul_le_mul_of_nonneg_right this p.le
    refine le_trans (le_of_eq ?_) (sub_nonpos.2 q)
    linear_combination (-(α * (kk R c a + 2 * t * (Jac R c *ᵥ a) ⬝ᵥ b + t ^ 2 * kk R c b) +
      β * (kk R c b - 2 * t * (Jac R c *ᵥ a) ⬝ᵥ b + t ^ 2 * kk R c a))) * hr
  have := lin0 key
  have ne' := sub_ne_zero.2 ne
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (by linarith : α - β = 0) ne'
  · exact h1

/-- First variation of one vector in a direction orthogonal to the triple. -/
lemma var1 (h : Cur R) {a b c : ι → ℝ} {m : ℝ} (T : Tri a b c) (hB : Bd R m) (hm : FF R a b c = m)
    (g1 : (Jac R c *ᵥ a) ⬝ᵥ b = 0) (g2 : (Jac R b *ᵥ a) ⬝ᵥ c = 0) :
    Jac R b *ᵥ a + Jac R c *ᵥ a = (kk R a b + kk R a c) • a := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T
  obtain ⟨g, hg⟩ : ∃ g, g = Jac R b *ᵥ a + Jac R c *ᵥ a - (kk R a b + kk R a c) • a := ⟨_, rfl⟩
  have ga : g ⬝ᵥ a = 0 := by
    rw [hg, sub_dotProduct, add_dotProduct, smul_dotProduct, h1, h.ks b, h.ks c]; simp [kk]
  have gb : g ⬝ᵥ b = 0 := by
    rw [hg, sub_dotProduct, add_dotProduct, smul_dotProduct, h4, g1, sd (h.sy b), h.zr]; simp
  have gc : g ⬝ᵥ c = 0 := by
    rw [hg, sub_dotProduct, add_dotProduct, smul_dotProduct, h5, g2, sd (h.sy c), h.zr]; simp
  have key : ∀ t : ℝ, (2 * ((Jac R b *ᵥ a) ⬝ᵥ g + (Jac R c *ᵥ a) ⬝ᵥ g)) * t +
      (kk R b g + kk R c g - (kk R a b + kk R a c) * (g ⬝ᵥ g)) * t ^ 2 ≤ 0 := by
    intro t
    have n : (a + t • g) ⬝ᵥ (a + t • g) = 1 + t ^ 2 * (g ⬝ᵥ g) := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, h1, ga, dotProduct_comm a g]; ring
    have := hB.hom (a := a + t • g) (b := b) h3 (by simp [add_dotProduct, smul_dotProduct, h4, gb])
      (by simp [add_dotProduct, smul_dotProduct, h5, gc]) h6 (by rw [n]; nlinarith [mul_nonneg (sq_nonneg t) (nn g)]) (by rw [h2]; norm_num)
    rw [n, h2, h.ks _ b, h.ks _ c] at this
    have e1 := kk_add h b a g t
    have e2 := kk_add h c a g t
    have e3 : kk R b a = kk R a b := h.ks b a
    have e4 : kk R c a = kk R a c := h.ks c a
    rw [e3] at e1; rw [e4] at e2
    simp only [FF] at hm
    change kk R b (a + t • g) + kk R c (a + t • g) * 1 + kk R b c * _ ≤ _ at this
    rw [e1, e2, ← hm] at this
    linarith
  have z := lin0 key
  have gg : g ⬝ᵥ g = 0 := by
    have q := congrArg (fun v => v ⬝ᵥ g) hg
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, dotProduct_comm a g, ga, smul_zero, sub_zero] at q
    linarith
  exact sub_eq_zero.1 (hg.symm.trans (zero_of_sq gg))

lemma proj2 (h : Cur R) {a b c : ι → ℝ} (hb : b ⬝ᵥ b = 1) (hc : c ⬝ᵥ c = 1)
    (e : Jac R b *ᵥ a + Jac R c *ᵥ a = (kk R a b + kk R a c) • a) :
    kk R a b + kk R a c = 1 ∨ kk R a b = kk R a c := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = kk R a b + kk R a c := ⟨_, rfl⟩
  rw [← hμ] at e ⊢
  have e1 := congrArg (fun v => Jac R b *ᵥ v) e
  have e2 := congrArg (fun v => Jac R c *ᵥ v) e
  simp only [mulVec_add, mulVec_smul, h.jj hb, h.jj hc] at e1 e2
  have f1 := congrArg (fun v => v ⬝ᵥ a) e1
  have f2 := congrArg (fun v => v ⬝ᵥ a) e2
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at f1 f2
  rw [sd (h.sy b) (Jac R c *ᵥ a), dotProduct_comm (Jac R c *ᵥ a)] at f1
  rw [sd (h.sy c) (Jac R b *ᵥ a)] at f2
  have g1 := h.ks b a
  have g2 := h.ks c a
  have : (μ - 1) * (kk R a b - kk R a c) = 0 := by
    simp only [kk]
    rw [← g1, ← g2]
    linear_combination f2 - f1
  rcases mul_eq_zero.1 this with q | q
  · left; linarith
  · right; linarith
end eqtri
end

section
open Matrix
section equi
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → ι → ι → ι → ℝ}

lemma Tri.swap {a b c : ι → ℝ} (T : Tri a b c) : Tri b a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T
  exact ⟨h2, h1, h3, by rw [dotProduct_comm, h4], h6, h5⟩
lemma Tri.swap' {a b c : ι → ℝ} (T : Tri a b c) : Tri a c b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T
  exact ⟨h1, h3, h2, h5, h4, by rw [dotProduct_comm, h6]⟩

lemma equi (h : Cur R) (h2 : ∃ a b c : ι → ℝ, Tri a b c ∧ 2 < FF R a b c)
    (h3 : ¬ ∃ a b c : ι → ℝ, Tri a b c ∧ kk R a b = 1 ∧ kk R a c = 1 ∧ kk R b c = 1) :
    ∃ (κ : ℝ) (a b c : ι → ℝ), 2 / 3 < κ ∧ κ < 1 ∧ Tri a b c ∧ kk R a b = κ ∧ kk R a c = κ ∧ kk R b c = κ ∧
      Jac R b *ᵥ a + Jac R c *ᵥ a = (2 * κ) • a ∧ Jac R a *ᵥ b + Jac R c *ᵥ b = (2 * κ) • b ∧
      Jac R a *ᵥ c + Jac R b *ᵥ c = (2 * κ) • c ∧ Bd R (3 * κ) := by
  obtain ⟨a0, b0, c0, T0, F0⟩ := h2
  obtain ⟨a, b, c, T, hF, hG⟩ := max_ex (R := R) ⟨a0, b0, c0, T0⟩
  have F2 : 2 < FF R a b c := F0.trans_le (hF _ _ _ T0)
  have ks : ∀ u v, kk R u v = kk R v u := h.ks
  have sd' : ∀ u v w, (Jac R u *ᵥ v) ⬝ᵥ w = (Jac R u *ᵥ w) ⬝ᵥ v := fun u v w => by
    rw [sd (h.sy u), dotProduct_comm]
  have r1 : (Jac R c *ᵥ a) ⬝ᵥ b = 0 := rot0 h (α := 2) (β := 1) (by norm_num) T fun a' b' T' e1 e2 => by
    have := hG a' b' c T' (by simp only [FF]; rw [ks a' c, ks b' c, ks a c, ks b c]; linarith)
    simp only [GG] at this; rw [ks a' c, ks b' c, ks a c, ks b c] at this; linarith
  have r2 : (Jac R b *ᵥ a) ⬝ᵥ c = 0 := rot0 h (α := 3) (β := 1) (by norm_num) T.swap' fun a' c' T' e1 e2 => by
    have := hG a' b c' T'.swap' (by simp only [FF]; rw [ks a' b, ks a b]; linarith)
    simp only [GG] at this; rw [ks a' b, ks a b] at this; linarith
  have r3 : (Jac R a *ᵥ b) ⬝ᵥ c = 0 := rot0 h (α := 3) (β := 2) (by norm_num) T.swap.swap' fun b' c' T' e1 e2 => by
    have := hG a b' c' T'.swap'.swap (by simp only [FF]; linarith)
    simp only [GG] at this; linarith
  have hB : Bd R (FF R a b c) := fun x y z q1 q2 q3 q4 q5 q6 => hF x y z ⟨q1, q2, q3, q4, q5, q6⟩
  have v1 := var1 h T hB rfl r1 r2
  have v2 := var1 h T.swap hB (by simp only [FF]; rw [ks b a]; ring) (by rw [sd', r1]) r3
  have v3 := var1 h T.swap'.swap hB (by simp only [FF]; rw [ks c a, ks c b]; ring) (by rw [sd', r2]) (by rw [sd', r3])
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := T
  have p1 := proj2 h n2 n3 v1
  have p2 := proj2 h n1 n3 v2
  have p3 := proj2 h n1 n2 v3
  have l1 : kk R a b ≤ 1 := by have := h.k1 n1 b; rwa [n2] at this
  have l2 : kk R a c ≤ 1 := by have := h.k1 n1 c; rwa [n3] at this
  have l3 : kk R b c ≤ 1 := by have := h.k1 n2 c; rwa [n3] at this
  simp only [FF] at F2 hB
  rw [ks b a] at p2 v2
  rw [ks c a, ks c b] at p3 v3
  have q1 : kk R a b = kk R a c := p1.resolve_left fun e => by linarith
  have q2 : kk R a b = kk R b c := p2.resolve_left fun e => by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = kk R a b := ⟨_, rfl⟩
  rw [← q1, ← q2, ← hκ] at F2 hB
  rw [← q1, ← hκ, ← two_mul] at v1
  rw [← q2, ← hκ, ← two_mul] at v2
  rw [← q1, ← q2, ← hκ, ← two_mul] at v3
  refine ⟨κ, a, b, c, by linarith, lt_of_le_of_ne (hκ ▸ l1) fun e => ?_, ⟨n1, n2, n3, n4, n5, n6⟩, hκ.symm,
    by rw [← q1, hκ], by rw [← q2, hκ], v1, v2, v3, by rwa [show 3 * κ = κ + κ + κ by ring]⟩
  exact h3 ⟨a, b, c, ⟨n1, n2, n3, n4, n5, n6⟩, by rw [← hκ, e], by rw [← q1, ← hκ, e], by rw [← q2, ← hκ, e]⟩
end equi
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

open Matrix in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro R r1 r2 r3 hP hf hc
  have h := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.mkCur r1 r2 r3 hP
  obtain ⟨f, of, f2⟩ := hf
  have tri : ∀ f : Fin 3 → Fin 16 → ℝ, (∀ i j, ∑ a, f i a * f j a = if i = j then 1 else 0) →
      OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.Tri (f 0) (f 1) (f 2) := fun f o => ⟨o 0 0, o 1 1, o 2 2, o 0 1, o 0 2, o 1 2⟩
  obtain ⟨κ, a, b, c, k1, k2, T, e1, e2, e3, v1, v2, v3, hB⟩ := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.equi h ⟨f 0, f 1, f 2, tri f of, f2⟩ (by
    rintro ⟨a, b, c, T, e1, e2, e3⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T
    refine hc ⟨![a, b, c], OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.o3 h1 h2 h3 h4 h5 h6, fun s t hst => ?_⟩
    have g : ∀ u v : Fin 16 → ℝ, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.kk R u v = 1 → OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.Jac R u *ᵥ v = v ∧ OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.Jac R v *ᵥ u = u :=
      fun u v hu hv e => ⟨h.one_of hu (by rw [hv]; exact e), h.one_of hv (by rw [hu, h.ks]; exact e)⟩
    have g1 := g a b h1 h2 e1
    have g2 := g a c h1 h3 e2
    have g3 := g b c h2 h3 e3
    fin_cases s <;> fin_cases t <;>
      first | exact absurd rfl hst | exact g1.1 | exact g1.2 | exact g2.1 | exact g2.2 | exact g3.1 | exact g3.2)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T
  refine ⟨κ, ![a, b, c], k1, k2, OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.o3 h1 h2 h3 h4 h5 h6, fun s t hst => ?_, fun s t u st ut su => ?_, fun f o => ?_⟩
  · have e1' := (h.ks b a).trans e1
    have e2' := (h.ks c a).trans e2
    have e3' := (h.ks c b).trans e3
    fin_cases s <;> fin_cases t <;>
      first | exact absurd rfl hst | exact e1 | exact e2 | exact e3 | exact e1' | exact e2' | exact e3'
  · have v1' := (add_comm _ _).trans v1
    have v2' := (add_comm _ _).trans v2
    have v3' := (add_comm _ _).trans v3
    fin_cases s <;> fin_cases t <;> fin_cases u <;>
      first | exact absurd rfl st | exact absurd rfl ut | exact absurd rfl su | exact v1 | exact v2 | exact v3 |
        exact v1' | exact v2' | exact v3'
  · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := tri f o
    exact hB _ _ _ q1 q2 q3 q4 q5 q6
