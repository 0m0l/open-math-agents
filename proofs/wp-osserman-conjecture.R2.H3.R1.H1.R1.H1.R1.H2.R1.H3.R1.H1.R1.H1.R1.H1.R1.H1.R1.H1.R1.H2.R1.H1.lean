import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-
A curvature tensor on R^16 whose Jacobi operators J(u) are projections of rank 7 has a pair (p, q) such that
J(p) and J(q) agree on the complement of p and q. A maximal pair then has the same property (`finish`).

1. There is a clique u, a, b (`clique3`). Let E be the image of J(u) and Y its complement. For y orthogonal to u,
   the polar form P of J at (u, y) has one block B(y) : Y -> E, and J(y) has the block A(y) : Y -> E.
2. The projection identity gives A Bᵗ + B Aᵗ = 0 and Aᵗ A = Bᵗ (|y|^2 - B Bᵗ) B (`ident`). So there is a rational skew
   matrix r with r B = A and r^2 = B Bᵗ - |y|^2.
3. If r is a polynomial, it is linear, and J(z) = M(z) M(z)ᵗ with M linear (`dens`, `cliffgood`). The columns of M give seven
   anticommuting complex structures. A common eigenvector of three commuting products gives a good pair (`cvec`).
4. If r has a pole along a prime q, then the residue is a nilpotent skew matrix over the function field of q = 0. The set of
   polynomials that vanish on its image is stable under so(7) (`rot`, `glob`). So the forms T_a + i T_b have complex rank
   at most 5 for each isotropic vector a + i b (`poleRank`).
5. In case 4 the spaces T_a Y and T_b Y meet in dimension at least 8 (`hyp8`). An elementary argument then shows that
   (u, a) is a good pair (`case2`).
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1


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
section fin
variable {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}

lemma trsq (M : Matrix (Fin 16) (Fin 16) ℝ) (h : Mᵀ = M) (h0 : (M * M).trace ≤ 0) : M = 0 := by
  have e : (M * M).trace = ∑ i, ∑ j, M i j * M i j := by
    simp only [trace, diag_apply, mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show M j i = M i j from congrFun (congrFun h i) j]
  have n : ∀ i, 0 ≤ ∑ j, M i j * M i j := fun i => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have z : ∑ i, ∑ j, M i j * M i j = 0 := le_antisymm (e ▸ h0) (Finset.sum_nonneg fun i _ => n i)
  ext i j
  have a := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => n i).1 z i (Finset.mem_univ i)
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).1 a j (Finset.mem_univ j))

lemma tr_vm (M : Matrix (Fin 16) (Fin 16) ℝ) (a b : Fin 16 → ℝ) : (M * vecMulVec a b).trace = (M *ᵥ a) ⬝ᵥ b := by
  rw [mul_vecMulVec, trace_vecMulVec]

/-- The trace of J(w) J(x) decides when J(w) and J(x) agree on the complement. -/
lemma dist (h : Cur R) {w x : Fin 16 → ℝ} (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1) (e : Jac R w *ᵥ x = x) :
    ((Jac R w - Jac R x - vecMulVec x x + vecMulVec w w) * (Jac R w - Jac R x - vecMulVec x x + vecMulVec w w)).trace =
      12 - 2 * (Jac R w * Jac R x).trace ∧
    (Jac R w - Jac R x - vecMulVec x x + vecMulVec w w)ᵀ = Jac R w - Jac R x - vecMulVec x x + vecMulVec w w := by
  have e' : Jac R x *ᵥ w = w := h.one_of hx (by rw [h.ks, e, hw, hx])
  have hwx : w ⬝ᵥ x = 0 := by
    have : (Jac R w *ᵥ w) ⬝ᵥ x = w ⬝ᵥ (Jac R w *ᵥ x) := sd (h.sy w) w x
    rw [h.zr, e, zero_dotProduct] at this; exact this.symm
  have hxw : x ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact hwx
  constructor
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, trace_add, trace_sub]
    rw [h.sq w, h.sq x, hw, hx, one_smul, one_smul, h.tr w hw, h.tr x hx, trace_mul_comm (Jac R x) (Jac R w),
      trace_mul_comm (vecMulVec x x) (Jac R w), trace_mul_comm (vecMulVec x x) (Jac R x), trace_mul_comm (vecMulVec w w) (Jac R w),
      trace_mul_comm (vecMulVec w w) (Jac R x)]
    simp only [tr_vm, e, e', h.zr, hw, hx, zero_dotProduct, vecMulVec_mulVec, hwx, hxw, op_smul_eq_smul, one_smul, zero_smul]
    ring
  · simp only [transpose_add, transpose_sub, h.sy, transpose_vecMulVec]

/-- One good pair makes every maximal pair good. -/
lemma finish (h : Cur R) {p q : Fin 16 → ℝ} (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) (e : Jac R p *ᵥ q = q)
    (g : ∀ v, v ⬝ᵥ p = 0 → v ⬝ᵥ q = 0 → Jac R p *ᵥ v = Jac R q *ᵥ v) {w x : Fin 16 → ℝ} (hw : w ⬝ᵥ w = 1) (hx : x ⬝ᵥ x = 1)
    (e2 : Jac R w *ᵥ x = x) (mx : (Jac R p * Jac R q).trace ≤ (Jac R w * Jac R x).trace) (v : Fin 16 → ℝ) (v1 : v ⬝ᵥ w = 0) (v2 : v ⬝ᵥ x = 0) :
    Jac R w *ᵥ v = Jac R x *ᵥ v := by
  have e' : Jac R q *ᵥ p = p := h.one_of hq (by rw [h.ks, e, hp, hq])
  have hpq : p ⬝ᵥ q = 0 := by
    have : (Jac R p *ᵥ p) ⬝ᵥ q = p ⬝ᵥ (Jac R p *ᵥ q) := sd (h.sy p) p q
    rw [h.zr, e, zero_dotProduct] at this; exact this.symm
  have hqp : q ⬝ᵥ p = 0 := by rw [dotProduct_comm]; exact hpq
  have z : Jac R p - Jac R q - vecMulVec q q + vecMulVec p p = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    generalize (Pi.single i 1 : Fin 16 → ℝ) = v
    have g' := g (v - (v ⬝ᵥ p) • p - (v ⬝ᵥ q) • q) (by simp [sub_dotProduct, hp, hqp]) (by simp [sub_dotProduct, hq, hpq])
    simp only [mulVec_sub, mulVec_smul, h.zr, e, e'] at g'
    simp only [add_mulVec, sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul, zero_mulVec, dotProduct_comm p v, dotProduct_comm q v]
    linear_combination (norm := module) g'
  have t := (dist h hp hq e).1
  rw [z] at t
  simp only [Matrix.mul_zero, trace_zero] at t
  obtain ⟨t1, t2⟩ := dist h hw hx e2
  have f := trsq _ t2 (by rw [t1]; linarith)
  have := congrArg (fun M => M *ᵥ v) f
  simp only [add_mulVec, sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul, zero_mulVec, dotProduct_comm x v, dotProduct_comm w v, v1, v2, zero_smul,
    sub_zero, add_zero] at this
  exact sub_eq_zero.1 this
end fin
end

section

open Matrix
section alg1
/-- Chain rule for a derivation. -/
lemma chain {σ A : Type} [Fintype σ] [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (f : σ → A) (p : MvPolynomial σ ℂ) :
    D (MvPolynomial.aeval f p) = ∑ s, MvPolynomial.aeval f (MvPolynomial.pderiv s p) * D (f s) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algHom_C]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, MvPolynomial.pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [Pi.single_apply, hb.symm]
      · simp
    · exact Finset.sum_congr rfl fun s _ => by ring

variable {κ : Type} [Field κ] [CharZero κ]

/-- Matrix of the map y ↦ f(w, y). -/
def Tm {κ : Type} [CommRing κ] (β : Fin 15 → Matrix (Fin 7) (Fin 9) κ) (w : Fin 7 → κ) : Matrix (Fin 15) (Fin 9) κ :=
  Matrix.of fun i j => (w ᵥ* β i) j

omit [CharZero κ] in
lemma rk_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) κ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have : LinearMap.range (A + B).mulVecLin ≤ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono this).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma Tm_rank (β : Fin 15 → Matrix (Fin 7) (Fin 9) κ)
    (nm : ∀ w w' : Fin 7 → κ, (Tm β w)ᵀ * Tm β w' + (Tm β w')ᵀ * Tm β w = (2 * (w ⬝ᵥ w')) • 1)
    (w : Fin 7 → κ) (hw : w ≠ 0) : 5 ≤ (Tm β w).rank := by
  obtain ⟨s, hs⟩ : ∃ s, w s ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
  have e := nm w (Pi.single s 1)
  have h2 : 2 * (w ⬝ᵥ Pi.single s 1) ≠ 0 := by simpa using hs
  have r : ((Tm β w)ᵀ * Tm β (Pi.single s 1) + (Tm β (Pi.single s 1))ᵀ * Tm β w).rank = 9 := by
    rw [e, Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (by rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ h2)))), Fintype.card_fin]
  have a1 := rk_add ((Tm β w)ᵀ * Tm β (Pi.single s 1)) ((Tm β (Pi.single s 1))ᵀ * Tm β w)
  have a2 := Matrix.rank_mul_le_left (Tm β w)ᵀ (Tm β (Pi.single s 1))
  have a3 := Matrix.rank_mul_le_right (Tm β (Pi.single s 1))ᵀ (Tm β w)
  rw [Matrix.rank_transpose] at a2
  omega

lemma skew_self {W : Matrix (Fin 7) (Fin 7) κ} (h : Wᵀ = -W) (x : Fin 7 → κ) : x ⬝ᵥ (W *ᵥ x) = 0 := by
  have : x ⬝ᵥ (W *ᵥ x) = -(x ⬝ᵥ (W *ᵥ x)) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec, neg_dotProduct, dotProduct_comm]
  exact self_eq_neg.1 this

lemma skew_sw {W : Matrix (Fin 7) (Fin 7) κ} (h : Wᵀ = -W) (x y : Fin 7 → κ) : x ⬝ᵥ (W *ᵥ y) = -((W *ᵥ x) ⬝ᵥ y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec, neg_dotProduct]

/-- A nonzero skew matrix has rank at least two. -/
lemma skew_rank {W : Matrix (Fin 7) (Fin 7) κ} (h : Wᵀ = -W) (h0 : W ≠ 0) :
    2 ≤ Module.finrank κ (LinearMap.range W.mulVecLin) := by
  obtain ⟨a, b, hab⟩ : ∃ a b, W a b ≠ 0 := by
    by_contra hh; push Not at hh; exact h0 (by ext i j; exact hh i j)
  have e : (Pi.single a 1 : Fin 7 → κ) ⬝ᵥ (W *ᵥ Pi.single b 1) = W a b := by simp
  have li : LinearIndependent κ ![(⟨W *ᵥ Pi.single a 1, ⟨_, rfl⟩⟩ : LinearMap.range W.mulVecLin), ⟨W *ᵥ Pi.single b 1, ⟨_, rfl⟩⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hst' : s • (W *ᵥ Pi.single a 1) + t • (W *ᵥ Pi.single b 1) = 0 := congrArg Subtype.val hst
    have k1 := congrArg (fun x => (Pi.single a 1 : Fin 7 → κ) ⬝ᵥ x) hst'
    have k2 := congrArg (fun x => (Pi.single b 1 : Fin 7 → κ) ⬝ᵥ x) hst'
    simp only [dotProduct_add, dotProduct_smul, skew_self h, e, dotProduct_zero, smul_eq_mul, mul_zero, zero_add, add_zero] at k1 k2
    rw [skew_sw h, dotProduct_comm, e] at k2
    refine ⟨?_, ?_⟩
    · simpa [hab] using k2
    · simpa [hab] using k1
  simpa using li.fintype_card_le_finrank

/-- The dimension count at a generic point of a pole. -/
lemma core (β : Fin 15 → Matrix (Fin 7) (Fin 9) κ)
    (nm : ∀ w w' : Fin 7 → κ, (Tm β w)ᵀ * Tm β w' + (Tm β w')ᵀ * Tm β w = (2 * (w ⬝ᵥ w')) • 1)
    (W : Matrix (Fin 7) (Fin 7) κ) (hs : Wᵀ = -W) (h0 : W ≠ 0) (h2 : W * W = 0)
    (B : Matrix (Fin 7) (Fin 9) κ) (hB : W * B = 0)
    (φ : (Fin 15 → κ) →ₗ[κ] κ) (D : (Fin 15 → κ) →ₗ[κ] Matrix (Fin 7) (Fin 7) κ)
    (d1 : ∀ v, φ v = 0 → D v * B + W * (∑ i, v i • β i) = 0) (d2 : ∀ v, (D v)ᵀ = -D v)
    (d3 : ∀ v, φ v = 0 → D v * W + W * D v = 0)
    (c g : Fin 7 → κ) (g1 : ∀ v, φ v = 0 → g ⬝ᵥ (D v *ᵥ c) = 0) (g2 : ∀ e, g ⬝ᵥ (W *ᵥ e) = 0) :
    (Tm β (W *ᵥ c)).rank ≤ 5 ∧ ∀ X : Matrix (Fin 7) (Fin 7) κ, Xᵀ = -X → g ⬝ᵥ (X *ᵥ (W *ᵥ c)) = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, w = W *ᵥ c := ⟨_, rfl⟩
  rw [← hw]
  by_cases w0 : w = 0
  · rw [w0]
    refine ⟨?_, fun X _ => by simp⟩
    rw [show Tm β 0 = 0 by ext i j; simp [Tm], Matrix.rank_zero]; norm_num
  have r5 := Tm_rank β nm w w0
  -- the map (v, e) ↦ D v c + W e
  let ev : Matrix (Fin 7) (Fin 7) κ →ₗ[κ] (Fin 7 → κ) :=
    { toFun := fun M => M *ᵥ c, map_add' := fun _ _ => add_mulVec _ _ _, map_smul' := fun _ _ => smul_mulVec _ _ _ }
  let Ψ : (LinearMap.ker φ × (Fin 7 → κ)) →ₗ[κ] (Fin 7 → κ) :=
    ((ev ∘ₗ D) ∘ₗ (LinearMap.ker φ).subtype).coprod W.mulVecLin
  have hΨ : ∀ v e, Ψ (v, e) = D v.1 *ᵥ c + W *ᵥ e := fun v e => rfl
  -- the zero set of the transposed map
  have key : ∀ v, φ v = 0 → (∃ e, D v *ᵥ c + W *ᵥ e = 0) → (Tm β w)ᵀ *ᵥ v = 0 := by
    rintro v hv ⟨e, he⟩
    have a := congrArg (fun M => c ᵥ* M) (d1 v hv)
    simp only [vecMul_add, vecMul_zero, ← vecMul_vecMul] at a
    have b1 : c ᵥ* D v = W *ᵥ e := by
      rw [← mulVec_transpose, d2, neg_mulVec]; linear_combination (norm := module) -he
    have b2 : c ᵥ* W = -w := by rw [← mulVec_transpose, hs, neg_mulVec, hw]
    have b3 : (W *ᵥ e) ᵥ* B = 0 := by
      have : W *ᵥ e = -(e ᵥ* W) := by rw [← mulVec_transpose, hs, neg_mulVec, neg_neg]
      rw [this, neg_vecMul, vecMul_vecMul, hB, vecMul_zero, neg_zero]
    rw [b1, b2, b3, zero_add, neg_vecMul, neg_eq_zero] at a
    rw [← a]
    ext j
    simp only [mulVec, transpose_apply, Tm, of_apply, dotProduct, vecMul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have zdim : Module.finrank κ (LinearMap.ker (Tm β w)ᵀ.mulVecLin) = 15 - (Tm β w).rank := by
    have := LinearMap.finrank_range_add_finrank_ker (Tm β w)ᵀ.mulVecLin
    rw [← Matrix.rank, Matrix.rank_transpose] at this
    simp at this; omega
  have tdim : 14 ≤ Module.finrank κ (LinearMap.ker φ) := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    have h1 := (LinearMap.range φ).finrank_le
    simp at this h1; omega
  have wdim := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
  have wr := skew_rank hs h0
  have pdim := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [Module.finrank_prod] at pdim
  have kdim : Module.finrank κ (LinearMap.ker Ψ) ≤ Module.finrank κ (LinearMap.ker (Tm β w)ᵀ.mulVecLin) +
      Module.finrank κ (LinearMap.ker W.mulVecLin) := by
    let f : LinearMap.ker Ψ →ₗ[κ] LinearMap.ker (Tm β w)ᵀ.mulVecLin :=
      LinearMap.codRestrict _ ((LinearMap.ker φ).subtype ∘ₗ LinearMap.fst κ _ _ ∘ₗ (LinearMap.ker Ψ).subtype)
        (fun x => key _ x.1.1.2 ⟨x.1.2, x.2⟩)
    have f1 := LinearMap.finrank_range_add_finrank_ker (V := LinearMap.ker Ψ) (V₂ := LinearMap.ker (Tm β w)ᵀ.mulVecLin) (K := κ) f
    have f2 := (LinearMap.range f).finrank_le
    let g' : LinearMap.ker f →ₗ[κ] LinearMap.ker W.mulVecLin :=
      LinearMap.codRestrict _ (LinearMap.snd κ _ _ ∘ₗ (LinearMap.ker Ψ).subtype ∘ₗ (LinearMap.ker f).subtype)
        (fun x => by
          have a : Ψ x.1.1 = 0 := x.1.2
          have b : (x.1.1.1 : Fin 15 → κ) = 0 := congrArg Subtype.val (show f x.1 = 0 from x.2)
          have : D x.1.1.1.1 *ᵥ c + W *ᵥ x.1.1.2 = 0 := a
          rw [b, map_zero, zero_mulVec, zero_add] at this
          exact this)
    have g3 : Function.Injective g' := by
      intro x y hxy
      have b : (x.1.1.1 : Fin 15 → κ) = 0 := congrArg Subtype.val (show f x.1 = 0 from x.2)
      have b' : (y.1.1.1 : Fin 15 → κ) = 0 := congrArg Subtype.val (show f y.1 = 0 from y.2)
      have c' : x.1.1.2 = y.1.1.2 := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext (b.trans b'.symm)) c'))
    have := LinearMap.finrank_le_finrank_of_injective g3
    omega
  -- the target hyperplane
  let ω : (Fin 7 → κ) →ₗ[κ] κ := dotProductBilin κ κ w
  have hω : ∀ x, ω x = w ⬝ᵥ x := fun x => rfl
  have odim : Module.finrank κ (LinearMap.ker ω) ≤ 6 := by
    have o1 := LinearMap.finrank_range_add_finrank_ker ω
    have : LinearMap.range ω ≠ ⊥ := by
      intro h
      apply w0
      ext s
      have : ω (Pi.single s 1) = 0 := by
        have : ω (Pi.single s 1) ∈ LinearMap.range ω := ⟨_, rfl⟩
        rw [h] at this; simpa using this
      simpa [hω] using this
    have o2 := Submodule.one_le_finrank_iff.2 this
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at o1; omega
  have ww : ∀ e, w ⬝ᵥ (W *ᵥ e) = 0 := by
    intro e
    rw [skew_sw hs, hw, mulVec_mulVec, h2]; simp
  have le : LinearMap.range Ψ ≤ LinearMap.ker ω := by
    rintro _ ⟨⟨v, e⟩, rfl⟩
    rw [LinearMap.mem_ker, hω, hΨ, dotProduct_add, ww, add_zero, hw]
    have t : (D v.1 * W)ᵀ = -(D v.1 * W) := by
      rw [transpose_mul, hs, d2]; simp only [neg_mul, mul_neg, neg_neg]
      exact eq_neg_of_add_eq_zero_right (d3 v.1 v.2)
    rw [dotProduct_comm]
    have : (D v.1 *ᵥ c) ⬝ᵥ (W *ᵥ c) = -(c ⬝ᵥ ((D v.1 * W) *ᵥ c)) := by
      rw [← mulVec_mulVec, skew_sw (d2 v.1), neg_neg]
    rw [this, skew_self t, neg_zero]
  have hle := Submodule.finrank_mono le
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at *
  refine ⟨by omega, fun X hX => ?_⟩
  have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
  have : X *ᵥ w ∈ LinearMap.range Ψ := by
    rw [eq, LinearMap.mem_ker, hω, skew_self hX]
  obtain ⟨⟨v, e⟩, hve⟩ := this
  rw [← hve, hΨ, dotProduct_add, g1 _ v.2, g2, add_zero]
end alg1
end

section

open Matrix
section alg2
abbrev Sr := MvPolynomial (Fin 15) ℂ

/-- Either the rational factor is a polynomial matrix, or it has a pole along a prime. -/
lemma pole (B A : Matrix (Fin 7) (Fin 9) Sr) (X : Matrix (Fin 7) (Fin 7) Sr) (d : Sr) (hd : d ≠ 0) :
    ∀ W : Matrix (Fin 7) (Fin 7) Sr, W * B = d • A → Wᵀ = -W → W * W = (d * d) • X →
    (∃ r : Matrix (Fin 7) (Fin 7) Sr, r * B = A ∧ rᵀ = -r) ∨
    ∃ (q d' : Sr) (W : Matrix (Fin 7) (Fin 7) Sr), Prime q ∧ W * B = (q * d') • A ∧ Wᵀ = -W ∧
      W * W = ((q * d') * (q * d')) • X ∧ ∃ i j, ¬ q ∣ W i j := by
  induction d using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hd
  | h₂ d hu =>
    intro W h1 h2 h3
    obtain ⟨u, rfl⟩ := hu
    left
    refine ⟨(↑u⁻¹ : Sr) • W, ?_, ?_⟩
    · rw [Matrix.smul_mul, h1, smul_smul, Units.inv_mul, one_smul]
    · rw [transpose_smul, h2, smul_neg]
  | h₃ d q hd0 hq ih =>
    intro W h1 h2 h3
    by_cases hW : ∀ i j, q ∣ W i j
    · choose W' hW' using hW
      have e : W = q • Matrix.of W' := by ext i j : 2; simp [hW' i j]
      have q0 := hq.ne_zero
      have can : ∀ {m n : ℕ} (M N : Matrix (Fin m) (Fin n) Sr), q • M = q • N → M = N := by
        intro m n M N h
        refine Matrix.ext fun i j => mul_left_cancel₀ q0 ?_
        have := congrFun (congrFun h i) j
        rwa [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at this
      refine ih hd0 (Matrix.of W') (can _ _ ?_) (can _ _ ?_) (can _ _ (can _ _ ?_))
      · rw [← Matrix.smul_mul, ← e, h1, smul_smul]
      · rw [← transpose_smul, ← e, h2, e, smul_neg]
      · have : q • q • (Matrix.of W' * Matrix.of W') = (q • Matrix.of W') * (q • Matrix.of W') := by
          rw [Matrix.smul_mul, Matrix.mul_smul]
        rw [this, ← e, h3, smul_smul, smul_smul]
        congr 1; ring
    · right
      push Not at hW
      exact ⟨q, d, W, hq, h1, h2, h3, hW⟩

/-- A polynomial that vanishes with all rotation derivatives vanishes along nilpotent rotations. -/
lemma flow (J : Set (MvPolynomial (Fin 7) ℂ)) (w1 : Fin 7 → ℂ) (h1 : ∀ p ∈ J, MvPolynomial.eval w1 p = 0)
    (X : Matrix (Fin 7) (Fin 7) ℂ) (hX : X *ᵥ (X *ᵥ (X *ᵥ w1)) = 0)
    (hJ : ∀ p ∈ J, (∑ s, (∑ t, MvPolynomial.C (X s t) * MvPolynomial.X t) * MvPolynomial.pderiv s p) ∈ J)
    (chain : ∀ (f : Fin 7 → Polynomial ℂ) (p : MvPolynomial (Fin 7) ℂ), Polynomial.derivative (MvPolynomial.aeval f p) =
      ∑ s, MvPolynomial.aeval f (MvPolynomial.pderiv s p) * Polynomial.derivative (f s)) :
    ∀ p ∈ J, MvPolynomial.eval (w1 + X *ᵥ w1 + (1 / 2 : ℂ) • (X *ᵥ (X *ᵥ w1))) p = 0 := by
  obtain ⟨w2, e2⟩ : ∃ w2, w2 = X *ᵥ w1 := ⟨_, rfl⟩
  obtain ⟨w3, e3⟩ : ∃ w3, w3 = X *ᵥ w2 := ⟨_, rfl⟩
  rw [← e2, ← e3] at hX ⊢
  let f : Fin 7 → Polynomial ℂ := fun s => Polynomial.C (w1 s) + Polynomial.C (w2 s) * Polynomial.X +
    Polynomial.C (1 / 2 * w3 s) * (Polynomial.X * Polynomial.X)
  have ev : ∀ (t : ℂ) (p : MvPolynomial (Fin 7) ℂ), Polynomial.eval t (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun s => Polynomial.eval t (f s)) p := by
    intro t p
    rw [← Polynomial.coe_evalRingHom, ← MvPolynomial.coe_aeval_eq_eval]
    have := MvPolynomial.map_aeval f (Polynomial.evalRingHom t) p
    rw [this]
    simp only [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
    congr 1
    ext x; simp
  have df : ∀ s, Polynomial.derivative (f s) = ∑ t, Polynomial.C (X s t) * f t := by
    intro s
    have a1 : (∑ t, X s t * w1 t) = w2 s := by rw [e2]; rfl
    have a2 : (∑ t, X s t * w2 t) = w3 s := by rw [e3]; rfl
    have a3 : (∑ t, X s t * w3 t) = 0 := congrFun hX s
    have : ∑ t, Polynomial.C (X s t) * f t = Polynomial.C (∑ t, X s t * w1 t) + Polynomial.C (∑ t, X s t * w2 t) * Polynomial.X +
        Polynomial.C (1 / 2 * ∑ t, X s t * w3 t) * (Polynomial.X * Polynomial.X) := by
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, f]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [this, a1, a2, a3]
    simp only [f, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X]
    simp only [zero_mul, zero_add, mul_one, one_mul, mul_zero, map_zero, add_zero]
    rw [← two_mul, ← mul_assoc, mul_comm _ (2 : Polynomial ℂ), ← map_ofNat Polynomial.C 2, ← map_mul]
    congr 3; ring
  have step : ∀ p, Polynomial.derivative (MvPolynomial.aeval f p) =
      MvPolynomial.aeval f (∑ s, (∑ t, MvPolynomial.C (X s t) * MvPolynomial.X t) * MvPolynomial.pderiv s p) := by
    intro p
    rw [chain, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [df, map_mul, map_sum, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.algHom_C]; rfl
  have at0 : ∀ p ∈ J, Polynomial.eval 0 (MvPolynomial.aeval f p) = 0 := by
    intro p hp
    rw [ev]
    have : (fun s => Polynomial.eval 0 (f s)) = w1 := by ext s; simp [f]
    rw [this]; exact h1 p hp
  have it : ∀ n : ℕ, ∀ p ∈ J, Polynomial.eval 0 (Polynomial.derivative^[n] (MvPolynomial.aeval f p)) = 0 := by
    intro n
    induction n with
    | zero => exact at0
    | succ n ih =>
      intro p hp
      rw [Function.iterate_succ_apply, step]
      exact ih _ (hJ p hp)
  intro p hp
  have z : MvPolynomial.aeval f p = 0 := by
    ext n
    have := it n p hp
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul, mul_eq_zero] at this
    rcases this with h | h
    · exact absurd h (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
    · simpa using h
  have := ev 1 p
  rw [z, Polynomial.eval_zero] at this
  rw [this]
  congr 2
  ext s
  simp [f]
end alg2
end

section

open Matrix
section alg3

def Tn {κ : Type} [CommRing κ] (τ : Fin 15 → Matrix (Fin 7) (Fin 9) κ) : Prop :=
  ∀ s s' j j', ∑ i, (τ i s j * τ i s' j' + τ i s' j * τ i s j') = if s = s' ∧ j = j' then 2 else 0

lemma nm_of {κ : Type} [CommRing κ] {τ : Fin 15 → Matrix (Fin 7) (Fin 9) κ} (h : Tn τ) (w w' : Fin 7 → κ) :
    (Tm τ w)ᵀ * Tm τ w' + (Tm τ w')ᵀ * Tm τ w = (2 * (w ⬝ᵥ w')) • 1 := by
  ext j j'
  have e : ((Tm τ w)ᵀ * Tm τ w' + (Tm τ w')ᵀ * Tm τ w) j j' =
      ∑ s, ∑ s', w s * w' s' * ∑ i, (τ i s j * τ i s' j' + τ i s' j * τ i s j') := by
    simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Tm, of_apply, vecMul, dotProduct]
    have e1 : ∀ i, (∑ s, w s * τ i s j) * (∑ s', w' s' * τ i s' j') + (∑ s', w' s' * τ i s' j) * (∑ s, w s * τ i s j') =
        ∑ s, ∑ s', w s * w' s' * (τ i s j * τ i s' j' + τ i s' j * τ i s j') := by
      intro i
      rw [Finset.sum_mul_sum, mul_comm (∑ s', w' s' * τ i s' j), Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s' _ => by ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s' _ => by rw [Finset.mul_sum]
  rw [e]
  unfold Tn at h
  simp only [h]
  by_cases hj : j = j'
  · subst hj
    simp [dotProduct, Finset.mul_sum, mul_comm]
  · simp [hj]

noncomputable def Bh (τ : Fin 15 → Matrix (Fin 7) (Fin 9) ℂ) : Matrix (Fin 7) (Fin 9) Sr :=
  Matrix.of fun s j => ∑ i, MvPolynomial.C (τ i s j) * MvPolynomial.X i

/-- The vector W c. -/
noncomputable def fv (W : Matrix (Fin 7) (Fin 7) Sr) (c : Fin 7 → ℂ) : Fin 7 → Sr := W *ᵥ (fun t => MvPolynomial.C (c t))

noncomputable def JJ (q : Sr) (W : Matrix (Fin 7) (Fin 7) Sr) : Set (MvPolynomial (Fin 7) ℂ) :=
  {p | ∀ c : Fin 7 → ℂ, q ∣ MvPolynomial.aeval (fv W c) p}

variable {κ : Type} [Field κ] [CharZero κ] [Algebra ℂ κ]

/-- Rotation derivatives. -/
noncomputable def rot (X : Matrix (Fin 7) (Fin 7) ℂ) (p : MvPolynomial (Fin 7) ℂ) : MvPolynomial (Fin 7) ℂ :=
  ∑ s, (∑ t, MvPolynomial.C (X s t) * MvPolynomial.X t) * MvPolynomial.pderiv s p

lemma map_dmul (φ : Sr →ₐ[ℂ] κ) (i : Fin 15) {l m n : ℕ} (M : Matrix (Fin l) (Fin m) Sr) (N : Matrix (Fin m) (Fin n) Sr) :
    (M * N).map (fun x => φ (MvPolynomial.pderiv i x)) =
      M.map (fun x => φ (MvPolynomial.pderiv i x)) * N.map φ + M.map φ * N.map (fun x => φ (MvPolynomial.pderiv i x)) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, map_add, smul_eq_mul, map_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 1600000 in
lemma glob (φ : Sr →ₐ[ℂ] κ) (q : Sr) (hq : ∀ f, φ f = 0 ↔ q ∣ f) (τ : Fin 15 → Matrix (Fin 7) (Fin 9) ℂ) (hτ : Tn τ)
    (A : Matrix (Fin 7) (Fin 9) Sr) (X0 W : Matrix (Fin 7) (Fin 7) Sr) (d : Sr) (h1 : W * Bh τ = (q * d) • A) (h2 : Wᵀ = -W)
    (h3 : W * W = ((q * d) * (q * d)) • X0) (h4 : ∃ i j, ¬ q ∣ W i j) :
    (∀ p ∈ JJ q W, ∀ X : Matrix (Fin 7) (Fin 7) ℂ, Xᵀ = -X → rot X p ∈ JJ q W) ∧
    ∀ c, (Tm (fun i => (τ i).map (algebraMap ℂ κ)) (φ ∘ fv W c)).rank ≤ 5 := by
  have φq : φ q = 0 := (hq q).2 dvd_rfl
  let β : Fin 15 → Matrix (Fin 7) (Fin 9) κ := fun i => (τ i).map (algebraMap ℂ κ)
  let δ : Fin 15 → Sr → κ := fun i x => φ (MvPolynomial.pderiv i x)
  have δq : ∀ i (a b : Sr), δ i (q * a * b) = δ i q * (φ a * φ b) := by
    intro i a b
    simp only [δ, Derivation.leibniz, map_add, smul_eq_mul, map_mul, φq]; ring
  let Φ : (Fin 15 → κ) →ₗ[κ] κ := dotProductBilin κ κ (fun i => δ i q)
  have hΦ : ∀ v, Φ v = ∑ i, δ i q * v i := fun v => rfl
  let D : (Fin 15 → κ) →ₗ[κ] Matrix (Fin 7) (Fin 7) κ :=
    { toFun := fun v => ∑ i, v i • W.map (δ i)
      map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a b => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hD : ∀ v, D v = ∑ i, v i • W.map (δ i) := fun v => rfl
  have nm : ∀ w w' : Fin 7 → κ, (Tm β w)ᵀ * Tm β w' + (Tm β w')ᵀ * Tm β w = (2 * (w ⬝ᵥ w')) • 1 := by
    refine nm_of fun s s' j j' => ?_
    have := congrArg (algebraMap ℂ κ) (hτ s s' j j')
    simp only [map_sum, map_add, map_mul, apply_ite (algebraMap ℂ κ), map_ofNat, map_zero] at this
    exact this
  have hWs : (W.map φ)ᵀ = -W.map φ := by
    have := congrArg (fun M => M.map φ) h2
    ext i j
    have := congrFun (congrFun this i) j
    simpa using this
  have hW0 : W.map φ ≠ 0 := by
    obtain ⟨i, j, hij⟩ := h4
    intro h
    exact hij ((hq _).1 (congrFun (congrFun h i) j))
  have hW2 : W.map φ * W.map φ = 0 := by
    rw [← Matrix.map_mul, h3]; ext i j; simp [φq]
  have hWB : W.map φ * (Bh τ).map φ = 0 := by
    rw [← Matrix.map_mul, h1]; ext i j; simp [φq]
  have hBδ : ∀ i, (Bh τ).map (δ i) = β i := by
    intro i
    ext s j
    simp only [Matrix.map_apply, δ, Bh, of_apply, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, smul_zero, add_zero,
      smul_eq_mul, map_mul, β]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, map_one, mul_one, mul_zero, add_zero]; exact φ.commutes _
    · intro b _ hb; simp [Pi.single_apply, hb.symm]
    · simp
  have d1 : ∀ v, Φ v = 0 → D v * (Bh τ).map φ + W.map φ * (∑ i, v i • β i) = 0 := by
    intro v hv
    have e : ∀ i, W.map (δ i) * (Bh τ).map φ + W.map φ * β i = (δ i q * φ d) • A.map φ := by
      intro i
      rw [← hBδ i, ← map_dmul φ i W (Bh τ), h1]
      ext a b
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [show φ (MvPolynomial.pderiv i (q * d * A a b)) = δ i (q * d * A a b) from rfl, δq]; ring
    rw [hD, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
    have : ∀ i, v i • W.map (δ i) * (Bh τ).map φ + W.map φ * v i • β i = (δ i q * v i) • (φ d • A.map φ) := by
      intro i
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, e, smul_smul, smul_smul]; congr 1; ring
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_smul, ← hΦ, hv, zero_smul]
  have d2 : ∀ v, (D v)ᵀ = -D v := by
    intro v
    rw [hD, transpose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext a b
    have := congrFun (congrFun h2 a) b
    simp only [transpose_apply, Matrix.neg_apply] at this
    simp only [transpose_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.neg_apply, smul_eq_mul, this, δ, map_neg, mul_neg]
  have d3 : ∀ v, Φ v = 0 → D v * W.map φ + W.map φ * D v = 0 := by
    intro v _
    have e : ∀ i, W.map (δ i) * W.map φ + W.map φ * W.map (δ i) = 0 := by
      intro i
      rw [← map_dmul φ i W W, h3]
      ext a b
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      have t : q * d * (q * d) * X0 a b = q * (d * (q * d)) * X0 a b := by ring
      rw [t]
      refine (δq i _ _).trans ?_
      simp only [map_mul, φq, zero_mul, mul_zero]
    rw [hD, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, e, smul_zero]
  have hfv : ∀ c, φ ∘ fv W c = W.map φ *ᵥ (fun t => algebraMap ℂ κ (c t)) := by
    intro c
    ext s
    simp only [Function.comp, fv, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
    exact Finset.sum_congr rfl fun t _ => by congr 1; exact φ.commutes _
  have ae : ∀ (f : Fin 7 → Sr) (p : MvPolynomial (Fin 7) ℂ), φ (MvPolynomial.aeval f p) = MvPolynomial.aeval (φ ∘ f) p := by
    intro f p
    exact MvPolynomial.comp_aeval_apply (R := ℂ) (f := f) φ p
  have main : ∀ p ∈ JJ q W, ∀ c, (∀ v, Φ v = 0 → (fun s => φ (MvPolynomial.aeval (fv W c) (MvPolynomial.pderiv s p))) ⬝ᵥ
        (D v *ᵥ (fun t => algebraMap ℂ κ (c t))) = 0) ∧
      ∀ e, (fun s => φ (MvPolynomial.aeval (fv W c) (MvPolynomial.pderiv s p))) ⬝ᵥ (W.map φ *ᵥ e) = 0 := by
    intro p hp c
    constructor
    · intro v hv
      obtain ⟨h, hh⟩ := hp c
      have e : ∀ i, ∑ s, φ (MvPolynomial.aeval (fv W c) (MvPolynomial.pderiv s p)) *
          (W.map (δ i) *ᵥ (fun t => algebraMap ℂ κ (c t))) s = δ i q * φ h := by
        intro i
        have a := congrArg (δ i) hh
        rw [show q * h = q * h * 1 by ring, δq, map_one, mul_one] at a
        rw [← a]
        simp only [δ]
        rw [chain, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul]
        congr 1
        simp only [fv, mulVec, dotProduct, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, zero_add, smul_eq_mul, map_mul,
          Matrix.map_apply]
        exact Finset.sum_congr rfl fun t _ => by rw [mul_zero, zero_add, map_mul, mul_comm]; congr 1; exact (φ.commutes _).symm
      rw [hD, sum_mulVec, dotProduct_sum]
      have : ∀ i, (fun s => φ (MvPolynomial.aeval (fv W c) (MvPolynomial.pderiv s p))) ⬝ᵥ
          ((v i • W.map (δ i)) *ᵥ (fun t => algebraMap ℂ κ (c t))) = φ h * (δ i q * v i) := by
        intro i
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct, e]; ring
      rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, ← hΦ, hv, mul_zero]
    · -- polarization in the constant vector
      have es : ∀ t, ∑ s, φ (MvPolynomial.aeval (fv W c) (MvPolynomial.pderiv s p)) * W.map φ s t = 0 := by
        intro t
        let F : Fin 7 → Polynomial κ := fun s => Polynomial.C (φ (fv W c s)) + Polynomial.C (φ (W s t)) * Polynomial.X
        have evF : ∀ (z : κ) (p : MvPolynomial (Fin 7) ℂ), Polynomial.eval z (MvPolynomial.aeval F p) =
            MvPolynomial.aeval (fun s => Polynomial.eval z (F s)) p := by
          intro z p
          have := MvPolynomial.comp_aeval_apply (R := ℂ) (f := F) ((Polynomial.aeval (R := κ) z).restrictScalars ℂ) p
          simpa [Polynomial.coe_aeval_eq_eval] using this
        have z0 : MvPolynomial.aeval F p = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
          refine Set.Infinite.mono (s := Set.range (algebraMap ℂ κ)) ?_ (Set.infinite_range_of_injective (algebraMap ℂ κ).injective)
          rintro _ ⟨z, rfl⟩
          show Polynomial.eval _ _ = 0
          rw [evF]
          have := (hq _).2 (hp (c + Pi.single t z))
          rw [ae] at this
          rw [← this]
          congr 2
          ext s
          simp only [F, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Function.comp]
          have : fv W (c + Pi.single t z) s = fv W c s + W s t * MvPolynomial.C z := by
            simp only [fv, mulVec, dotProduct, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single t] <;> simp +contextual [Pi.single_apply]
          rw [this, map_add, map_mul]
          congr 2
          exact (φ.commutes _).symm
        have c1 := chain ((Polynomial.derivative' (R := κ)).restrictScalars ℂ) F p
        have c2 := congrArg (Polynomial.eval 0) c1
        rw [z0, map_zero, Polynomial.eval_zero, Polynomial.eval_finsetSum] at c2
        rw [c2]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Polynomial.eval_mul, evF, ae]
        congr 1
        · congr 2; ext s; simp [F]
        · show _ = Polynomial.eval 0 (Polynomial.derivative (F s))
          simp [F]
      intro e
      simp only [dotProduct, mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      have := congrArg (· * e t) (es t)
      simp only [Finset.sum_mul, zero_mul] at this
      rw [← this]
      exact Finset.sum_congr rfl fun s _ => by ring
  constructor
  · intro p hp X hX c
    rw [← hq]
    obtain ⟨m1, m2⟩ := main p hp c
    have k := (core β nm (W.map φ) hWs hW0 hW2 _ hWB Φ D d1 d2 d3 _ _ m1 m2).2 (X.map (algebraMap ℂ κ)) (by
      ext i j
      have := congrFun (congrFun hX i) j
      simp only [transpose_apply, Matrix.neg_apply] at this
      simp [this])
    rw [← k, ← hfv, rot, map_sum, map_sum, dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, map_mul, mul_comm]
    congr 1
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, mulVec, dotProduct, Matrix.map_apply, Function.comp]
    exact Finset.sum_congr rfl fun t _ => by
      congr 1
      rw [MvPolynomial.algHom_C]; exact φ.commutes _
  · intro c
    rw [hfv]
    exact (core β nm (W.map φ) hWs hW0 hW2 _ hWB Φ D d1 d2 d3 _ 0 (by simp) (by simp)).1
end alg3
end

section

open Matrix
section alg4
open scoped ComplexOrder in
lemma posC (w : Fin 7 → ℂ) (hw : w ≠ 0) : star w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_star_self_eq_zero.1 h)
/-- An isotropic vector that is not orthogonal to two given ones. -/
lemma wstar {w0 w1 : Fin 7 → ℂ} (h0 : w0 ≠ 0) (h1 : w1 ≠ 0) (i0 : w0 ⬝ᵥ w0 = 0) (i1 : w1 ⬝ᵥ w1 = 0) :
    ∃ w : Fin 7 → ℂ, w ⬝ᵥ w = 0 ∧ w ⬝ᵥ w0 ≠ 0 ∧ w ⬝ᵥ w1 ≠ 0 := by
  have pos := posC
  have iso : ∀ w : Fin 7 → ℂ, w ⬝ᵥ w = 0 → star w ⬝ᵥ star w = 0 := fun w hw => by
    have := congrArg star hw
    simpa [dotProduct, mul_comm] using this
  by_cases b : w0 ⬝ᵥ w1 = 0
  · by_cases a : star w1 ⬝ᵥ w0 = 0
    · refine ⟨star w1 + star w0, ?_, ?_, ?_⟩
      · have : star w1 ⬝ᵥ star w0 = 0 := by
          have := congrArg star b
          simpa [dotProduct, mul_comm] using this
        rw [add_dotProduct, dotProduct_add, dotProduct_add, iso _ i0, iso _ i1, dotProduct_comm (star w0) (star w1), this]; simp
      · rw [add_dotProduct, a, zero_add]; exact pos _ h0
      · have : star w0 ⬝ᵥ w1 = 0 := by
          have := congrArg star a
          simpa [dotProduct, mul_comm] using this
        rw [add_dotProduct, this, add_zero]; exact pos _ h1
    · exact ⟨star w1, iso _ i1, a, pos _ h1⟩
  · let f : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := (Matrix.of ![fun s => (w0 s).re, fun s => (w0 s).im, fun s => (w1 s).re, fun s => (w1 s).im]).mulVecLin
    have hf := LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simp)
    obtain ⟨e, he, e0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    have hz : f e = 0 := he
    have z0 := congrFun hz 0
    have z1 := congrFun hz 1
    have z2 := congrFun hz 2
    have z3 := congrFun hz 3
    simp only [f, mulVecLin_apply, mulVec, of_apply, dotProduct, Pi.zero_apply, cons_val_zero, cons_val_one, cons_val] at z0 z1 z2 z3
    obtain ⟨E, hE⟩ : ∃ E : Fin 7 → ℂ, E = fun s => (e s : ℂ) := ⟨_, rfl⟩
    have E0 : E ⬝ᵥ w0 = 0 := by
      apply Complex.ext <;> simp [dotProduct, hE] <;> simpa [mul_comm] using ‹_›
    have E1 : E ⬝ᵥ w1 = 0 := by
      apply Complex.ext <;> simp [dotProduct, hE] <;> simpa [mul_comm] using ‹_›
    have EE : E ⬝ᵥ E ≠ 0 := by
      intro h
      apply e0
      have : e ⬝ᵥ e = 0 := by
        have h' : ((e ⬝ᵥ e : ℝ) : ℂ) = 0 := by rw [← h, hE]; simp [dotProduct]
        exact_mod_cast h'
      exact dotProduct_self_eq_zero.1 this
    refine ⟨w0 + (-(E ⬝ᵥ E) / (2 * (w0 ⬝ᵥ w1))) • w1 + E, ?_, ?_, ?_⟩
    · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, i0, i1, E0, E1, dotProduct_comm w1 w0,
        dotProduct_comm w0 E, dotProduct_comm w1 E]
      field_simp; ring
    · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, i0, E0, dotProduct_comm w1 w0]
      field_simp; simpa using EE
    · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, i1, E1]
      simpa using b

/-- Two isotropic vectors with the same product with an isotropic vector are joined by a nilpotent rotation. -/
lemma nilrot {w0 w1 w : Fin 7 → ℂ} (i0 : w0 ⬝ᵥ w0 = 0) (i1 : w1 ⬝ᵥ w1 = 0) (iw : w ⬝ᵥ w = 0) {β : ℂ} (hβ : β ≠ 0)
    (h0 : w ⬝ᵥ w0 = β) (h1 : w ⬝ᵥ w1 = β) : ∃ X : Matrix (Fin 7) (Fin 7) ℂ, Xᵀ = -X ∧ X *ᵥ (X *ᵥ (X *ᵥ w1)) = 0 ∧
      w1 + X *ᵥ w1 + (1 / 2 : ℂ) • (X *ᵥ (X *ᵥ w1)) = w0 := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (w0 ⬝ᵥ w1) / β := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = w0 - w1 - μ • w := ⟨_, rfl⟩
  have zw : z ⬝ᵥ w = 0 := by
    rw [dotProduct_comm, hz]; simp only [dotProduct_sub, dotProduct_smul, h0, h1, iw, smul_eq_mul]; ring
  have z1 : z ⬝ᵥ w1 = 0 := by
    rw [hz]; simp only [sub_dotProduct, smul_dotProduct, i1, h1, smul_eq_mul, hμ]; field_simp; ring
  have zz : z ⬝ᵥ z = -(2 * μ * β) := by
    conv_lhs => rw [hz]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, i1, i0, h1, h0, iw, smul_eq_mul, dotProduct_comm w0 w,
      dotProduct_comm w1 w, dotProduct_comm w1 w0]
    rw [show w0 ⬝ᵥ w1 = μ * β by rw [hμ]; field_simp]; ring
  let X : Matrix (Fin 7) (Fin 7) ℂ := β⁻¹ • (vecMulVec z w - vecMulVec w z)
  have hX : ∀ v, X *ᵥ v = β⁻¹ • ((w ⬝ᵥ v) • z - (z ⬝ᵥ v) • w) := by
    intro v
    simp only [X, smul_mulVec, sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  have a1 : X *ᵥ w1 = z := by rw [hX, h1, z1, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  have a2 : X *ᵥ z = (2 * μ) • w := by
    rw [hX, dotProduct_comm w z, zw, zz, zero_smul, zero_sub, ← neg_smul, smul_smul]; congr 1; field_simp
  have a3 : X *ᵥ w = 0 := by rw [hX, iw, zw]; simp
  refine ⟨X, ?_, ?_, ?_⟩
  · simp only [X, transpose_smul, transpose_sub, transpose_vecMulVec]
    rw [← smul_neg, neg_sub]
  · rw [a1, a2, mulVec_smul, a3, smul_zero]
  · rw [a1, a2, smul_smul, hz]
    module
end alg4
end

section

open Matrix
section alg5
lemma minor (N : Matrix (Fin 15) (Fin 9) ℂ) (h : 6 ≤ N.rank) :
    ∃ (L : Matrix (Fin 6) (Fin 15) ℂ) (Q : Matrix (Fin 9) (Fin 6) ℂ), (L * N * Q).det ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := LinearMap.range N.mulVecLin) h
  choose r hr using fun i => (f i).2
  let Q : Matrix (Fin 9) (Fin 6) ℂ := Matrix.of fun j i => r i j
  have hc : (N * Q).col = fun i => ((f i : LinearMap.range N.mulVecLin) : Fin 15 → ℂ) := by
    ext i a
    rw [← hr i]; rfl
  have li : LinearIndependent ℂ (N * Q).col := by
    rw [hc]
    exact hf.map' (LinearMap.range N.mulVecLin).subtype (Submodule.ker_subtype _)
  have inj : Function.Injective (N * Q).mulVecLin := Matrix.mulVec_injective_iff.2 li
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (N * Q).mulVecLin (LinearMap.ker_eq_bot.2 inj)
  refine ⟨LinearMap.toMatrix' g, Q, ?_⟩
  have : LinearMap.toMatrix' g * N * Q = 1 := by
    rw [Matrix.mul_assoc]
    have := congrArg LinearMap.toMatrix' hg
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at this
    rw [← this]; congr 1
    exact (LinearMap.toMatrix'_toLin' (N * Q)).symm
  rw [this, det_one]; exact one_ne_zero

/-- A pole forces small rank at every isotropic vector. -/
lemma poleRank (τ : Fin 15 → Matrix (Fin 7) (Fin 9) ℂ) (hτ : Tn τ) (q : Sr) (hq : Prime q)
    (A : Matrix (Fin 7) (Fin 9) Sr) (X0 W : Matrix (Fin 7) (Fin 7) Sr) (d : Sr) (h1 : W * Bh τ = (q * d) • A) (h2 : Wᵀ = -W)
    (h3 : W * W = ((q * d) * (q * d)) • X0) (h4 : ∃ i j, ¬ q ∣ W i j) (w0 : Fin 7 → ℂ) (hw : w0 ≠ 0) (iw : w0 ⬝ᵥ w0 = 0) :
    (Tm τ w0).rank ≤ 5 := by
  by_contra hr
  obtain ⟨L, Q, hLQ⟩ := minor (Tm τ w0) (by omega)
  let I : Ideal Sr := Ideal.span {q}
  haveI : I.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  let κ := FractionRing (Sr ⧸ I)
  let φ : Sr →ₐ[ℂ] κ := (IsScalarTower.toAlgHom ℂ (Sr ⧸ I) κ).comp (Ideal.Quotient.mkₐ ℂ I)
  have hφ : ∀ f, φ f = 0 ↔ q ∣ f := by
    intro f
    show algebraMap (Sr ⧸ I) κ (Ideal.Quotient.mk I f) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (Sr ⧸ I) κ), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  haveI : CharZero κ := charZero_of_injective_algebraMap (algebraMap ℂ κ).injective
  obtain ⟨g1, g2⟩ := glob φ q hφ τ hτ A X0 W d h1 h2 h3 h4
  let TP : Matrix (Fin 15) (Fin 9) (MvPolynomial (Fin 7) ℂ) := Matrix.of fun i j => ∑ s, MvPolynomial.X s * MvPolynomial.C (τ i s j)
  let p : MvPolynomial (Fin 7) ℂ := ((L.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 7) ℂ) : Matrix (Fin 6) (Fin 15) (MvPolynomial (Fin 7) ℂ)) * TP * (Q.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 7) ℂ) : Matrix (Fin 9) (Fin 6) (MvPolynomial (Fin 7) ℂ))).det
  have evp : ∀ {S : Type} [CommRing S] [Algebra ℂ S] (f : Fin 7 → S), MvPolynomial.aeval f p =
      (L.map (algebraMap ℂ S) * Tm (fun i => (τ i).map (algebraMap ℂ S)) f * Q.map (algebraMap ℂ S)).det := by
    intro S _ _ f
    show MvPolynomial.aeval f (Matrix.det _) = _
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
    congr 2
    · congr 1
      · ext i j; simp [MvPolynomial.algHom_C]
      · ext i j; simp [TP, Tm, vecMul, dotProduct, MvPolynomial.algHom_C]
    · ext i j; simp [MvPolynomial.algHom_C]
  have hp : p ∈ JJ q W := by
    intro c
    rw [← hφ, MvPolynomial.comp_aeval_apply (R := ℂ) (f := fv W c) φ p]
    change MvPolynomial.aeval (φ ∘ fv W c) p = 0
    rw [evp]
    by_contra hne
    have r6 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne))
    rw [Fintype.card_fin] at r6
    have := (Matrix.rank_mul_le_left (L.map (algebraMap ℂ κ) * Tm (fun i => (τ i).map (algebraMap ℂ κ)) (φ ∘ fv W c)) (Q.map (algebraMap ℂ κ))).trans
      (Matrix.rank_mul_le_right _ _)
    have := g2 c
    omega
  -- a point of the pole where W is not zero
  obtain ⟨a, b, hab⟩ := h4
  obtain ⟨ζ, z1, z2⟩ : ∃ ζ : Fin 15 → ℂ, MvPolynomial.eval ζ q = 0 ∧ MvPolynomial.eval ζ (W a b) ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hab
    have : W a b ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ I) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      exact hh x (hx q (Ideal.mem_span_singleton_self q))
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, Ideal.IsPrime.radical inferInstance, Ideal.mem_span_singleton] at this
    exact this
  have van : ∀ p ∈ JJ q W, ∀ c, MvPolynomial.eval ((W.map (MvPolynomial.eval ζ)) *ᵥ c) p = 0 := by
    intro p hp c
    obtain ⟨h, hh⟩ := hp c
    have e := congrArg (MvPolynomial.eval ζ) hh
    rw [map_mul, z1, zero_mul] at e
    rw [← e]
    have := MvPolynomial.comp_aeval_apply (R := ℂ) (f := fv W c) (MvPolynomial.aeval ζ) p
    rw [show MvPolynomial.eval ζ (MvPolynomial.aeval (fv W c) p) = MvPolynomial.aeval ζ (MvPolynomial.aeval (fv W c) p) from rfl, this]
    show MvPolynomial.aeval _ p = _
    congr 2
    ext s
    simp [fv, mulVec, dotProduct]
  obtain ⟨V, hV⟩ : ∃ V, V = W.map (MvPolynomial.eval ζ) := ⟨_, rfl⟩
  rw [← hV] at van
  have V2 : V * V = 0 := by
    rw [hV, ← Matrix.map_mul, h3]; ext i j; simp [z1]
  have Vt : Vᵀ = -V := by
    ext i j
    have := congrFun (congrFun h2 i) j
    simp only [transpose_apply, Matrix.neg_apply] at this
    simp [hV, this]
  obtain ⟨w1, hw1⟩ : ∃ w1, w1 = V *ᵥ Pi.single b 1 := ⟨_, rfl⟩
  have w10 : w1 ≠ 0 := by
    intro h
    apply z2
    have := congrFun h a
    rw [hw1, hV] at this
    simpa using this
  have i1 : w1 ⬝ᵥ w1 = 0 := by
    rw [hw1, skew_sw Vt, mulVec_mulVec, V2]; simp
  obtain ⟨w, iw', wn0, wn1⟩ := wstar hw w10 iw i1
  obtain ⟨X, x1, x2, x3⟩ := nilrot (w0 := w0) (w1 := ((w ⬝ᵥ w0) / (w ⬝ᵥ w1)) • w1) (w := w) iw (by simp [smul_dotProduct, dotProduct_smul, i1]) iw' wn0 rfl
    (by rw [dotProduct_smul, smul_eq_mul]; field_simp)
  have fl := flow (JJ q W) (((w ⬝ᵥ w0) / (w ⬝ᵥ w1)) • w1) (fun p hp => by rw [hw1, ← mulVec_smul]; exact van p hp _) X x2
    (fun p hp => g1 p hp X x1) (fun f p => chain (Polynomial.derivative' (R := ℂ)) f p) p hp
  rw [x3] at fl
  apply hLQ
  have := evp w0
  rw [show MvPolynomial.aeval w0 p = MvPolynomial.eval w0 p from rfl, fl] at this
  rw [this]
  congr 2
end alg5
end

section

open Matrix
section alg6

lemma ts0 {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (h : Eᵀ * E = 0) : E = 0 := by
  rw [← conjTranspose_eq_transpose_of_trivial] at h
  exact conjTranspose_mul_self_eq_zero.1 h

/-- The factor r = A Bᵀ (B Bᵀ)⁻¹ at one point. -/
lemma ptw (b a : Matrix (Fin 7) (Fin 9) ℝ) (n : ℝ) (h1 : a * bᵀ + b * aᵀ = 0) (h3 : aᵀ * a = bᵀ * (n • 1 - b * bᵀ) * b)
    (h4 : b * bᵀ * a = a * bᵀ * b) (hd : (b * bᵀ).det ≠ 0) :
    a * bᵀ * (b * bᵀ).adjugate * b = (b * bᵀ).det • a ∧ (a * bᵀ * (b * bᵀ).adjugate)ᵀ = -(a * bᵀ * (b * bᵀ).adjugate) ∧
    (a * bᵀ * (b * bᵀ).adjugate) * (a * bᵀ * (b * bᵀ).adjugate) = ((b * bᵀ).det * (b * bᵀ).det) • (b * bᵀ - n • 1) := by
  obtain ⟨G, hG⟩ : ∃ G, G = b * bᵀ := ⟨_, rfl⟩
  have Gt : Gᵀ = G := by rw [hG, transpose_mul, transpose_transpose]
  rw [← hG] at hd h3 h4 ⊢
  have hu : IsUnit G.det := isUnit_iff_ne_zero.2 hd
  have ad : G.adjugate = G.det • G⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hu, one_smul]
  have i1 : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have i2 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ hu
  have it : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, Gt]
  obtain ⟨K, hK⟩ : ∃ K, K = G⁻¹ := ⟨_, rfl⟩
  rw [← hK] at i1 i2 it ad
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = a * bᵀ * K := ⟨_, rfl⟩
  have e1 : ρ * b = a := by
    have pz : b * (1 - bᵀ * K * b) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hG, i1, Matrix.one_mul, sub_self]
    have : a - ρ * b = a * (1 - bᵀ * K * b) := by
      rw [Matrix.mul_sub, Matrix.mul_one, hρ]; simp only [Matrix.mul_assoc]
    have z : a - ρ * b = 0 := by
      apply ts0
      rw [this, transpose_mul]
      calc _ = (1 - bᵀ * K * b)ᵀ * (aᵀ * a) * (1 - bᵀ * K * b) := by simp only [Matrix.mul_assoc]
        _ = (1 - bᵀ * K * b)ᵀ * bᵀ * (n • 1 - G) * (b * (1 - bᵀ * K * b)) := by rw [h3]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [pz, Matrix.mul_zero]
    exact (sub_eq_zero.1 z).symm
  have cm : K * (a * bᵀ) = a * bᵀ * K := by
    have : G * (a * bᵀ) = a * bᵀ * G := by
      rw [← Matrix.mul_assoc, h4]; rw [Matrix.mul_assoc _ b, ← hG]
    calc K * (a * bᵀ) = K * (a * bᵀ) * (G * K) := by rw [i1, Matrix.mul_one]
      _ = K * (a * bᵀ * G) * K := by simp only [Matrix.mul_assoc]
      _ = K * G * (a * bᵀ) * K := by rw [← this]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [i2, Matrix.one_mul]
  have e2 : ρᵀ = -ρ := by
    have : b * aᵀ = -(a * bᵀ) := eq_neg_of_add_eq_zero_right h1
    rw [hρ, transpose_mul, transpose_mul, transpose_transpose, it, this, Matrix.mul_neg, cm]
  have e3 : ρ * ρ = G - n • 1 := by
    have t : bᵀ * (ρ * ρ) * b = bᵀ * (G - n • 1) * b := by
      calc bᵀ * (ρ * ρ) * b = -((ρ * b)ᵀ * (ρ * b)) := by
            rw [transpose_mul, e2]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        _ = _ := by
            rw [e1, h3, ← neg_sub (n • 1) G]; simp only [Matrix.mul_neg, Matrix.neg_mul]
    have t2 : ∀ Z : Matrix (Fin 7) (Fin 7) ℝ, K * b * (bᵀ * Z * b) * (bᵀ * K) = Z := by
      intro Z
      calc _ = K * (b * bᵀ) * Z * (b * bᵀ * K) := by simp only [Matrix.mul_assoc]
        _ = Z := by rw [← hG, i1, i2, Matrix.one_mul, Matrix.mul_one]
    rw [← t2 (ρ * ρ), t, t2]
  rw [ad]
  simp only [Matrix.mul_smul, Matrix.smul_mul, transpose_smul]
  rw [← hρ, e1, e2, e3, smul_smul]
  exact ⟨rfl, smul_neg _ _, rfl⟩

abbrev Rr := MvPolynomial (Fin 15) ℝ

noncomputable def BR (τ : Fin 15 → Matrix (Fin 7) (Fin 9) ℝ) : Matrix (Fin 7) (Fin 9) Rr :=
  Matrix.of fun s j => ∑ i, MvPolynomial.C (τ i s j) * MvPolynomial.X i
noncomputable def AR (α : Fin 15 → Fin 15 → Matrix (Fin 7) (Fin 9) ℝ) : Matrix (Fin 7) (Fin 9) Rr :=
  Matrix.of fun s j => ∑ i, ∑ k, MvPolynomial.C (α i k s j) * (MvPolynomial.X i * MvPolynomial.X k)
def bb (τ : Fin 15 → Matrix (Fin 7) (Fin 9) ℝ) (y : Fin 15 → ℝ) : Matrix (Fin 7) (Fin 9) ℝ :=
  Matrix.of fun s j => ∑ i, τ i s j * y i
def aa (α : Fin 15 → Fin 15 → Matrix (Fin 7) (Fin 9) ℝ) (y : Fin 15 → ℝ) : Matrix (Fin 7) (Fin 9) ℝ :=
  Matrix.of fun s j => ∑ i, ∑ k, α i k s j * (y i * y k)

lemma evB (τ y) : (BR τ).map (MvPolynomial.eval y) = bb τ y := by
  ext s j; simp [BR, bb]
lemma evA (α y) : (AR α).map (MvPolynomial.eval y) = aa α y := by
  ext s j; simp [AR, aa]

/-- The form B(y) is onto for generic y. -/
lemma gen (τ : Fin 15 → Matrix (Fin 7) (Fin 9) ℝ)
    (nm : ∀ w w' : Fin 7 → ℝ, (Tm τ w)ᵀ * Tm τ w' + (Tm τ w')ᵀ * Tm τ w = (2 * (w ⬝ᵥ w')) • 1) :
    (BR τ * (BR τ)ᵀ).det ≠ 0 := by
  intro h0
  obtain ⟨w, w0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have z : ∀ y, (fun s => MvPolynomial.eval y (w s)) ᵥ* bb τ y = 0 := by
    intro y
    have e : (bb τ y * (bb τ y)ᵀ) *ᵥ (fun s => MvPolynomial.eval y (w s)) = 0 := by
      ext s
      have := congrArg (MvPolynomial.eval y) (congrFun hw s)
      rw [← evB]
      simpa [mulVec, dotProduct, Matrix.mul_apply] using this
    have e2 : ((fun s => MvPolynomial.eval y (w s)) ᵥ* bb τ y) ⬝ᵥ ((fun s => MvPolynomial.eval y (w s)) ᵥ* bb τ y) = 0 := by
      rw [← mulVec_mulVec, mulVec_transpose] at e
      have := congrArg (fun x => (fun s => MvPolynomial.eval y (w s)) ⬝ᵥ x) e
      simpa [dotProduct_mulVec] using this
    exact dotProduct_self_eq_zero.1 e2
  have zp : ∀ j, ∑ s, w s * BR τ s j = 0 := by
    intro j
    apply MvPolynomial.funext
    intro y
    have := congrFun (z y) j
    rw [← evB] at this
    simpa [vecMul, dotProduct] using this
  obtain ⟨y0, s0, hy⟩ : ∃ y0 s0, MvPolynomial.eval y0 (w s0) ≠ 0 := by
    by_contra hh
    push Not at hh
    exact w0 (funext fun s => MvPolynomial.funext fun y => by simpa using hh y s)
  obtain ⟨c, hc⟩ : ∃ c : Fin 7 → ℝ, c = fun s => MvPolynomial.eval y0 (w s) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := fun h => hy (by have := congrFun h s0; rw [hc] at this; exact this)
  have hf := LinearMap.ker_ne_bot_of_finrank_lt (f := (bb τ y0).mulVecLin) (by simp)
  obtain ⟨e, he, e0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
  have he' : bb τ y0 *ᵥ e = 0 := he
  have k : Tm τ c *ᵥ e = 0 := by
    ext i
    have a : ∀ j, ∑ s, (MvPolynomial.eval y0 (MvPolynomial.pderiv i (w s)) * bb τ y0 s j + c s * τ i s j) = 0 := by
      intro j
      have := congrArg (fun p => MvPolynomial.eval y0 (MvPolynomial.pderiv i p)) (zp j)
      simp only [map_sum, Derivation.leibniz, map_add, smul_eq_mul, map_mul, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [add_comm, ← evB, hc]
      congr 1
      · congr 1
        have : MvPolynomial.pderiv i (BR τ s j) = MvPolynomial.C (τ i s j) := by
          simp only [BR, of_apply, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, smul_zero, add_zero, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hb; simp [Pi.single_apply, hb.symm]
          · simp
        rw [this, MvPolynomial.eval_C]
      · rw [Matrix.map_apply, mul_comm]
    have b := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => congrArg (· * e j) (a j)
    simp only [Finset.sum_add_distrib, add_mul, zero_mul, Finset.sum_const_zero, Finset.sum_mul] at b
    have b1 : ∑ j, ∑ s, MvPolynomial.eval y0 (MvPolynomial.pderiv i (w s)) * bb τ y0 s j * e j = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      have := congrFun he' s
      simp only [mulVec, dotProduct, Pi.zero_apply] at this
      simp only [mul_assoc, ← Finset.mul_sum, this, mul_zero]
    rw [b1, zero_add] at b
    simpa [mulVec, dotProduct, Tm, vecMul, Finset.sum_mul] using b
  have n := congrArg (fun M => (M *ᵥ e) ⬝ᵥ e) (nm c c)
  simp only [add_mulVec, ← mulVec_mulVec, k, mulVec_zero, add_zero, zero_dotProduct, smul_mulVec, one_mulVec, smul_dotProduct, smul_eq_mul] at n
  have p1 : c ⬝ᵥ c ≠ 0 := fun h => c0 (dotProduct_self_eq_zero.1 h)
  have p2 : e ⬝ᵥ e ≠ 0 := fun h => e0 (dotProduct_self_eq_zero.1 h)
  have := mul_ne_zero (mul_ne_zero (two_ne_zero (α := ℝ)) p1) p2
  exact this n.symm

/-- The polynomial identities for the factor. -/
lemma polyid (τ : Fin 15 → Matrix (Fin 7) (Fin 9) ℝ) (α : Fin 15 → Fin 15 → Matrix (Fin 7) (Fin 9) ℝ)
    (h1 : ∀ y, aa α y * (bb τ y)ᵀ + bb τ y * (aa α y)ᵀ = 0)
    (h3 : ∀ y, (aa α y)ᵀ * aa α y = (bb τ y)ᵀ * ((y ⬝ᵥ y) • 1 - bb τ y * (bb τ y)ᵀ) * bb τ y)
    (h4 : ∀ y, bb τ y * (bb τ y)ᵀ * aa α y = aa α y * (bb τ y)ᵀ * bb τ y)
    (hd : (BR τ * (BR τ)ᵀ).det ≠ 0) :
    ∃ (W X : Matrix (Fin 7) (Fin 7) Rr), W * BR τ = (BR τ * (BR τ)ᵀ).det • AR α ∧ Wᵀ = -W ∧
      W * W = ((BR τ * (BR τ)ᵀ).det * (BR τ * (BR τ)ᵀ).det) • X := by
  obtain ⟨d, hdd⟩ : ∃ d, d = (BR τ * (BR τ)ᵀ).det := ⟨_, rfl⟩
  have dz : ∀ {m n : ℕ} (P Q : Matrix (Fin m) (Fin n) Rr), (∀ y, MvPolynomial.eval y d ≠ 0 →
      P.map (MvPolynomial.eval y) = Q.map (MvPolynomial.eval y)) → P = Q := by
    intro m n P Q h
    refine Matrix.ext fun i j => ?_
    have : (P i j - Q i j) * d = 0 := by
      apply MvPolynomial.funext
      intro y
      by_cases hy : MvPolynomial.eval y d = 0
      · simp [hy]
      · have := congrFun (congrFun (h y hy) i) j
        simp only [Matrix.map_apply] at this
        simp [this]
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h (hdd ▸ hd)
  let N : Rr := ∑ i, MvPolynomial.X i * MvPolynomial.X i
  let W := AR α * (BR τ)ᵀ * (BR τ * (BR τ)ᵀ).adjugate
  let X := BR τ * (BR τ)ᵀ - N • 1
  have eG : ∀ y, (BR τ * (BR τ)ᵀ).map (MvPolynomial.eval y) = bb τ y * (bb τ y)ᵀ := by
    intro y; rw [Matrix.map_mul, transpose_map, evB]
  have ed : ∀ y, MvPolynomial.eval y d = (bb τ y * (bb τ y)ᵀ).det := by
    intro y; rw [hdd, RingHom.map_det, RingHom.mapMatrix_apply, eG]
  have eW : ∀ y, W.map (MvPolynomial.eval y) = aa α y * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ).adjugate := by
    intro y
    have := RingHom.map_adjugate (MvPolynomial.eval y) (BR τ * (BR τ)ᵀ)
    simp only [RingHom.mapMatrix_apply] at this
    rw [Matrix.map_mul, Matrix.map_mul, this, eG, evA, transpose_map, evB]
  have eX : ∀ y, X.map (MvPolynomial.eval y) = bb τ y * (bb τ y)ᵀ - (y ⬝ᵥ y) • 1 := by
    intro y
    rw [← eG]
    ext i j
    simp only [X, N, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, map_sum, MvPolynomial.eval_X, dotProduct,
      Matrix.one_apply, apply_ite (MvPolynomial.eval y), map_one, map_zero]
  refine ⟨W, X, ?_, ?_, ?_⟩
  · rw [← hdd]
    refine dz _ _ fun y hy => ?_
    rw [ed] at hy
    have := (ptw _ _ _ (h1 y) (h3 y) (h4 y) hy).1
    rw [Matrix.map_mul, eW, evB, this, ← ed, ← evA]
    ext i j; simp
  · refine dz _ _ fun y hy => ?_
    rw [ed] at hy
    have := (ptw _ _ _ (h1 y) (h3 y) (h4 y) hy).2.1
    rw [transpose_map, eW, this, ← eW]
    ext i j; simp
  · rw [← hdd]
    refine dz _ _ fun y hy => ?_
    rw [ed] at hy
    have := (ptw _ _ _ (h1 y) (h3 y) (h4 y) hy).2.2
    rw [Matrix.map_mul, eW, this, ← ed, ← eX]
    ext i j; simp

/-- A polynomial factor gives a linear factor. -/
lemma linr (τ : Fin 15 → Matrix (Fin 7) (Fin 9) ℝ) (α : Fin 15 → Fin 15 → Matrix (Fin 7) (Fin 9) ℝ)
    (r : Matrix (Fin 7) (Fin 7) Sr) (h : r * (BR τ).map (MvPolynomial.map (algebraMap ℝ ℂ)) = (AR α).map (MvPolynomial.map (algebraMap ℝ ℂ)))
    (hs : rᵀ = -r) : ∃ ρ : Fin 15 → Matrix (Fin 7) (Fin 7) ℝ, (∀ i, (ρ i)ᵀ = -ρ i) ∧ ∀ y, (∑ i, y i • ρ i) * bb τ y = aa α y := by
  refine ⟨fun i => Matrix.of fun s t => (MvPolynomial.eval 0 (MvPolynomial.pderiv i (r s t))).re, fun i => ?_, fun y => ?_⟩
  · ext s t
    have := congrFun (congrFun hs s) t
    simp only [transpose_apply, Matrix.neg_apply] at this
    simp [this]
  · ext s j
    let f : Fin 15 → Polynomial ℂ := fun i => Polynomial.C (y i : ℂ) * Polynomial.X
    have a := congrArg (MvPolynomial.aeval f) (congrFun (congrFun h s) j)
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply] at a
    have b : ∀ u, MvPolynomial.aeval f (MvPolynomial.map (algebraMap ℝ ℂ) (BR τ u j)) = Polynomial.C ((bb τ y u j : ℝ) : ℂ) * Polynomial.X := by
      intro u
      simp only [BR, bb, of_apply, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.algHom_C, f,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]; rfl
    have c : MvPolynomial.aeval f (MvPolynomial.map (algebraMap ℝ ℂ) (AR α s j)) = Polynomial.C ((aa α y s j : ℝ) : ℂ) * Polynomial.X * Polynomial.X := by
      simp only [AR, aa, of_apply, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.algHom_C, f,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [show (algebraMap ℂ (Polynomial ℂ)) ((algebraMap ℝ ℂ) (α i k s j)) = Polynomial.C ((α i k s j : ℝ) : ℂ) from rfl]
      ring
    simp only [b, c] at a
    simp only [← mul_assoc, ← Finset.sum_mul] at a
    have a2 := mul_right_cancel₀ Polynomial.X_ne_zero a
    have a3 := congrArg (fun p => (Polynomial.eval 0 (Polynomial.derivative p)).re) a2
    simp only [Polynomial.derivative_sum, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, mul_zero, zero_mul, add_zero,
      zero_add, mul_one, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Complex.re_sum, Complex.ofReal_re, Complex.re_mul_ofReal] at a3
    rw [← a3]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    have c1 := chain (Polynomial.derivative' (R := ℂ)) f (r s u)
    have c2 := congrArg (fun p => (Polynomial.eval 0 p).re) c1
    simp only [Polynomial.derivative'_apply] at c2
    rw [c2]
    simp only [Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul, Polynomial.eval_finsetSum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ev : Polynomial.eval 0 (MvPolynomial.aeval f (MvPolynomial.pderiv i (r s u))) = MvPolynomial.eval 0 (MvPolynomial.pderiv i (r s u)) := by
      have := MvPolynomial.comp_aeval_apply (R := ℂ) (f := f) (Polynomial.aeval (R := ℂ) (0 : ℂ)) (MvPolynomial.pderiv i (r s u))
      simp only [Polynomial.coe_aeval_eq_eval] at this
      rw [this]
      have z : (fun i => Polynomial.eval 0 (f i)) = 0 := by ext i; simp [f]
      rw [z]; rfl
    have dd : Polynomial.eval 0 (Polynomial.derivative (f i)) = (y i : ℂ) := by simp [f]
    rw [Polynomial.eval_mul, ev, dd, Complex.re_mul_ofReal, mul_comm]
end alg6
end

section

open Matrix
section alg7
/-- Either the rational factor is linear or the complex forms have small rank at isotropic vectors. -/
lemma alg (τ : Fin 15 → Matrix (Fin 7) (Fin 9) ℝ) (α : Fin 15 → Fin 15 → Matrix (Fin 7) (Fin 9) ℝ) (hτ : Tn τ)
    (h1 : ∀ y, aa α y * (bb τ y)ᵀ + bb τ y * (aa α y)ᵀ = 0)
    (h3 : ∀ y, (aa α y)ᵀ * aa α y = (bb τ y)ᵀ * ((y ⬝ᵥ y) • 1 - bb τ y * (bb τ y)ᵀ) * bb τ y)
    (h4 : ∀ y, bb τ y * (bb τ y)ᵀ * aa α y = aa α y * (bb τ y)ᵀ * bb τ y) :
    (∃ ρ : Fin 15 → Matrix (Fin 7) (Fin 7) ℝ, (∀ i, (ρ i)ᵀ = -ρ i) ∧ ∀ y, (∑ i, y i • ρ i) * bb τ y = aa α y) ∨
    ∀ w0 : Fin 7 → ℂ, w0 ≠ 0 → w0 ⬝ᵥ w0 = 0 → (Tm (fun i => (τ i).map (algebraMap ℝ ℂ)) w0).rank ≤ 5 := by
  have hd := gen τ (nm_of hτ)
  obtain ⟨W, X, e1, e2, e3⟩ := polyid τ α h1 h3 h4 hd
  obtain ⟨d, hdd⟩ : ∃ d, d = (BR τ * (BR τ)ᵀ).det := ⟨_, rfl⟩
  rw [← hdd] at hd e1 e3
  obtain ⟨m, hm⟩ : ∃ m : Rr →+* Sr, m = MvPolynomial.map (algebraMap ℝ ℂ) := ⟨_, rfl⟩
  have hd' : m d ≠ 0 := by
    intro h
    apply hd
    apply MvPolynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    rw [← hm, h, map_zero]
  have f1 : W.map m * (BR τ).map m = m d • (AR α).map m := by
    rw [← Matrix.map_mul, e1]; ext i j : 2; simp
  have f2 : (W.map m)ᵀ = -(W.map m) := by
    rw [← transpose_map, e2]; ext i j : 2; simp
  have f3 : W.map m * W.map m = (m d * m d) • X.map m := by
    rw [← Matrix.map_mul, e3]; ext i j : 2; simp
  rcases pole ((BR τ).map m) ((AR α).map m) (X.map m) (m d) hd' (W.map m) f1 f2 f3 with ⟨r, r1, r2⟩ | ⟨q, d', W', q1, q2, q3, q4, q5⟩
  · left
    rw [hm] at r1
    exact linr τ α r r1 r2
  · right
    intro w0 w1 w2
    have hB : (BR τ).map m = Bh (fun i => (τ i).map (algebraMap ℝ ℂ)) := by
      ext i j : 2; simp [BR, Bh, hm]
    rw [hB] at q2
    refine poleRank _ ?_ q q1 _ _ W' d' q2 q3 q4 q5 w0 w1 w2
    intro s s' j j'
    have := congrArg (algebraMap ℝ ℂ) (hτ s s' j j')
    simp only [map_sum, map_add, map_mul] at this
    simp only [Matrix.map_apply]
    rw [this]; split_ifs <;> simp

/-- A polynomial matrix that dies between generic onto forms is zero. -/
lemma dens (τ : Fin 15 → Matrix (Fin 7) (Fin 9) ℝ) (α : Fin 15 → Fin 15 → Matrix (Fin 7) (Fin 9) ℝ) (hτ : Tn τ)
    (h3 : ∀ y, (aa α y)ᵀ * aa α y = (bb τ y)ᵀ * ((y ⬝ᵥ y) • 1 - bb τ y * (bb τ y)ᵀ) * bb τ y)
    (ρ : Fin 15 → Matrix (Fin 7) (Fin 7) ℝ) (hr : ∀ y, (∑ i, y i • ρ i) * bb τ y = aa α y) (y : Fin 15 → ℝ) :
    (∑ i, y i • ρ i)ᵀ * (∑ i, y i • ρ i) + bb τ y * (bb τ y)ᵀ = (y ⬝ᵥ y) • 1 := by
  have hd := gen τ (nm_of hτ)
  let P : Matrix (Fin 7) (Fin 7) Rr := Matrix.of fun s t => ∑ i, MvPolynomial.C (ρ i s t) * MvPolynomial.X i
  let N : Rr := ∑ i, MvPolynomial.X i * MvPolynomial.X i
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix (Fin 7) (Fin 7) Rr, Z = Pᵀ * P + BR τ * (BR τ)ᵀ - N • 1 := ⟨_, rfl⟩
  have ev : ∀ x, Z.map (MvPolynomial.eval x) = (∑ i, x i • ρ i)ᵀ * (∑ i, x i • ρ i) + bb τ x * (bb τ x)ᵀ - (x ⬝ᵥ x) • 1 := by
    intro x
    have a1 : P.map (MvPolynomial.eval x) = ∑ i, x i • ρ i := by
      ext s t; simp [P, Matrix.sum_apply, mul_comm]
    have a2 : (N • (1 : Matrix (Fin 7) (Fin 7) Rr)).map (MvPolynomial.eval x) = (x ⬝ᵥ x) • 1 := by
      ext s t
      by_cases e : s = t
      · subst e; simp [N, dotProduct]
      · simp [e]
    rw [hZ, Matrix.map_sub _ (fun a b => map_sub _ a b), Matrix.map_add _ (fun a b => map_add _ a b), Matrix.map_mul, Matrix.map_mul, a2, transpose_map, transpose_map, a1, evB]
  have z1 : (BR τ)ᵀ * Z * BR τ = 0 := by
    refine Matrix.ext fun i j => MvPolynomial.funext fun x => ?_
    have k : ((BR τ)ᵀ * Z * BR τ).map (MvPolynomial.eval x) = 0 := by
      rw [Matrix.map_mul, Matrix.map_mul, ev, transpose_map, evB]
      have k3 := h3 x
      rw [← hr x, transpose_mul] at k3
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] at k3 ⊢
      rw [k3]; abel
    have := congrFun (congrFun k i) j
    simpa using this
  obtain ⟨G, hG⟩ : ∃ G, G = BR τ * (BR τ)ᵀ := ⟨_, rfl⟩
  rw [← hG] at hd
  have z2 : G * Z * G = 0 := by
    rw [hG]
    calc _ = BR τ * ((BR τ)ᵀ * Z * BR τ) * (BR τ)ᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [z1]; simp
  have z3 : (G.det * G.det) • Z = 0 := by
    calc (G.det * G.det) • Z = (G.adjugate * G) * Z * (G * G.adjugate) := by
          rw [adjugate_mul, mul_adjugate]; simp [smul_smul]
      _ = G.adjugate * (G * Z * G) * G.adjugate := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [z2]; simp
  have z4 : Z = 0 := (smul_eq_zero.1 z3).resolve_left (mul_ne_zero hd hd)
  have := ev y
  rw [z4] at this
  have t : (0 : Matrix (Fin 7) (Fin 7) Rr).map (MvPolynomial.eval y) = 0 := by ext; simp
  rw [t] at this
  exact (sub_eq_zero.1 this.symm)
end alg7
end

section

open Matrix
section cl
/-- Seven anticommuting complex structures: some vector w satisfies J_a J_b w = ± J_c w for the lines through the first point. -/
lemma cvec (J : Fin 7 → Matrix (Fin 16) (Fin 16) ℝ) (h2 : ∀ s, J s * J s = -1) (h3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s)) :
    ∃ w : Fin 16 → ℝ, w ≠ 0 ∧ (∃ e : ℝ, e * e = 1 ∧ (J 0 * J 1 * J 2) *ᵥ w = e • w) ∧
      (∃ e : ℝ, e * e = 1 ∧ (J 0 * J 3 * J 4) *ᵥ w = e • w) ∧ (∃ e : ℝ, e * e = 1 ∧ (J 0 * J 5 * J 6) *ᵥ w = e • w) := by
  have sq : ∀ a b, (0 : Fin 7) ≠ a → 0 ≠ b → a ≠ b → (J 0 * J a * J b) * (J 0 * J a * J b) = 1 := by
    intro a b h0a h0b hab
    have e1 := h3 0 a h0a; have e2 := h3 0 b h0b; have e3 := h3 a b hab
    have q0 := h2 0; have qa := h2 a; have qb := h2 b
    generalize J 0 = x at *; generalize J a = y at *; generalize J b = z at *
    calc x * y * z * (x * y * z) = x * y * (z * x) * y * z := by noncomm_ring
      _ = x * y * (-(x * z)) * y * z := by rw [e2, neg_neg]
      _ = -(x * (y * x) * z * y * z) := by noncomm_ring
      _ = -(x * (-(x * y)) * z * y * z) := by rw [e1, neg_neg]
      _ = (x * x) * y * (z * y) * z := by noncomm_ring
      _ = (x * x) * y * (-(y * z)) * z := by rw [e3, neg_neg]
      _ = -((x * x) * (y * y) * (z * z)) := by noncomm_ring
      _ = 1 := by rw [q0, qa, qb]; noncomm_ring
  have cm : ∀ a b c d, (0 : Fin 7) ≠ a → 0 ≠ b → 0 ≠ c → 0 ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      (J 0 * J a * J b) * (J 0 * J c * J d) = (J 0 * J c * J d) * (J 0 * J a * J b) := by
    intro a b c d h0a h0b h0c h0d hac had hbc hbd
    -- J 0 commutes with J a J b, and so do J a J b and J c J d
    have k : ∀ x y z : Matrix (Fin 16) (Fin 16) ℝ, z * x = -(x * z) → z * y = -(y * z) → z * (x * y) = x * y * z := by
      intro x y z p q
      calc z * (x * y) = (z * x) * y := by rw [Matrix.mul_assoc]
        _ = -(x * (z * y)) := by rw [p]; noncomm_ring
        _ = x * y * z := by rw [q]; noncomm_ring
    have p1 := k (J a) (J b) (J 0) (h3 _ _ h0a) (h3 _ _ h0b)
    have p2 := k (J c) (J d) (J 0) (h3 _ _ h0c) (h3 _ _ h0d)
    have p3 := k (J a) (J b) (J c) (h3 _ _ hac.symm) (h3 _ _ hbc.symm)
    have p4 := k (J a) (J b) (J d) (h3 _ _ had.symm) (h3 _ _ hbd.symm)
    rw [Matrix.mul_assoc (J 0) (J a), Matrix.mul_assoc (J 0) (J c)]
    generalize J a * J b = u at *
    have p5 : u * (J c * J d) = J c * J d * u := by
      rw [← Matrix.mul_assoc, ← p3, Matrix.mul_assoc, ← p4, Matrix.mul_assoc]
    generalize J c * J d = v at *
    generalize J 0 = x at *
    calc x * u * (x * v) = x * (u * x) * v := by simp only [Matrix.mul_assoc]
      _ = x * x * (u * v) := by rw [← p1]; simp only [Matrix.mul_assoc]
      _ = x * (x * v) * u := by rw [p5]; simp only [Matrix.mul_assoc]
      _ = x * (v * x) * u := by rw [← p2]
      _ = x * v * (x * u) := by simp only [Matrix.mul_assoc]
  -- one step: an eigenvector of S that stays in a given invariant condition
  have step : ∀ (S : Matrix (Fin 16) (Fin 16) ℝ), S * S = 1 → ∀ v : Fin 16 → ℝ, v ≠ 0 →
      ∃ (e α β : ℝ), e * e = 1 ∧ α • v + β • (S *ᵥ v) ≠ 0 ∧ S *ᵥ (α • v + β • (S *ᵥ v)) = e • (α • v + β • (S *ᵥ v)) := by
    intro S hS v hv
    have hh : S *ᵥ (S *ᵥ v) = v := by rw [mulVec_mulVec, hS, one_mulVec]
    by_cases h : v + S *ᵥ v = 0
    · refine ⟨-1, 1, 0, by norm_num, by simpa using hv, ?_⟩
      simp only [one_smul, zero_smul, add_zero]
      linear_combination (norm := module) h
    · refine ⟨1, 1, 1, by norm_num, by simpa using h, ?_⟩
      simp only [one_smul, mulVec_add, hh]; exact add_comm _ _
  have keep : ∀ (S P : Matrix (Fin 16) (Fin 16) ℝ), S * P = P * S → ∀ (v : Fin 16 → ℝ) (e α β : ℝ), P *ᵥ v = e • v →
      P *ᵥ (α • v + β • (S *ᵥ v)) = e • (α • v + β • (S *ᵥ v)) := by
    intro S P hc v e α β hp
    rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, ← hc, ← mulVec_mulVec, hp, mulVec_smul]
    module
  obtain ⟨e1, a1, b1, n1, z1, w1⟩ := step _ (sq 1 2 (by decide) (by decide) (by decide)) (fun _ => 1) (by
    intro h; have := congrFun h 0; simp at this)
  obtain ⟨e2, a2, b2, n2, z2, w2⟩ := step _ (sq 3 4 (by decide) (by decide) (by decide)) _ z1
  have w1' := keep _ _ (cm 3 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ a2 b2 w1
  obtain ⟨e3, a3, b3, n3, z3, w3⟩ := step _ (sq 5 6 (by decide) (by decide) (by decide)) _ z2
  have w1'' := keep _ _ (cm 5 6 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ a3 b3 w1'
  have w2' := keep _ _ (cm 5 6 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ a3 b3 w2
  exact ⟨_, z3, ⟨e1, n1, w1''⟩, ⟨e2, n2, w2'⟩, ⟨e3, n3, w3⟩⟩
end cl
end

section

open Matrix
section cx
/-- Small complex rank forces a large common real image. -/
lemma hyp8 (T1 T2 : Matrix (Fin 15) (Fin 9) ℝ) (i2 : T2ᵀ * T2 = 1)
    (hr : (T1.map (algebraMap ℝ ℂ) + Complex.I • T2.map (algebraMap ℝ ℂ)).rank ≤ 5) :
    ∃ m : Fin 9 → ℝ, m ≠ 0 ∧ ∀ p, p ⬝ᵥ m = 0 → ∃ q, T1 *ᵥ p = T2 *ᵥ q := by
  obtain ⟨T, hT⟩ : ∃ T, T = T1.map (algebraMap ℝ ℂ) + Complex.I • T2.map (algebraMap ℝ ℂ) := ⟨_, rfl⟩
  rw [← hT] at hr
  have inj : ∀ q, T2 *ᵥ q = 0 → q = 0 := by
    intro q hq
    have := congrArg (T2ᵀ *ᵥ ·) hq
    simpa [mulVec_mulVec, i2] using this
  let S : Submodule ℝ (Fin 9 → ℝ) := (LinearMap.range T2.mulVecLin).comap T1.mulVecLin
  let N : Submodule ℂ (Fin 9 → ℂ) := LinearMap.ker T.mulVecLin
  have dN : 4 ≤ Module.finrank ℂ N := by
    have := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
    rw [Module.finrank_fin_fun] at this
    have h2 : Module.finrank ℂ (LinearMap.range T.mulVecLin) = T.rank := rfl
    show 4 ≤ Module.finrank ℂ (LinearMap.ker T.mulVecLin)
    omega
  have re : ∀ y : Fin 9 → ℂ, T *ᵥ y = 0 → T1 *ᵥ (fun j => (y j).re) = T2 *ᵥ (fun j => (y j).im) := by
    intro y hy
    ext i
    have := congrArg Complex.re (congrFun hy i)
    rw [hT] at this
    simp [mulVec, dotProduct, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib] at this
    simp only [mulVec, dotProduct]
    linarith
  let ψ : N →ₗ[ℝ] S :=
    { toFun := fun y => ⟨fun j => ((y : Fin 9 → ℂ) j).re, ⟨fun j => ((y : Fin 9 → ℂ) j).im, (re _ y.2).symm⟩⟩
      map_add' := fun x y => by ext j; simp
      map_smul' := fun r x => by ext j; simp }
  have ψi : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h1 : (fun j => ((y : Fin 9 → ℂ) j).re) = 0 := congrArg Subtype.val hy
    have h2 := re _ y.2
    rw [h1, mulVec_zero] at h2
    have h3 := inj _ h2.symm
    ext j
    exact Complex.ext (congrFun h1 j) (congrFun h3 j)
  have dS : 8 ≤ Module.finrank ℝ S := by
    have := LinearMap.finrank_le_finrank_of_injective ψi
    have h2 : Module.finrank ℝ N = 2 * Module.finrank ℂ N := finrank_real_of_complex N
    omega
  by_cases top : S = ⊤
  · refine ⟨Pi.single 0 1, by simp, fun p _ => ?_⟩
    have : p ∈ S := top ▸ Submodule.mem_top
    obtain ⟨q, hq⟩ := this
    exact ⟨q, hq.symm⟩
  · obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.2 top)
    have fm : ∀ p, f p = p ⬝ᵥ (fun j => f (Pi.single j 1)) := by
      intro p
      conv_lhs => rw [← Finset.univ_sum_single p, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (Pi.single j (p j) : Fin 9 → ℝ) = p j • Pi.single j 1 by rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul]
    have dk : Module.finrank ℝ (LinearMap.ker f) ≤ 8 := by
      have k1 : LinearMap.ker f ≠ ⊤ := fun h => f0 (LinearMap.ker_eq_top.1 h)
      have := Submodule.finrank_lt k1
      rw [Module.finrank_fin_fun] at this; omega
    have eq := Submodule.eq_of_le_of_finrank_le hf (dk.trans dS)
    refine ⟨fun j => f (Pi.single j 1), fun h => f0 ?_, fun p hp => ?_⟩
    · ext j; simpa using congrFun h j
    · have : p ∈ S := by rw [eq]; show f p = 0; rw [fm, hp]
      obtain ⟨q, hq⟩ := this
      exact ⟨q, hq.symm⟩
end cx
end

section

open Matrix
section cliff
variable {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}

/-- A linear square root of the Jacobi operators gives a good pair. -/
lemma cliffgood (h : Cur R) (M : (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 7) ℝ) (hg : ∀ z, (M z)ᵀ * M z = (z ⬝ᵥ z) • 1)
    (hj : ∀ z, M z * (M z)ᵀ = Jac R z) :
    ∃ p q : Fin 16 → ℝ, p ⬝ᵥ p = 1 ∧ q ⬝ᵥ q = 1 ∧ Jac R p *ᵥ q = q ∧ ∀ v, v ⬝ᵥ p = 0 → v ⬝ᵥ q = 0 → Jac R p *ᵥ v = Jac R q *ᵥ v := by
  let L : Fin 7 → (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) := fun s =>
    { toFun := fun z a => M z a s
      map_add' := fun x y => by ext a; simp
      map_smul' := fun r x => by ext a; simp }
  obtain ⟨J, hJ⟩ : ∃ J : Fin 7 → Matrix (Fin 16) (Fin 16) ℝ, ∀ s z a, (J s *ᵥ z) a = M z a s :=
    ⟨fun s => LinearMap.toMatrix' (L s), fun s z a => by rw [LinearMap.toMatrix'_mulVec]; rfl⟩
  have g0 : ∀ s t z, (J s *ᵥ z) ⬝ᵥ (J t *ᵥ z) = if s = t then z ⬝ᵥ z else 0 := by
    intro s t z
    have := congrFun (congrFun (hg z) s) t
    simp only [mul_apply, transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    rw [← this]; simp only [dotProduct, hJ]
  have g1 : ∀ s t z z', (J s *ᵥ z) ⬝ᵥ (J t *ᵥ z') + (J s *ᵥ z') ⬝ᵥ (J t *ᵥ z) = if s = t then 2 * (z ⬝ᵥ z') else 0 := by
    intro s t z z'
    have e := g0 s t (z + z')
    simp only [mulVec_add, add_dotProduct, dotProduct_add, g0, dotProduct_comm z' z] at e
    split_ifs at e ⊢ <;> linarith
  have sk0 : ∀ s z, (J s *ᵥ z) ⬝ᵥ z = 0 := by
    intro s z
    by_cases z0 : z ⬝ᵥ z = 0
    · rw [zero_of_sq z0]; simp
    have e := congrArg (fun v => (M z)ᵀ *ᵥ v) (h.zr z)
    simp only [← hj z, ← mulVec_mulVec, mulVec_zero] at e
    rw [mulVec_mulVec, hg, smul_mulVec, one_mulVec] at e
    have := congrFun ((smul_eq_zero.1 e).resolve_left z0) s
    have e2 : ∑ i, M z i s * z i = 0 := by simpa [mulVec, dotProduct] using this
    rw [dotProduct]; simp only [hJ]; exact e2
  have sk1 : ∀ s z z', (J s *ᵥ z) ⬝ᵥ z' = -((J s *ᵥ z') ⬝ᵥ z) := by
    intro s z z'
    have e := sk0 s (z + z')
    simp only [mulVec_add, add_dotProduct, dotProduct_add, sk0] at e
    linarith
  have ext' : ∀ A B : Matrix (Fin 16) (Fin 16) ℝ, (∀ z z', (A *ᵥ z) ⬝ᵥ z' = (B *ᵥ z) ⬝ᵥ z') → A = B := by
    intro A B hh
    ext i j
    have := hh (Pi.single j 1) (Pi.single i 1)
    simpa using this
  have ac : ∀ s t, ∀ z z', ((J s * J t) *ᵥ z) ⬝ᵥ z' + ((J t * J s) *ᵥ z) ⬝ᵥ z' = -(if s = t then 2 * (z ⬝ᵥ z') else 0) := by
    intro s t z z'
    rw [← g1 s t z z', ← mulVec_mulVec, ← mulVec_mulVec, sk1 s, sk1 t _ z']
    rw [dotProduct_comm (J t *ᵥ z') (J s *ᵥ z)]; ring
  have J2 : ∀ s, J s * J s = -1 := fun s => ext' _ _ fun z z' => by
    have := ac s s z z'
    simp only [if_true] at this
    rw [neg_mulVec, one_mulVec, neg_dotProduct]; linarith
  have J3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s) := fun s t st => ext' _ _ fun z z' => by
    have := ac s t z z'
    simp only [if_neg st] at this
    rw [neg_mulVec, neg_dotProduct]; linarith
  have ja : ∀ z v, Jac R z *ᵥ v = ∑ s, ((J s *ᵥ z) ⬝ᵥ v) • (J s *ᵥ z) := by
    intro z v
    rw [← hj, ← mulVec_mulVec]
    ext a
    simp only [mulVec, dotProduct, transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := hJ s z
    simp only [mulVec, dotProduct] at this
    simp only [this]; ring
  obtain ⟨w, w0, ⟨e1, s1, c1⟩, ⟨e2, s2, c2⟩, ⟨e3, s3, c3⟩⟩ := cvec J J2 J3
  obtain ⟨r, r0, hr⟩ := scale w0
  obtain ⟨p, hp⟩ : ∃ p, p = r • w := ⟨_, rfl⟩
  rw [← hp] at hr
  have key : ∀ a b, (0 : Fin 7) ≠ a → 0 ≠ b → a ≠ b → ∀ e : ℝ, (J 0 * J a * J b) *ᵥ w = e • w →
      J b *ᵥ (J 0 *ᵥ p) = (-e) • (J a *ᵥ p) ∧ J a *ᵥ (J 0 *ᵥ p) = e • (J b *ᵥ p) := by
    intro a b h0a h0b hab e he
    have he' : (J 0 * J a * J b) *ᵥ p = e • p := by rw [hp, mulVec_smul, he, smul_comm]
    have q1 := J3 0 a h0a; have q2 := J3 0 b h0b; have q3 := J3 a b hab
    have q4 := J2 a; have q5 := J2 b
    constructor
    · have k := congrArg (J a *ᵥ ·) he'
      simp only [mulVec_mulVec, mulVec_smul] at k
      rw [mulVec_mulVec, neg_smul, ← k, ← neg_mulVec]
      congr 1
      calc J b * J 0 = -((-1 : Matrix (Fin 16) (Fin 16) ℝ) * (J b * J 0)) := by simp
        _ = -(J a * J a * (J b * J 0)) := by rw [q4]
        _ = -(J a * J a * (-(J 0 * J b))) := by rw [q2]; simp
        _ = J a * (J a * J 0) * J b := by noncomm_ring
        _ = J a * (-(J 0 * J a)) * J b := by rw [q1]; simp
        _ = -(J a * (J 0 * J a * J b)) := by noncomm_ring
    · have k := congrArg (J b *ᵥ ·) he'
      simp only [mulVec_mulVec, mulVec_smul] at k
      rw [mulVec_mulVec, ← k]
      congr 1
      calc J a * J 0 = -(J 0 * J a) := by rw [q1]; simp
        _ = J 0 * J a * (J b * J b) := by rw [q5]; simp
        _ = J 0 * (J a * J b) * J b := by noncomm_ring
        _ = J 0 * (-(J b * J a)) * J b := by rw [q3]
        _ = -((J 0 * J b) * J a * J b) := by noncomm_ring
        _ = -(-(J b * J 0) * J a * J b) := by rw [q2]
        _ = J b * (J 0 * J a * J b) := by noncomm_ring
  obtain ⟨a2, a1⟩ := key 1 2 (by decide) (by decide) (by decide) e1 c1
  obtain ⟨a4, a3⟩ := key 3 4 (by decide) (by decide) (by decide) e2 c2
  obtain ⟨a6, a5⟩ := key 5 6 (by decide) (by decide) (by decide) e3 c3
  refine ⟨p, J 0 *ᵥ p, hr, by rw [g0]; simp [hr], ?_, fun v v1 v2 => ?_⟩
  · rw [ja]
    simp only [g0, hr]; simp
  · have a0 : J 0 *ᵥ (J 0 *ᵥ p) = -p := by rw [mulVec_mulVec, J2, neg_mulVec, one_mulVec]
    rw [ja, ja]
    simp only [Fin.sum_univ_seven, a1, a2, a3, a4, a5, a6, a0]
    simp only [neg_dotProduct, dotProduct_comm p v, dotProduct_comm (J 0 *ᵥ p) v, v1, v2, smul_dotProduct, smul_smul, smul_eq_mul]
    have t : ∀ e x : ℝ, e * e = 1 → e * x * e = x := fun e x he => by linear_combination x * he
    have t' : ∀ e x : ℝ, e * e = 1 → -e * x * -e = x := fun e x he => by linear_combination x * he
    simp only [t _ _ s1, t _ _ s2, t _ _ s3, t' _ _ s1, t' _ _ s2, t' _ _ s3]
    simp only [zero_smul, neg_zero]; abel
end cliff
end

section

open Matrix
section geo
variable {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}

/-- The orthogonal multiplication at the base point u. -/
def TT (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (u w y : Fin 16 → ℝ) : Fin 16 → ℝ := Pol R y w *ᵥ u

lemma TTa (u w w' y : Fin 16 → ℝ) : TT R u (w + w') y = TT R u w y + TT R u w' y := by
  simp only [TT, Pol_add', add_mulVec]
lemma TTs (t : ℝ) (u w y : Fin 16 → ℝ) : TT R u (t • w) y = t • TT R u w y := by
  simp only [TT, Pol_smul', smul_mulVec]
lemma TTa' (u w y y' : Fin 16 → ℝ) : TT R u w (y + y') = TT R u w y + TT R u w y' := by
  simp only [TT, Pol_add, add_mulVec]
lemma TTs' (t : ℝ) (u w y : Fin 16 → ℝ) : TT R u w (t • y) = t • TT R u w y := by
  simp only [TT, Pol_comm R _ w, Pol_smul', smul_mulVec]

/-- Data of a base point: E is the image of J(u), and Y its complement. -/
structure Bp (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (u : Fin 16 → ℝ) : Prop where
  h : Cur R
  hu : u ⬝ᵥ u = 1

variable {u : Fin 16 → ℝ}

lemma eY (B : Bp R u) {e y : Fin 16 → ℝ} (he : Jac R u *ᵥ e = e) (hy : Jac R u *ᵥ y = 0) : e ⬝ᵥ y = 0 := by
  rw [← he, sd (B.h.sy u), hy, dotProduct_zero]
lemma eu (B : Bp R u) {e : Fin 16 → ℝ} (he : Jac R u *ᵥ e = e) : e ⬝ᵥ u = 0 := eY B he (B.h.zr u)
lemma Ee (B : Bp R u) {e : Fin 16 → ℝ} (he : Jac R u *ᵥ e = e) : Jac R e *ᵥ u = (e ⬝ᵥ e) • u := by
  by_cases e0 : e = 0
  · subst e0
    have : Jac R (0 : Fin 16 → ℝ) = 0 := by have := Jac_smul R 0 (0 : Fin 16 → ℝ); simpa using this
    simp [this]
  obtain ⟨r, r0, hr⟩ := scale e0
  have k := B.h.one_of (u := r • e) (v := u) hr (by rw [B.h.ks, mulVec_smul, he, hr, B.hu])
  rw [Jac_smul, smul_mulVec] at k
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at hr
  have q : (r * r) * (e ⬝ᵥ e) = 1 := by linarith
  have q0 : r * r ≠ 0 := mul_ne_zero r0 r0
  have k2 := congrArg (fun x => (e ⬝ᵥ e) • x) k
  simp only [smul_smul] at k2
  rwa [mul_comm, q, one_smul] at k2
lemma Yy (B : Bp R u) {y : Fin 16 → ℝ} (hy : Jac R u *ᵥ y = 0) : Jac R y *ᵥ u = 0 := by
  by_cases e0 : y = 0
  · subst e0
    have : Jac R (0 : Fin 16 → ℝ) = 0 := by have := Jac_smul R 0 (0 : Fin 16 → ℝ); simpa using this
    simp [this]
  obtain ⟨r, r0, hr⟩ := scale e0
  have k := B.h.zero_of (u := r • y) (v := u) hr (by rw [B.h.ks, mulVec_smul, hy, smul_zero, zero_dotProduct])
  rw [Jac_smul, smul_mulVec] at k
  exact (smul_eq_zero.1 k).resolve_left (mul_ne_zero r0 r0)

lemma Tu (B : Bp R u) {w : Fin 16 → ℝ} (hw : Jac R u *ᵥ w = w) : TT R u w u = -w := by
  rw [TT, B.h.pu, hw]

lemma Tn1 (B : Bp R u) {w y : Fin 16 → ℝ} (hw : Jac R u *ᵥ w = w) (hy : Jac R u *ᵥ y = 0) :
    TT R u w y ⬝ᵥ TT R u w y = (w ⬝ᵥ w) * (y ⬝ᵥ y) := by
  have k := B.h.n1 (a := y) (b := w) (by rw [dotProduct_comm]; exact eY B hw hy) u
  rw [Yy B hy, Ee B hw] at k
  simp only [zero_dotProduct, smul_dotProduct, B.hu, smul_eq_mul, mul_one, mul_zero, add_zero] at k
  rw [TT, k]; ring

lemma Tn2 (B : Bp R u) {w y z : Fin 16 → ℝ} (hw : Jac R u *ᵥ w = w) (hy : Jac R u *ᵥ y = 0) (hz : Jac R u *ᵥ z = 0) :
    TT R u w y ⬝ᵥ TT R u w z = (w ⬝ᵥ w) * (y ⬝ᵥ z) := by
  have k := Tn1 B hw (y := y + z) (by rw [mulVec_add, hy, hz, add_zero])
  rw [TTa'] at k
  simp only [add_dotProduct, dotProduct_add, Tn1 B hw hy, Tn1 B hw hz, dotProduct_comm z y, dotProduct_comm (TT R u w z)] at k
  linarith

/-- T_wᵗ T_v is skew for orthogonal w, v. -/
lemma Tsk (B : Bp R u) {w v y z : Fin 16 → ℝ} (hw : Jac R u *ᵥ w = w) (hv : Jac R u *ᵥ v = v) (wv : w ⬝ᵥ v = 0)
    (hy : Jac R u *ᵥ y = 0) (hz : Jac R u *ᵥ z = 0) : TT R u w y ⬝ᵥ TT R u v z = -(TT R u v y ⬝ᵥ TT R u w z) := by
  have k := Tn2 B (w := w + v) (by rw [mulVec_add, hw, hv]) hy hz
  rw [TTa, TTa] at k
  simp only [add_dotProduct, dotProduct_add, Tn2 B hw hy hz, Tn2 B hv hy hz, dotProduct_comm v w, wv] at k
  linarith

/-- alternating in E -/
lemma Tal (B : Bp R u) {w y : Fin 16 → ℝ} (hw : Jac R u *ᵥ w = w) (yu : y ⬝ᵥ u = 0) : TT R u w y ⬝ᵥ w = 0 := by
  rw [TT, sd (B.h.psy y w), B.h.pv, dotProduct_neg, ← sd (B.h.sy w), Ee B hw, smul_dotProduct, dotProduct_comm u y, yu]; simp
lemma Tal2 (B : Bp R u) {w v y : Fin 16 → ℝ} (hw : Jac R u *ᵥ w = w) (hv : Jac R u *ᵥ v = v) (yu : y ⬝ᵥ u = 0) :
    TT R u w y ⬝ᵥ v = -(TT R u v y ⬝ᵥ w) := by
  have k := Tal B (w := w + v) (by rw [mulVec_add, hw, hv]) yu
  rw [TTa] at k
  simp only [add_dotProduct, dotProduct_add, Tal B hw yu, Tal B hv yu] at k
  linarith
/-- skew on Y -/
lemma Tsy (B : Bp R u) {w y : Fin 16 → ℝ} (hy : Jac R u *ᵥ y = 0) : TT R u w y ⬝ᵥ y = 0 := by
  rw [TT, sd (B.h.psy y w), B.h.pu, dotProduct_neg, ← sd (B.h.sy y), Yy B hy]; simp
lemma Tsy2 (B : Bp R u) {w y z : Fin 16 → ℝ} (hy : Jac R u *ᵥ y = 0) (hz : Jac R u *ᵥ z = 0) :
    TT R u w y ⬝ᵥ z = -(TT R u w z ⬝ᵥ y) := by
  have k := Tsy B (w := w) (y := y + z) (by rw [mulVec_add, hy, hz, add_zero])
  rw [TTa'] at k
  simp only [add_dotProduct, dotProduct_add, Tsy B (w := w) hy, Tsy B (w := w) hz] at k
  linarith
lemma Tuu (B : Bp R u) {w y : Fin 16 → ℝ} (hw : Jac R u *ᵥ w = w) (hy : Jac R u *ᵥ y = 0) : TT R u w y ⬝ᵥ u = 0 := by
  rw [Tsy2 B hy (B.h.zr u), Tu B hw, neg_dotProduct, eY B hw hy]; simp

/-- If T_a has no component along c then c is in the image of J(a). -/
lemma good1 (B : Bp R u) {a c : Fin 16 → ℝ} (ha : Jac R u *ᵥ a = a) (hc : Jac R u *ᵥ c = c) (a1 : a ⬝ᵥ a = 1) (ac : a ⬝ᵥ c = 0)
    (k : ∀ n, Jac R u *ᵥ n = 0 → n ⬝ᵥ u = 0 → TT R u a n ⬝ᵥ c = 0) : Jac R a *ᵥ c = c := by
  have ua : u ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact eu B ha
  obtain ⟨pf1, pf2⟩ := polar_facts B.h.sq u a ua
  rw [B.hu, one_smul] at pf1
  rw [B.hu, one_smul, a1, one_smul] at pf2
  obtain ⟨z, hz⟩ : ∃ z, z = Pol R u a *ᵥ c := ⟨_, rfl⟩
  -- z is in the kernel of J(u)
  have z1 : Jac R u *ᵥ z = 0 := by
    have := congrArg (fun M => M *ᵥ c) pf1
    simp only [add_mulVec, ← mulVec_mulVec, hc, ← hz] at this
    linear_combination (norm := module) this
  have z2 : z ⬝ᵥ u = 0 := by rw [hz, sd (B.h.psy u a), B.h.pu, ha, dotProduct_neg, dotProduct_comm, ac, neg_zero]
  have z3 : z ⬝ᵥ z = 0 := by
    have t := k z z1 z2
    rw [Tal2 B ha hc z2, neg_eq_zero, TT, B.h.ps, Pol_comm] at t
    -- Pol c z u · a = Pol u a c · z
    have : (Pol R u a *ᵥ c) ⬝ᵥ z = 0 := by
      rw [B.h.ps, Pol_comm R c z, ← B.h.ps, Pol_comm R u a, ← t]
    rwa [← hz] at this
  have z0 := zero_of_sq z3
  have e := congrArg (fun M => (M *ᵥ c) ⬝ᵥ c) pf2
  simp only [add_mulVec, ← mulVec_mulVec, hc, ← hz, z0, mulVec_zero, zero_add, add_dotProduct, sd (B.h.sy u) (Jac R a *ᵥ c)] at e
  exact B.h.one_of a1 (by linarith)

/-- The converse. -/
lemma good2 (B : Bp R u) {a c n : Fin 16 → ℝ} (ha : Jac R u *ᵥ a = a) (hc : Jac R u *ᵥ c = c) (a1 : a ⬝ᵥ a = 1)
    (e : Jac R a *ᵥ c = c) (hn : Jac R u *ᵥ n = 0) : TT R u a n ⬝ᵥ c = 0 := by
  have na : a ⬝ᵥ n = 0 := eY B ha hn
  have pf1 := (polar_facts B.h.sq a n na).1
  rw [a1, one_smul] at pf1
  have au : Jac R a *ᵥ u = u := by rw [Ee B ha, a1, one_smul]
  have k := congrArg (fun M => (M *ᵥ u) ⬝ᵥ c) pf1
  simp only [add_mulVec, ← mulVec_mulVec, au, add_dotProduct, sd (B.h.sy a) (Pol R a n *ᵥ u), e] at k
  rw [TT, Pol_comm]; linarith

/-- Hyperplane condition for each pair in E. -/
def K8 (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (u : Fin 16 → ℝ) : Prop :=
  ∀ a c : Fin 16 → ℝ, Jac R u *ᵥ a = a → Jac R u *ᵥ c = c → a ⬝ᵥ a = 1 → c ⬝ᵥ c = 1 → a ⬝ᵥ c = 0 →
    ∃ m, Jac R u *ᵥ m = 0 ∧ m ≠ 0 ∧ ∀ p, Jac R u *ᵥ p = 0 → p ⬝ᵥ m = 0 → ∃ q, Jac R u *ᵥ q = 0 ∧ TT R u a p = TT R u c q

lemma par {m μ : Fin 16 → ℝ} (m0 : m ≠ 0) (h : ∀ p, Jac R u *ᵥ p = 0 → p ⬝ᵥ m = 0 → p ⬝ᵥ μ = 0) (hm : Jac R u *ᵥ m = 0)
    (hμ : Jac R u *ᵥ μ = 0) : ∃ t : ℝ, μ = t • m := by
  have mm : m ⬝ᵥ m ≠ 0 := fun h => m0 (zero_of_sq h)
  refine ⟨(μ ⬝ᵥ m) / (m ⬝ᵥ m), ?_⟩
  have o : (μ - ((μ ⬝ᵥ m) / (m ⬝ᵥ m)) • m) ⬝ᵥ m = 0 := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]; field_simp; ring
  have k := h (μ - ((μ ⬝ᵥ m) / (m ⬝ᵥ m)) • m) (by rw [mulVec_sub, mulVec_smul, hm, hμ]; simp) o
  refine sub_eq_zero.1 (zero_of_sq ?_)
  conv_lhs => rw [dotProduct_sub, dotProduct_smul, o]
  rw [k]; simp

/-- split y = (y·u) u + n -/
lemma spl (B : Bp R u) {y : Fin 16 → ℝ} (hy : Jac R u *ᵥ y = 0) : Jac R u *ᵥ (y - (y ⬝ᵥ u) • u) = 0 ∧ (y - (y ⬝ᵥ u) • u) ⬝ᵥ u = 0 := by
  constructor
  · rw [mulVec_sub, mulVec_smul, hy, B.h.zr]; simp
  · rw [sub_dotProduct, smul_dotProduct, B.hu]; simp

/-- T_a y · a = - (y·u) -/
lemma Tya (B : Bp R u) {a y : Fin 16 → ℝ} (ha : Jac R u *ᵥ a = a) (a1 : a ⬝ᵥ a = 1) (hy : Jac R u *ᵥ y = 0) :
    TT R u a y ⬝ᵥ a = -(y ⬝ᵥ u) := by
  have : y = (y - (y ⬝ᵥ u) • u) + (y ⬝ᵥ u) • u := by simp
  conv_lhs => rw [this]
  rw [TTa', TTs', Tu B ha, add_dotProduct, Tal B ha (spl B hy).2, smul_dotProduct, neg_dotProduct, a1]; simp
lemma Tyb (B : Bp R u) {a b y : Fin 16 → ℝ} (ha : Jac R u *ᵥ a = a) (hb : Jac R u *ᵥ b = b) (a1 : a ⬝ᵥ a = 1) (ab : a ⬝ᵥ b = 0)
    (e : Jac R a *ᵥ b = b) (hy : Jac R u *ᵥ y = 0) : TT R u a y ⬝ᵥ b = 0 := good2 B ha hb a1 e hy

/-- Every vector of E orthogonal to a and b is orthogonal to D = T_a N or lies in D. -/
lemma dich (B : Bp R u) (hK : K8 R u) {a b : Fin 16 → ℝ} (ha : Jac R u *ᵥ a = a) (hb : Jac R u *ᵥ b = b) (a1 : a ⬝ᵥ a = 1) (b1 : b ⬝ᵥ b = 1)
    (ab : a ⬝ᵥ b = 0) (e : Jac R a *ᵥ b = b) (e' : Jac R b *ᵥ a = a) {c : Fin 16 → ℝ} (hc : Jac R u *ᵥ c = c) (c1 : c ⬝ᵥ c = 1) (ac : a ⬝ᵥ c = 0) (bc : b ⬝ᵥ c = 0) :
    (∀ n, Jac R u *ᵥ n = 0 → TT R u a n ⬝ᵥ c = 0) ∨
    ∃ g, Jac R u *ᵥ g = 0 ∧ g ⬝ᵥ u = 0 ∧ c = TT R u a g := by
  have ba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact ab
  have ca : c ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact ac
  have cb : c ⬝ᵥ b = 0 := by rw [dotProduct_comm]; exact bc
  -- transposes: T_wᵗ v = (1 - J(u)) Pol(w, ·) ...
  have tr : ∀ w v : Fin 16 → ℝ, Jac R u *ᵥ w = w → ∃ g, Jac R u *ᵥ g = 0 ∧ ∀ n, Jac R u *ᵥ n = 0 → TT R u w n ⬝ᵥ v = n ⬝ᵥ g := by
    intro w v _
    refine ⟨Pol R u v *ᵥ w - Jac R u *ᵥ (Pol R u v *ᵥ w), by rw [mulVec_sub, B.h.jj B.hu, sub_self], fun n hn => ?_⟩
    rw [dotProduct_sub, ← sd (B.h.sy u), hn, zero_dotProduct, sub_zero, TT, B.h.ps, sd (B.h.psy u v)]
  obtain ⟨g, g0, hg⟩ := tr a c ha
  have gu : g ⬝ᵥ u = 0 := by
    rw [dotProduct_comm, ← hg u (B.h.zr u), Tu B ha, neg_dotProduct, ac, neg_zero]
  by_cases hf : c = TT R u a g
  · exact Or.inr ⟨g, g0, gu, hf⟩
  left
  obtain ⟨f, hff⟩ : ∃ f, f = c - TT R u a g := ⟨_, rfl⟩
  have f0 : f ≠ 0 := by rw [hff]; exact sub_ne_zero.2 hf
  have fD : ∀ n, Jac R u *ᵥ n = 0 → TT R u a n ⬝ᵥ f = 0 := by
    intro n hn
    rw [hff, dotProduct_sub, hg n hn, Tn2 B ha hn g0, a1, one_mul, sub_self]
  have fc : c ⬝ᵥ f = f ⬝ᵥ f := by
    conv_rhs => rw [hff, sub_dotProduct, ← hff, fD g g0, sub_zero]
  have ff : f ⬝ᵥ f ≠ 0 := fun h => f0 (zero_of_sq h)
  have fb : b ⬝ᵥ f = 0 := by rw [hff, dotProduct_sub, bc, dotProduct_comm, Tyb B ha hb a1 ab e g0, sub_zero]
  have fa : a ⬝ᵥ f = 0 := by have := fD u (B.h.zr u); rw [Tu B ha, neg_dotProduct] at this; linarith
  obtain ⟨μ, μ0, hμ⟩ := tr c f hc
  have uμ : u ⬝ᵥ μ ≠ 0 := by
    rw [← hμ u (B.h.zr u), Tu B hc, neg_dotProduct, fc]; exact neg_ne_zero.2 ff
  -- D = T_b N
  have Db : ∀ q, Jac R u *ᵥ q = 0 → q ⬝ᵥ u = 0 → ∃ r, Jac R u *ᵥ r = 0 ∧ TT R u b q = TT R u a r := by
    obtain ⟨m, m1, m2, m3⟩ := hK b a hb ha b1 a1 ba
    obtain ⟨t, ht⟩ := par (R := R) (u := u) (μ := u) m2 (fun p hp hpm => by
      obtain ⟨q, hq, e2⟩ := m3 p hp hpm
      have := congrArg (· ⬝ᵥ b) e2
      simp only [Tya B hb b1 hp, Tyb B ha hb a1 ab e hq] at this
      linarith) m1 (B.h.zr u)
    intro q hq qu
    refine m3 q hq ?_
    have t0 : t ≠ 0 := by rintro rfl; have := B.hu; rw [ht] at this; simp at this
    rw [ht, dotProduct_smul, smul_eq_mul] at qu
    exact (mul_eq_zero.1 qu).resolve_left t0
  obtain ⟨m, m1, m2, m3⟩ := hK c a hc ha c1 a1 ca
  obtain ⟨t, ht⟩ := par (R := R) (u := u) (μ := μ) m2 (fun p hp hpm => by
    obtain ⟨q, hq, e2⟩ := m3 p hp hpm
    rw [← hμ p hp, e2, fD q hq]) m1 μ0
  have t0 : t ≠ 0 := by rintro rfl; apply uμ; rw [ht]; simp
  obtain ⟨m', m1', m2', m3'⟩ := hK c b hc hb c1 b1 cb
  have fDb : ∀ n, Jac R u *ᵥ n = 0 → TT R u b n ⬝ᵥ f = 0 := by
    intro n hn
    have : n = (n - (n ⬝ᵥ u) • u) + (n ⬝ᵥ u) • u := by simp
    obtain ⟨r, r1, r2⟩ := Db _ (spl B hn).1 (spl B hn).2
    rw [this, TTa', TTs', r2, Tu B hb, add_dotProduct, fD r r1, smul_dotProduct, neg_dotProduct, fb]; simp
  obtain ⟨t', ht'⟩ := par (R := R) (u := u) (μ := μ) m2' (fun p hp hpm => by
    obtain ⟨q, hq, e2⟩ := m3' p hp hpm
    rw [← hμ p hp, e2, fDb q hq]) m1' μ0
  have t0' : t' ≠ 0 := by rintro rfl; apply uμ; rw [ht']; simp
  -- g is orthogonal to μ
  have gμ : g ⬝ᵥ μ = 0 := by
    rw [← hμ g g0, hff, dotProduct_sub, Tal B hc gu, Tsk B hc ha ca g0 g0]
    have := Tsk B hc ha ca g0 g0
    rw [dotProduct_comm (TT R u a g)] at this ⊢
    linarith
  obtain ⟨q, hq, e1⟩ := m3 g g0 (by rw [ht, dotProduct_smul, smul_eq_mul] at gμ; exact (mul_eq_zero.1 gμ).resolve_left t0)
  obtain ⟨q', hq', e2⟩ := m3' g g0 (by rw [ht', dotProduct_smul, smul_eq_mul] at gμ; exact (mul_eq_zero.1 gμ).resolve_left t0')
  have z1 : TT R u c g ⬝ᵥ a = 0 := by rw [e2]; exact Tyb B hb ha b1 ba e' hq'
  have gg : g ⬝ᵥ g = 0 := by
    rw [← hg g g0, Tal2 B ha hc gu, z1, neg_zero]
  have g00 := zero_of_sq gg
  intro n hn
  rw [hg n hn, g00, dotProduct_zero]
end geo
end

section

open Matrix
section onb
lemma onb : ∀ (k : ℕ) (P : Matrix (Fin 16) (Fin 16) ℝ), Pᵀ = P → P * P = P → P.trace = k →
    ∃ V : Matrix (Fin 16) (Fin k) ℝ, Vᵀ * V = 1 ∧ V * Vᵀ = P := by
  intro k
  induction k with
  | zero =>
    intro P h1 h2 h3
    refine ⟨Matrix.of fun _ => Fin.elim0, by ext i; exact i.elim0, ?_⟩
    rw [trsq P h1 (by rw [h2, h3]; simp)]
    ext i j; simp [mul_apply]
  | succ k ih =>
    intro P h1 h2 h3
    obtain ⟨v, hv⟩ : ∃ v, P *ᵥ v ≠ 0 := by
      by_contra hh
      push Not at hh
      have : P = 0 := by
        ext i j
        have := congrFun (hh (Pi.single j 1)) i
        simpa using this
      rw [this] at h3
      simp only [trace_zero] at h3
      have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
    obtain ⟨r, r0, hr⟩ := scale hv
    obtain ⟨w, hw⟩ : ∃ w, w = r • (P *ᵥ v) := ⟨_, rfl⟩
    rw [← hw] at hr
    have pw : P *ᵥ w = w := by rw [hw, mulVec_smul, mulVec_mulVec, h2]
    have wp : w ᵥ* P = w := by rw [← mulVec_transpose, h1, pw]
    obtain ⟨V, v1, v2⟩ := ih (P - vecMulVec w w) (by rw [transpose_sub, h1]; congr 1; ext i j; simp [vecMulVec_apply, mul_comm])
      (by
        have a : P * vecMulVec w w = vecMulVec w w := by rw [mul_vecMulVec, pw]
        have b : vecMulVec w w * P = vecMulVec w w := by rw [vecMulVec_mul, wp]
        have c : vecMulVec w w * vecMulVec w w = vecMulVec w w := by
          rw [mul_vecMulVec, vecMulVec_mulVec, hr]; simp
        rw [mul_sub, sub_mul, sub_mul, a, b, c, h2]; abel)
      (by rw [trace_sub, h3, trace_vecMulVec, hr]; push_cast; ring)
    have v3 : Vᵀ *ᵥ w = 0 := by
      have : V *ᵥ (Vᵀ *ᵥ w) = 0 := by rw [mulVec_mulVec, v2, sub_mulVec, pw, vecMulVec_mulVec, hr]; simp
      have := congrArg (Vᵀ *ᵥ ·) this
      simpa [mulVec_mulVec, ← Matrix.mul_assoc, v1] using this
    have v4 : ∀ s, ∑ i, V i s * w i = 0 := fun s => congrFun v3 s
    refine ⟨Matrix.of fun i => Fin.cons (w i) (V i), ?_, ?_⟩
    · ext s t
      have e := fun s t => congrFun (congrFun v1 s) t
      simp only [mul_apply, transpose_apply] at e
      refine Fin.cases ?_ (fun s => ?_) s <;> refine Fin.cases ?_ (fun t => ?_) t
      · simpa [mul_apply, dotProduct] using hr
      · simpa [mul_apply, mul_comm, (Fin.succ_ne_zero _).symm] using v4 t
      · simpa [mul_apply, mul_comm] using v4 s
      · simp only [mul_apply, transpose_apply, of_apply, Fin.cons_succ, e]
        simp [Matrix.one_apply]
    · ext i j
      have e := congrFun (congrFun v2 i) j
      simp only [mul_apply, transpose_apply, Matrix.sub_apply, vecMulVec_apply] at e
      simp only [mul_apply, transpose_apply, of_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, e]
      ring
end onb
section ident
variable {D Q P K : Matrix (Fin 16) (Fin 16) ℝ} {n : ℝ}
lemma ident (d : D * D = D) (hQ : D + Q = 1) (p : D * P + P * D = P) (q : P * P + D * K + K * D = K + n • D)
    (r : K * P + P * K = n • P) (s : K * K = n • K) :
    D * P * D = 0 ∧ Q * P * Q = 0 ∧ D * (K * Q * P + P * Q * K) * D = 0 ∧ D * P * Q * P * D = n • D - D * K * D ∧ Q * P * D * P * Q = Q * K * Q ∧
    Q * P * D * K * D * P * Q = Q * K * D * K * Q ∧ D * K * Q * K * Q = n • (D * K * Q) - D * K * D * K * Q := by
  have Q1 : Q = 1 - D := by rw [← hQ]; abel
  have dq : D * Q = 0 := by rw [Q1, mul_sub, d]; simp
  have qd : Q * D = 0 := by rw [Q1, sub_mul, d]; simp
  have qq : Q * Q = Q := by rw [Q1, mul_sub, ← Q1, qd]; simp
  have z : D * P * D = 0 := by
    have := congrArg (D * ·) p
    simp only [mul_add, ← Matrix.mul_assoc, d] at this
    simpa using this
  have f3 : P * D = Q * P := by rw [Q1, sub_mul, one_mul]; nth_rw 2 [← p]; abel
  have f4 : D * P = P * Q := by rw [Q1, mul_sub, mul_one]; nth_rw 2 [← p]; abel
  have pp : P * P = K + n • D - D * K - K * D := by rw [← q]; abel
  have qpp : Q * (P * P) * Q = Q * K * Q := by
    rw [pp]
    simp only [mul_sub, mul_add, sub_mul, add_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc, dq]
    simp only [← Matrix.mul_assoc, qd]; simp
  refine ⟨z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← f4, ← Matrix.mul_assoc, qd, zero_mul]
  · calc D * (K * Q * P + P * Q * K) * D = D * K * (Q * P) * D + D * (P * Q) * K * D := by noncomm_ring
      _ = D * (K * P + P * K) * D := by
        rw [← f3, ← f4]
        calc _ = D * K * P * (D * D) + (D * D) * P * K * D := by noncomm_ring
          _ = _ := by rw [d]; noncomm_ring
      _ = 0 := by rw [r, mul_smul_comm, smul_mul_assoc, z, smul_zero]
  · calc D * P * Q * P * D = D * (P * Q) * P * D := by noncomm_ring
      _ = (D * D) * (P * P) * D := by rw [← f4]; noncomm_ring
      _ = _ := by
        rw [d, pp]
        simp only [mul_sub, mul_add, sub_mul, add_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc, d]
        simp only [← Matrix.mul_assoc, d]; abel
  · calc Q * P * D * P * Q = Q * (P * D) * P * Q := by noncomm_ring
      _ = (Q * Q) * (P * P) * Q := by rw [f3]; noncomm_ring
      _ = _ := by rw [qq, qpp]
  · calc Q * P * D * K * D * P * Q = Q * (P * D) * K * (D * P) * Q := by noncomm_ring
      _ = (Q * Q) * P * (K * P) * (Q * Q) := by rw [f3, f4]; noncomm_ring
      _ = Q * P * (n • P - P * K) * Q := by rw [qq, ← r]; congr 2; abel
      _ = n • (Q * (P * P) * Q) - Q * (P * P) * K * Q := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
      _ = n • (Q * K * Q) - (Q * (K * K) * Q + n • ((Q * D) * K * Q) - (Q * D) * K * K * Q - Q * K * D * K * Q) := by
        rw [qpp, pp]; simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
      _ = _ := by rw [s, qd]; simp
  · calc D * K * Q * K * Q = D * (K * K) * Q - D * K * D * K * Q := by rw [Q1]; noncomm_ring
      _ = _ := by rw [s]; simp
end ident
end

section

open Matrix
section two
variable {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} {u : Fin 16 → ℝ}

lemma mvd {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (k : Fin m → ℝ) : (V *ᵥ v) ⬝ᵥ k = v ⬝ᵥ (Vᵀ *ᵥ k) := by
  rw [dotProduct_mulVec, vecMul_transpose]

lemma Dsw (B : Bp R u) (hK : K8 R u) {a b : Fin 16 → ℝ} (ha : Jac R u *ᵥ a = a) (hb : Jac R u *ᵥ b = b) (a1 : a ⬝ᵥ a = 1) (b1 : b ⬝ᵥ b = 1)
    (ab : a ⬝ᵥ b = 0) (e : Jac R a *ᵥ b = b) : ∀ q, Jac R u *ᵥ q = 0 → q ⬝ᵥ u = 0 → ∃ r, Jac R u *ᵥ r = 0 ∧ TT R u b q = TT R u a r := by
  have ba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact ab
  obtain ⟨m, m1, m2, m3⟩ := hK b a hb ha b1 a1 ba
  obtain ⟨t, ht⟩ := par (R := R) (u := u) (μ := u) m2 (fun p hp hpm => by
    obtain ⟨q, hq, e2⟩ := m3 p hp hpm
    have := congrArg (· ⬝ᵥ b) e2
    simp only [Tya B hb b1 hp, Tyb B ha hb a1 ab e hq] at this
    linarith) m1 (B.h.zr u)
  intro q hq qu
  refine m3 q hq ?_
  have t0 : t ≠ 0 := by rintro rfl; have := B.hu; rw [ht] at this; simp at this
  rw [ht, dotProduct_smul, smul_eq_mul] at qu
  exact (mul_eq_zero.1 qu).resolve_left t0

/-- The final contradiction. -/
lemma noP2 (B : Bp R u) (hK : K8 R u) {a b : Fin 16 → ℝ} (ha : Jac R u *ᵥ a = a) (hb : Jac R u *ᵥ b = b) (a1 : a ⬝ᵥ a = 1) (b1 : b ⬝ᵥ b = 1)
    (ab : a ⬝ᵥ b = 0) (e : Jac R a *ᵥ b = b) (e' : Jac R b *ᵥ a = a)
    (hV : ∀ c, Jac R u *ᵥ c = c → a ⬝ᵥ c = 0 → b ⬝ᵥ c = 0 → ∃ g, Jac R u *ᵥ g = 0 ∧ g ⬝ᵥ u = 0 ∧ c = TT R u a g) : False := by
  have ba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact ab
  have T0 : TT R u a 0 = 0 := by have := TTs' (R := R) 0 u a 0; simpa using this
  -- the images for unit c
  have Z1 : ∀ c, Jac R u *ᵥ c = c → a ⬝ᵥ c = 0 → b ⬝ᵥ c = 0 → c ⬝ᵥ c = 1 → ∀ y, Jac R u *ᵥ y = 0 →
      ∃ (l : ℝ) (q : Fin 16 → ℝ), Jac R u *ᵥ q = 0 ∧ TT R u c y = l • b + TT R u a q := by
    intro c hc ac bc c1 y hy
    have ca : c ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact ac
    obtain ⟨g, g1, g2, g3⟩ := hV c hc ac bc
    obtain ⟨g', g1', g3'⟩ := Dsw B hK hb ha b1 a1 ba e' g g1 g2
    rw [← g3] at g3'
    have g2' : g' ⬝ᵥ u = 0 := by
      have := Tya B hb b1 g1'
      rw [← g3', dotProduct_comm, bc] at this; linarith
    have gg : g' ⬝ᵥ g' = 1 := by
      have := Tn1 B hb g1'
      rw [← g3', c1, b1] at this; linarith
    have k1 : TT R u c g' ⬝ᵥ b = -1 := by rw [Tal2 B hc hb g2', ← g3', c1]
    have k2 : TT R u c g' = -b := by
      refine eq_neg_of_add_eq_zero_left (zero_of_sq ?_)
      simp only [add_dotProduct, dotProduct_add, Tn1 B hc g1', dotProduct_comm b (TT R u c g'), k1, c1, gg, b1]; norm_num
    obtain ⟨m, m1, m2, m3⟩ := hK c a hc ha c1 a1 ca
    have gm : g' ⬝ᵥ m ≠ 0 := by
      intro h0
      obtain ⟨q, hq, e2⟩ := m3 g' g1' h0
      have := congrArg (· ⬝ᵥ b) e2
      simp only [k1, Tyb B ha hb a1 ab e hq] at this
      norm_num at this
    obtain ⟨q, hq, e2⟩ := m3 (y - ((y ⬝ᵥ m) / (g' ⬝ᵥ m)) • g') (by rw [mulVec_sub, mulVec_smul, hy, g1']; simp)
      (by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]; field_simp; ring)
    refine ⟨-((y ⬝ᵥ m) / (g' ⬝ᵥ m)), q, hq, ?_⟩
    rw [← e2]
    conv_lhs => rw [show y = (y - ((y ⬝ᵥ m) / (g' ⬝ᵥ m)) • g') + ((y ⬝ᵥ m) / (g' ⬝ᵥ m)) • g' by simp]
    rw [TTa', TTs', k2]; module
  have Z2 : ∀ c, Jac R u *ᵥ c = c → a ⬝ᵥ c = 0 → b ⬝ᵥ c = 0 → ∀ y, Jac R u *ᵥ y = 0 →
      ∃ (l : ℝ) (q : Fin 16 → ℝ), Jac R u *ᵥ q = 0 ∧ TT R u c y = l • b + TT R u a q := by
    intro c hc ac bc y hy
    by_cases c0 : c = 0
    · refine ⟨0, 0, by simp, ?_⟩
      have : TT R u 0 y = 0 := by have := TTs (R := R) 0 u 0 y; simpa using this
      rw [c0, T0, this]; simp
    obtain ⟨r, r0, hr⟩ := scale c0
    obtain ⟨l, q, q1, q2⟩ := Z1 (r • c) (by rw [mulVec_smul, hc]) (by simp [ac]) (by simp [bc]) hr y hy
    refine ⟨r⁻¹ * l, r⁻¹ • q, by rw [mulVec_smul, q1, smul_zero], ?_⟩
    have := congrArg (fun x => r⁻¹ • x) q2
    simp only [TTs, smul_smul, inv_mul_cancel₀ r0, one_smul, smul_add] at this
    rw [this, TTs']
  have dD : Jac R u * Jac R u = Jac R u := by rw [B.h.sq, B.hu, one_smul]
  obtain ⟨Y, Y1, Y2⟩ := onb 9 (1 - Jac R u) (by rw [transpose_sub, transpose_one, B.h.sy]) (by rw [mul_sub, sub_mul, sub_mul, dD]; simp)
    (by rw [trace_sub, B.h.tr u B.hu]; simp; norm_num)
  obtain ⟨V, V1, V2⟩ := onb 7 (Jac R u) (B.h.sy u) dD (by rw [B.h.tr u B.hu]; norm_num)
  have Yq : ∀ q, Jac R u *ᵥ q = 0 → q = Y *ᵥ (Yᵀ *ᵥ q) := by
    intro q hq; rw [mulVec_mulVec, Y2, sub_mulVec, hq]; simp
  have Vq : ∀ q, Jac R u *ᵥ q = q → q = V *ᵥ (Vᵀ *ᵥ q) := by
    intro q hq; rw [mulVec_mulVec, V2, hq]
  have swp : ∀ w n v, TT R u w n ⬝ᵥ v = (Pol R u v *ᵥ n) ⬝ᵥ w := fun w n v => by rw [TT, B.h.ps]
  -- the vector n
  obtain ⟨n, n0, nb, nu, nD⟩ : ∃ n : Fin 16 → ℝ, n ≠ 0 ∧ b ⬝ᵥ n = 0 ∧ n ⬝ᵥ u = 0 ∧ ∀ q, Jac R u *ᵥ q = 0 → TT R u a q ⬝ᵥ n = 0 := by
    let Mx : Matrix (Option (Option (Fin 9))) (Fin 16) ℝ := Matrix.of fun o => match o with
      | none => b
      | some none => u
      | some (some j) => TT R u a (Yᵀ j)
    have hk : LinearMap.ker Mx.mulVecLin ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      simp
    obtain ⟨n, n1, n2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    have n3 : Mx *ᵥ n = 0 := n1
    refine ⟨n, n2, congrFun n3 none, by rw [dotProduct_comm]; exact congrFun n3 (some none), fun q hq => ?_⟩
    rw [Yq q hq]
    have lin : ∀ v : Fin 9 → ℝ, TT R u a (Y *ᵥ v) ⬝ᵥ n = ∑ j, v j * (TT R u a (Yᵀ j) ⬝ᵥ n) := by
      intro v
      simp only [swp, sd (B.h.psy u n)]
      rw [mvd]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
    rw [lin]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : TT R u a (Yᵀ j) ⬝ᵥ n = 0 := congrFun n3 (some (some j))
    rw [this, mul_zero]
  have an : a ⬝ᵥ n = 0 := by
    have := nD u (B.h.zr u)
    rw [Tu B ha, neg_dotProduct] at this; linarith
  -- decomposition of E
  have dec : ∀ x, Jac R u *ᵥ x = x → ∃ c, Jac R u *ᵥ c = c ∧ a ⬝ᵥ c = 0 ∧ b ⬝ᵥ c = 0 ∧ x = (a ⬝ᵥ x) • a + (b ⬝ᵥ x) • b + c := by
    intro x hx
    refine ⟨x - (a ⬝ᵥ x) • a - (b ⬝ᵥ x) • b, by simp only [mulVec_sub, mulVec_smul, hx, ha, hb], ?_, ?_, by abel⟩
    · simp [dotProduct_sub, a1, ab]
    · simp [dotProduct_sub, b1, ba]
  have En : ∀ x, Jac R u *ᵥ x = x → x ⬝ᵥ n = 0 := by
    intro x hx
    obtain ⟨c, c1, c2, c3, c4⟩ := dec x hx
    obtain ⟨g, g1, g2, g3⟩ := hV c c1 c2 c3
    rw [c4, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, an, nb, g3, nD g g1]; simp
  have hn : Jac R u *ᵥ n = 0 := B.h.zero_of B.hu (En _ (B.h.jj B.hu n))
  have Tn0 : ∀ x y, Jac R u *ᵥ x = x → Jac R u *ᵥ y = 0 → TT R u x n ⬝ᵥ y = 0 := by
    intro x y hx hy
    rw [Tsy2 B hn hy, neg_eq_zero]
    obtain ⟨c, c1, c2, c3, c4⟩ := dec x hx
    obtain ⟨l, q, q1, q2⟩ := Z2 c c1 c2 c3 y hy
    obtain ⟨r, r1, r2⟩ := Dsw B hK ha hb a1 b1 ab e _ (spl B hy).1 (spl B hy).2
    have tb : TT R u b y ⬝ᵥ n = 0 := by
      have : y = (y - (y ⬝ᵥ u) • u) + (y ⬝ᵥ u) • u := by simp
      rw [this, TTa', TTs', r2, Tu B hb, add_dotProduct, nD r r1, smul_dotProduct, neg_dotProduct, nb]; simp
    rw [c4, TTa, TTa, TTs, TTs, q2]
    simp only [add_dotProduct, smul_dotProduct, nD y hy, tb, nb, nD q q1]; simp
  let S : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of fun s t => TT R u (Vᵀ s) n ⬝ᵥ Vᵀ t
  have Vs : ∀ s, Jac R u *ᵥ (Vᵀ s) = Vᵀ s := by
    intro s
    have : Jac R u * V = V := by rw [← V2, Matrix.mul_assoc, V1, Matrix.mul_one]
    ext i
    exact congrFun (congrFun this i) s
  have S1 : Sᵀ = -S := by
    ext s t
    exact Tal2 B (Vs t) (Vs s) nu
  have S2 : S.det = 0 := by
    have := det_transpose S
    rw [S1, det_neg] at this
    simp only [Fintype.card_fin] at this
    norm_num at this
    linarith
  obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 S2
  have x1 : Jac R u *ᵥ (V *ᵥ v) = V *ᵥ v := by
    rw [← V2, mulVec_mulVec, Matrix.mul_assoc, V1, Matrix.mul_one]
  have x2 : ∀ t, TT R u (V *ᵥ v) n ⬝ᵥ Vᵀ t = 0 := by
    intro t
    rw [swp, dotProduct_comm, mvd]
    refine Eq.trans ?_ (congrFun hv t)
    show ∑ s, v s * (Vᵀ *ᵥ (Pol R u (Vᵀ t) *ᵥ n)) s = ∑ s, v s * S s t
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    show Vᵀ s ⬝ᵥ (Pol R u (Vᵀ t) *ᵥ n) = TT R u (Vᵀ s) n ⬝ᵥ Vᵀ t
    rw [swp, dotProduct_comm]
  obtain ⟨x, hx⟩ : ∃ x, x = TT R u (V *ᵥ v) n := ⟨_, rfl⟩
  rw [← hx] at x2
  have x3 : Jac R u *ᵥ x = 0 := by
    rw [← V2, ← mulVec_mulVec]
    have : Vᵀ *ᵥ x = 0 := by ext t; show Vᵀ t ⬝ᵥ x = 0; rw [dotProduct_comm]; exact x2 t
    rw [this, mulVec_zero]
  have x4 : x ⬝ᵥ x = 0 := by
    conv_lhs => lhs; rw [hx]
    exact Tn0 _ x x1 x3
  rw [hx, Tn1 B x1 hn] at x4
  rcases mul_eq_zero.1 x4 with h | h
  · apply v0
    have := congrArg (Vᵀ *ᵥ ·) (zero_of_sq h)
    simpa [mulVec_mulVec, V1] using this
  · exact n0 (zero_of_sq h)

/-- The case of small rank: the pair (u, a) is good. -/
lemma case2 (B : Bp R u) (hK : K8 R u) {a b : Fin 16 → ℝ} (ha : Jac R u *ᵥ a = a) (hb : Jac R u *ᵥ b = b) (a1 : a ⬝ᵥ a = 1) (b1 : b ⬝ᵥ b = 1)
    (ab : a ⬝ᵥ b = 0) (e : Jac R a *ᵥ b = b) : ∀ v, v ⬝ᵥ u = 0 → v ⬝ᵥ a = 0 → Jac R u *ᵥ v = Jac R a *ᵥ v := by
  have e' : Jac R b *ᵥ a = a := B.h.one_of b1 (by rw [B.h.ks, e, a1, b1])
  have d1 : ∀ c, Jac R u *ᵥ c = c → a ⬝ᵥ c = 0 → b ⬝ᵥ c = 0 → (∀ n, Jac R u *ᵥ n = 0 → TT R u a n ⬝ᵥ c = 0) ∨
      ∃ g, Jac R u *ᵥ g = 0 ∧ g ⬝ᵥ u = 0 ∧ c = TT R u a g := by
    intro c hc ac bc
    by_cases c0 : c = 0
    · left; intro n _; rw [c0, dotProduct_zero]
    obtain ⟨r, r0, hr⟩ := scale c0
    rcases dich B hK ha hb a1 b1 ab e e' (c := r • c) (by rw [mulVec_smul, hc]) hr (by simp [ac]) (by simp [bc]) with h | ⟨g, g1, g2, g3⟩
    · left; intro n hn
      have := h n hn
      rw [dotProduct_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left r0
    · right
      refine ⟨r⁻¹ • g, by rw [mulVec_smul, g1, smul_zero], by rw [smul_dotProduct, g2, smul_zero], ?_⟩
      rw [TTs', ← g3, smul_smul, inv_mul_cancel₀ r0, one_smul]
  have d2 : ∀ c, Jac R u *ᵥ c = c → a ⬝ᵥ c = 0 → b ⬝ᵥ c = 0 → ∀ n, Jac R u *ᵥ n = 0 → TT R u a n ⬝ᵥ c = 0 := by
    by_contra hh
    push Not at hh
    obtain ⟨c1, h1, h2, h3, n1, h4, h5⟩ := hh
    have p1 := (d1 c1 h1 h2 h3).resolve_left (fun h => h5 (h n1 h4))
    refine noP2 B hK ha hb a1 b1 ab e e' fun c hc ac bc => ?_
    rcases d1 c hc ac bc with h | h
    swap; · exact h
    rcases d1 (c + c1) (by rw [mulVec_add, hc, h1]) (by rw [dotProduct_add, ac, h2, add_zero]) (by rw [dotProduct_add, bc, h3, add_zero]) with h' | ⟨g, g1, g2, g3⟩
    · exact absurd (by have := h' n1 h4; rwa [dotProduct_add, h n1 h4, zero_add] at this) h5
    · obtain ⟨g', g1', g2', g3'⟩ := p1
      refine ⟨g + (-1 : ℝ) • g', by rw [mulVec_add, mulVec_smul, g1, g1']; simp, by rw [add_dotProduct, smul_dotProduct, g2, g2']; simp, ?_⟩
      rw [TTa', TTs', ← g3, ← g3']; module
  have d3 : ∀ c, Jac R u *ᵥ c = c → a ⬝ᵥ c = 0 → Jac R a *ᵥ c = c := by
    intro c hc ac
    refine good1 B ha hc a1 ac fun n hn _ => ?_
    have := d2 (c - (b ⬝ᵥ c) • b) (by rw [mulVec_sub, mulVec_smul, hc, hb]) (by simp [dotProduct_sub, ac, ab]) (by simp [dotProduct_sub, b1]) n hn
    rw [dotProduct_sub, dotProduct_smul, Tyb B ha hb a1 ab e hn] at this
    simpa using this
  have m1 : Jac R a * Jac R u = Jac R u - vecMulVec a a := by
    have ext' : ∀ A B : Matrix (Fin 16) (Fin 16) ℝ, (∀ z, A *ᵥ z = B *ᵥ z) → A = B := by
      intro A B hh
      ext i j
      have := congrFun (hh (Pi.single j 1)) i
      simpa using this
    refine ext' _ _ fun z => ?_
    have := d3 (Jac R u *ᵥ z - (a ⬝ᵥ z) • a) (by rw [mulVec_sub, mulVec_smul, B.h.jj B.hu, ha])
      (by rw [dotProduct_sub, ← sd (B.h.sy u), ha, dotProduct_smul, a1]; simp)
    rw [mulVec_sub, mulVec_smul, B.h.zr] at this
    rw [← mulVec_mulVec, sub_mulVec, vecMulVec_mulVec]
    simpa using this
  have t6 : (Jac R u * Jac R a).trace = 6 := by
    rw [trace_mul_comm, m1, trace_sub, trace_vecMulVec, a1, B.h.tr u B.hu]; norm_num
  obtain ⟨k1, k2⟩ := dist B.h B.hu a1 ha
  have k3 := trsq _ k2 (by rw [k1, t6]; norm_num)
  intro v v1 v2
  have := congrArg (· *ᵥ v) k3
  simp only [add_mulVec, sub_mulVec, vecMulVec_mulVec, dotProduct_comm u v, dotProduct_comm a v, v1, v2] at this
  simpa [sub_eq_zero] using this
end two
end

section

open Matrix
section join
variable {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} {u : Fin 16 → ℝ}

noncomputable def PL (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (u : Fin 16 → ℝ) : (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ :=
  { toFun := fun y => Pol R u y
    map_add' := fun x y => Pol_add' R u x y
    map_smul' := fun r x => Pol_smul' R r u x }

lemma mvs (X : Matrix (Fin 16) (Fin 15) ℝ) (x : Fin 15 → ℝ) : X *ᵥ x = ∑ i, x i • Xᵀ i := by
  ext a; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
lemma Pol_sum (u : Fin 16 → ℝ) (X : Matrix (Fin 16) (Fin 15) ℝ) (x : Fin 15 → ℝ) : Pol R u (X *ᵥ x) = ∑ i, x i • Pol R u (Xᵀ i) := by
  have := map_sum (PL R u) (fun i => x i • Xᵀ i) Finset.univ
  rw [← mvs] at this
  refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul]; rfl
lemma Jac_pol (y : Fin 16 → ℝ) : Jac R y = (1 / 2 : ℝ) • Pol R y y := by
  have e1 := Jac_polar R y y
  have e2 := Jac_smul R 2 y
  rw [two_smul] at e2
  rw [e2] at e1
  linear_combination (norm := module) (1 / 2 : ℝ) • e1

def ta (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (u : Fin 16 → ℝ) (E : Matrix (Fin 16) (Fin 7) ℝ) (Y : Matrix (Fin 16) (Fin 9) ℝ) (X : Matrix (Fin 16) (Fin 15) ℝ) (i : Fin 15) :
    Matrix (Fin 7) (Fin 9) ℝ := Eᵀ * Pol R u (Xᵀ i) * Y
noncomputable def al (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (E : Matrix (Fin 16) (Fin 7) ℝ) (Y : Matrix (Fin 16) (Fin 9) ℝ) (X : Matrix (Fin 16) (Fin 15) ℝ) (i k : Fin 15) :
    Matrix (Fin 7) (Fin 9) ℝ := Eᵀ * ((1 / 2 : ℝ) • Pol R (Xᵀ i) (Xᵀ k)) * Y

variable (E : Matrix (Fin 16) (Fin 7) ℝ) (Y : Matrix (Fin 16) (Fin 9) ℝ) (X : Matrix (Fin 16) (Fin 15) ℝ)
lemma bbE (x : Fin 15 → ℝ) : bb (ta R u E Y X) x = Eᵀ * Pol R u (X *ᵥ x) * Y := by
  rw [Pol_sum, Matrix.mul_sum, Matrix.sum_mul]
  ext s j
  rw [Matrix.sum_apply]
  simp only [bb, of_apply, ta, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
lemma aaE (x : Fin 15 → ℝ) : aa (al R E Y X) x = Eᵀ * Jac R (X *ᵥ x) * Y := by
  have k : Jac R (X *ᵥ x) = ∑ i, ∑ k, (x i * x k) • ((1 / 2 : ℝ) • Pol R (Xᵀ i) (Xᵀ k)) := by
    rw [Jac_pol, Pol_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pol_comm, Pol_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    module
  rw [k, Matrix.mul_sum, Matrix.sum_mul]
  ext s j
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  simp only [aa, of_apply, al, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _

variable {E Y X}
lemma TmTT (B : Bp R u) (E2 : E * Eᵀ = Jac R u) (Y2 : Y * Yᵀ = 1 - Jac R u) {w y : Fin 16 → ℝ} (hw : Jac R u *ᵥ w = w) (hy : Jac R u *ᵥ y = 0) :
    Tm (ta R u E Y X) (Eᵀ *ᵥ w) *ᵥ (Yᵀ *ᵥ y) = Xᵀ *ᵥ TT R u w y := by
  ext i
  show ((Eᵀ *ᵥ w) ᵥ* ta R u E Y X i) ⬝ᵥ (Yᵀ *ᵥ y) = Xᵀ i ⬝ᵥ TT R u w y
  rw [← dotProduct_mulVec, ta, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Y2, ← mulVec_mulVec, ← mvd, mulVec_mulVec, E2, hw,
    ← mulVec_mulVec, sub_mulVec, hy, one_mulVec, sub_zero, dotProduct_comm (Xᵀ i), TT, B.h.ps, dotProduct_comm]

lemma main2 (B : Bp R u) {a b : Fin 16 → ℝ} (ha : Jac R u *ᵥ a = a) (hb : Jac R u *ᵥ b = b) (a1 : a ⬝ᵥ a = 1) (b1 : b ⬝ᵥ b = 1)
    (ab : a ⬝ᵥ b = 0) (e : Jac R a *ᵥ b = b) :
    ∃ p q : Fin 16 → ℝ, p ⬝ᵥ p = 1 ∧ q ⬝ᵥ q = 1 ∧ Jac R p *ᵥ q = q ∧ ∀ v, v ⬝ᵥ p = 0 → v ⬝ᵥ q = 0 → Jac R p *ᵥ v = Jac R q *ᵥ v := by
  have dD : Jac R u * Jac R u = Jac R u := by rw [B.h.sq, B.hu, one_smul]
  obtain ⟨Y, Y1, Y2⟩ := onb 9 (1 - Jac R u) (by rw [transpose_sub, transpose_one, B.h.sy]) (by rw [mul_sub, sub_mul, sub_mul, dD]; simp)
    (by rw [trace_sub, B.h.tr u B.hu]; simp; norm_num)
  obtain ⟨E, E1, E2⟩ := onb 7 (Jac R u) (B.h.sy u) dD (by rw [B.h.tr u B.hu]; norm_num)
  obtain ⟨X, X1, X2⟩ := onb 15 (1 - vecMulVec u u) (by rw [transpose_sub, transpose_one]; congr 1; ext i j; simp [vecMulVec_apply, mul_comm])
    (by
      have : vecMulVec u u * vecMulVec u u = vecMulVec u u := by rw [mul_vecMulVec, vecMulVec_mulVec, B.hu]; simp
      rw [mul_sub, sub_mul, sub_mul, this]; simp)
    (by rw [trace_sub, trace_vecMulVec, B.hu]; simp; norm_num)
  have EY : Eᵀ * Y = 0 := by
    apply ts0
    calc (Eᵀ * Y)ᵀ * (Eᵀ * Y) = Yᵀ * (E * Eᵀ) * Y := by rw [transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = Yᵀ * Y - Yᵀ * (Y * Yᵀ) * Y := by rw [E2, Y2, Matrix.mul_sub, Matrix.sub_mul]; simp
      _ = Yᵀ * Y - (Yᵀ * Y) * (Yᵀ * Y) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [Y1]; simp
  have YE : Yᵀ * E = 0 := by
    have := congrArg transpose EY
    simpa [transpose_mul] using this
  obtain ⟨D, hD⟩ : ∃ D, D = Jac R u := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 - Jac R u := ⟨_, rfl⟩
  have ED : Eᵀ * D = Eᵀ := by rw [hD, ← E2, ← Matrix.mul_assoc, E1, Matrix.one_mul]
  have DE : D * E = E := by rw [hD, ← E2, Matrix.mul_assoc, E1, Matrix.mul_one]
  have YQ : Yᵀ * Q = Yᵀ := by rw [hQ, ← Y2, ← Matrix.mul_assoc, Y1, Matrix.one_mul]
  have QY : Q * Y = Y := by rw [hQ, ← Y2, Matrix.mul_assoc, Y1, Matrix.mul_one]
  have Xu : ∀ x, u ⬝ᵥ (X *ᵥ x) = 0 := by
    have : Xᵀ *ᵥ u = 0 := by
      have k : X *ᵥ (Xᵀ *ᵥ u) = 0 := by rw [mulVec_mulVec, X2, sub_mulVec, vecMulVec_mulVec, B.hu]; simp
      have := congrArg (Xᵀ *ᵥ ·) k
      simpa [mulVec_mulVec, ← Matrix.mul_assoc, X1] using this
    intro x
    rw [dotProduct_comm, mvd, this, dotProduct_zero]
  have Xx : ∀ x, (X *ᵥ x) ⬝ᵥ (X *ᵥ x) = x ⬝ᵥ x := by
    intro x; rw [mvd, mulVec_mulVec, X1, one_mulVec]
  -- the operator identities
  have ids : ∀ y : Fin 16 → ℝ, u ⬝ᵥ y = 0 → _ := fun y hy =>
    ident (D := D) (Q := Q) (P := Pol R u y) (K := Jac R y) (n := y ⬝ᵥ y) (by rw [hD, dD]) (by rw [hD, hQ]; abel)
      (by have := (polar_facts B.h.sq u y hy).1; rwa [B.hu, one_smul, ← hD] at this)
      (by have := (polar_facts B.h.sq u y hy).2; rwa [B.hu, one_smul, ← hD] at this)
      (by have := (polar_facts B.h.sq y u (by rw [dotProduct_comm]; exact hy)).1; rwa [Pol_comm R y u] at this)
      (B.h.sq y)
  have yb : ∀ x, bb (ta R u E Y X) x = Eᵀ * Pol R u (X *ᵥ x) * Y := bbE E Y X
  have ya : ∀ x, aa (al R E Y X) x = Eᵀ * Jac R (X *ᵥ x) * Y := aaE E Y X
  have ybt : ∀ x, (bb (ta R u E Y X) x)ᵀ = Yᵀ * Pol R u (X *ᵥ x) * E := by
    intro x; rw [yb, transpose_mul, transpose_mul, B.h.psy, transpose_transpose, Matrix.mul_assoc]
  have yat : ∀ x, (aa (al R E Y X) x)ᵀ = Yᵀ * Jac R (X *ᵥ x) * E := by
    intro x; rw [ya, transpose_mul, transpose_mul, B.h.sy, transpose_transpose, Matrix.mul_assoc]
  rw [← hD] at E2
  rw [← hQ] at Y2
  have EM : ∀ M : Matrix (Fin 16) (Fin 7) ℝ, E * (Eᵀ * M) = D * M := fun M => by rw [← Matrix.mul_assoc, E2]
  have EM9 : ∀ M : Matrix (Fin 16) (Fin 9) ℝ, E * (Eᵀ * M) = D * M := fun M => by rw [← Matrix.mul_assoc, E2]
  have YM : ∀ M : Matrix (Fin 16) (Fin 7) ℝ, Y * (Yᵀ * M) = Q * M := fun M => by rw [← Matrix.mul_assoc, Y2]
  have YM9 : ∀ M : Matrix (Fin 16) (Fin 9) ℝ, Y * (Yᵀ * M) = Q * M := fun M => by rw [← Matrix.mul_assoc, Y2]
  have h1 : ∀ x, aa (al R E Y X) x * (bb (ta R u E Y X) x)ᵀ + bb (ta R u E Y X) x * (aa (al R E Y X) x)ᵀ = 0 := by
    intro x
    obtain ⟨-, -, i1, -⟩ := ids (X *ᵥ x) (Xu x)
    rw [yat, ya, ybt, yb]
    have k := congrArg (fun M => Eᵀ * M * E) i1
    simp only [Matrix.mul_zero, Matrix.zero_mul] at k
    rw [← k]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, DE, YM]
    simp only [← Matrix.mul_assoc, ED]
  have h5 : ∀ x, bb (ta R u E Y X) x * (bb (ta R u E Y X) x)ᵀ = (x ⬝ᵥ x) • 1 - Eᵀ * Jac R (X *ᵥ x) * E := by
    intro x
    obtain ⟨-, -, -, i1, -⟩ := ids (X *ᵥ x) (Xu x)
    rw [ybt, yb]
    have k := congrArg (fun M => Eᵀ * M * E) i1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, DE, Xx, E1] at k
    simp only [← Matrix.mul_assoc, ED] at k
    simp only [Matrix.mul_assoc, YM]
    simp only [← Matrix.mul_assoc]
    exact k
  have h6 : ∀ x, (bb (ta R u E Y X) x)ᵀ * bb (ta R u E Y X) x = Yᵀ * Jac R (X *ᵥ x) * Y := by
    intro x
    obtain ⟨-, -, -, -, i1, -⟩ := ids (X *ᵥ x) (Xu x)
    rw [ybt, yb]
    have k := congrArg (fun M => Yᵀ * M * Y) i1
    simp only [Matrix.mul_assoc, QY] at k
    simp only [← Matrix.mul_assoc, YQ] at k
    simp only [Matrix.mul_assoc, EM9]
    simp only [← Matrix.mul_assoc]
    exact k
  have h3 : ∀ x, (aa (al R E Y X) x)ᵀ * aa (al R E Y X) x = (bb (ta R u E Y X) x)ᵀ * ((x ⬝ᵥ x) • 1 - bb (ta R u E Y X) x * (bb (ta R u E Y X) x)ᵀ) * bb (ta R u E Y X) x := by
    intro x
    obtain ⟨-, -, -, -, -, i1, -⟩ := ids (X *ᵥ x) (Xu x)
    rw [h5, sub_sub_cancel, yat, ya, ybt, yb]
    have k := congrArg (fun M => Yᵀ * M * Y) i1
    simp only [Matrix.mul_assoc, QY] at k
    simp only [← Matrix.mul_assoc, YQ] at k
    simp only [Matrix.mul_assoc, EM9]
    simp only [← Matrix.mul_assoc] at k ⊢
    simp only [Matrix.mul_assoc, EM9] at k ⊢
    exact k.symm
  have h4 : ∀ x, bb (ta R u E Y X) x * (bb (ta R u E Y X) x)ᵀ * aa (al R E Y X) x = aa (al R E Y X) x * (bb (ta R u E Y X) x)ᵀ * bb (ta R u E Y X) x := by
    intro x
    obtain ⟨-, -, -, -, -, -, i1⟩ := ids (X *ᵥ x) (Xu x)
    rw [Matrix.mul_assoc (aa (al R E Y X) x), h6, h5, ya, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    have k := congrArg (fun M => Eᵀ * M * Y) i1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, QY, Xx] at k
    simp only [← Matrix.mul_assoc, ED] at k
    simp only [Matrix.mul_assoc, EM9, YM9] at k ⊢
    exact k.symm
  have Es : ∀ s, Jac R u *ᵥ (Eᵀ s) = Eᵀ s := by
    intro s; ext i; rw [← hD]; exact congrFun (congrFun DE i) s
  have Ys : ∀ s, Jac R u *ᵥ (Yᵀ s) = 0 := by
    intro s
    have : D * Y = 0 := by rw [← E2, Matrix.mul_assoc, EY, Matrix.mul_zero]
    ext i; rw [← hD]; exact congrFun (congrFun this i) s
  have ent : ∀ i s j, ta R u E Y X i s j = TT R u (Eᵀ s) (Yᵀ j) ⬝ᵥ Xᵀ i := by
    intro i s j
    rw [TT, B.h.ps, dotProduct_comm]
    rw [ta, Matrix.mul_assoc]; rfl
  have Xs : ∀ v v' : Fin 16 → ℝ, v ⬝ᵥ u = 0 → ∑ i, (v ⬝ᵥ Xᵀ i) * (v' ⬝ᵥ Xᵀ i) = v ⬝ᵥ v' := by
    intro v v' h
    have : (Xᵀ *ᵥ v) ⬝ᵥ (Xᵀ *ᵥ v') = v ⬝ᵥ v' := by
      rw [← mvd, mulVec_mulVec, X2, sub_mulVec, vecMulVec_mulVec, dotProduct_comm u v, h]; simp
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_comm v, dotProduct_comm v']; rfl
  have hτ : Tn (ta R u E Y X) := by
    intro s s' j j'
    simp only [ent, Finset.sum_add_distrib]
    rw [Xs _ _ (Tuu B (Es s) (Ys j)), Xs _ _ (Tuu B (Es s') (Ys j))]
    have oE : ∀ s t, Eᵀ s ⬝ᵥ Eᵀ t = if s = t then 1 else 0 := fun s t => (congrFun (congrFun E1 s) t).trans (Matrix.one_apply)
    have oY : ∀ s t, Yᵀ s ⬝ᵥ Yᵀ t = if s = t then 1 else 0 := fun s t => (congrFun (congrFun Y1 s) t).trans (Matrix.one_apply)
    by_cases hs : s = s'
    · subst hs
      rw [Tn2 B (Es s) (Ys j) (Ys j'), oE, oY]
      by_cases hj : j = j' <;> simp [hj]; norm_num
    · rw [Tsk B (Es s) (Es s') (by rw [oE, if_neg hs]) (Ys j) (Ys j')]
      simp [hs]
  rcases alg (ta R u E Y X) (al R E Y X) hτ h1 h3 h4 with ⟨ρ, ρ1, ρ2⟩ | hrk
  · -- linear factor
    have dn := dens _ _ hτ h3 ρ ρ2
    let M : (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 7) ℝ :=
      { toFun := fun z => (z ⬝ᵥ u) • E + E * (∑ i, (Xᵀ *ᵥ z) i • ρ i) + Y * (bb (ta R u E Y X) (Xᵀ *ᵥ z))ᵀ
        map_add' := fun x y => by
          have : bb (ta R u E Y X) (Xᵀ *ᵥ (x + y)) = bb (ta R u E Y X) (Xᵀ *ᵥ x) + bb (ta R u E Y X) (Xᵀ *ᵥ y) := by
            ext s j; simp [bb, mulVec_add, mul_add, Finset.sum_add_distrib]
          rw [this]
          simp only [mulVec_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_dotProduct, Matrix.mul_add, transpose_add]
          abel
        map_smul' := fun r x => by
          have : bb (ta R u E Y X) (Xᵀ *ᵥ (r • x)) = r • bb (ta R u E Y X) (Xᵀ *ᵥ x) := by
            ext s j; simp only [bb, mulVec_smul, of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this]
          simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_dotProduct, Matrix.mul_smul, transpose_smul, smul_add, RingHom.id_apply] }
    have key : ∀ z, ∃ (r : Matrix (Fin 7) (Fin 7) ℝ) (x : Fin 15 → ℝ), M z = (z ⬝ᵥ u) • E + E * r + Y * (bb (ta R u E Y X) x)ᵀ ∧ rᵀ = -r ∧
        r * bb (ta R u E Y X) x = aa (al R E Y X) x ∧ rᵀ * r + bb (ta R u E Y X) x * (bb (ta R u E Y X) x)ᵀ = (x ⬝ᵥ x) • 1 ∧ z = X *ᵥ x + (z ⬝ᵥ u) • u ∧
        z ⬝ᵥ z = x ⬝ᵥ x + (z ⬝ᵥ u) * (z ⬝ᵥ u) := by
      intro z
      have zz : z = X *ᵥ (Xᵀ *ᵥ z) + (z ⬝ᵥ u) • u := by
        rw [mulVec_mulVec, X2, sub_mulVec, vecMulVec_mulVec, dotProduct_comm u z]; simp
      refine ⟨∑ i, (Xᵀ *ᵥ z) i • ρ i, Xᵀ *ᵥ z, rfl, ?_, ρ2 _, dn _, zz, ?_⟩
      · rw [transpose_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [transpose_smul, ρ1, smul_neg]
      · obtain ⟨x, hx⟩ : ∃ x, x = Xᵀ *ᵥ z := ⟨_, rfl⟩
        obtain ⟨t, ht⟩ : ∃ t, t = z ⬝ᵥ u := ⟨_, rfl⟩
        rw [← hx, ← ht] at zz ⊢
        rw [zz]
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, Xx, Xu, B.hu, dotProduct_comm (X *ᵥ x) u, smul_eq_mul]; ring
    refine cliffgood B.h M (fun z => ?_) (fun z => ?_)
    · obtain ⟨r, x, k1, k2, k3, k4, k5, k6⟩ := key z
      rw [k1, k6]
      generalize z ⬝ᵥ u = t at *
      generalize hb' : bb (ta R u E Y X) x = b' at *
      have : (t • E + E * r + Y * b'ᵀ)ᵀ * (t • E + E * r + Y * b'ᵀ) = (t * t) • (Eᵀ * E) + t • (Eᵀ * E * r) + t • (rᵀ * (Eᵀ * E)) + rᵀ * (Eᵀ * E) * r + b' * (Yᵀ * Y) * b'ᵀ
          + t • (Eᵀ * Y * b'ᵀ) + t • (b' * (Yᵀ * E)) + rᵀ * (Eᵀ * Y) * b'ᵀ + b' * (Yᵀ * E) * r := by
        simp only [transpose_add, transpose_smul, transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        module
      rw [this, E1, Y1, EY, YE]
      simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero]
      rw [add_smul, ← k4, k2]; module
    · obtain ⟨r, x, k1, k2, k3, k4, k5, k6⟩ := key z
      obtain ⟨z1, z2, -⟩ := ids (X *ᵥ x) (Xu x)
      have dq : D + Q = 1 := by rw [hD, hQ]; abel
      have JZ : Jac R z = Jac R (X *ᵥ x) + (z ⬝ᵥ u) • Pol R u (X *ᵥ x) + ((z ⬝ᵥ u) * (z ⬝ᵥ u)) • D := by
        conv_lhs => rw [k5]
        rw [Jac_add, Pol_comm, hD]
      rw [k1, JZ]
      generalize z ⬝ᵥ u = t at *
      have l1 : E * bb (ta R u E Y X) x * Yᵀ = D * Pol R u (X *ᵥ x) * Q := by
        rw [yb, ← E2, ← Y2]; simp only [Matrix.mul_assoc]
      have l2 : Y * (bb (ta R u E Y X) x)ᵀ * Eᵀ = Q * Pol R u (X *ᵥ x) * D := by
        rw [ybt, ← E2, ← Y2]; simp only [Matrix.mul_assoc]
      have l3 : E * aa (al R E Y X) x * Yᵀ = D * Jac R (X *ᵥ x) * Q := by
        rw [ya, ← E2, ← Y2]; simp only [Matrix.mul_assoc]
      have l4 : Y * (aa (al R E Y X) x)ᵀ * Eᵀ = Q * Jac R (X *ᵥ x) * D := by
        rw [yat, ← E2, ← Y2]; simp only [Matrix.mul_assoc]
      have l5 : Y * ((bb (ta R u E Y X) x)ᵀ * bb (ta R u E Y X) x) * Yᵀ = Q * Jac R (X *ᵥ x) * Q := by
        rw [h6, ← Y2]; simp only [Matrix.mul_assoc]
      have l6 : E * (rᵀ * r) * Eᵀ = D * Jac R (X *ᵥ x) * D := by
        have : rᵀ * r = Eᵀ * Jac R (X *ᵥ x) * E := by
          rw [h5] at k4; linear_combination (norm := module) k4
        rw [this, ← E2]; simp only [Matrix.mul_assoc]
      have rr : r * rᵀ = rᵀ * r := by rw [k2]; simp
      have k3t : (bb (ta R u E Y X) x)ᵀ * rᵀ = (aa (al R E Y X) x)ᵀ := by rw [← transpose_mul, k3]
      have ex : (t • E + E * r + Y * (bb (ta R u E Y X) x)ᵀ) * (t • E + E * r + Y * (bb (ta R u E Y X) x)ᵀ)ᵀ =
          (t * t) • (E * Eᵀ) + t • (E * rᵀ * Eᵀ) + t • (E * r * Eᵀ) + E * (r * rᵀ) * Eᵀ + t • (E * bb (ta R u E Y X) x * Yᵀ) + t • (Y * (bb (ta R u E Y X) x)ᵀ * Eᵀ)
          + E * (r * bb (ta R u E Y X) x) * Yᵀ + Y * ((bb (ta R u E Y X) x)ᵀ * rᵀ) * Eᵀ + Y * ((bb (ta R u E Y X) x)ᵀ * bb (ta R u E Y X) x) * Yᵀ := by
        simp only [transpose_add, transpose_smul, transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        module
      rw [ex, rr, k3, k3t, l1, l2, l3, l4, l5, l6, E2, k2]
      have sp : ∀ W : Matrix (Fin 16) (Fin 16) ℝ, W = D * W * D + D * W * Q + Q * W * D + Q * W * Q := by
        intro W
        calc W = (D + Q) * W * (D + Q) := by rw [dq]; simp
          _ = _ := by noncomm_ring
      have s1 := sp (Jac R (X *ᵥ x))
      have s2 := sp (Pol R u (X *ᵥ x))
      rw [z1, z2] at s2
      conv_rhs => rw [s1, s2]
      simp only [Matrix.mul_neg, Matrix.neg_mul]
      module
  · -- small rank
    refine ⟨u, a, B.hu, a1, ha, case2 B (fun a c ha hc a1 c1 ac => ?_) ha hb a1 b1 ab e⟩
    have nv : ∀ w v : Fin 16 → ℝ, Jac R u *ᵥ w = w → (Eᵀ *ᵥ w) ⬝ᵥ (Eᵀ *ᵥ v) = w ⬝ᵥ v := by
      intro w v hw
      rw [← mvd, mulVec_mulVec, E2, hD, hw]
    have nmm := nm_of hτ
    have i2 : (Tm (ta R u E Y X) (Eᵀ *ᵥ c))ᵀ * Tm (ta R u E Y X) (Eᵀ *ᵥ c) = 1 := by
      have := nmm (Eᵀ *ᵥ c) (Eᵀ *ᵥ c)
      rw [nv c c hc, c1] at this
      linear_combination (norm := module) (1 / 2 : ℝ) • this
    let w0 : Fin 7 → ℂ := fun s => ((Eᵀ *ᵥ a) s : ℂ) + Complex.I * ((Eᵀ *ᵥ c) s : ℂ)
    have w00 : w0 ≠ 0 := by
      intro h
      have : Eᵀ *ᵥ a = 0 := by
        ext s
        have := congrArg Complex.re (congrFun h s)
        simpa [w0] using this
      have k := nv a a ha
      rw [this, a1] at k
      simp at k
    have w01 : w0 ⬝ᵥ w0 = 0 := by
      have p1 := congrArg (algebraMap ℝ ℂ) (nv a a ha)
      have p2 := congrArg (algebraMap ℝ ℂ) (nv c c hc)
      have p3 := congrArg (algebraMap ℝ ℂ) (nv a c ha)
      rw [a1] at p1; rw [c1] at p2; rw [ac] at p3
      simp only [dotProduct, map_sum, map_mul, Complex.coe_algebraMap, map_one, map_zero, Complex.ofReal_one, Complex.ofReal_zero] at p1 p2 p3
      have : w0 ⬝ᵥ w0 = (∑ s, ((Eᵀ *ᵥ a) s : ℂ) * ((Eᵀ *ᵥ a) s : ℂ)) + 2 * Complex.I * (∑ s, ((Eᵀ *ᵥ a) s : ℂ) * ((Eᵀ *ᵥ c) s : ℂ)) +
          Complex.I * Complex.I * ∑ s, ((Eᵀ *ᵥ c) s : ℂ) * ((Eᵀ *ᵥ c) s : ℂ) := by
        simp only [dotProduct, w0, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [this, p1, p2, p3, Complex.I_mul_I]; ring
    have hr := hrk w0 w00 w01
    have eT : Tm (fun i => (ta R u E Y X i).map (algebraMap ℝ ℂ)) w0 =
        (Tm (ta R u E Y X) (Eᵀ *ᵥ a)).map (algebraMap ℝ ℂ) + Complex.I • (Tm (ta R u E Y X) (Eᵀ *ᵥ c)).map (algebraMap ℝ ℂ) := by
      ext i j
      simp only [Tm, of_apply, vecMul, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, map_sum, map_mul, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib, w0, Complex.coe_algebraMap, Complex.ofReal_sum, Complex.ofReal_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [eT] at hr
    obtain ⟨m, m0, hm⟩ := hyp8 _ _ i2 hr
    have DY : D * Y = 0 := by rw [← E2, Matrix.mul_assoc, EY, Matrix.mul_zero]
    refine ⟨Y *ᵥ m, by rw [mulVec_mulVec, ← hD, DY, zero_mulVec], ?_, fun p hp hpm => ?_⟩
    · intro h
      apply m0
      have := congrArg (Yᵀ *ᵥ ·) h
      simpa [mulVec_mulVec, Y1] using this
    · obtain ⟨q, hq⟩ := hm (Yᵀ *ᵥ p) (by have t := hpm; rw [dotProduct_comm p, mvd, dotProduct_comm] at t; exact t)
      have hq0 : Jac R u *ᵥ (Y *ᵥ q) = 0 := by rw [mulVec_mulVec, ← hD, DY, zero_mulVec]
      refine ⟨Y *ᵥ q, hq0, ?_⟩
      have k1 := TmTT (X := X) B (by rw [E2, hD]) (by rw [Y2, hQ]) ha hp
      have k2 := TmTT (X := X) B (by rw [E2, hD]) (by rw [Y2, hQ]) hc hq0
      have yy : Yᵀ *ᵥ (Y *ᵥ q) = q := by rw [mulVec_mulVec, Y1, one_mulVec]
      rw [yy] at k2
      rw [k1, k2] at hq
      have back : ∀ v : Fin 16 → ℝ, v ⬝ᵥ u = 0 → X *ᵥ (Xᵀ *ᵥ v) = v := by
        intro v hv
        rw [mulVec_mulVec, X2, sub_mulVec, vecMulVec_mulVec, dotProduct_comm u v, hv]; simp
      rw [← back _ (Tuu B ha hp), hq, back _ (Tuu B hc hq0)]
end join
end

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1

open Matrix in
open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro R r1 r2 r3 hP w x hw hx e m v v1 v2
  have h := mkCur r1 r2 r3 hP
  obtain ⟨u, a, b, ⟨h1, h2, h3, h4, h5, h6⟩, e1, e2, e3⟩ := clique3 h (by simp)
  obtain ⟨p, q, p1, q1, pq, g⟩ := main2 ⟨h, h1⟩ e1 e2 h2 h3 h6 e3
  exact finish h p1 q1 pq g hw hx e (m p q p1 q1 pq) v v1 v2
