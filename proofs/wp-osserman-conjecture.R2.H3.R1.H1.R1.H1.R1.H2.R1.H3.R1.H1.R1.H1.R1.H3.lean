import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3

open Matrix

abbrev Jac (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (u : Fin 16 → ℝ) :
    Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l

/-- The curvature tensor as a form in four vectors. -/
def F (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (a b c d : Fin 16 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, a i * b j * c k * d l * R i j k l

section form
variable (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ)

lemma F_congr {f g : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} (h : ∀ i j k l, f i j k l = g i j k l) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, g i j k l :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => h i j k l

lemma F_add1 (a a' b c d : Fin 16 → ℝ) : F R (a + a') b c d = F R a b c d + F R a' b c d := by
  simp only [F, ← Finset.sum_add_distrib]
  exact F_congr fun i j k l => by simp only [Pi.add_apply]; ring
lemma F_add2 (a b b' c d : Fin 16 → ℝ) : F R a (b + b') c d = F R a b c d + F R a b' c d := by
  simp only [F, ← Finset.sum_add_distrib]
  exact F_congr fun i j k l => by simp only [Pi.add_apply]; ring
lemma F_add3 (a b c c' d : Fin 16 → ℝ) : F R a b (c + c') d = F R a b c d + F R a b c' d := by
  simp only [F, ← Finset.sum_add_distrib]
  exact F_congr fun i j k l => by simp only [Pi.add_apply]; ring
lemma F_smul1 (t : ℝ) (a b c d : Fin 16 → ℝ) : F R (t • a) b c d = t * F R a b c d := by
  simp only [F, Finset.mul_sum]
  exact F_congr fun i j k l => by simp only [Pi.smul_apply, smul_eq_mul]; ring
lemma F_smul2 (t : ℝ) (a b c d : Fin 16 → ℝ) : F R a (t • b) c d = t * F R a b c d := by
  simp only [F, Finset.mul_sum]
  exact F_congr fun i j k l => by simp only [Pi.smul_apply, smul_eq_mul]; ring
lemma F_smul3 (t : ℝ) (a b c d : Fin 16 → ℝ) : F R a b (t • c) d = t * F R a b c d := by
  simp only [F, Finset.mul_sum]
  exact F_congr fun i j k l => by simp only [Pi.smul_apply, smul_eq_mul]; ring
lemma F_smul4 (t : ℝ) (a b c d : Fin 16 → ℝ) : F R a b c (t • d) = t * F R a b c d := by
  simp only [F, Finset.mul_sum]
  exact F_congr fun i j k l => by simp only [Pi.smul_apply, smul_eq_mul]; ring

variable {R}

lemma pair_symm (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : Fin 16) :
    R i j k l = R k l i j := by
  linarith [r3 i j k l, r3 j k l i, r3 k l i j, r3 l i j k, r1 i j k l, r2 i j k l, r1 j k i l,
    r2 j k i l, r1 k i j l, r2 k i j l, r1 j k l i, r2 j k l i, r1 k l j i, r2 k l j i,
    r1 l j k i, r2 l j k i, r1 k l i j, r2 k l i j, r1 l i k j, r2 l i k j, r1 i k l j,
    r2 i k l j, r1 l i j k, r2 l i j k, r1 i j l k, r2 i j l k, r1 j l i k, r2 j l i k]

lemma F_flip (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (a b c d : Fin 16 → ℝ) : F R a b c d = F R b a d c := by
  have e : F R b a d c = ∑ j, ∑ i, ∑ l, ∑ k, b j * a i * d l * c k * R j i l k := rfl
  rw [e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [r1 i j k l, r2 j i k l]
  ring

lemma F_pair (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (a b c d : Fin 16 → ℝ) : F R a b c d = F R c d a b := by
  have h : ∀ f : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    intro f
    have := Finset.sum_comm (s := (Finset.univ : Finset (Fin 16 × Fin 16)))
      (t := (Finset.univ : Finset (Fin 16 × Fin 16))) (f := fun p q => f p.1 p.2 q.1 q.2)
    simpa only [Fintype.sum_prod_type] using this
  rw [F, h, F]
  exact F_congr fun k l i j => by rw [pair_symm r1 r2 r3 i j k l]; ring

lemma F_jac (u x y : Fin 16 → ℝ) : F R x u u y = y ⬝ᵥ (Jac R u).mulVec x := by
  have e : y ⬝ᵥ (Jac R u).mulVec x = ∑ l, ∑ i, ∑ j, ∑ k, x i * u j * u k * y l * R i j k l := by
    simp only [dotProduct, mulVec, of_apply, Finset.sum_mul, Finset.mul_sum]
    exact F_congr fun l i j k => by ring
  rw [e, F]
  exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun j _ => Finset.sum_comm))).symm

end form

lemma dot_nonneg (x : Fin 16 → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma skew_dot {K : Matrix (Fin 16) (Fin 16) ℝ} (hK : K.transpose = -K) (x y : Fin 16 → ℝ) :
    K.mulVec x ⬝ᵥ y = -(x ⬝ᵥ K.mulVec y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hK, neg_mulVec, neg_dotProduct, neg_neg]

lemma proj_dot {Q : Matrix (Fin 16) (Fin 16) ℝ} (q1 : Q.transpose = Q) (q2 : Q * Q = Q)
    (x : Fin 16 → ℝ) : x ⬝ᵥ Q.mulVec x = Q.mulVec x ⬝ᵥ Q.mulVec x := by
  conv_rhs => rw [dotProduct_mulVec, ← mulVec_transpose, q1, mulVec_mulVec, q2, dotProduct_comm]

section scalar
variable {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} {K : Matrix (Fin 16) (Fin 16) ℝ}

/-- The hypothesis at unit vectors gives the cubic identity at all vectors. -/
lemma cubic (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Jac R u).mulVec (K.mulVec u) = K.mulVec u) (u y : Fin 16 → ℝ) :
    F R (K.mulVec u) u u y = (u ⬝ᵥ u) * (K.mulVec u ⬝ᵥ y) := by
  by_cases h0 : u ⬝ᵥ u = 0
  · have : u = 0 := dotProduct_self_eq_zero.1 h0
    subst this
    have := F_smul2 R 0 (K.mulVec 0) 0 0 y
    simp only [zero_smul, zero_mul] at this
    rw [this]; simp
  · have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (dot_nonneg u) (Ne.symm h0)
    set r := Real.sqrt (u ⬝ᵥ u) with hr
    have r0 : 0 < r := Real.sqrt_pos.2 hp
    have r2 : r * r = u ⬝ᵥ u := Real.mul_self_sqrt hp.le
    have hw : ∑ i, (r⁻¹ • u) i * (r⁻¹ • u) i = 1 := by
      change (r⁻¹ • u) ⬝ᵥ (r⁻¹ • u) = 1
      rw [smul_dotProduct, dotProduct_smul, ← r2, smul_eq_mul, smul_eq_mul]
      field_simp
    have e := F_jac (R := R) (r⁻¹ • u) (K.mulVec (r⁻¹ • u)) y
    rw [h _ hw, mulVec_smul, F_smul1, F_smul2, F_smul3, dotProduct_smul, smul_eq_mul,
      dotProduct_comm y] at e
    rw [← r2]
    field_simp at e
    linarith

lemma polar (hF : ∀ u y : Fin 16 → ℝ, F R (K.mulVec u) u u y = (u ⬝ᵥ u) * (K.mulVec u ⬝ᵥ y))
    (u v y : Fin 16 → ℝ) (huv : u ⬝ᵥ v = 0) :
    F R (K.mulVec v) u u y + F R (K.mulVec u) v u y + F R (K.mulVec u) u v y =
      (u ⬝ᵥ u) * (K.mulVec v ⬝ᵥ y) := by
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huv
  have a := hF (u + v) y
  have b := hF (u + (-1 : ℝ) • v) y
  have c := hF v y
  simp only [mulVec_add, mulVec_smul, F_add1, F_add2, F_add3, F_smul1, F_smul2, F_smul3,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, huv, hvu] at a b
  linarith

lemma scalar (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (hP : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Jac R u).transpose = Jac R u ∧ Jac R u * Jac R u = Jac R u ∧ (Jac R u).trace ≤ 8)
    (hK : K.transpose = -K) (h0 : K ≠ 0)
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (Jac R u).mulVec (K.mulVec u) = K.mulVec u) :
    ∃ c : ℝ, 0 < c ∧ K * K = -(c • (1 : Matrix (Fin 16) (Fin 16) ℝ)) := by
  have hF := cubic h
  -- symmetry of the sectional form
  have ksymm : ∀ x y, F R y x x y = F R x y y x := fun x y => F_flip r1 r2 y x x y
  have norm2 : ∀ (u : Fin 16 → ℝ) (α : ℝ), K.mulVec (K.mulVec u) = (-α) • u →
      K.mulVec u ⬝ᵥ K.mulVec u = α * (u ⬝ᵥ u) := by
    intro u α hu
    rw [skew_dot hK, hu, dotProduct_smul, smul_eq_mul]; ring
  have orth : ∀ (u v : Fin 16 → ℝ) (α β : ℝ), α ≠ β → K.mulVec (K.mulVec u) = (-α) • u →
      K.mulVec (K.mulVec v) = (-β) • v → u ⬝ᵥ v = 0 := by
    intro u v α β hab hu hv
    have e : K.mulVec (K.mulVec u) ⬝ᵥ v = u ⬝ᵥ K.mulVec (K.mulVec v) := by
      rw [skew_dot hK, skew_dot hK, neg_neg]
    rw [hu, hv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at e
    have : (α - β) * (u ⬝ᵥ v) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab)
  -- the first step
  have L1 : ∀ (u v : Fin 16 → ℝ) (α β : ℝ), α ≠ β → K.mulVec (K.mulVec u) = (-α) • u →
      K.mulVec (K.mulVec v) = (-β) • v →
      F R (K.mulVec u) v v (K.mulVec u) = α * (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    intro u v α β hab hu hv
    have huv := orth u v α β hab hu hv
    have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huv
    have hKu : K.mulVec (K.mulVec (K.mulVec u)) = (-α) • K.mulVec u := by rw [hu, mulVec_smul]
    have hKv : K.mulVec (K.mulVec (K.mulVec v)) = (-β) • K.mulVec v := by rw [hv, mulVec_smul]
    have hKK := orth _ _ α β hab hKu hKv
    have p2 := polar hF v u (K.mulVec u) hvu
    have p1 := polar hF (K.mulVec u) (K.mulVec v) (K.mulVec (K.mulVec v)) hKK
    rw [norm2 u α hu] at p2
    rw [norm2 _ β hKv, norm2 u α hu, norm2 v β hv] at p1
    simp only [hu, hv, F_smul1, F_smul4] at p1
    have s1 : F R v (K.mulVec u) (K.mulVec u) v = F R (K.mulVec u) v v (K.mulVec u) :=
      F_flip r1 r2 _ _ _ _
    have s2 : F R u (K.mulVec v) (K.mulVec u) v = F R (K.mulVec v) u v (K.mulVec u) :=
      F_flip r1 r2 _ _ _ _
    have s3 : F R u (K.mulVec u) (K.mulVec v) v = F R (K.mulVec v) v u (K.mulVec u) :=
      F_pair r1 r2 r3 _ _ _ _
    rw [s1, s2, s3] at p1
    by_cases hb : β = 0
    · have hz : K.mulVec v = 0 := by
        have := norm2 v β hv
        rw [hb, zero_mul] at this
        exact dotProduct_self_eq_zero.1 this
      have z1 : F R (K.mulVec v) u v (K.mulVec u) = 0 := by
        have := F_smul1 R 0 (K.mulVec v) u v (K.mulVec u)
        rw [zero_smul, zero_mul, ← hz] at this
        exact this
      have z2 : F R (K.mulVec v) v u (K.mulVec u) = 0 := by
        have := F_smul1 R 0 (K.mulVec v) v u (K.mulVec u)
        rw [zero_smul, zero_mul, ← hz] at this
        exact this
      linarith
    · have key : β * (α - β) * (F R (K.mulVec v) u v (K.mulVec u) +
          F R (K.mulVec v) v u (K.mulVec u)) = 0 := by
        linear_combination p1 - β ^ 2 * p2
      have := (mul_eq_zero.1 key).resolve_left (mul_ne_zero hb (sub_ne_zero.2 hab))
      linarith
  have L2 : ∀ (u v : Fin 16 → ℝ) (α β : ℝ), α ≠ β → α ≠ 0 → K.mulVec (K.mulVec u) = (-α) • u →
      K.mulVec (K.mulVec v) = (-β) • v → F R u v v u = (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    intro u v α β hab ha hu hv
    have hKu : K.mulVec (K.mulVec (K.mulVec u)) = (-α) • K.mulVec u := by rw [hu, mulVec_smul]
    have e := L1 _ v α β hab hKu hv
    rw [norm2 u α hu, hu, F_smul1, F_smul4] at e
    have : α ^ 2 * (F R u v v u - (u ⬝ᵥ u) * (v ⬝ᵥ v)) = 0 := by linear_combination e
    have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 ha)
    linarith
  -- an orthonormal basis of eigenvectors
  obtain ⟨β, V, hV, hE⟩ : ∃ (β : Fin 16 → ℝ) (V : Matrix (Fin 16) (Fin 16) ℝ),
      V.transpose * V = 1 ∧ ∀ i, K.mulVec (K.mulVec (V.transpose i)) = (-β i) • V.transpose i := by
    have hH : (-(K * K)).IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, hK,
        neg_mul_neg]
    refine ⟨hH.eigenvalues, Matrix.of fun a i => hH.eigenvectorBasis i a, ?_, fun i => ?_⟩
    · ext i j
      have := orthonormal_iff_ite.1 hH.eigenvectorBasis.orthonormal j i
      rw [PiLp.inner_apply] at this
      rw [mul_apply, one_apply]
      simp only [transpose_apply, of_apply, RCLike.inner_apply, conj_trivial] at this ⊢
      rw [this]
      simp only [eq_comm]
    · have := hH.mulVec_eigenvectorBasis i
      rw [neg_mulVec] at this
      have hc : (Matrix.of fun a i => hH.eigenvectorBasis i a : Matrix (Fin 16) (Fin 16) ℝ).transpose i =
          (hH.eigenvectorBasis i).ofLp := rfl
      rw [hc, mulVec_mulVec, neg_smul, ← this, neg_neg]
  have hV' : V * V.transpose = 1 := mul_eq_one_comm.1 hV
  have dV : ∀ i j, V.transpose i ⬝ᵥ V.transpose j = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun hV i) j
    rwa [one_apply, mul_apply] at this
  have uV : ∀ i, V.transpose i ⬝ᵥ V.transpose i = 1 := fun i => by rw [dV, if_pos rfl]
  have parseval : ∀ y : Fin 16 → ℝ, ∑ i, (V.transpose i ⬝ᵥ y) * (V.transpose i ⬝ᵥ y) = y ⬝ᵥ y := by
    intro y
    have : V.transpose.mulVec y ⬝ᵥ V.transpose.mulVec y = y ⬝ᵥ y := by
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hV', one_mulVec]
    exact this
  have tr : ∀ Q : Matrix (Fin 16) (Fin 16) ℝ,
      Q.trace = ∑ i, V.transpose i ⬝ᵥ Q.mulVec (V.transpose i) := by
    intro Q
    have : (V.transpose * (Q * V)).trace = Q.trace := by
      rw [trace_mul_comm, Matrix.mul_assoc, hV', Matrix.mul_one]
    rw [← this]
    rfl
  have sec : ∀ i j, F R (V.transpose j) (V.transpose i) (V.transpose i) (V.transpose j) =
      (Jac R (V.transpose i)).mulVec (V.transpose j) ⬝ᵥ
        (Jac R (V.transpose i)).mulVec (V.transpose j) := by
    intro i j
    obtain ⟨p1, p2, -⟩ := hP _ (uV i)
    rw [F_jac, proj_dot p1 p2]
  have sec0 : ∀ i j, 0 ≤ F R (V.transpose j) (V.transpose i) (V.transpose i) (V.transpose j) :=
    fun i j => by rw [sec]; exact dot_nonneg _
  have trs : ∀ i, ∑ j, F R (V.transpose j) (V.transpose i) (V.transpose i) (V.transpose j) ≤ 8 := by
    intro i
    have := (hP _ (uV i)).2.2
    rw [tr] at this
    simpa only [F_jac] using this
  have one : ∀ i j, β i ≠ β j →
      F R (V.transpose j) (V.transpose i) (V.transpose i) (V.transpose j) = 1 := by
    intro i j hij
    by_cases hj : β j = 0
    · have hi : β i ≠ 0 := fun hi => hij (hi.trans hj.symm)
      rw [ksymm, L2 _ _ _ _ hij hi (hE i) (hE j), uV, uV, one_mul]
    · rw [L2 _ _ _ _ (Ne.symm hij) hj (hE j) (hE i), uV, uV, one_mul]
  have nn : ∀ i, 0 ≤ β i := by
    intro i
    have := norm2 _ _ (hE i)
    rw [uV, mul_one] at this
    rw [← this]; exact dot_nonneg _
  have all : ∀ c : ℝ, (∀ i, β i = c) → K * K = -(c • (1 : Matrix (Fin 16) (Fin 16) ℝ)) := by
    intro c hc
    have : K * K * V = -(c • V) := by
      ext a i
      have := congrFun (hE i) a
      rw [mulVec_mulVec, hc] at this
      simpa [mul_apply, mulVec, dotProduct] using this
    calc K * K = K * K * V * V.transpose := by rw [Matrix.mul_assoc (K * K), hV', Matrix.mul_one]
      _ = _ := by rw [this, Matrix.neg_mul, Matrix.smul_mul, hV']
  obtain ⟨p, hp⟩ : ∃ p, β p ≠ 0 := by
    by_contra hn
    push Not at hn
    have h2 := all 0 hn
    rw [zero_smul, neg_zero] at h2
    apply h0
    have : K.transpose * K = 0 := by rw [hK, Matrix.neg_mul, h2, neg_zero]
    have h3 := (conjTranspose_mul_self_eq_zero (A := K)).1
    rw [conjTranspose_eq_transpose_of_trivial] at h3
    exact h3 this
  have hp0 : 0 < β p := lt_of_le_of_ne (nn p) (Ne.symm hp)
  refine ⟨β p, hp0, all _ ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨q, hq⟩ := hn
  classical
  let S : Finset (Fin 16) := Finset.univ.filter fun i => β i = β p
  have b1 : (S.card : ℝ) ≤ 8 := by
    refine le_trans ?_ (trs q)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun j _ _ => sec0 q j)
    rw [Finset.sum_congr rfl fun j hj => one q j (by rw [(Finset.mem_filter.1 hj).2]; exact hq)]
    simp
  have b2 : (1 : ℝ) ≤ ∑ j ∈ S, F R (V.transpose j) (V.transpose p) (V.transpose p)
      (V.transpose j) := by
    set y := K.mulVec (V.transpose p) with hy
    have hyy : y ⬝ᵥ y = β p := by rw [norm2 _ _ (hE p), uV, mul_one]
    have hy2 : K.mulVec (K.mulVec y) = (-β p) • y := by rw [hy, hE p, mulVec_smul]
    have hJ : (Jac R (V.transpose p)).mulVec y = y := h _ (uV p)
    have z : ∑ j ∈ S, (V.transpose j ⬝ᵥ y) * (V.transpose j ⬝ᵥ y) = β p := by
      rw [← hyy, ← parseval y]
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
      have hj' : β j ≠ β p := fun e => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)
      rw [orth _ _ _ _ hj' (hE j) hy2, zero_mul]
    have w : ∀ j ∈ S, (V.transpose j ⬝ᵥ y) * (V.transpose j ⬝ᵥ y) ≤
        β p * F R (V.transpose j) (V.transpose p) (V.transpose p) (V.transpose j) := by
      intro j _
      have a : V.transpose j ⬝ᵥ y = (Jac R (V.transpose p)).mulVec (V.transpose j) ⬝ᵥ y := by
        conv_lhs => rw [← hJ, dotProduct_mulVec, ← mulVec_transpose, (hP _ (uV p)).1]
      rw [a, sec, ← hyy]
      have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        ((Jac R (V.transpose p)).mulVec (V.transpose j)) y
      simp only [dotProduct]
      simp only [pow_two] at cs
      linarith
    have := Finset.sum_le_sum w
    rw [z, ← Finset.mul_sum] at this
    by_contra hc
    push Not at hc
    nlinarith
  have b3 : ((Sᶜ).card : ℝ) + 1 ≤ 8 := by
    refine le_trans ?_ (trs p)
    rw [← Finset.sum_compl_add_sum S]
    refine add_le_add ?_ b2
    rw [Finset.sum_congr rfl fun j hj => one p j (fun e => (Finset.mem_compl.1 hj)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, e.symm⟩))]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have b4 : S.card + (Sᶜ).card = 16 := by rw [Finset.card_add_card_compl]; rfl
  have b1' : S.card ≤ 8 := by exact_mod_cast b1
  have b3' : (Sᶜ).card + 1 ≤ 8 := by exact_mod_cast b3
  omega

end scalar

lemma jac_symm {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (u : Fin 16 → ℝ) :
    (Jac R u).transpose = Jac R u := by
  ext l i
  change ∑ j, ∑ k, u j * u k * R l j k i = ∑ j, ∑ k, u j * u k * R i j k l
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [pair_symm r1 r2 r3 l k j i, r1 j i l k, r2 i j l k]
  ring

lemma jac_self {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (r1 : ∀ i j k l, R i j k l = -R j i k l) (u : Fin 16 → ℝ) : (Jac R u).mulVec u = 0 := by
  ext l
  simp only [mulVec, dotProduct, of_apply, Pi.zero_apply, Finset.sum_mul]
  have e : ∑ i, ∑ j, ∑ k, u j * u k * R i j k l * u i =
      -∑ i, ∑ j, ∑ k, u j * u k * R i j k l * u i := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [r1 j i k l]
    ring
  linarith

/-- Scale a matrix with negative scalar square to a complex structure. -/
lemma unitize {K : Matrix (Fin 16) (Fin 16) ℝ} {c : ℝ} (hc : 0 < c)
    (h : K * K = -(c • (1 : Matrix (Fin 16) (Fin 16) ℝ))) :
    ((Real.sqrt c)⁻¹ • K) * ((Real.sqrt c)⁻¹ • K) = -1 := by
  have r0 : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have r2 : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
  rw [Matrix.smul_mul, Matrix.mul_smul, h, smul_neg, smul_neg, smul_smul, smul_smul]
  have : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c = 1 := by
    nth_rewrite 3 [← r2]; field_simp
  rw [this, one_smul]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3 Matrix in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  rintro R r1 r2 r3 hP ⟨K, L, hK, hL, hi, h⟩
  let E : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ := fun i j k l =>
    ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0)) - R i j k l
  have e1 : ∀ i j k l, E i j k l = -E j i k l := fun i j k l => by
    simp only [E]; rw [r1 i j k l]; ring
  have e2 : ∀ i j k l, E i j k l = -E i j l k := fun i j k l => by
    simp only [E]; rw [r2 i j k l]; ring
  have e3 : ∀ i j k l, E i j k l + E j k i l + E k i j l = 0 := fun i j k l => by
    simp only [E, eq_comm (a := k) (b := i), eq_comm (a := j) (b := i), eq_comm (a := k) (b := j)]
    linarith [r3 i j k l]
  have eJ : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → Jac E u = 1 - vecMulVec u u - Jac R u := by
    intro u hu
    ext l i
    have t : ∑ j, ∑ k, u j * u k * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) =
        (if l = i then 1 else 0) - u l * u i := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · by_cases hil : i = l
        · subst hil; simpa using hu
        · simp [hil, Ne.symm hil]
      · simp
    have d : ∑ j, ∑ k, u j * u k * E i j k l =
        ∑ j, ∑ k, u j * u k * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) - ∑ j, ∑ k, u j * u k * R i j k l := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by simp only [E]; ring
    rw [Matrix.sub_apply, Matrix.sub_apply, one_apply, vecMulVec_apply]
    change ∑ j, ∑ k, u j * u k * E i j k l = _ - ∑ j, ∑ k, u j * u k * R i j k l
    rw [d, t]
  have hE : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Jac E u).transpose = Jac E u ∧ Jac E u * Jac E u = Jac E u ∧ (Jac E u).trace ≤ 8 := by
    intro u hu
    have hs := jac_symm r1 r2 r3 u
    have ju := jac_self r1 u
    have uj : vecMul u (Jac R u) = 0 := by rw [← mulVec_transpose, hs, ju]
    refine ⟨jac_symm e1 e2 e3 u, ?_, ?_⟩
    · rw [eJ u hu]
      have a1 : Jac R u * vecMulVec u u = 0 := by rw [mul_vecMulVec, ju, zero_vecMulVec]
      have a2 : vecMulVec u u * Jac R u = 0 := by rw [vecMulVec_mul, uj, vecMulVec_zero]
      have a3 : vecMulVec u u * vecMulVec u u = vecMulVec u u := by
        rw [vecMulVec_mul_vecMulVec, show u ⬝ᵥ u = 1 from hu, one_smul]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, a1, a2, a3,
        (hP u hu).1]
      abel
    · rw [eJ u hu, trace_sub, trace_sub, trace_vecMulVec, show u ⬝ᵥ u = 1 from hu, trace_one,
        (hP u hu).2]
      norm_num
  have sq : ∀ M : Matrix (Fin 16) (Fin 16) ℝ, M.transpose = -M → M ≠ 0 →
      (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (Jac R u).mulVec (M.mulVec u) = 0) →
      ∃ c : ℝ, 0 < c ∧ M * M = -(c • (1 : Matrix (Fin 16) (Fin 16) ℝ)) := by
    intro M hM hM0 hz
    refine scalar e1 e2 e3 hE hM hM0 fun u hu => ?_
    have hd : u ⬝ᵥ M.mulVec u = 0 := by
      have := skew_dot hM u u
      rw [dotProduct_comm] at this
      linarith
    rw [eJ u hu, sub_mulVec, sub_mulVec, one_mulVec, hz u hu, vecMulVec_mulVec, hd]
    simp
  have k0 : K ≠ 0 := fun e => one_ne_zero (hi 1 0 (by simp [e])).1
  obtain ⟨p, hp, kk⟩ := sq K hK k0 fun u hu => (h u hu).1
  have l0 : L ≠ 0 := fun e => one_ne_zero (hi 0 1 (by simp [e])).2
  obtain ⟨q, hq, ll⟩ := sq L hL l0 fun u hu => (h u hu).2
  have kl0 : K + L ≠ 0 := fun e => one_ne_zero (hi 1 1 (by simpa using e)).1
  obtain ⟨r, hr, kl⟩ := sq (K + L) (by rw [transpose_add, hK, hL]; abel) kl0 fun u hu => by
    rw [add_mulVec, mulVec_add, (h u hu).1, (h u hu).2, add_zero]
  have hm : K * L + L * K = -((r - p - q) • (1 : Matrix (Fin 16) (Fin 16) ℝ)) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, kk, ll] at kl
    linear_combination (norm := module) kl
  set t : ℝ := (r - p - q) / (2 * p) with ht
  have htp : 2 * p * t = r - p - q := by rw [ht]; field_simp
  let N := L - t • K
  have hN : N.transpose = -N := by
    simp only [N]; rw [transpose_sub, transpose_smul, hK, hL, smul_neg]; abel
  have n0 : N ≠ 0 := fun e => one_ne_zero (hi (-t) 1 (by
    rw [← e]; simp only [N]; module)).2
  have hNu : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (Jac R u).mulVec (N.mulVec u) = 0 := by
    intro u hu
    simp only [N]
    rw [sub_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, (h u hu).1, (h u hu).2, smul_zero, sub_zero]
  obtain ⟨s, hs, nn⟩ := sq N hN n0 hNu
  have hKN : K * N = -(N * K) := by
    have : K * N + N * K = 0 := by
      simp only [N]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, kk]
      rw [← htp] at hm
      linear_combination (norm := module) hm
    exact eq_neg_of_add_eq_zero_left this
  refine ⟨(Real.sqrt p)⁻¹ • K, (Real.sqrt s)⁻¹ • N, by rw [transpose_smul, hK, smul_neg],
    unitize hp kk, by rw [transpose_smul, hN, smul_neg], unitize hs nn, ?_, fun u hu => ⟨?_, ?_⟩⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hKN, smul_neg, smul_neg,
      smul_comm]
  · rw [smul_mulVec, mulVec_smul, (h u hu).1, smul_zero]
  · rw [smul_mulVec, mulVec_smul, hNu u hu, smul_zero]
