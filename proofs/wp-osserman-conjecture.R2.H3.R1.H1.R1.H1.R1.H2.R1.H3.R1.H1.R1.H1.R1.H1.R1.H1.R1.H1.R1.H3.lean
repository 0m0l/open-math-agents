import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-
A clique of five vectors extends to a clique of six vectors.

On the complement V of dimension eleven, each J(w), w in the span W of the clique, is a projection P(w) of
rank three. For orthonormal w, x in W the polar operators give a skew matrix whose kernel is the
intersection of the images of P(w) and P(x). Eleven is odd, so the images share a unit vector v.
* On the complement of v the pair is a family of rank two in dimension ten. The compression of P(x) to
  the image of P(w) is v v^t + l (1 - v v^t) with l at most 1. So f(x; a) = (1 - l) (v . a)^2 is a
  binary quadratic form in x on each plane of W orthogonal to w, for each a in the image of P(w).
* If f(x; a) is positive on such a plane, then two quadratic forms whose product is a square are
  proportional, so v does not depend on x. Three orthonormal vectors with a common image vector force
  all images to be equal. Two equal images also force all images to be equal.
* Otherwise each plane has a zero of f(x; a). W has four directions orthogonal to w. This gives two
  orthonormal zeros for both a1 and a2, where a1, a2, a3 is an orthonormal basis of the image of P(w).
  There v is a3, so a3 is a common vector of three images, and again all images are equal.
* So all P(w) have the same image, and a unit vector of this image extends the clique.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

open Matrix

section dimension
open Module
open scoped Quaternion

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A quaternionic space has real dimension divisible by four. -/
lemma four (I K : Module.End ℝ V) (h1 : I * I = -1) (h2 : K * K = -1) (h3 : I * K = -(K * I)) :
    4 ∣ finrank ℝ V := by
  let q : QuaternionAlgebra.Basis (Module.End ℝ V) (-1 : ℝ) 0 (-1) :=
    { i := I, j := K, k := I * K,
      i_mul_i := by rw [h1]; simp
      j_mul_j := by rw [h2]; simp
      i_mul_j := rfl
      j_mul_i := by rw [h3]; simp }
  let φ : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ V := q.liftHom
  letI : Module ℍ[ℝ] V := Module.compHom V φ.toRingHom
  have hs : ∀ (a : ℍ[ℝ]) (v : V), a • v = φ a v := fun _ _ => rfl
  haveI : IsScalarTower ℝ ℍ[ℝ] V := ⟨fun r a v => by rw [hs, hs, map_smul]; rfl⟩
  have := Module.finrank_mul_finrank ℝ ℍ[ℝ] V
  rw [Quaternion.finrank_eq_four] at this
  exact ⟨_, this.symm⟩

end dimension

lemma rank_proj {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (h1 : W.transpose = W) (h2 : W * W = W) :
    (W.rank : ℝ) = W.trace := by
  have h : W.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, h1]
  have he : ∀ i, h.eigenvalues i = 0 ∨ h.eigenvalues i = 1 := by
    intro i
    have a1 := h.mulVec_eigenvectorBasis i
    have a2 : W.mulVec (W.mulVec (h.eigenvectorBasis i).ofLp) =
        W.mulVec (h.eigenvectorBasis i).ofLp := by rw [Matrix.mulVec_mulVec, h2]
    rw [a1, Matrix.mulVec_smul, a1, smul_smul] at a2
    have a3 : (h.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have := h.eigenvectorBasis.orthonormal.ne_zero i
      exact this (by ext j; exact congrFun h0 j)
    have a4 := smul_left_injective ℝ a3 a2
    have a5 : h.eigenvalues i * (h.eigenvalues i - 1) = 0 := by linear_combination a4
    rcases mul_eq_zero.1 a5 with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (sub_eq_zero.1 h5)
  rw [h.rank_eq_card_non_zero_eigs, h.trace_eq_sum_eigenvalues, Fintype.card_subtype,
    Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases he i with h5 | h5 <;> simp [h5]

section alg
variable {n : ℕ}

lemma vm (a b v : (Fin n → ℝ)) : vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i; simp only [vecMulVec, mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma vv (a b c d : (Fin n → ℝ)) : vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext i j; simp only [vecMulVec, mul_apply, dotProduct, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma sd {M : (Matrix (Fin n) (Fin n) ℝ)} (h : Mᵀ = M) (a b : (Fin n → ℝ)) : (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (M *ᵥ b) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h]

lemma rank_one {P : (Matrix (Fin n) (Fin n) ℝ)} (h1 : Pᵀ = P) (h2 : P * P = P) (h3 : P.trace = 1) :
    ∃ p : Fin n → ℝ, p ⬝ᵥ p = 1 ∧ P = vecMulVec p p := by
  obtain ⟨i, hi⟩ : ∃ i, P i i ≠ 0 := by
    by_contra hn
    push Not at hn
    rw [Matrix.trace] at h3
    simp [hn] at h3
  have col : P i i = ∑ l, P l i * P l i := by
    have := congrFun (congrFun h2 i) i
    rw [mul_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => by rw [← congrFun (congrFun h1 i) l]; rfl
  have pos : 0 < P i i := lt_of_le_of_ne (by rw [col]; exact Finset.sum_nonneg fun l _ => mul_self_nonneg _) (Ne.symm hi)
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (P i i) := ⟨_, rfl⟩
  have r0 : 0 < r := hr ▸ Real.sqrt_pos.2 pos
  have rr : r * r = P i i := hr ▸ Real.mul_self_sqrt pos.le
  obtain ⟨p, hp⟩ : ∃ p : Fin n → ℝ, p = r⁻¹ • (fun l => P l i) := ⟨_, rfl⟩
  have pp : p ⬝ᵥ p = 1 := by
    have : (fun l => P l i) ⬝ᵥ (fun l => P l i) = r * r := by rw [rr, col]; rfl
    rw [hp, smul_dotProduct, dotProduct_smul, this, smul_eq_mul, smul_eq_mul]; field_simp
  have Pp : P *ᵥ p = p := by
    rw [hp, mulVec_smul]
    congr 1
    ext l
    exact congrFun (congrFun h2 l) i
  refine ⟨p, pp, ?_⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P - vecMulVec p p := ⟨_, rfl⟩
  have a1 : P * vecMulVec p p = vecMulVec p p := by
    rw [Matrix.mul_vecMulVec, Pp]
  have a2 : vecMulVec p p * P = vecMulVec p p := by
    rw [Matrix.vecMulVec_mul, ← mulVec_transpose, h1, Pp]
  have qt : Qᵀ = Q := by rw [hQ, transpose_sub, h1, transpose_vecMulVec]
  have qq : Q * Q = Q := by
    rw [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h2, a1, a2, vv, pp, one_smul]; abel
  have q0 : Q.trace = 0 := by
    rw [hQ, trace_sub, h3, trace_vecMulVec, pp, sub_self]
  have : Q = 0 := by
    have e : (Qᵀ * Q).trace = 0 := by rw [qt, qq, q0]
    have := (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := Q)).1 (by rw [conjTranspose_eq_transpose_of_trivial]; exact e)
    exact this
  rw [hQ] at this
  exact sub_eq_zero.1 this


lemma zero_of {A : (Matrix (Fin n) (Fin n) ℝ)} (h : Aᵀ * A = 0) : A = 0 := by
  have := (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := A)).1
    (by rw [conjTranspose_eq_transpose_of_trivial, h, trace_zero])
  exact this

lemma proj0 {A : (Matrix (Fin n) (Fin n) ℝ)} (h : Aᵀ = A) (h1 : A * A = A) (h2 : A.trace = 0) : A = 0 := by
  have := (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := A)).1
    (by rw [conjTranspose_eq_transpose_of_trivial, h, h1, h2])
  exact this

end alg

section alg10
abbrev M0 := Matrix (Fin 10) (Fin 10) ℝ
abbrev V0 := Fin 10 → ℝ

lemma quat {C D : M0} (h1 : C * C = -1) (h2 : D * D = -1) (h3 : C * D = -(D * C)) : False := by
  have t : ∀ A B : M0, Matrix.toLin' A * Matrix.toLin' B = Matrix.toLin' (A * B) := fun A B => (Matrix.toLin'_mul A B).symm
  have := four (V := V0) (Matrix.toLin' C) (Matrix.toLin' D)
    (by rw [t, h1, map_neg, Matrix.toLin'_one]; rfl) (by rw [t, h2, map_neg, Matrix.toLin'_one]; rfl)
    (by rw [t, t, h3, map_neg])
  rw [Module.finrank_fin_fun] at this
  omega

/-- Two orthogonal pairs give a quaternionic structure on R^10. -/
lemma triple_alg {P0 P1 P2 B1 B2 B12 T1 T2 : M0} (p0 : P0 * P0 = P0) (s0 : P0ᵀ = P0)
    (h01 : P0 * P1 = 0) (h10 : P1 * P0 = 0) (h02 : P0 * P2 = 0) (h20 : P2 * P0 = 0)
    (e1 : P0 * B1 + B1 * P0 = B1) (e2 : P0 * B2 + B2 * P0 = B2)
    (q1 : B1 * B1 + P0 * P1 + P1 * P0 = P0 + P1) (q2 : B2 * B2 + P0 * P2 + P2 * P0 = P0 + P2)
    (tri : B1 * B2 + B2 * B1 + P0 * B12 + B12 * P0 = B12) (z : B12 * P0 = 0) (z' : P0 * B12 = 0)
    (t1 : T1 + T1ᵀ = -B1) (t2 : T2 + T2ᵀ = -B2) (k1 : P0 * T1 = 0) (k2 : P0 * T2 = 0)
    (n1 : T1ᵀ * T1 = 1 - P1) (n2 : T2ᵀ * T2 = 1 - P2) (n12 : T1ᵀ * T2 + T2ᵀ * T1 = -B12) : False := by
  have j1 : T1ᵀ * P0 = 0 := by have := congrArg transpose k1; rwa [transpose_mul, s0, transpose_zero] at this
  have j2 : T2ᵀ * P0 = 0 := by have := congrArg transpose k2; rwa [transpose_mul, s0, transpose_zero] at this
  have u1 : T1ᵀ = -B1 - T1 := by rw [← t1]; abel
  have u2 : T2ᵀ = -B2 - T2 := by rw [← t2]; abel
  rw [h01, h10, add_zero, add_zero] at q1
  rw [h02, h20, add_zero, add_zero] at q2
  rw [z, z', add_zero, add_zero] at tri
  have r : ∀ X Y : M0, P0 * X + X * P0 = X → X * P0 * Y = X * Y - P0 * (X * Y) := by
    intro X Y h
    have : X * P0 = X - P0 * X := by rw [eq_sub_iff_add_eq, add_comm]; exact h
    rw [this, Matrix.sub_mul, Matrix.mul_assoc]
  have a1 : B1 * P0 * B1 = P1 := by rw [r _ _ e1, q1, Matrix.mul_add, p0, h01]; abel
  have a2 : B2 * P0 * B2 = P2 := by rw [r _ _ e2, q2, Matrix.mul_add, p0, h02]; abel
  have a3 : B1 * P0 * B2 + B2 * P0 * B1 = B12 := by
    rw [r _ _ e1, r _ _ e2]
    have : P0 * (B1 * B2) + P0 * (B2 * B1) = 0 := by rw [← Matrix.mul_add, tri, z']
    calc _ = (B1 * B2 + B2 * B1) - (P0 * (B1 * B2) + P0 * (B2 * B1)) := by abel
      _ = _ := by rw [this, tri, sub_zero]
  -- the completed operators
  have c1 : -(T1 + P0 * B1) = T1ᵀ + B1 * P0 := by rw [u1]; nth_rewrite 2 [← e1]; abel
  have c2 : -(T2 + P0 * B2) = T2ᵀ + B2 * P0 := by rw [u2]; nth_rewrite 2 [← e2]; abel
  have m : ∀ T T' B B' : M0, Tᵀ * P0 = 0 → P0 * T' = 0 →
      (Tᵀ + B * P0) * (T' + P0 * B') = Tᵀ * T' + B * P0 * B' := by
    intro T T' B B' h h'
    calc _ = Tᵀ * T' + (Tᵀ * P0) * B' + B * (P0 * T') + B * (P0 * P0) * B' := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = _ := by rw [h, h', p0, Matrix.zero_mul, Matrix.mul_zero, add_zero, add_zero]
  have f1 : -(T1 + P0 * B1) * (T1 + P0 * B1) = 1 := by rw [c1, m _ _ _ _ j1 k1, n1, a1]; abel
  have f2 : -(T2 + P0 * B2) * (T2 + P0 * B2) = 1 := by rw [c2, m _ _ _ _ j2 k2, n2, a2]; abel
  have f3 : -(T1 + P0 * B1) * (T2 + P0 * B2) + -(T2 + P0 * B2) * (T1 + P0 * B1) = 0 := by
    rw [c1, c2, m _ _ _ _ j1 k2, m _ _ _ _ j2 k1]
    calc _ = (T1ᵀ * T2 + T2ᵀ * T1) + (B1 * P0 * B2 + B2 * P0 * B1) := by abel
      _ = _ := by rw [n12, a3]; abel
  rw [Matrix.neg_mul] at f1 f2 f3
  rw [Matrix.neg_mul] at f3
  refine quat (C := T1 + P0 * B1) (D := T2 + P0 * B2) (neg_eq_iff_eq_neg.1 f1) (neg_eq_iff_eq_neg.1 f2) ?_
  have := eq_neg_of_add_eq_zero_left f3
  rw [neg_neg] at this
  rw [← this, neg_neg]

lemma det_refl {v : V0} (h : v ⬝ᵥ v = 1) : (1 - (2 : ℝ) • vecMulVec v v : M0).det = -1 := by
  have : (1 - (2 : ℝ) • vecMulVec v v : M0) = 1 + replicateCol Unit ((-2 : ℝ) • v) * replicateRow Unit v := by
    ext i j
    simp [vecMulVec, Matrix.mul_apply, Matrix.sub_apply]
    ring
  rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, h]
  norm_num

/-- Parity: two commuting images of dimension two are equal or orthogonal. -/
lemma parity {P C B T : M0} (sP : Pᵀ = P) (sC : Cᵀ = C) (p : P * P = P) (c : C * C = C) (tP : P.trace = 2)
    (tC : C.trace = 2) (cm : P * C = C * P) (q : B * B + P * C + C * P = P + C) (t : T + Tᵀ = -B)
    (n : Tᵀ * T = 1 - C) (n' : T * Tᵀ = 1 - P) : P = C ∨ P * C = 0 := by
  obtain ⟨D, hD⟩ : ∃ D, D = P * C := ⟨_, rfl⟩
  have sD : Dᵀ = D := by rw [hD, transpose_mul, sP, sC, cm]
  have PD : P * D = D := by rw [hD, ← Matrix.mul_assoc, p]
  have DP : D * P = D := by rw [hD, Matrix.mul_assoc, ← cm, ← Matrix.mul_assoc, p]
  have DC : D * C = D := by rw [hD, Matrix.mul_assoc, c]
  have CD : C * D = D := by rw [hD, cm, ← Matrix.mul_assoc, c]
  have DD : D * D = D := by nth_rewrite 1 [hD]; rw [Matrix.mul_assoc, CD, PD]
  have g : ∀ E : M0, Eᵀ = E → E * E = E → D * E = D → E * D = D → E.trace = 2 →
      (E - D)ᵀ = E - D ∧ (E - D) * (E - D) = E - D ∧ (E - D).trace = 2 - D.trace := by
    intro E a b d e f
    refine ⟨by rw [transpose_sub, a, sD], ?_, by rw [trace_sub, f]⟩
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, b, d, e, DD]; abel
  obtain ⟨g1, g2, g3⟩ := g P sP p DP PD tP
  obtain ⟨g4, g5, g6⟩ := g C sC c DC CD tC
  have r1 := rank_proj sD DD
  have r2 := rank_proj g1 g2
  rw [g3, ← r1] at r2
  have r3 : D.rank ≤ 2 := by
    have : (0 : ℝ) ≤ ((P - D).rank : ℝ) := Nat.cast_nonneg _
    rw [r2] at this
    have : (D.rank : ℝ) ≤ (2 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  rw [← hD]
  obtain h0 | h0 | h0 : D.rank = 0 ∨ D.rank = 1 ∨ D.rank = 2 := by omega
  · right; exact proj0 sD DD (by rw [← r1, h0]; simp)
  · exfalso
    obtain ⟨v, vv1, hv⟩ := rank_one sD DD (by rw [← r1, h0]; simp)
    obtain ⟨X, hX⟩ : ∃ X, X = T - Tᵀ := ⟨_, rfl⟩
    have Xt : Xᵀ = -X := by rw [hX, transpose_sub, transpose_transpose]; abel
    have XX : X * X = (3 : ℝ) • P + (3 : ℝ) • C - (2 : ℝ) • D - (4 : ℝ) • 1 := by
      have a : (T + Tᵀ) * (T + Tᵀ) = B * B := by rw [t]; simp
      have b : B * B = P + C - (2 : ℝ) • D := by
        rw [← cm, ← hD] at q
        linear_combination (norm := module) q
      rw [b] at a
      simp only [Matrix.add_mul, Matrix.mul_add] at a
      rw [hX]
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      linear_combination (norm := module) a - (2 : ℝ) • n - (2 : ℝ) • n'
    have Dv : D *ᵥ v = v := by rw [hv, vm, vv1, one_smul]
    have Pv : P *ᵥ v = v := by rw [← Dv, mulVec_mulVec, PD]
    have Cv : C *ᵥ v = v := by rw [← Dv, mulVec_mulVec, CD]
    have Xv : X *ᵥ v = 0 := by
      have : X *ᵥ (X *ᵥ v) = 0 := by
        rw [mulVec_mulVec, XX]
        simp only [sub_mulVec, add_mulVec, smul_mulVec, Pv, Cv, Dv, one_mulVec]
        module
      have e : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, Xt, neg_mulVec, this]; simp
      exact dotProduct_self_eq_zero.1 e
    have XD : X * D = 0 := by
      rw [hv, Matrix.mul_vecMulVec, Xv]; ext a b; simp [vecMulVec]
    have DX : D * X = 0 := by
      have := congrArg transpose XD
      rw [transpose_mul, sD, Xt, transpose_zero, Matrix.mul_neg, neg_eq_zero] at this
      exact this
    have d1 : X + D = (X - D) * (1 - (2 : ℝ) • vecMulVec v v) := by
      rw [← hv, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, XD, DD]; module
    have d2 : (X + D).det = -(X - D).det := by rw [d1, det_mul, det_refl vv1]; ring
    have d3 : (X + D).det = (X - D).det := by
      rw [← det_transpose, transpose_add, Xt, sD]
      have : -X + D = -(X - D) := by abel
      rw [this, det_neg, Fintype.card_fin]; norm_num
    have d4 : (X + D).det = 0 := by linarith
    have d5 : (X + D)ᵀ * ((X + D) * (1 - (3 / 4 : ℝ) • ((1 - P) * (1 - C)))) = 1 := by
      have : (X + D)ᵀ * (X + D) = (4 : ℝ) • 1 - (3 : ℝ) • P - (3 : ℝ) • C + (3 : ℝ) • D := by
        rw [transpose_add, Xt, sD, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.neg_mul, Matrix.neg_mul, XD, DX, DD, XX]
        module
      rw [← Matrix.mul_assoc, this]
      have w : (1 - P) * (1 - C) = 1 - P - C + D := by
        rw [hD]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
      rw [w]
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, p, c, PD, DP, CD, DC, DD, ← cm, ← hD]
      module
    have d6 := congrArg det d5
    rw [det_mul, det_mul, d4, det_one] at d6
    simp at d6
  · left
    have a := proj0 g1 g2 (by rw [g3, ← r1, h0]; norm_num)
    have b := proj0 g4 g5 (by rw [g6, ← r1, h0]; norm_num)
    rw [sub_eq_zero.1 a, sub_eq_zero.1 b]

/-- The compressed product vanishes only for commuting projections. -/
lemma comm_ofK {P C B : M0} (sP : Pᵀ = P) (sC : Cᵀ = C) (sB : Bᵀ = B) (p : P * P = P) (c : C * C = C)
    (e : P * B + B * P = B) (q : B * B + P * C + C * P = P + C) (K : P * C * B * P = 0) : P * C = C * P := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P * C * P := ⟨_, rfl⟩
  have sQ : Qᵀ = Q := by rw [hQ, transpose_mul, transpose_mul, sP, sC, Matrix.mul_assoc]
  have PQ : P * Q = Q := by rw [hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p]
  have BPB : B * P * B = C - P * C - C * P + P * C * P := by
    have a : B * P = B - P * B := by rw [eq_sub_iff_add_eq, add_comm]; exact e
    have b : B * B = P + C - P * C - C * P := by rw [← q]; abel
    rw [a, Matrix.sub_mul, Matrix.mul_assoc, b]
    simp only [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, p]; abel
  have k : Q - Q * Q - Q * Q + Q * Q * Q = 0 := by
    have a : (P * C * B * P) * (B * C * P) = Q - Q * Q - Q * Q + Q * Q * Q := by
      calc _ = P * C * (B * P * B) * C * P := by simp only [Matrix.mul_assoc]
        _ = P * (C * C) * C * P - P * C * P * (C * C) * P - P * (C * C) * P * C * P + P * C * P * C * P * C * P := by
            rw [BPB]; simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, ← Matrix.mul_assoc]
        _ = P * C * P - P * C * (P * P) * C * P - P * C * (P * P) * C * P + P * C * (P * P) * C * (P * P) * C * P := by
            rw [c, Matrix.mul_assoc P C C, c, p]
        _ = _ := by rw [hQ]; simp only [Matrix.mul_assoc]
    rw [K, Matrix.zero_mul] at a
    exact a.symm
  have k2 : Q - Q * Q = 0 := by
    apply zero_of
    rw [transpose_sub, transpose_mul, sQ]
    calc _ = Q * (Q - Q * Q - Q * Q + Q * Q * Q) := by
          simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = 0 := by rw [k, Matrix.mul_zero]
  have y : C * P - Q = 0 := by
    apply zero_of
    rw [transpose_sub, transpose_mul, sQ, sP, sC]
    have QC : Q * (C * P) = Q * Q := by
      nth_rewrite 3 [hQ]
      have : Q * P = Q := by rw [hQ, Matrix.mul_assoc, p]
      calc _ = Q * P * (C * P) := by rw [this]
        _ = _ := by simp only [Matrix.mul_assoc]
    have CQ : P * C * Q = Q * Q := by
      nth_rewrite 2 [hQ]
      rw [Matrix.mul_assoc (P * C) P Q, PQ]
    have CC : P * C * (C * P) = Q := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc C C P, c, hQ, Matrix.mul_assoc]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, QC, CQ, CC, sub_self, sub_zero, k2]
  have y1 : C * P = Q := sub_eq_zero.1 y
  have y2 := congrArg transpose y1
  rw [transpose_mul, sP, sC, sQ] at y2
  rw [y1, y2]
end alg10

section fam

variable {m n : ℕ}

/-- The operators of a clique on the complement, for all vectors of its span. -/
structure Fam (ν : ℝ) (P : (Fin m → ℝ) → (Matrix (Fin n) (Fin n) ℝ)) (T B : (Fin m → ℝ) → (Fin m → ℝ) → (Matrix (Fin n) (Fin n) ℝ)) : Prop where
  ps : ∀ w, (P w)ᵀ = P w
  pp : ∀ w, P w * P w = (w ⬝ᵥ w) • P w
  pt : ∀ w, (P w).trace = ν * (w ⬝ᵥ w)
  bs : ∀ w x, (B w x)ᵀ = B w x
  pe : ∀ (a b : ℝ) w x, P (a • w + b • x) = (a * a) • P w + (a * b) • B w x + (b * b) • P x
  tl : ∀ w (a b : ℝ) x y, T w (a • x + b • y) = a • T w x + b • T w y
  bl : ∀ w (a b : ℝ) x y, B w (a • x + b • y) = a • B w x + b • B w y
  ts : ∀ w x, T w x + (T w x)ᵀ = -B w x
  tt : ∀ w x, (T w x)ᵀ = T x w
  tk : ∀ w x, w ⬝ᵥ w = 1 → w ⬝ᵥ x = 0 → P w * T w x = 0
  tn : ∀ w x, w ⬝ᵥ w = 1 → w ⬝ᵥ x = 0 → (T w x)ᵀ * T w x = (x ⬝ᵥ x) • (1 : (Matrix (Fin n) (Fin n) ℝ)) - P x

variable {ν : ℝ} {P : (Fin m → ℝ) → (Matrix (Fin n) (Fin n) ℝ)} {T B : (Fin m → ℝ) → (Fin m → ℝ) → (Matrix (Fin n) (Fin n) ℝ)}

lemma dcomb (a b c d : ℝ) (w x y z : (Fin m → ℝ)) : (a • w + b • x) ⬝ᵥ (c • y + d • z) =
    a * c * (w ⬝ᵥ y) + a * d * (w ⬝ᵥ z) + b * c * (x ⬝ᵥ y) + b * d * (x ⬝ᵥ z) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

lemma dcomb1 (c d : ℝ) (w y z : (Fin m → ℝ)) : w ⬝ᵥ (c • y + d • z) = c * (w ⬝ᵥ y) + d * (w ⬝ᵥ z) := by
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]

lemma sqx (A C D : (Matrix (Fin n) (Fin n) ℝ)) (t : ℝ) : (A + t • C + (t * t) • D) * (A + t • C + (t * t) • D) =
      A * A + t • (A * C + C * A) + (t * t) • (C * C + A * D + D * A) + (t * t * t) • (D * C + C * D) +
        (t * t * t * t) • (D * D) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  module

lemma Fam.pol (h : Fam ν P T B) {w x : (Fin m → ℝ)} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (wx : w ⬝ᵥ x = 0) :
    P w * B w x + B w x * P w = B w x ∧ B w x * B w x + P w * P x + P x * P w = P w + P x := by
  have xw : x ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact wx
  have E : ∀ t : ℝ, (P w + t • B w x + (t * t) • P x) * (P w + t • B w x + (t * t) • P x) =
      (1 + t * t) • (P w + t • B w x + (t * t) • P x) := by
    intro t
    have a := h.pp ((1 : ℝ) • w + t • x)
    rw [h.pe, dcomb, ww, xx, wx, xw] at a
    simp only [one_mul, one_smul, mul_one, mul_zero, add_zero] at a
    exact a
  have ha := h.pp w
  have hb := h.pp x
  rw [ww, one_smul] at ha
  rw [xx, one_smul] at hb
  have e1 := E 1
  have e2 := E (-1)
  have e3 := E 2
  have e4 := E (-2)
  rw [sqx, ha, hb] at e1 e2 e3 e4
  constructor
  · linear_combination (norm := module) (2/3 : ℝ) • e1 - (2/3 : ℝ) • e2 - (1/12 : ℝ) • e3 + (1/12 : ℝ) • e4
  · linear_combination (norm := module) (1/2 : ℝ) • e1 + (1/2 : ℝ) • e2

lemma Fam.unit (h : Fam ν P T B) {w : (Fin m → ℝ)} (ww : w ⬝ᵥ w = 1) : P w * P w = P w ∧ (P w).trace = ν := by
  constructor
  · rw [h.pp, ww, one_smul]
  · rw [h.pt, ww, mul_one]

lemma Fam.symm0 (h : Fam ν P T B) {w x : (Fin m → ℝ)} (e : P w * P x = 0) : P x * P w = 0 := by
  have := congrArg transpose e
  rwa [transpose_mul, h.ps, h.ps, transpose_zero] at this

lemma expand3 (A X Y M N C : (Matrix (Fin n) (Fin n) ℝ)) :
    (A + X + Y + (M + C + N)) * (A + X + Y + (M + C + N)) - (A + X - Y + (M - C + N)) * (A + X - Y + (M - C + N))
      - (A - X + Y + (M - C + N)) * (A - X + Y + (M - C + N)) + (A - X - Y + (M + C + N)) * (A - X - Y + (M + C + N)) =
    (4 : ℝ) • (X * Y + Y * X + A * C + C * A + (M * C + C * M) + (N * C + C * N)) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
  module

lemma Fam.tri (h : Fam ν P T B) {w x y : (Fin m → ℝ)} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (yy : y ⬝ᵥ y = 1)
    (wx : w ⬝ᵥ x = 0) (wy : w ⬝ᵥ y = 0) (xy : x ⬝ᵥ y = 0) :
    B w x * B w y + B w y * B w x + P w * B x y + B x y * P w = B x y := by
  have E : ∀ a b : ℝ, a * a = 1 → b * b = 1 →
      (P w + (a • B w x + b • B w y) + (P x + (a * b) • B x y + P y)) *
      (P w + (a • B w x + b • B w y) + (P x + (a * b) • B x y + P y)) =
      (3 : ℝ) • (P w + (a • B w x + b • B w y) + (P x + (a * b) • B x y + P y)) := by
    intro a b ha hb
    have e := h.pp ((1 : ℝ) • w + (1 : ℝ) • (a • x + b • y))
    have nn : ((1 : ℝ) • w + (1 : ℝ) • (a • x + b • y)) ⬝ᵥ ((1 : ℝ) • w + (1 : ℝ) • (a • x + b • y)) = 3 := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, ww, xx, yy, wx, wy, xy,
        dotProduct_comm x w, dotProduct_comm y w, dotProduct_comm y x]
      linear_combination ha + hb
    rw [nn, h.pe, h.pe, h.bl, ha, hb] at e
    simp only [one_mul, one_smul, mul_one] at e
    exact e
  have e1 := E 1 1 (by norm_num) (by norm_num)
  have e2 := E 1 (-1) (by norm_num) (by norm_num)
  have e3 := E (-1) 1 (by norm_num) (by norm_num)
  have e4 := E (-1) (-1) (by norm_num) (by norm_num)
  have f := expand3 (P w) (B w x) (B w y) (P x) (P y) (B x y)
  have n1 : P w + ((1:ℝ) • B w x + (1:ℝ) • B w y) + (P x + ((1:ℝ) * 1) • B x y + P y) = P w + B w x + B w y + (P x + B x y + P y) := by module
  have n2 : P w + ((1:ℝ) • B w x + (-1:ℝ) • B w y) + (P x + ((1:ℝ) * (-1)) • B x y + P y) = P w + B w x - B w y + (P x - B x y + P y) := by module
  have n3 : P w + ((-1:ℝ) • B w x + (1:ℝ) • B w y) + (P x + ((-1:ℝ) * 1) • B x y + P y) = P w - B w x + B w y + (P x - B x y + P y) := by module
  have n4 : P w + ((-1:ℝ) • B w x + (-1:ℝ) • B w y) + (P x + ((-1:ℝ) * (-1)) • B x y + P y) = P w - B w x - B w y + (P x + B x y + P y) := by module
  rw [n1] at e1; rw [n2] at e2; rw [n3] at e3; rw [n4] at e4
  rw [e1, e2, e3, e4] at f
  have p1 := (h.pol xx yy xy).1
  have bc : B y x = B x y := by
    have a := h.pe 1 1 x y
    have b := h.pe 1 1 y x
    have : (1:ℝ) • x + (1:ℝ) • y = (1:ℝ) • y + (1:ℝ) • x := add_comm _ _
    rw [this, b] at a
    linear_combination (norm := module) a
  have p2 := (h.pol yy xx (by rw [dotProduct_comm]; exact xy)).1
  rw [bc] at p2
  linear_combination (norm := module) (-1/4 : ℝ) • f - p1 - p2

end fam

section fam10
variable {m : ℕ} {P : (Fin m → ℝ) → M0} {T B : (Fin m → ℝ) → (Fin m → ℝ) → M0}

/-- No vector has two orthogonal partners. -/
lemma Fam.triple (h : Fam 2 P T B) {w x y : (Fin m → ℝ)} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (yy : y ⬝ᵥ y = 1)
    (wx : w ⬝ᵥ x = 0) (wy : w ⬝ᵥ y = 0) (xy : x ⬝ᵥ y = 0) (h1 : P w * P x = 0) (h2 : P w * P y = 0) : False := by
  obtain ⟨p0, -⟩ := h.unit ww
  have h1' := h.symm0 h1
  have h2' := h.symm0 h2
  obtain ⟨e1, q1⟩ := h.pol ww xx wx
  obtain ⟨e2, q2⟩ := h.pol ww yy wy
  obtain ⟨e3, -⟩ := h.pol xx yy xy
  have z0 : P w * B x y * P w = 0 := by
    rw [← e3, Matrix.mul_add, ← Matrix.mul_assoc, h1, Matrix.zero_mul, zero_add, Matrix.mul_assoc, Matrix.mul_assoc, h1',
      Matrix.mul_zero, Matrix.mul_zero]
  have pN := h.pp ((1 : ℝ) • x + (1 : ℝ) • y)
  have nn : ((1 : ℝ) • x + (1 : ℝ) • y) ⬝ᵥ ((1 : ℝ) • x + (1 : ℝ) • y) = 2 := by
    rw [dcomb, xx, yy, xy, dotProduct_comm y x, xy]; norm_num
  have N : P ((1 : ℝ) • x + (1 : ℝ) • y) = P x + B x y + P y := by rw [h.pe]; module
  have sN := h.ps ((1 : ℝ) • x + (1 : ℝ) • y)
  rw [nn] at pN
  rw [N] at pN sN
  have z1 : (P x + B x y + P y) * P w = 0 := by
    apply zero_of
    rw [transpose_mul, h.ps, sN]
    calc _ = P w * ((P x + B x y + P y) * (P x + B x y + P y)) * P w := by simp only [Matrix.mul_assoc]
      _ = (2 : ℝ) • (P w * P x * P w + P w * B x y * P w + P w * P y * P w) := by
          rw [pN]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      _ = 0 := by rw [h1, h2, z0]; simp
  have z : B x y * P w = 0 := by
    rw [Matrix.add_mul, Matrix.add_mul, h1', h2', zero_add, add_zero] at z1; exact z1
  have z' : P w * B x y = 0 := by
    have := congrArg transpose z
    rwa [transpose_mul, h.ps, h.bs, transpose_zero] at this
  have n1 := h.tn w x ww wx
  have n2 := h.tn w y ww wy
  have n3 := h.tn w ((1 : ℝ) • x + (1 : ℝ) • y) ww (by rw [dcomb1, wx, wy]; ring)
  rw [xx, one_smul] at n1
  rw [yy, one_smul] at n2
  rw [nn, N, h.tl, one_smul, one_smul, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, n1, n2] at n3
  refine triple_alg p0 (h.ps w) h1 h1' h2 h2' e1 e2 q1 q2 (h.tri ww xx yy wx wy xy) z z' (h.ts w x) (h.ts w y)
    (h.tk w x ww wx) (h.tk w y ww wy) n1 n2 ?_
  linear_combination (norm := module) n3

/-- On every circle one point has an equal or an orthogonal image. -/
lemma Fam.circle (h : Fam 2 P T B) {w x y : (Fin m → ℝ)} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (yy : y ⬝ᵥ y = 1)
    (wx : w ⬝ᵥ x = 0) (wy : w ⬝ᵥ y = 0) (xy : x ⬝ᵥ y = 0) :
    ∃ c s : ℝ, c * c + s * s = 1 ∧ (P w = P (c • x + s • y) ∨ P w * P (c • x + s • y) = 0) := by
  obtain ⟨p0, tr⟩ := h.unit ww
  obtain ⟨a, aa, b, bb, hab⟩ : ∃ a : V0, a ⬝ᵥ a = 1 ∧ ∃ b : V0, b ⬝ᵥ b = 1 ∧ P w = vecMulVec a a + vecMulVec b b := by
    obtain ⟨i, hi⟩ : ∃ i, P w i i ≠ 0 := by
      by_contra hn
      push Not at hn
      rw [Matrix.trace] at tr
      simp [hn] at tr
    obtain ⟨a, aa, Pa⟩ : ∃ a : V0, a ⬝ᵥ a = 1 ∧ P w *ᵥ a = a := by
      have n0 : P w *ᵥ Pi.single i 1 ≠ 0 := by
        intro e; apply hi; have := congrFun e i; simpa using this
      obtain ⟨u, hu⟩ : ∃ u, u = P w *ᵥ Pi.single i 1 := ⟨_, rfl⟩
      rw [← hu] at n0
      have Pu : P w *ᵥ u = u := by rw [hu, mulVec_mulVec, p0]
      have pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
        (fun e => n0 (dotProduct_self_eq_zero.1 e.symm))
      obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (u ⬝ᵥ u) := ⟨_, rfl⟩
      have r0 : 0 < r := hr ▸ Real.sqrt_pos.2 pos
      have rr : r * r = u ⬝ᵥ u := hr ▸ Real.mul_self_sqrt pos.le
      refine ⟨r⁻¹ • u, ?_, by rw [mulVec_smul, Pu]⟩
      rw [smul_dotProduct, dotProduct_smul, ← rr, smul_eq_mul, smul_eq_mul]; field_simp
    have a1 : P w * vecMulVec a a = vecMulVec a a := by rw [Matrix.mul_vecMulVec, Pa]
    have a2 : vecMulVec a a * P w = vecMulVec a a := by rw [Matrix.vecMulVec_mul, ← mulVec_transpose, h.ps, Pa]
    obtain ⟨b, bb, hb⟩ := rank_one (P := P w - vecMulVec a a) (by rw [transpose_sub, h.ps, transpose_vecMulVec])
      (by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, p0, a1, a2, vv, aa, one_smul]; abel)
      (by rw [trace_sub, tr, trace_vecMulVec, aa]; norm_num)
    exact ⟨a, aa, b, bb, by rw [← hb]; abel⟩
  let C : ℝ → M0 := fun θ => (Real.cos θ * Real.cos θ) • P x + (Real.cos θ * Real.sin θ) • B x y + (Real.sin θ * Real.sin θ) • P y
  let D : ℝ → M0 := fun θ => Real.cos θ • B w x + Real.sin θ • B w y
  let f : ℝ → ℝ := fun θ => a ⬝ᵥ ((P w * C θ * D θ * P w) *ᵥ b)
  have fc : Continuous f := by
    have c1 : Continuous C := by
      exact (((Real.continuous_cos.mul Real.continuous_cos).smul continuous_const).add
        ((Real.continuous_cos.mul Real.continuous_sin).smul continuous_const)).add
        ((Real.continuous_sin.mul Real.continuous_sin).smul continuous_const)
    have c2 : Continuous D := by
      exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    exact Continuous.dotProduct continuous_const (Continuous.matrix_mulVec
      (((continuous_const.matrix_mul c1).matrix_mul c2).matrix_mul continuous_const) continuous_const)
  have f1 : f Real.pi = -f 0 := by
    have e1 : C Real.pi = C 0 := by simp [C]
    have e2 : D Real.pi = -D 0 := by simp [D]
    simp only [f, e1, e2, Matrix.mul_neg, Matrix.neg_mul, neg_mulVec, dotProduct_neg]
  obtain ⟨θ, hθ⟩ : ∃ θ, f θ = 0 := by
    rcases le_total (f 0) 0 with h0 | h0
    · exact mem_range_of_exists_le_of_exists_ge fc ⟨0, h0⟩ ⟨Real.pi, by rw [f1]; linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge fc ⟨Real.pi, by rw [f1]; linarith⟩ ⟨0, h0⟩
  refine ⟨Real.cos θ, Real.sin θ, by have := Real.cos_sq_add_sin_sq θ; nlinarith, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Real.cos θ • x + Real.sin θ • y := ⟨_, rfl⟩
  have uu : u ⬝ᵥ u = 1 := by
    rw [hu, dcomb, xx, yy, xy, dotProduct_comm y x, xy]; have := Real.cos_sq_add_sin_sq θ; nlinarith
  have wu : w ⬝ᵥ u = 0 := by rw [hu, dcomb1, wx, wy]; ring
  have eC : C θ = P u := by rw [hu, h.pe]
  have eD : D θ = B w u := by rw [hu, h.bl]
  rw [← hu]
  obtain ⟨c0, tc⟩ := h.unit uu
  obtain ⟨e, q⟩ := h.pol ww uu wu
  have e' := (h.pol uu ww (by rw [dotProduct_comm]; exact wu)).1
  have bc : B u w = B w u := by
    have a := h.pe 1 1 u w
    have b := h.pe 1 1 w u
    have : (1:ℝ) • u + (1:ℝ) • w = (1:ℝ) • w + (1:ℝ) • u := add_comm _ _
    rw [this, b] at a
    linear_combination (norm := module) -a
  rw [bc] at e'
  have PBP : P w * B w u * P w = 0 := by
    have := congrArg (fun X => P w * X) e
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, p0] at this
    exact add_eq_left.1 this
  obtain ⟨K, hK⟩ : ∃ K, K = P w * P u * B w u * P w := ⟨_, rfl⟩
  have Kt : Kᵀ = -K := by
    rw [hK, transpose_mul, transpose_mul, transpose_mul, h.ps, h.ps, h.bs, ← sub_eq_zero, sub_neg_eq_add]
    calc _ = P w * (P u * B w u + B w u * P u) * P w := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = 0 := by rw [e', PBP]
  have skd : ∀ v : V0, v ⬝ᵥ (K *ᵥ v) = 0 := by
    intro v
    have : v ⬝ᵥ (K *ᵥ v) = -(v ⬝ᵥ (K *ᵥ v)) := by
      nth_rewrite 1 [dotProduct_mulVec, ← mulVec_transpose, Kt, neg_mulVec, neg_dotProduct, dotProduct_comm]; rfl
    linarith
  have kab : a ⬝ᵥ (K *ᵥ b) = 0 := by
    have : f θ = a ⬝ᵥ (K *ᵥ b) := by simp only [f]; rw [eC, eD, hK]
    rw [← this]; exact hθ
  have kba : b ⬝ᵥ (K *ᵥ a) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, Kt, neg_mulVec, neg_dotProduct, dotProduct_comm, kab, neg_zero]
  have K0 : K = 0 := by
    have k1 : K = P w * K * P w := by
      rw [hK]; simp only [← Matrix.mul_assoc, p0]; rw [Matrix.mul_assoc _ (P w) (P w), p0]
    have sand : ∀ c d : V0, vecMulVec c c * K * vecMulVec d d = (c ⬝ᵥ (K *ᵥ d)) • vecMulVec c d := by
      intro c d
      rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, vv]
    rw [k1, hab, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, sand, sand, sand, sand, skd, skd, kab, kba]
    simp
  have cm := comm_ofK (h.ps w) (h.ps u) (h.bs w u) p0 c0 e q (by rw [← hK]; exact K0)
  have n1 := h.tn w u ww wu
  have n2 := h.tn u w uu (by rw [dotProduct_comm]; exact wu)
  rw [uu, one_smul] at n1
  rw [ww, one_smul, h.tt, ← h.tt w u] at n2
  exact parity (h.ps w) (h.ps u) p0 c0 tr tc cm q (h.ts w u) n1 n2

end fam10

section genfam
variable {m n : ℕ} {ν : ℝ} {P : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ}
  {T B : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ}

lemma nneg (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma proj_dot {A : Matrix (Fin n) (Fin n) ℝ} (h : Aᵀ = A) (h1 : A * A = A) (v : Fin n → ℝ) :
    v ⬝ᵥ (A *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  rw [sd h, mulVec_mulVec, h1]

lemma proj_gap {A : Matrix (Fin n) (Fin n) ℝ} (h : Aᵀ = A) (h1 : A * A = A) (v : Fin n → ℝ) :
    v ⬝ᵥ v - v ⬝ᵥ (A *ᵥ v) = (v - A *ᵥ v) ⬝ᵥ (v - A *ᵥ v) := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, ← proj_dot h h1, dotProduct_comm (A *ᵥ v) v]; ring

lemma proj_fix {A : Matrix (Fin n) (Fin n) ℝ} (h : Aᵀ = A) (h1 : A * A = A) {v : Fin n → ℝ}
    (e : v ⬝ᵥ v ≤ v ⬝ᵥ (A *ᵥ v)) : A *ᵥ v = v := by
  have a := proj_gap h h1 v
  have b := nneg (v - A *ᵥ v)
  have c : (v - A *ᵥ v) ⬝ᵥ (v - A *ᵥ v) = 0 := by linarith
  exact (sub_eq_zero.1 (dotProduct_self_eq_zero.1 c)).symm

lemma peel {A : Matrix (Fin n) (Fin n) ℝ} (h : Aᵀ = A) (h1 : A * A = A) (h2 : A.trace ≠ 0) :
    ∃ a : Fin n → ℝ, a ⬝ᵥ a = 1 ∧ A *ᵥ a = a ∧ (A - vecMulVec a a)ᵀ = A - vecMulVec a a ∧
      (A - vecMulVec a a) * (A - vecMulVec a a) = A - vecMulVec a a ∧ (A - vecMulVec a a).trace = A.trace - 1 := by
  obtain ⟨i, hi⟩ : ∃ i, A i i ≠ 0 := by
    by_contra hn
    push Not at hn
    apply h2
    rw [Matrix.trace]
    simp [hn]
  obtain ⟨a, aa, Pa⟩ : ∃ a : Fin n → ℝ, a ⬝ᵥ a = 1 ∧ A *ᵥ a = a := by
    have n0 : A *ᵥ Pi.single i 1 ≠ 0 := by
      intro e; apply hi; have := congrFun e i; simpa using this
    obtain ⟨u, hu⟩ : ∃ u, u = A *ᵥ Pi.single i 1 := ⟨_, rfl⟩
    rw [← hu] at n0
    have Pu : A *ᵥ u = u := by rw [hu, mulVec_mulVec, h1]
    have pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne (nneg u) (fun e => n0 (dotProduct_self_eq_zero.1 e.symm))
    obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (u ⬝ᵥ u) := ⟨_, rfl⟩
    have r0 : 0 < r := hr ▸ Real.sqrt_pos.2 pos
    have rr : r * r = u ⬝ᵥ u := hr ▸ Real.mul_self_sqrt pos.le
    refine ⟨r⁻¹ • u, ?_, by rw [mulVec_smul, Pu]⟩
    rw [smul_dotProduct, dotProduct_smul, ← rr, smul_eq_mul, smul_eq_mul]; field_simp
  have a1 : A * vecMulVec a a = vecMulVec a a := by rw [Matrix.mul_vecMulVec, Pa]
  have a2 : vecMulVec a a * A = vecMulVec a a := by rw [Matrix.vecMulVec_mul, ← mulVec_transpose, h, Pa]
  exact ⟨a, aa, Pa, by rw [transpose_sub, h, transpose_vecMulVec],
    by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1, a1, a2, vv, aa, one_smul]; abel,
    by rw [trace_sub, trace_vecMulVec, aa]⟩

/-- A unit vector gives an orthonormal frame of its complement. -/
lemma cofr {v : Fin (n + 1) → ℝ} (vv1 : v ⬝ᵥ v = 1) :
    ∃ N : Matrix (Fin (n + 1)) (Fin n) ℝ, Nᵀ * N = 1 ∧ N * Nᵀ = 1 - vecMulVec v v ∧ Nᵀ *ᵥ v = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)), u = fun a => if a = 0 then WithLp.toLp 2 v else 0 := ⟨_, rfl⟩
  have ho : Orthonormal ℝ (({0} : Set (Fin (n + 1))).domRestrict u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i = 0 := hi
    have hj' : j = 0 := hj
    subst hi'; subst hj'
    rw [hu, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Set.domRestrict_apply, if_true, star_trivial]
    exact vv1
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have b0 : (b 0).ofLp = v := by rw [hb 0 rfl, hu]; simp
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Q = Matrix.of fun s a => (b a).ofLp s := ⟨_, rfl⟩
  have q1 : Qᵀ * Q = 1 := by
    ext r t
    have h := orthonormal_iff_ite.1 b.orthonormal t r
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [mul_apply, one_apply, hQ]
    simp only [of_apply, transpose_apply]
    simp only [dotProduct, star_trivial] at h
    rw [h]; simp [eq_comm]
  have q2 : Q * Qᵀ = 1 := mul_eq_one_comm.1 q1
  have Q0 : ∀ s, Q s 0 = v s := by intro s; rw [hQ, of_apply, b0]
  refine ⟨Matrix.of fun s a => Q s a.succ, ?_, ?_, ?_⟩
  · ext r t
    have := congrFun (congrFun q1 r.succ) t.succ
    rw [mul_apply, one_apply] at this ⊢
    simp only [Fin.succ_inj] at this
    exact this
  · ext r t
    have := congrFun (congrFun q2 r) t
    rw [mul_apply, Fin.sum_univ_succ] at this
    simp only [transpose_apply, Q0] at this
    rw [mul_apply, Matrix.sub_apply, ← this]
    simp [vecMulVec]
  · ext r
    have := congrFun (congrFun q1 r.succ) 0
    rw [mul_apply, one_apply, if_neg (Fin.succ_ne_zero r)] at this
    simp only [transpose_apply, Q0] at this
    exact this

/-- All unit vectors have the same image. -/
def Cst (P : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ x y, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 → P x = P y

lemma Fam.eqB (h : Fam ν P T B) {w x : Fin m → ℝ} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (wx : w ⬝ᵥ x = 0)
    (e : P w = P x) : B w x = 0 := by
  have q := (h.pol ww xx wx).2
  rw [← e, (h.unit ww).1] at q
  apply zero_of
  rw [h.bs]
  linear_combination (norm := module) q

lemma Fam.Bv (h : Fam ν P T B) {w x : Fin m → ℝ} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (wx : w ⬝ᵥ x = 0)
    {v : Fin n → ℝ} (hw : P w *ᵥ v = v) (hx : P x *ᵥ v = v) : B w x *ᵥ v = 0 := by
  have q := congrArg (fun M => v ⬝ᵥ (M *ᵥ v)) (h.pol ww xx wx).2
  simp only [add_mulVec, ← mulVec_mulVec, hw, hx, dotProduct_add] at q
  have : (B w x *ᵥ v) ⬝ᵥ (B w x *ᵥ v) = 0 := by rw [sd (h.bs w x)]; linarith
  exact dotProduct_self_eq_zero.1 this

/-- The combination of an orthonormal family. -/
def cmb {k : ℕ} (x : Fin k → Fin m → ℝ) (c : Fin k → ℝ) : Fin m → ℝ := ∑ i, c i • x i

lemma cmb_dot {k : ℕ} {x : Fin k → Fin m → ℝ} (o : ∀ i j, x i ⬝ᵥ x j = if i = j then 1 else 0) (c d : Fin k → ℝ) :
    cmb x c ⬝ᵥ cmb x d = c ⬝ᵥ d := by
  simp only [cmb, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, o, smul_eq_mul]
  simp only [dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma cmb_lin {k : ℕ} (x : Fin k → Fin m → ℝ) (a b : ℝ) (c d : Fin k → ℝ) :
    cmb x (a • c + b • d) = a • cmb x c + b • cmb x d := by
  simp only [cmb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

lemma Fam.B0 (h : Fam ν P T B) (w : Fin m → ℝ) : B w 0 = 0 := by
  have := h.bl w 0 0 0 0
  simpa using this

lemma Fam.B2 (h : Fam ν P T B) (w : Fin m → ℝ) : B w w = (2 : ℝ) • P w := by
  have a := h.pe 1 1 w 0
  have b := h.pe 1 1 w w
  have c := h.pe (2 : ℝ) 0 w w
  have d : (1:ℝ) • w + (1:ℝ) • w = (2:ℝ) • w + (0:ℝ) • w := by module
  rw [d, c] at b
  linear_combination (norm := module) -b

lemma Fam.bc (h : Fam ν P T B) (u w : Fin m → ℝ) : B u w = B w u := by
  have a := h.pe 1 1 u w
  have b := h.pe 1 1 w u
  have : (1:ℝ) • u + (1:ℝ) • w = (1:ℝ) • w + (1:ℝ) • u := add_comm _ _
  rw [this, b] at a
  linear_combination (norm := module) -a

lemma Fam.fixc (h : Fam ν P T B) {k : ℕ} {x : Fin k → Fin m → ℝ} (o : ∀ i j, x i ⬝ᵥ x j = if i = j then 1 else 0)
    {v : Fin n → ℝ} (hx : ∀ i, P (x i) *ᵥ v = v) (c : Fin k → ℝ) : P (cmb x c) *ᵥ v = (c ⬝ᵥ c) • v := by
  have o1 : ∀ i, x i ⬝ᵥ x i = 1 := fun i => by rw [o, if_pos rfl]
  have b : ∀ i j, B (x i) (x j) *ᵥ v = (if i = j then (2 : ℝ) else 0) • v := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [h.B2, smul_mulVec, hx, if_pos rfl]
    · rw [h.Bv (o1 i) (o1 j) (by rw [o, if_neg hij]) (hx i) (hx j), if_neg hij, zero_smul]
  have blin : ∀ w, B w (cmb x c) = ∑ i, c i • B w (x i) := by
    intro w
    have : IsLinearMap ℝ (B w) := ⟨fun y z => by have := h.bl w 1 1 y z; simpa using this,
      fun r y => by have := h.bl w r 0 y 0; simpa using this⟩
    have := map_sum (this.mk') (fun i => c i • x i) Finset.univ
    simp only [map_smul] at this
    exact this
  have q : (2 : ℝ) • (P (cmb x c) *ᵥ v) = (2 : ℝ) • ((c ⬝ᵥ c) • v) := by
    rw [← smul_mulVec, ← h.B2, blin, sum_mulVec]
    have : ∀ i, (c i • B (cmb x c) (x i)) *ᵥ v = (c i * (2 * c i)) • v := by
      intro i
      rw [smul_mulVec, h.bc, blin, sum_mulVec]
      simp only [smul_mulVec, b, smul_smul, ← Finset.sum_smul]
      congr 1; congr 1; simp [mul_comm]
    simp only [this, ← Finset.sum_smul, smul_smul]
    congr 1
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) q

/-- Restriction to the complement of a common image vector. -/
theorem Fam.restr {P : (Fin m → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {T B : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (h : Fam ν P T B) {k : ℕ}
    {x : Fin k → Fin m → ℝ} (o : ∀ i j, x i ⬝ᵥ x j = if i = j then 1 else 0) {v : Fin (n + 1) → ℝ} (v1 : v ⬝ᵥ v = 1)
    (hx : ∀ i, P (x i) *ᵥ v = v) {N : Matrix (Fin (n + 1)) (Fin n) ℝ} (n1 : Nᵀ * N = 1)
    (n2 : N * Nᵀ = 1 - vecMulVec v v) (n3 : Nᵀ *ᵥ v = 0) :
    Fam (ν - 1) (fun c => Nᵀ * P (cmb x c) * N) (fun c d => Nᵀ * T (cmb x c) (cmb x d) * N)
      (fun c d => Nᵀ * B (cmb x c) (cmb x d) * N) := by
  have F := h.fixc o hx
  have sand : ∀ X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, (∃ r : ℝ, Xᵀ *ᵥ v = r • v) ∨ Yᵀ *ᵥ v = 0 ∨ Xᵀ = X ∧ X *ᵥ v = 0 ∨ Y *ᵥ v = 0 ∧ False →
      True := fun _ _ _ => trivial
  have vN : ∀ y : Fin (n + 1) → ℝ, vecMulVec y v * N = 0 := by
    intro y; rw [Matrix.vecMulVec_mul, ← mulVec_transpose, n3]; ext a b; simp [vecMulVec]
  have mid : ∀ X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Nᵀ * (X * vecMulVec v v * Y) * N = 0 →
      (Nᵀ * X * N) * (Nᵀ * Y * N) = Nᵀ * (X * Y) * N := by
    intro X Y e
    calc _ = Nᵀ * X * (N * Nᵀ) * Y * N := by simp only [Matrix.mul_assoc]
      _ = Nᵀ * (X * Y) * N - Nᵀ * (X * vecMulVec v v * Y) * N := by
          rw [n2]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [e, sub_zero]
  have vP : ∀ c, vecMulVec v v * P (cmb x c) = (c ⬝ᵥ c) • vecMulVec v v := by
    intro c; rw [Matrix.vecMulVec_mul, ← mulVec_transpose, h.ps, F, vecMulVec_smul]
  have tP : ∀ c, c ⬝ᵥ c = 1 → ∀ d, c ⬝ᵥ d = 0 → vecMulVec v v * T (cmb x c) (cmb x d) = 0 := by
    intro c cc d cd
    have a := h.tk (cmb x c) (cmb x d) (by rw [cmb_dot o, cc]) (by rw [cmb_dot o, cd])
    have b := vP c
    rw [cc, one_smul] at b
    rw [← b, Matrix.mul_assoc, a, Matrix.mul_zero]
  constructor
  · intro c; simp only [transpose_mul, transpose_transpose, h.ps, Matrix.mul_assoc]
  · intro c
    rw [mid, h.pp, cmb_dot o]
    · simp only [Matrix.mul_smul, Matrix.smul_mul]
    · rw [Matrix.mul_assoc (P _), vP, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, vN,
        Matrix.mul_zero, Matrix.mul_zero, smul_zero]
  · intro c
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, n2, Matrix.mul_sub, Matrix.mul_one, trace_sub, h.pt, cmb_dot o,
      Matrix.mul_vecMulVec, F, trace_vecMulVec, smul_dotProduct, v1, smul_eq_mul]; ring
  · intro c d; simp only [transpose_mul, transpose_transpose, h.bs, Matrix.mul_assoc]
  · intro a b c d
    simp only [cmb_lin, h.pe, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  · intro w a b c d
    simp only [cmb_lin, h.tl, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  · intro w a b c d
    simp only [cmb_lin, h.bl, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  · intro c d
    have := congrArg (fun X => Nᵀ * X * N) (h.ts (cmb x c) (cmb x d))
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul] at this
    rw [← this]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  · intro c d; rw [← h.tt]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  · intro c d cc cd
    rw [mid, h.tk _ _ (by rw [cmb_dot o, cc]) (by rw [cmb_dot o, cd])]
    · simp
    · rw [Matrix.mul_assoc (P _), tP c cc d cd]; simp
  · intro c d cc cd
    have a : (Nᵀ * T (cmb x c) (cmb x d) * N)ᵀ = Nᵀ * (T (cmb x c) (cmb x d))ᵀ * N := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [a, mid, h.tn _ _ (by rw [cmb_dot o, cc]) (by rw [cmb_dot o, cd]), cmb_dot o]
    · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, n1]
    · rw [Matrix.mul_assoc _ (vecMulVec v v), tP c cc d cd]; simp
end genfam

section fam10b
variable {m : ℕ} {P : (Fin m → ℝ) → M0} {T B : (Fin m → ℝ) → (Fin m → ℝ) → M0}

/-- In three dimensions there is an orthonormal pair with equal images. -/
lemma Fam.exeq (h : Fam 2 P T B) {w x y : Fin m → ℝ} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (yy : y ⬝ᵥ y = 1)
    (wx : w ⬝ᵥ x = 0) (wy : w ⬝ᵥ y = 0) (xy : x ⬝ᵥ y = 0) :
    ∃ p q, p ⬝ᵥ p = 1 ∧ q ⬝ᵥ q = 1 ∧ p ⬝ᵥ q = 0 ∧ P p = P q := by
  have cc : ∀ {a b : Fin m → ℝ}, a ⬝ᵥ b = 0 → b ⬝ᵥ a = 0 := fun h => by rw [dotProduct_comm]; exact h
  obtain ⟨c, s, cs, hc⟩ := h.circle ww xx yy wx wy xy
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = c • x + s • y := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ y1, y1 = (-s) • x + c • y := ⟨_, rfl⟩
  have x11 : x1 ⬝ᵥ x1 = 1 := by rw [hx1, dcomb, xx, yy, xy, cc xy]; linarith
  have y11 : y1 ⬝ᵥ y1 = 1 := by rw [hy1, dcomb, xx, yy, xy, cc xy]; linarith
  have xy1 : x1 ⬝ᵥ y1 = 0 := by rw [hx1, hy1, dcomb, xx, yy, xy, cc xy]; ring
  have wx1 : w ⬝ᵥ x1 = 0 := by rw [hx1, dcomb1, wx, wy]; ring
  have wy1 : w ⬝ᵥ y1 = 0 := by rw [hy1, dcomb1, wx, wy]; ring
  rw [← hx1] at hc
  rcases hc with hc | hc
  · exact ⟨w, x1, ww, x11, wx1, hc⟩
  obtain ⟨a, b, ab, hd⟩ := h.circle y11 ww x11 (cc wy1) (cc xy1) wx1
  obtain ⟨z, hz⟩ : ∃ z, z = a • w + b • x1 := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z', z' = (-b) • w + a • x1 := ⟨_, rfl⟩
  have zz : z ⬝ᵥ z = 1 := by rw [hz, dcomb, ww, x11, wx1, cc wx1]; linarith
  have zz' : z' ⬝ᵥ z' = 1 := by rw [hz', dcomb, ww, x11, wx1, cc wx1]; linarith
  have z0 : z ⬝ᵥ z' = 0 := by rw [hz, hz', dcomb, ww, x11, wx1, cc wx1]; ring
  have yz : y1 ⬝ᵥ z = 0 := by rw [hz, dcomb1, cc wy1, cc xy1]; ring
  have yz' : y1 ⬝ᵥ z' = 0 := by rw [hz', dcomb1, cc wy1, cc xy1]; ring
  rw [← hz] at hd
  rcases hd with hd | hd
  · exact ⟨y1, z, y11, zz, yz, hd⟩
  exfalso
  obtain ⟨e, q⟩ := h.pol ww x11 wx1
  have hc' := h.symm0 hc
  rw [hc, hc', add_zero, add_zero] at q
  have p0 := (h.unit ww).1
  have p1 := (h.unit x11).1
  have e' := (h.pol x11 ww (cc wx1)).1
  rw [h.bc x1 w] at e'
  refine h.triple zz zz' y11 z0 (cc yz) (cc yz') ?_ (h.symm0 hd)
  rw [hz, hz', h.pe, h.pe]
  have t : (P w + P x1) * B w x1 = B w x1 := by
    have s1 : (P w + P x1) * B w x1 = B w x1 * (P w + P x1) := by rw [← q, Matrix.mul_assoc]
    have s2 : (P w + P x1) * B w x1 + B w x1 * (P w + P x1) = (2 : ℝ) • B w x1 := by
      calc _ = (P w * B w x1 + B w x1 * P w) + (P x1 * B w x1 + B w x1 * P x1) := by
            rw [Matrix.add_mul, Matrix.mul_add]; abel
        _ = _ := by rw [e, e', two_smul]
    rw [← s1, ← two_smul ℝ] at s2
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) s2
  rw [Matrix.add_mul] at t
  have r1 : P x1 * B w x1 = B w x1 * P w := by
    have : P w * B w x1 + P x1 * B w x1 = P w * B w x1 + B w x1 * P w := by rw [t, e]
    exact add_left_cancel this
  have r2 : B w x1 * P x1 = P w * B w x1 := by
    have : B w x1 * P w + B w x1 * P x1 = B w x1 * P w + P w * B w x1 := by rw [← r1, e', r1, add_comm, e]
    exact add_left_cancel this
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, p0, p1, hc, hc', q, r1, r2]
  module
end fam10b

section fam10c
variable {m : ℕ} {P : (Fin m → ℝ) → M0} {T B : (Fin m → ℝ) → (Fin m → ℝ) → M0}

/-- The compression of one image to another one is a homothety. -/
lemma Fam.lam (h : Fam 2 P T B) {w u : Fin m → ℝ} (ww : w ⬝ᵥ w = 1) (uu : u ⬝ᵥ u = 1) (wu : w ⬝ᵥ u = 0) :
    ∃ l : ℝ, l ≤ 1 ∧ P w * P u * P w = l • P w := by
  obtain ⟨p0, tr⟩ := h.unit ww
  obtain ⟨c0, tc⟩ := h.unit uu
  have uw : u ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact wu
  obtain ⟨a, aa, Pa, g1, g2, g3⟩ := peel (h.ps w) p0 (by rw [tr]; norm_num)
  obtain ⟨b, bb, hb⟩ := rank_one g1 g2 (by rw [g3, tr]; norm_num)
  have hab : P w = vecMulVec a a + vecMulVec b b := by rw [← hb]; abel
  have ab : a ⬝ᵥ b = 0 := by
    have := congrArg (fun M => a ⬝ᵥ (M *ᵥ a)) hab
    simp only [add_mulVec, vm, Pa, aa, dotProduct_add, dotProduct_smul, smul_eq_mul, one_smul, dotProduct_comm b a] at this
    have : (a ⬝ᵥ b) * (a ⬝ᵥ b) = 0 := by linarith
    exact mul_self_eq_zero.1 this
  have ba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact ab
  have Pb : P w *ᵥ b = b := by rw [hab, add_mulVec, vm, vm, ab, bb]; simp
  obtain ⟨e, q⟩ := h.pol ww uu wu
  have e' := (h.pol uu ww uw).1
  rw [h.bc u w] at e'
  have n1 := h.tn w u ww wu
  have n2 := h.tn u w uu uw
  rw [uu, one_smul] at n1
  rw [ww, one_smul, h.tt, ← h.tt w u] at n2
  have PBP : P w * B w u * P w = 0 := by
    have := congrArg (fun X => P w * X) e
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, p0] at this
    exact add_eq_left.1 this
  obtain ⟨K, hK⟩ : ∃ K, K = P w * P u * B w u * P w := ⟨_, rfl⟩
  by_cases K0 : K = 0
  · have cm := comm_ofK (h.ps w) (h.ps u) (h.bs w u) p0 c0 e q (by rw [← hK]; exact K0)
    rcases parity (h.ps w) (h.ps u) p0 c0 tr tc cm q (h.ts w u) n1 n2 with z | z
    · exact ⟨1, le_refl _, by rw [← z, p0, p0, one_smul]⟩
    · exact ⟨0, by norm_num, by rw [z, Matrix.zero_mul, zero_smul]⟩
  have Kt : Kᵀ = -K := by
    rw [hK, transpose_mul, transpose_mul, transpose_mul, h.ps, h.ps, h.bs, ← sub_eq_zero, sub_neg_eq_add]
    calc _ = P w * (P u * B w u + B w u * P u) * P w := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = 0 := by rw [e', PBP]
  have sw : ∀ v v' : V0, v ⬝ᵥ (K *ᵥ v') = -(v' ⬝ᵥ (K *ᵥ v)) := by
    intro v v'
    rw [dotProduct_mulVec, ← mulVec_transpose, Kt, neg_mulVec, neg_dotProduct, dotProduct_comm]
  have skd : ∀ v : V0, v ⬝ᵥ (K *ᵥ v) = 0 := fun v => by have := sw v v; linarith
  obtain ⟨k, hk⟩ : ∃ k, k = a ⬝ᵥ (K *ᵥ b) := ⟨_, rfl⟩
  have PK : P w * K = K := by rw [hK]; simp only [← Matrix.mul_assoc, p0]
  have KP : K * P w = K := by rw [hK, Matrix.mul_assoc _ (P w) (P w), p0]
  have Ke : K = k • vecMulVec a b - k • vecMulVec b a := by
    have k1 : K = P w * K * P w := by rw [PK, KP]
    have sand : ∀ c d : V0, vecMulVec c c * K * vecMulVec d d = (c ⬝ᵥ (K *ᵥ d)) • vecMulVec c d := by
      intro c d
      rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, vv]
    rw [k1, hab, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, sand, sand, sand, sand, skd, skd, sw b a, ← hk]
    module
  have k0 : k ≠ 0 := by
    intro z; apply K0; rw [Ke, z]; simp
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P w * P u * P w := ⟨_, rfl⟩
  have sQ : Qᵀ = Q := by rw [hQ, transpose_mul, transpose_mul, h.ps, h.ps, Matrix.mul_assoc]
  have PQ : P w * Q = Q := by rw [hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p0]
  have QP : Q * P w = Q := by rw [hQ, Matrix.mul_assoc, p0]
  have BP : B w u * P w = B w u - P w * B w u := by rw [eq_sub_iff_add_eq, add_comm]; exact e
  have BB : B w u * B w u = P w + P u - P w * P u - P u * P w := by rw [← q]; abel
  have BPB : B w u * P w * B w u = P u - P w * P u - P u * P w + P w * P u * P w := by
    rw [BP, Matrix.sub_mul, Matrix.mul_assoc, BB]
    simp only [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, p0]; abel
  have PBBP : P w * B w u * B w u * P w = P w - Q := by
    rw [Matrix.mul_assoc (P w), BB, hQ]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, ← Matrix.mul_assoc, p0]
    rw [Matrix.mul_assoc _ (P w) (P w), p0]; abel
  have QK : Q * K = K * Q := by
    -- both sides are P C P C B P
    have s1 : K * (P w - Q) = P w * P u * (B w u * P w * B w u) * (B w u * P w) := by
      rw [← PBBP, hK]
      calc _ = P w * P u * B w u * (P w * P w) * B w u * B w u * P w := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [p0]; simp only [Matrix.mul_assoc]
    have s2 : P w * P u * (B w u * P w * B w u) * (B w u * P w) = K - Q * K := by
      rw [BPB]
      have t1 : P w * P u * (P u - P w * P u - P u * P w + P w * P u * P w) =
          P w * P u - P w * P u * P w * P u - P w * P u * P w + P w * P u * P w * P u * P w := by
        simp only [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc]
        rw [Matrix.mul_assoc (P w) (P u) (P u), c0]
      have t2 : P w * (B w u * P w) = 0 := by rw [← Matrix.mul_assoc, PBP]
      rw [t1]
      simp only [Matrix.add_mul, Matrix.sub_mul]
      have t3 : ∀ X : M0, X * P w * (B w u * P w) = 0 := by intro X; rw [Matrix.mul_assoc, t2, Matrix.mul_zero]
      rw [t3, t3]
      have t4 : Q * K = P w * P u * P w * P u * (B w u * P w) := by
        calc _ = P w * P u * (P w * P w) * P u * (B w u * P w) := by rw [hQ, hK]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [p0]
      rw [t4, hK, ← Matrix.mul_assoc _ (B w u) (P w)]; abel
    rw [s2, Matrix.mul_sub, KP] at s1
    exact (sub_right_injective s1).symm
  have Kb : K *ᵥ b = k • a := by rw [Ke, sub_mulVec, smul_mulVec, smul_mulVec, vm, vm, bb, ab]; simp
  have Ka : K *ᵥ a = -(k • b) := by rw [Ke, sub_mulVec, smul_mulVec, smul_mulVec, vm, vm, ba, aa]; simp
  have x1 := congrArg (fun M => b ⬝ᵥ (M *ᵥ b)) QK
  have x2 := congrArg (fun M => a ⬝ᵥ (M *ᵥ b)) QK
  simp only [← mulVec_mulVec, Kb, mulVec_smul, dotProduct_smul, smul_eq_mul, sw b, sw a, Ka, dotProduct_neg, neg_neg] at x1 x2
  rw [dotProduct_comm (Q *ᵥ b) a] at x1
  rw [dotProduct_comm (Q *ᵥ b) b] at x2
  have Qba : b ⬝ᵥ (Q *ᵥ a) = a ⬝ᵥ (Q *ᵥ b) := by rw [← sd sQ, dotProduct_comm]
  rw [Qba] at x1
  have y1 : a ⬝ᵥ (Q *ᵥ b) = 0 := by
    have : k * (a ⬝ᵥ (Q *ᵥ b)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left k0
  have y2 : a ⬝ᵥ (Q *ᵥ a) = b ⬝ᵥ (Q *ᵥ b) := by
    have : k * (a ⬝ᵥ (Q *ᵥ a) - b ⬝ᵥ (Q *ᵥ b)) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left k0]
  refine ⟨a ⬝ᵥ (Q *ᵥ a), ?_, ?_⟩
  · have : a ⬝ᵥ (Q *ᵥ a) = a ⬝ᵥ (P u *ᵥ a) := by
      rw [hQ, ← mulVec_mulVec, ← mulVec_mulVec, Pa, ← sd (h.ps w), Pa]
    rw [this]
    have g := proj_gap (h.ps u) c0 a
    have := nneg (a - P u *ᵥ a)
    rw [aa] at g; linarith
  · rw [← hQ]
    have k1 : Q = P w * Q * P w := by rw [PQ, QP]
    have sand : ∀ c d : V0, vecMulVec c c * Q * vecMulVec d d = (c ⬝ᵥ (Q *ᵥ d)) • vecMulVec c d := by
      intro c d
      rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, vv]
    nth_rewrite 1 [k1]
    rw [hab, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, sand, sand, sand, sand, Qba, y1, ← y2]
    module
end fam10c

section fam11
abbrev M1 := Matrix (Fin 11) (Fin 11) ℝ
abbrev V1 := Fin 11 → ℝ
variable {m : ℕ} {P : (Fin m → ℝ) → M1} {T B : (Fin m → ℝ) → (Fin m → ℝ) → M1}

/-- In odd dimension two images always have a common vector. -/
lemma Fam.common (h : Fam 3 P T B) {w x : Fin m → ℝ} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (wx : w ⬝ᵥ x = 0) :
    ∃ v : V1, v ⬝ᵥ v = 1 ∧ P w *ᵥ v = v ∧ P x *ᵥ v = v := by
  have xw : x ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact wx
  obtain ⟨p0, -⟩ := h.unit ww
  obtain ⟨c0, -⟩ := h.unit xx
  obtain ⟨-, q⟩ := h.pol ww xx wx
  have n1 := h.tn w x ww wx
  have n2 := h.tn x w xx xw
  rw [xx, one_smul] at n1
  rw [ww, one_smul, h.tt, ← h.tt w x] at n2
  obtain ⟨X, hX⟩ : ∃ X, X = T w x - (T w x)ᵀ := ⟨_, rfl⟩
  have Xt : Xᵀ = -X := by rw [hX, transpose_sub, transpose_transpose]; abel
  obtain ⟨Y, hY⟩ : ∃ Y : M1, Y = (1 - P w) + (1 - P x) := ⟨_, rfl⟩
  have XY : X * X = -(Y * Y) := by
    have a : (T w x + (T w x)ᵀ) * (T w x + (T w x)ᵀ) = B w x * B w x := by rw [h.ts]; simp
    have b : B w x * B w x = P w + P x - P w * P x - P x * P w := by rw [← q]; abel
    rw [b] at a
    simp only [Matrix.add_mul, Matrix.mul_add] at a
    rw [hX, hY]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, p0, c0]
    linear_combination (norm := module) a - (2 : ℝ) • n1 - (2 : ℝ) • n2
  have d0 : X.det = 0 := by
    have := congrArg det Xt
    rw [det_transpose, det_neg, Fintype.card_fin] at this
    norm_num at this
    linarith
  obtain ⟨u, u0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d0
  have Yt : Yᵀ = Y := by rw [hY]; simp only [transpose_add, transpose_sub, transpose_one, h.ps]
  have Yu : Y *ᵥ u = 0 := by
    apply dotProduct_self_eq_zero.1
    rw [sd Yt, mulVec_mulVec]
    have : Y * Y = -(X * X) := by rw [XY, neg_neg]
    rw [this, neg_mulVec, ← mulVec_mulVec, hu]; simp
  have s := congrArg (fun z => u ⬝ᵥ z) Yu
  simp only [hY, add_mulVec, sub_mulVec, one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_zero] at s
  have g1 := proj_gap (h.ps w) p0 u
  have g2 := proj_gap (h.ps x) c0 u
  have k1 := nneg (u - P w *ᵥ u)
  have k2 := nneg (u - P x *ᵥ u)
  have f1 : P w *ᵥ u = u := proj_fix (h.ps w) p0 (by linarith)
  have f2 : P x *ᵥ u = u := proj_fix (h.ps x) c0 (by linarith)
  have pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne (nneg u) (fun e => u0 (dotProduct_self_eq_zero.1 e.symm))
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (u ⬝ᵥ u) := ⟨_, rfl⟩
  have r0 : 0 < r := hr ▸ Real.sqrt_pos.2 pos
  have rr : r * r = u ⬝ᵥ u := hr ▸ Real.mul_self_sqrt pos.le
  refine ⟨r⁻¹ • u, ?_, by rw [mulVec_smul, f1], by rw [mulVec_smul, f2]⟩
  rw [smul_dotProduct, dotProduct_smul, ← rr, smul_eq_mul, smul_eq_mul]; field_simp

lemma cmb_single {k : ℕ} (x : Fin k → Fin m → ℝ) (i : Fin k) : cmb x (Pi.single i 1) = x i := by
  rw [cmb, Finset.sum_eq_single i] <;> simp +contextual [Pi.single_apply]

lemma lft {A : M1} {v : V1} (h : Aᵀ = A) (v1 : v ⬝ᵥ v = 1) (Av : A *ᵥ v = v) {N : Matrix (Fin 11) (Fin 10) ℝ}
    (n2 : N * Nᵀ = 1 - vecMulVec v v) : N * (Nᵀ * A * N) * Nᵀ = A - vecMulVec v v := by
  have a1 : A * vecMulVec v v = vecMulVec v v := by rw [Matrix.mul_vecMulVec, Av]
  have a2 : vecMulVec v v * A = vecMulVec v v := by rw [Matrix.vecMulVec_mul, ← mulVec_transpose, h, Av]
  calc _ = (N * Nᵀ) * A * (N * Nᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [n2]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, a1, a2, vv, v1, one_smul]; abel

lemma o3 {w x y : Fin m → ℝ} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (yy : y ⬝ᵥ y = 1)
    (wx : w ⬝ᵥ x = 0) (wy : w ⬝ᵥ y = 0) (xy : x ⬝ᵥ y = 0) (i j : Fin 3) :
    (![w, x, y] : Fin 3 → Fin m → ℝ) i ⬝ᵥ (![w, x, y] : Fin 3 → Fin m → ℝ) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [ww, xx, yy, wx, wy, xy, dotProduct_comm x w, dotProduct_comm y w, dotProduct_comm y x]

lemma sg {k : ℕ} (i j : Fin k) : (Pi.single i (1 : ℝ) : Fin k → ℝ) ⬝ᵥ Pi.single j 1 = if i = j then 1 else 0 := by
  simp [Pi.single_apply, eq_comm]

/-- One orthonormal pair with equal images: then all images are equal. -/
lemma Fam.cst_pair (h : Fam 3 P T B) {p q : Fin m → ℝ} (pp : p ⬝ᵥ p = 1) (qq : q ⬝ᵥ q = 1) (pq : p ⬝ᵥ q = 0)
    (e : P p = P q) : Cst P := by
  have cc : ∀ {a b : Fin m → ℝ}, a ⬝ᵥ b = 0 → b ⬝ᵥ a = 0 := fun h => by rw [dotProduct_comm]; exact h
  have key : ∀ y, y ⬝ᵥ y = 1 → p ⬝ᵥ y = 0 → q ⬝ᵥ y = 0 → P y = P p := by
    intro y yy py qy
    obtain ⟨v, v1, v2, v3⟩ := h.common pp yy py
    have v4 : P q *ᵥ v = v := by rw [← e]; exact v2
    obtain ⟨N, n1, n2, n3⟩ := cofr v1
    have o := o3 pp qq yy pq py qy
    have F := h.restr o v1 (by intro i; fin_cases i; exacts [v2, v4, v3]) n1 n2 n3
    rw [show (3 : ℝ) - 1 = 2 by norm_num] at F
    have s := fun i j : Fin 3 => sg i j
    have E0 := cmb_single ![p, q, y]
    have e01 : Nᵀ * P (cmb ![p, q, y] (Pi.single 0 1)) * N = Nᵀ * P (cmb ![p, q, y] (Pi.single 1 1)) * N := by
      rw [E0, E0]; change Nᵀ * P p * N = Nᵀ * P q * N; rw [e]
    obtain ⟨a, b, ab, hz⟩ := F.circle (w := Pi.single 2 1) (x := Pi.single 0 1) (y := Pi.single 1 1)
      (by rw [s]; rfl) (by rw [s]; rfl) (by rw [s]; rfl) (by rw [s]; rfl) (by rw [s]; rfl) (by rw [s]; rfl)
    have B0 := F.eqB (w := Pi.single 0 1) (x := Pi.single 1 1) (by rw [s]; rfl) (by rw [s]; rfl) (by rw [s]; rfl) e01
    have z := F.pe a b (Pi.single 0 1) (Pi.single 1 1)
    rw [B0, ← e01, smul_zero, add_zero, ← add_smul, ab, one_smul] at z
    rw [z] at hz
    have E : Nᵀ * P y * N = Nᵀ * P p * N := by
      have e2 : cmb ![p, q, y] (Pi.single 2 1) = y := E0 2
      have e0 : cmb ![p, q, y] (Pi.single 0 1) = p := E0 0
      rcases hz with hz | hz
      · rw [e2, e0] at hz; exact hz
      · exact (F.triple (w := Pi.single 2 1) (x := Pi.single 0 1) (y := Pi.single 1 1)
          (by rw [s]; rfl) (by rw [s]; rfl) (by rw [s]; rfl) (by rw [s]; rfl) (by rw [s]; rfl) (by rw [s]; rfl) hz
          (by rw [← e01]; exact hz)).elim
    have f1 := lft (h.ps y) v1 v3 n2
    have f2 := lft (h.ps p) v1 v2 n2
    rw [E, f2] at f1
    exact (sub_left_injective f1).symm
  have all : ∀ y, y ⬝ᵥ y = 1 → P y = P p := by
    intro y yy
    obtain ⟨r, hr⟩ : ∃ r, r = y - ((p ⬝ᵥ y) • p + (q ⬝ᵥ y) • q) := ⟨_, rfl⟩
    have pr : p ⬝ᵥ r = 0 := by rw [hr, dotProduct_sub, dcomb1, pp, pq]; ring
    have qr : q ⬝ᵥ r = 0 := by rw [hr, dotProduct_sub, dcomb1, qq, cc pq]; ring
    have B1 := h.eqB pp qq pq e
    have ep := h.pe (p ⬝ᵥ y) (q ⬝ᵥ y) p q
    rw [B1, ← e, smul_zero, add_zero, ← add_smul] at ep
    by_cases r0 : r = 0
    · have : y = (p ⬝ᵥ y) • p + (q ⬝ᵥ y) • q := by rw [hr] at r0; exact sub_eq_zero.1 r0
      have n : (p ⬝ᵥ y) * (p ⬝ᵥ y) + (q ⬝ᵥ y) * (q ⬝ᵥ y) = 1 := by
        have k := yy
        nth_rewrite 1 [this] at k
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct] at k; exact k
      rw [n, one_smul] at ep
      rw [this]; exact ep
    · have pos : 0 < r ⬝ᵥ r := lt_of_le_of_ne (nneg r) (fun e => r0 (dotProduct_self_eq_zero.1 e.symm))
      obtain ⟨g, hg⟩ : ∃ g, g = Real.sqrt (r ⬝ᵥ r) := ⟨_, rfl⟩
      have g0 : 0 < g := hg ▸ Real.sqrt_pos.2 pos
      have gg : g * g = r ⬝ᵥ r := hg ▸ Real.mul_self_sqrt pos.le
      obtain ⟨t, ht⟩ : ∃ t, t = g⁻¹ • r := ⟨_, rfl⟩
      have tt : t ⬝ᵥ t = 1 := by
        rw [ht, smul_dotProduct, dotProduct_smul, ← gg, smul_eq_mul, smul_eq_mul]; field_simp
      have pt : p ⬝ᵥ t = 0 := by rw [ht, dotProduct_smul, pr, smul_zero]
      have qt : q ⬝ᵥ t = 0 := by rw [ht, dotProduct_smul, qr, smul_zero]
      have kt := key t tt pt qt
      have rt : r = g • t := by rw [ht, smul_smul, mul_inv_cancel₀ g0.ne', one_smul]
      have yt : y = (1 : ℝ) • ((p ⬝ᵥ y) • p + (q ⬝ᵥ y) • q) + g • t := by rw [← rt, hr]; module
      have b1 := h.eqB tt pp (cc pt) kt
      have b2 := h.eqB tt qq (cc qt) (by rw [kt, e])
      have bz : B ((p ⬝ᵥ y) • p + (q ⬝ᵥ y) • q) t = 0 := by rw [h.bc, h.bl, b1, b2]; simp
      have ey := h.pe 1 g ((p ⬝ᵥ y) • p + (q ⬝ᵥ y) • q) t
      rw [← yt, bz, ep, kt] at ey
      have n : (p ⬝ᵥ y) * (p ⬝ᵥ y) + (q ⬝ᵥ y) * (q ⬝ᵥ y) + g * g = 1 := by
        have k := yy
        nth_rewrite 1 [yt] at k
        have ty : t ⬝ᵥ y = g := by
          rw [yt, dotProduct_add, dotProduct_smul, dcomb1, cc pt, cc qt, dotProduct_smul, tt]; simp
        rw [add_dotProduct, smul_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, ty] at k
        simp only [smul_eq_mul, one_mul] at k; exact k
      calc P y = ((p ⬝ᵥ y) * (p ⬝ᵥ y) + (q ⬝ᵥ y) * (q ⬝ᵥ y) + g * g) • P p := by rw [ey]; module
        _ = P p := by rw [n, one_smul]
  intro x y xx yy
  rw [all x xx, all y yy]

/-- Three orthonormal vectors with a common image vector: then all images are equal. -/
lemma Fam.cst_triple (h : Fam 3 P T B) {w x y : Fin m → ℝ} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (yy : y ⬝ᵥ y = 1)
    (wx : w ⬝ᵥ x = 0) (wy : w ⬝ᵥ y = 0) (xy : x ⬝ᵥ y = 0) {v : V1} (v1 : v ⬝ᵥ v = 1) (hw : P w *ᵥ v = v)
    (hx : P x *ᵥ v = v) (hy : P y *ᵥ v = v) : Cst P := by
  obtain ⟨N, n1, n2, n3⟩ := cofr v1
  have o := o3 ww xx yy wx wy xy
  have hv : ∀ i, P ((![w, x, y] : Fin 3 → Fin m → ℝ) i) *ᵥ v = v := by intro i; fin_cases i; exacts [hw, hx, hy]
  have F := h.restr o v1 hv n1 n2 n3
  rw [show (3 : ℝ) - 1 = 2 by norm_num] at F
  have s := fun i j : Fin 3 => sg i j
  obtain ⟨p, q, pp, qq, pq, e⟩ := F.exeq (w := Pi.single 0 1) (x := Pi.single 1 1) (y := Pi.single 2 1)
    (by rw [s]; rfl) (by rw [s]; rfl) (by rw [s]; rfl) (by rw [s]; rfl) (by rw [s]; rfl) (by rw [s]; rfl)
  have f := h.fixc o hv
  refine h.cst_pair (p := cmb ![w, x, y] p) (q := cmb ![w, x, y] q) (by rw [cmb_dot o, pp]) (by rw [cmb_dot o, qq])
    (by rw [cmb_dot o, pq]) ?_
  have f1 := lft (h.ps (cmb ![w, x, y] p)) v1 (by rw [f, pp, one_smul]) n2
  have f2 := lft (h.ps (cmb ![w, x, y] q)) v1 (by rw [f, qq, one_smul]) n2
  beta_reduce at e
  rw [e, f2] at f1
  exact (sub_left_injective f1).symm
end fam11

section binary
lemma bq0 {p0 p1 p2 α γ r0 r1 r2 : ℝ}
    (h : ∀ a b : ℝ, (p0 * (a * a) + p1 * (a * b) + p2 * (b * b)) * (α * (a * a) + γ * (b * b)) =
      (r0 * (a * a) + r1 * (a * b) + r2 * (b * b)) * (r0 * (a * a) + r1 * (a * b) + r2 * (b * b)))
    (ha : 0 < α) (hg : 0 < γ) : r1 = 0 ∧ r0 * γ = r2 * α := by
  have e1 := h 1 0
  have e2 := h 0 1
  have e3 := h 1 1
  have e4 := h 1 (-1)
  have e5 := h 1 2
  have e6 := h 1 (-2)
  have c4 : p0 * α = r0 * r0 := by linear_combination e1
  have c0 : p2 * γ = r2 * r2 := by linear_combination e2
  have s2 : p0 * γ + p2 * α = r1 * r1 + 2 * r0 * r2 := by linear_combination (1/2) * e3 + (1/2) * e4 - e1 - e2
  have d1 : p1 * α + p1 * γ = 2 * r0 * r1 + 2 * r1 * r2 := by linear_combination (1/2) * e3 - (1/2) * e4
  have d2 : p1 * α + 4 * (p1 * γ) = 2 * r0 * r1 + 8 * r1 * r2 := by linear_combination (1/4) * e5 - (1/4) * e6
  have c1 : p1 * γ = 2 * r1 * r2 := by linear_combination (1/3) * d2 - (1/3) * d1
  have c3 : p1 * α = 2 * r0 * r1 := by linear_combination d1 - c1
  have k1 : r1 * (r0 * γ - r2 * α) = 0 := by linear_combination (1/2) * α * c1 - (1/2) * γ * c3
  have k2 : (r0 * γ - r2 * α) * (r0 * γ - r2 * α) = r1 * r1 * (α * γ) := by
    linear_combination α * γ * s2 - γ * γ * c4 - α * α * c0
  have ag := mul_pos ha hg
  rcases mul_eq_zero.1 k1 with z | z
  · refine ⟨z, ?_⟩
    rw [z] at k2
    have : (r0 * γ - r2 * α) * (r0 * γ - r2 * α) = 0 := by rw [k2]; ring
    linarith [mul_self_eq_zero.1 this]
  · refine ⟨?_, by linarith⟩
    rw [z] at k2
    have : r1 * r1 * (α * γ) = 0 := by rw [← k2]; ring
    exact mul_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_right ag.ne')

/-- Two binary quadratic forms whose product is a square, one of them positive definite. -/
lemma bq {p0 p1 p2 α μ γ r0 r1 r2 : ℝ}
    (h : ∀ a b : ℝ, (p0 * (a * a) + p1 * (a * b) + p2 * (b * b)) * (α * (a * a) + μ * (a * b) + γ * (b * b)) =
      (r0 * (a * a) + r1 * (a * b) + r2 * (b * b)) * (r0 * (a * a) + r1 * (a * b) + r2 * (b * b)))
    (ha : 0 < α) (hg : 0 < 4 * α * γ - μ * μ) : r0 * γ = r2 * α := by
  obtain ⟨t, ht⟩ : ∃ t, t = μ / (2 * α) := ⟨_, rfl⟩
  have hm : μ = 2 * α * t := by rw [ht]; field_simp
  subst hm
  have g' : 0 < γ - α * t * t := by
    by_contra hn
    push Not at hn
    nlinarith
  obtain ⟨z1, z2⟩ := bq0 (p0 := p0) (p1 := p1 - 2 * t * p0) (p2 := p2 - t * p1 + t * t * p0) (α := α) (γ := γ - α * t * t)
    (r0 := r0) (r1 := r1 - 2 * t * r0) (r2 := r2 - t * r1 + t * t * r0)
    (by intro a b; linear_combination h (a - t * b) b) ha g'
  linear_combination z2 - t * α * z1
end binary

section gam
variable {m : ℕ} {P : (Fin m → ℝ) → M1} {T B : (Fin m → ℝ) → (Fin m → ℝ) → M1}

/-- The rank one part of the compression, as a quadratic form in x. -/
noncomputable def Gm (P : (Fin m → ℝ) → M1) (w x : Fin m → ℝ) (e f : V1) : ℝ :=
  f ⬝ᵥ (P x *ᵥ e) - ((P w * P x).trace - x ⬝ᵥ x) / 2 * (f ⬝ᵥ e)

noncomputable def Gb (P : (Fin m → ℝ) → M1) (B : (Fin m → ℝ) → (Fin m → ℝ) → M1) (w x y : Fin m → ℝ) (e f : V1) : ℝ :=
  f ⬝ᵥ (B x y *ᵥ e) - (P w * B x y).trace / 2 * (f ⬝ᵥ e)

lemma Fam.gquad (h : Fam 3 P T B) (w : Fin m → ℝ) {x y : Fin m → ℝ} (xy : x ⬝ᵥ y = 0) (e f : V1) (a b : ℝ) :
    Gm P w (a • x + b • y) e f = Gm P w x e f * (a * a) + Gb P B w x y e f * (a * b) + Gm P w y e f * (b * b) := by
  have yx : y ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact xy
  have d : (a • x + b • y) ⬝ᵥ (a • x + b • y) = a * a * (x ⬝ᵥ x) + b * b * (y ⬝ᵥ y) := by rw [dcomb, xy, yx]; ring
  simp only [Gm, Gb]
  rw [d]
  simp only [h.pe, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.mul_add,
    Matrix.mul_smul, trace_add, trace_smul]
  ring

/-- The structure of a pair of images. -/
lemma Fam.gam (h : Fam 3 P T B) {w x : Fin m → ℝ} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (wx : w ⬝ᵥ x = 0) :
    ∃ (v : V1) (k : ℝ), v ⬝ᵥ v = 1 ∧ P w *ᵥ v = v ∧ P x *ᵥ v = v ∧ 0 ≤ k ∧ (k = 0 → P w = P x) ∧
      ∀ e f, P w *ᵥ e = e → P w *ᵥ f = f → Gm P w x e f = k * ((v ⬝ᵥ e) * (v ⬝ᵥ f)) := by
  obtain ⟨v, v1, hw, hx⟩ := h.common ww xx wx
  obtain ⟨N, n1, n2, n3⟩ := cofr v1
  have o : ∀ i j, (![w, x] : Fin 2 → Fin m → ℝ) i ⬝ᵥ (![w, x] : Fin 2 → Fin m → ℝ) j = if i = j then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [ww, xx, wx, dotProduct_comm x w]
  have hv : ∀ i, P ((![w, x] : Fin 2 → Fin m → ℝ) i) *ᵥ v = v := by intro i; fin_cases i; exacts [hw, hx]
  have F := h.restr o v1 hv n1 n2 n3
  rw [show (3 : ℝ) - 1 = 2 by norm_num] at F
  have s := fun i j : Fin 2 => sg i j
  obtain ⟨l, l1, hl⟩ := F.lam (w := Pi.single 0 1) (u := Pi.single 1 1) (by rw [s]; rfl) (by rw [s]; rfl) (by rw [s]; rfl)
  have e0 : cmb ![w, x] (Pi.single 0 1) = w := cmb_single ![w, x] 0
  have e1 : cmb ![w, x] (Pi.single 1 1) = x := cmb_single ![w, x] 1
  rw [e0, e1] at hl
  obtain ⟨p0, tw⟩ := h.unit ww
  obtain ⟨c0, tx⟩ := h.unit xx
  have f1 := lft (h.ps w) v1 hw n2
  have f2 := lft (h.ps x) v1 hx n2
  have PV : P w * vecMulVec v v = vecMulVec v v := by rw [Matrix.mul_vecMulVec, hw]
  have VP : vecMulVec v v * P w = vecMulVec v v := by rw [Matrix.vecMulVec_mul, ← mulVec_transpose, h.ps, hw]
  have VC : vecMulVec v v * P x = vecMulVec v v := by rw [Matrix.vecMulVec_mul, ← mulVec_transpose, h.ps, hx]
  have VV : vecMulVec v v * vecMulVec v v = vecMulVec v v := by rw [vv, v1, one_smul]
  have pcp : P w * P x * P w = vecMulVec v v + l • (P w - vecMulVec v v) := by
    have g := congrArg (fun X => N * X * Nᵀ) hl
    beta_reduce at g
    have g1 : N * (Nᵀ * P w * N * (Nᵀ * P x * N) * (Nᵀ * P w * N)) * Nᵀ =
        (P w - vecMulVec v v) * (P x - vecMulVec v v) * (P w - vecMulVec v v) := by
      rw [← f1, ← f2]
      have : ∀ X Y Z : M0, N * (X * Y * Z) * Nᵀ = (N * X * Nᵀ) * (N * Y * Nᵀ) * (N * Z * Nᵀ) := by
        intro X Y Z
        calc _ = N * (X * 1 * Y * 1 * Z) * Nᵀ := by rw [Matrix.mul_one, Matrix.mul_one]
          _ = _ := by rw [← n1]; simp only [Matrix.mul_assoc]
      exact this _ _ _
    rw [g1, Matrix.mul_smul, Matrix.smul_mul, f1] at g
    have PxV : P x * vecMulVec v v = vecMulVec v v := by rw [Matrix.mul_vecMulVec, hx]
    have g2 : (P w - vecMulVec v v) * (P x - vecMulVec v v) * (P w - vecMulVec v v) = P w * P x * P w - vecMulVec v v := by
      have a1 : (P w - vecMulVec v v) * (P x - vecMulVec v v) = P w * P x - vecMulVec v v := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, PV, VC, VV]; abel
      rw [a1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, VP, VV, Matrix.mul_assoc _ (P x) (vecMulVec v v), PxV, PV]; abel
    rw [g2] at g
    rw [← g]; abel
  have tr1 : (P w * P x).trace = 1 + 2 * l := by
    have : (P w * P x * P w).trace = (P w * P x).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, p0]
    rw [← this, pcp, trace_add, trace_smul, trace_sub, tw, trace_vecMulVec, v1, smul_eq_mul]; ring
  refine ⟨v, 1 - l, v1, hw, hx, by linarith, ?_, ?_⟩
  · intro z
    have l1' : l = 1 := by linarith
    rw [l1', one_smul] at pcp
    have pp1 : P w * P x * P w = P w := by rw [pcp]; abel
    have y : P x * P w - P w = 0 := by
      apply zero_of
      rw [transpose_sub, transpose_mul, h.ps, h.ps, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, p0]
      have : P w * P x * (P x * P w) = P w := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P x), c0, ← Matrix.mul_assoc, pp1]
      rw [this, pp1, ← Matrix.mul_assoc, pp1]; abel
    have y1 : P x * P w = P w := sub_eq_zero.1 y
    have y2 : P w * P x = P w := by
      have := congrArg transpose y1; rwa [transpose_mul, h.ps, h.ps] at this
    have := proj0 (A := P x - P w) (by rw [transpose_sub, h.ps, h.ps])
      (by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, c0, p0, y1, y2]; abel) (by rw [trace_sub, tx, tw]; ring)
    exact (sub_eq_zero.1 this).symm
  · intro e f he hf
    have a : f ⬝ᵥ (P x *ᵥ e) = f ⬝ᵥ ((P w * P x * P w) *ᵥ e) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, he, ← sd (h.ps w), hf]
    rw [Gm, a, pcp, tr1, xx]
    simp only [add_mulVec, smul_mulVec, sub_mulVec, vm, he, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    rw [dotProduct_comm f v]; ring

/-- On each circle the form of a vector e has a zero, or all images are equal. -/
lemma Fam.gzero (h : Fam 3 P T B) (hC : ¬ Cst P) {w x y : Fin m → ℝ} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (yy : y ⬝ᵥ y = 1)
    (wx : w ⬝ᵥ x = 0) (wy : w ⬝ᵥ y = 0) (xy : x ⬝ᵥ y = 0) {e : V1} (he : P w *ᵥ e = e) :
    ∃ c s : ℝ, c * c + s * s = 1 ∧ Gm P w (c • x + s • y) e e = 0 := by
  by_contra hn
  push Not at hn
  have yx : y ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact xy
  have cir : ∀ c s : ℝ, c * c + s * s = 1 → (c • x + s • y) ⬝ᵥ (c • x + s • y) = 1 ∧ w ⬝ᵥ (c • x + s • y) = 0 := by
    intro c s cs
    exact ⟨by rw [dcomb, xx, yy, xy, yx]; linarith, by rw [dcomb1, wx, wy]; ring⟩
  have pos : ∀ c s : ℝ, c * c + s * s = 1 → 0 < Gm P w (c • x + s • y) e e := by
    intro c s cs
    obtain ⟨a1, a2⟩ := cir c s cs
    obtain ⟨v, k, -, -, -, k0, -, g⟩ := h.gam ww a1 a2
    refine lt_of_le_of_ne ?_ (Ne.symm (hn c s cs))
    rw [g e e he he]; exact mul_nonneg k0 (mul_self_nonneg _)
  have scale : ∀ a b : ℝ, ¬ (a = 0 ∧ b = 0) → ∃ r c s : ℝ, 0 < r ∧ c * c + s * s = 1 ∧ a = r * c ∧ b = r * s := by
    intro a b hab
    have p : 0 < a * a + b * b := by
      rcases not_and_or.1 hab with z | z
      · nlinarith [mul_self_pos.2 z, mul_self_nonneg b]
      · nlinarith [mul_self_pos.2 z, mul_self_nonneg a]
    have r0 := Real.sqrt_pos.2 p
    have rr := Real.mul_self_sqrt p.le
    refine ⟨Real.sqrt (a * a + b * b), a / Real.sqrt (a * a + b * b), b / Real.sqrt (a * a + b * b), r0, ?_, ?_, ?_⟩
    · rw [div_mul_div_comm, div_mul_div_comm, rr, ← add_div, div_self p.ne']
    · rw [mul_div_cancel₀ _ r0.ne']
    · rw [mul_div_cancel₀ _ r0.ne']
  obtain ⟨v, k, v1, vw, vx, k0, -, g⟩ := h.gam ww xx wx
  obtain ⟨u, k', u1, uw, uy, k0', -, g'⟩ := h.gam ww yy wy
  have q1 : 0 < Gm P w x e e := by have := pos 1 0 (by norm_num); simpa using this
  have q2 : 0 < Gm P w y e e := by have := pos 0 1 (by norm_num); simpa using this
  have disc : 0 < 4 * Gm P w x e e * Gm P w y e e - Gb P B w x y e e * Gb P B w x y e e := by
    obtain ⟨r, c, s, r0, cs, ea, eb⟩ := scale (-Gb P B w x y e e) (2 * Gm P w x e e) (fun z => by linarith [z.2])
    have p := pos c s cs
    rw [h.gquad w xy] at p
    have p' := mul_pos (mul_pos r0 r0) p
    have : r * r * (Gm P w x e e * (c * c) + Gb P B w x y e e * (c * s) + Gm P w y e e * (s * s)) =
        Gm P w x e e * (4 * Gm P w x e e * Gm P w y e e - Gb P B w x y e e * Gb P B w x y e e) := by
      calc _ = Gm P w x e e * ((r * c) * (r * c)) + Gb P B w x y e e * ((r * c) * (r * s)) + Gm P w y e e * ((r * s) * (r * s)) := by ring
        _ = _ := by rw [← ea, ← eb]; ring
    rw [this] at p'
    exact (mul_pos_iff_of_pos_left q1).1 p'
  have prop : ∀ f, P w *ᵥ f = f → Gm P w x e f * Gm P w y e e = Gm P w y e f * Gm P w x e e := by
    intro f hf
    refine bq (p0 := Gm P w x f f) (p1 := Gb P B w x y f f) (p2 := Gm P w y f f) (r1 := Gb P B w x y e f) ?_ q1 disc
    intro a b
    by_cases hab : a = 0 ∧ b = 0
    · rw [hab.1, hab.2]; ring
    · obtain ⟨r, c, s, r0, cs, ea, eb⟩ := scale a b hab
      obtain ⟨a1, a2⟩ := cir c s cs
      obtain ⟨z, l, -, -, -, -, -, gz⟩ := h.gam ww a1 a2
      have i1 := gz f f hf hf
      have i2 := gz e e he he
      have i3 := gz e f he hf
      rw [h.gquad w xy] at i1 i2 i3
      rw [ea, eb]
      calc _ = (r * r * (r * r)) * ((Gm P w x f f * (c * c) + Gb P B w x y f f * (c * s) + Gm P w y f f * (s * s)) *
            (Gm P w x e e * (c * c) + Gb P B w x y e e * (c * s) + Gm P w y e e * (s * s))) := by ring
        _ = (r * r * (r * r)) * ((Gm P w x e f * (c * c) + Gb P B w x y e f * (c * s) + Gm P w y e f * (s * s)) *
            (Gm P w x e f * (c * c) + Gb P B w x y e f * (c * s) + Gm P w y e f * (s * s))) := by rw [i1, i2, i3]; ring
        _ = _ := by ring
  rw [g e e he he] at q1
  rw [g' e e he he] at q2
  have ve : v ⬝ᵥ e ≠ 0 := by intro z; rw [z] at q1; simp at q1
  have ue : u ⬝ᵥ e ≠ 0 := by intro z; rw [z] at q2; simp at q2
  have kn : k ≠ 0 := by intro z; rw [z] at q1; simp at q1
  have kn' : k' ≠ 0 := by intro z; rw [z] at q2; simp at q2
  obtain ⟨f, hf⟩ : ∃ f, f = (u ⬝ᵥ e) • v - (v ⬝ᵥ e) • u := ⟨_, rfl⟩
  have Pf : P w *ᵥ f = f := by rw [hf, mulVec_sub, mulVec_smul, mulVec_smul, vw, uw]
  have pr := prop f Pf
  rw [g e f he Pf, g' e e he he, g' e f he Pf, g e e he he] at pr
  have pr2 : (v ⬝ᵥ f) * (u ⬝ᵥ e) - (u ⬝ᵥ f) * (v ⬝ᵥ e) = 0 := by
    have : (k * k' * (v ⬝ᵥ e) * (u ⬝ᵥ e)) * ((v ⬝ᵥ f) * (u ⬝ᵥ e) - (u ⬝ᵥ f) * (v ⬝ᵥ e)) = 0 := by linear_combination pr
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have ff : f ⬝ᵥ f = 0 := by
    nth_rewrite 1 [hf]
    rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; linarith
  have f0 := dotProduct_self_eq_zero.1 ff
  have vu : v = ((u ⬝ᵥ e)⁻¹ * (v ⬝ᵥ e)) • u := by
    rw [f0] at hf
    have := sub_eq_zero.1 hf.symm
    rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ ue, one_smul]
  exact hC (h.cst_triple ww xx yy wx wy xy v1 vw vx (by rw [vu, mulVec_smul, uy]))

lemma Fam.gclos (h : Fam 3 P T B) {w x y : Fin m → ℝ} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (yy : y ⬝ᵥ y = 1)
    (wx : w ⬝ᵥ x = 0) (wy : w ⬝ᵥ y = 0) (xy : x ⬝ᵥ y = 0) {e : V1} (he : P w *ᵥ e = e) (h1 : Gm P w x e e = 0)
    (h2 : Gm P w y e e = 0) (c s : ℝ) : Gm P w (c • x + s • y) e e = 0 := by
  have yx : y ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact xy
  have pos : ∀ c s : ℝ, c * c + s * s = 1 → 0 ≤ Gm P w (c • x + s • y) e e := by
    intro c s cs
    obtain ⟨v, k, -, -, -, k0, -, g⟩ := h.gam ww (x := c • x + s • y) (by rw [dcomb, xx, yy, xy, yx]; linarith)
      (by rw [dcomb1, wx, wy]; ring)
    rw [g e e he he]; exact mul_nonneg k0 (mul_self_nonneg _)
  have a := pos (3/5) (4/5) (by norm_num)
  have b := pos (3/5) (-(4/5)) (by norm_num)
  rw [h.gquad w xy, h1, h2] at a b
  have : Gb P B w x y e e = 0 := by linarith
  rw [h.gquad w xy, h1, h2, this]; ring

/-- Five orthonormal vectors always have a common image vector. -/
theorem Fam.five (h : Fam 3 P T B) (x : Fin 5 → Fin m → ℝ) (o : ∀ i j, x i ⬝ᵥ x j = if i = j then 1 else 0) :
    ∃ p : V1, p ⬝ᵥ p = 1 ∧ ∀ i, P (x i) *ᵥ p = p := by
  have o1 : ∀ i, x i ⬝ᵥ x i = 1 := fun i => by rw [o, if_pos rfl]
  have o0 : ∀ {i j}, i ≠ j → x i ⬝ᵥ x j = 0 := fun h => by rw [o, if_neg h]
  obtain ⟨p0, tr⟩ := h.unit (o1 0)
  obtain ⟨a, aa, Pa, g1, g2, g3⟩ := peel (h.ps (x 0)) p0 (by rw [tr]; norm_num)
  by_cases hC : Cst P
  · exact ⟨a, aa, fun i => by rw [hC (x i) (x 0) (o1 i) (o1 0)]; exact Pa⟩
  exfalso
  obtain ⟨b, bb, Qb, k1, k2, k3⟩ := peel g1 g2 (by rw [g3, tr]; norm_num)
  obtain ⟨d, dd, hd⟩ := rank_one k1 k2 (by rw [k3, g3, tr]; norm_num)
  have hP : P (x 0) = vecMulVec a a + vecMulVec b b + vecMulVec d d := by rw [← hd]; abel
  have up : ∀ {A : M1} {a v : V1}, Aᵀ = A → A * A = A → A *ᵥ a = a → (A - vecMulVec a a) *ᵥ v = v → A *ᵥ v = v := by
    intro A a v h1 h2 h3 h4
    have : A * (A - vecMulVec a a) = A - vecMulVec a a := by rw [Matrix.mul_sub, h2, Matrix.mul_vecMulVec, h3]
    rw [← h4, mulVec_mulVec, this]
  have Pb : P (x 0) *ᵥ b = b := up (h.ps _) p0 Pa Qb
  have cc : ∀ {a b : Fin m → ℝ}, a ⬝ᵥ b = 0 → b ⬝ᵥ a = 0 := fun h => by rw [dotProduct_comm]; exact h
  -- a rotation step
  have step : ∀ {e : V1}, P (x 0) *ᵥ e = e → ∀ {y z : Fin m → ℝ}, y ⬝ᵥ y = 1 → z ⬝ᵥ z = 1 → x 0 ⬝ᵥ y = 0 → x 0 ⬝ᵥ z = 0 → y ⬝ᵥ z = 0 →
      ∃ c s : ℝ, (c • y + s • z) ⬝ᵥ (c • y + s • z) = 1 ∧ ((-s) • y + c • z) ⬝ᵥ ((-s) • y + c • z) = 1 ∧
        (c • y + s • z) ⬝ᵥ ((-s) • y + c • z) = 0 ∧ Gm P (x 0) (c • y + s • z) e e = 0 := by
    intro e he y z yy zz wy wz yz
    obtain ⟨c, s, cs, hc⟩ := h.gzero hC (o1 0) yy zz wy wz yz he
    exact ⟨c, s, by rw [dcomb, yy, zz, yz, cc yz]; linarith, by rw [dcomb, yy, zz, yz, cc yz]; linarith,
      by rw [dcomb, yy, zz, yz, cc yz]; ring, hc⟩
  have w1 := o0 (i := 0) (j := 1) (by decide)
  have w2 := o0 (i := 0) (j := 2) (by decide)
  have w3 := o0 (i := 0) (j := 3) (by decide)
  have w4 := o0 (i := 0) (j := 4) (by decide)
  have x12 := o0 (i := 1) (j := 2) (by decide)
  have x13 := o0 (i := 1) (j := 3) (by decide)
  have x14 := o0 (i := 1) (j := 4) (by decide)
  have x23 := o0 (i := 2) (j := 3) (by decide)
  have x24 := o0 (i := 2) (j := 4) (by decide)
  have x34 := o0 (i := 3) (j := 4) (by decide)
  obtain ⟨c, s, u1, v1, uv, G1⟩ := step Pa (o1 1) (o1 2) w1 w2 x12
  obtain ⟨c', s', u1', v1', uv', G2⟩ := step Pa (o1 3) (o1 4) w3 w4 x34
  have wd : ∀ (c s : ℝ) {y z : Fin m → ℝ}, x 0 ⬝ᵥ y = 0 → x 0 ⬝ᵥ z = 0 → x 0 ⬝ᵥ (c • y + s • z) = 0 := by
    intro c s y z h1 h2; rw [dcomb1, h1, h2]; ring
  have cr : ∀ a b c d : ℝ, (a • x 1 + b • x 2) ⬝ᵥ (c • x 3 + d • x 4) = 0 := by
    intro a b c d; rw [dcomb, x13, x14, x23, x24]; ring
  obtain ⟨y1, hy1⟩ : ∃ y, y = c • x 1 + s • x 2 := ⟨_, rfl⟩
  obtain ⟨z1, hz1⟩ : ∃ y, y = (-s) • x 1 + c • x 2 := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y, y = c' • x 3 + s' • x 4 := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ y, y = (-s') • x 3 + c' • x 4 := ⟨_, rfl⟩
  have wy1 : x 0 ⬝ᵥ y1 = 0 := by rw [hy1]; exact wd _ _ w1 w2
  have wz1 : x 0 ⬝ᵥ z1 = 0 := by rw [hz1]; exact wd _ _ w1 w2
  have wy2 : x 0 ⬝ᵥ y2 = 0 := by rw [hy2]; exact wd _ _ w3 w4
  have wz2 : x 0 ⬝ᵥ z2 = 0 := by rw [hz2]; exact wd _ _ w3 w4
  have yy12 : y1 ⬝ᵥ y2 = 0 := by rw [hy1, hy2]; exact cr _ _ _ _
  have yz12 : y1 ⬝ᵥ z2 = 0 := by rw [hy1, hz2]; exact cr _ _ _ _
  have zy12 : z1 ⬝ᵥ y2 = 0 := by rw [hz1, hy2]; exact cr _ _ _ _
  have zz12 : z1 ⬝ᵥ z2 = 0 := by rw [hz1, hz2]; exact cr _ _ _ _
  rw [← hy1, ← hz1] at uv
  rw [← hy2, ← hz2] at uv'
  rw [← hy1] at u1 G1
  rw [← hz1] at v1
  rw [← hy2] at u1' G2
  rw [← hz2] at v1'
  obtain ⟨g, t, n1, -, -, G3⟩ := step Pa v1 v1' wz1 wz2 zz12
  obtain ⟨y3, hy3⟩ : ∃ y, y = g • z1 + t • z2 := ⟨_, rfl⟩
  have wy3 : x 0 ⬝ᵥ y3 = 0 := by rw [hy3]; exact wd _ _ wz1 wz2
  have y13 : y1 ⬝ᵥ y3 = 0 := by rw [hy3, dcomb1, uv, yz12]; ring
  have y23 : y2 ⬝ᵥ y3 = 0 := by rw [hy3, dcomb1, cc zy12, uv']; ring
  rw [← hy3] at n1 G3
  -- now the second vector
  obtain ⟨c, s, r1, r2, r3, H1⟩ := step Pb u1 u1' wy1 wy2 yy12
  have A1 := h.gclos (o1 0) u1 u1' wy1 wy2 yy12 Pa G1 G2 c s
  have A2 := h.gclos (o1 0) u1 u1' wy1 wy2 yy12 Pa G1 G2 (-s) c
  obtain ⟨p, hp⟩ : ∃ y, y = c • y1 + s • y2 := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ y, y = (-s) • y1 + c • y2 := ⟨_, rfl⟩
  have wp : x 0 ⬝ᵥ p = 0 := by rw [hp]; exact wd _ _ wy1 wy2
  have wp' : x 0 ⬝ᵥ p' = 0 := by rw [hp']; exact wd _ _ wy1 wy2
  have p3 : p ⬝ᵥ y3 = 0 := by rw [dotProduct_comm, hp, dcomb1, cc y13, cc y23]; ring
  have p3' : p' ⬝ᵥ y3 = 0 := by rw [dotProduct_comm, hp', dcomb1, cc y13, cc y23]; ring
  rw [← hp, ← hp'] at r3
  rw [← hp] at r1 H1 A1
  rw [← hp'] at r2 A2
  obtain ⟨g', t', q1, -, -, H2⟩ := step Pb r2 n1 wp' wy3 p3'
  have A3 := h.gclos (o1 0) r2 n1 wp' wy3 p3' Pa A2 G3 g' t'
  obtain ⟨q, hq⟩ : ∃ y, y = g' • p' + t' • y3 := ⟨_, rfl⟩
  have wq : x 0 ⬝ᵥ q = 0 := by rw [hq]; exact wd _ _ wp' wy3
  have pq : p ⬝ᵥ q = 0 := by rw [hq, dcomb1, r3, p3]; ring
  rw [← hq] at q1 H2 A3
  -- p and q have the common vector d
  have fin : ∀ z, z ⬝ᵥ z = 1 → x 0 ⬝ᵥ z = 0 → Gm P (x 0) z a a = 0 → Gm P (x 0) z b b = 0 →
      P (x 0) = P z ∨ P z *ᵥ d = d := by
    intro z zz wz Ga Gb'
    obtain ⟨v, k, v1, vw, vz, k0, ke, gg⟩ := h.gam (o1 0) zz wz
    by_cases hk : k = 0
    · left; exact ke hk
    right
    rw [gg a a Pa Pa] at Ga
    rw [gg b b Pb Pb] at Gb'
    have va : v ⬝ᵥ a = 0 := mul_self_eq_zero.1 ((mul_eq_zero.1 Ga).resolve_left hk)
    have vb : v ⬝ᵥ b = 0 := mul_self_eq_zero.1 ((mul_eq_zero.1 Gb').resolve_left hk)
    have e : v = (d ⬝ᵥ v) • d := by
      nth_rewrite 1 [← vw]
      rw [hP, add_mulVec, add_mulVec, vm, vm, vm, dotProduct_comm a, dotProduct_comm b, va, vb]; simp
    have dv : d ⬝ᵥ v ≠ 0 := by
      intro z; rw [z, zero_smul] at e; rw [e] at v1; simp at v1
    have := vz
    rw [e, mulVec_smul] at this
    exact smul_right_injective _ dv this
  rcases fin p r1 wp A1 H1 with e | e
  · exact hC (h.cst_pair (o1 0) r1 wp e)
  rcases fin q q1 wq A3 H2 with e' | e'
  · exact hC (h.cst_pair (o1 0) q1 wq e')
  have Pd : P (x 0) *ᵥ d = d := up (h.ps _) p0 Pa (up g1 g2 Qb (by rw [hd, vm, dd, one_smul]))
  exact hC (h.cst_triple (o1 0) r1 q1 wp wq pq dd Pd e e')
end gam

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
end formA

section comps
variable {R : (Fin 5 ⊕ Fin 11) → (Fin 5 ⊕ Fin 11) → (Fin 5 ⊕ Fin 11) → (Fin 5 ⊕ Fin 11) → ℝ}

abbrev I2 := Fin 5 ⊕ Fin 11

/-- Data of a curvature tensor whose Jacobi operators are projections of rank 7. -/
structure Dat (R : I2 → I2 → I2 → I2 → ℝ) : Prop where
  r1 : ∀ i j k l, R i j k l = -R j i k l
  r2 : ∀ i j k l, R i j k l = -R i j l k
  r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0
  sq : ∀ u : I2 → ℝ, Jac R u * Jac R u = (u ⬝ᵥ u) • Jac R u
  tr : ∀ u : I2 → ℝ, (Jac R u).trace = 7 * (u ⬝ᵥ u)

lemma Dat.pair (h : Dat R) (i j k l : I2) : R i j k l = R k l i j := by
  have r1 := h.r1; have r2 := h.r2; have r3 := h.r3
  linarith [r3 i j k l, r3 j k l i, r3 k l i j, r3 l i j k, r1 i j k l, r2 i j k l, r1 j k i l,
    r2 j k i l, r1 k i j l, r2 k i j l, r1 j k l i, r2 j k l i, r1 k l j i, r2 k l j i,
    r1 l j k i, r2 l j k i, r1 k l i j, r2 k l i j, r1 l i k j, r2 l i k j, r1 i k l j,
    r2 i k l j, r1 l i j k, r2 l i j k, r1 i j l k, r2 i j l k, r1 j l i k, r2 j l i k]

lemma Dat.flip (h : Dat R) (i j k l : I2) : R i j k l = R j i l k := by
  rw [h.r1, h.r2, neg_neg]

lemma Js (a l i : I2) : Jac R (Pi.single a 1) l i = R i a a l := by
  simp only [Jac, of_apply]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single a] <;> simp +contextual [Pi.single_apply]

lemma Ps (a b l i : I2) : Pol R (Pi.single a 1) (Pi.single b 1) l i = R i a b l + R i b a l := by
  simp only [Pol, of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single a, Finset.sum_eq_single b] <;> simp +contextual [Pi.single_apply]
  · rw [Finset.sum_eq_single b, Finset.sum_eq_single a] <;> simp +contextual [Pi.single_apply]

lemma Dat.jsymm (h : Dat R) (a l i : I2) : R i a a l = R l a a i := by
  rw [h.flip, h.pair]

/-- squares of the columns -/
lemma Dat.col (h : Dat R) (a i : I2) : R i a a i = ∑ l, R i a a l * R i a a l := by
  have := congrFun (congrFun (h.sq (Pi.single a 1)) i) i
  rw [Matrix.mul_apply] at this
  simp only [Js, Matrix.smul_apply, smul_eq_mul] at this
  have o : (Pi.single a (1 : ℝ) : I2 → ℝ) ⬝ᵥ Pi.single a 1 = 1 := by simp
  rw [o, one_mul] at this
  rw [← this]
  exact Finset.sum_congr rfl fun l _ => by rw [h.jsymm a i l]

lemma Dat.nn (h : Dat R) (a i : I2) : 0 ≤ R i a a i := by
  rw [h.col]; exact Finset.sum_nonneg fun l _ => mul_self_nonneg _

lemma Dat.zero_of (h : Dat R) {a i : I2} (h0 : R i a a i = 0) (l : I2) : R i a a l = 0 := by
  rw [h.col] at h0
  have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg (R i a a l)).1 h0 l (Finset.mem_univ _)
  exact mul_self_eq_zero.1 this

lemma Dat.le (h : Dat R) (a i : I2) : R i a a i ≤ 1 := by
  have := Finset.single_le_sum (f := fun l => R i a a l * R i a a l) (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [← h.col] at this
  beta_reduce at this
  nlinarith [h.nn a i]

lemma Dat.diag (h : Dat R) (a l : I2) : R a a a l = 0 ∧ R l a a a = 0 := by
  have := h.r1 a a a l
  have e : R a a a l = 0 := by linarith
  exact ⟨e, by rw [h.jsymm, e]⟩

lemma Dat.one_of (h : Dat R) {a i : I2} (h1 : R i a a i = 1) (l : I2) : R i a a l = if l = i then 1 else 0 := by
  split_ifs with hl
  · rw [hl, h1]
  · have e := h.col a i
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h1] at e
    have e0 : ∑ l ∈ Finset.univ.erase i, R i a a l * R i a a l = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg (R i a a l)).1 e0 l
      (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩)
    exact mul_self_eq_zero.1 this

def Clq (R : I2 → I2 → I2 → I2 → ℝ) (g : Fin 5 → I2) : Prop :=
  ∀ i j, i ≠ j → R (g j) (g i) (g i) (g j) = 1

/-- The polar operators of a clique, on the clique and on the complement. -/
lemma polz (h : Dat R) {a b c : I2} (hab : a ≠ b)
    (h1 : ∀ l, R c a a l = if l = c then 1 else 0) (h2 : ∀ l, R c b b l = if l = c then 1 else 0) (l : I2) :
    R c a b l + R c b a l = 0 := by
  have ab : (Pi.single a (1 : ℝ) : I2 → ℝ) ⬝ᵥ Pi.single b 1 = 0 := by simp [hab]
  have oa : ∀ a : I2, (Pi.single a (1 : ℝ) : I2 → ℝ) ⬝ᵥ Pi.single a 1 = 1 := by intro a; simp
  obtain ⟨-, f⟩ := polar_facts h.sq _ _ ab
  have e := congrFun (congrFun f c) c
  simp only [Matrix.add_apply, Matrix.smul_apply, oa, one_smul, smul_eq_mul, one_mul, Matrix.mul_apply, Js, Ps, h1, h2,
    h.jsymm a c, h.jsymm b c] at e
  have s : ∑ x, (R c a b x + R c b a x) * (R c a b x + R c b a x) = 0 := by
    have : ∀ x, (R x a b c + R x b a c) = (R c a b x + R c b a x) := by
      intro x; rw [h.flip x a b c, h.pair a x c b, h.flip x b a c, h.pair b x c a]; ring
    simp only [this] at e
    simp at e
    rw [Fintype.sum_sum_type]; exact e
  have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg (R c a b l + R c b a l)).1 s l (Finset.mem_univ _)
  exact mul_self_eq_zero.1 this

end comps
section c7
variable {R : I2 → I2 → I2 → I2 → ℝ}
/-- On a clique the tensor has constant curvature one, for every last argument. -/
lemma cst3 (h : Dat R) {g : Fin 5 → I2} (hg : Function.Injective g) (c : Clq R g) (i j k : Fin 5) (l : I2) :
    R (g i) (g j) (g k) l = (if l = g i ∧ j = k then 1 else 0) - (if l = g j ∧ i = k then 1 else 0) := by
  have S : ∀ k i j : Fin 5, R (g k) (g i) (g j) l + R (g k) (g j) (g i) l =
      2 * (if l = g k ∧ i = j then 1 else 0) - (if l = g j ∧ i = k then 1 else 0) - (if l = g i ∧ j = k then 1 else 0) := by
    intro k i j
    have d : ∀ a b, a ≠ b → ∀ l, R (g b) (g a) (g a) l = if l = g b then 1 else 0 := fun a b hab l => h.one_of (c a b hab) l
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik
        rw [(h.diag _ _).1]
        simp only [and_true]; ring
      · rw [d i k hik]; simp only [hik, and_true, and_false, if_false]; ring
    · by_cases hik : i = k
      · subst hik
        have h1 : R (g i) (g i) (g j) l = 0 := by have := h.r1 (g i) (g i) (g j) l; linarith
        rw [h1, h.r1 (g i) (g j), d i j hij]
        simp [hij, Ne.symm hij]
      · by_cases hjk : j = k
        · subst hjk
          have h1 : R (g j) (g j) (g i) l = 0 := by have := h.r1 (g j) (g j) (g i) l; linarith
          rw [h1, h.r1 (g j) (g i), d j i (Ne.symm hij)]
          simp [hij, Ne.symm hij]
        · rw [polz h (fun e => hij (hg e)) (d i k hik) (d j k hjk) l]
          simp [hij, hik, hjk]
  have e1 := S i j k
  have e2 := S j k i
  have e3 := S k i j
  have a1 := h.r1 (g i) (g j) (g k) l
  have a2 := h.r1 (g j) (g k) (g i) l
  have a3 := h.r1 (g k) (g i) (g j) l
  have b := h.r3 (g i) (g j) (g k) l
  simp only [eq_comm (a := k) (b := j), eq_comm (a := k) (b := i), eq_comm (a := j) (b := i)] at e1 e2 e3 ⊢
  linarith

lemma Jmv (u v : I2 → ℝ) (l : I2) : (Jac R u *ᵥ v) l = ∑ a, ∑ b, ∑ c, v a * (u b * u c) * R a b c l := by
  simp only [mulVec, dotProduct, Jac, of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

end c7

section six
abbrev W5 := Fin 5 → ℝ
variable {R : I2 → I2 → I2 → I2 → ℝ}

def Pp (R : I2 → I2 → I2 → I2 → ℝ) (i : Fin 5) : M1 := Matrix.of fun q p => R (.inr p) (.inl i) (.inl i) (.inr q)

lemma z3 (h : Dat R) (c : Clq R Sum.inl) (i j k : Fin 5) (p : Fin 11) : R (.inl i) (.inl j) (.inl k) (.inr p) = 0 := by
  rw [cst3 h Sum.inl_injective c]; simp
lemma z3' (h : Dat R) (c : Clq R Sum.inl) (i j k : Fin 5) (p : Fin 11) : R (.inr p) (.inl i) (.inl j) (.inl k) = 0 := by
  rw [h.pair, h.r2, z3 h c, neg_zero]
lemma z3'' (h : Dat R) (c : Clq R Sum.inl) (i j k : Fin 5) (p : Fin 11) : R (.inl i) (.inr p) (.inl j) (.inl k) = 0 := by
  rw [h.r1, z3' h c, neg_zero]
lemma z3b (h : Dat R) (c : Clq R Sum.inl) (i j k : Fin 5) (p : Fin 11) : R (.inl i) (.inl j) (.inr p) (.inl k) = 0 := by
  rw [h.r2, z3 h c, neg_zero]

abbrev Ew (w : W5) : I2 → ℝ := Sum.elim w 0
abbrev Ey (y : V1) : I2 → ℝ := Sum.elim 0 y

def PW (R : I2 → I2 → I2 → I2 → ℝ) (w : W5) : M1 :=
  Matrix.of fun q p => ∑ j, ∑ k, w j * w k * R (.inr p) (.inl j) (.inl k) (.inr q)
def BW (R : I2 → I2 → I2 → I2 → ℝ) (w x : W5) : M1 :=
  Matrix.of fun q p => ∑ j, ∑ k, (w j * x k + x j * w k) * R (.inr p) (.inl j) (.inl k) (.inr q)
def TW (R : I2 → I2 → I2 → I2 → ℝ) (w x : W5) : M1 :=
  Matrix.of fun q p => ∑ i, ∑ j, x i * w j * (R (.inl i) (.inl j) (.inr p) (.inr q) + R (.inl i) (.inr p) (.inl j) (.inr q))

lemma J_rr (w : W5) (q p : Fin 11) : Jac R (Ew w) (.inr q) (.inr p) = PW R w q p := by
  simp [Jac, PW, Fintype.sum_sum_type]

lemma J_rl (h : Dat R) (c : Clq R Sum.inl) (w : W5) (q : Fin 11) (i : Fin 5) :
    Jac R (Ew w) (.inr q) (.inl i) = 0 ∧ Jac R (Ew w) (.inl i) (.inr q) = 0 := by
  constructor
  · simp [Jac, Fintype.sum_sum_type, z3 h c]
  · simp [Jac, Fintype.sum_sum_type, z3' h c]

lemma J_ll (h : Dat R) (c : Clq R Sum.inl) (w : W5) (l i : Fin 5) :
    Jac R (Ew w) (.inl l) (.inl i) = (if l = i then w ⬝ᵥ w else 0) - w l * w i := by
  have : Jac R (Ew w) (.inl l) (.inl i) = ∑ j, ∑ k, w j * w k * ((if l = i ∧ j = k then 1 else 0) - (if l = j ∧ i = k then 1 else 0)) := by
    simp [Jac, Fintype.sum_sum_type, cst3 h Sum.inl_injective c]
  rw [this]
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · split_ifs with hl
    · simp [hl, dotProduct]
    · simp [hl]
  · rw [Finset.sum_eq_single l, Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp

lemma ss {n m : ℕ} (f : Fin n → Fin n → ℝ) (g : Fin n → Fin n → ℝ) (h : ∀ j k, f j k = g k j) :
    ∑ j, ∑ k, f j k = ∑ j, ∑ k, g j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => h k j

lemma swp (h : Dat R) (i j k l : I2) : R l j k i = R i k j l := by
  rw [h.pair l j k i, h.flip k i l j]

lemma PW_symm (h : Dat R) (w : W5) : (PW R w)ᵀ = PW R w := by
  ext q p
  simp only [PW, transpose_apply, of_apply]
  exact ss (m := 0) _ _ fun j k => by rw [swp h]; ring

lemma BW_symm (h : Dat R) (w x : W5) : (BW R w x)ᵀ = BW R w x := by
  ext q p
  simp only [BW, transpose_apply, of_apply]
  exact ss (m := 0) _ _ fun j k => by rw [swp h]; ring

lemma PW_sq (h : Dat R) (c : Clq R Sum.inl) (w : W5) : PW R w * PW R w = (w ⬝ᵥ w) • PW R w := by
  ext q p
  have := congrFun (congrFun (h.sq (Ew w)) (.inr q)) (.inr p)
  have o : Ew w ⬝ᵥ Ew w = w ⬝ᵥ w := by simp [dotProduct, Fintype.sum_sum_type]
  rw [o, mul_apply, Fintype.sum_sum_type] at this
  simp only [(J_rl h c w _ _).1, zero_mul, Finset.sum_const_zero, zero_add, J_rr, Matrix.smul_apply] at this
  rw [mul_apply, Matrix.smul_apply]; exact this

lemma PW_tr (h : Dat R) (c : Clq R Sum.inl) (w : W5) : (PW R w).trace = 3 * (w ⬝ᵥ w) := by
  have t := h.tr (Ew w)
  have o : Ew w ⬝ᵥ Ew w = w ⬝ᵥ w := by simp [dotProduct, Fintype.sum_sum_type]
  rw [Matrix.trace, Fintype.sum_sum_type, o] at t
  simp only [diag, J_ll h c, J_rr, if_true, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at t
  have e : (PW R w).trace = ∑ x : Fin 11, PW R w x x := rfl
  have e2 : w ⬝ᵥ w = ∑ i, w i * w i := rfl
  rw [e]; rw [← e2] at t; push_cast at t; linarith

lemma Pol_l (w : W5) (y : V1) (l : I2) (i : Fin 5) :
    Pol R (Ew w) (Ey y) l (.inl i) = ∑ j, ∑ p, w j * y p * (R (.inl i) (.inl j) (.inr p) l + R (.inl i) (.inr p) (.inl j) l) := by
  have : Pol R (Ew w) (Ey y) l (.inl i) = ∑ j, ∑ p, w j * y p * R (.inl i) (.inl j) (.inr p) l +
      ∑ p, ∑ j, y p * w j * R (.inl i) (.inr p) (.inl j) l := by
    simp [Pol, Fintype.sum_sum_type]
  rw [this, Finset.sum_comm (f := fun p j => y p * w j * R (.inl i) (.inr p) (.inl j) l), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

lemma TW_eq (w x : W5) (y : V1) (q : Fin 11) :
    (Pol R (Ew w) (Ey y) *ᵥ Ew x) (.inr q) = (TW R w x *ᵥ y) q := by
  have a : (Pol R (Ew w) (Ey y) *ᵥ Ew x) (.inr q) = ∑ i, Pol R (Ew w) (Ey y) (.inr q) (.inl i) * x i := by
    simp [mulVec, dotProduct, Fintype.sum_sum_type]
  rw [a]
  simp only [mulVec, dotProduct, TW, of_apply, Pol_l, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 11)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring

lemma TW_z (h : Dat R) (c : Clq R Sum.inl) (w x : W5) (y : V1) (l : Fin 5) :
    (Pol R (Ew w) (Ey y) *ᵥ Ew x) (.inl l) = 0 := by
  have a : (Pol R (Ew w) (Ey y) *ᵥ Ew x) (.inl l) = ∑ i, Pol R (Ew w) (Ey y) (.inl l) (.inl i) * x i := by
    simp [mulVec, dotProduct, Fintype.sum_sum_type]
  rw [a]
  simp only [Pol_l, z3b h c, z3'' h c]
  simp

/-- The image of the vector x under the polar operator. -/
lemma TW_vec (h : Dat R) (c : Clq R Sum.inl) (w x : W5) (y : V1) :
    Pol R (Ew w) (Ey y) *ᵥ Ew x = Ey (TW R w x *ᵥ y) := by
  ext l
  rcases l with l | l
  · rw [TW_z h c]; rfl
  · rw [TW_eq]; rfl

lemma PW_vec (h : Dat R) (c : Clq R Sum.inl) (w : W5) (y : V1) : Jac R (Ew w) *ᵥ Ey y = Ey (PW R w *ᵥ y) := by
  ext l
  rcases l with l | l
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, (J_rl h c w _ _).2]; simp
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, J_rr]; simp; rfl

lemma fixv (h : Dat R) (c : Clq R Sum.inl) {w x : W5} (ww : w ⬝ᵥ w = 1) (wx : w ⬝ᵥ x = 0) : Jac R (Ew w) *ᵥ Ew x = Ew x := by
  ext l
  have ww' : ∑ i, w i * w i = 1 := ww
  rcases l with l | l
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, J_ll h c, ww', Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have : ∑ i, w l * w i * x i = w l * (w ⬝ᵥ x) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, wx]; ring
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, (J_rl h c w _ _).1]; simp

lemma Ey_inj {y z : V1} (e : Ey y = Ey z) : y = z := by
  ext q; exact congrFun e (.inr q)

lemma Ey_dot (y z : V1) : Ey y ⬝ᵥ Ey z = y ⬝ᵥ z := by simp [dotProduct, Fintype.sum_sum_type]
lemma Ew_dot (y z : W5) : Ew y ⬝ᵥ Ew z = y ⬝ᵥ z := by simp [dotProduct, Fintype.sum_sum_type]
lemma Ewy_dot (y : W5) (z : V1) : Ew y ⬝ᵥ Ey z = 0 := by simp [dotProduct, Fintype.sum_sum_type]

lemma JT (h : Dat R) (u : I2 → ℝ) : (Jac R u)ᵀ = Jac R u := by
  ext l i
  simp only [Jac, transpose_apply, of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [swp h]; ring

lemma PT (h : Dat R) (u v : I2 → ℝ) : (Pol R u v)ᵀ = Pol R u v := by
  ext l i
  simp only [Pol, transpose_apply, of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [swp h]; ring

lemma JW (h : Dat R) (x : W5) (y : V1) : Ew x ⬝ᵥ (Jac R (Ey y) *ᵥ Ew x) = y ⬝ᵥ (PW R x *ᵥ y) := by
  have a : Ew x ⬝ᵥ (Jac R (Ey y) *ᵥ Ew x) = ∑ l, ∑ i, ∑ p, ∑ q, x l * x i * y p * y q * R (.inl i) (.inr p) (.inr q) (.inl l) := by
    simp only [dotProduct, mulVec, Jac, of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
      mul_zero, Finset.sum_const_zero, zero_add, add_zero, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => by ring
  have b : y ⬝ᵥ (PW R x *ᵥ y) = ∑ q, ∑ p, ∑ i, ∑ l, x l * x i * y p * y q * R (.inl i) (.inr p) (.inr q) (.inl l) := by
    simp only [dotProduct, mulVec, PW, of_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun l _ => ?_
    rw [h.flip (.inr p)]; ring
  rw [a, b]
  calc _ = ∑ l, ∑ q, ∑ i, ∑ p, x l * x i * y p * y q * R (.inl i) (.inr p) (.inr q) (.inl l) :=
        Finset.sum_congr rfl fun l _ => by
          rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 11)))]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ q, ∑ l, ∑ i, ∑ p, x l * x i * y p * y q * R (.inl i) (.inr p) (.inr q) (.inl l) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun q _ => by
          calc _ = ∑ l, ∑ p, ∑ i, x l * x i * y p * y q * R (.inl i) (.inr p) (.inr q) (.inl l) :=
                Finset.sum_congr rfl fun l _ => Finset.sum_comm
            _ = ∑ p, ∑ l, ∑ i, x l * x i * y p * y q * R (.inl i) (.inr p) (.inr q) (.inl l) := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_comm

lemma sym_zero {M : M1} (h : Mᵀ = M) (q : ∀ y, y ⬝ᵥ (M *ᵥ y) = 0) : M = 0 := by
  ext i j
  have s : ∀ a b, (Pi.single a (1 : ℝ) : V1) ⬝ᵥ (M *ᵥ Pi.single b 1) = M a b := by intro a b; simp
  have a := q (Pi.single i 1 + Pi.single j 1)
  have b := q (Pi.single i 1)
  have d := q (Pi.single j 1)
  simp only [mulVec_add, add_dotProduct, dotProduct_add, s] at a b d
  have : M j i = M i j := congrFun (congrFun h i) j
  rw [Matrix.zero_apply]; linarith

lemma vec_zero {M : M1} (q : ∀ y, M *ᵥ y = 0) : M = 0 := by
  ext i j
  have := congrFun (q (Pi.single j 1)) i
  simpa using this

theorem fam (h : Dat R) (c : Clq R Sum.inl) : Fam 3 (PW R) (TW R) (BW R) := by
  have key : ∀ w x : W5, w ⬝ᵥ w = 1 → w ⬝ᵥ x = 0 → ∀ y, PW R w *ᵥ (TW R w x *ᵥ y) = 0 ∧
      (TW R w x *ᵥ y) ⬝ᵥ (TW R w x *ᵥ y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) - y ⬝ᵥ (PW R x *ᵥ y) := by
    intro w x ww wx y
    obtain ⟨f1, f2⟩ := polar_facts h.sq _ _ (Ewy_dot w y)
    rw [Ew_dot, ww, one_smul] at f1
    rw [Ew_dot, ww, one_smul, Ey_dot] at f2
    have X := fixv h c ww wx
    have g1 := congrArg (fun M => M *ᵥ Ew x) f1
    simp only [add_mulVec, ← mulVec_mulVec, X, TW_vec h c, PW_vec h c] at g1
    have g2 : Ey (PW R w *ᵥ (TW R w x *ᵥ y)) = 0 := add_eq_right.1 g1
    refine ⟨Ey_inj (by rw [g2]; ext l; rcases l with l | l <;> rfl), ?_⟩
    have g3 := congrArg (fun M => Ew x ⬝ᵥ (M *ᵥ Ew x)) f2
    simp only [add_mulVec, ← mulVec_mulVec, X, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, JW h, Ew_dot] at g3
    have g4 : Ew x ⬝ᵥ (Pol R (Ew w) (Ey y) *ᵥ (Pol R (Ew w) (Ey y) *ᵥ Ew x)) = (TW R w x *ᵥ y) ⬝ᵥ (TW R w x *ᵥ y) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, PT h, TW_vec h c, Ey_dot]
    have g5 : Ew x ⬝ᵥ (Jac R (Ew w) *ᵥ (Jac R (Ey y) *ᵥ Ew x)) = y ⬝ᵥ (PW R x *ᵥ y) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, JT h, X, JW h]
    rw [g4, g5] at g3
    linarith
  constructor
  · exact PW_symm h
  · exact PW_sq h c
  · exact PW_tr h c
  · exact BW_symm h
  · intro a b w x
    ext q p
    simp only [PW, BW, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      Pi.add_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · intro w a b x y
    ext q p
    simp only [TW, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      Pi.add_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · intro w a b x y
    ext q p
    simp only [BW, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      Pi.add_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · intro w x
    ext q p
    have : BW R w x q p = ∑ i, ∑ j, x i * w j * (R (.inr p) (.inl i) (.inl j) (.inr q) + R (.inr p) (.inl j) (.inl i) (.inr q)) := by
      have a : BW R w x q p = ∑ j, ∑ i, w j * x i * R (.inr p) (.inl j) (.inl i) (.inr q) +
          ∑ i, ∑ j, x i * w j * R (.inr p) (.inl i) (.inl j) (.inr q) := by
        simp only [BW, of_apply, add_mul, Finset.sum_add_distrib]
      rw [a, Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Matrix.neg_apply, this, Matrix.add_apply, transpose_apply]
    simp only [TW, of_apply, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e1 := h.r2 (.inl i) (.inl j) (.inr p) (.inr q)
    have e2 := h.r1 (.inl i) (.inr p) (.inl j) (.inr q)
    have e3 := h.pair (.inl i) (.inr q) (.inl j) (.inr p)
    have e4 := h.r1 (.inl j) (.inr p) (.inl i) (.inr q)
    rw [e1, e2, e3, e4]; ring
  · intro w x
    ext q p
    simp only [TW, transpose_apply, of_apply]
    refine ss (m := 0) _ _ fun i j => ?_
    have e1 := h.flip (.inl i) (.inl j) (.inr q) (.inr p)
    have e3 := h.pair (.inl i) (.inr q) (.inl j) (.inr p)
    rw [e1, e3]; ring
  · intro w x ww wx
    exact vec_zero fun y => by rw [← mulVec_mulVec]; exact (key w x ww wx y).1
  · intro w x ww wx
    rw [← sub_eq_zero]
    apply sym_zero
    · simp only [transpose_sub, transpose_mul, transpose_transpose, transpose_smul, transpose_one, PW_symm h]
    · intro y
      have mv : y ⬝ᵥ (((TW R w x)ᵀ * TW R w x) *ᵥ y) = (TW R w x *ᵥ y) ⬝ᵥ (TW R w x *ᵥ y) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      simp only [Matrix.sub_mulVec, dotProduct_sub, mv, (key w x ww wx y).2, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      ring

/-- Five vectors of a clique always have a sixth one. -/
lemma eighth (h : Dat R) (c : Clq R Sum.inl) : ∃ p : V1, p ⬝ᵥ p = 1 ∧ ∀ i, Pp R i *ᵥ p = p := by
  have F := fam h c
  have o : ∀ i j : Fin 5, (Pi.single i (1 : ℝ) : W5) ⬝ᵥ Pi.single j 1 = if i = j then 1 else 0 := by
    intro i j; simp [Pi.single_apply, eq_comm]
  have e : ∀ i, Pp R i = PW R (Pi.single i 1) := by
    intro i; ext q p
    simp only [Pp, PW, of_apply]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i] <;> simp +contextual [Pi.single_apply]
  obtain ⟨p, pp, hp⟩ := F.five (fun i => Pi.single i 1) o
  exact ⟨p, pp, fun i => by rw [e]; exact hp i⟩
end six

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



lemma trh {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (hP : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (Jac R u).trace = 7) (u : Fin 16 → ℝ) :
    (Jac R u).trace = 7 * (u ⬝ᵥ u) := by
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
    rw [Jac_smul, trace_smul, smul_eq_mul] at e
    rw [← r2]
    field_simp at e
    linarith

section transport
variable (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ)

lemma F_n1 {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} (r1 : ∀ i j k l, R i j k l = -R j i k l)
    (a b c d : Fin 16 → ℝ) : F R a b c d = -F R b a c d := by
  have e : F R b a c d = ∑ j, ∑ i, ∑ k, ∑ l, b j * a i * c k * d l * R j i k l := rfl
  rw [e, Finset.sum_comm]
  simp only [F, ← Finset.sum_neg_distrib]
  exact F_congr fun i j k l => by rw [r1 i j k l]; ring

lemma F_n2 {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} (r1 : ∀ i j k l, R i j k l = -R j i k l)
    (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (a b c d : Fin 16 → ℝ) : F R a b c d = -F R a b d c := by
  rw [F_flip r1 r2, F_n1 r1]

lemma F_cyc {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (a b c d : Fin 16 → ℝ) : F R a b c d + F R b c a d + F R c a b d = 0 := by
  have e1 : F R b c a d = ∑ i, ∑ j, ∑ k, ∑ l, a i * b j * c k * d l * R j k i l := by
    have : F R b c a d = ∑ j, ∑ k, ∑ i, ∑ l, b j * c k * a i * d l * R j k i l := rfl
    rw [this, Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
    exact F_congr fun i j k l => by ring
  have e2 : F R c a b d = ∑ i, ∑ j, ∑ k, ∑ l, a i * b j * c k * d l * R k i j l := by
    have : F R c a b d = ∑ k, ∑ i, ∑ j, ∑ l, c k * a i * b j * d l * R k i j l := rfl
    rw [this, Finset.sum_comm, Finset.sum_congr rfl fun i _ => Finset.sum_comm]
    exact F_congr fun i j k l => by ring
  rw [e1, e2, F]
  simp only [← Finset.sum_add_distrib, ← mul_add, r3, mul_zero, Finset.sum_const_zero]

lemma F_sum2 {ι : Type} (s : Finset ι) (a c d : Fin 16 → ℝ) (b : ι → Fin 16 → ℝ) :
    F R a (∑ j ∈ s, b j) c d = ∑ j ∈ s, F R a (b j) c d :=
  map_sum (IsLinearMap.mk' (fun b => F R a b c d) ⟨fun x y => F_add2 R a x y c d, fun t x => F_smul2 R t a x c d⟩) b s
lemma F_sum3 {ι : Type} (s : Finset ι) (a b d : Fin 16 → ℝ) (c : ι → Fin 16 → ℝ) :
    F R a b (∑ j ∈ s, c j) d = ∑ j ∈ s, F R a b (c j) d :=
  map_sum (IsLinearMap.mk' (fun c => F R a b c d) ⟨fun x y => F_add3 R a b x y d, fun t x => F_smul3 R t a b x d⟩) c s

/-- The tensor in an orthonormal frame. -/
def Fr (Q : Matrix (Fin 16) I2 ℝ) (a b c d : I2) : ℝ := F R (Qᵀ a) (Qᵀ b) (Qᵀ c) (Qᵀ d)

lemma Jac_Fr (Q : Matrix (Fin 16) I2 ℝ) (u : I2 → ℝ) : Jac (Fr R Q) u = Qᵀ * Jac R (Q *ᵥ u) * Q := by
  ext l i
  have e : (Qᵀ * Jac R (Q *ᵥ u) * Q) l i = Qᵀ l ⬝ᵥ (Jac R (Q *ᵥ u) *ᵥ Qᵀ i) := by
    rw [Matrix.mul_assoc]; rfl
  have q : Q *ᵥ u = ∑ j, u j • Qᵀ j := by
    ext a; simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e, ← F_jac]
  nth_rewrite 1 [q]
  rw [q, F_sum2]
  simp only [Jac, of_apply, Fr, F_smul2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F_sum3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [F_smul3]; ring

variable {R}

lemma frame_ext (e : Fin 5 → Fin 16 → ℝ) (he : ∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) :
    ∃ Q : Matrix (Fin 16) I2 ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ ∀ i, Qᵀ (.inl i) = e i := by
  obtain ⟨v, hv⟩ : ∃ v : I2 → EuclideanSpace ℝ (Fin 16), v = fun a => Sum.elim (fun i => WithLp.toLp 2 (e i)) (fun _ => 0) a := ⟨_, rfl⟩
  have ho : Orthonormal ℝ ((Set.range (Sum.inl : Fin 5 → I2)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    have := he j i
    rw [hv]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Set.domRestrict_apply, Sum.elim_inl, dotProduct, star_trivial, Subtype.mk.injEq, Sum.inl.injEq]
    rw [this]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (Ne.symm hij), if_neg]
      exact fun h => hij (Sum.inl_injective (congrArg Subtype.val h))
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp [I2])
  have q1 : (Matrix.of fun s a => (b a).ofLp s : Matrix (Fin 16) I2 ℝ)ᵀ * (Matrix.of fun s a => (b a).ofLp s) = 1 := by
    ext r t
    have h := orthonormal_iff_ite.1 b.orthonormal t r
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [mul_apply, one_apply]
    simp only [of_apply, transpose_apply]
    simp only [dotProduct, star_trivial] at h
    rw [h]; simp [eq_comm]
  refine ⟨_, q1, (Matrix.mul_eq_one_comm_of_card_eq I2 (Fin 16) ℝ (by simp)).1 q1, fun i => ?_⟩
  ext s
  rw [transpose_apply, of_apply, hb (.inl i) ⟨i, rfl⟩, hv]
  rfl


theorem leaf5 (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (hP : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → Jac R u * Jac R u = Jac R u ∧ (Jac R u).trace = 7)
    (hc : ∃ e : Fin 5 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ i j, i ≠ j → (Jac R (e i)).mulVec (e j) = e j) :
    ∃ e : Fin 6 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ i j, i ≠ j → (Jac R (e i)).mulVec (e j) = e j := by
  obtain ⟨e, he, hce⟩ := hc
  obtain ⟨Q, q1, q2, qe⟩ := frame_ext e he
  have hsq := homog (R := R) fun u hu => (hP u hu).1
  have dq : ∀ u v : I2 → ℝ, (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, q1, one_mulVec]
  have D : Dat (Fr R Q) := by
    refine ⟨fun i j k l => F_n1 r1 _ _ _ _, fun i j k l => F_n2 r1 r2 _ _ _ _, fun i j k l => F_cyc r3 _ _ _ _,
      fun u => ?_, fun u => ?_⟩
    · rw [Jac_Fr]
      calc _ = Qᵀ * Jac R (Q *ᵥ u) * (Q * Qᵀ) * Jac R (Q *ᵥ u) * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * (Jac R (Q *ᵥ u) * Jac R (Q *ᵥ u)) * Q := by rw [q2]; simp only [Matrix.mul_assoc, Matrix.one_mul]
        _ = _ := by rw [hsq, dq, Matrix.mul_smul, Matrix.smul_mul]
    · rw [Jac_Fr, Matrix.trace_mul_comm, ← Matrix.mul_assoc, q2, Matrix.one_mul, trh (fun u hu => (hP u hu).2), dq]
  have C : Clq (Fr R Q) Sum.inl := by
    intro i j hij
    change F R (Qᵀ (.inl j)) (Qᵀ (.inl i)) (Qᵀ (.inl i)) (Qᵀ (.inl j)) = 1
    rw [F_jac, qe, qe, hce i j hij]
    have := he j j
    rw [if_pos rfl] at this
    exact this
  obtain ⟨p, pp, hp⟩ := eighth D C
  have Qe : ∀ i, Q *ᵥ Pi.single (.inl i) 1 = e i := by
    intro i; rw [← qe]; ext a; simp
  obtain ⟨w, hw⟩ : ∃ w, w = Q *ᵥ (Sum.elim 0 p : I2 → ℝ) := ⟨_, rfl⟩
  have ww : w ⬝ᵥ w = 1 := by
    rw [hw, dq, ← pp]; simp [dotProduct, Fintype.sum_sum_type]
  have we : ∀ i, w ⬝ᵥ e i = 0 := by
    intro i; rw [hw, ← Qe, dq]; simp
  have J1 : ∀ i, Jac R (e i) *ᵥ w = w := by
    intro i
    have a : Jac (Fr R Q) (Pi.single (.inl i) 1) *ᵥ (Sum.elim 0 p : I2 → ℝ) = (Sum.elim 0 p : I2 → ℝ) := by
      ext l
      rcases l with l | l
      · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Js, z3' D C, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
        simp
      · have := congrFun (hp i) l
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, Js, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero, zero_add]
        exact this
    rw [Jac_Fr, Qe] at a
    have b := congrArg (fun x => Q *ᵥ x) a
    beta_reduce at b
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q2, Matrix.one_mul, ← mulVec_mulVec, ← hw] at b
    exact b
  have J2 : ∀ i, Jac R w *ᵥ e i = e i := by
    intro i
    have ei : e i ⬝ᵥ e i = 1 := by have := he i i; rw [if_pos rfl] at this; exact this
    have f : e i ⬝ᵥ (Jac R w *ᵥ e i) = 1 := by
      rw [← F_jac, F_flip r1 r2, F_jac, J1, ww]
    have sy : ∀ x y, y ⬝ᵥ (Jac R w *ᵥ x) = x ⬝ᵥ (Jac R w *ᵥ y) := by
      intro x y
      rw [← F_jac, ← F_jac, F_pair r1 r2 r3, F_flip r1 r2]
    have g : (Jac R w *ᵥ e i) ⬝ᵥ (Jac R w *ᵥ e i) = 1 := by
      rw [sy, mulVec_mulVec, (hP w ww).1, f]
    have z : (Jac R w *ᵥ e i - e i) ⬝ᵥ (Jac R w *ᵥ e i - e i) = 0 := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, g, f, ei, dotProduct_comm (Jac R w *ᵥ e i), f]; ring
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 z)
  refine ⟨Fin.cons w e, fun i j => ?_, fun i j => ?_⟩
  · change (Fin.cons w e : Fin 6 → Fin 16 → ℝ) i ⬝ᵥ (Fin.cons w e : Fin 6 → Fin 16 → ℝ) j = _
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simpa using ww
    · rw [Fin.cons_zero, Fin.cons_succ, we, if_neg (Ne.symm (Fin.succ_ne_zero j))]
    · rw [Fin.cons_zero, Fin.cons_succ, dotProduct_comm, we, if_neg (Fin.succ_ne_zero i)]
    · rw [Fin.cons_succ, Fin.cons_succ]
      simp only [Fin.succ_inj]; exact he i j
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro h; exact absurd rfl h
    · intro _; rw [Fin.cons_zero, Fin.cons_succ]; exact J2 j
    · intro _; rw [Fin.cons_zero, Fin.cons_succ]; exact J1 i
    · intro h; rw [Fin.cons_succ, Fin.cons_succ]; exact hce i j (fun e => h (by rw [e]))
end transport

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro R r1 r2 r3 hP hc
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.leaf5 r1 r2 r3 hP hc
