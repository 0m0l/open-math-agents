import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-
A clique of six vectors extends to a clique of seven vectors.

On the complement V of dimension ten, each J(w), w in the span W of the clique, is a projection P(w) of
rank two. For orthonormal w, x in W let T(w, x) y be the polar operator of w and y at x.
* T - T^t is skew and its kernel is the intersection of the images of P(w) and P(x). If the two
  projections commute, then the images are equal or orthogonal, because a skew matrix of size ten has no
  kernel of dimension one.
* On each circle in W orthogonal to w there is a point x such that P(x) commutes with P(w): the
  obstruction is an odd cubic function on the circle.
* One w with two orthogonal partners gives two anticommuting complex structures on R^10. This is
  impossible, because four does not divide ten.
* So all P(w) have the same image, and a unit vector of this image extends the clique.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4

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
abbrev M0 := Matrix (Fin 10) (Fin 10) ℝ
abbrev V0 := Fin 10 → ℝ

lemma vm (a b v : V0) : vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i; simp only [vecMulVec, mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma vv (a b c d : V0) : vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext i j; simp only [vecMulVec, mul_apply, dotProduct, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma sd {M : M0} (h : Mᵀ = M) (a b : V0) : (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (M *ᵥ b) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h]

lemma rank_one {P : M0} (h1 : Pᵀ = P) (h2 : P * P = P) (h3 : P.trace = 1) :
    ∃ p : V0, p ⬝ᵥ p = 1 ∧ P = vecMulVec p p := by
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
  obtain ⟨p, hp⟩ : ∃ p : V0, p = r⁻¹ • (fun l => P l i) := ⟨_, rfl⟩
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


lemma quat {C D : M0} (h1 : C * C = -1) (h2 : D * D = -1) (h3 : C * D = -(D * C)) : False := by
  have t : ∀ A B : M0, Matrix.toLin' A * Matrix.toLin' B = Matrix.toLin' (A * B) := fun A B => (Matrix.toLin'_mul A B).symm
  have := four (V := V0) (Matrix.toLin' C) (Matrix.toLin' D)
    (by rw [t, h1, map_neg, Matrix.toLin'_one]; rfl) (by rw [t, h2, map_neg, Matrix.toLin'_one]; rfl)
    (by rw [t, t, h3, map_neg])
  rw [Module.finrank_fin_fun] at this
  omega

lemma zero_of {A : M0} (h : Aᵀ * A = 0) : A = 0 := by
  have := (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := A)).1
    (by rw [conjTranspose_eq_transpose_of_trivial, h, trace_zero])
  exact this

lemma proj0 {A : M0} (h : Aᵀ = A) (h1 : A * A = A) (h2 : A.trace = 0) : A = 0 := by
  have := (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := A)).1
    (by rw [conjTranspose_eq_transpose_of_trivial, h, h1, h2])
  exact this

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
end alg

section fam
abbrev W6 := Fin 6 → ℝ

/-- The operators of a clique of six vectors on the complement, for all vectors of its span. -/
structure Fam (P : W6 → M0) (T B : W6 → W6 → M0) : Prop where
  ps : ∀ w, (P w)ᵀ = P w
  pp : ∀ w, P w * P w = (w ⬝ᵥ w) • P w
  pt : ∀ w, (P w).trace = 2 * (w ⬝ᵥ w)
  bs : ∀ w x, (B w x)ᵀ = B w x
  pe : ∀ (a b : ℝ) w x, P (a • w + b • x) = (a * a) • P w + (a * b) • B w x + (b * b) • P x
  tl : ∀ w (a b : ℝ) x y, T w (a • x + b • y) = a • T w x + b • T w y
  bl : ∀ w (a b : ℝ) x y, B w (a • x + b • y) = a • B w x + b • B w y
  ts : ∀ w x, T w x + (T w x)ᵀ = -B w x
  tt : ∀ w x, (T w x)ᵀ = T x w
  tk : ∀ w x, w ⬝ᵥ w = 1 → w ⬝ᵥ x = 0 → P w * T w x = 0
  tn : ∀ w x, w ⬝ᵥ w = 1 → w ⬝ᵥ x = 0 → (T w x)ᵀ * T w x = (x ⬝ᵥ x) • (1 : M0) - P x

variable {P : W6 → M0} {T B : W6 → W6 → M0}

lemma dcomb (a b c d : ℝ) (w x y z : W6) : (a • w + b • x) ⬝ᵥ (c • y + d • z) =
    a * c * (w ⬝ᵥ y) + a * d * (w ⬝ᵥ z) + b * c * (x ⬝ᵥ y) + b * d * (x ⬝ᵥ z) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

lemma dcomb1 (c d : ℝ) (w y z : W6) : w ⬝ᵥ (c • y + d • z) = c * (w ⬝ᵥ y) + d * (w ⬝ᵥ z) := by
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]

lemma sqx (A C D : M0) (t : ℝ) : (A + t • C + (t * t) • D) * (A + t • C + (t * t) • D) =
      A * A + t • (A * C + C * A) + (t * t) • (C * C + A * D + D * A) + (t * t * t) • (D * C + C * D) +
        (t * t * t * t) • (D * D) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  module

lemma Fam.pol (h : Fam P T B) {w x : W6} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (wx : w ⬝ᵥ x = 0) :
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

lemma Fam.unit (h : Fam P T B) {w : W6} (ww : w ⬝ᵥ w = 1) : P w * P w = P w ∧ (P w).trace = 2 := by
  constructor
  · rw [h.pp, ww, one_smul]
  · rw [h.pt, ww, mul_one]

lemma Fam.symm0 (h : Fam P T B) {w x : W6} (e : P w * P x = 0) : P x * P w = 0 := by
  have := congrArg transpose e
  rwa [transpose_mul, h.ps, h.ps, transpose_zero] at this

lemma expand3 (A X Y M N C : M0) :
    (A + X + Y + (M + C + N)) * (A + X + Y + (M + C + N)) - (A + X - Y + (M - C + N)) * (A + X - Y + (M - C + N))
      - (A - X + Y + (M - C + N)) * (A - X + Y + (M - C + N)) + (A - X - Y + (M + C + N)) * (A - X - Y + (M + C + N)) =
    (4 : ℝ) • (X * Y + Y * X + A * C + C * A + (M * C + C * M) + (N * C + C * N)) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
  module

lemma Fam.tri (h : Fam P T B) {w x y : W6} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (yy : y ⬝ᵥ y = 1)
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

/-- No vector has two orthogonal partners. -/
lemma Fam.triple (h : Fam P T B) {w x y : W6} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (yy : y ⬝ᵥ y = 1)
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
lemma Fam.circle (h : Fam P T B) {w x y : W6} (ww : w ⬝ᵥ w = 1) (xx : x ⬝ᵥ x = 1) (yy : y ⬝ᵥ y = 1)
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

lemma idx0 : ∀ i j : Fin 6, i ≠ j → ∃ k l m n : Fin 6, [i, j, k, l, m, n].Nodup := by decide +kernel

lemma idx (i j : Fin 6) (h : i ≠ j) : ∃ k l m n : Fin 6, i ≠ k ∧ i ≠ l ∧ i ≠ m ∧ i ≠ n ∧ j ≠ k ∧ j ≠ l ∧ j ≠ m ∧ j ≠ n ∧
    k ≠ l ∧ k ≠ m ∧ k ≠ n ∧ l ≠ m ∧ l ≠ n ∧ m ≠ n := by
  obtain ⟨k, l, m, n, hn⟩ := idx0 i j h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  exact ⟨k, l, m, n, by tauto⟩

/-- All images are equal. -/
theorem Fam.const (h : Fam P T B) (e : Fin 6 → W6) (o : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) (i j : Fin 6) :
    P (e i) = P (e j) := by
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨k, l, m, n, ik, il, im, ino, jk, jl, jm, jn, kl, km, kn, lm, ln, mn⟩ := idx i j hij
  have o1 : ∀ i, e i ⬝ᵥ e i = 1 := fun i => by rw [o, if_pos rfl]
  have o0 : ∀ {i j}, i ≠ j → e i ⬝ᵥ e j = 0 := fun h => by rw [o, if_neg h]
  obtain ⟨c, s, cs, hv⟩ := h.circle (o1 i) (o1 k) (o1 l) (o0 ik) (o0 il) (o0 kl)
  obtain ⟨c', s', cs', hv'⟩ := h.circle (o1 i) (o1 m) (o1 n) (o0 im) (o0 ino) (o0 mn)
  obtain ⟨v, ev⟩ : ∃ v, v = c • e k + s • e l := ⟨_, rfl⟩
  obtain ⟨v', ev'⟩ : ∃ v', v' = c' • e m + s' • e n := ⟨_, rfl⟩
  have v1 : v ⬝ᵥ v = 1 := by rw [ev, dcomb, o1, o1, o0 kl, o0 (Ne.symm kl)]; linarith
  have v1' : v' ⬝ᵥ v' = 1 := by rw [ev', dcomb, o1, o1, o0 mn, o0 (Ne.symm mn)]; linarith
  have vv' : v ⬝ᵥ v' = 0 := by rw [ev, ev', dcomb, o0 km, o0 kn, o0 lm, o0 ln]; ring
  have iv : e i ⬝ᵥ v = 0 := by rw [ev, dcomb1, o0 ik, o0 il]; ring
  have iv' : e i ⬝ᵥ v' = 0 := by rw [ev', dcomb1, o0 im, o0 ino]; ring
  have jv : e j ⬝ᵥ v = 0 := by rw [ev, dcomb1, o0 jk, o0 jl]; ring
  have jv' : e j ⬝ᵥ v' = 0 := by rw [ev', dcomb1, o0 jm, o0 jn]; ring
  have cc : ∀ {a b : W6}, a ⬝ᵥ b = 0 → b ⬝ᵥ a = 0 := fun h => by rw [dotProduct_comm]; exact h
  rw [← ev] at hv
  rw [← ev'] at hv'
  have eq2 : P (e i) = P v ∧ P (e i) = P v' := by
    rcases hv with hv | hv <;> rcases hv' with hv' | hv'
    · exact ⟨hv, hv'⟩
    · exact (h.triple v1' (o1 i) v1 (cc iv') (cc vv') iv (h.symm0 hv') (h.symm0 (by rw [← hv]; exact hv'))).elim
    · exact (h.triple v1 (o1 i) v1' (cc iv) vv' iv' (h.symm0 hv) (h.symm0 (by rw [← hv']; exact hv))).elim
    · exact (h.triple (o1 i) v1 v1' iv iv' vv' hv hv').elim
  obtain ⟨a, b, ab, hz⟩ := h.circle (o1 j) v1 v1' jv jv' vv'
  have B0 : B v v' = 0 := by
    have q := (h.pol v1 v1' vv').2
    rw [← eq2.1, ← eq2.2, (h.unit (o1 i)).1] at q
    apply zero_of
    rw [h.bs]
    linear_combination (norm := module) q
  have z : P (a • v + b • v') = P (e i) := by
    rw [h.pe, B0, ← eq2.1, ← eq2.2, smul_zero, add_zero, ← add_smul, ab, one_smul]
  rw [z] at hz
  rcases hz with hz | hz
  · exact hz.symm
  · exact (h.triple (o1 j) v1 v1' jv jv' vv' (by rw [← eq2.1]; exact hz) (by rw [← eq2.2]; exact hz)).elim
end fam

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
variable {R : (Fin 6 ⊕ Fin 10) → (Fin 6 ⊕ Fin 10) → (Fin 6 ⊕ Fin 10) → (Fin 6 ⊕ Fin 10) → ℝ}

abbrev I2 := Fin 6 ⊕ Fin 10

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

def Clq (R : I2 → I2 → I2 → I2 → ℝ) (g : Fin 6 → I2) : Prop :=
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
lemma cst3 (h : Dat R) {g : Fin 6 → I2} (hg : Function.Injective g) (c : Clq R g) (i j k : Fin 6) (l : I2) :
    R (g i) (g j) (g k) l = (if l = g i ∧ j = k then 1 else 0) - (if l = g j ∧ i = k then 1 else 0) := by
  have S : ∀ k i j : Fin 6, R (g k) (g i) (g j) l + R (g k) (g j) (g i) l =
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
variable {R : I2 → I2 → I2 → I2 → ℝ}

def Pp (R : I2 → I2 → I2 → I2 → ℝ) (i : Fin 6) : M0 := Matrix.of fun q p => R (.inr p) (.inl i) (.inl i) (.inr q)

lemma z3 (h : Dat R) (c : Clq R Sum.inl) (i j k : Fin 6) (p : Fin 10) : R (.inl i) (.inl j) (.inl k) (.inr p) = 0 := by
  rw [cst3 h Sum.inl_injective c]; simp
lemma z3' (h : Dat R) (c : Clq R Sum.inl) (i j k : Fin 6) (p : Fin 10) : R (.inr p) (.inl i) (.inl j) (.inl k) = 0 := by
  rw [h.pair, h.r2, z3 h c, neg_zero]
lemma z3'' (h : Dat R) (c : Clq R Sum.inl) (i j k : Fin 6) (p : Fin 10) : R (.inl i) (.inr p) (.inl j) (.inl k) = 0 := by
  rw [h.r1, z3' h c, neg_zero]
lemma z3b (h : Dat R) (c : Clq R Sum.inl) (i j k : Fin 6) (p : Fin 10) : R (.inl i) (.inl j) (.inr p) (.inl k) = 0 := by
  rw [h.r2, z3 h c, neg_zero]

abbrev Ew (w : W6) : I2 → ℝ := Sum.elim w 0
abbrev Ey (y : V0) : I2 → ℝ := Sum.elim 0 y

def PW (R : I2 → I2 → I2 → I2 → ℝ) (w : W6) : M0 :=
  Matrix.of fun q p => ∑ j, ∑ k, w j * w k * R (.inr p) (.inl j) (.inl k) (.inr q)
def BW (R : I2 → I2 → I2 → I2 → ℝ) (w x : W6) : M0 :=
  Matrix.of fun q p => ∑ j, ∑ k, (w j * x k + x j * w k) * R (.inr p) (.inl j) (.inl k) (.inr q)
def TW (R : I2 → I2 → I2 → I2 → ℝ) (w x : W6) : M0 :=
  Matrix.of fun q p => ∑ i, ∑ j, x i * w j * (R (.inl i) (.inl j) (.inr p) (.inr q) + R (.inl i) (.inr p) (.inl j) (.inr q))

lemma J_rr (w : W6) (q p : Fin 10) : Jac R (Ew w) (.inr q) (.inr p) = PW R w q p := by
  simp [Jac, PW, Fintype.sum_sum_type]

lemma J_rl (h : Dat R) (c : Clq R Sum.inl) (w : W6) (q : Fin 10) (i : Fin 6) :
    Jac R (Ew w) (.inr q) (.inl i) = 0 ∧ Jac R (Ew w) (.inl i) (.inr q) = 0 := by
  constructor
  · simp [Jac, Fintype.sum_sum_type, z3 h c]
  · simp [Jac, Fintype.sum_sum_type, z3' h c]

lemma J_ll (h : Dat R) (c : Clq R Sum.inl) (w : W6) (l i : Fin 6) :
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

lemma PW_symm (h : Dat R) (w : W6) : (PW R w)ᵀ = PW R w := by
  ext q p
  simp only [PW, transpose_apply, of_apply]
  exact ss (m := 0) _ _ fun j k => by rw [swp h]; ring

lemma BW_symm (h : Dat R) (w x : W6) : (BW R w x)ᵀ = BW R w x := by
  ext q p
  simp only [BW, transpose_apply, of_apply]
  exact ss (m := 0) _ _ fun j k => by rw [swp h]; ring

lemma PW_sq (h : Dat R) (c : Clq R Sum.inl) (w : W6) : PW R w * PW R w = (w ⬝ᵥ w) • PW R w := by
  ext q p
  have := congrFun (congrFun (h.sq (Ew w)) (.inr q)) (.inr p)
  have o : Ew w ⬝ᵥ Ew w = w ⬝ᵥ w := by simp [dotProduct, Fintype.sum_sum_type]
  rw [o, mul_apply, Fintype.sum_sum_type] at this
  simp only [(J_rl h c w _ _).1, zero_mul, Finset.sum_const_zero, zero_add, J_rr, Matrix.smul_apply] at this
  rw [mul_apply, Matrix.smul_apply]; exact this

lemma PW_tr (h : Dat R) (c : Clq R Sum.inl) (w : W6) : (PW R w).trace = 2 * (w ⬝ᵥ w) := by
  have t := h.tr (Ew w)
  have o : Ew w ⬝ᵥ Ew w = w ⬝ᵥ w := by simp [dotProduct, Fintype.sum_sum_type]
  rw [Matrix.trace, Fintype.sum_sum_type, o] at t
  simp only [diag, J_ll h c, J_rr, if_true, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at t
  have e : (PW R w).trace = ∑ x : Fin 10, PW R w x x := rfl
  have e2 : w ⬝ᵥ w = ∑ i, w i * w i := rfl
  rw [e]; rw [← e2] at t; push_cast at t; linarith

lemma Pol_l (w : W6) (y : V0) (l : I2) (i : Fin 6) :
    Pol R (Ew w) (Ey y) l (.inl i) = ∑ j, ∑ p, w j * y p * (R (.inl i) (.inl j) (.inr p) l + R (.inl i) (.inr p) (.inl j) l) := by
  have : Pol R (Ew w) (Ey y) l (.inl i) = ∑ j, ∑ p, w j * y p * R (.inl i) (.inl j) (.inr p) l +
      ∑ p, ∑ j, y p * w j * R (.inl i) (.inr p) (.inl j) l := by
    simp [Pol, Fintype.sum_sum_type]
  rw [this, Finset.sum_comm (f := fun p j => y p * w j * R (.inl i) (.inr p) (.inl j) l), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

lemma TW_eq (w x : W6) (y : V0) (q : Fin 10) :
    (Pol R (Ew w) (Ey y) *ᵥ Ew x) (.inr q) = (TW R w x *ᵥ y) q := by
  have a : (Pol R (Ew w) (Ey y) *ᵥ Ew x) (.inr q) = ∑ i, Pol R (Ew w) (Ey y) (.inr q) (.inl i) * x i := by
    simp [mulVec, dotProduct, Fintype.sum_sum_type]
  rw [a]
  simp only [mulVec, dotProduct, TW, of_apply, Pol_l, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 10)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring

lemma TW_z (h : Dat R) (c : Clq R Sum.inl) (w x : W6) (y : V0) (l : Fin 6) :
    (Pol R (Ew w) (Ey y) *ᵥ Ew x) (.inl l) = 0 := by
  have a : (Pol R (Ew w) (Ey y) *ᵥ Ew x) (.inl l) = ∑ i, Pol R (Ew w) (Ey y) (.inl l) (.inl i) * x i := by
    simp [mulVec, dotProduct, Fintype.sum_sum_type]
  rw [a]
  simp only [Pol_l, z3b h c, z3'' h c]
  simp

/-- The image of the vector x under the polar operator. -/
lemma TW_vec (h : Dat R) (c : Clq R Sum.inl) (w x : W6) (y : V0) :
    Pol R (Ew w) (Ey y) *ᵥ Ew x = Ey (TW R w x *ᵥ y) := by
  ext l
  rcases l with l | l
  · rw [TW_z h c]; rfl
  · rw [TW_eq]; rfl

lemma PW_vec (h : Dat R) (c : Clq R Sum.inl) (w : W6) (y : V0) : Jac R (Ew w) *ᵥ Ey y = Ey (PW R w *ᵥ y) := by
  ext l
  rcases l with l | l
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, (J_rl h c w _ _).2]; simp
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, J_rr]; simp; rfl

lemma fixv (h : Dat R) (c : Clq R Sum.inl) {w x : W6} (ww : w ⬝ᵥ w = 1) (wx : w ⬝ᵥ x = 0) : Jac R (Ew w) *ᵥ Ew x = Ew x := by
  ext l
  have ww' : ∑ i, w i * w i = 1 := ww
  rcases l with l | l
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, J_ll h c, ww', Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have : ∑ i, w l * w i * x i = w l * (w ⬝ᵥ x) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, wx]; ring
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, (J_rl h c w _ _).1]; simp

lemma Ey_inj {y z : V0} (e : Ey y = Ey z) : y = z := by
  ext q; exact congrFun e (.inr q)

lemma Ey_dot (y z : V0) : Ey y ⬝ᵥ Ey z = y ⬝ᵥ z := by simp [dotProduct, Fintype.sum_sum_type]
lemma Ew_dot (y z : W6) : Ew y ⬝ᵥ Ew z = y ⬝ᵥ z := by simp [dotProduct, Fintype.sum_sum_type]
lemma Ewy_dot (y : W6) (z : V0) : Ew y ⬝ᵥ Ey z = 0 := by simp [dotProduct, Fintype.sum_sum_type]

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

lemma JW (h : Dat R) (x : W6) (y : V0) : Ew x ⬝ᵥ (Jac R (Ey y) *ᵥ Ew x) = y ⬝ᵥ (PW R x *ᵥ y) := by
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
          rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 10)))]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ q, ∑ l, ∑ i, ∑ p, x l * x i * y p * y q * R (.inl i) (.inr p) (.inr q) (.inl l) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun q _ => by
          calc _ = ∑ l, ∑ p, ∑ i, x l * x i * y p * y q * R (.inl i) (.inr p) (.inr q) (.inl l) :=
                Finset.sum_congr rfl fun l _ => Finset.sum_comm
            _ = ∑ p, ∑ l, ∑ i, x l * x i * y p * y q * R (.inl i) (.inr p) (.inr q) (.inl l) := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_comm

lemma sym_zero {M : M0} (h : Mᵀ = M) (q : ∀ y, y ⬝ᵥ (M *ᵥ y) = 0) : M = 0 := by
  ext i j
  have s : ∀ a b, (Pi.single a (1 : ℝ) : V0) ⬝ᵥ (M *ᵥ Pi.single b 1) = M a b := by intro a b; simp
  have a := q (Pi.single i 1 + Pi.single j 1)
  have b := q (Pi.single i 1)
  have d := q (Pi.single j 1)
  simp only [mulVec_add, add_dotProduct, dotProduct_add, s] at a b d
  have : M j i = M i j := congrFun (congrFun h i) j
  rw [Matrix.zero_apply]; linarith

lemma vec_zero {M : M0} (q : ∀ y, M *ᵥ y = 0) : M = 0 := by
  ext i j
  have := congrFun (q (Pi.single j 1)) i
  simpa using this

theorem fam (h : Dat R) (c : Clq R Sum.inl) : Fam (PW R) (TW R) (BW R) := by
  have key : ∀ w x : W6, w ⬝ᵥ w = 1 → w ⬝ᵥ x = 0 → ∀ y, PW R w *ᵥ (TW R w x *ᵥ y) = 0 ∧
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

/-- Six vectors of a clique always have a seventh one. -/
lemma eighth (h : Dat R) (c : Clq R Sum.inl) : ∃ p : V0, p ⬝ᵥ p = 1 ∧ ∀ i, Pp R i *ᵥ p = p := by
  have F := fam h c
  have o : ∀ i j : Fin 6, (Pi.single i (1 : ℝ) : W6) ⬝ᵥ Pi.single j 1 = if i = j then 1 else 0 := by
    intro i j; simp [Pi.single_apply, eq_comm]
  have e : ∀ i, Pp R i = PW R (Pi.single i 1) := by
    intro i; ext q p
    simp only [Pp, PW, of_apply]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i] <;> simp +contextual [Pi.single_apply]
  obtain ⟨p0, tr⟩ := F.unit (w := Pi.single 0 1) (by rw [o, if_pos rfl])
  obtain ⟨i, hi⟩ : ∃ i, PW R (Pi.single 0 1) i i ≠ 0 := by
    by_contra hn
    push Not at hn
    rw [Matrix.trace] at tr
    simp [hn] at tr
  have n0 : PW R (Pi.single 0 1) *ᵥ Pi.single i 1 ≠ 0 := by
    intro e; apply hi; have := congrFun e i; simpa using this
  obtain ⟨u, hu⟩ : ∃ u, u = PW R (Pi.single 0 1) *ᵥ Pi.single i 1 := ⟨_, rfl⟩
  rw [← hu] at n0
  have Pu : PW R (Pi.single 0 1) *ᵥ u = u := by rw [hu, mulVec_mulVec, p0]
  have pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    (fun e => n0 (dotProduct_self_eq_zero.1 e.symm))
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (u ⬝ᵥ u) := ⟨_, rfl⟩
  have r0 : 0 < r := hr ▸ Real.sqrt_pos.2 pos
  have rr : r * r = u ⬝ᵥ u := hr ▸ Real.mul_self_sqrt pos.le
  refine ⟨r⁻¹ • u, ?_, fun j => by rw [e, F.const (fun i => Pi.single i 1) o j 0, mulVec_smul, Pu]⟩
  rw [smul_dotProduct, dotProduct_smul, ← rr, smul_eq_mul, smul_eq_mul]; field_simp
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

lemma frame_ext (e : Fin 6 → Fin 16 → ℝ) (he : ∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) :
    ∃ Q : Matrix (Fin 16) I2 ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ ∀ i, Qᵀ (.inl i) = e i := by
  obtain ⟨v, hv⟩ : ∃ v : I2 → EuclideanSpace ℝ (Fin 16), v = fun a => Sum.elim (fun i => WithLp.toLp 2 (e i)) (fun _ => 0) a := ⟨_, rfl⟩
  have ho : Orthonormal ℝ ((Set.range (Sum.inl : Fin 6 → I2)).domRestrict v) := by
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


theorem leaf6 (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (hP : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → Jac R u * Jac R u = Jac R u ∧ (Jac R u).trace = 7)
    (hc : ∃ e : Fin 6 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ i j, i ≠ j → (Jac R (e i)).mulVec (e j) = e j) :
    ∃ e : Fin 7 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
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
  · change (Fin.cons w e : Fin 7 → Fin 16 → ℝ) i ⬝ᵥ (Fin.cons w e : Fin 7 → Fin 16 → ℝ) j = _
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro R r1 r2 r3 hP hc
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4.leaf6 r1 r2 r3 hP hc
