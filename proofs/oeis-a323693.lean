import OMAStatements.S_oeis_a323693
import Mathlib

/-!
# Proof of OEIS A323693

We construct integer power series `E, O : PowerSeries ℤ` recursively from the algebraic
differential system for `A(X) = E(2 X^2) + 2 X O(2 X^2)` solving
`(A - X A')^3 (A - 1) = X A^2 (2 A^2 - X A A' - X^2 A'^2 + X^2 A A'')`.
Reducing modulo `2` in `(ZMod 2)⟦X⟧` yields `π O = π E` and `(1 - X) * π E = 1`, proving every
coefficient of `E` and `O` is odd, so `a_ode n = 2 ^ ((n + 1) / 2) * odd`.
Setting `H = X * A⁻¹` and `G = H.substInvOfIsUnit`, the ODE implies
`G = X + (1 / 2) * (X d/dX)^2 (G^2)`. A direct power-series Lagrange-Burmann identity then gives
`[X^n] A^(n+1) = (n+1)^2 * [X^(n-1)] A^(n+1)`, and uniqueness of `IsA323693` concludes `a = a_ode`.
-/

namespace OMA.A323693Proof

open OMA.S_oeis_a323693
open PowerSeries
open scoped PowerSeries

/-! ### Part 1: Pairing arithmetic over `ℤ⟦X⟧` -/

private noncomputable def dxZ (f : ℤ⟦X⟧) : ℤ⟦X⟧ := X * d⁄dX ℤ f

private lemma a3 (f : ℤ⟦X⟧) (n : ℕ) :
    coeff n (dxZ f) = (n : ℤ) * coeff n f := by
  cases n with
  | zero => simp [dxZ]
  | succ n =>
    simp [dxZ, coeff_succ_X_mul, coeff_derivative]
    ring

private noncomputable def u (a b : ℤ⟦X⟧ × ℤ⟦X⟧) : ℤ⟦X⟧ × ℤ⟦X⟧ :=
  (a.1 * b.1 + 2 * X * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private noncomputable def b4 (a b : ℤ⟦X⟧ × ℤ⟦X⟧) : ℤ⟦X⟧ × ℤ⟦X⟧ :=
  (a.1 + b.1, a.2 + b.2)

private noncomputable def a0 (a b : ℤ⟦X⟧ × ℤ⟦X⟧) : ℤ⟦X⟧ × ℤ⟦X⟧ :=
  (a.1 - b.1, a.2 - b.2)

private noncomputable def a4 (c : ℤ) (a : ℤ⟦X⟧ × ℤ⟦X⟧) : ℤ⟦X⟧ × ℤ⟦X⟧ :=
  (C c * a.1, C c * a.2)

private noncomputable def S (e o : ℤ⟦X⟧) : ℤ⟦X⟧ × ℤ⟦X⟧ :=
  (2 * dxZ e, o + 2 * dxZ o)

private noncomputable def K (e o : ℤ⟦X⟧) : ℤ⟦X⟧ × ℤ⟦X⟧ :=
  (4 * dxZ (dxZ e) - 2 * dxZ e, 4 * dxZ (dxZ o) + 2 * dxZ o)

private noncomputable def bEO (e o : ℤ⟦X⟧) : ℤ⟦X⟧ × ℤ⟦X⟧ :=
  a0 (e, o) (S e o)

private noncomputable def t (e o : ℤ⟦X⟧) : ℤ⟦X⟧ × ℤ⟦X⟧ :=
  let b := bEO e o
  u (u b b) b

private noncomputable def B (e o : ℤ⟦X⟧) : ℤ⟦X⟧ × ℤ⟦X⟧ :=
  u (t e o) (e - 1, o)

private noncomputable def M (e o : ℤ⟦X⟧) : ℤ⟦X⟧ × ℤ⟦X⟧ :=
  u (e, o) (e, o)

private noncomputable def x (e o : ℤ⟦X⟧) : ℤ⟦X⟧ × ℤ⟦X⟧ :=
  let a2 := M e o
  let xap := S e o
  let x2app := K e o
  a0 (a0 (b4 (a4 2 a2) (u (e, o) x2app)) (u (e, o) xap)) (u xap xap)

private noncomputable def Y (e o : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  e ^ 2 + 2 * (e * dxZ (dxZ e) - e * dxZ e - dxZ e ^ 2) +
    4 * X * (o * dxZ (dxZ o) - o * dxZ o - dxZ o ^ 2)

private noncomputable def w (e o : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  (M e o).1 * Y e o + X * (M e o).2 * (x e o).2

private lemma c1 (e o : ℤ⟦X⟧) :
    2 * Y e o = (x e o).1 := by
  dsimp only [Y, x, M, S, K, u, b4, a0, a4]
  simp only [map_ofNat]
  ring

private lemma b9 (e o : ℤ⟦X⟧) :
    2 * w e o = (u (M e o) (x e o)).1 := by
  have h0 := c1 e o
  dsimp only [w, u]
  linear_combination (M e o).1 * h0

/-! ### Part 2: Embedding `ℤ⟦X⟧ × ℤ⟦X⟧ → ℚ⟦X⟧` -/

private lemma J : HasSubst (2 * X ^ 2 : ℚ⟦X⟧) :=
  HasSubst.of_constantCoeff_zero' (by simp)

private noncomputable def σ (p : ℤ⟦X⟧) : ℚ⟦X⟧ :=
  (p.map (Int.castRingHom ℚ)).subst (2 * X ^ 2 : ℚ⟦X⟧)

private lemma σ_C (c : ℤ) : σ (C c) = C (c : ℚ) := by
  rw [σ, map_C, subst_C]
  rfl

private lemma σ_X : σ (X : ℤ⟦X⟧) = 2 * X ^ 2 := by
  simp [σ, subst_X J]

private lemma d8 (p q : ℤ⟦X⟧) : σ (p + q) = σ p + σ q := by
  simp only [σ, map_add, ← coe_substAlgHom J]

private lemma e8 (p q : ℤ⟦X⟧) : σ (p - q) = σ p - σ q := by
  simp only [σ, map_sub, ← coe_substAlgHom J]

private lemma b8 (p q : ℤ⟦X⟧) : σ (p * q) = σ p * σ q := by
  simp only [σ, map_mul, ← coe_substAlgHom J]

private lemma c4 (n : ℕ) : σ (n : ℤ⟦X⟧) = (n : ℚ⟦X⟧) := by
  simp only [σ, map_natCast, ← coe_substAlgHom J]

private lemma a6 (p : ℤ⟦X⟧) :
    σ p = ((p.map (Int.castRingHom ℚ)).rescale (2 : ℚ)).subst (X ^ 2 : ℚ⟦X⟧) := by
  dsimp only [σ]
  have h2x : (2 : ℚ) • (X : ℚ⟦X⟧) = C 2 * X := by
    ext n; simp [coeff_C_mul]
  have hs : HasSubst (C (2 : ℚ) * X : ℚ⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [rescale_eq_subst, h2x, subst_comp_subst_apply hs (.X_pow (by norm_num))]
  congr 1
  rw [← coe_substAlgHom (.X_pow (by norm_num)), map_mul, coe_substAlgHom,
    subst_C, subst_X (.X_pow (by norm_num))]
  simp [map_ofNat]

private lemma b6 (p : ℤ⟦X⟧) (k : ℕ) :
    coeff (2 * k) (σ p) = ((coeff k p : ℤ) : ℚ) * 2 ^ k := by
  rw [a6, coeff_subst_X_pow (by norm_num)]
  have hdvd : 2 ∣ 2 * k := ⟨k, rfl⟩
  rw [if_pos hdvd, Nat.mul_div_right k (by norm_num)]
  simp [coeff_rescale, coeff_map, mul_comm]

private lemma Z (p : ℤ⟦X⟧) (k : ℕ) :
    coeff (2 * k + 1) (σ p) = 0 := by
  rw [a6, coeff_subst_X_pow (by norm_num)]
  have hndvd : ¬ (2 ∣ 2 * k + 1) := by omega
  rw [if_neg hndvd]

private noncomputable def l (p q : ℤ⟦X⟧) : ℚ⟦X⟧ :=
  σ p + C 2 * X * σ q

private lemma a9 (p q : ℤ⟦X⟧) (k : ℕ) :
    coeff (2 * k) (l p q) = ((coeff k p : ℤ) : ℚ) * 2 ^ k := by
  rw [l, map_add, b6]
  have h0 : coeff (2 * k) (C 2 * X * σ q) = 0 := by
    rw [show C 2 * X * σ q = X * (C 2 * σ q) by ring]
    cases k with
    | zero => simp [coeff_zero_X_mul]
    | succ k =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, coeff_succ_X_mul, coeff_C_mul,
        Z, mul_zero]
  rw [h0, add_zero]

private lemma d2 (p q : ℤ⟦X⟧) (k : ℕ) :
    coeff (2 * k + 1) (l p q) = ((coeff k q : ℤ) : ℚ) * 2 ^ (k + 1) := by
  rw [l, map_add, Z, zero_add]
  rw [show C 2 * X * σ q = X * (C 2 * σ q) by ring, coeff_succ_X_mul, coeff_C_mul,
    b6]
  ring

private lemma d5 (a1 a2 b1 b2 : ℤ⟦X⟧) :
    l (a1 + b1) (a2 + b2) = l a1 a2 + l b1 b2 := by
  dsimp only [l]
  rw [d8, d8]
  ring

private lemma embed_add (a b : ℤ⟦X⟧ × ℤ⟦X⟧) :
    l (b4 a b).1 (b4 a b).2 = l a.1 a.2 + l b.1 b.2 :=
  d5 a.1 a.2 b.1 b.2

private lemma a5 (a1 a2 b1 b2 : ℤ⟦X⟧) :
    l (a1 - b1) (a2 - b2) = l a1 a2 - l b1 b2 := by
  dsimp only [l]
  rw [e8, e8]
  ring

private lemma embed_sub (a b : ℤ⟦X⟧ × ℤ⟦X⟧) :
    l (a0 a b).1 (a0 a b).2 = l a.1 a.2 - l b.1 b.2 :=
  a5 a.1 a.2 b.1 b.2

private lemma c5 (c : ℤ) (a1 a2 : ℤ⟦X⟧) :
    l (C c * a1) (C c * a2) = C (c : ℚ) * l a1 a2 := by
  dsimp only [l]
  rw [b8, b8, σ_C]
  ring

private lemma embed_smul (c : ℤ) (a : ℤ⟦X⟧ × ℤ⟦X⟧) :
    l (a4 c a).1 (a4 c a).2 = C (c : ℚ) * l a.1 a.2 :=
  c5 c a.1 a.2

private lemma V (a1 a2 b1 b2 : ℤ⟦X⟧) :
    l (a1 * b1 + 2 * X * a2 * b2) (a1 * b2 + a2 * b1) = l a1 a2 * l b1 b2 := by
  dsimp only [l]
  have h2 : σ (2 : ℤ⟦X⟧) = 2 := by simpa using c4 2
  simp only [d8, b8, h2, σ_X, map_ofNat]
  ring

private lemma e9 (a b : ℤ⟦X⟧ × ℤ⟦X⟧) :
    l (u a b).1 (u a b).2 = l a.1 a.2 * l b.1 b.2 :=
  V a.1 a.2 b.1 b.2

private lemma d7 (p : ℤ⟦X⟧) :
    d⁄dX ℚ (σ p) = C 4 * X * σ (d⁄dX ℤ p) := by
  dsimp only [σ]
  rw [derivative_subst J]
  have hd1 : d⁄dX ℚ (p.map (Int.castRingHom ℚ)) = (d⁄dX ℤ p).map (Int.castRingHom ℚ) := by
    ext n
    simp [coeff_derivative]
  have hd2 : d⁄dX ℚ (2 * X ^ 2 : ℚ⟦X⟧) = C 4 * X := by
    have h2 : (2 : ℚ⟦X⟧) * X ^ 2 = C 2 * X ^ 2 := by simp [map_ofNat]
    rw [h2, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_C, mul_zero, add_zero,
      derivative_pow, derivative_X]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, map_ofNat]
    ring
  rw [hd1, hd2]
  change σ (d⁄dX ℤ p) * (C 4 * X) = C 4 * X * σ (d⁄dX ℤ p)
  ring

private noncomputable def dxQ (f : ℚ⟦X⟧) : ℚ⟦X⟧ := X * d⁄dX ℚ f

private lemma c2 (p q : ℤ⟦X⟧) :
    dxQ (l p q) = l (2 * dxZ p) (q + 2 * dxZ q) := by
  dsimp only [dxQ, l]
  simp only [Derivation.map_add, Derivation.leibniz, smul_eq_mul, derivative_C, derivative_X,
    mul_one, d7]
  have h2 : σ (2 : ℤ⟦X⟧) = 2 := by simpa using c4 2
  rw [b8, h2, d8, b8, h2]
  dsimp only [dxZ]
  rw [b8, σ_X, b8, σ_X]
  simp only [map_ofNat]
  ring

private lemma f5 (f g : ℤ⟦X⟧) : dxZ (f + g) = dxZ f + dxZ g := by
  ext n; simp [a3]; ring

private lemma c6 (f : ℤ⟦X⟧) : dxZ (2 * f) = 2 * dxZ f := by
  ext n
  have h2 : (2 : ℤ⟦X⟧) = C 2 := (map_ofNat C 2).symm
  rw [h2, a3, coeff_C_mul, coeff_C_mul, a3]
  ring

private lemma d9 (p q : ℤ⟦X⟧) :
    X ^ 2 * d⁄dX ℚ (d⁄dX ℚ (l p q)) =
      l (K p q).1 (K p q).2 := by
  have h1 : X ^ 2 * d⁄dX ℚ (d⁄dX ℚ (l p q)) =
      dxQ (dxQ (l p q)) - dxQ (l p q) := by
    dsimp only [dxQ]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X, mul_one]
    ring
  rw [h1, c2, c2, ← a5]
  dsimp only [K]
  congr 1
  · rw [c6]; ring
  · rw [f5, c6]; ring

/-! ### Part 3: Recursive construction of `(E, O)` solving the ODE and parity mod `2` -/

private lemma v {k : ℕ} {f g : ℤ⟦X⟧} :
    (∀ i < k, coeff i f = coeff i g) ↔ X ^ k ∣ f - g := by
  rw [X_pow_dvd_iff]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · rw [map_sub, h i hi, sub_self]
  · have := h i hi
    rw [map_sub, sub_eq_zero] at this
    exact this

private lemma I {k : ℕ} {f g : ℤ⟦X⟧} (h : X ^ k ∣ f - g) :
    X ^ k ∣ dxZ f - dxZ g := by
  rw [← v] at h ⊢
  intro i hi
  rw [a3, a3, h i hi]

private lemma r {k : ℕ} {f1 f2 g1 g2 : ℤ⟦X⟧}
    (hf : X ^ k ∣ f1 - f2) (hg : X ^ k ∣ g1 - g2) :
    X ^ k ∣ f1 * g1 - f2 * g2 := by
  rw [show f1 * g1 - f2 * g2 = (f1 - f2) * g1 + f2 * (g1 - g2) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right hg _)

private lemma c7 {k : ℕ} {f1 f2 g1 g2 : ℤ⟦X⟧}
    (hf : X ^ k ∣ f1 - f2) (hg : X ^ (k + 1) ∣ g1 - g2) (hg0 : constantCoeff g2 = 0) :
    X ^ (k + 1) ∣ f1 * g1 - f2 * g2 := by
  rw [show f1 * g1 - f2 * g2 = (f1 - f2) * g2 + f1 * (g1 - g2) by ring]
  have hXg2 : X ∣ g2 := X_dvd_iff.mpr hg0
  have hdvd1 : X ^ (k + 1) ∣ (f1 - f2) * g2 := by
    rw [pow_succ]
    exact mul_dvd_mul hf hXg2
  exact dvd_add hdvd1 (dvd_mul_of_dvd_right hg _)

private lemma L {k : ℕ} {f g : ℤ⟦X⟧} (h : X ^ k ∣ f - g) :
    X ^ (k + 1) ∣ X * f - X * g := by
  rw [← mul_sub, pow_succ']
  exact mul_dvd_mul_left X h

private lemma W {k : ℕ} {a1 a2 b1 b2 : ℤ⟦X⟧ × ℤ⟦X⟧}
    (h1 : X ^ k ∣ a1.1 - a2.1) (h2 : X ^ k ∣ a1.2 - a2.2)
    (h3 : X ^ k ∣ b1.1 - b2.1) (h4 : X ^ k ∣ b1.2 - b2.2) :
    X ^ k ∣ (u a1 b1).1 - (u a2 b2).1 ∧
    X ^ k ∣ (u a1 b1).2 - (u a2 b2).2 := by
  dsimp only [u]
  refine ⟨?_, ?_⟩
  · rw [show a1.1 * b1.1 + 2 * X * a1.2 * b1.2 - (a2.1 * b2.1 + 2 * X * a2.2 * b2.2) =
        (a1.1 * b1.1 - a2.1 * b2.1) + 2 * X * (a1.2 * b1.2 - a2.2 * b2.2) by ring]
    exact dvd_add (r h1 h3) (dvd_mul_of_dvd_right (r h2 h4) _)
  · rw [show a1.1 * b1.2 + a1.2 * b1.1 - (a2.1 * b2.2 + a2.2 * b2.1) =
        (a1.1 * b1.2 - a2.1 * b2.2) + (a1.2 * b1.1 - a2.2 * b2.1) by ring]
    exact dvd_add (r h1 h4) (r h2 h3)

private lemma f0 {k : ℕ} {a1 a2 b1 b2 : ℤ⟦X⟧ × ℤ⟦X⟧}
    (h1 : X ^ k ∣ a1.1 - a2.1) (h2 : X ^ k ∣ a1.2 - a2.2)
    (h3 : X ^ k ∣ b1.1 - b2.1) (h4 : X ^ k ∣ b1.2 - b2.2) :
    X ^ k ∣ (b4 a1 b1).1 - (b4 a2 b2).1 ∧
    X ^ k ∣ (b4 a1 b1).2 - (b4 a2 b2).2 := by
  dsimp only [b4]
  exact ⟨by rw [add_sub_add_comm]; exact dvd_add h1 h3,
    by rw [add_sub_add_comm]; exact dvd_add h2 h4⟩

private lemma c3 {k : ℕ} {a1 a2 b1 b2 : ℤ⟦X⟧ × ℤ⟦X⟧}
    (h1 : X ^ k ∣ a1.1 - a2.1) (h2 : X ^ k ∣ a1.2 - a2.2)
    (h3 : X ^ k ∣ b1.1 - b2.1) (h4 : X ^ k ∣ b1.2 - b2.2) :
    X ^ k ∣ (a0 a1 b1).1 - (a0 a2 b2).1 ∧
    X ^ k ∣ (a0 a1 b1).2 - (a0 a2 b2).2 := by
  dsimp only [a0]
  exact ⟨by rw [sub_sub_sub_comm]; exact dvd_sub h1 h3,
    by rw [sub_sub_sub_comm]; exact dvd_sub h2 h4⟩

private lemma e4 {k : ℕ} (c : ℤ) {a1 a2 : ℤ⟦X⟧ × ℤ⟦X⟧}
    (h1 : X ^ k ∣ a1.1 - a2.1) (h2 : X ^ k ∣ a1.2 - a2.2) :
    X ^ k ∣ (a4 c a1).1 - (a4 c a2).1 ∧
    X ^ k ∣ (a4 c a1).2 - (a4 c a2).2 := by
  dsimp only [a4]
  exact ⟨by rw [← mul_sub]; exact dvd_mul_of_dvd_right h1 _,
    by rw [← mul_sub]; exact dvd_mul_of_dvd_right h2 _⟩

private lemma d6 {k : ℕ} {e1 e2 o1 o2 : ℤ⟦X⟧}
    (he : X ^ k ∣ e1 - e2) (ho : X ^ k ∣ o1 - o2) :
    X ^ k ∣ (S e1 o1).1 - (S e2 o2).1 ∧
    X ^ k ∣ (S e1 o1).2 - (S e2 o2).2 := by
  dsimp only [S]
  refine ⟨?_, ?_⟩
  · rw [← mul_sub]; exact dvd_mul_of_dvd_right (I he) _
  · rw [add_sub_add_comm]; exact dvd_add ho (by rw [← mul_sub]; exact dvd_mul_of_dvd_right (I ho) _)

private lemma e0 {k : ℕ} {e1 e2 o1 o2 : ℤ⟦X⟧}
    (he : X ^ k ∣ e1 - e2) (ho : X ^ k ∣ o1 - o2) :
    X ^ k ∣ (K e1 o1).1 - (K e2 o2).1 ∧
    X ^ k ∣ (K e1 o1).2 - (K e2 o2).2 := by
  dsimp only [K]
  refine ⟨?_, ?_⟩
  · rw [sub_sub_sub_comm]
    exact dvd_sub (by rw [← mul_sub]; exact dvd_mul_of_dvd_right (I (I he)) _)
      (by rw [← mul_sub]; exact dvd_mul_of_dvd_right (I he) _)
  · rw [add_sub_add_comm]
    exact dvd_add (by rw [← mul_sub]; exact dvd_mul_of_dvd_right (I (I ho)) _)
      (by rw [← mul_sub]; exact dvd_mul_of_dvd_right (I ho) _)

private lemma e5 {k : ℕ} {e1 e2 o1 o2 : ℤ⟦X⟧}
    (he : X ^ k ∣ e1 - e2) (ho : X ^ k ∣ o1 - o2) :
    X ^ k ∣ (bEO e1 o1).1 - (bEO e2 o2).1 ∧
    X ^ k ∣ (bEO e1 o1).2 - (bEO e2 o2).2 := by
  obtain ⟨h1, h2⟩ := d6 he ho
  exact c3 he ho h1 h2

private lemma c0 {k : ℕ} {e1 e2 o1 o2 : ℤ⟦X⟧}
    (he : X ^ k ∣ e1 - e2) (ho : X ^ k ∣ o1 - o2) :
    X ^ k ∣ (t e1 o1).1 - (t e2 o2).1 ∧
    X ^ k ∣ (t e1 o1).2 - (t e2 o2).2 := by
  obtain ⟨h1, h2⟩ := e5 he ho
  have hb2 := W h1 h2 h1 h2
  exact W hb2.1 hb2.2 h1 h2

private lemma b7 {k : ℕ} {e1 e2 o1 o2 : ℤ⟦X⟧}
    (he : X ^ (k + 1) ∣ e1 - e2) (ho : X ^ k ∣ o1 - o2) :
    X ^ (k + 1) ∣ (t e1 o1).1 - (t e2 o2).1 := by
  have he' : X ^ k ∣ e1 - e2 := dvd_trans (pow_dvd_pow X (Nat.le_succ k)) he
  obtain ⟨h1, h2⟩ := e5 he' ho
  have hb0 : X ^ (k + 1) ∣ (bEO e1 o1).1 - (bEO e2 o2).1 := by
    dsimp only [bEO, a0, S]
    rw [sub_sub_sub_comm]
    exact dvd_sub he (by rw [← mul_sub]; exact dvd_mul_of_dvd_right (I he) _)
  dsimp only [t, u]
  have hsq : X ^ (k + 1) ∣
      ((bEO e1 o1).1 * (bEO e1 o1).1 + 2 * X * (bEO e1 o1).2 * (bEO e1 o1).2) -
      ((bEO e2 o2).1 * (bEO e2 o2).1 + 2 * X * (bEO e2 o2).2 * (bEO e2 o2).2) := by
    rw [add_sub_add_comm]
    refine dvd_add (r hb0 hb0) ?_
    rw [show 2 * X * (bEO e1 o1).2 * (bEO e1 o1).2 - 2 * X * (bEO e2 o2).2 * (bEO e2 o2).2 =
        2 * (X * ((bEO e1 o1).2 * (bEO e1 o1).2) - X * ((bEO e2 o2).2 * (bEO e2 o2).2)) by ring]
    exact dvd_mul_of_dvd_right (L (r h2 h2)) _
  have hb21 : X ^ k ∣
      ((bEO e1 o1).1 * (bEO e1 o1).2 + (bEO e1 o1).2 * (bEO e1 o1).1) -
      ((bEO e2 o2).1 * (bEO e2 o2).2 + (bEO e2 o2).2 * (bEO e2 o2).1) :=
    (W h1 h2 h1 h2).2
  rw [add_sub_add_comm]
  refine dvd_add (r hsq hb0) ?_
  rw [show 2 * X * ((bEO e1 o1).1 * (bEO e1 o1).2 + (bEO e1 o1).2 * (bEO e1 o1).1) * (bEO e1 o1).2 -
      2 * X * ((bEO e2 o2).1 * (bEO e2 o2).2 + (bEO e2 o2).2 * (bEO e2 o2).1) * (bEO e2 o2).2 =
      2 * (X * (((bEO e1 o1).1 * (bEO e1 o1).2 + (bEO e1 o1).2 * (bEO e1 o1).1) * (bEO e1 o1).2) -
        X * (((bEO e2 o2).1 * (bEO e2 o2).2 + (bEO e2 o2).2 * (bEO e2 o2).1) * (bEO e2 o2).2)) by ring]
  exact dvd_mul_of_dvd_right (L (r hb21 h2)) _

private lemma d3 {k : ℕ} {e1 e2 o1 o2 : ℤ⟦X⟧}
    (he : X ^ k ∣ e1 - e2) (ho : X ^ k ∣ o1 - o2) :
    X ^ k ∣ (M e1 o1).1 - (M e2 o2).1 ∧
    X ^ k ∣ (M e1 o1).2 - (M e2 o2).2 :=
  W he ho he ho

private lemma c8 {k : ℕ} {e1 e2 o1 o2 : ℤ⟦X⟧}
    (he : X ^ k ∣ e1 - e2) (ho : X ^ k ∣ o1 - o2) :
    X ^ k ∣ (x e1 o1).1 - (x e2 o2).1 ∧
    X ^ k ∣ (x e1 o1).2 - (x e2 o2).2 := by
  obtain ⟨ha1, ha2⟩ := d3 he ho
  obtain ⟨hx1, hx2⟩ := d6 he ho
  obtain ⟨h21, h22⟩ := e0 he ho
  have hs := e4 2 ha1 ha2
  have hm1 : X ^ k ∣ (u (e1, o1) (K e1 o1)).1 -
      (u (e2, o2) (K e2 o2)).1 ∧
      X ^ k ∣ (u (e1, o1) (K e1 o1)).2 -
      (u (e2, o2) (K e2 o2)).2 := W he ho h21 h22
  have hm2 : X ^ k ∣ (u (e1, o1) (S e1 o1)).1 -
      (u (e2, o2) (S e2 o2)).1 ∧
      X ^ k ∣ (u (e1, o1) (S e1 o1)).2 -
      (u (e2, o2) (S e2 o2)).2 := W he ho hx1 hx2
  have hm3 := W hx1 hx2 hx1 hx2
  have had := f0 hs.1 hs.2 hm1.1 hm1.2
  have hsb1 := c3 had.1 had.2 hm2.1 hm2.2
  exact c3 hsb1.1 hsb1.2 hm3.1 hm3.2

private lemma b0 {k : ℕ} {e1 e2 o1 o2 : ℤ⟦X⟧}
    (he : X ^ (k + 1) ∣ e1 - e2) (ho : X ^ k ∣ o1 - o2) :
    X ^ (k + 1) ∣ w e1 o1 - w e2 o2 := by
  have he' : X ^ k ∣ e1 - e2 := dvd_trans (pow_dvd_pow X (Nat.le_succ k)) he
  obtain ⟨ha1, ha2⟩ := d3 he' ho
  obtain ⟨hi1, hi2⟩ := c8 he' ho
  have ha1_succ : X ^ (k + 1) ∣ (M e1 o1).1 - (M e2 o2).1 := by
    dsimp only [M, u]
    rw [add_sub_add_comm]
    refine dvd_add (r he he) ?_
    rw [show 2 * X * o1 * o1 - 2 * X * o2 * o2 = 2 * (X * (o1 * o1) - X * (o2 * o2)) by ring]
    exact dvd_mul_of_dvd_right (L (r ho ho)) _
  have hhi_succ : X ^ (k + 1) ∣ Y e1 o1 - Y e2 o2 := by
    dsimp only [Y]
    have ht1 : X ^ (k + 1) ∣ e1 ^ 2 - e2 ^ 2 := by
      rw [sq, sq]; exact r he he
    have ht2 : X ^ (k + 1) ∣
        2 * (e1 * dxZ (dxZ e1) - e1 * dxZ e1 - dxZ e1 ^ 2) -
        2 * (e2 * dxZ (dxZ e2) - e2 * dxZ e2 - dxZ e2 ^ 2) := by
      rw [show 2 * (e1 * dxZ (dxZ e1) - e1 * dxZ e1 - dxZ e1 ^ 2) -
            2 * (e2 * dxZ (dxZ e2) - e2 * dxZ e2 - dxZ e2 ^ 2) =
          2 * ((e1 * dxZ (dxZ e1) - e2 * dxZ (dxZ e2)) -
            (e1 * dxZ e1 - e2 * dxZ e2) - (dxZ e1 * dxZ e1 - dxZ e2 * dxZ e2)) by ring]
      exact dvd_mul_of_dvd_right (dvd_sub (dvd_sub (r he (I (I he)))
        (r he (I he))) (r (I he) (I he))) _
    have ht3 : X ^ (k + 1) ∣
        4 * X * (o1 * dxZ (dxZ o1) - o1 * dxZ o1 - dxZ o1 ^ 2) -
        4 * X * (o2 * dxZ (dxZ o2) - o2 * dxZ o2 - dxZ o2 ^ 2) := by
      rw [show 4 * X * (o1 * dxZ (dxZ o1) - o1 * dxZ o1 - dxZ o1 ^ 2) -
          4 * X * (o2 * dxZ (dxZ o2) - o2 * dxZ o2 - dxZ o2 ^ 2) =
          4 * (X * (o1 * dxZ (dxZ o1) - o1 * dxZ o1 - dxZ o1 ^ 2) -
            X * (o2 * dxZ (dxZ o2) - o2 * dxZ o2 - dxZ o2 ^ 2)) by ring]
      refine dvd_mul_of_dvd_right (L ?_) _
      rw [show (o1 * dxZ (dxZ o1) - o1 * dxZ o1 - dxZ o1 ^ 2) -
            (o2 * dxZ (dxZ o2) - o2 * dxZ o2 - dxZ o2 ^ 2) =
          (o1 * dxZ (dxZ o1) - o2 * dxZ (dxZ o2)) -
            (o1 * dxZ o1 - o2 * dxZ o2) - (dxZ o1 * dxZ o1 - dxZ o2 * dxZ o2) by ring]
      exact dvd_sub (dvd_sub (r ho (I (I ho)))
        (r ho (I ho))) (r (I ho) (I ho))
    rw [add_sub_add_comm, add_sub_add_comm]
    exact dvd_add (dvd_add ht1 ht2) ht3
  dsimp only [w]
  rw [add_sub_add_comm]
  refine dvd_add (r ha1_succ hhi_succ) ?_
  rw [show X * (M e1 o1).2 * (x e1 o1).2 - X * (M e2 o2).2 * (x e2 o2).2 =
      X * ((M e1 o1).2 * (x e1 o1).2) - X * ((M e2 o2).2 * (x e2 o2).2) by ring]
  exact L (r ha2 hi2)

private noncomputable def c9 (k : ℕ) (f : ℕ → ℤ × ℤ) : ℤ × ℤ :=
  let eBase : ℤ⟦X⟧ := mk fun i => if i < k then (f i).1 else 0
  let oBase : ℤ⟦X⟧ := mk fun i => if i < k then (f i).2 else 0
  let ek : ℤ :=
    if k = 0 then 1
    else coeff k (X * (u (M eBase oBase) (x eBase oBase)).2) -
         coeff k (B eBase oBase).1
  let eFull : ℤ⟦X⟧ := mk fun i => if i < k then (f i).1 else if i = k then ek else 0
  let ok : ℤ :=
    coeff k (w eFull oBase) -
    coeff k (B eFull oBase).2
  (ek, ok)

private noncomputable def a8 : ℕ → ℤ × ℤ
  | k => c9 k (fun i => if _ : i < k then a8 i else (0, 0))

private lemma d4 (k : ℕ) :
    a8 k = c9 k (fun i => if i < k then a8 i else (0, 0)) := by
  rw [a8]
  rfl

private noncomputable def E : ℤ⟦X⟧ := mk fun k => (a8 k).1
private noncomputable def O : ℤ⟦X⟧ := mk fun k => (a8 k).2

private lemma y : constantCoeff E = 1 := by
  rw [← coeff_zero_eq_constantCoeff, E, coeff_mk, d4 0]
  simp [c9]

private lemma e3 (e o : ℤ⟦X⟧) (he : constantCoeff e = 1) :
    constantCoeff (bEO e o).1 = 1 ∧ constantCoeff (bEO e o).2 = 0 := by
  dsimp only [bEO, a0, S]
  have hc0 : ∀ p : ℤ⟦X⟧, constantCoeff (2 * dxZ p) = 0 := fun p => by
    rw [map_mul, ← congrFun coeff_zero_eq_constantCoeff (dxZ p), a3]
    simp
  constructor <;> simp [he, hc0]

private lemma b5 (e o : ℤ⟦X⟧) (he : constantCoeff e = 1) :
    constantCoeff (t e o).1 = 1 ∧ constantCoeff (t e o).2 = 0 := by
  obtain ⟨h0, h1⟩ := e3 e o he
  dsimp only [t, u]
  constructor <;> simp [h0, h1, map_ofNat]

private lemma N {k : ℕ} {f g : ℤ⟦X⟧} (h : X ^ (k + 1) ∣ f - g) :
    coeff k f = coeff k g :=
  v.mpr h k (Nat.lt_succ_self k)

private lemma e6 :
    (B E O).1 = X * (u (M E O) (x E O)).2 := by
  ext k
  cases k with
  | zero =>
    have h0 := b5 E O y
    dsimp only [B, u]
    simp [y, h0.1, h0.2, coeff_zero_eq_constantCoeff]
  | succ k' =>
    let k := k' + 1
    let fprev : ℕ → ℤ × ℤ := fun i => if i < k then a8 i else (0, 0)
    let eBase : ℤ⟦X⟧ := mk fun i => if i < k then (fprev i).1 else 0
    let oBase : ℤ⟦X⟧ := mk fun i => if i < k then (fprev i).2 else 0
    let ek := coeff k (X * (u (M eBase oBase) (x eBase oBase)).2) -
         coeff k (B eBase oBase).1
    let eFull : ℤ⟦X⟧ := mk fun i => if i < k then (fprev i).1 else if i = k then ek else 0
    have hek : (a8 k).1 = ek := by
      rw [d4 k]
      simp [c9, k, fprev, eBase, oBase, ek]
    have hdvdEk : X ^ k ∣ E - eBase := v.mp fun i hi => by
      simp [E, eBase, fprev, hi]
    have hdvdEFull : X ^ (k + 1) ∣ E - eFull := v.mp fun i hi => by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · simp [E, eFull, fprev, hilt]
      · simp [E, eFull, hek]
    have hdvdOk : X ^ k ∣ O - oBase := v.mp fun i hi => by
      simp [O, oBase, fprev, hi]
    have hdvdBase : X ^ k ∣ eFull - eBase := v.mp fun i hi => by
      simp [eFull, eBase, hi]
    have hceBase : constantCoeff eBase = 1 := by
      rw [← coeff_zero_eq_constantCoeff]
      dsimp only [eBase]
      rw [coeff_mk, if_pos (Nat.succ_pos k')]
      have h0 : (a8 0).1 = 1 := by
        have h := y
        rwa [← coeff_zero_eq_constantCoeff, E, coeff_mk] at h
      simpa [fprev, k] using h0
    have hceFull : constantCoeff eFull = 1 := by
      rw [← coeff_zero_eq_constantCoeff]
      have := v.mpr hdvdEFull 0 (Nat.succ_pos k)
      rw [← this, coeff_zero_eq_constantCoeff, y]
    have hrhs : coeff k (X * (u (M E O) (x E O)).2) =
        coeff k (X * (u (M eBase oBase) (x eBase oBase)).2) := by
      apply N
      obtain ⟨ha1, ha2⟩ := d3 hdvdEk hdvdOk
      obtain ⟨hi1, hi2⟩ := c8 hdvdEk hdvdOk
      exact L (W ha1 ha2 hi1 hi2).2
    have hlhs1 : coeff k (B E O).1 = coeff k (B eFull oBase).1 := by
      apply N
      have hb3_1 := b7 hdvdEFull hdvdOk
      have hb3_2 := (c0 (dvd_trans (pow_dvd_pow X (Nat.le_succ k)) hdvdEFull) hdvdOk).2
      have he_sub : X ^ (k + 1) ∣ (E - 1) - (eFull - 1) := by
        simpa [sub_sub_sub_cancel_right] using hdvdEFull
      dsimp only [B, u]
      rw [add_sub_add_comm]
      refine dvd_add (c7 (dvd_trans (pow_dvd_pow X (Nat.le_succ k)) hb3_1)
        he_sub (by simp [hceFull])) ?_
      rw [show 2 * X * (t E O).2 * O - 2 * X * (t eFull oBase).2 * oBase =
          2 * (X * ((t E O).2 * O) - X * ((t eFull oBase).2 * oBase)) by ring]
      exact dvd_mul_of_dvd_right (L (r hb3_2 hdvdOk)) _
    have hlhs2 : coeff k (B eFull oBase).1 = coeff k (B eBase oBase).1 + ek := by
      have hdiff : eFull - eBase = C ek * X ^ k := by
        ext i
        rw [map_sub, coeff_C_mul_X_pow]
        rcases lt_trichotomy i k with hlt | rfl | hgt
        · have hne : i ≠ k := ne_of_lt hlt
          simp only [eFull, eBase, coeff_mk, if_pos hlt, if_neg hne, sub_self]
        · simp only [eFull, eBase, coeff_mk, lt_irrefl, if_false, sub_zero]
        · have hnlt : ¬ i < k := not_lt_of_gt hgt
          have hne : i ≠ k := ne_of_gt hgt
          simp only [eFull, eBase, coeff_mk, if_neg hnlt, if_neg hne, sub_zero]
      have hdvd_lhs : X ^ (k + 1) ∣ (B eFull oBase).1 - ((B eBase oBase).1 + C ek * X ^ k) := by
        have hzeroO : X ^ k ∣ oBase - oBase := by rw [sub_self]; exact dvd_zero _
        have hb3 := c0 hdvdBase hzeroO
        dsimp only [B, u]
        have h1 : X ^ (k + 1) ∣
            ((t eFull oBase).1 * (eFull - 1) - (t eBase oBase).1 * (eBase - 1) - C ek * X ^ k) := by
          have heq : (t eFull oBase).1 * (eFull - 1) - (t eBase oBase).1 * (eBase - 1) - C ek * X ^ k =
              ((t eFull oBase).1 - (t eBase oBase).1) * (eBase - 1) +
              ((t eFull oBase).1 - 1) * (C ek * X ^ k) := by
            have hfb : eFull - 1 = (eBase - 1) + C ek * X ^ k := by
              linear_combination hdiff
            rw [hfb]
            ring
          rw [heq]
          refine dvd_add ?_ ?_
          · rw [pow_succ]
            exact mul_dvd_mul hb3.1 (X_dvd_iff.mpr (by simp [hceBase]))
          · rw [pow_succ']
            have hbc : constantCoeff ((t eFull oBase).1 - 1) = 0 := by
              simp [(b5 eFull oBase hceFull).1]
            exact mul_dvd_mul (X_dvd_iff.mpr hbc) (dvd_mul_of_dvd_right (dvd_refl _) _)
        have h2 : X ^ (k + 1) ∣
            2 * X * (t eFull oBase).2 * oBase - 2 * X * (t eBase oBase).2 * oBase := by
          rw [show 2 * X * (t eFull oBase).2 * oBase - 2 * X * (t eBase oBase).2 * oBase =
              2 * (X * ((t eFull oBase).2 * oBase) - X * ((t eBase oBase).2 * oBase)) by ring]
          exact dvd_mul_of_dvd_right (L (r hb3.2 hzeroO)) _
        rw [show (t eFull oBase).1 * (eFull - 1) + 2 * X * (t eFull oBase).2 * oBase -
            ((t eBase oBase).1 * (eBase - 1) + 2 * X * (t eBase oBase).2 * oBase + C ek * X ^ k) =
            ((t eFull oBase).1 * (eFull - 1) - (t eBase oBase).1 * (eBase - 1) - C ek * X ^ k) +
            (2 * X * (t eFull oBase).2 * oBase - 2 * X * (t eBase oBase).2 * oBase) by ring]
        exact dvd_add h1 h2
      have hk := N hdvd_lhs
      rw [map_add, coeff_C_mul_X_pow, if_pos rfl] at hk
      exact hk
    rw [hrhs, hlhs1, hlhs2]
    dsimp only [ek]
    ring

private lemma e7 :
    (B E O).2 = w E O := by
  ext k
  let fprev : ℕ → ℤ × ℤ := fun i => if i < k then a8 i else (0, 0)
  let eBase : ℤ⟦X⟧ := mk fun i => if i < k then (fprev i).1 else 0
  let oBase : ℤ⟦X⟧ := mk fun i => if i < k then (fprev i).2 else 0
  let ek := if k = 0 then 1
    else coeff k (X * (u (M eBase oBase) (x eBase oBase)).2) -
         coeff k (B eBase oBase).1
  let eFull : ℤ⟦X⟧ := mk fun i => if i < k then (fprev i).1 else if i = k then ek else 0
  let ok := coeff k (w eFull oBase) - coeff k (B eFull oBase).2
  let oFull : ℤ⟦X⟧ := mk fun i => if i < k then (fprev i).2 else if i = k then ok else 0
  have heo : a8 k = (ek, ok) := by
    rw [d4 k]
    simp [c9, fprev, eBase, oBase, ek, eFull, ok]
  have hdvdE : X ^ (k + 1) ∣ E - eFull := v.mp fun i hi => by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
    · simp [E, eFull, fprev, hilt]
    · simp [E, eFull, heo]
  have hdvdO : X ^ (k + 1) ∣ O - oFull := v.mp fun i hi => by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
    · simp [O, oFull, fprev, hilt]
    · simp [O, oFull, heo]
  have hdvdO_base : X ^ k ∣ oFull - oBase := v.mp fun i hi => by
    simp [oFull, oBase, hi]
  have hceFull : constantCoeff eFull = 1 := by
    rw [← coeff_zero_eq_constantCoeff]
    have := v.mpr hdvdE 0 (Nat.succ_pos k)
    rw [← this, coeff_zero_eq_constantCoeff, y]
  have hrhs1 : coeff k (w E O) = coeff k (w eFull oFull) :=
    N (b0 hdvdE (dvd_trans (pow_dvd_pow X (Nat.le_succ k)) hdvdO))
  have hrhs2 : coeff k (w eFull oFull) = coeff k (w eFull oBase) :=
    N (b0 (by rw [sub_self]; exact dvd_zero _) hdvdO_base)
  have hlhs1 : coeff k (B E O).2 = coeff k (B eFull oFull).2 := by
    apply N
    have hb3 := c0 hdvdE hdvdO
    have hesub : X ^ (k + 1) ∣ (E - 1) - (eFull - 1) := by
      simpa [sub_sub_sub_cancel_right] using hdvdE
    exact (W hb3.1 hb3.2 hesub hdvdO).2
  have hlhs2 : coeff k (B eFull oFull).2 = coeff k (B eFull oBase).2 + ok := by
    have hdiff : oFull - oBase = C ok * X ^ k := by
      ext i
      rw [map_sub, coeff_C_mul_X_pow]
      rcases lt_trichotomy i k with hlt | rfl | hgt
      · have hne : i ≠ k := ne_of_lt hlt
        simp only [oFull, oBase, coeff_mk, if_pos hlt, if_neg hne, sub_self]
      · simp only [oFull, oBase, coeff_mk, lt_irrefl, if_false, sub_zero]
      · have hnlt : ¬ i < k := not_lt_of_gt hgt
        have hne : i ≠ k := ne_of_gt hgt
        simp only [oFull, oBase, coeff_mk, if_neg hnlt, if_neg hne, sub_zero]
    have hzeroE1 : X ^ (k + 1) ∣ eFull - eFull := by rw [sub_self]; exact dvd_zero _
    have hzeroE : X ^ k ∣ eFull - eFull := by rw [sub_self]; exact dvd_zero _
    have hb3_1 : X ^ (k + 1) ∣ (t eFull oFull).1 - (t eFull oBase).1 :=
      b7 hzeroE1 hdvdO_base
    have hb3_2 : X ^ k ∣ (t eFull oFull).2 - (t eFull oBase).2 :=
      (c0 hzeroE hdvdO_base).2
    have hbc : constantCoeff ((t eFull oBase).1 - 1) = 0 := by
      simp [(b5 eFull oBase hceFull).1]
    have hdvd_lhs : X ^ (k + 1) ∣ (B eFull oFull).2 - ((B eFull oBase).2 + C ok * X ^ k) := by
      dsimp only [B, u]
      have h1 : X ^ (k + 1) ∣
          (t eFull oFull).1 * oFull - (t eFull oBase).1 * oBase - C ok * X ^ k := by
        have heq : (t eFull oFull).1 * oFull - (t eFull oBase).1 * oBase - C ok * X ^ k =
            ((t eFull oFull).1 - (t eFull oBase).1) * oFull +
            ((t eFull oBase).1 - 1) * (C ok * X ^ k) := by
          have ho : oFull = oBase + C ok * X ^ k := by linear_combination hdiff
          rw [ho]
          ring
        rw [heq]
        refine dvd_add (dvd_mul_of_dvd_left hb3_1 _) ?_
        rw [pow_succ']
        exact mul_dvd_mul (X_dvd_iff.mpr hbc) (dvd_mul_of_dvd_right (dvd_refl _) _)
      have h2 : X ^ (k + 1) ∣
          (t eFull oFull).2 * (eFull - 1) - (t eFull oBase).2 * (eFull - 1) := by
        rw [← sub_mul, pow_succ]
        exact mul_dvd_mul hb3_2 (X_dvd_iff.mpr (by simp [hceFull]))
      rw [show (t eFull oFull).1 * oFull + (t eFull oFull).2 * (eFull - 1) -
          ((t eFull oBase).1 * oBase + (t eFull oBase).2 * (eFull - 1) + C ok * X ^ k) =
          ((t eFull oFull).1 * oFull - (t eFull oBase).1 * oBase - C ok * X ^ k) +
          ((t eFull oFull).2 * (eFull - 1) - (t eFull oBase).2 * (eFull - 1)) by ring]
      exact dvd_add h1 h2
    have hk := N hdvd_lhs
    rw [map_add, coeff_C_mul_X_pow, if_pos rfl] at hk
    exact hk
  rw [hlhs1, hlhs2, hrhs1, hrhs2]
  dsimp only [ok]
  ring

private lemma f3 (k : ℕ) : Odd (coeff k E) ∧ Odd (coeff k O) := by
  let π : ℤ⟦X⟧ →+* (ZMod 2)⟦X⟧ := PowerSeries.map (Int.castRingHom (ZMod 2))
  have htwo : (2 : (ZMod 2)⟦X⟧) = 0 := by
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hpi2 : ∀ f : ℤ⟦X⟧, π (2 * f) = 0 := fun f => by
    rw [map_mul, map_ofNat, htwo, zero_mul]
  have hpi4 : ∀ f : ℤ⟦X⟧, π (4 * f) = 0 := fun f => by
    rw [show (4 * f : ℤ⟦X⟧) = 2 * (2 * f) by ring, hpi2]
  have hpi_mul : ∀ a b : ℤ⟦X⟧ × ℤ⟦X⟧,
      π (u a b).1 = π a.1 * π b.1 ∧ π (u a b).2 = π a.1 * π b.2 + π a.2 * π b.1 := by
    intro a b
    dsimp only [u]
    constructor
    · rw [map_add, map_mul, show 2 * X * a.2 * b.2 = 2 * (X * a.2 * b.2) by ring, hpi2, add_zero]
    · rw [map_add, map_mul, map_mul]
  have hb : π (bEO E O).1 = π E ∧ π (bEO E O).2 = 0 := by
    dsimp only [bEO, a0, S]
    constructor
    · rw [map_sub, hpi2, sub_zero]
    · rw [map_sub, map_add, hpi2, add_zero, sub_self]
  have hb3 : π (t E O).1 = π E ^ 3 ∧ π (t E O).2 = 0 := by
    dsimp only [t]
    obtain ⟨h21, h22⟩ := hpi_mul (bEO E O) (bEO E O)
    obtain ⟨h31, h32⟩ := hpi_mul (u (bEO E O) (bEO E O)) (bEO E O)
    rw [h21, hb.1] at h31
    rw [h21, h22, hb.1, hb.2] at h32
    rw [show π E * π E * π E = π E ^ 3 by ring] at h31
    simp only [mul_zero, zero_mul, add_zero] at h32
    exact ⟨h31, h32⟩
  have hlhs1 : π (B E O).1 = π E ^ 3 * (π E - 1) := by
    dsimp only [B]
    have h := (hpi_mul (t E O) (E - 1, O)).1
    rw [hb3.1, map_sub, map_one] at h
    exact h
  have hlhs2 : π (B E O).2 = π E ^ 3 * π O := by
    dsimp only [B]
    have h := (hpi_mul (t E O) (E - 1, O)).2
    rw [hb3.1, hb3.2, zero_mul, add_zero] at h
    exact h
  have ha2 : π (M E O).1 = π E ^ 2 ∧ π (M E O).2 = 0 := by
    dsimp only [M]
    obtain ⟨h1, h2⟩ := hpi_mul (E, O) (E, O)
    rw [← sq] at h1
    have h2' : π E * π O + π O * π E = 0 := by
      have : π E * π O + π O * π E = 2 * (π E * π O) := by ring
      rw [this, htwo, zero_mul]
    rw [h2'] at h2
    exact ⟨h1, h2⟩
  have hinner2 : π (x E O).2 = π E * π O := by
    dsimp only [x, a0, b4, a4, S, K]
    have h1 := (hpi_mul (E, O) (4 * dxZ (dxZ E) - 2 * dxZ E, 4 * dxZ (dxZ O) + 2 * dxZ O)).2
    rw [map_sub, hpi4, hpi2, sub_zero, map_add, hpi4, hpi2, add_zero, mul_zero, mul_zero,
      add_zero] at h1
    have h2 := (hpi_mul (E, O) (2 * dxZ E, O + 2 * dxZ O)).2
    rw [hpi2, map_add, hpi2, add_zero, mul_zero, add_zero] at h2
    have h3 := (hpi_mul (2 * dxZ E, O + 2 * dxZ O) (2 * dxZ E, O + 2 * dxZ O)).2
    rw [hpi2, zero_mul, mul_zero, add_zero] at h3
    have hsm : π (C (2 : ℤ) * (M E O).2) = 0 := by
      rw [map_mul, map_C]; simp [show (2 : ZMod 2) = 0 by decide]
    rw [map_sub, map_sub, map_add, hsm, h1, h2, h3]
    simp only [zero_add, zero_sub, sub_zero]
    change -(π E * π O) = π E * π O
    have hneg : -(π E * π O) = π E * π O := by
      calc -(π E * π O) = -(π E * π O) + (2 : (ZMod 2)⟦X⟧) * (π E * π O) := by
            rw [htwo, zero_mul, add_zero]
        _ = π E * π O := by ring
    exact hneg
  have hrhs1 : π (X * (u (M E O) (x E O)).2) = X * π E ^ 3 * π O := by
    rw [map_mul, map_X, (hpi_mul (M E O) (x E O)).2, ha2.1, ha2.2, zero_mul, add_zero,
      hinner2]
    ring
  have hrhs2 : π (w E O) = π E ^ 4 := by
    dsimp only [w, Y]
    rw [show 4 * X * (O * dxZ (dxZ O) - O * dxZ O - dxZ O ^ 2) =
        4 * (X * (O * dxZ (dxZ O) - O * dxZ O - dxZ O ^ 2)) by ring]
    rw [map_add, map_mul, map_mul, map_mul, map_add, map_add, map_pow, hpi2, hpi4,
      add_zero, add_zero, ha2.1, ha2.2, map_X, mul_zero, zero_mul, add_zero]
    ring
  have heq1 : π E ^ 3 * (π E - 1) = X * π E ^ 3 * π O := by
    rw [← hlhs1, ← hrhs1, e6]
  have heq2 : π E ^ 3 * π O = π E ^ 4 := by
    rw [← hlhs2, ← hrhs2, e7]
  have hpiE_ne : π E ≠ 0 := by
    intro h0
    have hc : constantCoeff (π E) = 0 := by rw [h0]; simp
    have hc1 : constantCoeff (π E) = 1 := by
      rw [← coeff_zero_eq_constantCoeff]
      dsimp only [π]
      rw [coeff_map, coeff_zero_eq_constantCoeff, y, map_one]
    rw [hc1] at hc
    exact one_ne_zero hc
  have hpiE3_ne : π E ^ 3 ≠ 0 := pow_ne_zero 3 hpiE_ne
  have hO_eq_E : π O = π E := by
    apply mul_left_cancel₀ hpiE3_ne
    rw [heq2, show π E ^ 4 = π E ^ 3 * π E by ring]
  have h1mX : (1 - X) * π E = 1 := by
    have heq1' : π E ^ 3 * (π E - 1) = π E ^ 3 * (X * π E) := by
      rw [heq1, hO_eq_E]; ring
    have hsub := mul_left_cancel₀ hpiE3_ne heq1'
    calc (1 - X) * π E = (π E - 1) + 1 - X * π E := by ring
      _ = 1 := by rw [hsub]; ring
  let geom : (ZMod 2)⟦X⟧ := mk fun _ => 1
  have hgeom : (1 - X) * geom = 1 := by
    ext i
    rw [sub_mul, one_mul, map_sub]
    cases i with
    | zero => simp [geom, coeff_zero_X_mul]
    | succ i => simp [geom, coeff_succ_X_mul]
  have hE_geom : π E = geom := by
    calc π E = ((1 - X) * geom) * π E := by rw [hgeom, one_mul]
      _ = geom * ((1 - X) * π E) := by ring
      _ = geom := by rw [h1mX, mul_one]
  have hO_geom : π O = geom := hO_eq_E.trans hE_geom
  have hodd : ∀ z : ℤ, ((z : ZMod 2) = 1) → Odd z := by
    intro z hz
    have hz' : ((z : ZMod 2) = ((1 : ℤ) : ZMod 2)) := by simpa using hz
    rw [ZMod.intCast_eq_intCast_iff, Int.ModEq] at hz'
    rw [Int.odd_iff]
    simpa using hz'
  refine ⟨hodd _ ?_, hodd _ ?_⟩
  · have := congrArg (coeff k) hE_geom
    simpa [π, geom] using this
  · have := congrArg (coeff k) hO_geom
    simpa [π, geom] using this

/-! ### Part 4: Constructing `aODE` and proving `IsA323693 aODE` via ODE + Lagrange-Burmann -/

private noncomputable def aODE (n : ℕ) : ℤ :=
  if n % 2 = 0 then coeff (n / 2) E * 2 ^ (n / 2)
  else coeff (n / 2) O * 2 ^ (n / 2 + 1)

private lemma aODE_odd_part (n : ℕ) :
    ∃ m : ℤ, Odd m ∧ aODE n = 2 ^ ((n + 1) / 2) * m := by
  by_cases h : n % 2 = 0
  · have hdiv : (n + 1) / 2 = n / 2 := by omega
    refine ⟨coeff (n / 2) E, (f3 (n / 2)).1, ?_⟩
    simp [aODE, h, hdiv, mul_comm]
  · have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
    refine ⟨coeff (n / 2) O, (f3 (n / 2)).2, ?_⟩
    simp [aODE, h, hdiv, mul_comm]

private lemma d0 : gf aODE = l E O := by
  ext n
  rw [gf, coeff_mk]
  by_cases h : n % 2 = 0
  · have hn : n = 2 * (n / 2) := by omega
    conv_rhs => rw [hn]
    rw [a9]
    simp [aODE, h]
  · have hn : n = 2 * (n / 2) + 1 := by omega
    conv_rhs => rw [hn]
    rw [d2]
    simp [aODE, h]

private lemma f4 :
    let A := l E O
    let A' := d⁄dX ℚ A
    let A'' := d⁄dX ℚ A'
    (A - X * A') ^ 3 * (A - 1) =
      X * A ^ 2 * (C 2 * A ^ 2 - X * A * A' - X ^ 2 * A' ^ 2 + X ^ 2 * A * A'') := by
  let A := l E O
  let A' := d⁄dX ℚ A
  let A'' := d⁄dX ℚ A'
  have hxAp : X * A' = l (S E O).1 (S E O).2 := by
    change dxQ (l E O) = _
    exact c2 E O
  have hx2App : X ^ 2 * A'' = l (K E O).1 (K E O).2 :=
    d9 E O
  have hB : A - X * A' = l (bEO E O).1 (bEO E O).2 := by
    dsimp only [A]
    rw [hxAp, ← a5]; rfl
  have hB3 : (A - X * A') ^ 3 = l (t E O).1 (t E O).2 := by
    rw [hB, show l (bEO E O).1 (bEO E O).2 ^ 3 =
        (l (bEO E O).1 (bEO E O).2 * l (bEO E O).1 (bEO E O).2) *
          l (bEO E O).1 (bEO E O).2 by ring,
      ← V, ← V]; rfl
  have hAm1 : A - 1 = l (E - 1) O := by
    dsimp only [l, A]
    rw [e8, show σ 1 = 1 from c4 1]
    ring
  have hLHS : (A - X * A') ^ 3 * (A - 1) = l (B E O).1 (B E O).2 := by
    rw [hB3, hAm1, ← V]; rfl
  have hA2 : A ^ 2 = l (M E O).1 (M E O).2 := by
    dsimp only [A, M, u]
    rw [sq, ← V]
  have hInner : C 2 * A ^ 2 - X * A * A' - X ^ 2 * A' ^ 2 + X ^ 2 * A * A'' =
      l (x E O).1 (x E O).2 := by
    have h1 : C ((2 : ℤ) : ℚ) * A ^ 2 + A * (X ^ 2 * A'') - A * (X * A') - (X * A') ^ 2 =
        C 2 * A ^ 2 - X * A * A' - X ^ 2 * A' ^ 2 + X ^ 2 * A * A'' := by
      have h2 : ((2 : ℤ) : ℚ) = 2 := by norm_num
      rw [h2]; ring
    dsimp only [A] at h1
    rw [← h1, hA2, hx2App, hxAp, sq (l (S E O).1 (S E O).2),
      ← c5, ← V, ← V, ← V,
      ← d5, ← a5, ← a5]
    rfl
  have hProd : A ^ 2 * (C 2 * A ^ 2 - X * A * A' - X ^ 2 * A' ^ 2 + X ^ 2 * A * A'') =
      l (u (M E O) (x E O)).1 (u (M E O) (x E O)).2 := by
    rw [hInner, hA2, ← e9]
  have hmul2 : C 2 * ((A - X * A') ^ 3 * (A - 1)) =
      C 2 * (X * A ^ 2 * (C 2 * A ^ 2 - X * A * A' - X ^ 2 * A' ^ 2 + X ^ 2 * A * A'')) := by
    have h2 : σ (2 : ℤ⟦X⟧) = 2 := by simpa using c4 2
    rw [hLHS, mul_assoc, hProd, l, l]
    rw [e6, ← b9, e7]
    rw [b8, σ_X, b8, h2]
    simp only [map_ofNat]
    ring
  have hC2_ne : (C (2 : ℚ) : ℚ⟦X⟧) ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    simp at this
  exact mul_left_cancel₀ hC2_ne hmul2

private lemma b3 {A H G : ℚ⟦X⟧}
    (hA0 : constantCoeff A = 1) (hHA : H * A = X) (hGH : G.subst H = X)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (m : ℚ) * coeff m (G ^ k) = (k : ℚ) * coeff (m - k) (A ^ m) := by
  have hH0 : constantCoeff H = 0 := by
    have := congrArg constantCoeff hHA
    simp only [map_mul, hA0, mul_one, constantCoeff_X] at this
    exact this
  have hHs : HasSubst H := HasSubst.of_constantCoeff_zero' hH0
  have hHA' : d⁄dX ℚ H * A + H * d⁄dX ℚ A = 1 := by
    have h := congrArg (d⁄dX ℚ) hHA
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X] at h
    linear_combination h
  have hHAsq : d⁄dX ℚ H * A ^ 2 = A - X * d⁄dX ℚ A := by
    calc d⁄dX ℚ H * A ^ 2 = (d⁄dX ℚ H * A) * A := by ring
      _ = (1 - H * d⁄dX ℚ A) * A := by linear_combination A * hHA'
      _ = A - (H * A) * d⁄dX ℚ A := by ring
      _ = A - X * d⁄dX ℚ A := by rw [hHA]
  have hGk_subst : (G ^ k).subst H = X ^ k := by
    rw [← coe_substAlgHom hHs, map_pow, coe_substAlgHom, hGH]
  have hderiv : C (k : ℚ) * X ^ (k - 1) = (d⁄dX ℚ (G ^ k)).subst H * d⁄dX ℚ H := by
    have hd := congrArg (d⁄dX ℚ) hGk_subst
    rw [derivative_subst hHs] at hd
    conv_rhs at hd => rw [derivative_pow, derivative_X, mul_one, ← map_natCast C k]
    exact hd.symm
  have hmulAm : C (k : ℚ) * (X ^ (k - 1) * A ^ m) =
      (d⁄dX ℚ (G ^ k)).subst H * (d⁄dX ℚ H * A ^ m) := by
    calc C (k : ℚ) * (X ^ (k - 1) * A ^ m)
        = (C (k : ℚ) * X ^ (k - 1)) * A ^ m := by ring
      _ = ((d⁄dX ℚ (G ^ k)).subst H * d⁄dX ℚ H) * A ^ m := by rw [hderiv]
      _ = (d⁄dX ℚ (G ^ k)).subst H * (d⁄dX ℚ H * A ^ m) := by ring
  have hLHS : coeff (m - 1) (C (k : ℚ) * (X ^ (k - 1) * A ^ m)) =
      (k : ℚ) * coeff (m - k) (A ^ m) := by
    rw [coeff_C_mul, coeff_X_pow_mul']
    rw [if_pos (by omega), show m - 1 - (k - 1) = m - k by omega]
  let P := d⁄dX ℚ (G ^ k)
  let T : ℚ⟦X⟧ := ∑ j ∈ Finset.range m, C (coeff j P) * X ^ j
  have hPT : X ^ m ∣ P - T := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub, map_sum, Finset.sum_eq_single i]
    · simp [sub_self]
    · intro j _ hji
      simp [hji.symm]
    · intro hi'
      exact absurd (Finset.mem_range.mpr hi) hi'
  have hPT_subst : X ^ m ∣ (P - T).subst H := by
    obtain ⟨Q, hQ⟩ := hPT
    have hX_H : X ∣ H := X_dvd_iff.mpr hH0
    obtain ⟨U, hU⟩ := hX_H
    have h1 : (P - T).subst H = H ^ m * Q.subst H := by
      rw [hQ, ← coe_substAlgHom hHs, map_mul, map_pow]
      simp only [coe_substAlgHom, subst_X hHs]
    rw [h1, hU, mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _
  have hcoeff_rem : coeff (m - 1) ((P - T).subst H * (d⁄dX ℚ H * A ^ m)) = 0 := by
    obtain ⟨R, hR⟩ := hPT_subst
    rw [hR, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
  have hT_subst : T.subst H = ∑ j ∈ Finset.range m, C (coeff j P) * H ^ j := by
    dsimp only [T]
    rw [← coe_substAlgHom hHs, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, coe_substAlgHom, subst_C, subst_X hHs]
    rfl
  have hRHS : coeff (m - 1) (P.subst H * (d⁄dX ℚ H * A ^ m)) =
      ∑ j ∈ Finset.range m, coeff j P * coeff (m - 1) (H ^ j * d⁄dX ℚ H * A ^ m) := by
    have hsub : P.subst H = (P - T).subst H + T.subst H := by
      rw [← coe_substAlgHom hHs, ← map_add, coe_substAlgHom, sub_add_cancel]
    have hsplit : P.subst H * (d⁄dX ℚ H * A ^ m) =
        (P - T).subst H * (d⁄dX ℚ H * A ^ m) + T.subst H * (d⁄dX ℚ H * A ^ m) := by
      rw [hsub, add_mul]
    rw [hsplit, map_add, hcoeff_rem, zero_add, hT_subst, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, coeff_C_mul, mul_assoc]
  have hterm : ∀ j ∈ Finset.range m,
      coeff (m - 1) (H ^ j * d⁄dX ℚ H * A ^ m) = if j = m - 1 then 1 else 0 := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    split_ifs with hjeq
    · subst hjeq
      have hHA_m1 : H ^ (m - 1) * d⁄dX ℚ H * A ^ m =
          X ^ (m - 1) * (1 - H * d⁄dX ℚ A) := by
        calc H ^ (m - 1) * d⁄dX ℚ H * A ^ m
            = (H * A) ^ (m - 1) * (d⁄dX ℚ H * A) := by
              conv_lhs => rhs; rw [show m = (m - 1) + 1 by omega, pow_succ A (m - 1)]
              rw [mul_pow]; ring
          _ = X ^ (m - 1) * (1 - H * d⁄dX ℚ A) := by
              rw [hHA]; linear_combination X ^ (m - 1) * hHA'
      rw [hHA_m1, coeff_X_pow_mul', if_pos (le_refl _), Nat.sub_self,
        coeff_zero_eq_constantCoeff, map_sub, map_one, map_mul, hH0, zero_mul, sub_zero]
    · let s := m - 1 - j
      have hs : 1 ≤ s := by omega
      have hms : m = j + (s - 1) + 2 := by omega
      have hprod : H ^ j * d⁄dX ℚ H * A ^ m =
          X ^ j * (A ^ s - C (1 / (s : ℚ)) * X * d⁄dX ℚ (A ^ s)) := by
        have hdAs : d⁄dX ℚ (A ^ s) = C (s : ℚ) * A ^ (s - 1) * d⁄dX ℚ A := by
          rw [derivative_pow, ← map_natCast C s]
        have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsc : C (1 / (s : ℚ)) * C (s : ℚ) = 1 := by
          rw [← map_mul, one_div_mul_cancel hs0, map_one]
        calc H ^ j * d⁄dX ℚ H * A ^ m
            = (H * A) ^ j * (d⁄dX ℚ H * A ^ 2) * A ^ (s - 1) := by
              conv_lhs =>
                rw [hms, show j + (s - 1) + 2 = j + (2 + (s - 1)) by omega, pow_add A j,
                  pow_add A 2 (s - 1)]
              rw [mul_pow]; ring
          _ = X ^ j * (A ^ (s - 1) * A - X * A ^ (s - 1) * d⁄dX ℚ A) := by
              rw [hHA, hHAsq]; ring
          _ = X ^ j * (A ^ s - C (1 / (s : ℚ)) * X * d⁄dX ℚ (A ^ s)) := by
              rw [hdAs, show A ^ (s - 1) * A = A ^ s by rw [← pow_succ, Nat.sub_add_cancel hs]]
              rw [show C (1 / (s : ℚ)) * X * (C (s : ℚ) * A ^ (s - 1) * d⁄dX ℚ A) =
                  (C (1 / (s : ℚ)) * C (s : ℚ)) * X * A ^ (s - 1) * d⁄dX ℚ A by ring, hsc]
              ring
      rw [hprod, coeff_X_pow_mul', if_pos (by omega), show m - 1 - j = s by omega]
      rw [map_sub, mul_assoc, coeff_C_mul, show s = (s - 1) + 1 by omega, coeff_succ_X_mul,
        coeff_derivative, Nat.sub_add_cancel hs]
      have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hs, Nat.cast_one]
      field_simp
      ring
  have hsum : ∑ j ∈ Finset.range m, coeff j P * coeff (m - 1) (H ^ j * d⁄dX ℚ H * A ^ m) =
      coeff (m - 1) P := by
    rw [Finset.sum_congr rfl fun j hj => by rw [hterm j hj]]
    simp [Finset.mem_range.mpr (by omega : m - 1 < m)]
  have hfinal := congrArg (coeff (m - 1)) hmulAm
  rw [hLHS, hRHS, hsum] at hfinal
  dsimp only [P] at hfinal
  rw [coeff_derivative, show m - 1 + 1 = m by omega, Nat.cast_sub hm, Nat.cast_one] at hfinal
  linear_combination -hfinal

private lemma a7 {H F : ℚ⟦X⟧}
    (hH0 : constantCoeff H = 0) (hH1 : coeff 1 H = 1) (hFH : F.subst H = 0) : F = 0 := by
  have hHs : HasSubst H := HasSubst.of_constantCoeff_zero' hH0
  ext m
  rw [map_zero]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let T : ℚ⟦X⟧ := ∑ i ∈ Finset.range (m + 1), C (coeff i F) * X ^ i
    have hFT : X ^ (m + 1) ∣ F - T := by
      rw [X_pow_dvd_iff]
      intro i hi
      rw [map_sub, map_sum, Finset.sum_eq_single i]
      · simp [sub_self]
      · intro j _ hji; simp [hji.symm]
      · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
    have hFT_subst : X ^ (m + 1) ∣ (F - T).subst H := by
      obtain ⟨Q, hQ⟩ := hFT
      obtain ⟨U, hU⟩ := X_dvd_iff.mpr hH0
      have h1 : (F - T).subst H = H ^ (m + 1) * Q.subst H := by
        rw [hQ, ← coe_substAlgHom hHs, map_mul, map_pow]
        simp only [coe_substAlgHom, subst_X hHs]
      rw [h1, hU, mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _
    have hrem : coeff m ((F - T).subst H) = 0 := by
      obtain ⟨R, hR⟩ := hFT_subst
      rw [hR, coeff_X_pow_mul', if_neg (by omega)]
    have hT_eq : T = C (coeff m F) * X ^ m := by
      dsimp only [T]
      rw [Finset.sum_eq_single m]
      · intro i hi him
        have hlt : i < m := by have := Finset.mem_range.mp hi; omega
        simp [ih i hlt]
      · intro hm'
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm'
    have hT_subst : T.subst H = C (coeff m F) * H ^ m := by
      rw [hT_eq, ← coe_substAlgHom hHs, map_mul, map_pow, coe_substAlgHom, subst_C, subst_X hHs]
      rfl
    have hHm : coeff m (H ^ m) = 1 := by
      obtain ⟨U, hU⟩ := X_dvd_iff.mpr hH0
      have hU0 : constantCoeff U = 1 := by
        have hc := congrArg (coeff 1) hU
        rw [coeff_succ_X_mul 0 U, coeff_zero_eq_constantCoeff] at hc
        rw [← hc, hH1]
      rw [hU, mul_pow, coeff_X_pow_mul', if_pos (le_refl _), Nat.sub_self,
        coeff_zero_eq_constantCoeff, map_pow, hU0, one_pow]
    have hsum : coeff m (F.subst H) = coeff m ((F - T).subst H) + coeff m (T.subst H) := by
      rw [← map_add, ← coe_substAlgHom hHs, ← map_add, coe_substAlgHom, sub_add_cancel]
    rw [hFH, map_zero, hrem, zero_add, hT_subst, coeff_C_mul, hHm, mul_one] at hsum
    exact hsum.symm

private lemma d1 (A : ℚ⟦X⟧) (hA0 : constantCoeff A = 1)
    (hode0 : (A - X * d⁄dX ℚ A) ^ 3 * (A - 1) =
      X * A ^ 2 * (C 2 * A ^ 2 - X * A * d⁄dX ℚ A - X ^ 2 * d⁄dX ℚ A ^ 2 +
        X ^ 2 * A * d⁄dX ℚ (d⁄dX ℚ A)))
    {n : ℕ} (hn : 1 ≤ n) :
    coeff n (A ^ (n + 1)) = ((n : ℚ) + 1) ^ 2 * coeff (n - 1) (A ^ (n + 1)) := by
  have hA_ne : constantCoeff A ≠ 0 := by rw [hA0]; exact one_ne_zero
  let H : ℚ⟦X⟧ := X * A⁻¹
  have hHA : H * A = X := by
    dsimp only [H]
    rw [mul_assoc, PowerSeries.inv_mul_cancel A hA_ne, mul_one]
  have hH0 : constantCoeff H = 0 := by simp [H]
  have hH1 : coeff 1 H = 1 := by
    dsimp only [H]
    rw [coeff_succ_X_mul 0 A⁻¹, coeff_zero_eq_constantCoeff, constantCoeff_inv, hA0, inv_one]
  have hHs : HasSubst H := HasSubst.of_constantCoeff_zero' hH0
  have hH1_unit : IsUnit (coeff 1 H) := by rw [hH1]; exact isUnit_one
  let G := H.substInvOfIsUnit hH1_unit
  have hHG : H.subst G = X := H.subst_substInvOfIsUnit_right hH0 hH1_unit
  have hGH : G.subst H = X := H.subst_substInvOfIsUnit_left hH0 hH1_unit
  have hGs : HasSubst G := HasSubst.substInvOfIsUnit H hH1_unit
  let A' := d⁄dX ℚ A
  let A'' := d⁄dX ℚ A'
  let D := A - X * A'
  have hD0 : constantCoeff D = 1 := by
    dsimp only [D]
    simp [hA0]
  have hD_ne : constantCoeff D ≠ 0 := by rw [hD0]; exact one_ne_zero
  have hDDinv : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D hD_ne
  have hHA' : d⁄dX ℚ H * A + H * A' = 1 := by
    have h := congrArg (d⁄dX ℚ) hHA
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X] at h
    linear_combination h
  have hH'A2 : d⁄dX ℚ H * A ^ 2 = D := by
    calc d⁄dX ℚ H * A ^ 2 = (d⁄dX ℚ H * A) * A := by ring
      _ = (1 - H * A') * A := by linear_combination A * hHA'
      _ = A - (H * A) * A' := by ring
      _ = D := by rw [hHA]
  let G' := d⁄dX ℚ G
  let G'' := d⁄dX ℚ G'
  have hG'H' : G'.subst H * d⁄dX ℚ H = 1 := by
    have h := congrArg (d⁄dX ℚ) hGH
    rw [derivative_subst hHs, derivative_X] at h
    exact h
  have hG'H : G'.subst H = A ^ 2 * D⁻¹ := by
    calc G'.subst H = G'.subst H * (D * D⁻¹) := by rw [hDDinv, mul_one]
      _ = G'.subst H * ((d⁄dX ℚ H * A ^ 2) * D⁻¹) := by rw [hH'A2]
      _ = (G'.subst H * d⁄dX ℚ H) * (A ^ 2 * D⁻¹) := by ring
      _ = A ^ 2 * D⁻¹ := by rw [hG'H', one_mul]
  have hD' : d⁄dX ℚ D = - (X * A'') := by
    dsimp only [D]
    rw [Derivation.map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X, mul_one]
    dsimp only [A', A'']
    ring
  have hG''H' : G''.subst H * d⁄dX ℚ H =
      (C 2 * A * A' * D + A ^ 2 * X * A'') * D⁻¹ ^ 2 := by
    have h := congrArg (d⁄dX ℚ) hG'H
    rw [derivative_subst hHs] at h
    conv_rhs at h =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_pow, derivative_inv', hD']
    rw [h]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, map_ofNat]
    dsimp only [A']
    linear_combination -(2 * A * d⁄dX ℚ A * D⁻¹) * hDDinv
  have hG''H : G''.subst H =
      A ^ 3 * (C 2 * A * A' - C 2 * X * A' ^ 2 + X * A * A'') * D⁻¹ ^ 3 := by
    have hnum : C 2 * A * A' * D + A ^ 2 * X * A'' =
        A * (C 2 * A * A' - C 2 * X * A' ^ 2 + X * A * A'') := by
      dsimp only [D]; ring
    calc G''.subst H = G''.subst H * (D * D⁻¹) := by rw [hDDinv, mul_one]
      _ = (G''.subst H * d⁄dX ℚ H) * (A ^ 2 * D⁻¹) := by rw [← hH'A2]; ring
      _ = ((C 2 * A * A' * D + A ^ 2 * X * A'') * D⁻¹ ^ 2) * (A ^ 2 * D⁻¹) := by rw [hG''H']
      _ = A ^ 3 * (C 2 * A * A' - C 2 * X * A' ^ 2 + X * A * A'') * D⁻¹ ^ 3 := by
        rw [hnum]; ring
  let F : ℚ⟦X⟧ := G - X - X * G * G' - X ^ 2 * G' ^ 2 - X ^ 2 * G * G''
  have hFH_mul : D ^ 3 * A * F.subst H = 0 := by
    have hF_subst : F.subst H =
        X - X * A⁻¹ - X * A⁻¹ * X * (A ^ 2 * D⁻¹) -
          (X * A⁻¹) ^ 2 * (A ^ 2 * D⁻¹) ^ 2 -
          (X * A⁻¹) ^ 2 * X * (A ^ 3 * (C 2 * A * A' - C 2 * X * A' ^ 2 + X * A * A'') * D⁻¹ ^ 3) := by
      dsimp only [F]
      rw [← coe_substAlgHom hHs]
      simp only [map_sub, map_mul, map_pow, coe_substAlgHom, subst_X hHs, hGH, hG'H, hG''H]
      dsimp only [H]
    rw [hF_subst]
    have hAAinv : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A hA_ne
    have hode : D ^ 3 * (A - 1) =
        X * A ^ 2 * (C 2 * A ^ 2 - X * A * A' - X ^ 2 * A' ^ 2 + X ^ 2 * A * A'') :=
      hode0
    have ht1 : D ^ 3 * A * (X - X * A⁻¹) = X * D ^ 3 * (A - 1) := by
      calc D ^ 3 * A * (X - X * A⁻¹)
          = X * D ^ 3 * A - X * D ^ 3 * (A * A⁻¹) := by ring
        _ = X * D ^ 3 * A - X * D ^ 3 * 1 := by rw [hAAinv]
        _ = X * D ^ 3 * (A - 1) := by ring
    have ht2 : D ^ 3 * A * (X * A⁻¹ * X * (A ^ 2 * D⁻¹)) = X ^ 2 * D ^ 2 * A ^ 2 := by
      calc D ^ 3 * A * (X * A⁻¹ * X * (A ^ 2 * D⁻¹))
          = X ^ 2 * D ^ 2 * (D * D⁻¹) * A ^ 2 * (A * A⁻¹) := by ring
        _ = X ^ 2 * D ^ 2 * A ^ 2 := by rw [hDDinv, hAAinv, mul_one, mul_one]
    have ht3 : D ^ 3 * A * ((X * A⁻¹) ^ 2 * (A ^ 2 * D⁻¹) ^ 2) = X ^ 2 * D * A ^ 3 := by
      calc D ^ 3 * A * ((X * A⁻¹) ^ 2 * (A ^ 2 * D⁻¹) ^ 2)
          = X ^ 2 * D * (D * D⁻¹) ^ 2 * A ^ 3 * (A * A⁻¹) ^ 2 := by ring
        _ = X ^ 2 * D * A ^ 3 := by rw [hDDinv, hAAinv]; ring
    have ht4 : D ^ 3 * A * ((X * A⁻¹) ^ 2 * X *
        (A ^ 3 * (C 2 * A * A' - C 2 * X * A' ^ 2 + X * A * A'') * D⁻¹ ^ 3)) =
        X ^ 3 * A ^ 2 * (C 2 * A * A' - C 2 * X * A' ^ 2 + X * A * A'') := by
      calc D ^ 3 * A * ((X * A⁻¹) ^ 2 * X *
            (A ^ 3 * (C 2 * A * A' - C 2 * X * A' ^ 2 + X * A * A'') * D⁻¹ ^ 3))
          = X ^ 3 * (D * D⁻¹) ^ 3 * A ^ 2 * (A * A⁻¹) ^ 2 *
              (C 2 * A * A' - C 2 * X * A' ^ 2 + X * A * A'') := by ring
        _ = X ^ 3 * A ^ 2 * (C 2 * A * A' - C 2 * X * A' ^ 2 + X * A * A'') := by
            rw [hDDinv, hAAinv]; ring
    have hcomb : D ^ 3 * A * (X - X * A⁻¹ - X * A⁻¹ * X * (A ^ 2 * D⁻¹) -
          (X * A⁻¹) ^ 2 * (A ^ 2 * D⁻¹) ^ 2 -
          (X * A⁻¹) ^ 2 * X * (A ^ 3 * (C 2 * A * A' - C 2 * X * A' ^ 2 + X * A * A'') * D⁻¹ ^ 3)) =
        X * D ^ 3 * (A - 1) - (X ^ 2 * D ^ 2 * A ^ 2 + X ^ 2 * D * A ^ 3 +
          X ^ 3 * A ^ 2 * (C 2 * A * A' - C 2 * X * A' ^ 2 + X * A * A'')) := by
      rw [mul_sub, mul_sub, mul_sub, ht1, ht2, ht3, ht4]
      ring
    rw [hcomb]
    have hD_exp : X ^ 2 * D ^ 2 * A ^ 2 + X ^ 2 * D * A ^ 3 +
        X ^ 3 * A ^ 2 * (C 2 * A * A' - C 2 * X * A' ^ 2 + X * A * A'') =
        X * (X * A ^ 2 * (C 2 * A ^ 2 - X * A * A' - X ^ 2 * A' ^ 2 + X ^ 2 * A * A'')) := by
      dsimp only [D]
      simp only [map_ofNat]
      ring
    rw [hD_exp, ← hode]
    ring
  have hD3A_ne : D ^ 3 * A ≠ 0 := by
    apply mul_ne_zero (pow_ne_zero 3 _)
    · intro h0; have := congrArg constantCoeff h0; exact hA_ne (by simpa using this)
    · intro h0; have := congrArg constantCoeff h0; exact hD_ne (by simpa using this)
  have hFH0 : F.subst H = 0 := (mul_eq_zero.mp hFH_mul).resolve_left hD3A_ne
  have hF0 : F = 0 := a7 hH0 hH1 hFH0
  have hG_ode : C 2 * (G - X) = X * d⁄dX ℚ (X * d⁄dX ℚ (G ^ 2)) := by
    have hF' : G - X = X * G * G' + X ^ 2 * G' ^ 2 + X ^ 2 * G * G'' := by
      linear_combination hF0
    have h2 : X * d⁄dX ℚ (X * d⁄dX ℚ (G ^ 2)) =
        C 2 * (X * G * G' + X ^ 2 * G' ^ 2 + X ^ 2 * G * G'') := by
      have hd1 : d⁄dX ℚ (G ^ 2) = 2 * G * G' := by
        rw [derivative_pow]
        simp [G']
      have hd2 : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := by rw [← map_ofNat C 2, derivative_C]
      have hc2 : (C (2 : ℚ) : ℚ⟦X⟧) = 2 := map_ofNat C 2
      rw [hd1, hc2]
      dsimp only [G', G'']
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz, smul_eq_mul,
        smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd2, derivative_X]
      simp only [mul_one]
      ring
    rw [hF', h2]
  have hcoeff_G : (2 : ℚ) * coeff (n + 1) G =
      ((n : ℚ) + 1) ^ 2 * coeff (n + 1) (G ^ 2) := by
    have hc := congrArg (coeff (n + 1)) hG_ode
    have hcx : coeff (n + 1) (X : ℚ⟦X⟧) = 0 := by rw [coeff_X, if_neg (by omega)]
    rw [coeff_C_mul, map_sub, hcx, sub_zero, coeff_succ_X_mul, coeff_derivative,
      coeff_succ_X_mul, coeff_derivative] at hc
    linarith [hc]
  have hlb1 := b3 hA0 hHA hGH (m := n + 1) (k := 1) (by omega) (by omega) (by omega)
  have hlb2 := b3 hA0 hHA hGH (m := n + 1) (k := 2) (by omega) (by omega) (by omega)
  simp only [pow_one, Nat.add_sub_cancel] at hlb1
  have hsub2 : n + 1 - 2 = n - 1 := by omega
  rw [hsub2] at hlb2
  push_cast at hlb1 hlb2
  rw [one_mul] at hlb1
  calc coeff n (A ^ (n + 1))
      = ((n : ℚ) + 1) * coeff (n + 1) G := hlb1.symm
    _ = ((n : ℚ) + 1) * ((1 / 2 : ℚ) * ((n : ℚ) + 1) ^ 2 * coeff (n + 1) (G ^ 2)) := by
        congr 1; linarith [hcoeff_G]
    _ = ((n : ℚ) + 1) ^ 2 * ((1 / 2 : ℚ) * (((n : ℚ) + 1) * coeff (n + 1) (G ^ 2))) := by ring
    _ = ((n : ℚ) + 1) ^ 2 * coeff (n - 1) (A ^ (n + 1)) := by rw [hlb2]; ring

private lemma isA323693_aODE : IsA323693 aODE := by
  refine ⟨by simp [aODE, show coeff 0 E = 1 from by rw [coeff_zero_eq_constantCoeff, y]],
    ?_⟩
  intro n hn
  rw [d0]
  have hA0 : constantCoeff (l E O) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, show (0 : ℕ) = 2 * 0 from rfl, a9,
      coeff_zero_eq_constantCoeff, y]
    norm_num
  exact d1 (l E O) hA0 f4 hn

private lemma unique_isA323693 : ∀ a₁ a₂ : ℕ → ℤ, IsA323693 a₁ → IsA323693 a₂ → a₁ = a₂ := by
  intro a₁ a₂ ⟨h0₁, hrec₁⟩ ⟨h0₂, hrec₂⟩
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0₁.trans h0₂.symm
    | succ m =>
      let n := m + 1
      have hA₁0 : constantCoeff (gf a₁) = 1 := by simp [gf, h0₁]
      have hA₂0 : constantCoeff (gf a₂) = 1 := by simp [gf, h0₂]
      have hdvd : X ^ n ∣ gf a₁ - gf a₂ := X_pow_dvd_iff.mpr fun i hi => by
        simp [gf, ih i hi]
      have hpow_dvd : ∀ e : ℕ, X ^ n ∣ gf a₁ ^ e - gf a₂ ^ e := by
        intro e
        induction e with
        | zero => simp
        | succ e ihe =>
          rw [pow_succ (gf a₁) e, pow_succ (gf a₂) e,
            show gf a₁ ^ e * gf a₁ - gf a₂ ^ e * gf a₂ =
              (gf a₁ ^ e - gf a₂ ^ e) * gf a₁ + gf a₂ ^ e * (gf a₁ - gf a₂) by ring]
          exact dvd_add (dvd_mul_of_dvd_left ihe _) (dvd_mul_of_dvd_right hdvd _)
      have hprev : coeff m (gf a₁ ^ (n + 1)) = coeff m (gf a₂ ^ (n + 1)) := by
        have hdiff := X_pow_dvd_iff.mp (hpow_dvd (n + 1)) m (by omega)
        rw [map_sub, sub_eq_zero] at hdiff
        exact hdiff
      have hpow_diff : ∀ e : ℕ,
          coeff n (gf a₁ ^ e) - coeff n (gf a₂ ^ e) =
            (e : ℚ) * ((a₁ n : ℚ) - (a₂ n : ℚ)) := by
        intro e
        induction e with
        | zero => simp
        | succ e ihe =>
          have h1 : coeff n ((gf a₁ - gf a₂) * gf a₁ ^ e) =
              ((a₁ n : ℚ) - (a₂ n : ℚ)) * 1 := by
            obtain ⟨Q, hQ⟩ := hdvd
            have hQ0 : constantCoeff Q = (a₁ n : ℚ) - (a₂ n : ℚ) := by
              have hc := congrArg (coeff n) hQ
              rw [coeff_X_pow_mul', if_pos (le_refl _), Nat.sub_self,
                coeff_zero_eq_constantCoeff] at hc
              simpa [gf] using hc.symm
            rw [hQ, mul_assoc, coeff_X_pow_mul', if_pos (le_refl _), Nat.sub_self,
              coeff_zero_eq_constantCoeff, map_mul, hQ0, map_pow, hA₁0, one_pow]
          have h2 : coeff n (gf a₂ * (gf a₁ ^ e - gf a₂ ^ e)) =
              1 * (coeff n (gf a₁ ^ e) - coeff n (gf a₂ ^ e)) := by
            obtain ⟨R, hR⟩ := hpow_dvd e
            have hR0 : constantCoeff R = coeff n (gf a₁ ^ e) - coeff n (gf a₂ ^ e) := by
              have hc := congrArg (coeff n) hR
              rw [coeff_X_pow_mul', if_pos (le_refl _), Nat.sub_self,
                coeff_zero_eq_constantCoeff] at hc
              simpa using hc.symm
            rw [hR, mul_comm (gf a₂) (X ^ n * R), mul_assoc, coeff_X_pow_mul',
              if_pos (le_refl _), Nat.sub_self, coeff_zero_eq_constantCoeff, map_mul,
              hR0, hA₂0, mul_one, one_mul]
          have hsplit : gf a₁ ^ (e + 1) - gf a₂ ^ (e + 1) =
              (gf a₁ - gf a₂) * gf a₁ ^ e + gf a₂ * (gf a₁ ^ e - gf a₂ ^ e) := by ring
          have hc := congrArg (coeff n) hsplit
          rw [map_sub, map_add, h1, h2] at hc
          rw [hc, ihe]
          push_cast
          ring
      have hcur : coeff n (gf a₁ ^ (n + 1)) = coeff n (gf a₂ ^ (n + 1)) := by
        rw [hrec₁ n (by omega), hrec₂ n (by omega), show n - 1 = m by omega, hprev]
      have hz := hpow_diff (n + 1)
      rw [hcur, sub_self] at hz
      have hn0 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have ha_eq : (a₁ n : ℚ) = (a₂ n : ℚ) := by
        have := (mul_eq_zero.mp hz.symm).resolve_left hn0
        linarith
      exact Int.cast_injective ha_eq

end OMA.A323693Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a323693.main := by
  intro a ha n
  rw [OMA.A323693Proof.unique_isA323693 a OMA.A323693Proof.aODE ha
    OMA.A323693Proof.isA323693_aODE]
  exact OMA.A323693Proof.aODE_odd_part n
