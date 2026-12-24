import OMAStatements.S_mo_481673
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

namespace Mathoverflow481673

/-- The canonical primitive fifth root of unity `exp(2 * pi * I / 5)`. -/
noncomputable def zeta5 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 5)

/-- The universal degree-`(3, 2)` rational Tschirnhaus factor
`(5 u^3 - 5 u^2 + u) / (10 u^2 - 6 u + 1)` common to all three Bring quintic theta formulas. -/
noncomputable def bringFactor (u : ℂ) : ℂ :=
  (5 * u ^ 3 - 5 * u ^ 2 + u) / (10 * u ^ 2 - 6 * u + 1)

/-- The one-parameter quintic Fiedler resolvent polynomial `Q_A(U)` over `ℂ` governing the five
level-5 theta parameters `u_0, u_1, u_2, u_3, u_4`. -/
noncomputable def fiedlerResolvent (A : ℂ) : Polynomial ℂ :=
  Polynomial.C (25 * (A - 1) ^ 2) * Polynomial.X ^ 5 -
    Polynomial.C (50 * A * (A - 1)) * Polynomial.X ^ 4 +
    Polynomial.C (5 * A * (7 * A + 3)) * Polynomial.X ^ 3 -
    Polynomial.C (10 * A * (A + 3)) * Polynomial.X ^ 2 +
    Polynomial.C (A * (A + 10)) * Polynomial.X -
    Polynomial.C A

/-- The rational level-5 modular invariant `(A - 1)^4 (A^2 - 6 A + 25) / A` equal to the fourth
power `c^4` of the Bring constant in `x^5 + 5 x + c = 0` (and to `-c^4` in `x^5 - 5 x + c = 0`). -/
noncomputable def fiedlerInvariant (A : ℂ) : ℂ :=
  (A - 1) ^ 4 * (A ^ 2 - 6 * A + 25) / A

section

open Complex Polynomial
private lemma z5_pow5 : zeta5 ^ 5 = 1 := by
  rw [zeta5, ← exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (2 * ↑Real.pi * I / 5) = 2 * ↑Real.pi * I := by push_cast; ring
  rw [h, exp_two_pi_mul_I]
private lemma z5_ne1 : zeta5 ≠ 1 := by
  rw [zeta5, ne_eq, exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have him : (2 * ↑Real.pi * I / 5).im = (↑n * (2 * ↑Real.pi * I)).im := congrArg Complex.im hn
  have hlhs : (2 * ↑Real.pi * I / 5).im = 2 * Real.pi / 5 := by
    have : (2 * ↑Real.pi * I / 5 : ℂ) = ((2 * Real.pi / 5 : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, mul_I_im, ofReal_re]
  have hrhs : (↑n * (2 * ↑Real.pi * I)).im = (n : ℝ) * (2 * Real.pi) := by
    have : (↑n * (2 * ↑Real.pi * I) : ℂ) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, mul_I_im, ofReal_re]
  rw [hlhs, hrhs] at him
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : (n : ℝ) * 5 = 1 := by
    have h2 : 2 * Real.pi * ((n : ℝ) * 5) = 2 * Real.pi * 1 := by linarith
    exact mul_left_cancel₀ (by positivity) h2
  have h3 : n * 5 = 1 := by exact_mod_cast h1
  omega
private lemma z5_sum : zeta5 ^ 4 + zeta5 ^ 3 + zeta5 ^ 2 + zeta5 + 1 = 0 := by
  have h : (zeta5 - 1) * (zeta5 ^ 4 + zeta5 ^ 3 + zeta5 ^ 2 + zeta5 + 1) = 0 := by
    calc (zeta5 - 1) * (zeta5 ^ 4 + zeta5 ^ 3 + zeta5 ^ 2 + zeta5 + 1)
        = zeta5 ^ 5 - 1 := by ring
      _ = 0 := by rw [z5_pow5, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr z5_ne1)
private lemma z5_ne0 : zeta5 ≠ 0 :=
  exp_ne_zero _
private lemma star_zeta5 : starRingEnd ℂ zeta5 = zeta5 ^ 4 := by
  have h1 : starRingEnd ℂ zeta5 = exp (-(2 * ↑Real.pi * I / 5)) := by
    rw [zeta5, ← exp_conj]; congr 1
    simp only [map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I]; ring
  rw [h1]; apply mul_left_cancel₀ z5_ne0
  rw [zeta5, ← exp_add, add_neg_cancel, exp_zero, ← pow_succ', ← zeta5, z5_pow5]
private lemma z5_pmod (m : ℕ) : zeta5 ^ m = zeta5 ^ (m % 5) := by
  conv_lhs => rw [← Nat.div_add_mod m 5]
  rw [pow_add, pow_mul, z5_pow5, one_pow, one_mul]
private lemma z5_mul (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : ℂ) :
    (x0 + x1 * zeta5 + x2 * zeta5 ^ 2 + x3 * zeta5 ^ 3 + x4 * zeta5 ^ 4) *
      (y0 + y1 * zeta5 + y2 * zeta5 ^ 2 + y3 * zeta5 ^ 3 + y4 * zeta5 ^ 4) =
    (x0 * y0 + x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1) +
      (x0 * y1 + x1 * y0 + x2 * y4 + x3 * y3 + x4 * y2) * zeta5 +
      (x0 * y2 + x1 * y1 + x2 * y0 + x3 * y4 + x4 * y3) * zeta5 ^ 2 +
      (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0 + x4 * y4) * zeta5 ^ 3 +
      (x0 * y4 + x1 * y3 + x2 * y2 + x3 * y1 + x4 * y0) * zeta5 ^ 4 := by
  have h5 : zeta5 ^ 5 = 1 := z5_pow5
  have h6 : zeta5 ^ 6 = zeta5 := by rw [pow_succ, h5, one_mul]
  have h7 : zeta5 ^ 7 = zeta5 ^ 2 := by rw [pow_succ, h6]; ring
  have h8 : zeta5 ^ 8 = zeta5 ^ 3 := by rw [pow_succ, h7]; ring
  linear_combination
    (x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1) * h5 +
    (x2 * y4 + x3 * y3 + x4 * y2) * h6 +
    (x3 * y4 + x4 * y3) * h7 +
    (x4 * y4) * h8
private lemma prod_pal5 (a0 c1 c2 s t : ℂ) :
    ∏ n : Fin 5, (a0 + c1 * s * zeta5 ^ (n : ℕ) + c2 * s ^ 2 * zeta5 ^ (2 * (n : ℕ)) +
          c2 * t ^ 2 * zeta5 ^ (3 * (n : ℕ)) + c1 * t * zeta5 ^ (4 * (n : ℕ))) =
      a0 ^ 5 - 5 * a0 ^ 3 * (c1 ^ 2 * (s * t) + c2 ^ 2 * (s * t) ^ 2) +
        5 * a0 ^ 2 * (2 * c1 ^ 2 * c2 * (s * t) ^ 2 + c1 * c2 ^ 2 * (s ^ 5 + t ^ 5)) +
        5 * a0 * (c1 ^ 4 * (s * t) ^ 2 - c1 ^ 3 * c2 * (s ^ 5 + t ^ 5) -
          c1 ^ 2 * c2 ^ 2 * (s * t) ^ 3 - c1 * c2 ^ 3 * (s * t) * (s ^ 5 + t ^ 5) +
          c2 ^ 4 * (s * t) ^ 4) +
        c1 ^ 5 * (s ^ 5 + t ^ 5) - 10 * c1 ^ 4 * c2 * (s * t) ^ 3 +
        5 * c1 ^ 3 * c2 ^ 2 * (s * t) * (s ^ 5 + t ^ 5) + 10 * c1 ^ 2 * c2 ^ 3 * (s * t) ^ 4 -
        5 * c1 * c2 ^ 4 * (s * t) ^ 2 * (s ^ 5 + t ^ 5) +
        c2 ^ 5 * ((s ^ 5 + t ^ 5) ^ 2 - 2 * (s * t) ^ 5) := by
  rw [Fin.prod_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
    show ((4 : Fin 5) : ℕ) = 4 from rfl, mul_zero, pow_zero, mul_one, pow_one,
    show 2 * 2 = 4 from rfl, show 3 * 2 = 6 from rfl, show 4 * 2 = 8 from rfl,
    show 3 * 3 = 9 from rfl, show 4 * 3 = 12 from rfl, show 4 * 4 = 16 from rfl,
    z5_pmod 6, z5_pmod 8, z5_pmod 9, z5_pmod 12, z5_pmod 16,
    show 6 % 5 = 1 from rfl, show 8 % 5 = 3 from rfl, show 9 % 5 = 4 from rfl,
    show 12 % 5 = 2 from rfl]
  let e1 : ℂ := zeta5 + zeta5 ^ 4; let e2 : ℂ := zeta5 ^ 2 + zeta5 ^ 3
  have hs12 : e1 + e2 = -1 := by dsimp only [e1, e2]; linear_combination z5_sum
  have hp12 : e1 * e2 = -1 := by
    calc e1 * e2 = zeta5 ^ 3 + zeta5 ^ 4 + zeta5 ^ 6 + zeta5 ^ 7 := by dsimp only [e1, e2]; ring
      _ = -1 := by rw [z5_pmod 6, z5_pmod 7]; linear_combination z5_sum
  let p0 : ℂ := a0 ^ 2 + c1 ^ 2 * (s ^ 2 + t ^ 2) + c2 ^ 2 * (s ^ 4 + t ^ 4)
  let p1 : ℂ := a0 * c1 * (s + t) + c1 * c2 * (s ^ 3 + t ^ 3) + c2 ^ 2 * (s * t) ^ 2
  let p2 : ℂ := a0 * c2 * (s ^ 2 + t ^ 2) + c1 ^ 2 * (s * t) + c1 * c2 * (s * t) * (s + t)
  have h14 : (a0 + c1 * s * zeta5 + c2 * s ^ 2 * zeta5 ^ 2 + c2 * t ^ 2 * zeta5 ^ 3 +
      c1 * t * zeta5 ^ 4) * (a0 + c1 * s * zeta5 ^ 4 + c2 * s ^ 2 * zeta5 ^ 3 +
      c2 * t ^ 2 * zeta5 ^ 2 + c1 * t * zeta5) = p0 + p1 * e1 + p2 * e2 := by
    have h := z5_mul a0 (c1 * s) (c2 * s ^ 2) (c2 * t ^ 2) (c1 * t)
      a0 (c1 * t) (c2 * t ^ 2) (c2 * s ^ 2) (c1 * s)
    dsimp only [p0, p1, p2, e1, e2]; linear_combination h
  have h23 : (a0 + c1 * s * zeta5 ^ 2 + c2 * s ^ 2 * zeta5 ^ 4 + c2 * t ^ 2 * zeta5 +
      c1 * t * zeta5 ^ 3) * (a0 + c1 * s * zeta5 ^ 3 + c2 * s ^ 2 * zeta5 +
      c2 * t ^ 2 * zeta5 ^ 4 + c1 * t * zeta5 ^ 2) = p0 + p2 * e1 + p1 * e2 := by
    have h := z5_mul a0 (c2 * t ^ 2) (c1 * s) (c1 * t) (c2 * s ^ 2)
      a0 (c2 * s ^ 2) (c1 * t) (c1 * s) (c2 * t ^ 2)
    dsimp only [p0, p1, p2, e1, e2]; linear_combination h
  have hq : (p0 + p1 * e1 + p2 * e2) * (p0 + p2 * e1 + p1 * e2) =
      p0 ^ 2 - p0 * (p1 + p2) + 3 * p1 * p2 - p1 ^ 2 - p2 ^ 2 := by
    linear_combination (p0 * (p1 + p2) + p1 * p2 * (e1 + e2 - 1)) * hs12 +
      (p1 ^ 2 + p2 ^ 2 - 2 * p1 * p2) * hp12
  have hperm : ∀ x0 x1 x2 x3 x4 : ℂ,
      x0 * x1 * x2 * x3 * x4 = x0 * ((x1 * x4) * (x2 * x3)) := fun _ _ _ _ _ => by ring
  obtain ⟨u, hu⟩ : ∃ x, x = s + t := ⟨_, rfl⟩; obtain ⟨v, hv⟩ : ∃ x, x = s * t := ⟨_, rfl⟩
  have hw : s ^ 5 + t ^ 5 = u ^ 5 - 5 * u ^ 3 * v + 5 * u * v ^ 2 := by rw [hu, hv]; ring
  have hp0 : p0 = a0 ^ 2 + c1 ^ 2 * (u ^ 2 - 2 * v) +
      c2 ^ 2 * (u ^ 4 - 4 * u ^ 2 * v + 2 * v ^ 2) :=
    by dsimp only [p0]; rw [hu, hv]; ring
  have hp1 : p1 = a0 * c1 * u + c1 * c2 * (u ^ 3 - 3 * u * v) + c2 ^ 2 * v ^ 2 := by
    dsimp only [p1]; rw [hu, hv]; ring
  have hp2 : p2 = a0 * c2 * (u ^ 2 - 2 * v) + c1 ^ 2 * v + c1 * c2 * v * u := by
    dsimp only [p2]; rw [hu, hv]; ring
  have hf0 : a0 + c1 * s + c2 * s ^ 2 + c2 * t ^ 2 + c1 * t =
      a0 + c1 * u + c2 * (u ^ 2 - 2 * v) := by rw [hu, hv]; ring
  rw [hperm, h14, h23, hq, hf0, hp0, hp1, hp2, hw, ← hv]; ring
private lemma p5_smp (d U V : ℂ) :
    ∏ n : Fin 5, (d + U * zeta5 ^ (n : ℕ) + V * zeta5 ^ (4 * (n : ℕ))) =
      d ^ 5 + U ^ 5 + V ^ 5 - 5 * d ^ 3 * (U * V) + 5 * d * (U * V) ^ 2 := by
  have h := prod_pal5 d 1 0 U V
  have heq : ∀ n : Fin 5, d + U * zeta5 ^ (n : ℕ) + V * zeta5 ^ (4 * (n : ℕ)) =
      d + 1 * U * zeta5 ^ (n : ℕ) + 0 * U ^ 2 * zeta5 ^ (2 * (n : ℕ)) +
        0 * V ^ 2 * zeta5 ^ (3 * (n : ℕ)) + 1 * V * zeta5 ^ (4 * (n : ℕ)) := fun _ => by ring
  simp_rw [heq]
  rw [h]; ring
private lemma fRes_ev (A u : ℂ) :
    (fiedlerResolvent A).eval u =
      25 * (A - 1) ^ 2 * u ^ 5 - 50 * A * (A - 1) * u ^ 4 + 5 * A * (7 * A + 3) * u ^ 3 -
        10 * A * (A + 3) * u ^ 2 + A * (A + 10) * u - A := by
  simp only [fiedlerResolvent, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
private lemma dp_den {b d U V : ℂ} (hd : d ≠ 0)
    (hUV : U * V = b ^ 2 - d ^ 2)
    (hU5V5 : d * (U ^ 5 + V ^ 5) = (b ^ 2 - d ^ 2) * (b ^ 4 - 4 * b ^ 2 * d ^ 2 + 11 * d ^ 4)) :
    d ^ 2 * ∏ n : Fin 5,
        ((d + U * zeta5 ^ (n : ℕ) + V * zeta5 ^ (4 * (n : ℕ))) ^ 2 - 4 * b ^ 2 + 5 * d ^ 2) =
      (b ^ 4 - 4 * b ^ 2 * d ^ 2 + 5 * d ^ 4) * (b ^ 4 + 20 * b ^ 2 * d ^ 2 - 25 * d ^ 4) ^ 2 := by
  let s := U / d; let t := V / d; let x := (b / d) ^ 2 - 1
  have hst : s * t = x := by dsimp only [s, t, x]; field_simp [hd]; linear_combination hUV
  have hs5t5 : s ^ 5 + t ^ 5 = x * (x ^ 2 - 2 * x + 8) := by
    dsimp only [s, t, x]; field_simp [hd]; linear_combination hU5V5
  have hterm : ∀ n : Fin 5,
      (d + U * zeta5 ^ (n : ℕ) + V * zeta5 ^ (4 * (n : ℕ))) ^ 2 - 4 * b ^ 2 + 5 * d ^ 2 =
      d ^ 2 * ((2 - 2 * x) + 2 * s * zeta5 ^ (n : ℕ) + 1 * s ^ 2 * zeta5 ^ (2 * (n : ℕ)) +
        1 * t ^ 2 * zeta5 ^ (3 * (n : ℕ)) + 2 * t * zeta5 ^ (4 * (n : ℕ))) := by
    intro n; have hU : U = d * s := by dsimp only [s]; field_simp
    have hV : V = d * t := by dsimp only [t]; field_simp
    have hb : b ^ 2 = d ^ 2 * (1 + x) := by dsimp only [x]; field_simp; ring
    have hz5n : zeta5 ^ (n : ℕ) * zeta5 ^ (4 * (n : ℕ)) = 1 := by
      rw [← pow_add, show (n : ℕ) + 4 * (n : ℕ) = 5 * (n : ℕ) by omega, pow_mul, z5_pow5,
        one_pow]
    have hz8n : (zeta5 ^ (4 * (n : ℕ))) ^ 2 = zeta5 ^ (3 * (n : ℕ)) := by
      rw [← pow_mul, show 4 * (n : ℕ) * 2 = 5 * (n : ℕ) + 3 * (n : ℕ) by omega, pow_add, pow_mul,
        z5_pow5, one_pow, one_mul]
    have hz2n : (zeta5 ^ (n : ℕ)) ^ 2 = zeta5 ^ (2 * (n : ℕ)) := by rw [← pow_mul, mul_comm]
    rw [hU, hV, hb]
    calc (d + d * s * zeta5 ^ (n : ℕ) + d * t * zeta5 ^ (4 * (n : ℕ))) ^ 2 -
          4 * (d ^ 2 * (1 + x)) + 5 * d ^ 2
        = d ^ 2 * (2 - 4 * x + 2 * (s * t) * (zeta5 ^ (n : ℕ) * zeta5 ^ (4 * (n : ℕ))) +
            2 * s * zeta5 ^ (n : ℕ) + s ^ 2 * ((zeta5 ^ (n : ℕ)) ^ 2) +
            t ^ 2 * ((zeta5 ^ (4 * (n : ℕ))) ^ 2) + 2 * t * zeta5 ^ (4 * (n : ℕ))) := by ring
      _ = _ := by rw [hz5n, hz8n, hz2n, hst]; ring
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prod_pal5, hst, hs5t5]
  have hpoly : (2 - 2 * x) ^ 5 - 5 * (2 - 2 * x) ^ 3 * (2 ^ 2 * x + 1 ^ 2 * x ^ 2) +
      5 * (2 - 2 * x) ^ 2 * (2 * 2 ^ 2 * 1 * x ^ 2 + 2 * 1 ^ 2 * (x * (x ^ 2 - 2 * x + 8))) +
      5 * (2 - 2 * x) * (2 ^ 4 * x ^ 2 - 2 ^ 3 * 1 * (x * (x ^ 2 - 2 * x + 8)) -
        2 ^ 2 * 1 ^ 2 * x ^ 3 - 2 * 1 ^ 3 * x * (x * (x ^ 2 - 2 * x + 8)) + 1 ^ 4 * x ^ 4) +
      2 ^ 5 * (x * (x ^ 2 - 2 * x + 8)) - 10 * 2 ^ 4 * 1 * x ^ 3 +
      5 * 2 ^ 3 * 1 ^ 2 * x * (x * (x ^ 2 - 2 * x + 8)) + 10 * 2 ^ 2 * 1 ^ 3 * x ^ 4 -
      5 * 2 * 1 ^ 4 * x ^ 2 * (x * (x ^ 2 - 2 * x + 8)) +
      1 ^ 5 * ((x * (x ^ 2 - 2 * x + 8)) ^ 2 - 2 * x ^ 5) =
      (x ^ 2 - 2 * x + 2) * (x ^ 2 + 22 * x - 4) ^ 2 := by ring
  rw [hpoly]; dsimp only [x]
  field_simp [hd]
  ring
private lemma diss_res {b d U V : ℂ} (hb : b ≠ 0) (hd : d ≠ 0)
    (hbd : b ^ 2 ≠ d ^ 2) (h5bd : 5 * d ^ 2 ≠ b ^ 2)
    (hrem : b ^ 4 - 4 * b ^ 2 * d ^ 2 + 5 * d ^ 4 ≠ 0)
    (hlem : b ^ 4 + 20 * b ^ 2 * d ^ 2 - 25 * d ^ 4 ≠ 0)
    (hUV : U * V = b ^ 2 - d ^ 2)
    (hU5V5 : d * (U ^ 5 + V ^ 5) = (b ^ 2 - d ^ 2) * (b ^ 4 - 4 * b ^ 2 * d ^ 2 + 11 * d ^ 4)) :
    let a : Fin 5 → ℂ := fun n => d + U * zeta5 ^ (n : ℕ) + V * zeta5 ^ (4 * (n : ℕ))
    let den : Fin 5 → ℂ := fun n => a n ^ 2 - 4 * b ^ 2 + 5 * d ^ 2
    let u : Fin 5 → ℂ := fun n => (a n * d - b ^ 2) / den n; let m : ℂ := b ^ 2 / d ^ 2
    let A : ℂ := 25 * (m - 1) / (m * (5 - m))
    A ≠ 0 ∧ A ≠ 1 ∧ (∀ n : Fin 5, den n ≠ 0) ∧
      C (25 * (A - 1) ^ 2) * ∏ n : Fin 5, (X - C (u n)) = fiedlerResolvent A := by
  intro a den u m A; have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hm0 : m ≠ 0 := div_ne_zero (pow_ne_zero 2 hb) hd2
  have hm1 : m - 1 ≠ 0 := by
    dsimp only [m]; rw [div_sub_one hd2]; exact div_ne_zero (sub_ne_zero.mpr hbd) hd2
  have h5m : 5 - m ≠ 0 := by
    dsimp only [m]; rw [sub_div' hd2]
    exact div_ne_zero (by simpa only [mul_comm (d ^ 2) 5] using sub_ne_zero.mpr h5bd) hd2
  have hm5m : m * (5 - m) ≠ 0 := mul_ne_zero hm0 h5m
  have hA0 : A ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hm1) hm5m
  have hAm1_eq : A - 1 = (b ^ 4 + 20 * b ^ 2 * d ^ 2 - 25 * d ^ 4) / (d ^ 4 * (m * (5 - m))) := by
    have hm5d : d ^ 4 * (m * (5 - m)) = b ^ 2 * (5 * d ^ 2 - b ^ 2) := by
      dsimp only [m]; field_simp [hd2]
    have hA_d : A = 25 * d ^ 2 * (b ^ 2 - d ^ 2) / (b ^ 2 * (5 * d ^ 2 - b ^ 2)) := by
      rw [← hm5d]; dsimp only [A, m]; field_simp [hd2, hm5m]
    have hden5 : b ^ 2 * (5 * d ^ 2 - b ^ 2) ≠ 0 := hm5d ▸ mul_ne_zero (pow_ne_zero 4 hd) hm5m
    rw [hm5d, hA_d, div_sub_one hden5]; congr 1; ring
  have hA1 : A ≠ 1 := by
    rw [← sub_ne_zero, hAm1_eq]; exact div_ne_zero hlem (mul_ne_zero (pow_ne_zero 4 hd) hm5m)
  have hden_prod : d ^ 2 * ∏ n : Fin 5, den n = (b ^ 4 - 4 * b ^ 2 * d ^ 2 + 5 * d ^ 4) *
        (b ^ 4 + 20 * b ^ 2 * d ^ 2 - 25 * d ^ 4) ^ 2 :=
    dp_den hd hUV hU5V5
  have hden_ne : ∀ n : Fin 5, den n ≠ 0 := by
    intro n hn
    have h0 : d ^ 2 * ∏ k : Fin 5, den k = 0 := by
      rw [Finset.prod_eq_zero (Finset.mem_univ n) hn, mul_zero]
    rw [hden_prod] at h0; exact mul_ne_zero hrem (pow_ne_zero 2 hlem) h0
  refine ⟨hA0, hA1, hden_ne, ?_⟩
  apply Polynomial.funext
  intro w; rw [eval_mul, eval_C, eval_prod, fRes_ev]
  simp only [eval_sub, eval_X, eval_C]; let s := U / d
  let t := V / d; let x := m - 1
  have hst : s * t = x := by dsimp only [s, t, x, m]; field_simp; linear_combination hUV
  have hs5t5 : s ^ 5 + t ^ 5 = x * (x ^ 2 - 2 * x + 8) := by
    dsimp only [s, t, x, m]; field_simp; linear_combination hU5V5
  have hnum_prod : ∏ n : Fin 5, (w * den n - (a n * d - b ^ 2)) = (d ^ 2) ^ 5 * ∏ n : Fin 5,
          ((x + (2 - 2 * x) * w) + (2 * w - 1) * s * zeta5 ^ (n : ℕ) +
            w * s ^ 2 * zeta5 ^ (2 * (n : ℕ)) + w * t ^ 2 * zeta5 ^ (3 * (n : ℕ)) +
            (2 * w - 1) * t * zeta5 ^ (4 * (n : ℕ))) := by
    have hconst : ∀ z : ℂ, z ^ 5 = ∏ _n : Fin 5, z := fun z => by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ => ?_
    dsimp only [den, a]; have hU : U = d * s := by dsimp only [s]; field_simp
    have hV : V = d * t := by dsimp only [t]; field_simp
    have hb2 : b ^ 2 = d ^ 2 * (1 + x) := by dsimp only [x, m]; field_simp; ring
    have hz5n : zeta5 ^ (n : ℕ) * zeta5 ^ (4 * (n : ℕ)) = 1 := by
      rw [← pow_add, show (n : ℕ) + 4 * (n : ℕ) = 5 * (n : ℕ) by omega, pow_mul, z5_pow5,
        one_pow]
    have hz8n : (zeta5 ^ (4 * (n : ℕ))) ^ 2 = zeta5 ^ (3 * (n : ℕ)) := by
      rw [← pow_mul, show 4 * (n : ℕ) * 2 = 5 * (n : ℕ) + 3 * (n : ℕ) by omega, pow_add, pow_mul,
        z5_pow5, one_pow, one_mul]
    have hz2n : (zeta5 ^ (n : ℕ)) ^ 2 = zeta5 ^ (2 * (n : ℕ)) := by rw [← pow_mul, mul_comm]
    rw [hU, hV, hb2]
    calc w * ((d + d * s * zeta5 ^ (n : ℕ) + d * t * zeta5 ^ (4 * (n : ℕ))) ^ 2 -
            4 * (d ^ 2 * (1 + x)) + 5 * d ^ 2) -
          ((d + d * s * zeta5 ^ (n : ℕ) + d * t * zeta5 ^ (4 * (n : ℕ))) * d - d ^ 2 * (1 + x))
        = d ^ 2 * (x + (2 - 4 * x) * w +
            2 * w * (s * t) * (zeta5 ^ (n : ℕ) * zeta5 ^ (4 * (n : ℕ))) +
            (2 * w - 1) * s * zeta5 ^ (n : ℕ) + w * s ^ 2 * ((zeta5 ^ (n : ℕ)) ^ 2) +
            w * t ^ 2 * ((zeta5 ^ (4 * (n : ℕ))) ^ 2) +
            (2 * w - 1) * t * zeta5 ^ (4 * (n : ℕ))) := by ring
      _ = _ := by rw [hz5n, hz8n, hz2n, hst]; ring
  have hprod_div : (∏ n : Fin 5, (w - u n)) * ∏ n : Fin 5, den n =
      ∏ n : Fin 5, (w * den n - (a n * d - b ^ 2)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ => ?_
    dsimp only [u]; rw [sub_mul, div_mul_cancel₀ _ (hden_ne n)]
  have hD1 : (1 + x) * (4 - x) = m * (5 - m) := by dsimp only [x]; ring
  have hD1_ne : (1 + x) * (4 - x) ≠ 0 := hD1.symm ▸ hm5m
  have hcirc : 25 * ∏ n : Fin 5, ((x + (2 - 2 * x) * w) + (2 * w - 1) * s * zeta5 ^ (n : ℕ) +
        w * s ^ 2 * zeta5 ^ (2 * (n : ℕ)) + w * t ^ 2 * zeta5 ^ (3 * (n : ℕ)) +
        (2 * w - 1) * t * zeta5 ^ (4 * (n : ℕ))) =
      (x ^ 2 - 2 * x + 2) * ((1 + x) * (4 - x)) ^ 2 *
        (25 * (A - 1) ^ 2 * w ^ 5 - 50 * A * (A - 1) * w ^ 4 + 5 * A * (7 * A + 3) * w ^ 3 -
          10 * A * (A + 3) * w ^ 2 + A * (A + 10) * w - A) := by
    rw [prod_pal5, hst, hs5t5]
    have hA_eq : A = 25 * x / ((1 + x) * (4 - x)) := by dsimp only [A, x]; rw [hD1]
    obtain ⟨D, hD⟩ : ∃ z : ℂ, z = (1 + x) * (4 - x) := ⟨_, rfl⟩
    have hD0 : D ≠ 0 := hD ▸ hD1_ne
    have hrhs : D ^ 2 * (25 * (A - 1) ^ 2 * w ^ 5 - 50 * A * (A - 1) * w ^ 4 +
          5 * A * (7 * A + 3) * w ^ 3 - 10 * A * (A + 3) * w ^ 2 + A * (A + 10) * w - A) =
        25 * (25 * x - D) ^ 2 * w ^ 5 - 1250 * x * (25 * x - D) * w ^ 4 +
          125 * x * (175 * x + 3 * D) * w ^ 3 - 250 * x * (25 * x + 3 * D) * w ^ 2 +
          25 * x * (25 * x + 10 * D) * w - 25 * x * D := by
      rw [hA_eq, ← hD]; field_simp [hD0]; ring
    rw [← hD, mul_assoc (x ^ 2 - 2 * x + 2), hrhs, hD]; ring
  have hdp_ne : ∏ n : Fin 5, den n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => hden_ne n
  apply mul_right_cancel₀ (mul_ne_zero hd2 hdp_ne)
  have hlhs_d : (25 * (A - 1) ^ 2 * ∏ n : Fin 5, (w - u n)) * (d ^ 2 * ∏ n : Fin 5, den n) =
      25 * (A - 1) ^ 2 * d ^ 2 * ((∏ n : Fin 5, (w - u n)) * ∏ n : Fin 5, den n) := by ring
  rw [hlhs_d, hprod_div, hnum_prod, hden_prod]
  have hmul : 25 * (A - 1) ^ 2 * d ^ 2 * ((d ^ 2) ^ 5 * ∏ n : Fin 5,
      ((x + (2 - 2 * x) * w) + (2 * w - 1) * s * zeta5 ^ (n : ℕ) +
        w * s ^ 2 * zeta5 ^ (2 * (n : ℕ)) + w * t ^ 2 * zeta5 ^ (3 * (n : ℕ)) +
        (2 * w - 1) * t * zeta5 ^ (4 * (n : ℕ)))) =
      (A - 1) ^ 2 * d ^ 12 * (25 * ∏ n : Fin 5,
        ((x + (2 - 2 * x) * w) + (2 * w - 1) * s * zeta5 ^ (n : ℕ) +
          w * s ^ 2 * zeta5 ^ (2 * (n : ℕ)) + w * t ^ 2 * zeta5 ^ (3 * (n : ℕ)) +
          (2 * w - 1) * t * zeta5 ^ (4 * (n : ℕ)))) := by ring
  rw [hmul, hcirc]
  have hscale : (A - 1) ^ 2 * d ^ 12 * ((x ^ 2 - 2 * x + 2) * ((1 + x) * (4 - x)) ^ 2) =
      (b ^ 4 - 4 * b ^ 2 * d ^ 2 + 5 * d ^ 4) * (b ^ 4 + 20 * b ^ 2 * d ^ 2 - 25 * d ^ 4) ^ 2 := by
    rw [hAm1_eq, hD1]
    have hxrem : d ^ 4 * (x ^ 2 - 2 * x + 2) = b ^ 4 - 4 * b ^ 2 * d ^ 2 + 5 * d ^ 4 := by
      dsimp only [x, m]; field_simp; ring
    have hd4m : d ^ 4 * (m * (5 - m)) ≠ 0 := mul_ne_zero (pow_ne_zero 4 hd) hm5m
    field_simp [hd4m]; linear_combination (b ^ 4 + 20 * b ^ 2 * d ^ 2 - 25 * d ^ 4) ^ 2 * hxrem
  linear_combination
    (25 * (A - 1) ^ 2 * w ^ 5 - 50 * A * (A - 1) * w ^ 4 + 5 * A * (7 * A + 3) * w ^ 3 -
      10 * A * (A + 3) * w ^ 2 + A * (A + 10) * w - A) * hscale
private lemma fRes_d (A : ℂ) :
    (10 : ℂ) ^ 5 * (fiedlerResolvent A).eval ((3 + I) / 10) *
      (fiedlerResolvent A).eval ((3 - I) / 10) =
      25 * (A - 1) ^ 2 * (A ^ 2 - 6 * A + 25) := by
  have h1p : (3 + I : ℂ) ^ 2 = 8 + 6 * I := by linear_combination (I_sq : I ^ 2 = -1)
  have h3p : (3 + I : ℂ) ^ 3 = 18 + 26 * I := by
    calc (3 + I : ℂ) ^ 3 = (3 + I) ^ 2 * (3 + I) := by ring
      _ = (8 + 6 * I) * (3 + I) := by rw [h1p]
      _ = 18 + 26 * I := by linear_combination 6 * (I_sq : I ^ 2 = -1)
  have h4p : (3 + I : ℂ) ^ 4 = 28 + 96 * I := by
    calc (3 + I : ℂ) ^ 4 = ((3 + I) ^ 2) ^ 2 := by ring
      _ = (8 + 6 * I) ^ 2 := by rw [h1p]
      _ = 28 + 96 * I := by linear_combination 36 * (I_sq : I ^ 2 = -1)
  have h5p : (3 + I : ℂ) ^ 5 = -12 + 316 * I := by
    calc (3 + I : ℂ) ^ 5 = (3 + I) ^ 4 * (3 + I) := by ring
      _ = (28 + 96 * I) * (3 + I) := by rw [h4p]
      _ = -12 + 316 * I := by linear_combination 96 * (I_sq : I ^ 2 = -1)
  have he1 : (fiedlerResolvent A).eval ((3 + I) / 10) =
      (A - 1) * (-13 + 9 * I) * (A - (3 - 4 * I)) / 1000 := by
    rw [fRes_ev, div_pow, div_pow, div_pow, div_pow, h1p, h3p, h4p, h5p]
    linear_combination (-(A - 1) * 36 / 1000) * (I_sq : I ^ 2 = -1)
  have h1m : (3 - I : ℂ) ^ 2 = 8 - 6 * I := by linear_combination (I_sq : I ^ 2 = -1)
  have h3m : (3 - I : ℂ) ^ 3 = 18 - 26 * I := by
    calc (3 - I : ℂ) ^ 3 = (3 - I) ^ 2 * (3 - I) := by ring
      _ = (8 - 6 * I) * (3 - I) := by rw [h1m]
      _ = 18 - 26 * I := by linear_combination 6 * (I_sq : I ^ 2 = -1)
  have h4m : (3 - I : ℂ) ^ 4 = 28 - 96 * I := by
    calc (3 - I : ℂ) ^ 4 = ((3 - I) ^ 2) ^ 2 := by ring
      _ = (8 - 6 * I) ^ 2 := by rw [h1m]
      _ = 28 - 96 * I := by linear_combination 36 * (I_sq : I ^ 2 = -1)
  have h5m : (3 - I : ℂ) ^ 5 = -12 - 316 * I := by
    calc (3 - I : ℂ) ^ 5 = (3 - I) ^ 4 * (3 - I) := by ring
      _ = (28 - 96 * I) * (3 - I) := by rw [h4m]
      _ = -12 - 316 * I := by linear_combination 96 * (I_sq : I ^ 2 = -1)
  have he2 : (fiedlerResolvent A).eval ((3 - I) / 10) =
      (A - 1) * (-13 - 9 * I) * (A - (3 + 4 * I)) / 1000 := by
    rw [fRes_ev, div_pow, div_pow, div_pow, div_pow, h1m, h3m, h4m, h5m]
    linear_combination (-(A - 1) * 36 / 1000) * (I_sq : I ^ 2 = -1)
  have hnorm : (-13 + 9 * I : ℂ) * (-13 - 9 * I) = 250 := by
    linear_combination -81 * (I_sq : I ^ 2 = -1)
  have hquad : (A - (3 - 4 * I)) * (A - (3 + 4 * I)) = A ^ 2 - 6 * A + 25 := by
    linear_combination -16 * (I_sq : I ^ 2 = -1)
  rw [he1, he2]
  calc (10 : ℂ) ^ 5 * ((A - 1) * (-13 + 9 * I) * (A - (3 - 4 * I)) / 1000) *
        ((A - 1) * (-13 - 9 * I) * (A - (3 + 4 * I)) / 1000)
      = (A - 1) ^ 2 * ((-13 + 9 * I) * (-13 - 9 * I)) *
          ((A - (3 - 4 * I)) * (A - (3 + 4 * I))) / 10 := by ring
    _ = _ := by rw [hnorm, hquad]; ring
private lemma cubic_prod_quad {v1 v2 v3 e1 f2 f3 a b c : ℂ}
    (he1 : v1 + v2 + v3 = e1) (he2 : 5 * (v1 * v2 + v2 * v3 + v3 * v1) = f2)
    (he3 : 5 * (v1 * v2 * v3) = f3) :
    25 * ((a * v1 ^ 2 + b * v1 + c) * (a * v2 ^ 2 + b * v2 + c) * (a * v3 ^ 2 + b * v3 + c)) =
      a ^ 2 * (a * f3 ^ 2 + b * f2 * f3 + c * (f2 ^ 2 - 10 * e1 * f3)) +
        a * (5 * b ^ 2 * e1 * f3 + b * c * (5 * e1 * f2 - 15 * f3) +
          c ^ 2 * (25 * e1 ^ 2 - 10 * f2)) +
        (5 * b ^ 3 * f3 + 5 * b ^ 2 * c * f2 + 25 * b * c ^ 2 * e1 + 25 * c ^ 3) := by
  rw [← he1, ← he2, ← he3]; ring
private lemma fRes_m3 {A R v : ℂ}
    (hv : 5 * v ^ 3 - 5 * v ^ 2 + v - R * (10 * v ^ 2 - 6 * v + 1) = 0) :
    (fiedlerResolvent A).eval v = (15 + 75 * R + 180 * R ^ 2 + 200 * R ^ 3 +
          A * (-5 + 20 * R - 160 * R ^ 2 - 400 * R ^ 3) +
          A ^ 2 * (5 * R - 20 * R ^ 2 + 200 * R ^ 3)) * v ^ 2 +
        (-4 - 33 * R - 94 * R ^ 2 - 120 * R ^ 3 + A * (5 - 22 * R + 68 * R ^ 2 + 240 * R ^ 3) +
          A ^ 2 * (-5 * R + 26 * R ^ 2 - 120 * R ^ 3)) * v +
        (4 * R + 14 * R ^ 2 + 20 * R ^ 3 + A * (-1 + 5 * R - 8 * R ^ 2 - 40 * R ^ 3) +
          A ^ 2 * (R - 6 * R ^ 2 + 20 * R ^ 3)) := by
  rw [fRes_ev]
  have h1 : 5 * v ^ 3 = (5 + 10 * R) * v ^ 2 - (1 + 6 * R) * v + R := by linear_combination hv
  have h2 : 25 * v ^ 4 = (20 + 70 * R + 100 * R ^ 2) * v ^ 2 + (-5 - 35 * R - 60 * R ^ 2) * v +
        (5 * R + 10 * R ^ 2) := by
    calc 25 * v ^ 4 = 5 * v * (5 * v ^ 3) := by ring
      _ = 5 * v * ((5 + 10 * R) * v ^ 2 - (1 + 6 * R) * v + R) := by rw [h1]
      _ = (5 + 10 * R) * (5 * v ^ 3) - 5 * (1 + 6 * R) * v ^ 2 + 5 * R * v := by ring
      _ = _ := by rw [h1]; ring
  have h3 : 25 * v ^ 5 = (15 + 75 * R + 180 * R ^ 2 + 200 * R ^ 3) * v ^ 2 +
        (-4 - 33 * R - 94 * R ^ 2 - 120 * R ^ 3) * v +
        (4 * R + 14 * R ^ 2 + 20 * R ^ 3) := by
    calc 25 * v ^ 5 = v * (25 * v ^ 4) := by ring
      _ = v * ((20 + 70 * R + 100 * R ^ 2) * v ^ 2 + (-5 - 35 * R - 60 * R ^ 2) * v +
            (5 * R + 10 * R ^ 2)) := by rw [h2]
      _ = (4 + 14 * R + 20 * R ^ 2) * (5 * v ^ 3) +
            (-5 - 35 * R - 60 * R ^ 2) * v ^ 2 + (5 * R + 10 * R ^ 2) * v := by ring
      _ = _ := by rw [h1]; ring
  linear_combination
    (A - 1) ^ 2 * h3 - 2 * A * (A - 1) * h2 + A * (7 * A + 3) * h1
private lemma monic_cubic_has_root (b2 b1 b0 : ℂ) :
    ∃ v : ℂ, v ^ 3 - b2 * v ^ 2 + b1 * v - b0 = 0 := by
  let p : ℂ := b1 - b2 ^ 2 / 3; let q : ℂ := -b0 + b2 * b1 / 3 - 2 * b2 ^ 3 / 27
  suffices hw : ∃ w : ℂ, w ^ 3 + p * w + q = 0 by
    obtain ⟨w, hw⟩ := hw
    exact ⟨w + b2 / 3, by dsimp only [p, q] at hw; linear_combination hw⟩
  by_cases hp : p = 0
  · refine ⟨(-q) ^ ((1 : ℂ) / 3), ?_⟩
    rw [hp, zero_mul, add_zero, ← cpow_nat_mul,
      show ((3 : ℕ) : ℂ) * (1 / 3) = 1 by norm_num, cpow_one, neg_add_cancel]
  · let s : ℂ := (q ^ 2 / 4 + p ^ 3 / 27) ^ ((1 : ℂ) / 2)
    have hs2 : s ^ 2 = q ^ 2 / 4 + p ^ 3 / 27 := by
      dsimp only [s]; rw [← cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by norm_num, cpow_one]
    have hex : ∃ t : ℂ, t ≠ 0 ∧ t ^ 2 + q * t - p ^ 3 / 27 = 0 := by
      have hprod : (-q / 2 + s) * (-q / 2 - s) = -p ^ 3 / 27 := by linear_combination -hs2
      have hne : -q / 2 + s ≠ 0 ∨ -q / 2 - s ≠ 0 := by
        by_contra hall
        rw [not_or, not_ne_iff, not_ne_iff] at hall; rw [hall.1, zero_mul] at hprod
        exact pow_ne_zero 3 hp (by linear_combination 27 * hprod)
      rcases hne with h1 | h2
      · exact ⟨-q / 2 + s, h1, by linear_combination hs2⟩
      · exact ⟨-q / 2 - s, h2, by linear_combination hs2⟩
    obtain ⟨t, ht0, htq⟩ := hex
    let u : ℂ := t ^ ((1 : ℂ) / 3)
    have hu3 : u ^ 3 = t := by
      dsimp only [u]; rw [← cpow_nat_mul, show ((3 : ℕ) : ℂ) * (1 / 3) = 1 by norm_num, cpow_one]
    have hu0 : u ≠ 0 := fun h0 => ht0 (by rw [← hu3, h0, zero_pow (by omega)])
    refine ⟨u - p / (3 * u), ?_⟩
    have hcalc : (u - p / (3 * u)) ^ 3 + p * (u - p / (3 * u)) + q =
        ((u ^ 3) ^ 2 + q * u ^ 3 - p ^ 3 / 27) / u ^ 3 := by
      field_simp [hu0]; ring
    rw [hcalc, hu3, htq, zero_div]
private lemma cubic_split_complex (b2 b1 b0 : ℂ) :
    ∃ v1 v2 v3 : ℂ, X ^ 3 - C b2 * X ^ 2 + C b1 * X - C b0 =
      (X - C v1) * (X - C v2) * (X - C v3) := by
  obtain ⟨v1, h1⟩ := monic_cubic_has_root b2 b1 b0
  let d1 := b2 - v1; let d0 := b1 - b2 * v1 + v1 ^ 2; let s := (d1 ^ 2 - 4 * d0) ^ ((1 : ℂ) / 2)
  have hs2 : s ^ 2 = d1 ^ 2 - 4 * d0 := by
    dsimp only [s]; rw [← cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by norm_num, cpow_one]
  refine ⟨v1, (d1 + s) / 2, (d1 - s) / 2, ?_⟩
  apply Polynomial.funext; intro z
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  have hq : (z - (d1 + s) / 2) * (z - (d1 - s) / 2) = z ^ 2 - d1 * z + d0 := by
    calc (z - (d1 + s) / 2) * (z - (d1 - s) / 2)
        = z ^ 2 - d1 * z + (d1 ^ 2 - s ^ 2) / 4 := by ring
      _ = z ^ 2 - d1 * z + d0 := by rw [hs2]; ring
  rw [mul_assoc, hq]; dsimp only [d1, d0]
  linear_combination h1
private lemma weil_reciprocity_fiedler (A R : ℂ) :
    ∃ v1 v2 v3 : ℂ, (∀ u : ℂ, R * (10 * u ^ 2 - 6 * u + 1) - (5 * u ^ 3 - 5 * u ^ 2 + u) =
        -5 * ((u - v1) * (u - v2) * (u - v3))) ∧
      5 * ((fiedlerResolvent A).eval v1 * (fiedlerResolvent A).eval v2 *
          (fiedlerResolvent A).eval v3) =
        (A - 1) ^ 4 * (A ^ 2 - 6 * A + 25) * R ^ 5 + 5 * A * R - A := by
  obtain ⟨v1, v2, v3, hsplit⟩ := cubic_split_complex (1 + 2 * R) ((1 + 6 * R) / 5) (R / 5)
  have hval : ∀ u : ℂ, u ^ 3 - (1 + 2 * R) * u ^ 2 + (1 + 6 * R) / 5 * u - R / 5 =
        (u - v1) * (u - v2) * (u - v3) := by
    intro u; have := congrArg (Polynomial.eval u) hsplit
    simpa only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] using this
  have hfac : ∀ u : ℂ, R * (10 * u ^ 2 - 6 * u + 1) - (5 * u ^ 3 - 5 * u ^ 2 + u) =
      -5 * ((u - v1) * (u - v2) * (u - v3)) := by
    intro u
    linear_combination -5 * hval u
  have he3 : 5 * (v1 * v2 * v3) = R := by linear_combination 5 * hval 0
  have he1 : v1 + v2 + v3 = 1 + 2 * R := by linear_combination (hval 1 + hval (-1)) / 2 - he3 / 5
  have he2 : 5 * (v1 * v2 + v2 * v3 + v3 * v1) = 1 + 6 * R := by
    linear_combination -5 * (hval 1 - hval (-1)) / 2
  have hroot : ∀ v : ℂ, v = v1 ∨ v = v2 ∨ v = v3 →
      5 * v ^ 3 - 5 * v ^ 2 + v - R * (10 * v ^ 2 - 6 * v + 1) = 0 := by
    intro v hv; have h0 := hfac v
    rcases hv with rfl | rfl | rfl <;> linear_combination -h0
  refine ⟨v1, v2, v3, hfac, mul_left_cancel₀ (by norm_num : (5 : ℂ) ≠ 0) ?_⟩
  rw [← mul_assoc, show (5 : ℂ) * 5 = 25 by norm_num,
    fRes_m3 (A := A) (hroot v1 (Or.inl rfl)),
    fRes_m3 (A := A) (hroot v2 (Or.inr (Or.inl rfl))),
    fRes_m3 (A := A) (hroot v3 (Or.inr (Or.inr rfl))),
    cubic_prod_quad he1 he2 he3]
  ring

/-- Universal Fiedler-Bring Tschirnhaus elimination theorem: for every complex parameter `A` outside
the four degenerate values `{0, 1, 3 + 4 I, 3 - 4 I}` and any five roots `u_0, ..., u_4` of
`fiedlerResolvent A`, all five denominators `10 u_n^2 - 6 u_n + 1` are nonzero, and the images
`bringFactor (u_n)` are precisely the five roots (counted with multiplicity) of
`X^5 + (5 / fiedlerInvariant A) X - (1 / fiedlerInvariant A)`. -/
theorem fiedlerResolvent_tschirnhaus_elimination (A : ℂ) (u : Fin 5 → ℂ)
    (hA0 : A ≠ 0) (hA1 : A ≠ 1) (hA2 : A ^ 2 - 6 * A + 25 ≠ 0)
    (hres : Polynomial.C (25 * (A - 1) ^ 2) * ∏ n : Fin 5, (Polynomial.X - Polynomial.C (u n)) =
      fiedlerResolvent A) :
    fiedlerInvariant A ≠ 0 ∧ (∀ n : Fin 5, 10 * u n ^ 2 - 6 * u n + 1 ≠ 0) ∧
      ∏ n : Fin 5, (Polynomial.X - Polynomial.C (bringFactor (u n))) =
        Polynomial.X ^ 5 + Polynomial.C (5 / fiedlerInvariant A) * Polynomial.X -
          Polynomial.C (1 / fiedlerInvariant A) := by
  have hAm1 : A - 1 ≠ 0 := sub_ne_zero.mpr hA1
  have hlead : 25 * (A - 1) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hAm1)
  have hc4_num : (A - 1) ^ 4 * (A ^ 2 - 6 * A + 25) ≠ 0 := mul_ne_zero (pow_ne_zero 4 hAm1) hA2
  have hinv_ne : fiedlerInvariant A ≠ 0 := div_ne_zero hc4_num hA0
  have heval : ∀ w : ℂ, ∏ n : Fin 5, (w - u n) =
      (fiedlerResolvent A).eval w / (25 * (A - 1) ^ 2) := by
    intro w; have hw := congrArg (Polynomial.eval w) hres
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X] at hw
    exact eq_div_of_mul_eq hlead (by rw [mul_comm]; exact hw)
  have hD_prod : ∏ n : Fin 5, (10 * u n ^ 2 - 6 * u n + 1) =
      (A ^ 2 - 6 * A + 25) / (25 * (A - 1) ^ 2) := by
    have hfacD : ∀ w : ℂ, 10 * w ^ 2 - 6 * w + 1 =
        10 * (((3 + I) / 10 - w) * ((3 - I) / 10 - w)) := by
      intro w
      calc 10 * w ^ 2 - 6 * w + 1
          = 10 * (((3 + I) / 10 - w) * ((3 - I) / 10 - w)) + (I ^ 2 + 1) / 10 := by ring
        _ = _ := by rw [I_sq]; ring
    simp_rw [hfacD]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib, heval ((3 + I) / 10), heval ((3 - I) / 10)]
    have hresD := fRes_d A
    have hmul : (10 : ℂ) ^ 5 * ((fiedlerResolvent A).eval ((3 + I) / 10) / (25 * (A - 1) ^ 2) *
        ((fiedlerResolvent A).eval ((3 - I) / 10) / (25 * (A - 1) ^ 2))) =
        ((10 : ℂ) ^ 5 * (fiedlerResolvent A).eval ((3 + I) / 10) *
          (fiedlerResolvent A).eval ((3 - I) / 10)) / (25 * (A - 1) ^ 2) ^ 2 := by
      rw [div_mul_div_comm, ← sq, mul_div_assoc]; ring
    rw [hmul, hresD]; field_simp [hAm1]
  have hD_ne_prod : ∏ n : Fin 5, (10 * u n ^ 2 - 6 * u n + 1) ≠ 0 := by
    rw [hD_prod]; exact div_ne_zero hA2 hlead
  have hD_ne : ∀ n : Fin 5, 10 * u n ^ 2 - 6 * u n + 1 ≠ 0 := fun n hn =>
    hD_ne_prod (Finset.prod_eq_zero (Finset.mem_univ n) hn)
  refine ⟨hinv_ne, hD_ne, ?_⟩
  apply Polynomial.funext
  intro R; rw [eval_prod]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  obtain ⟨v1, v2, v3, hfac, hweil⟩ := weil_reciprocity_fiedler A R
  have hnum : (∏ n : Fin 5, (R - bringFactor (u n))) * ∏ n : Fin 5, (10 * u n ^ 2 - 6 * u n + 1) =
      ∏ n : Fin 5, (R * (10 * u n ^ 2 - 6 * u n + 1) - (5 * u n ^ 3 - 5 * u n ^ 2 + u n)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ => ?_
    rw [bringFactor, sub_mul, div_mul_cancel₀ _ (hD_ne n)]
  have hswap : ∏ n : Fin 5,
      (R * (10 * u n ^ 2 - 6 * u n + 1) - (5 * u n ^ 3 - 5 * u n ^ 2 + u n)) =
      (5 : ℂ) ^ 5 * ((∏ n : Fin 5, (v1 - u n)) * (∏ n : Fin 5, (v2 - u n)) *
        (∏ n : Fin 5, (v3 - u n))) := by
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hneg : ∀ v : ℂ, ∏ n : Fin 5, (u n - v) = -(∏ n : Fin 5, (v - u n)) := by
      intro v; have : ∀ n : Fin 5, u n - v = (-1 : ℂ) * (v - u n) := fun _ => by ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      ring
    rw [hneg v1, hneg v2, hneg v3]; ring
  apply mul_right_cancel₀ hD_ne_prod
  rw [hnum, hswap, heval v1, heval v2, heval v3, hD_prod, fiedlerInvariant]
  have hrew : (5 : ℂ) ^ 5 * ((fiedlerResolvent A).eval v1 / (25 * (A - 1) ^ 2) *
      ((fiedlerResolvent A).eval v2 / (25 * (A - 1) ^ 2)) *
      ((fiedlerResolvent A).eval v3 / (25 * (A - 1) ^ 2))) =
      (5 : ℂ) ^ 4 * (5 * ((fiedlerResolvent A).eval v1 * (fiedlerResolvent A).eval v2 *
        (fiedlerResolvent A).eval v3)) / (25 * (A - 1) ^ 2) ^ 3 := by
    rw [div_mul_div_comm, div_mul_div_comm, mul_div_assoc]
    rw [show (25 * (A - 1) ^ 2) * (25 * (A - 1) ^ 2) * (25 * (A - 1) ^ 2) =
      (25 * (A - 1) ^ 2) ^ 3 by ring]
    ring
  rw [hrew, hweil]
  have hrhs_c : (R ^ 5 + 5 / ((A - 1) ^ 4 * (A ^ 2 - 6 * A + 25) / A) * R -
        1 / ((A - 1) ^ 4 * (A ^ 2 - 6 * A + 25) / A)) *
        ((A ^ 2 - 6 * A + 25) / (25 * (A - 1) ^ 2)) =
      ((A - 1) ^ 4 * (A ^ 2 - 6 * A + 25) * R ^ 5 + 5 * A * R - A) / (25 * (A - 1) ^ 6) := by
    have hcomb : R ^ 5 + 5 / ((A - 1) ^ 4 * (A ^ 2 - 6 * A + 25) / A) * R -
        1 / ((A - 1) ^ 4 * (A ^ 2 - 6 * A + 25) / A) =
        ((A - 1) ^ 4 * (A ^ 2 - 6 * A + 25) * R ^ 5 + 5 * A * R - A) /
          ((A - 1) ^ 4 * (A ^ 2 - 6 * A + 25)) := by
      rw [div_div_eq_mul_div, div_div_eq_mul_div, one_mul, div_mul_eq_mul_div,
        add_div' _ _ _ hc4_num, sub_div _ _ _]
      congr 1; ring
    rw [hcomb, div_mul_div_comm]
    have hden6 : (A - 1) ^ 4 * (A ^ 2 - 6 * A + 25) * (25 * (A - 1) ^ 2) =
        (A ^ 2 - 6 * A + 25) * (25 * (A - 1) ^ 6) := by ring
    rw [hden6, mul_comm _ (A ^ 2 - 6 * A + 25), mul_div_mul_left _ _ hA2]
  rw [hrhs_c]; have hpow3 : (25 * (A - 1) ^ 2) ^ 3 = (5 : ℂ) ^ 4 * (25 * (A - 1) ^ 6) := by ring
  rw [hpow3, mul_div_mul_left _ _ (by norm_num)]

/-- Universal scaled factorization for both Bring quintic sign regimes: whenever `c ≠ 0` and
`c^4 = fiedlerInvariant A` (respectively `c^4 = -fiedlerInvariant A`), the five values
`-c * bringFactor (u n)` (respectively `c * bringFactor (u n)`) factor `X^5 + 5 X + c`
(respectively `X^5 - 5 X + c`) for all four fourth roots `c` simultaneously. -/
theorem fiedlerResolvent_bring_factorizations (A c : ℂ) (u : Fin 5 → ℂ)
    (hA0 : A ≠ 0) (hc : c ≠ 0)
    (hres : Polynomial.C (25 * (A - 1) ^ 2) * ∏ n : Fin 5, (Polynomial.X - Polynomial.C (u n)) =
      fiedlerResolvent A) :
    (c ^ 4 = fiedlerInvariant A → (∀ n : Fin 5, 10 * u n ^ 2 - 6 * u n + 1 ≠ 0) ∧
        ∏ n : Fin 5, (Polynomial.X - Polynomial.C (-c * bringFactor (u n))) =
          Polynomial.X ^ 5 + 5 * Polynomial.X + Polynomial.C c) ∧
    (c ^ 4 = -fiedlerInvariant A → (∀ n : Fin 5, 10 * u n ^ 2 - 6 * u n + 1 ≠ 0) ∧
        ∏ n : Fin 5, (Polynomial.X - Polynomial.C (c * bringFactor (u n))) =
          Polynomial.X ^ 5 - 5 * Polynomial.X + Polynomial.C c) := by
  have hnondeg : fiedlerInvariant A ≠ 0 → A ≠ 1 ∧ A ^ 2 - 6 * A + 25 ≠ 0 := by
    intro hfi
    refine ⟨fun h1 => hfi (by
        simp only [fiedlerInvariant, h1, sub_self, zero_pow (by omega : 4 ≠ 0),
        zero_mul, zero_div]),
      fun h2 => hfi (by simp only [fiedlerInvariant, h2, mul_zero, zero_div])⟩
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc; constructor
  · intro hpos
    have hfi : fiedlerInvariant A ≠ 0 := hpos ▸ hc4; obtain ⟨hA1, hA2⟩ := hnondeg hfi
    obtain ⟨_, hD, hfac⟩ := fiedlerResolvent_tschirnhaus_elimination A u hA0 hA1 hA2 hres
    refine ⟨hD, ?_⟩
    apply Polynomial.funext; intro x
    rw [eval_prod]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    have hx := congrArg (Polynomial.eval (-x / c)) hfac; rw [eval_prod] at hx
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, ← hpos] at hx
    have hscale : ∏ n : Fin 5, (x - -c * bringFactor (u n)) =
        (-c) ^ 5 * ∏ n : Fin 5, (-x / c - bringFactor (u n)) := by
      have hconst : ∀ z : ℂ, z ^ 5 = ∏ _n : Fin 5, z := fun z => by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hconst, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ => ?_
      field_simp [hc]; ring
    rw [hscale, hx]; field_simp [hc]; ring
  · intro hneg
    have hfi : fiedlerInvariant A ≠ 0 := fun h0 => hc4 (by rw [hneg, h0, neg_zero])
    obtain ⟨hA1, hA2⟩ := hnondeg hfi
    obtain ⟨_, hD, hfac⟩ := fiedlerResolvent_tschirnhaus_elimination A u hA0 hA1 hA2 hres
    refine ⟨hD, ?_⟩
    apply Polynomial.funext; intro x
    rw [eval_prod]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    have hx := congrArg (Polynomial.eval (x / c)) hfac; rw [eval_prod] at hx
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
      show fiedlerInvariant A = -c ^ 4 by linear_combination hneg] at hx
    have hscale : ∏ n : Fin 5, (x - c * bringFactor (u n)) =
        c ^ 5 * ∏ n : Fin 5, (x / c - bringFactor (u n)) := by
      have hconst : ∀ z : ℂ, z ^ 5 = ∏ _n : Fin 5, z := fun z => by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hconst, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ => ?_
      field_simp [hc]
    rw [hscale, hx]; field_simp [hc]; ring

/-- The Bring discriminant identity and lemniscatic degeneration of the Fiedler resolvent:
`(A - 1)^4 (A^2 - 6 A + 25) + 256 A = (A^3 - 5 A^2 + 15 A + 5)^2` is a perfect square, and at
`A = 1` (`c = 0`) the quintic resolvent drops to degree `3` and factors as
`(5 X - 1)(10 X^2 - 6 X + 1)`, splitting off the zero `1/5` and the two poles `(3 +- I)/10` of
`bringFactor`. -/
theorem fiedlerResolvent_discriminant_and_lemniscatic :
    (∀ A : ℂ, (A - 1) ^ 4 * (A ^ 2 - 6 * A + 25) + 256 * A =
      (A ^ 3 - 5 * A ^ 2 + 15 * A + 5) ^ 2) ∧
    fiedlerResolvent 1 =
      (5 * Polynomial.X - 1) * (10 * Polynomial.X ^ 2 - 6 * Polynomial.X + 1) := by
  refine ⟨fun _ => by ring, ?_⟩
  apply Polynomial.funext; intro u
  rw [fRes_ev]
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_ofNat]; ring
private lemma bp_nd {c : ℂ} (hc : c ^ 4 + 256 ≠ 0) (r : Fin 5 → ℂ)
    (hfac : ∏ n : Fin 5, (X - C (r n)) = X ^ 5 + 5 * X + C c) :
    Function.Injective r := by
  intro i j hij
  by_contra hne
  let s := r i
  have hroot : s ^ 5 + 5 * s + c = 0 := by
    have := congrArg (Polynomial.eval s) hfac
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [s, eval_sub, eval_X,
      eval_C, sub_self])] at this
    simpa only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] using this.symm
  have hderiv : 5 * s ^ 4 + 5 = 0 := by
    have hd := congrArg (fun p => (Polynomial.derivative p).eval s) hfac
    have hrhs : (Polynomial.derivative (X ^ 5 + 5 * X + C c)).eval s = 5 * s ^ 4 + 5 := by
      simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_ofNat, zero_mul,
        derivative_X, mul_one, zero_add, derivative_C, add_zero, eval_add, eval_mul, eval_pow,
        eval_X, eval_ofNat]
      norm_num
    rw [hrhs, Polynomial.derivative_prod_finset] at hd
    have hlhs : (∑ k : Fin 5, (∏ m ∈ Finset.univ.erase k, (X - C (r m))) *
        Polynomial.derivative (X - C (r k))).eval s = 0 := by
      rw [eval_finsetSum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [eval_mul, eval_prod]
      have hex : ∃ m ∈ Finset.univ.erase k, r m = s := by
        by_cases hki : k = i
        · exact ⟨j, Finset.mem_erase.mpr ⟨fun h => hne (hki ▸ h.symm), Finset.mem_univ j⟩,
            hij.symm⟩
        · exact ⟨i, Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩, rfl⟩
      obtain ⟨m, hm, hms⟩ := hex
      rw [Finset.prod_eq_zero hm (by simp only [eval_sub, eval_X, eval_C, hms, sub_self]), zero_mul]
    exact hd.symm.trans hlhs
  have hs4 : s ^ 4 = -1 := by linear_combination hderiv / 5
  have hc_eq : c = -4 * s := by
    have : s * s ^ 4 + 5 * s + c = 0 := by linear_combination hroot
    rw [hs4] at this; linear_combination this
  apply hc
  rw [hc_eq, mul_pow, hs4]; norm_num
private lemma bm_nd {c : ℂ} (hc : c ^ 4 - 256 ≠ 0) (r : Fin 5 → ℂ)
    (hfac : ∏ n : Fin 5, (X - C (r n)) = X ^ 5 - 5 * X + C c) :
    Function.Injective r := by
  intro i j hij
  by_contra hne
  let s := r i
  have hroot : s ^ 5 - 5 * s + c = 0 := by
    have := congrArg (Polynomial.eval s) hfac
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [s, eval_sub, eval_X,
      eval_C, sub_self])] at this
    simpa only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] using this.symm
  have hderiv : 5 * s ^ 4 - 5 = 0 := by
    have hd := congrArg (fun p => (Polynomial.derivative p).eval s) hfac
    have hrhs : (Polynomial.derivative (X ^ 5 - 5 * X + C c)).eval s = 5 * s ^ 4 - 5 := by
      simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_mul,
        derivative_ofNat, zero_mul, derivative_X, mul_one, zero_add, derivative_C, add_zero,
        eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
      norm_num
    rw [hrhs, Polynomial.derivative_prod_finset] at hd
    have hlhs : (∑ k : Fin 5, (∏ m ∈ Finset.univ.erase k, (X - C (r m))) *
        Polynomial.derivative (X - C (r k))).eval s = 0 := by
      rw [eval_finsetSum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [eval_mul, eval_prod]
      have hex : ∃ m ∈ Finset.univ.erase k, r m = s := by
        by_cases hki : k = i
        · exact ⟨j, Finset.mem_erase.mpr ⟨fun h => hne (hki ▸ h.symm), Finset.mem_univ j⟩,
            hij.symm⟩
        · exact ⟨i, Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩, rfl⟩
      obtain ⟨m, hm, hms⟩ := hex
      rw [Finset.prod_eq_zero hm (by simp only [eval_sub, eval_X, eval_C, hms, sub_self]), zero_mul]
    exact hd.symm.trans hlhs
  have hs4 : s ^ 4 = 1 := by linear_combination hderiv / 5
  have hc_eq : c = 4 * s := by
    have : s * s ^ 4 - 5 * s + c = 0 := by linear_combination hroot
    rw [hs4] at this; linear_combination this
  apply hc
  rw [hc_eq, mul_pow, hs4]; norm_num

end

/-- The principal-branch Jacobi theta series `ϑ_2(z) = 2 z^(1/4) ∑_{n ≥ 0} z^(n(n+1))` on the
open unit disc. -/
noncomputable def theta2 (z : ℂ) : ℂ :=
  2 * z ^ ((1 : ℂ) / 4) * ∑' n : ℕ, z ^ (n * (n + 1))

/-- The quarter-nome Jacobi theta series `ϑ̃_2(t) = 2 t ∑_{n ≥ 0} t^(4 n(n+1))`, an analytic series
on `‖t‖ < 1` satisfying `θ_2(τ) = ϑ̃_2(e^(π i τ / 4))` with no quarter-power branch cut. -/
noncomputable def theta2Quarter (t : ℂ) : ℂ :=
  2 * t * ∑' n : ℕ, t ^ (4 * (n * (n + 1)))

/-- The upper-half-plane Jacobi theta function `θ_2(τ) = ϑ̃_2(e^(π i τ / 4))`. -/
noncomputable def theta2Tau (τ : ℂ) : ℂ :=
  theta2Quarter (Complex.exp (Real.pi * Complex.I * τ / 4))

/-- The Jacobi theta series `ϑ_3(z) = ∑_{n ∈ ℤ} z^(n^2)` on the open unit disc. -/
noncomputable def theta3 (z : ℂ) : ℂ :=
  ∑' n : ℤ, z ^ (n ^ 2)

/-- The Jacobi theta series `ϑ_4(z) = ∑_{n ∈ ℤ} (-1)^n z^(n^2)` on the open unit disc. -/
noncomputable def theta4 (z : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * z ^ (n ^ 2)

/-- The modular lambda invariant `λ(τ) = θ_2(τ)^4 / ϑ_3(e^(π i τ))^4` on the upper half-plane. -/
noncomputable def modularLambda (τ : ℂ) : ℂ :=
  theta2Tau τ ^ 4 / theta3 (Complex.exp (Real.pi * Complex.I * τ)) ^ 4

section

open Complex Filter Topology
private lemma zsq_pw (q : ℂ) (n : ℤ) : q ^ (n ^ 2) = q ^ (n.natAbs ^ 2) := by
  rw [show n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) by rw [Nat.cast_pow, Int.natAbs_sq], zpow_natCast]
private lemma sum_jtp_bd {r R : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hR : 0 ≤ R) :
    Summable (fun n : ℤ => R ^ n.natAbs * r ^ (n.natAbs ^ 2)) := by
  have hnat : Summable (fun k : ℕ => R ^ k * r ^ (k ^ 2)) := by
    by_cases hr : r = 0
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      have hk0 : k ≠ 0 := by simpa only [Finset.mem_singleton] using hk
      rw [hr, zero_pow (pow_ne_zero 2 hk0), mul_zero]
    · obtain ⟨M, hM⟩ : ∃ M : ℕ, R * r ^ M ≤ 1 := by
        have ht : Tendsto (fun m : ℕ => R * r ^ m) atTop (𝓝 (R * 0)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul R
        rw [mul_zero] at ht; exact ((tendsto_order.mp ht).2 1 one_pos).exists.imp fun m hm => hm.le
      refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hr0 hr1)
        (eventually_atTop.mpr ⟨M + 1, fun k hk => ?_⟩)
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hR k) (pow_nonneg hr0 _))]
      have hk2 : k ^ 2 = M * k + (k - M) * k := by
        have hle : M ≤ k := by omega
        zify [hle]; ring
      calc R ^ k * r ^ (k ^ 2)
          = (R * r ^ M) ^ k * r ^ ((k - M) * k) := by
            rw [hk2, pow_add, mul_pow, ← pow_mul, mul_assoc]
        _ ≤ 1 ^ k * r ^ ((k - M) * k) := by gcongr
        _ ≤ r ^ k := by
            rw [one_pow, one_mul]
            exact pow_le_pow_of_le_one hr0 hr1.le
              (le_mul_of_one_le_left (Nat.zero_le k) (by omega))
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa only [Int.natAbs_natCast] using hnat,
    by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hnat⟩
private lemma sm_jtp {q z : ℂ} (hq : ‖q‖ < 1) (_hz : z ≠ 0) :
    Summable (fun n : ℤ => z ^ n * q ^ (n ^ 2)) := by
  let R : ℝ := max ‖z‖ ‖z⁻¹‖; have hR0 : 0 ≤ R := le_trans (norm_nonneg z) (le_max_left _ _)
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (sum_jtp_bd (norm_nonneg q) hq hR0))
  rw [norm_mul, zsq_pw, norm_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) _)
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, norm_pow, Int.natAbs_natCast]
    exact pow_le_pow_left₀ (norm_nonneg z) (le_max_left _ _) k
  | negSucc k =>
    simp only [zpow_negSucc, norm_inv, norm_pow, ← inv_pow, Int.natAbs_negSucc]; rw [← norm_inv]
    exact pow_le_pow_left₀ (norm_nonneg z⁻¹) (le_max_right _ _) (k + 1)
private lemma ts_sp {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = (∑' m : ℕ, f (m : ℤ)) + ∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ)) := by
  obtain ⟨h1, h2⟩ := summable_int_iff_summable_nat_and_neg.mp hf
  have h2' : Summable (fun m : ℕ => f (-((m + 1 : ℕ) : ℤ))) :=
    (summable_nat_add_iff (f := fun m : ℕ => f (-(m : ℤ))) 1).mpr h2
  exact tsum_of_nat_of_neg_add_one h1 h2'
private lemma sm_t3 {q : ℂ} (hq : ‖q‖ < 1) : Summable (fun n : ℤ => q ^ (n ^ 2)) := by
  simpa only [one_zpow, one_mul] using sm_jtp hq one_ne_zero
private lemma summable_theta4 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ => (-1 : ℂ) ^ n * q ^ (n ^ 2)) :=
  sm_jtp hq (by norm_num)
private lemma sm_qp {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (n * (n + 1))) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq))
  rw [norm_pow]
  cases n with
  | zero => simp only [Nat.zero_mul, pow_zero, le_refl]
  | succ k =>
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
      (le_mul_of_one_le_right (Nat.zero_le _) (by omega))
private lemma sub_q0 {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 - q ^ m ≠ 0 := by
  intro h0; have h1 : ‖q‖ ^ m = 1 := by rw [← norm_pow, (sub_eq_zero.mp h0).symm, norm_one]
  linarith [pow_lt_one₀ (norm_nonneg q) hq hm.ne']
private lemma one_add_qpow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 + q ^ m ≠ 0 := by
  intro h0; have h1 : q ^ m = -1 := eq_neg_of_add_eq_zero_right h0
  have h2 : ‖q‖ ^ m = 1 := by rw [← norm_pow, h1, norm_neg, norm_one]
  linarith [pow_lt_one₀ (norm_nonneg q) hq hm.ne']
private lemma fq_ne0 {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 - q ^ (2 * (j + 1))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => sub_q0 hq (Nat.succ_pos _)
private lemma norm_log_one_add_le_two {z : ℂ} (hz : ‖z‖ ≤ 1 / 5) :
    ‖Complex.log (1 + z)‖ ≤ 2 * ‖z‖ := by
  have hnorm_lo : 4 / 5 ≤ ‖1 + z‖ := by
    have htri := norm_add_le (1 + z) (-z)
    simp only [add_neg_cancel_right, norm_one, norm_neg] at htri; linarith
  have hnorm_hi : ‖1 + z‖ ≤ 6 / 5 := by
    have htri := norm_add_le (1 : ℂ) z; rw [norm_one] at htri; linarith
  have h1z_ne : 1 + z ≠ 0 := fun h => by rw [h, norm_zero] at hnorm_lo; linarith
  obtain ⟨w, hw_def⟩ : ∃ x : ℂ, x = Complex.log (1 + z) := ⟨_, rfl⟩
  have hexp_w : exp w = 1 + z := hw_def ▸ exp_log h1z_ne
  have hre_abs : |w.re| ≤ 1 / 4 := by
    have hre : w.re = Real.log ‖1 + z‖ := hw_def ▸ log_re (1 + z); rw [hre, abs_le]
    have he1 : (5 : ℝ) / 4 ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have he2 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
      rw [Real.exp_neg]; exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
    refine ⟨?_, ?_⟩
    · rw [← Real.log_exp (-(1 / 4 : ℝ))]
      exact Real.log_le_log (Real.exp_pos _) (le_trans he2 hnorm_lo)
    · rw [← Real.log_exp (1 / 4 : ℝ)]
      exact Real.log_le_log (by linarith) (le_trans hnorm_hi (by linarith))
  have him_abs : |w.im| ≤ 1 / 3 := by
    have him : w.im = Complex.arg (1 + z) := hw_def ▸ log_im (1 + z)
    have hre_pos : 0 < (1 + z).re := by
      have := Complex.abs_re_le_norm z
      rw [abs_le] at this; simp only [add_re, Complex.one_re]; linarith
    have harg_lt : |w.im| < Real.pi / 2 := by
      rw [him, abs_arg_lt_pi_div_two_iff]; exact Or.inl hre_pos
    have hsin_le : Real.sin |w.im| ≤ 1 / 4 := by
      rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos]), him,
        Complex.sin_arg, abs_div, abs_of_pos (by linarith : 0 < ‖1 + z‖), add_im,
        Complex.one_im, zero_add]
      rw [div_le_iff₀ (by linarith : 0 < ‖1 + z‖)]
      linarith [Complex.abs_im_le_norm z]
    have hsin_3 : (1 : ℝ) / 4 < Real.sin (1 / 3) := by
      linarith [Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 3 by norm_num)]
    by_contra hgt
    push Not at hgt
    have hmono : Real.sin (1 / 3) < Real.sin |w.im| :=
      Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos, Real.two_le_pi]⟩
        ⟨by linarith [Real.pi_pos], harg_lt.le⟩ hgt
    linarith
  have hw_le : ‖w‖ ≤ 2 / 3 := by linarith [Complex.norm_le_abs_re_add_abs_im w]
  have hbd := exp_bound (x := w) (by linarith : ‖w‖ ≤ 1) (n := 2) (by omega)
  have hsum2 : ∑ m ∈ Finset.range 2, w ^ m / (m.factorial : ℂ) = 1 + w := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
  rw [hexp_w, hsum2, show 1 + z - (1 + w) = -(w - z) by ring, norm_neg] at hbd
  have hcoef : ((2 : ℕ).succ : ℝ) * (((2 : ℕ).factorial * (2 : ℕ) : ℝ))⁻¹ = 3 / 4 := by norm_num
  rw [hcoef] at hbd
  have hhalf : ‖w - z‖ ≤ 1 / 2 * ‖w‖ := by
    have : ‖w‖ * (3 / 4 * ‖w‖) ≤ ‖w‖ * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hw_le]) (norm_nonneg w)
    linarith only [hbd, this]
  have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa only [sub_add_cancel] using norm_add_le (w - z) z
  rw [← hw_def]; linarith only [hhalf, htri]
private lemma mg_ne0 {c q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (ha : 0 < a) :
    Multipliable (fun k : ℕ => 1 + c * q ^ (a * k + b)) ∧ ((∀ k : ℕ, 1 + c * q ^ (a * k + b) ≠ 0) →
        (∏' k : ℕ, (1 + c * q ^ (a * k + b))) ≠ 0) := by
  have hqa : ‖q‖ ^ a < 1 := pow_lt_one₀ (norm_nonneg q) hq ha.ne'
  have hsum : Summable (fun k : ℕ => ‖c * q ^ (a * k + b)‖) := by
    have hfun : (fun k : ℕ => ‖c * q ^ (a * k + b)‖) =
        fun k : ℕ => (‖c‖ * ‖q‖ ^ b) * (‖q‖ ^ a) ^ k := by
      ext k; rw [norm_mul, norm_pow, pow_add, pow_mul]; ring
    rw [hfun]; exact (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) a) hqa).mul_left _
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ‖c * q ^ (a * k + b)‖ ≤ 1 / 5 := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      ((tendsto_order.mp hsum.tendsto_atTop_zero).2 (1 / 5) (by norm_num))
    exact ⟨K, fun k hk => (hK k hk).le⟩
  let g : ℕ → ℂ := fun k => 1 + c * q ^ (a * k + b)
  have hlog : Summable (fun k : ℕ => Complex.log (g (k + K))) :=
    Summable.of_norm_bounded ((hsum.comp_injective (add_left_injective K)).mul_left 2)
      fun k => norm_log_one_add_le_two (hK (k + K) (Nat.le_add_left K k))
  have hfn : (exp ∘ fun k : ℕ => Complex.log (g (k + K))) = fun k : ℕ => g (k + K) := by
    ext k
    simp only [Function.comp_apply, g]; apply exp_log
    intro h0
    have h1 : ‖c * q ^ (a * (k + K) + b)‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    linarith [hK (k + K) (Nat.le_add_left K k)]
  let S : ℂ := exp (∑' k : ℕ, Complex.log (g (k + K)))
  have hexp : HasProd (fun k : ℕ => g (k + K)) S := by
    have hc : HasProd (exp ∘ fun k : ℕ => Complex.log (g (k + K))) S := hlog.hasSum.cexp
    rwa [hfn] at hc
  have hfull : HasProd g ((∏ i ∈ Finset.range K, g i) * S) := by
    simpa only [mul_comm S] using hexp.prod_range_mul
  refine ⟨hfull.multipliable, fun hne => ?_⟩
  change (∏' i : ℕ, g i) ≠ 0
  rw [hfull.tprod_eq]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => hne k) (exp_ne_zero _)
private lemma ms_q {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (ha : 0 < a) :
    Multipliable (fun k : ℕ => 1 - q ^ (a * k + b)) := by
  have h := (mg_ne0 (c := -1) hq a b ha).1
  have hf : (fun k : ℕ => 1 + (-1 : ℂ) * q ^ (a * k + b)) = fun k => 1 - q ^ (a * k + b) := by
    ext k; ring
  rwa [hf] at h
private lemma ma_q {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (ha : 0 < a) :
    Multipliable (fun k : ℕ => 1 + q ^ (a * k + b)) := by
  have h := (mg_ne0 (c := 1) hq a b ha).1
  have hf : (fun k : ℕ => 1 + (1 : ℂ) * q ^ (a * k + b)) = fun k => 1 + q ^ (a * k + b) := by
    ext k; ring
  rwa [hf] at h
private lemma tp_sub_ne0 {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (ha : 0 < a)
    (hb : 0 < b) : (∏' k : ℕ, (1 - q ^ (a * k + b))) ≠ 0 := by
  have h := (mg_ne0 (c := -1) hq a b ha).2 fun k => by
    rw [neg_one_mul, ← sub_eq_add_neg]
    exact sub_q0 hq (Nat.add_pos_right (a * k) hb)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h
private lemma tp_add_ne0 {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (ha : 0 < a)
    (hb : 0 < b) : (∏' k : ℕ, (1 + q ^ (a * k + b))) ≠ 0 := by
  have h := (mg_ne0 (c := 1) hq a b ha).2 fun k => by
    rw [one_mul]; exact one_add_qpow_ne_zero hq (Nat.add_pos_right (a * k) hb)
  simpa only [one_mul] using h
private lemma prod_one_add_norm_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∏ j ∈ Finset.range N, (1 + r ^ (2 * (j + 1))) ≤ Real.exp (1 / (1 - r ^ 2)) := by
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  calc ∏ j ∈ Finset.range N, (1 + r ^ (2 * (j + 1)))
      ≤ ∏ j ∈ Finset.range N, Real.exp (r ^ (2 * (j + 1))) :=
        Finset.prod_le_prod (fun j _ => by positivity) fun j _ =>
          by linarith [Real.add_one_le_exp (r ^ (2 * (j + 1)))]
    _ = Real.exp (∑ j ∈ Finset.range N, r ^ (2 * (j + 1))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 / (1 - r ^ 2)) := by
        apply Real.exp_le_exp.mpr
        calc ∑ j ∈ Finset.range N, r ^ (2 * (j + 1))
            ≤ ∑ j ∈ Finset.range N, (r ^ 2) ^ j :=
              Finset.sum_le_sum fun j _ => by
                rw [← pow_mul]; exact pow_le_pow_of_le_one hr0 hr1.le (by omega)
          _ ≤ ∑' j : ℕ, (r ^ 2) ^ j :=
              (summable_geometric_of_lt_one (sq_nonneg r) hr2).sum_le_tsum _ fun _ _ =>
                pow_nonneg (sq_nonneg r) _
          _ = 1 / (1 - r ^ 2) := by rw [tsum_geometric_of_lt_one (sq_nonneg r) hr2, one_div]
private lemma finite_qpoch_lower_bound {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, δ ≤ ‖∏ j ∈ Finset.range m, (1 - q ^ (2 * (j + 1)))‖ := by
  have hm : Multipliable (fun k : ℕ => 1 - q ^ (2 * (k + 1))) := by
    simpa only [Nat.mul_add] using ms_q hq 2 2 (by omega)
  have hPne : (∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) ≠ 0 := by
    simpa only [Nat.mul_add] using tp_sub_ne0 hq 2 2 (by omega) (by omega)
  have htend : Tendsto (fun m : ℕ => ‖∏ j ∈ Finset.range m, (1 - q ^ (2 * (j + 1)))‖)
      atTop (𝓝 ‖∏' k : ℕ, (1 - q ^ (2 * (k + 1)))‖) :=
    hm.hasProd.tendsto_prod_nat.norm
  have hpos : 0 < ‖∏' k : ℕ, (1 - q ^ (2 * (k + 1)))‖ / 2 := half_pos (norm_pos_iff.mpr hPne)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_order.mp htend).1 _ (half_lt_self (norm_pos_iff.mpr hPne)))
  have hfin : ∀ m : ℕ, 0 < ‖∏ j ∈ Finset.range m, (1 - q ^ (2 * (j + 1)))‖ := fun m =>
    norm_pos_iff.mpr (fq_ne0 hq m)
  let S : Finset ℝ := (Finset.range M).image
    (fun m => ‖∏ j ∈ Finset.range m, (1 - q ^ (2 * (j + 1)))‖) ∪
    {‖∏' k : ℕ, (1 - q ^ (2 * (k + 1)))‖ / 2}
  have hSne : S.Nonempty := ⟨_, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  refine ⟨S.min' hSne, ?_, fun m => ?_⟩
  · obtain ⟨x, hx, hxmin⟩ : ∃ x ∈ S, S.min' hSne = x := ⟨S.min' hSne, S.min'_mem hSne, rfl⟩
    rw [hxmin]
    rcases Finset.mem_union.mp hx with him | hsing
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp him; exact hfin m
    · rw [Finset.mem_singleton.mp hsing]; exact hpos
  · by_cases hmM : m < M
    · exact S.min'_le _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hmM, rfl⟩))
    · exact le_trans (S.min'_le _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
        (hM m (by omega)).le
private lemma fin_jtp {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) (N : ℕ) :
    ∏ k ∈ Finset.range N, ((1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (∏ j ∈ Finset.range (2 * N), (1 - q ^ (2 * (j + 1)))) /
          ((∏ j ∈ Finset.range (N - n).toNat, (1 - q ^ (2 * (j + 1)))) *
            (∏ j ∈ Finset.range (N + n).toNat, (1 - q ^ (2 * (j + 1))))) *
          (z ^ n * q ^ (n ^ 2)) := by
  let P : ℕ → ℂ := fun m => ∏ j ∈ Finset.range m, (1 - q ^ (2 * (j + 1)))
  have hPne : ∀ m, P m ≠ 0 := fq_ne0 hq
  have hPsucc : ∀ m, P (m + 1) = P m * (1 - q ^ (2 * (m + 1))) := Finset.prod_range_succ _
  let c : ℕ → ℤ → ℂ := fun M n =>
    if -(M : ℤ) ≤ n ∧ n ≤ (M : ℤ) then
      P (2 * M) / (P (M - n).toNat * P (M + n).toNat) * q ^ (n.natAbs ^ 2)
    else 0
  suffices hmain : ∀ M : ℕ,
      ∏ k ∈ Finset.range M, ((1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))) =
        ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c M n * z ^ n by
    rw [hmain N]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn; simp only [c, P, hn, and_self, ↓reduceIte, zsq_pw]; ring
  intro M
  induction M with
  | zero =>
    simp only [c, P, Finset.range_zero, Finset.prod_empty, Nat.cast_zero, neg_zero,
      Finset.Icc_self, Finset.sum_singleton, le_refl, and_self, ↓reduceIte, Nat.mul_zero,
      sub_self, add_zero, Int.toNat_zero, mul_one, div_self one_ne_zero, Int.natAbs_zero,
      zero_pow (by omega : 2 ≠ 0), pow_zero, zpow_zero, mul_one]
  | succ K ih =>
    have hshift : ∀ m : ℤ, -(K : ℤ) ≤ m → m < (K : ℤ) →
        q ^ (2 * K + 1) * c K m * (1 - q ^ (2 * ((K - (m + 1)).toNat + 1))) =
          c K (m + 1) * (q ^ (2 * ((K - (m + 1)).toNat + 1)) - q ^ (4 * K + 2)) := by
      intro m hm1 hm2; have hc0 : -(K : ℤ) ≤ m ∧ m ≤ (K : ℤ) := ⟨hm1, hm2.le⟩
      have hc1 : -(K : ℤ) ≤ m + 1 ∧ m + 1 ≤ (K : ℤ) := ⟨by omega, by omega⟩
      simp only [c, hc0, hc1, and_self, ↓reduceIte]; let a := (K - (m + 1)).toNat
      let b := (K + m).toNat; have ha : (K - m).toNat = a + 1 := by dsimp only [a]; omega
      have hb : (K + (m + 1)).toNat = b + 1 := by dsimp only [b]; omega
      have hexp : 2 * K + 1 + m.natAbs ^ 2 = (m + 1).natAbs ^ 2 + 2 * (a + 1) := by
        have h1 : ((2 * K + 1 + m.natAbs ^ 2 : ℕ) : ℤ) =
            (((m + 1).natAbs ^ 2 + 2 * (a + 1) : ℕ) : ℤ) := by
          push_cast; rw [sq_abs, sq_abs]
          have haZ : (a : ℤ) + 1 = (K : ℤ) - m := by dsimp only [a]; omega
          linear_combination -2 * haZ
        exact Nat.cast_injective h1
      have hqsub : q ^ (2 * (a + 1)) * (1 - q ^ (2 * (b + 1))) =
          q ^ (2 * (a + 1)) - q ^ (4 * K + 2) := by
        rw [mul_sub, mul_one, ← pow_add, show 2 * (a + 1) + 2 * (b + 1) = 4 * K + 2 by
          dsimp only [a, b]; omega]
      rw [show (K - (m + 1)).toNat = a from rfl, ha, hb, hPsucc a, hPsucc b]; have hPa := hPne a
      have hPb := hPne b; have h1a := sub_q0 hq (m := 2 * (a + 1)) (by omega)
      have h1b := sub_q0 hq (m := 2 * (b + 1)) (by omega)
      have hpow : q ^ (2 * K + 1) * q ^ (m.natAbs ^ 2) =
          q ^ ((m + 1).natAbs ^ 2) * q ^ (2 * (a + 1)) := by
        rw [← pow_add, ← pow_add, hexp]
      rw [← hqsub]
      have hd1 : P a * (1 - q ^ (2 * (a + 1))) * P b ≠ 0 := mul_ne_zero (mul_ne_zero hPa h1a) hPb
      have hd2 : P a * (P b * (1 - q ^ (2 * (b + 1)))) ≠ 0 := mul_ne_zero hPa (mul_ne_zero hPb h1b)
      have hl : q ^ (2 * K + 1) * (P (2 * K) / (P a * (1 - q ^ (2 * (a + 1))) * P b) *
            q ^ (m.natAbs ^ 2)) * (1 - q ^ (2 * (a + 1))) =
          (q ^ (2 * K + 1) * P (2 * K) * q ^ (m.natAbs ^ 2) * (1 - q ^ (2 * (a + 1)))) /
            (P a * (1 - q ^ (2 * (a + 1))) * P b) := by ring
      rw [hl, div_eq_iff hd1]
      have hr : P (2 * K) / (P a * (P b * (1 - q ^ (2 * (b + 1))))) * q ^ ((m + 1).natAbs ^ 2) *
          (q ^ (2 * (a + 1)) * (1 - q ^ (2 * (b + 1)))) * (P a * (1 - q ^ (2 * (a + 1))) * P b) =
          P (2 * K) / (P a * (P b * (1 - q ^ (2 * (b + 1))))) *
            (P a * (P b * (1 - q ^ (2 * (b + 1))))) *
            (q ^ ((m + 1).natAbs ^ 2) * q ^ (2 * (a + 1)) * (1 - q ^ (2 * (a + 1)))) := by ring
      rw [hr, div_mul_cancel₀ _ hd2, ← hpow]; ring
    have hsymm : ∀ n : ℤ, c K (-n) = c K n := by
      intro n
      by_cases hn : -(K : ℤ) ≤ n ∧ n ≤ (K : ℤ)
      · have hn' : -(K : ℤ) ≤ -n ∧ -n ≤ (K : ℤ) := ⟨by omega, by omega⟩
        simp only [c, hn, hn', and_self, ↓reduceIte, sub_neg_eq_add, Int.natAbs_neg,
          show (K : ℤ) + -n = (K : ℤ) - n by ring, mul_comm (P (K + n).toNat)]
      · have hn' : ¬(-(K : ℤ) ≤ -n ∧ -n ≤ (K : ℤ)) := by omega
        simp only [c, hn, hn', ↓reduceIte]
    have hstep : ∀ n ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ),
        c (K + 1) n = (1 + q ^ (4 * K + 2)) * c K n +
          q ^ (2 * K + 1) * c K (n - 1) + q ^ (2 * K + 1) * c K (n + 1) := by
      intro n hn; rw [Finset.mem_Icc] at hn
      by_cases htop : n = ((K + 1 : ℕ) : ℤ)
      · subst htop
        have h1 : ¬(-(K : ℤ) ≤ ((K + 1 : ℕ) : ℤ) ∧ ((K + 1 : ℕ) : ℤ) ≤ (K : ℤ)) := by
          push_cast; omega
        have h2 : -(K : ℤ) ≤ ((K + 1 : ℕ) : ℤ) - 1 ∧ ((K + 1 : ℕ) : ℤ) - 1 ≤ (K : ℤ) := by
          push_cast; omega
        have h3 : ¬(-(K : ℤ) ≤ ((K + 1 : ℕ) : ℤ) + 1 ∧ ((K + 1 : ℕ) : ℤ) + 1 ≤ (K : ℤ)) := by
          push_cast; omega
        simp only [c, hn, h1, h2, h3, and_self, ↓reduceIte, mul_zero, add_zero, zero_add]
        rw [show (((K + 1 : ℕ) : ℤ) - ((K + 1 : ℕ) : ℤ)).toNat = 0 by omega,
          show (((K + 1 : ℕ) : ℤ) + ((K + 1 : ℕ) : ℤ)).toNat = 2 * (K + 1) by omega,
          show ((K : ℤ) - (((K + 1 : ℕ) : ℤ) - 1)).toNat = 0 by omega,
          show ((K : ℤ) + (((K + 1 : ℕ) : ℤ) - 1)).toNat = 2 * K by omega,
          show P 0 = 1 from rfl, one_mul, one_mul, div_self (hPne (2 * (K + 1))),
          div_self (hPne (2 * K)),
          show ((K + 1 : ℕ) : ℤ) - 1 = (K : ℤ) by push_cast; ring, Int.natAbs_natCast,
          Int.natAbs_natCast]
        simp only [one_mul, ← pow_add]; congr 1; ring
      · by_cases hbot : n = -((K + 1 : ℕ) : ℤ)
        · subst hbot
          have h1 : ¬(-(K : ℤ) ≤ -((K + 1 : ℕ) : ℤ) ∧ -((K + 1 : ℕ) : ℤ) ≤ (K : ℤ)) := by
            push_cast; omega
          have h2 : ¬(-(K : ℤ) ≤ -((K + 1 : ℕ) : ℤ) - 1 ∧
              -((K + 1 : ℕ) : ℤ) - 1 ≤ (K : ℤ)) := by push_cast; omega
          have h3 : -(K : ℤ) ≤ -((K + 1 : ℕ) : ℤ) + 1 ∧
              -((K + 1 : ℕ) : ℤ) + 1 ≤ (K : ℤ) := by push_cast; omega
          simp only [c, hn, h1, h2, h3, and_self, ↓reduceIte, mul_zero, add_zero]
          rw [show (((K + 1 : ℕ) : ℤ) - -((K + 1 : ℕ) : ℤ)).toNat = 2 * (K + 1) by omega,
            show (((K + 1 : ℕ) : ℤ) + -((K + 1 : ℕ) : ℤ)).toNat = 0 by omega,
            show ((K : ℤ) - (-((K + 1 : ℕ) : ℤ) + 1)).toNat = 2 * K by omega,
            show ((K : ℤ) + (-((K + 1 : ℕ) : ℤ) + 1)).toNat = 0 by omega,
            show P 0 = 1 from rfl, mul_one, mul_one, div_self (hPne (2 * (K + 1))),
            div_self (hPne (2 * K)),
            show (-((K + 1 : ℕ) : ℤ) + 1).natAbs = K by omega,
            show (-((K + 1 : ℕ) : ℤ)).natAbs = K + 1 by omega]
          simp only [one_mul, ← pow_add]; ring
        · have hmid : -(K : ℤ) ≤ n ∧ n ≤ (K : ℤ) := by push_cast at hn htop hbot; omega
          let a := (K - n).toNat; let b := (K + n).toNat
          have ha1 : 1 - q ^ (2 * (a + 1)) ≠ 0 := sub_q0 hq (Nat.succ_pos _)
          have hb1 : 1 - q ^ (2 * (b + 1)) ≠ 0 := sub_q0 hq (Nat.succ_pos _)
          have hleft : q ^ (2 * K + 1) * c K (n - 1) * (1 - q ^ (2 * (a + 1))) =
              c K n * (q ^ (2 * (a + 1)) - q ^ (4 * K + 2)) := by
            by_cases hlow : n = -(K : ℤ)
            · have hno : ¬(-(K : ℤ) ≤ n - 1 ∧ n - 1 ≤ (K : ℤ)) := by omega
              have ha2 : 2 * (a + 1) = 4 * K + 2 := by dsimp only [a]; omega
              simp only [c, hno, ↓reduceIte, mul_zero, zero_mul, ha2, sub_self]
            · simpa only [sub_add_cancel, a] using hshift (n - 1) (by omega) (by omega)
          have hright : q ^ (2 * K + 1) * c K (n + 1) * (1 - q ^ (2 * (b + 1))) =
              c K n * (q ^ (2 * (b + 1)) - q ^ (4 * K + 2)) := by
            by_cases hhigh : n = (K : ℤ)
            · have hno : ¬(-(K : ℤ) ≤ n + 1 ∧ n + 1 ≤ (K : ℤ)) := by omega
              have hb2 : 2 * (b + 1) = 4 * K + 2 := by dsimp only [b]; omega
              simp only [c, hno, ↓reduceIte, mul_zero, zero_mul, hb2, sub_self]
            · have hs := hshift (-n - 1) (by omega) (by omega)
              rw [show -n - 1 + 1 = -n by ring, show -n - 1 = -(n + 1) by ring, hsymm (n + 1),
                hsymm n, show (K - -n).toNat = b by dsimp only [b]; omega] at hs
              exact hs
          have hlhs : c (K + 1) n * ((1 - q ^ (2 * (a + 1))) * (1 - q ^ (2 * (b + 1)))) =
              c K n * ((1 - q ^ (4 * K + 2)) * (1 - q ^ (4 * K + 4))) := by
            simp only [c, hn, hmid, and_self, ↓reduceIte]
            rw [show (((K + 1 : ℕ) : ℤ) - n).toNat = a + 1 by dsimp only [a]; omega,
              show (((K + 1 : ℕ) : ℤ) + n).toNat = b + 1 by dsimp only [b]; omega,
              show (K - n).toNat = a from rfl, show (K + n).toNat = b from rfl,
              show 2 * (K + 1) = 2 * K + 1 + 1 by omega, hPsucc (2 * K + 1), hPsucc (2 * K),
              show 2 * (2 * K + 1) = 4 * K + 2 by omega,
              show 2 * (2 * K + 1 + 1) = 4 * K + 4 by omega, hPsucc a, hPsucc b]
            have hPa := hPne a; have hPb := hPne b; field_simp [hPa, hPb, ha1, hb1]
          apply mul_right_cancel₀ (mul_ne_zero ha1 hb1)
          rw [hlhs]
          have hxy : q ^ (2 * (a + 1)) * q ^ (2 * (b + 1)) = q ^ (4 * K + 4) := by
            rw [← pow_add]; congr 1; dsimp only [a, b]; omega
          calc c K n * ((1 - q ^ (4 * K + 2)) * (1 - q ^ (4 * K + 4)))
              = c K n * ((1 - q ^ (4 * K + 2)) *
                  (1 - q ^ (2 * (a + 1)) * q ^ (2 * (b + 1)))) := by rw [hxy]
            _ = (1 + q ^ (4 * K + 2)) * c K n *
                  ((1 - q ^ (2 * (a + 1))) * (1 - q ^ (2 * (b + 1)))) +
                c K n * (q ^ (2 * (a + 1)) - q ^ (4 * K + 2)) * (1 - q ^ (2 * (b + 1))) +
                c K n * (q ^ (2 * (b + 1)) - q ^ (4 * K + 2)) * (1 - q ^ (2 * (a + 1))) := by ring
            _ = _ := by rw [← hleft, ← hright]; ring
    rw [Finset.prod_range_succ, ih]
    have hexp_fac : (1 + z * q ^ (2 * K + 1)) * (1 + z⁻¹ * q ^ (2 * K + 1)) =
        (1 + q ^ (4 * K + 2)) + q ^ (2 * K + 1) * z + q ^ (2 * K + 1) * z⁻¹ := by
      have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
      calc (1 + z * q ^ (2 * K + 1)) * (1 + z⁻¹ * q ^ (2 * K + 1))
          = 1 + (z * z⁻¹) * (q ^ (2 * K + 1) * q ^ (2 * K + 1)) +
              q ^ (2 * K + 1) * z + q ^ (2 * K + 1) * z⁻¹ := by ring
        _ = _ := by rw [hzz, one_mul, ← pow_add, show 2 * K + 1 + (2 * K + 1) = 4 * K + 2 by omega]
    have hrhs_step : ∑ n ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ), c (K + 1) n * z ^ n =
        (∑ n ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ),
          (1 + q ^ (4 * K + 2)) * c K n * z ^ n) +
        (∑ n ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ),
          q ^ (2 * K + 1) * c K (n - 1) * z ^ n) +
        (∑ n ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ),
          q ^ (2 * K + 1) * c K (n + 1) * z ^ n) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n hn => by rw [hstep n hn, add_mul, add_mul]
    rw [hexp_fac, hrhs_step]
    have hs0 : (∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c K n * z ^ n) * (1 + q ^ (4 * K + 2)) =
        ∑ n ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ),
          (1 + q ^ (4 * K + 2)) * c K n * z ^ n := by
      rw [Finset.sum_mul]
      have hcomm : ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c K n * z ^ n * (1 + q ^ (4 * K + 2)) =
          ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (1 + q ^ (4 * K + 2)) * c K n * z ^ n :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hcomm]
      refine Finset.sum_subset (fun n hn => by
          rw [Finset.mem_Icc] at hn ⊢; push_cast; omega) (fun n _ hnot => ?_)
      rw [Finset.mem_Icc] at hnot; simp only [c, hnot, ↓reduceIte, mul_zero, zero_mul]
    rw [show (∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c K x * z ^ x) *
        (1 + q ^ (4 * K + 2) + q ^ (2 * K + 1) * z + q ^ (2 * K + 1) * z⁻¹) =
        (∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c K x * z ^ x) * (1 + q ^ (4 * K + 2)) +
        (∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c K x * z ^ x) * (q ^ (2 * K + 1) * z) +
        (∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c K x * z ^ x) * (q ^ (2 * K + 1) * z⁻¹) by ring]
    rw [hs0]; congr 1
    · apply congrArg (_ + ·)
      rw [Finset.sum_mul]
      have h1 : ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c K x * z ^ x * (q ^ (2 * K + 1) * z) =
          ∑ n ∈ Finset.Icc (-(K : ℤ) + 1) ((K : ℤ) + 1),
            q ^ (2 * K + 1) * c K (n - 1) * z ^ n := by
        refine Finset.sum_bij (fun m _ => m + 1)
          (fun m hm => by rw [Finset.mem_Icc] at hm ⊢; omega)
          (fun _ _ _ _ h => add_right_cancel h)
          (fun n hn => ⟨n - 1, by rw [Finset.mem_Icc] at hn ⊢; omega, sub_add_cancel n 1⟩)
          fun m _ => by rw [add_sub_cancel_right, zpow_add_one₀ hz]; ring
      rw [h1]
      refine Finset.sum_subset (fun n hn => by
          rw [Finset.mem_Icc] at hn ⊢; push_cast; omega) fun n hn hnot => ?_
      rw [Finset.mem_Icc] at hn hnot
      have hno : ¬(-(K : ℤ) ≤ n - 1 ∧ n - 1 ≤ (K : ℤ)) := by push_cast at hn; omega
      simp only [c, hno, ↓reduceIte, mul_zero, zero_mul]
    · rw [Finset.sum_mul]
      have h1 : ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c K x * z ^ x * (q ^ (2 * K + 1) * z⁻¹) =
          ∑ n ∈ Finset.Icc (-(K : ℤ) - 1) ((K : ℤ) - 1),
            q ^ (2 * K + 1) * c K (n + 1) * z ^ n := by
        refine Finset.sum_bij (fun m _ => m - 1)
          (fun m hm => by rw [Finset.mem_Icc] at hm ⊢; omega)
          (fun _ _ _ _ h => by linarith)
          (fun n hn => ⟨n + 1, by rw [Finset.mem_Icc] at hn ⊢; omega, add_sub_cancel_right n 1⟩)
          fun m _ => by rw [sub_add_cancel, zpow_sub_one₀ hz]; ring
      rw [h1]
      refine Finset.sum_subset (fun n hn => by
          rw [Finset.mem_Icc] at hn ⊢; push_cast; omega) fun n hn hnot => ?_
      rw [Finset.mem_Icc] at hn hnot
      have hno : ¬(-(K : ℤ) ≤ n + 1 ∧ n + 1 ≤ (K : ℤ)) := by push_cast at hn; omega
      simp only [c, hno, ↓reduceIte, mul_zero, zero_mul]
private lemma tendsto_tsum_dominated_int {F : ℕ → ℤ → ℂ} {f : ℤ → ℂ} {g : ℤ → ℝ}
    (hg : Summable g) (hpw : ∀ n : ℤ, Tendsto (fun N : ℕ => F N n) atTop (𝓝 (f n)))
    (hbd : ∀ N : ℕ, ∀ n : ℤ, ‖F N n‖ ≤ g n) :
    Tendsto (fun N : ℕ => ∑' n : ℤ, F N n) atTop (𝓝 (∑' n : ℤ, f n)) := by
  have hg_nn : ∀ n : ℤ, 0 ≤ g n := fun n => le_trans (norm_nonneg _) (hbd 0 n)
  have hf_bd : ∀ n : ℤ, ‖f n‖ ≤ g n := fun n =>
    le_of_tendsto (hpw n).norm (Filter.Eventually.of_forall fun N => hbd N n)
  have hF_sum : ∀ N : ℕ, Summable (F N) := fun N =>
    Summable.of_norm_bounded hg fun n => hbd N n
  have hf_sum : Summable f := Summable.of_norm_bounded hg hf_bd; rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ : ∃ s : Finset ℤ, ∑' n : ℤ, (if n ∈ s then (0 : ℝ) else g n) < ε / 4 := by
    obtain ⟨s, hs⟩ := eventually_atTop.mp
      ((tendsto_order.mp hg.hasSum).1 (∑' n : ℤ, g n - ε / 4) (by linarith))
    refine ⟨s, ?_⟩
    have hsplit : (∑ n ∈ s, g n) + ∑' n : ℤ, (if n ∈ s then (0 : ℝ) else g n) = ∑' n : ℤ, g n := by
      have hite : Summable (fun n : ℤ => if n ∈ s then (0 : ℝ) else g n) :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact le_rfl; exact hg_nn n])
          (fun n => by split_ifs <;> [exact hg_nn n; exact le_rfl]) hg
      have hfin : Summable (fun n : ℤ => if n ∈ s then g n else 0) :=
        summable_of_ne_finset_zero (s := s) fun n hn => if_neg hn
      rw [show (∑ n ∈ s, g n) = ∑' n : ℤ, (if n ∈ s then g n else 0) by
        rw [tsum_eq_sum fun n hn => if_neg hn]
        exact Finset.sum_congr rfl fun n hn => (if_pos hn).symm, ← hfin.tsum_add hite]
      exact tsum_congr fun n => by split_ifs <;> simp only [add_zero, zero_add]
    linarith [hs s Finset.Subset.rfl]
  have hfin_tend : Tendsto (fun N : ℕ => ∑ n ∈ s, (F N n - f n)) atTop
      (𝓝 (∑ _n ∈ s, (0 : ℂ))) :=
    tendsto_finsetSum s fun n _ => by simpa only [sub_self] using (hpw n).sub_const (f n)
  simp only [Finset.sum_const_zero] at hfin_tend
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hfin_tend (ε / 2) (by linarith)
  refine ⟨N0, fun N hN => ?_⟩
  rw [dist_eq_norm, ← (hF_sum N).tsum_sub hf_sum]
  have hite_g : Summable (fun n : ℤ => if n ∈ s then (0 : ℝ) else 2 * g n) := by
    have : (fun n : ℤ => if n ∈ s then (0 : ℝ) else 2 * g n) =
        fun n : ℤ => 2 * (if n ∈ s then (0 : ℝ) else g n) := by
      ext n; split_ifs <;> ring
    rw [this]
    exact (Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact le_rfl; exact hg_nn n])
      (fun n => by split_ifs <;> [exact hg_nn n; exact le_rfl]) hg).mul_left 2
  have hdecomp : (∑' n : ℤ, (F N n - f n)) =
      (∑ n ∈ s, (F N n - f n)) + ∑' n : ℤ, (if n ∈ s then 0 else F N n - f n) := by
    have h1 : Summable (fun n : ℤ => if n ∈ s then F N n - f n else 0) :=
      summable_of_ne_finset_zero (s := s) fun n hn => if_neg hn
    have h2 : Summable (fun n : ℤ => if n ∈ s then 0 else F N n - f n) :=
      Summable.of_norm_bounded hite_g fun n => by
        split_ifs
        · simp only [norm_zero, le_refl]
        · calc ‖F N n - f n‖ ≤ ‖F N n‖ + ‖f n‖ := norm_sub_le _ _
            _ ≤ 2 * g n := by linarith [hbd N n, hf_bd n]
    rw [show (∑ n ∈ s, (F N n - f n)) = ∑' n : ℤ, (if n ∈ s then F N n - f n else 0) by
      rw [tsum_eq_sum fun n hn => if_neg hn]
      exact Finset.sum_congr rfl fun n hn => (if_pos hn).symm, ← h1.tsum_add h2]
    exact tsum_congr fun n => by split_ifs <;> simp only [add_zero, zero_add]
  have htail : ‖∑' n : ℤ, (if n ∈ s then 0 else F N n - f n)‖ ≤ 2 * (ε / 4) := by
    have hpt : ∀ n : ℤ, ‖if n ∈ s then (0 : ℂ) else F N n - f n‖ ≤
        if n ∈ s then (0 : ℝ) else 2 * g n := fun n => by
      split_ifs
      · simp only [norm_zero, le_refl]
      · linarith [norm_sub_le (F N n) (f n), hbd N n, hf_bd n]
    have hsn : Summable (fun n : ℤ => ‖if n ∈ s then (0 : ℂ) else F N n - f n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hite_g
    have h1 : ‖∑' n : ℤ, (if n ∈ s then 0 else F N n - f n)‖ ≤
        ∑' n : ℤ, (if n ∈ s then (0 : ℝ) else 2 * g n) :=
      (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hpt hite_g)
    have h2 : ∑' n : ℤ, (if n ∈ s then (0 : ℝ) else 2 * g n) =
        2 * ∑' n : ℤ, (if n ∈ s then (0 : ℝ) else g n) := by
      rw [← tsum_mul_left]; exact tsum_congr fun n => by split_ifs <;> ring
    linarith [h1, h2, hs]
  have hhead : ‖∑ n ∈ s, (F N n - f n)‖ < ε / 2 := by simpa only [dist_zero_right] using hN0 N hN
  rw [hdecomp]
  linarith [norm_add_le (∑ n ∈ s, (F N n - f n)) (∑' n : ℤ, (if n ∈ s then 0 else F N n - f n))]

/-- The Jacobi triple product identity on the open unit disc: for every `q, z : ℂ` with `‖q‖ < 1`
and `z ≠ 0`, the infinite product `∏_{k ≥ 0} (1 - q^(2k+2))(1 + z q^(2k+1))(1 + z⁻¹ q^(2k+1))`
converges unconditionally to `∑_{n ∈ ℤ} z^n q^(n^2)`. -/
theorem jacobi_triple_product (q z : ℂ) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasProd
      (fun k : ℕ => (1 - q ^ (2 * k + 2)) * (1 + z * q ^ (2 * k + 1)) *
        (1 + z⁻¹ * q ^ (2 * k + 1)))
      (∑' n : ℤ, z ^ n * q ^ (n ^ 2)) := by
  have hm1 : Multipliable (fun k : ℕ => 1 - q ^ (2 * (k + 1))) := by
    simpa only [Nat.mul_add] using ms_q hq 2 2 (by omega)
  have hm2 : Multipliable (fun k : ℕ => 1 + z * q ^ (2 * k + 1)) :=
    (mg_ne0 (c := z) hq 2 1 (by omega)).1
  have hm3 : Multipliable (fun k : ℕ => 1 + z⁻¹ * q ^ (2 * k + 1)) :=
    (mg_ne0 (c := z⁻¹) hq 2 1 (by omega)).1
  have hmp : HasProd
      (fun k : ℕ => (1 - q ^ (2 * k + 2)) * (1 + z * q ^ (2 * k + 1)) *
        (1 + z⁻¹ * q ^ (2 * k + 1)))
      ((∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) * (∏' k : ℕ, (1 + z * q ^ (2 * k + 1))) *
        (∏' k : ℕ, (1 + z⁻¹ * q ^ (2 * k + 1)))) := by
    have h1' : HasProd (fun k : ℕ => 1 - q ^ (2 * k + 2))
        (∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) := by
      simpa only [Nat.mul_add] using hm1.hasProd
    exact (h1'.mul hm2.hasProd).mul hm3.hasProd
  suffices heq : (∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) * (∏' k : ℕ, (1 + z * q ^ (2 * k + 1))) *
      (∏' k : ℕ, (1 + z⁻¹ * q ^ (2 * k + 1))) = ∑' n : ℤ, z ^ n * q ^ (n ^ 2) by
    rwa [← heq]
  let P : ℕ → ℂ := fun m => ∏ j ∈ Finset.range m, (1 - q ^ (2 * (j + 1)))
  let Pinf : ℂ := ∏' k : ℕ, (1 - q ^ (2 * (k + 1)))
  have hPtend : Tendsto P atTop (𝓝 Pinf) := hm1.hasProd.tendsto_prod_nat
  have hPinf_ne : Pinf ≠ 0 := by
    dsimp only [Pinf]
    simpa only [Nat.mul_add] using tp_sub_ne0 hq 2 2 (by omega) (by omega)
  let F : ℕ → ℤ → ℂ := fun N n =>
    if -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ) then
      P N * (P (2 * N) / (P (N - n).toNat * P (N + n).toNat)) * (z ^ n * q ^ (n ^ 2))
    else 0
  have hnat_tend : Tendsto
      (fun N : ℕ => ∏ k ∈ Finset.range N,
        ((1 - q ^ (2 * k + 2)) * (1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))))
      atTop (𝓝 (Pinf * (∏' k : ℕ, (1 + z * q ^ (2 * k + 1))) *
        (∏' k : ℕ, (1 + z⁻¹ * q ^ (2 * k + 1))))) :=
    hmp.tendsto_prod_nat
  have hprod_eq : ∀ N : ℕ, ∏ k ∈ Finset.range N,
        ((1 - q ^ (2 * k + 2)) * (1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))) =
      ∑' n : ℤ, F N n := by
    intro N
    have hsplit : ∏ k ∈ Finset.range N,
        ((1 - q ^ (2 * k + 2)) * (1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))) =
        P N * ∏ k ∈ Finset.range N, ((1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))) := by
      simp only [P, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, mul_assoc]
    rw [hsplit, fin_jtp hq hz N, Finset.mul_sum,
      tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun n hn => by
        rw [Finset.mem_Icc] at hn; simp only [F, hn, ↓reduceIte]]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn; simp only [F, P, hn, and_self, ↓reduceIte, mul_assoc]
  obtain ⟨δ, hδ, hPlow⟩ := finite_qpoch_lower_bound hq
  let M : ℝ := Real.exp (1 / (1 - ‖q‖ ^ 2))
  have hPup : ∀ m : ℕ, ‖P m‖ ≤ M := fun m => by
    calc ‖P m‖ ≤ ∏ j ∈ Finset.range m, ‖1 - q ^ (2 * (j + 1))‖ := (norm_prod _ _).le
      _ ≤ ∏ j ∈ Finset.range m, (1 + ‖q‖ ^ (2 * (j + 1))) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => by
            simpa only [norm_one, norm_pow] using norm_sub_le (1 : ℂ) (q ^ (2 * (j + 1)))
      _ ≤ M := prod_one_add_norm_bound (norm_nonneg q) hq m
  let C : ℝ := M ^ 2 / δ ^ 2
  have hF_bound : ∀ N : ℕ, ∀ n : ℤ, ‖F N n‖ ≤ C * ‖z ^ n * q ^ (n ^ 2)‖ := by
    intro N n
    by_cases hn : -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ)
    · simp only [F, hn, and_self, ↓reduceIte]
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [norm_mul, norm_div, norm_mul]
      have hnum : ‖P N‖ * ‖P (2 * N)‖ ≤ M ^ 2 := by
        rw [sq]
        exact mul_le_mul (hPup N) (hPup (2 * N)) (norm_nonneg _) (le_trans (norm_nonneg _) (hPup 0))
      have hden : δ ^ 2 ≤ ‖P (N - n).toNat‖ * ‖P (N + n).toNat‖ := by
        rw [sq]; exact mul_le_mul (hPlow _) (hPlow _) hδ.le (le_trans hδ.le (hPlow _))
      rw [← mul_div_assoc]; exact div_le_div₀ (sq_nonneg M) hnum (sq_pos_of_pos hδ) hden
    · simp only [F, hn, ↓reduceIte, norm_zero]
      exact mul_nonneg (div_nonneg (sq_nonneg M) (sq_nonneg δ)) (norm_nonneg _)
  have hF_pw : ∀ n : ℤ, Tendsto (fun N : ℕ => F N n) atTop (𝓝 (z ^ n * q ^ (n ^ 2))) := by
    intro n
    have hcoeff : Tendsto
        (fun N : ℕ => P N * (P (2 * N) / (P (N - n).toNat * P (N + n).toNat)) *
          (z ^ n * q ^ (n ^ 2)))
        atTop (𝓝 (Pinf * (Pinf / (Pinf * Pinf)) * (z ^ n * q ^ (n ^ 2)))) := by
      have h2N : Tendsto (fun N : ℕ => P (2 * N)) atTop (𝓝 Pinf) :=
        hPtend.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega)
          fun b => ⟨b, by omega⟩)
      have hsub : Tendsto (fun N : ℕ => P (N - n).toNat) atTop (𝓝 Pinf) :=
        hPtend.comp (tendsto_atTop.mpr fun b =>
          eventually_atTop.mpr ⟨(b + n.natAbs : ℕ), fun N hN => by omega⟩)
      have hadd : Tendsto (fun N : ℕ => P (N + n).toNat) atTop (𝓝 Pinf) :=
        hPtend.comp (tendsto_atTop.mpr fun b =>
          eventually_atTop.mpr ⟨(b + n.natAbs : ℕ), fun N hN => by omega⟩)
      exact (hPtend.mul (h2N.div (hsub.mul hadd) (mul_ne_zero hPinf_ne hPinf_ne))).mul_const _
    have hsimp : Pinf * (Pinf / (Pinf * Pinf)) * (z ^ n * q ^ (n ^ 2)) = z ^ n * q ^ (n ^ 2) := by
      have : Pinf * (Pinf / (Pinf * Pinf)) = 1 := by field_simp [hPinf_ne]
      rw [this, one_mul]
    rw [hsimp] at hcoeff
    exact hcoeff.congr' (eventually_atTop.mpr ⟨n.natAbs, fun N hN => by
      have hn : -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ) := ⟨by omega, by omega⟩
      simp only [F, hn, and_self, ↓reduceIte]⟩)
  have htsum_tend : Tendsto (fun N : ℕ => ∑' n : ℤ, F N n) atTop
      (𝓝 (∑' n : ℤ, z ^ n * q ^ (n ^ 2))) :=
    tendsto_tsum_dominated_int ((sm_jtp hq hz).norm.mul_left C) hF_pw hF_bound
  simp_rw [hprod_eq] at hnat_tend
  exact tendsto_nhds_unique hnat_tend htsum_tend
private lemma t3_pr {q : ℂ} (hq : ‖q‖ < 1) :
    theta3 q = (∏' k : ℕ, (1 - q ^ (2 * k + 2))) * (∏' k : ℕ, (1 + q ^ (2 * k + 1))) ^ 2 := by
  have hjtp := jacobi_triple_product q 1 hq one_ne_zero
  simp only [one_zpow, one_mul, inv_one] at hjtp
  have hm1 : Multipliable (fun k : ℕ => 1 - q ^ (2 * k + 2)) :=
    ms_q hq 2 2 (by omega)
  have hm2 : Multipliable (fun k : ℕ => 1 + q ^ (2 * k + 1)) :=
    ma_q hq 2 1 (by omega)
  rw [theta3, ← hjtp.tprod_eq, ((hm1.hasProd.mul hm2.hasProd).mul hm2.hasProd).tprod_eq, sq,
    mul_assoc]
private lemma t4_pr {q : ℂ} (hq : ‖q‖ < 1) :
    theta4 q = (∏' k : ℕ, (1 - q ^ (2 * k + 2))) * (∏' k : ℕ, (1 - q ^ (2 * k + 1))) ^ 2 := by
  have hjtp := jacobi_triple_product q (-1) hq (by norm_num)
  have hfun : (fun k : ℕ => (1 - q ^ (2 * k + 2)) * (1 + (-1 : ℂ) * q ^ (2 * k + 1)) *
      (1 + (-1 : ℂ)⁻¹ * q ^ (2 * k + 1))) =
      fun k : ℕ => (1 - q ^ (2 * k + 2)) * (1 - q ^ (2 * k + 1)) * (1 - q ^ (2 * k + 1)) := by
    ext k; norm_num; ring
  rw [hfun] at hjtp
  have hm1 : Multipliable (fun k : ℕ => 1 - q ^ (2 * k + 2)) :=
    ms_q hq 2 2 (by omega)
  have hm2 : Multipliable (fun k : ℕ => 1 - q ^ (2 * k + 1)) :=
    ms_q hq 2 1 (by omega)
  rw [theta4, ← hjtp.tprod_eq, ((hm1.hasProd.mul hm2.hasProd).mul hm2.hasProd).tprod_eq, sq,
    mul_assoc]
private lemma two_mul_pronic_sum {q : ℂ} (hq : ‖q‖ < 1) :
    2 * ∑' n : ℕ, q ^ (n * (n + 1)) =
      2 * ((∏' k : ℕ, (1 - q ^ (2 * k + 2))) * (∏' k : ℕ, (1 + q ^ (2 * k + 2))) ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hs : ∑' n : ℕ, (0 : ℂ) ^ (n * (n + 1)) = 1 := by
      rw [tsum_eq_single 0 fun n hn => zero_pow (by
        rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨k, rfl⟩
        exact Nat.mul_ne_zero (Nat.succ_ne_zero k) (Nat.succ_ne_zero (k + 1)))]
      simp only [Nat.zero_mul, pow_zero]
    have hp1 : (∏' k : ℕ, (1 - (0 : ℂ) ^ (2 * k + 2))) = 1 := by
      have : (fun k : ℕ => (1 : ℂ) - (0 : ℂ) ^ (2 * k + 2)) = fun _ => 1 := by
        ext k; rw [zero_pow (Nat.succ_ne_zero _), sub_zero]
      rw [this, tprod_one]
    have hp2 : (∏' k : ℕ, (1 + (0 : ℂ) ^ (2 * k + 2))) = 1 := by
      have : (fun k : ℕ => (1 : ℂ) + (0 : ℂ) ^ (2 * k + 2)) = fun _ => 1 := by
        ext k; rw [zero_pow (Nat.succ_ne_zero _), add_zero]
      rw [this, tprod_one]
    rw [hs, hp1, hp2]; norm_num
  · have hjtp := jacobi_triple_product q q hq hq0
    have hser : ∑' n : ℤ, q ^ n * q ^ (n ^ 2) = 2 * ∑' m : ℕ, q ^ (m * (m + 1)) := by
      have hs := (sm_jtp hq hq0)
      have hsplit : ∑' n : ℤ, q ^ n * q ^ (n ^ 2) = (∑' m : ℕ, q ^ (m : ℤ) * q ^ ((m : ℤ) ^ 2)) +
            (∑' m : ℕ, q ^ (-((m + 1 : ℕ) : ℤ)) * q ^ ((-((m + 1 : ℕ) : ℤ)) ^ 2)) :=
        ts_sp hs
      clear hs
      rw [hsplit]
      have hpos : ∀ m : ℕ, q ^ (m : ℤ) * q ^ ((m : ℤ) ^ 2) = q ^ (m * (m + 1)) := fun m => by
        rw [← zpow_add₀ hq0, show (m : ℤ) + (m : ℤ) ^ 2 = ((m * (m + 1) : ℕ) : ℤ) by
          push_cast; ring, zpow_natCast]
      have hneg : ∀ m : ℕ, q ^ (-((m + 1 : ℕ) : ℤ)) * q ^ ((-((m + 1 : ℕ) : ℤ)) ^ 2) =
            q ^ (m * (m + 1)) := fun m => by
        rw [← zpow_add₀ hq0, show -((m + 1 : ℕ) : ℤ) + (-((m + 1 : ℕ) : ℤ)) ^ 2 =
            ((m * (m + 1) : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast]
      simp_rw [hpos, hneg]
      ring
    have hm1 : Multipliable (fun k : ℕ => 1 - q ^ (2 * k + 2)) :=
      ms_q hq 2 2 (by omega)
    have hm2 : Multipliable (fun k : ℕ => 1 + q ^ (2 * k + 2)) :=
      ma_q hq 2 2 (by omega)
    have hm3 : Multipliable (fun k : ℕ => 1 + q ^ (2 * k)) :=
      ma_q hq 2 0 (by omega)
    have hfun : (fun k : ℕ => (1 - q ^ (2 * k + 2)) * (1 + q * q ^ (2 * k + 1)) *
        (1 + q⁻¹ * q ^ (2 * k + 1))) =
        fun k : ℕ => (1 - q ^ (2 * k + 2)) * (1 + q ^ (2 * k + 2)) * (1 + q ^ (2 * k)) := by
      ext k
      rw [show q * q ^ (2 * k + 1) = q ^ (2 * k + 2) by rw [← pow_succ'],
        show q⁻¹ * q ^ (2 * k + 1) = q ^ (2 * k) by rw [pow_succ', inv_mul_cancel_left₀ hq0]]
    rw [hfun, hser] at hjtp
    have hshift : (∏' k : ℕ, (1 + q ^ (2 * k))) = 2 * ∏' k : ℕ, (1 + q ^ (2 * k + 2)) := by
      have hm3_succ : Multipliable (fun k : ℕ => 1 + q ^ (2 * (k + 1))) :=
        hm2.congr fun k => by rw [Nat.mul_add]
      have hpr : (∏' i : ℕ, (1 + q ^ (2 * i))) =
          (1 + q ^ (2 * 0)) * ∏' i : ℕ, (1 + q ^ (2 * (i + 1))) :=
        tprod_eq_zero_mul' (f := fun i : ℕ => 1 + q ^ (2 * i)) hm3_succ
      rw [hpr, Nat.mul_zero, pow_zero, show (1 : ℂ) + 1 = 2 by norm_num]
      exact congrArg (2 * ·) (tprod_congr fun k => by rw [Nat.mul_add])
    have hprod3 :
        (∏' k : ℕ, (1 - q ^ (2 * k + 2)) * (1 + q ^ (2 * k + 2)) * (1 + q ^ (2 * k))) =
          ((∏' k : ℕ, (1 - q ^ (2 * k + 2))) * (∏' k : ℕ, (1 + q ^ (2 * k + 2)))) *
            (∏' k : ℕ, (1 + q ^ (2 * k))) :=
      ((hm1.hasProd.mul hm2.hasProd).mul hm3.hasProd).tprod_eq
    rw [← hjtp.tprod_eq, hprod3, hshift]
    set A := ∏' k : ℕ, (1 - q ^ (2 * k + 2))
    set B := ∏' k : ℕ, (1 + q ^ (2 * k + 2))
    ring
private lemma t2Q_pr {t : ℂ} (ht : ‖t‖ < 1) :
    theta2Quarter t = 2 * t * ((∏' k : ℕ, (1 - (t ^ 4) ^ (2 * k + 2))) *
        (∏' k : ℕ, (1 + (t ^ 4) ^ (2 * k + 2))) ^ 2) := by
  have hq : ‖t ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by omega)
  have h := two_mul_pronic_sum hq; simp_rw [← pow_mul] at h
  rw [theta2Quarter, mul_comm (2 * t), mul_assoc]
  calc (∑' n : ℕ, t ^ (4 * (n * (n + 1)))) * (2 * t)
      = t * (2 * ∑' n : ℕ, t ^ (4 * (n * (n + 1)))) := by ring
    _ = t * (2 * ((∏' k : ℕ, (1 - t ^ (4 * (2 * k + 2)))) *
          (∏' k : ℕ, (1 + t ^ (4 * (2 * k + 2)))) ^ 2)) := by rw [h]
    _ = _ := by simp_rw [pow_mul]; ring
private lemma t3_ne0 {q : ℂ} (hq : ‖q‖ < 1) : theta3 q ≠ 0 := by
  rw [t3_pr hq]
  exact mul_ne_zero (tp_sub_ne0 hq 2 2 (by omega) (by omega))
    (pow_ne_zero 2 (tp_add_ne0 hq 2 1 (by omega) (by omega)))
private lemma t4_ne0 {q : ℂ} (hq : ‖q‖ < 1) : theta4 q ≠ 0 := by
  rw [t4_pr hq]
  exact mul_ne_zero (tp_sub_ne0 hq 2 2 (by omega) (by omega))
    (pow_ne_zero 2 (tp_sub_ne0 hq 2 1 (by omega) (by omega)))
private lemma t2Q_ne0 {t : ℂ} (ht0 : t ≠ 0) (ht1 : ‖t‖ < 1) :
    theta2Quarter t ≠ 0 := by
  rw [t2Q_pr ht1]
  have hq : ‖t ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht1 (by omega)
  exact mul_ne_zero (mul_ne_zero two_ne_zero ht0)
    (mul_ne_zero (tp_sub_ne0 hq 2 2 (by omega) (by omega))
      (pow_ne_zero 2 (tp_add_ne0 hq 2 2 (by omega) (by omega))))
private lemma nq_lt1 {τ : ℂ} (hτ : 0 < τ.im) :
    ‖exp (↑Real.pi * I * τ)‖ < 1 := by
  rw [norm_exp, Real.exp_lt_one_iff]
  have hre : (↑Real.pi * I * τ).re = -Real.pi * τ.im := by
    rw [mul_assoc, mul_re, ofReal_re, ofReal_im, I_mul_re, zero_mul, sub_zero]; ring
  rw [hre]
  nlinarith [Real.pi_pos]
private lemma ne_lt1 {τ : ℂ} (hτ : 0 < τ.im) {d : ℝ} (hd : 0 < d) :
    ‖exp (↑Real.pi * I * τ / (d : ℂ))‖ < 1 := by
  have heq : ↑Real.pi * I * τ / (d : ℂ) = ↑Real.pi * I * (τ / (d : ℂ)) := by ring
  rw [heq]; apply nq_lt1
  rw [div_ofReal_im]; exact div_pos hτ hd
private lemma t2T_ne0 {τ : ℂ} (hτ : 0 < τ.im) : theta2Tau τ ≠ 0 :=
  t2Q_ne0 (exp_ne_zero _)
    (by
      simpa only [ofReal_ofNat] using
        ne_lt1 hτ (d := (4 : ℝ)) (by norm_num))
private lemma tp_eo {s q : ℂ} (hq : ‖q‖ < 1) :
    (∏' k : ℕ, (1 + s * q ^ (2 * k + 1))) * (∏' k : ℕ, (1 + s * q ^ (2 * k + 2))) =
      ∏' k : ℕ, (1 + s * q ^ (k + 1)) := by
  let f : ℕ → ℂ := fun k => 1 + s * q ^ (k + 1)
  have h1 : Multipliable (fun k : ℕ => f (2 * k)) :=
    (mg_ne0 (c := s) hq 2 1 (by omega)).1
  have h2 : Multipliable (fun k : ℕ => f (2 * k + 1)) :=
    (mg_ne0 (c := s) hq 2 2 (by omega)).1
  have h3 : Multipliable f := by
    simpa only [f, one_mul] using (mg_ne0 (c := s) hq 1 1 (by omega)).1
  have hfeq : ∀ N : ℕ, (∏ k ∈ Finset.range N, f (2 * k)) * (∏ k ∈ Finset.range N, f (2 * k + 1)) =
        ∏ k ∈ Finset.range (2 * N), f k := by
    intro N
    induction N with
    | zero => simp only [Finset.range_zero, Finset.prod_empty, mul_one, Nat.mul_zero]
    | succ M ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ,
        show 2 * (M + 1) = 2 * M + 1 + 1 by omega,
        Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
      ring
  have ht1 : Tendsto
      (fun N : ℕ => (∏ k ∈ Finset.range N, f (2 * k)) * (∏ k ∈ Finset.range N, f (2 * k + 1)))
      atTop (𝓝 ((∏' k : ℕ, f (2 * k)) * (∏' k : ℕ, f (2 * k + 1)))) :=
    h1.hasProd.tendsto_prod_nat.mul h2.hasProd.tendsto_prod_nat
  have hdouble : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b, fun N hN => by omega⟩
  have ht2 : Tendsto (fun N : ℕ => ∏ k ∈ Finset.range (2 * N), f k) atTop (𝓝 (∏' k : ℕ, f k)) :=
    h3.hasProd.tendsto_prod_nat.comp hdouble
  simp_rw [hfeq] at ht1
  exact tendsto_nhds_unique ht1 ht2
private lemma eul_od {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' k : ℕ, (1 - q ^ (2 * k + 1))) * (∏' k : ℕ, (1 + q ^ (2 * k + 2))) *
      (∏' k : ℕ, (1 + q ^ (2 * k + 1))) = 1 := by
  have hm_all_add := ma_q hq 1 1 (by omega)
  have hm_all_sub := ms_q hq 1 1 (by omega)
  have hadd : (∏' k : ℕ, (1 + q ^ (2 * k + 1))) * (∏' k : ℕ, (1 + q ^ (2 * k + 2))) =
      ∏' k : ℕ, (1 + q ^ (k + 1)) := by
    simpa only [one_mul] using tp_eo (s := 1) hq
  have hsub : (∏' k : ℕ, (1 - q ^ (2 * k + 1))) * (∏' k : ℕ, (1 - q ^ (2 * k + 2))) =
      ∏' k : ℕ, (1 - q ^ (k + 1)) := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using tp_eo (s := -1) hq
  have hsq : (∏' k : ℕ, (1 - q ^ (k + 1))) * (∏' k : ℕ, (1 + q ^ (k + 1))) =
      ∏' k : ℕ, (1 - q ^ (2 * k + 2)) := by
    have hm : (∏' k : ℕ, (1 - q ^ (k + 1)) * (1 + q ^ (k + 1))) =
        (∏' k : ℕ, (1 - q ^ (k + 1))) * (∏' k : ℕ, (1 + q ^ (k + 1))) := by
      simpa only [one_mul] using (hm_all_sub.hasProd.mul hm_all_add.hasProd).tprod_eq
    rw [← hm]
    refine tprod_congr fun k => ?_
    calc (1 - q ^ (k + 1)) * (1 + q ^ (k + 1)) = 1 - q ^ (k + 1) * q ^ (k + 1) := by ring
      _ = 1 - q ^ (2 * k + 2) := by rw [← pow_add, show k + 1 + (k + 1) = 2 * k + 2 by omega]
  have heven_ne := tp_sub_ne0 hq 2 2 (by omega) (by omega)
  apply mul_right_cancel₀ heven_ne
  set A := ∏' k : ℕ, (1 - q ^ (2 * k + 1))
  set B := ∏' k : ℕ, (1 + q ^ (2 * k + 2))
  set C := ∏' k : ℕ, (1 + q ^ (2 * k + 1))
  set D := ∏' k : ℕ, (1 - q ^ (2 * k + 2))
  calc A * B * C * D = (A * D) * (C * B) := by ring
    _ = D := by rw [hsub, hadd, hsq]
    _ = 1 * D := (one_mul D).symm
private lemma t2Q_t4 {t : ℂ} (ht : ‖t‖ < 1) :
    theta2Quarter t * theta4 (t ^ 4) * (∏' k : ℕ, (1 + (t ^ 4) ^ (2 * k + 1))) ^ 2 =
      2 * t * (∏' k : ℕ, (1 - (t ^ 4) ^ (2 * k + 2))) ^ 2 := by
  have hq : ‖t ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by omega)
  rw [t2Q_pr ht, t4_pr hq]; have he := eul_od hq
  set A := ∏' k : ℕ, (1 - (t ^ 4) ^ (2 * k + 2))
  set B := ∏' k : ℕ, (1 + (t ^ 4) ^ (2 * k + 2))
  set C := ∏' k : ℕ, (1 - (t ^ 4) ^ (2 * k + 1))
  set D := ∏' k : ℕ, (1 + (t ^ 4) ^ (2 * k + 1))
  calc 2 * t * (A * B ^ 2) * (A * C ^ 2) * D ^ 2
      = 2 * t * A ^ 2 * (C * B * D) ^ 2 := by ring
    _ = 2 * t * A ^ 2 := by rw [he, one_pow, mul_one]
private lemma landen_theta3_mul_theta4 {q : ℂ} (hq : ‖q‖ < 1) :
    theta3 q * theta4 q = theta4 (q ^ 2) ^ 2 := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [t3_pr hq, t4_pr hq, t4_pr hq2]
  have hm1 : Multipliable (fun k : ℕ => 1 + q ^ (2 * k + 1)) :=
    ma_q hq 2 1 (by omega)
  have hm2 : Multipliable (fun k : ℕ => 1 - q ^ (2 * k + 1)) :=
    ms_q hq 2 1 (by omega)
  have hodd : (∏' k : ℕ, (1 + q ^ (2 * k + 1))) * (∏' k : ℕ, (1 - q ^ (2 * k + 1))) =
      ∏' k : ℕ, (1 - (q ^ 2) ^ (2 * k + 1)) := by
    rw [← (hm1.hasProd.mul hm2.hasProd).tprod_eq]
    refine tprod_congr fun k => ?_
    rw [← pow_mul, show 2 * (2 * k + 1) = (2 * k + 1) + (2 * k + 1) by omega, pow_add]
    ring
  have heven : (∏' k : ℕ, (1 - q ^ (2 * k + 2))) =
      (∏' k : ℕ, (1 - (q ^ 2) ^ (2 * k + 1))) * (∏' k : ℕ, (1 - (q ^ 2) ^ (2 * k + 2))) := by
    have heq : (∏' k : ℕ, (1 - (q ^ 2) ^ (2 * k + 1))) *
        (∏' k : ℕ, (1 - (q ^ 2) ^ (2 * k + 2))) = ∏' k : ℕ, (1 - (q ^ 2) ^ (k + 1)) := by
      simpa only [neg_one_mul, ← sub_eq_add_neg] using tp_eo (s := -1) hq2
    rw [heq]; exact tprod_congr fun k => by rw [← pow_mul, show 2 * (k + 1) = 2 * k + 2 by omega]
  rw [heven, ← hodd]
  set A := ∏' k : ℕ, (1 - (q ^ 2) ^ (2 * k + 2))
  set B := ∏' k : ℕ, (1 + q ^ (2 * k + 1))
  set C := ∏' k : ℕ, (1 - q ^ (2 * k + 1))
  ring
private lemma landen_theta2Quarter_sq {t : ℂ} (ht : ‖t‖ < 1) :
    theta2Quarter t ^ 2 = 2 * theta2Quarter (t ^ 2) * theta3 (t ^ 8) := by
  have ht2 : ‖t ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by omega)
  have hq2 : ‖t ^ 8‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by omega)
  rw [t2Q_pr ht, t2Q_pr ht2, t3_pr hq2,
    show (t ^ 2) ^ 4 = t ^ 8 by ring]
  have hsplit : ∀ s : ℂ, (∏' k : ℕ, (1 + s * (t ^ 4) ^ (2 * k + 2))) =
        (∏' k : ℕ, (1 + s * (t ^ 8) ^ (2 * k + 1))) *
          (∏' k : ℕ, (1 + s * (t ^ 8) ^ (2 * k + 2))) := fun s => by
    rw [tp_eo (s := s) hq2]
    exact tprod_congr fun k => by
      rw [← pow_mul, ← pow_mul, show 4 * (2 * k + 2) = 8 * (k + 1) by omega]
  have hs1 : (∏' k : ℕ, (1 - (t ^ 4) ^ (2 * k + 2))) =
      (∏' k : ℕ, (1 - (t ^ 8) ^ (2 * k + 1))) * (∏' k : ℕ, (1 - (t ^ 8) ^ (2 * k + 2))) := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using hsplit (-1)
  have hs2 : (∏' k : ℕ, (1 + (t ^ 4) ^ (2 * k + 2))) =
      (∏' k : ℕ, (1 + (t ^ 8) ^ (2 * k + 1))) * (∏' k : ℕ, (1 + (t ^ 8) ^ (2 * k + 2))) := by
    simpa only [one_mul] using hsplit 1
  have he := eul_od hq2; rw [hs1, hs2]
  set A := ∏' k : ℕ, (1 - (t ^ 8) ^ (2 * k + 1))
  set B := ∏' k : ℕ, (1 - (t ^ 8) ^ (2 * k + 2))
  set C := ∏' k : ℕ, (1 + (t ^ 8) ^ (2 * k + 1))
  set D := ∏' k : ℕ, (1 + (t ^ 8) ^ (2 * k + 2))
  calc (2 * t * (A * B * (C * D) ^ 2)) ^ 2
      = 2 * (2 * t ^ 2 * (B * D ^ 2)) * (B * C ^ 2) * (A * D * C) ^ 2 := by ring
    _ = 2 * (2 * t ^ 2 * (B * D ^ 2)) * (B * C ^ 2) := by rw [he, one_pow, mul_one]
private lemma landen_34 {t : ℂ} (ht : ‖t‖ < 1) :
    let q := t ^ 4
    theta3 q ^ 2 + theta4 q ^ 2 = 2 * theta3 (q ^ 2) ^ 2 ∧
      theta3 q ^ 2 - theta4 q ^ 2 = 2 * theta2Quarter (t ^ 2) ^ 2 := by
  intro q
  have hq : ‖q‖ < 1 := by
    dsimp only [q]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by omega)
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hs3 := sm_t3 hq; have hs4 := summable_theta4 hq
  have hprod_sum : Summable (fun p : ℤ × ℤ => q ^ (p.1 ^ 2) * q ^ (p.2 ^ 2)) :=
    Summable.of_norm ((hs3.norm.mul_of_nonneg hs3.norm (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)).congr fun p => (norm_mul _ _).symm)
  have hprod_alt : Summable (fun p : ℤ × ℤ =>
      ((-1 : ℂ) ^ p.1 * q ^ (p.1 ^ 2)) * ((-1 : ℂ) ^ p.2 * q ^ (p.2 ^ 2))) :=
    Summable.of_norm ((hs4.norm.mul_of_nonneg hs4.norm (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)).congr fun p => (norm_mul _ _).symm)
  have h3sq : theta3 q ^ 2 = ∑' p : ℤ × ℤ, q ^ (p.1 ^ 2) * q ^ (p.2 ^ 2) := by
    rw [theta3, sq, ← hs3.tsum_mul_tsum hs3 hprod_sum]
  have h4sq : theta4 q ^ 2 = ∑' p : ℤ × ℤ,
      ((-1 : ℂ) ^ p.1 * q ^ (p.1 ^ 2)) * ((-1 : ℂ) ^ p.2 * q ^ (p.2 ^ 2)) := by
    rw [theta4, sq, ← hs4.tsum_mul_tsum hs4 hprod_alt]
  have hadd_term : ∀ p : ℤ × ℤ, q ^ (p.1 ^ 2) * q ^ (p.2 ^ 2) +
        ((-1 : ℂ) ^ p.1 * q ^ (p.1 ^ 2)) * ((-1 : ℂ) ^ p.2 * q ^ (p.2 ^ 2)) =
      if Even (p.1 + p.2) then 2 * (q ^ (p.1 ^ 2) * q ^ (p.2 ^ 2)) else 0 := by
    intro ⟨m, n⟩
    have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ n = (-1 : ℂ) ^ (m + n) :=
      (zpow_add₀ (by norm_num) m n).symm
    have hrew : q ^ (m ^ 2) * q ^ (n ^ 2) +
        ((-1 : ℂ) ^ m * q ^ (m ^ 2)) * ((-1 : ℂ) ^ n * q ^ (n ^ 2)) =
        (1 + (-1 : ℂ) ^ (m + n)) * (q ^ (m ^ 2) * q ^ (n ^ 2)) := by
      rw [← hsign]; ring
    rw [hrew]
    by_cases he : Even (m + n)
    · simp only [he, ↓reduceIte, he.neg_one_zpow]; norm_num
    · have ho : Odd (m + n) := Int.not_even_iff_odd.mp he
      simp only [he, ↓reduceIte, ho.neg_one_zpow, add_neg_cancel, zero_mul]
  have hsub_term : ∀ p : ℤ × ℤ, q ^ (p.1 ^ 2) * q ^ (p.2 ^ 2) -
        ((-1 : ℂ) ^ p.1 * q ^ (p.1 ^ 2)) * ((-1 : ℂ) ^ p.2 * q ^ (p.2 ^ 2)) =
      if ¬Even (p.1 + p.2) then 2 * (q ^ (p.1 ^ 2) * q ^ (p.2 ^ 2)) else 0 := by
    intro ⟨m, n⟩
    have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ n = (-1 : ℂ) ^ (m + n) :=
      (zpow_add₀ (by norm_num) m n).symm
    have hrew : q ^ (m ^ 2) * q ^ (n ^ 2) -
        ((-1 : ℂ) ^ m * q ^ (m ^ 2)) * ((-1 : ℂ) ^ n * q ^ (n ^ 2)) =
        (1 - (-1 : ℂ) ^ (m + n)) * (q ^ (m ^ 2) * q ^ (n ^ 2)) := by
      rw [← hsign]; ring
    rw [hrew]
    by_cases he : Even (m + n)
    · simp only [he, not_true_eq_false, ↓reduceIte, he.neg_one_zpow, sub_self, zero_mul]
    · have ho : Odd (m + n) := Int.not_even_iff_odd.mp he
      simp only [he, not_false_eq_true, ↓reduceIte, ho.neg_one_zpow, sub_neg_eq_add]; norm_num
  constructor
  · rw [h3sq, h4sq, ← hprod_sum.tsum_add hprod_alt]
    simp_rw [hadd_term]
    let eEven : ℤ × ℤ ≃ {p : ℤ × ℤ // Even (p.1 + p.2)} :=
      { toFun := fun ⟨u, v⟩ => ⟨⟨u + v, u - v⟩, ⟨u, by ring⟩⟩
        invFun := fun ⟨⟨m, n⟩, _⟩ => ⟨(m + n) / 2, (m - n) / 2⟩
        left_inv := fun ⟨u, v⟩ => by
          ext <;> dsimp only <;> omega
        right_inv := fun ⟨⟨m, n⟩, ⟨k, hk⟩⟩ => by
          apply Subtype.ext; ext <;> dsimp only <;> omega }
    have hind : (∑' p : ℤ × ℤ, if Even (p.1 + p.2) then
          2 * (q ^ (p.1 ^ 2) * q ^ (p.2 ^ 2)) else 0) =
        ∑' x : {p : ℤ × ℤ // Even (p.1 + p.2)}, 2 * (q ^ (x.1.1 ^ 2) * q ^ (x.1.2 ^ 2)) := by
      refine Eq.trans ?_ (tsum_subtype {p : ℤ × ℤ | Even (p.1 + p.2)}
        fun p : ℤ × ℤ => 2 * (q ^ (p.1 ^ 2) * q ^ (p.2 ^ 2))).symm
      exact tsum_congr fun p => by simp only [Set.indicator, Set.mem_ofPred_eq]
    rw [hind]
    change (∑' x : {p : ℤ × ℤ // Even (p.1 + p.2)}, 2 * (q ^ (x.1.1 ^ 2) * q ^ (x.1.2 ^ 2))) = _
    rw [← Equiv.tsum_eq eEven]
    have hterm_e : ∀ uv : ℤ × ℤ, 2 * (q ^ ((eEven uv).1.1 ^ 2) * q ^ ((eEven uv).1.2 ^ 2)) =
        2 * ((q ^ 2) ^ (uv.1 ^ 2) * (q ^ 2) ^ (uv.2 ^ 2)) := by
      intro ⟨u, v⟩
      simp only [eEven, Equiv.coe_fn_mk, zsq_pw, ← pow_add, ← pow_mul]; congr 2
      have h1 : (((u + v).natAbs ^ 2 + (u - v).natAbs ^ 2 : ℕ) : ℤ) =
          ((2 * u.natAbs ^ 2 + 2 * v.natAbs ^ 2 : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_sq]; ring
      exact Nat.cast_injective h1
    simp_rw [hterm_e]
    have hs3q2 := sm_t3 hq2
    have hprod_q2 : Summable (fun p : ℤ × ℤ => (q ^ 2) ^ (p.1 ^ 2) * (q ^ 2) ^ (p.2 ^ 2)) :=
      Summable.of_norm ((hs3q2.norm.mul_of_nonneg hs3q2.norm (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).congr fun p => (norm_mul _ _).symm)
    rw [tsum_mul_left, ← hs3q2.tsum_mul_tsum hs3q2 hprod_q2, ← sq, ← theta3]
  · rw [h3sq, h4sq, ← hprod_sum.tsum_sub hprod_alt]
    simp_rw [hsub_term]
    let eOdd : ℤ × ℤ ≃ {p : ℤ × ℤ // ¬Even (p.1 + p.2)} :=
      { toFun := fun ⟨u, v⟩ => ⟨⟨u + v + 1, u - v⟩, fun ⟨k, hk⟩ => by omega⟩
        invFun := fun ⟨⟨m, n⟩, _⟩ => ⟨(m + n - 1) / 2, (m - n - 1) / 2⟩
        left_inv := fun ⟨u, v⟩ => by ext <;> dsimp only <;> omega
        right_inv := fun ⟨⟨m, n⟩, h⟩ => by
          obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp h
          apply Subtype.ext; ext <;> dsimp only <;> omega }
    have hind : (∑' p : ℤ × ℤ, if ¬Even (p.1 + p.2) then
          2 * (q ^ (p.1 ^ 2) * q ^ (p.2 ^ 2)) else 0) =
        ∑' x : {p : ℤ × ℤ // ¬Even (p.1 + p.2)}, 2 * (q ^ (x.1.1 ^ 2) * q ^ (x.1.2 ^ 2)) := by
      refine Eq.trans ?_ (tsum_subtype {p : ℤ × ℤ | ¬Even (p.1 + p.2)}
        fun p : ℤ × ℤ => 2 * (q ^ (p.1 ^ 2) * q ^ (p.2 ^ 2))).symm
      exact tsum_congr fun p => by simp only [Set.indicator, Set.mem_ofPred_eq]
    rw [hind]
    change (∑' x : {p : ℤ × ℤ // ¬Even (p.1 + p.2)}, 2 * (q ^ (x.1.1 ^ 2) * q ^ (x.1.2 ^ 2))) = _
    rw [← Equiv.tsum_eq eOdd]
    let pronicZ : ℤ → ℕ := fun u =>
      if 0 ≤ u then u.natAbs * (u.natAbs + 1) else (u.natAbs - 1) * u.natAbs
    have hpronicZ_eq : ∀ u : ℤ, ((pronicZ u : ℕ) : ℤ) = u * (u + 1) := by
      intro u; dsimp only [pronicZ]
      split_ifs with hu
      · have hnat : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg hu
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hnat]
      · have h1 : 1 ≤ u.natAbs := by omega
        have hnat : (u.natAbs : ℤ) = -u := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [Nat.cast_mul, Int.ofNat_sub h1, Nat.cast_one, hnat]; ring
    have hterm_o : ∀ uv : ℤ × ℤ, 2 * (q ^ ((eOdd uv).1.1 ^ 2) * q ^ ((eOdd uv).1.2 ^ 2)) =
        2 * (t ^ 4 * ((q ^ 2) ^ pronicZ uv.1 * (q ^ 2) ^ pronicZ uv.2)) := by
      intro ⟨u, v⟩; simp only [eOdd, Equiv.coe_fn_mk, zsq_pw]; dsimp only [q]
      simp only [← pow_mul, ← pow_add]; congr 2
      have h1 : ((4 * (u + v + 1).natAbs ^ 2 + 4 * (u - v).natAbs ^ 2 : ℕ) : ℤ) =
          ((4 + (8 * pronicZ u + 8 * pronicZ v) : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_sq,
          hpronicZ_eq]; ring
      exact Nat.cast_injective h1
    simp_rw [hterm_o]
    have hspr : Summable (fun u : ℤ => (q ^ 2) ^ pronicZ u) := by
      rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨(sm_qp hq2).congr fun n => by
          dsimp only [pronicZ]; simp only [Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast],
        (summable_nat_add_iff (f := fun n : ℕ => (q ^ 2) ^ pronicZ (-(n : ℤ))) 1).mp
          ((sm_qp hq2).congr fun k => by
            dsimp only [pronicZ]
            rw [if_neg (by omega : ¬(0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ)),
              show (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 by omega, Nat.add_sub_cancel])⟩
    have htsum_pr : ∑' u : ℤ, (q ^ 2) ^ pronicZ u = 2 * ∑' n : ℕ, (q ^ 2) ^ (n * (n + 1)) := by
      rw [ts_sp hspr]
      have h1 : ∑' n : ℕ, (q ^ 2) ^ pronicZ (n : ℤ) = ∑' n : ℕ, (q ^ 2) ^ (n * (n + 1)) :=
        tsum_congr fun n => by
          simp only [pronicZ, Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast]
      have h2 : ∑' n : ℕ, (q ^ 2) ^ pronicZ (-(n : ℤ) - 1) = ∑' n : ℕ, (q ^ 2) ^ (n * (n + 1)) :=
        tsum_congr fun n => by
          have hlt : ¬(0 : ℤ) ≤ -(n : ℤ) - 1 := by omega
          have habs : (-(n : ℤ) - 1).natAbs = n + 1 := by omega
          simp only [pronicZ, hlt, ↓reduceIte, habs, Nat.add_sub_cancel]
      rw [show (fun n : ℕ => (q ^ 2) ^ pronicZ (-(n + 1 : ℕ))) =
        (fun n : ℕ => (q ^ 2) ^ pronicZ (-(n : ℤ) - 1)) by ext n; congr 2; push_cast; ring,
        h1, h2, two_mul]
    have hprod_pr : Summable (fun uv : ℤ × ℤ => (q ^ 2) ^ pronicZ uv.1 * (q ^ 2) ^ pronicZ uv.2) :=
      Summable.of_norm ((hspr.norm.mul_of_nonneg hspr.norm (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).congr fun p => (norm_mul _ _).symm)
    rw [tsum_mul_left, tsum_mul_left, ← hspr.tsum_mul_tsum hspr hprod_pr, htsum_pr, theta2Quarter]
    have hcongr : ∑' n : ℕ, (t ^ 2) ^ (4 * (n * (n + 1))) = ∑' n : ℕ, (q ^ 2) ^ (n * (n + 1)) :=
      tsum_congr fun n => by dsimp only [q]; simp only [← pow_mul]; congr 1; ring
    rw [hcongr]; ring
private lemma jq_q4 {t : ℂ} (ht : ‖t‖ < 1) :
    theta2Quarter t ^ 4 + theta4 (t ^ 4) ^ 4 = theta3 (t ^ 4) ^ 4 := by
  obtain ⟨hadd, hsub⟩ := landen_34 ht
  have h2 := landen_theta2Quarter_sq ht; rw [show (t ^ 4) ^ 2 = t ^ 8 by ring] at hadd
  have hdiff : theta3 (t ^ 4) ^ 4 - theta4 (t ^ 4) ^ 4 = theta2Quarter t ^ 4 := by
    calc theta3 (t ^ 4) ^ 4 - theta4 (t ^ 4) ^ 4
        = (theta3 (t ^ 4) ^ 2 - theta4 (t ^ 4) ^ 2) *
            (theta3 (t ^ 4) ^ 2 + theta4 (t ^ 4) ^ 2) := by ring
      _ = (2 * theta2Quarter (t ^ 2) * theta3 (t ^ 8)) ^ 2 := by rw [hsub, hadd]; ring
      _ = theta2Quarter t ^ 4 := by rw [← h2]; ring
  linear_combination -hdiff
private lemma eq4_4 (τ : ℂ) :
    exp (↑Real.pi * I * τ / 4) ^ 4 = exp (↑Real.pi * I * τ) := by
  rw [← exp_nat_mul]; congr 1; push_cast; ring

/-- Jacobi's quartic identity `ϑ_2^4 + ϑ_4^4 = ϑ_3^4` and Landen doubling relations, valid both on
the entire upper half-plane (via `theta2Tau`) and for every real nome `q ∈ [0, 1)` (via
`theta2`). -/
theorem jacobi_quartic_and_landen :
    (∀ τ : ℂ, 0 < τ.im →
      let q := Complex.exp (Real.pi * Complex.I * τ)
      theta2Tau τ ^ 4 + theta4 q ^ 4 = theta3 q ^ 4 ∧
        theta3 q ^ 2 + theta4 q ^ 2 = 2 * theta3 (q ^ 2) ^ 2 ∧
        theta3 q * theta4 q = theta4 (q ^ 2) ^ 2) ∧
    (∀ q : ℝ, q ∈ Set.Ico (0 : ℝ) 1 →
      theta2 (q : ℂ) ^ 4 + theta4 (q : ℂ) ^ 4 = theta3 (q : ℂ) ^ 4) := by
  refine ⟨fun τ hτ => ?_, fun q hq => ?_⟩
  · have ht : ‖exp (↑Real.pi * I * τ / 4)‖ < 1 := by
      simpa only [ofReal_ofNat] using
        ne_lt1 hτ (d := (4 : ℝ)) (by norm_num)
    have hq4 := eq4_4 τ
    refine ⟨?_, ?_, landen_theta3_mul_theta4 (nq_lt1 hτ)⟩
    · simpa only [theta2Tau, hq4] using jq_q4 ht
    · simpa only [hq4] using (landen_34 ht).1
  · let t : ℂ := ((q ^ ((1 : ℝ) / 4) : ℝ) : ℂ)
    have ht_norm : ‖t‖ < 1 := by
      dsimp only [t]; rw [norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq.1 _)]
      exact Real.rpow_lt_one hq.1 hq.2 (by norm_num)
    have ht4 : t ^ 4 = (q : ℂ) := by
      dsimp only [t]
      norm_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.1]; norm_num
    have h2 : theta2 (q : ℂ) = theta2Quarter t := by
      rw [theta2, theta2Quarter]
      have hcpow : (q : ℂ) ^ ((1 : ℂ) / 4) = t := by
        dsimp only [t]
        rw [show ((1 : ℂ) / 4) = (((1 : ℝ) / 4 : ℝ) : ℂ) by push_cast; ring, ofReal_cpow hq.1]
      rw [hcpow]; congr 1
      refine tsum_congr fun n => ?_
      rw [← ht4, ← pow_mul]
    rw [h2, ← ht4]; exact jq_q4 ht_norm
private lemma t3_eq_jT2 (τ : ℂ) :
    theta3 (exp (↑Real.pi * I * τ)) = jacobiTheta₂ 0 τ := by
  rw [theta3, jacobiTheta₂]
  refine tsum_congr fun n => ?_
  rw [jacobiTheta₂_term, mul_zero, zero_add, ← exp_int_mul]; congr 1; push_cast; ring
private lemma t4_eq_jT2 (τ : ℂ) :
    theta4 (exp (↑Real.pi * I * τ)) = jacobiTheta₂ (1 / 2) τ := by
  rw [theta4, jacobiTheta₂]
  refine tsum_congr fun n => ?_
  rw [jacobiTheta₂_term, show 2 * ↑Real.pi * I * (n : ℂ) * (1 / 2) = (n : ℂ) * (↑Real.pi * I) by
    ring, exp_add, exp_int_mul, exp_pi_mul_I, ← exp_int_mul]
  congr 2; push_cast; ring
private lemma t2_eq_jT2 (τ : ℂ) (hτ : 0 < τ.im) :
    theta2Tau τ = exp (↑Real.pi * I * τ / 4) * jacobiTheta₂ (τ / 2) τ := by
  rw [theta2Tau, theta2Quarter, jacobiTheta₂]
  have hterm : ∀ n : ℤ, jacobiTheta₂_term n (τ / 2) τ =
        (exp (↑Real.pi * I * τ / 4)) ^ (4 * (if 0 ≤ n then n.natAbs * (n.natAbs + 1)
          else (n.natAbs - 1) * n.natAbs)) := by
    intro n; rw [jacobiTheta₂_term, ← exp_nat_mul]; congr 1
    split_ifs with hn
    · have habsℤ : ((n.natAbs : ℕ) : ℤ) = n := Int.natAbs_of_nonneg hn
      have habs : ((n.natAbs : ℕ) : ℂ) = (n : ℂ) := by rw [← Int.cast_natCast, habsℤ]
      push_cast; rw [habs]; ring
    · have h1 : 1 ≤ n.natAbs := by omega
      have habsℤ : ((n.natAbs : ℕ) : ℤ) = -n := Int.ofNat_natAbs_of_nonpos (by omega)
      have habs : ((n.natAbs : ℕ) : ℂ) = -(n : ℂ) := by
        rw [← Int.cast_natCast, habsℤ, Int.cast_neg]
      push_cast [Nat.cast_sub h1]; rw [habs]; ring
  have hs := (hasSum_jacobiTheta₂_term (τ / 2) hτ).summable; rw [ts_sp hs]
  have hp : ∑' m : ℕ, jacobiTheta₂_term (m : ℤ) (τ / 2) τ =
      ∑' m : ℕ, exp (↑Real.pi * I * τ / 4) ^ (4 * (m * (m + 1))) :=
    tsum_congr fun m => by
      rw [hterm]; simp only [Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast]
  have hn : ∑' m : ℕ, jacobiTheta₂_term (-(m : ℤ) - 1) (τ / 2) τ =
      ∑' m : ℕ, exp (↑Real.pi * I * τ / 4) ^ (4 * (m * (m + 1))) :=
    tsum_congr fun m => by
      rw [hterm]; have hlt : ¬(0 : ℤ) ≤ -(m : ℤ) - 1 := by omega
      have habs : (-(m : ℤ) - 1).natAbs = m + 1 := by omega
      simp only [hlt, ↓reduceIte, habs, Nat.add_sub_cancel]
  rw [show (fun n : ℕ => jacobiTheta₂_term (-(n + 1 : ℕ)) (τ / 2) τ) =
    (fun m : ℕ => jacobiTheta₂_term (-(m : ℤ) - 1) (τ / 2) τ) by
      ext m; congr 1; push_cast; ring, hp, hn]
  ring
private lemma n1_im {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hne : τ ≠ 0 := fun h => by simp only [h, zero_im, lt_self_iff_false] at hτ
  rw [show (-1 : ℂ) / τ = -(τ⁻¹) by ring, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hτ (normSq_pos.mpr hne)
private lemma sI_ne0 {τ : ℂ} (hτ : 0 < τ.im) :
    (-I * τ) ^ ((1 : ℂ) / 2) ≠ 0 := by
  have hne : -I * τ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (fun h => by simp only [h, zero_im, lt_self_iff_false] at hτ)
  intro h0; have h1 : ((-I * τ) ^ ((1 : ℂ) / 2)) ^ 2 = 0 := by rw [h0, zero_pow (by omega)]
  rw [← cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by norm_num, cpow_one] at h1
  exact hne h1
private lemma theta_S {τ : ℂ} (hτ : 0 < τ.im) :
    let s := (-I * τ) ^ ((1 : ℂ) / 2)
    theta3 (exp (↑Real.pi * I * (-1 / τ))) = s * theta3 (exp (↑Real.pi * I * τ)) ∧
      theta2Tau (-1 / τ) = s * theta4 (exp (↑Real.pi * I * τ)) ∧
      theta4 (exp (↑Real.pi * I * (-1 / τ))) = s * theta2Tau τ := by
  intro s; have hτ' := n1_im hτ; have hs_ne : s ≠ 0 := sI_ne0 hτ
  have hτ_ne : τ ≠ 0 := fun h => by simp only [h, zero_im, lt_self_iff_false] at hτ
  refine ⟨?_, ?_, ?_⟩
  · rw [t3_eq_jT2 _, t3_eq_jT2 _]
    have hfe := jacobiTheta₂_functional_equation 0 τ
    simp only [zero_pow (by omega : 2 ≠ 0), mul_zero, zero_div, exp_zero, mul_one] at hfe
    rw [hfe]; dsimp only [s]; field_simp [hs_ne]
  · rw [t4_eq_jT2 _, t2_eq_jT2 _ hτ']
    have hfe := jacobiTheta₂_functional_equation (1 / 2) τ
    have hz : (1 / 2 : ℂ) / τ = -((-1 / τ) / 2) := by field_simp [hτ_ne]
    rw [hfe, hz, jacobiTheta₂_neg_left]
    have hexp : exp (-↑Real.pi * I * (1 / 2) ^ 2 / τ) =
        exp (↑Real.pi * I * (-1 / τ) / 4) := by congr 1; ring
    rw [hexp]; dsimp only [s]; field_simp [hs_ne]
  · rw [t4_eq_jT2 _, t2_eq_jT2 _ hτ]
    have hfe := jacobiTheta₂_functional_equation (τ / 2) τ
    rw [show τ / 2 / τ = (1 / 2 : ℂ) by field_simp [hτ_ne]] at hfe
    have hexp : exp (↑Real.pi * I * τ / 4) * exp (-↑Real.pi * I * (τ / 2) ^ 2 / τ) = 1 := by
      rw [← exp_add]
      have : ↑Real.pi * I * τ / 4 + -↑Real.pi * I * (τ / 2) ^ 2 / τ = 0 := by
        field_simp [hτ_ne]; ring
      rw [this, exp_zero]
    rw [hfe]
    symm; dsimp only [s]
    calc s * (exp (↑Real.pi * I * τ / 4) *
            (1 / s * exp (-↑Real.pi * I * (τ / 2) ^ 2 / τ) * jacobiTheta₂ (1 / 2) (-1 / τ)))
        = (s * (1 / s)) * (exp (↑Real.pi * I * τ / 4) * exp (-↑Real.pi * I * (τ / 2) ^ 2 / τ)) *
            jacobiTheta₂ (1 / 2) (-1 / τ) := by ring
      _ = jacobiTheta₂ (1 / 2) (-1 / τ) := by rw [mul_one_div_cancel hs_ne, hexp, one_mul, one_mul]
private lemma t3_ng (q : ℂ) : theta3 (-q) = theta4 q := by
  rw [theta3, theta4]
  refine tsum_congr fun n => ?_
  have h1 : (-q) ^ (n ^ 2) = (-1 : ℂ) ^ (n ^ 2) * q ^ (n ^ 2) := by
    simp only [zsq_pw, ← mul_pow, neg_one_mul]
  rw [h1]; congr 1
  rcases Int.even_or_odd n with he | ho
  · rw [(he.pow_of_ne_zero (by omega : 2 ≠ 0)).neg_one_zpow, he.neg_one_zpow]
  · rw [(ho.pow (n := 2)).neg_one_zpow, ho.neg_one_zpow]
private lemma theta4_neg (q : ℂ) : theta4 (-q) = theta3 q := by
  rw [← t3_ng, neg_neg]
private lemma exp_pi_I_add_odd (τ : ℂ) (k : ℤ) :
    exp (↑Real.pi * I * (τ + (2 * k + 1 : ℤ))) = -exp (↑Real.pi * I * τ) := by
  rw [mul_add, exp_add, show ↑Real.pi * I * ((2 * k + 1 : ℤ) : ℂ) =
      (k : ℂ) * (2 * ↑Real.pi * I) + ↑Real.pi * I by push_cast; ring,
    exp_add, exp_int_mul, exp_two_pi_mul_I, one_zpow, one_mul,
    exp_pi_mul_I, mul_neg_one]
private lemma exp_pi_I_add_even (τ : ℂ) (k : ℤ) :
    exp (↑Real.pi * I * (τ + (2 * k : ℤ))) = exp (↑Real.pi * I * τ) := by
  rw [mul_add, exp_add,
    show ↑Real.pi * I * ((2 * k : ℤ) : ℂ) = (k : ℂ) * (2 * ↑Real.pi * I) by push_cast; ring,
    exp_int_mul, exp_two_pi_mul_I, one_zpow, mul_one]
private lemma mlam_p {τ : ℂ} (hτ : 0 < τ.im) :
    let q := exp (↑Real.pi * I * τ)
    1 - modularLambda τ = theta4 q ^ 4 / theta3 q ^ 4 ∧ modularLambda τ ≠ 0 ∧ modularLambda τ ≠ 1 ∧
      modularLambda (-1 / τ) = 1 - modularLambda τ ∧
      modularLambda (τ + 1) = modularLambda τ / (modularLambda τ - 1) ∧
      modularLambda (τ + 2) = modularLambda τ := by
  intro q; have hq : ‖q‖ < 1 := nq_lt1 hτ
  have h3 : theta3 q ≠ 0 := t3_ne0 hq; have h4 : theta4 q ≠ 0 := t4_ne0 hq
  have h2 : theta2Tau τ ≠ 0 := t2T_ne0 hτ
  have hjq : theta2Tau τ ^ 4 + theta4 q ^ 4 = theta3 q ^ 4 := (jacobi_quartic_and_landen.1 τ hτ).1
  have h1sub : 1 - modularLambda τ = theta4 q ^ 4 / theta3 q ^ 4 := by
    rw [modularLambda, one_sub_div (pow_ne_zero 4 h3)]; congr 1; linear_combination -hjq
  have hl0 : modularLambda τ ≠ 0 := div_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 4 h3)
  have hl1 : modularLambda τ ≠ 1 := by
    intro h1; have : 1 - modularLambda τ = 0 := by rw [h1, sub_self]
    rw [h1sub] at this; exact div_ne_zero (pow_ne_zero 4 h4) (pow_ne_zero 4 h3) this
  obtain ⟨hs3, hs2, _⟩ := theta_S hτ
  have hs_ne : (-I * τ) ^ ((1 : ℂ) / 2) ≠ 0 := sI_ne0 hτ
  have hS : modularLambda (-1 / τ) = 1 - modularLambda τ := by
    rw [modularLambda, hs2, hs3, h1sub, mul_pow, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero 4 hs_ne)]
  have h2_T1 : theta2Tau (τ + 1) ^ 4 = -theta2Tau τ ^ 4 := by
    rw [theta2Tau, theta2Tau, theta2Quarter, theta2Quarter]
    have hexp1 : exp (↑Real.pi * I * (τ + 1) / 4) =
        exp (↑Real.pi * I / 4) * exp (↑Real.pi * I * τ / 4) := by
      rw [← exp_add]; congr 1; ring
    have he4 : exp (↑Real.pi * I / 4) ^ 4 = -1 := by
      rw [← exp_nat_mul, show ((4 : ℕ) : ℂ) * (↑Real.pi * I / 4) = ↑Real.pi * I by
        push_cast; ring, exp_pi_mul_I]
    have hser : ∑' n : ℕ, exp (↑Real.pi * I * (τ + 1) / 4) ^ (4 * (n * (n + 1))) =
        ∑' n : ℕ, exp (↑Real.pi * I * τ / 4) ^ (4 * (n * (n + 1))) := by
      refine tsum_congr fun n => ?_
      rw [hexp1, mul_pow, pow_mul, he4]; have hev : Even (n * (n + 1)) := Nat.even_mul_succ_self n
      rw [hev.neg_one_pow, one_mul]
    rw [hser, hexp1]
    calc (2 * (exp (↑Real.pi * I / 4) * exp (↑Real.pi * I * τ / 4)) *
            ∑' n : ℕ, exp (↑Real.pi * I * τ / 4) ^ (4 * (n * (n + 1)))) ^ 4
        = exp (↑Real.pi * I / 4) ^ 4 * (2 * exp (↑Real.pi * I * τ / 4) *
              ∑' n : ℕ, exp (↑Real.pi * I * τ / 4) ^ (4 * (n * (n + 1)))) ^ 4 := by ring
      _ = _ := by rw [he4]; ring
  have h3_T1 : theta3 (exp (↑Real.pi * I * (τ + 1))) = theta4 q := by
    have := exp_pi_I_add_odd τ 0
    simp only [mul_zero, zero_add, Int.cast_one] at this; rw [this, t3_ng]
  have hT1 : modularLambda (τ + 1) = modularLambda τ / (modularLambda τ - 1) := by
    rw [modularLambda, h2_T1, h3_T1]
    have hm1 : modularLambda τ - 1 = -(theta4 q ^ 4 / theta3 q ^ 4) := by linear_combination -h1sub
    rw [hm1, modularLambda, show exp (↑Real.pi * I * τ) = q from rfl]
    have h34 : theta3 q ^ 4 ≠ 0 := pow_ne_zero 4 h3
    have h44 : theta4 q ^ 4 ≠ 0 := pow_ne_zero 4 h4; field_simp [h34, h44]
  have hT2 : modularLambda (τ + 2) = modularLambda τ := by
    have hτ1 : 0 < (τ + 1).im := by simp only [add_im, one_im, add_zero]; exact hτ
    have h2_2 : theta2Tau (τ + 2) ^ 4 = theta2Tau τ ^ 4 := by
      have : theta2Tau (τ + 2) ^ 4 = -theta2Tau (τ + 1) ^ 4 := by
        rw [show τ + 2 = (τ + 1) + 1 by ring]
        rw [theta2Tau, theta2Tau, theta2Quarter, theta2Quarter]
        have hexp1 : exp (↑Real.pi * I * (τ + 1 + 1) / 4) =
            exp (↑Real.pi * I / 4) * exp (↑Real.pi * I * (τ + 1) / 4) := by
          rw [← exp_add]; congr 1; ring
        have he4 : exp (↑Real.pi * I / 4) ^ 4 = -1 := by
          rw [← exp_nat_mul, show ((4 : ℕ) : ℂ) * (↑Real.pi * I / 4) = ↑Real.pi * I by
            push_cast; ring, exp_pi_mul_I]
        have hser : ∑' n : ℕ, exp (↑Real.pi * I * (τ + 1 + 1) / 4) ^ (4 * (n * (n + 1))) =
            ∑' n : ℕ, exp (↑Real.pi * I * (τ + 1) / 4) ^ (4 * (n * (n + 1))) :=
          tsum_congr fun n => by
            rw [hexp1, mul_pow, pow_mul, he4, (Nat.even_mul_succ_self n).neg_one_pow, one_mul]
        rw [hser, hexp1]
        calc (2 * (exp (↑Real.pi * I / 4) *
                exp (↑Real.pi * I * (τ + 1) / 4)) *
                ∑' n : ℕ, exp (↑Real.pi * I * (τ + 1) / 4) ^ (4 * (n * (n + 1)))) ^ 4
            = exp (↑Real.pi * I / 4) ^ 4 * (2 * exp (↑Real.pi * I * (τ + 1) / 4) * ∑' n : ℕ,
                    exp (↑Real.pi * I * (τ + 1) / 4) ^ (4 * (n * (n + 1)))) ^ 4 := by ring
          _ = _ := by rw [he4]; ring
      let _ := hτ1; rw [this, h2_T1, neg_neg]
    have h3_2 : exp (↑Real.pi * I * (τ + 2)) = q := by
      simpa only [Int.cast_one, mul_one, Int.cast_ofNat] using exp_pi_I_add_even τ 1
    rw [modularLambda, h2_2, h3_2, modularLambda]
  exact ⟨h1sub, hl0, hl1, hS, hT1, hT2⟩
private noncomputable def t3R (r : ℝ) : ℝ :=
  ∑' n : ℤ, r ^ (n.natAbs ^ 2)
private noncomputable def t2R (y : ℝ) : ℝ :=
  2 * Real.exp (-Real.pi * y / 4) * ∑' n : ℕ, Real.exp (-Real.pi * y) ^ (n * (n + 1))
private lemma exp_pi_I_mul_I_y (y : ℝ) :
    exp (↑Real.pi * I * ((y : ℂ) * I)) = ((Real.exp (-Real.pi * y) : ℝ) : ℂ) := by
  rw [ofReal_exp]; congr 1
  calc ↑Real.pi * I * ((y : ℂ) * I) = ↑Real.pi * (y : ℂ) * I ^ 2 := by ring
    _ = ↑(-Real.pi * y) := by rw [I_sq]; push_cast; ring
private lemma theta_im {y : ℝ} (hy : 0 < y) :
    let r : ℝ := Real.exp (-Real.pi * y); let τ : ℂ := (y : ℂ) * I
    r ∈ Set.Ioo (0 : ℝ) 1 ∧ theta3 (exp (↑Real.pi * I * τ)) = (t3R r : ℂ) ∧
      theta2Tau τ = (t2R y : ℂ) ∧
      0 < t2R y ∧
      1 < t3R r ∧
      t3R (r ^ 5) < t3R r ∧
      (∃ v4 : ℝ, 0 < v4 ∧ v4 < t3R r ∧ theta4 (exp (↑Real.pi * I * τ)) = (v4 : ℂ)) ∧
      (∃ v4_5 : ℝ, 0 < v4_5 ∧ theta4 (exp (↑Real.pi * I * (5 * τ))) = (v4_5 : ℂ)) := by
  intro r τ; have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [mul_pos Real.pi_pos hy])
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, hr1⟩
  have hqeq : exp (↑Real.pi * I * τ) = (r : ℂ) := exp_pi_I_mul_I_y y
  have hsumm_r : ∀ s : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 →
      Summable (fun n : ℤ => s ^ (n.natAbs ^ 2)) := fun s hs => by
    simpa only [one_pow, one_mul] using sum_jtp_bd hs.1.le hs.2 zero_le_one
  have h3_cast : ∀ s : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 → theta3 (s : ℂ) = (t3R s : ℂ) := by
    intro s hs; rw [theta3, t3R, ofReal_tsum]
    exact tsum_congr fun n => by rw [zsq_pw, ofReal_pow]
  have h2_cast : theta2Tau τ = (t2R y : ℂ) := by
    rw [theta2Tau, theta2Quarter, t2R]
    have hq4 : exp (↑Real.pi * I * τ / 4) = ((Real.exp (-Real.pi * y / 4) : ℝ) : ℂ) := by
      rw [ofReal_exp]; congr 1; dsimp only [τ]
      calc ↑Real.pi * I * ((y : ℂ) * I) / 4 = ↑Real.pi * (y : ℂ) * I ^ 2 / 4 := by ring
        _ = ↑(-Real.pi * y / 4) := by rw [I_sq]; push_cast; ring
    have he4 : Real.exp (-Real.pi * y / 4) ^ 4 = r := by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hq4, ofReal_mul, ofReal_mul, ofReal_ofNat, ofReal_tsum]; congr 1
    refine tsum_congr fun n => ?_
    rw [← ofReal_pow, pow_mul, he4]
  have h2_pos : 0 < t2R y := by
    rw [t2R]
    have hsp : Summable (fun n : ℕ => r ^ (n * (n + 1))) :=
      Summable.of_nonneg_of_le (fun _ => pow_nonneg hr0.le _)
        (fun n => by
          rcases n with _ | k
          · simp only [Nat.zero_mul, pow_zero, le_refl]
          · exact pow_le_pow_of_le_one hr0.le hr1.le
              (le_mul_of_one_le_right (Nat.zero_le _) (Nat.succ_pos _)))
        (summable_geometric_of_lt_one hr0.le hr1)
    have hge : 1 ≤ ∑' n : ℕ, r ^ (n * (n + 1)) := by
      have := hsp.sum_le_tsum ({0} : Finset ℕ) fun _ _ => pow_nonneg hr0.le _
      simpa only [Finset.sum_singleton, Nat.zero_mul, pow_zero] using this
    exact mul_pos (mul_pos two_pos (Real.exp_pos _)) (lt_of_lt_of_le one_pos hge)
  have h3_gt1 : 1 < t3R r := by
    rw [t3R]
    have := (hsumm_r r hr_mem).sum_le_tsum ({0, 1} : Finset ℤ) fun _ _ => pow_nonneg hr0.le _
    rw [Finset.sum_pair (by omega : (0 : ℤ) ≠ 1)] at this
    simp only [Int.natAbs_zero, Int.natAbs_one, zero_pow (by omega : 2 ≠ 0), pow_zero, one_pow,
      pow_one] at this
    linarith
  have hr5_mem : r ^ 5 ∈ Set.Ioo (0 : ℝ) 1 := ⟨pow_pos hr0 5, pow_lt_one₀ hr0.le hr1 (by omega)⟩
  have h3_mono : t3R (r ^ 5) < t3R r := by
    have hs5 := hsumm_r (r ^ 5) hr5_mem; have hsr := hsumm_r r hr_mem
    have hdiff : t3R r - t3R (r ^ 5) =
        ∑' n : ℤ, (r ^ (n.natAbs ^ 2) - (r ^ 5) ^ (n.natAbs ^ 2)) :=
      (hsr.tsum_sub hs5).symm
    have hterm_nn : ∀ n : ℤ, 0 ≤ r ^ (n.natAbs ^ 2) - (r ^ 5) ^ (n.natAbs ^ 2) := by
      intro n; rw [← pow_mul, sub_nonneg]; exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    have hge := (hsr.sub hs5).sum_le_tsum ({1} : Finset ℤ) fun n _ => hterm_nn n
    simp only [Finset.sum_singleton, Int.natAbs_one, one_pow, pow_one] at hge
    have hlt : r ^ 5 < r := by
      calc r ^ 5 = r * r ^ 4 := by ring
        _ < r * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ hr0.le hr1 (by omega)) hr0
        _ = r := mul_one r
    linarith [hdiff]
  have h4_pos : ∀ w : ℝ, 0 < w →
      ∃ v : ℝ, 0 < v ∧ theta4 (exp (↑Real.pi * I * ((w : ℂ) * I))) = (v : ℂ) := by
    intro w hw; have hw_im : 0 < ((w : ℂ) * I).im := by simp only [mul_I_im, ofReal_re]; exact hw
    obtain ⟨_, hs2, _⟩ := theta_S hw_im
    have hneg_inv : (-1 : ℂ) / ((w : ℂ) * I) = ((1 / w : ℝ) : ℂ) * I := by
      have hw0 : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'; have hI0 : (I : ℂ) ≠ 0 := I_ne_zero
      push_cast; field_simp [hw0, hI0]; exact I_sq.symm
    have hsqrt : (-I * ((w : ℂ) * I)) ^ ((1 : ℂ) / 2) = ((Real.sqrt w : ℝ) : ℂ) := by
      have h1 : -I * ((w : ℂ) * I) = (w : ℂ) := by
        calc -I * ((w : ℂ) * I) = -(w : ℂ) * I ^ 2 := by ring
          _ = (w : ℂ) := by rw [I_sq]; ring
      rw [h1, Real.sqrt_eq_rpow, show ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
        ofReal_cpow hw.le]
    have h2_inv : theta2Tau (((1 / w : ℝ) : ℂ) * I) = (t2R (1 / w) : ℂ) := by
      rw [theta2Tau, theta2Quarter, t2R]
      have hq4 : exp (↑Real.pi * I * (((1 / w : ℝ) : ℂ) * I) / 4) =
          ((Real.exp (-Real.pi * (1 / w) / 4) : ℝ) : ℂ) := by
        rw [ofReal_exp]; congr 1
        calc ↑Real.pi * I * (((1 / w : ℝ) : ℂ) * I) / 4 =
            ↑Real.pi * ((1 / w : ℝ) : ℂ) * I ^ 2 / 4 := by ring
          _ = ↑(-Real.pi * (1 / w) / 4) := by rw [I_sq]; push_cast; ring
      have he4 : Real.exp (-Real.pi * (1 / w) / 4) ^ 4 = Real.exp (-Real.pi * (1 / w)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hq4, ofReal_mul, ofReal_mul, ofReal_ofNat, ofReal_tsum]; congr 1
      refine tsum_congr fun n => ?_
      rw [← ofReal_pow, pow_mul, he4]
    have h2_inv_pos : 0 < t2R (1 / w) := by
      rw [t2R]; let rw' := Real.exp (-Real.pi * (1 / w))
      have hrw0 : 0 < rw' := Real.exp_pos _
      have hrw1 : rw' < 1 := Real.exp_lt_one_iff.mpr (by
        linarith [mul_pos Real.pi_pos (one_div_pos.mpr hw)])
      have hsp : Summable (fun n : ℕ => rw' ^ (n * (n + 1))) :=
        Summable.of_nonneg_of_le (fun _ => pow_nonneg hrw0.le _)
          (fun n => by
            rcases n with _ | k
            · simp only [Nat.zero_mul, pow_zero, le_refl]
            · exact pow_le_pow_of_le_one hrw0.le hrw1.le
                (le_mul_of_one_le_right (Nat.zero_le _) (Nat.succ_pos _)))
          (summable_geometric_of_lt_one hrw0.le hrw1)
      have hge := hsp.sum_le_tsum ({0} : Finset ℕ) fun _ _ => pow_nonneg hrw0.le _
      simp only [Finset.sum_singleton, Nat.zero_mul, pow_zero] at hge
      exact mul_pos (mul_pos two_pos (Real.exp_pos _)) (lt_of_lt_of_le one_pos hge)
    rw [hneg_inv, h2_inv, hsqrt] at hs2
    have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
    refine ⟨t2R (1 / w) / Real.sqrt w, div_pos h2_inv_pos hsw, ?_⟩
    have hsw_c : ((Real.sqrt w : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsw.ne'
    push_cast; exact eq_div_of_mul_eq hsw_c (by rw [mul_comm]; exact hs2.symm)
  obtain ⟨v4, hv4_pos, hv4_eq⟩ := h4_pos y hy
  obtain ⟨v4_5, hv4_5_pos, hv4_5_eq⟩ := h4_pos (5 * y) (by positivity)
  have hτ_im : 0 < τ.im := by dsimp only [τ]; simp only [mul_I_im, ofReal_re]; exact hy
  have hjq := (jacobi_quartic_and_landen.1 τ hτ_im).1
  rw [h2_cast, hv4_eq, hqeq, h3_cast r hr_mem] at hjq
  have hjq_r : t2R y ^ 4 + v4 ^ 4 = t3R r ^ 4 := by exact_mod_cast hjq
  have hv4_lt : v4 < t3R r := by
    have h24 : 0 < t2R y ^ 4 := pow_pos h2_pos 4
    have hlt4 : v4 ^ 4 < t3R r ^ 4 := by linarith
    by_contra hge
    push Not at hge
    have : t3R r ^ 4 ≤ v4 ^ 4 := pow_le_pow_left₀ (by linarith) hge 4
    linarith
  refine ⟨hr_mem, by rw [hqeq, h3_cast r hr_mem], h2_cast, h2_pos, h3_gt1, h3_mono,
    ⟨v4, hv4_pos, hv4_lt, hv4_eq⟩, ⟨v4_5, hv4_5_pos, ?_⟩⟩
  rw [show (5 : ℂ) * τ = ((5 * y : ℝ) : ℂ) * I by dsimp only [τ]; push_cast; ring]
  exact hv4_5_eq

end

/-- The level-5 theta multiplier parameter `A_3(τ) = 25 (m - 1) / (m (5 - m))` attached to
`m(τ) = ϑ_3(q)^2 / ϑ_3(q^5)^2` (`q = e^(π i τ)`), governing the Fiedler resolvent of Formula I
and, via the half-period shift `τ ↦ τ + 5`, Formula II. -/
noncomputable def level5Hauptmodul (τ : ℂ) : ℂ :=
  let q := Complex.exp (Real.pi * Complex.I * τ); let m := theta3 q ^ 2 / theta3 (q ^ 5) ^ 2
  25 * (m - 1) / (m * (5 - m))

/-- The dual level-5 theta multiplier parameter `A_2(τ') = 25 (m_2 - 1) / (m_2 (5 - m_2))`
attached to `m_2(τ') = θ_2(τ')^2 / θ_2(5 τ')^2`, governing the single-modulus five-root `θ_2`
formula at `τ' = -1 / τ`. -/
noncomputable def level5HauptmodulTheta2 (τ' : ℂ) : ℂ :=
  let m2 := theta2Tau τ' ^ 2 / theta2Tau (5 * τ') ^ 2; 25 * (m2 - 1) / (m2 * (5 - m2))

section

open Complex Filter Topology
private noncomputable def rU3 (p : ℂ) : ℂ :=
  2 * p * ∑' k : ℤ, (p ^ 5) ^ (5 * k ^ 2 + 2 * k)
private noncomputable def rV3 (p : ℂ) : ℂ :=
  2 * p ^ 4 * ∑' k : ℤ, (p ^ 5) ^ (5 * k ^ 2 + 4 * k)
private noncomputable def rU2 (t : ℂ) : ℂ :=
  2 * t * ∑' k : ℤ, (t ^ 20) ^ (5 * k ^ 2 + k)
private noncomputable def rV2 (t : ℂ) : ℂ :=
  2 * t ^ 9 * ∑' k : ℤ, (t ^ 20) ^ (5 * k ^ 2 + 3 * k)
private lemma q5_nn {c : ℤ} (hc : |c| ≤ 4) (k : ℤ) : 0 ≤ 5 * k ^ 2 + c * k := by
  rw [abs_le] at hc
  rcases le_or_gt 0 k with hk | hk
  · rcases eq_or_lt_of_le hk with rfl | hpos
    · omega
    · have : 1 ≤ k := by omega
      nlinarith
  · have : k ≤ -1 := by omega
    nlinarith
private lemma quintic_quad_ge_abs {c : ℤ} (hc : |c| ≤ 4) (k : ℤ) :
    k.natAbs ≤ (5 * k ^ 2 + c * k).toNat := by
  rw [abs_le] at hc
  have hZ : (k.natAbs : ℤ) ≤ 5 * k ^ 2 + c * k := by
    rw [Int.natCast_natAbs]
    rcases le_or_gt 0 k with hk | hk
    · rw [abs_of_nonneg hk]
      rcases eq_or_lt_of_le hk with rfl | hpos
      · omega
      · have : 1 ≤ k := by omega
        nlinarith
    · rw [abs_of_neg hk]
      have : k ≤ -1 := by omega
      nlinarith
  omega
private lemma q5_zpow {c : ℤ} (hc : |c| ≤ 4) (q : ℂ) (k : ℤ) :
    q ^ (5 * k ^ 2 + c * k) = q ^ (5 * k ^ 2 + c * k).toNat := by
  rw [← zpow_natCast, Int.toNat_of_nonneg (q5_nn hc k)]
private lemma sum_q5 {q : ℂ} (hq : ‖q‖ < 1) {c : ℤ} (hc : |c| ≤ 4) :
    Summable (fun k : ℤ => q ^ (5 * k ^ 2 + c * k)) := by
  have hgeo : Summable (fun k : ℤ => ‖q‖ ^ k.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa only [Int.natAbs_natCast] using summable_geometric_of_lt_one (norm_nonneg q) hq,
      by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
        summable_geometric_of_lt_one (norm_nonneg q) hq⟩
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeo)
  rw [q5_zpow hc, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (quintic_quad_ge_abs hc k)
private lemma norm_z5 : ‖zeta5‖ = 1 := by
  rw [zeta5, show 2 * ↑Real.pi * I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]
private lemma t3_diss5 {p : ℂ} (hp : ‖p‖ < 1) (n : Fin 5) :
    theta3 (zeta5 ^ (n : ℕ) * p) = theta3 ((p ^ 5) ^ 5) + rU3 p * zeta5 ^ (n : ℕ) +
        rV3 p * zeta5 ^ (4 * (n : ℕ)) := by
  let z := zeta5 ^ (n : ℕ) * p
  have hz_norm : ‖z‖ < 1 := by
    dsimp only [z]; rw [norm_mul, norm_pow, norm_z5, one_pow, one_mul]; exact hp
  let e : Fin 5 × ℤ ≃ ℤ :=
    { toFun := fun ⟨r, k⟩ => 5 * k + (r : ℕ)
      invFun := fun m => ⟨⟨(m % 5).toNat, by omega⟩, m / 5⟩
      left_inv := fun ⟨⟨r, hr⟩, k⟩ => by ext <;> dsimp only <;> omega
      right_inv := fun m => by dsimp only; omega }
  have hs := sm_t3 hz_norm
  have hse : Summable (fun rk : Fin 5 × ℤ => z ^ ((e rk) ^ 2)) := hs.comp_injective e.injective
  have hsp_e : (∑' rk : Fin 5 × ℤ, z ^ ((e rk) ^ 2)) =
      ∑ r : Fin 5, ∑' k : ℤ, z ^ ((e (r, k)) ^ 2) :=
    (hse.tsum_prod' fun r => hse.comp_injective fun _ _ h => (Prod.mk.inj h).2).trans
      (tsum_fintype _)
  rw [show theta3 z = ∑' rk : Fin 5 × ℤ, z ^ ((e rk) ^ 2) by rw [theta3, ← Equiv.tsum_eq e],
    hsp_e, Fin.sum_univ_five]
  have hpow : ∀ m : ℤ, z ^ (m ^ 2) = (zeta5 ^ (n : ℕ)) ^ (m.natAbs ^ 2) * p ^ (m.natAbs ^ 2) := by
    intro m; rw [zsq_pw]; dsimp only [z]; rw [mul_pow]
  have hz5k : ∀ a b : ℕ, (zeta5 ^ (n : ℕ)) ^ (5 * a + b) = zeta5 ^ (b * (n : ℕ)) := by
    intro a b
    rw [pow_add, ← pow_mul, show (n : ℕ) * (5 * a) = 5 * ((n : ℕ) * a) by ring, pow_mul,
      z5_pow5, one_pow, one_mul, ← pow_mul, mul_comm]
  have hc2 : |(2 : ℤ)| ≤ 4 := by norm_num
  have hc4 : |(4 : ℤ)| ≤ 4 := by norm_num
  let sh : ℤ ≃ ℤ :=
    { toFun := fun k => -k - 1
      invFun := fun k => -k - 1
      left_inv := fun _ => by ring
      right_inv := fun _ => by ring }
  have hr0 : ∑' k : ℤ, z ^ ((e (0, k)) ^ 2) = theta3 ((p ^ 5) ^ 5) := by
    rw [theta3]
    refine tsum_congr fun k => ?_
    rw [hpow, zsq_pw]
    have hexp : (e (0, k)).natAbs ^ 2 = 5 * (5 * k.natAbs ^ 2) + 0 := by
      apply Nat.cast_injective (R := ℤ)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero,
        Int.natAbs_sq,
        e, Equiv.coe_fn_mk, Fin.val_zero]; ring
    rw [hexp, hz5k, Nat.zero_mul, pow_zero, one_mul, Nat.add_zero, ← pow_mul, ← pow_mul]
  have hr1 : ∑' k : ℤ, z ^ ((e (1, k)) ^ 2) =
      p * (∑' k : ℤ, (p ^ 5) ^ (5 * k ^ 2 + 2 * k)) * zeta5 ^ (n : ℕ) := by
    rw [← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [hpow, q5_zpow hc2]
    have hexp : (e (1, k)).natAbs ^ 2 = 5 * (5 * k ^ 2 + 2 * k).toNat + 1 := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_pow, Int.natAbs_sq]; push_cast
      rw [Int.toNat_of_nonneg (q5_nn hc2 k)]
      simp only [e, Equiv.coe_fn_mk, Fin.val_one, Nat.cast_one]; ring
    rw [hexp, hz5k, one_mul, pow_add, pow_one, pow_mul]; ring
  have hr4 : ∑' k : ℤ, z ^ ((e (4, k)) ^ 2) =
      p * (∑' k : ℤ, (p ^ 5) ^ (5 * k ^ 2 + 2 * k)) * zeta5 ^ (n : ℕ) := by
    rw [← Equiv.tsum_eq sh, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [hpow, q5_zpow hc2]
    have hexp : (e (4, sh k)).natAbs ^ 2 = 5 * (5 * k ^ 2 + 2 * k).toNat + 1 := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_pow, Int.natAbs_sq]; push_cast
      rw [Int.toNat_of_nonneg (q5_nn hc2 k)]
      simp only [e, sh, Equiv.coe_fn_mk, show ((4 : Fin 5) : ℕ) = 4 from rfl]; push_cast; ring
    rw [hexp, hz5k, one_mul, pow_add, pow_one, pow_mul]; ring
  have hr2 : ∑' k : ℤ, z ^ ((e (2, k)) ^ 2) =
      p ^ 4 * (∑' k : ℤ, (p ^ 5) ^ (5 * k ^ 2 + 4 * k)) * zeta5 ^ (4 * (n : ℕ)) := by
    rw [← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [hpow, q5_zpow hc4]
    have hexp : (e (2, k)).natAbs ^ 2 = 5 * (5 * k ^ 2 + 4 * k).toNat + 4 := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_pow, Int.natAbs_sq]; push_cast
      rw [Int.toNat_of_nonneg (q5_nn hc4 k)]
      simp only [e, Equiv.coe_fn_mk, Fin.val_two, Nat.cast_ofNat]; ring
    rw [hexp, hz5k, pow_add, pow_mul]; ring
  have hr3 : ∑' k : ℤ, z ^ ((e (3, k)) ^ 2) =
      p ^ 4 * (∑' k : ℤ, (p ^ 5) ^ (5 * k ^ 2 + 4 * k)) * zeta5 ^ (4 * (n : ℕ)) := by
    rw [← Equiv.tsum_eq sh, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [hpow, q5_zpow hc4]
    have hexp : (e (3, sh k)).natAbs ^ 2 = 5 * (5 * k ^ 2 + 4 * k).toNat + 4 := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_pow, Int.natAbs_sq]; push_cast
      rw [Int.toNat_of_nonneg (q5_nn hc4 k)]
      simp only [e, sh, Equiv.coe_fn_mk, show ((3 : Fin 5) : ℕ) = 3 from rfl]; push_cast; ring
    rw [hexp, hz5k, pow_add, pow_mul]; ring
  rw [hr0, hr1, hr2, hr3, hr4, rU3, rV3]; ring
private def g5_eqv : (ℤ × ℤ) ⊕ (Fin 4 × ℤ × ℤ) ≃ ℤ × ℤ where
  toFun x := match x with
    | Sum.inl ⟨j, k⟩ => (2 * j + k, j - 2 * k)
    | Sum.inr ⟨0, j, k⟩ => (2 * j + k + 1, j - 2 * k)
    | Sum.inr ⟨1, j, k⟩ => (-(j - 2 * k), 2 * j + k + 1)
    | Sum.inr ⟨2, j, k⟩ => (-(2 * j + k + 1), -(j - 2 * k))
    | Sum.inr ⟨3, j, k⟩ => (j - 2 * k, -(2 * j + k + 1))
  invFun rs :=
    let r := rs.1; let s := rs.2
    if (r - 2 * s) % 5 = 0 then Sum.inl ((2 * r + s) / 5, (r - 2 * s) / 5)
    else if (r - 2 * s) % 5 = 1 then Sum.inr (0, (2 * r + s - 2) / 5, (r - 2 * s - 1) / 5)
    else if (r - 2 * s) % 5 = 3 then Sum.inr (1, (2 * s - r - 2) / 5, (s + 2 * r - 1) / 5)
    else if (r - 2 * s) % 5 = 4 then Sum.inr (2, (-2 * r - s - 2) / 5, (-r + 2 * s - 1) / 5)
    else Sum.inr (3, (-2 * s + r - 2) / 5, (-s - 2 * r - 1) / 5)
  left_inv x := by
    rcases x with ⟨j, k⟩ | ⟨⟨c, hc⟩, j, k⟩
    · dsimp only
      have h0 : (2 * j + k - 2 * (j - 2 * k)) % 5 = 0 := by omega
      simp only [h0, ↓reduceIte]; congr 1; ext <;> dsimp only <;> omega
    · interval_cases c <;> dsimp only
      · have h1 : (2 * j + k + 1 - 2 * (j - 2 * k)) % 5 = 1 := by omega
        simp only [h1, show (1 : ℤ) ≠ 0 by omega, ↓reduceIte]
        congr 1; ext <;> dsimp only <;> omega
      · have h3 : (-(j - 2 * k) - 2 * (2 * j + k + 1)) % 5 = 3 := by omega
        simp only [h3, show (3 : ℤ) ≠ 0 by omega, show (3 : ℤ) ≠ 1 by omega, ↓reduceIte]
        congr 1; ext <;> dsimp only <;> omega
      · have h4 : (-(2 * j + k + 1) - 2 * -(j - 2 * k)) % 5 = 4 := by omega
        simp only [h4, show (4 : ℤ) ≠ 0 by omega, show (4 : ℤ) ≠ 1 by omega,
          show (4 : ℤ) ≠ 3 by omega, ↓reduceIte]
        congr 1; ext <;> dsimp only <;> omega
      · have h2 : (j - 2 * k - 2 * -(2 * j + k + 1)) % 5 = 2 := by omega
        simp only [h2, show (2 : ℤ) ≠ 0 by omega, show (2 : ℤ) ≠ 1 by omega,
          show (2 : ℤ) ≠ 3 by omega, show (2 : ℤ) ≠ 4 by omega, ↓reduceIte]
        congr 1; ext <;> dsimp only <;> omega
  right_inv := fun ⟨r, s⟩ => by
    have hmod : (r - 2 * s) % 5 = 0 ∨ (r - 2 * s) % 5 = 1 ∨ (r - 2 * s) % 5 = 3 ∨
        (r - 2 * s) % 5 = 4 ∨ (r - 2 * s) % 5 = 2 := by omega
    rcases hmod with h | h | h | h | h <;> dsimp only
    · simp only [h, ↓reduceIte]; ext <;> dsimp only <;> omega
    · simp only [h, show (1 : ℤ) ≠ 0 by omega, ↓reduceIte]; ext <;> dsimp only <;> omega
    · simp only [h, show (3 : ℤ) ≠ 0 by omega, show (3 : ℤ) ≠ 1 by omega, ↓reduceIte]
      ext <;> dsimp only <;> omega
    · simp only [h, show (4 : ℤ) ≠ 0 by omega, show (4 : ℤ) ≠ 1 by omega,
        show (4 : ℤ) ≠ 3 by omega, ↓reduceIte]
      ext <;> dsimp only <;> omega
    · simp only [h, show (2 : ℤ) ≠ 0 by omega, show (2 : ℤ) ≠ 1 by omega,
        show (2 : ℤ) ≠ 3 by omega, show (2 : ℤ) ≠ 4 by omega, ↓reduceIte]
      ext <;> dsimp only <;> omega
private lemma rUV3 {p : ℂ} (hp : ‖p‖ < 1) :
    rU3 p * rV3 p = theta3 (p ^ 5) ^ 2 - theta3 ((p ^ 5) ^ 5) ^ 2 := by
  let q := p ^ 5
  have hq : ‖q‖ < 1 := by
    dsimp only [q]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp (by omega)
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hs3 := sm_t3 hq
  have hprod : Summable (fun rs : ℤ × ℤ => q ^ (rs.1 ^ 2) * q ^ (rs.2 ^ 2)) :=
    Summable.of_norm ((hs3.norm.mul_of_nonneg hs3.norm (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)).congr fun _ => (norm_mul _ _).symm)
  let phi := g5_eqv; have hcomp := hprod.comp_injective phi.injective
  have h3sq : theta3 q ^ 2 =
      (∑' jk : ℤ × ℤ, q ^ ((phi (Sum.inl jk)).1 ^ 2) * q ^ ((phi (Sum.inl jk)).2 ^ 2)) +
      (∑' cjk : Fin 4 × ℤ × ℤ,
        q ^ ((phi (Sum.inr cjk)).1 ^ 2) * q ^ ((phi (Sum.inr cjk)).2 ^ 2)) := by
    rw [theta3, sq, hs3.tsum_mul_tsum hs3 hprod, ← Equiv.tsum_eq phi]
    exact ((hcomp.comp_injective Sum.inl_injective).hasSum.sum
      (hcomp.comp_injective Sum.inr_injective).hasSum).tsum_eq
  have hinl : ∑' jk : ℤ × ℤ, q ^ ((phi (Sum.inl jk)).1 ^ 2) * q ^ ((phi (Sum.inl jk)).2 ^ 2) =
      theta3 (q ^ 5) ^ 2 := by
    have hs5 := sm_t3 hq5
    have hp5 : Summable (fun jk : ℤ × ℤ => (q ^ 5) ^ (jk.1 ^ 2) * (q ^ 5) ^ (jk.2 ^ 2)) :=
      Summable.of_norm ((hs5.norm.mul_of_nonneg hs5.norm (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).congr fun _ => (norm_mul _ _).symm)
    rw [theta3, sq, hs5.tsum_mul_tsum hs5 hp5]
    refine tsum_congr fun ⟨j, k⟩ => ?_
    simp only [phi, g5_eqv, Equiv.coe_fn_mk, zsq_pw, ← pow_mul, ← pow_add]
    congr 1; apply Nat.cast_injective (R := ℤ)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq]; push_cast; ring
  have hc2 : |(2 : ℤ)| ≤ 4 := by norm_num
  have hc4 : |(4 : ℤ)| ≤ 4 := by norm_num
  have hinr : ∑' cjk : Fin 4 × ℤ × ℤ,
      q ^ ((phi (Sum.inr cjk)).1 ^ 2) * q ^ ((phi (Sum.inr cjk)).2 ^ 2) =
      rU3 p * rV3 p := by
    have hsr : Summable (fun cjk : Fin 4 × ℤ × ℤ =>
        q ^ ((phi (Sum.inr cjk)).1 ^ 2) * q ^ ((phi (Sum.inr cjk)).2 ^ 2)) :=
      hcomp.comp_injective Sum.inr_injective
    rw [hsr.tsum_prod' (fun c => hsr.comp_injective (fun _ _ h => (Prod.mk.inj h).2)),
      tsum_fintype]
    have hrot : ∀ c : Fin 4, ∀ jk : ℤ × ℤ,
        q ^ ((phi (Sum.inr (c, jk))).1 ^ 2) * q ^ ((phi (Sum.inr (c, jk))).2 ^ 2) =
        q * (q ^ (5 * jk.1 ^ 2 + 4 * jk.1) * q ^ (5 * jk.2 ^ 2 + 2 * jk.2)) := by
      intro ⟨c, hc⟩ ⟨j, k⟩
      rw [zsq_pw, zsq_pw, q5_zpow hc4, q5_zpow hc2,
        ← pow_add, ← pow_add, ← pow_succ']
      congr 1; apply Nat.cast_injective (R := ℤ); push_cast
      rw [sq_abs, sq_abs, Int.toNat_of_nonneg (q5_nn hc4 j),
        Int.toNat_of_nonneg (q5_nn hc2 k)]
      interval_cases c <;> simp only [phi, g5_eqv, Equiv.coe_fn_mk] <;> ring
    have hsU := sum_q5 hq hc2; have hsV := sum_q5 hq hc4
    have hpUV : Summable (fun jk : ℤ × ℤ =>
        q ^ (5 * jk.1 ^ 2 + 4 * jk.1) * q ^ (5 * jk.2 ^ 2 + 2 * jk.2)) :=
      Summable.of_norm ((hsV.norm.mul_of_nonneg hsU.norm (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).congr fun _ => (norm_mul _ _).symm)
    have heach : ∀ c : Fin 4, ∑' jk : ℤ × ℤ, q ^ ((phi (Sum.inr (c, jk))).1 ^ 2) *
          q ^ ((phi (Sum.inr (c, jk))).2 ^ 2) =
        q * ((∑' j : ℤ, q ^ (5 * j ^ 2 + 4 * j)) * (∑' k : ℤ, q ^ (5 * k ^ 2 + 2 * k))) := by
      intro c; simp_rw [hrot c]; rw [tsum_mul_left, ← hsV.tsum_mul_tsum hsU hpUV]
    simp_rw [heach]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      rU3, rV3]
    dsimp only [q]
    generalize (∑' k : ℤ, (p ^ 5) ^ (5 * k ^ 2 + 2 * k)) = A,
      (∑' k : ℤ, (p ^ 5) ^ (5 * k ^ 2 + 4 * k)) = B
    ring
  rw [show theta3 (p ^ 5) ^ 2 - theta3 ((p ^ 5) ^ 5) ^ 2 = theta3 q ^ 2 - theta3 (q ^ 5) ^ 2
    from rfl, h3sq, hinl, hinr, add_sub_cancel_left]
private lemma t2Q_odd {s : ℂ} (hs : ‖s‖ < 1) :
    theta2Quarter s = ∑' m : ℤ, s ^ ((2 * m + 1).natAbs ^ 2) := by
  have hq : ‖s ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg s) hs (by omega)
  have hterm : ∀ m : ℤ, s ^ ((2 * m + 1).natAbs ^ 2) =
      s * (s ^ 4) ^ (if 0 ≤ m then m.natAbs * (m.natAbs + 1) else (m.natAbs - 1) * m.natAbs) := by
    intro m; rw [← pow_mul, ← pow_succ']; congr 1; apply Nat.cast_injective (R := ℤ)
    split_ifs with hm
    · have hnat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm
      rw [Nat.cast_pow, Int.natAbs_sq]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hnat]; ring
    · have h1 : 1 ≤ m.natAbs := by omega
      have hnat : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (by omega)
      rw [Nat.cast_pow, Int.natAbs_sq, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_mul, Int.ofNat_sub h1, Nat.cast_one, hnat]
      ring
  have hsumm : Summable (fun m : ℤ => s ^ ((2 * m + 1).natAbs ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨((sm_qp hq).mul_left s).congr fun n => ?_,
      (summable_nat_add_iff (f := fun n : ℕ => s ^ ((2 * -(n : ℤ) + 1).natAbs ^ 2)) 1).mp
        (((sm_qp hq).mul_left s).congr fun k => by
          rw [hterm]; have hlt : ¬(0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
          have habs : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
          simp only [Nat.cast_add, Nat.cast_one] at hlt habs ⊢
          rw [if_neg hlt, habs, Nat.add_sub_cancel])⟩
    · rw [hterm]; simp only [Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast]
  rw [ts_sp hsumm]
  have hp : ∑' k : ℕ, s ^ ((2 * (k : ℤ) + 1).natAbs ^ 2) =
      s * ∑' k : ℕ, s ^ (4 * (k * (k + 1))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [hterm]; simp only [Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast, pow_mul]
  have hn : ∑' k : ℕ, s ^ ((2 * (-(k + 1 : ℕ) : ℤ) + 1).natAbs ^ 2) =
      s * ∑' k : ℕ, s ^ (4 * (k * (k + 1))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [hterm]; have hlt : ¬(0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
    have habs : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
    simp only [hlt, ↓reduceIte, habs, Nat.add_sub_cancel, pow_mul]
  rw [hp, hn, theta2Quarter]; ring
private lemma summable_odd_sq {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun m : ℤ => w ^ ((2 * m + 1).natAbs ^ 2)) := by
  have hdom : Summable (fun m : ℤ => ‖w‖ ^ m.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hg : Summable (fun n : ℕ => ‖w‖ ^ n) := summable_geometric_of_lt_one (norm_nonneg w) hw
    refine ⟨hg.congr fun n => by rw [Int.natAbs_natCast],
      hg.congr fun n => by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
  refine Summable.of_norm_bounded hdom fun m => ?_
  rw [norm_pow]
  refine pow_le_pow_of_le_one (norm_nonneg w) hw.le ?_
  have hle : (m.natAbs : ℤ) ≤ (2 * m + 1) ^ 2 := by
    rw [Int.natCast_natAbs]
    rcases le_or_gt 0 m with hm | hm
    · rw [abs_of_nonneg hm]; nlinarith
    · rw [abs_of_neg hm]; nlinarith
  rw [← Int.natAbs_sq] at hle
  exact Int.ofNat_le.mp hle
private lemma t2Q_diss5 {t : ℂ} (ht : ‖t‖ < 1) (n : Fin 5) :
    theta2Quarter (zeta5 ^ (n : ℕ) * t) =
      theta2Quarter (t ^ 25) + rU2 t * zeta5 ^ (n : ℕ) +
        rV2 t * zeta5 ^ (4 * (n : ℕ)) := by
  let z := zeta5 ^ (n : ℕ) * t
  have hz : ‖z‖ < 1 := by
    dsimp only [z]; rw [norm_mul, norm_pow, norm_z5, one_pow, one_mul]; exact ht
  have ht25 : ‖t ^ 25‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by omega)
  let e : Fin 5 × ℤ ≃ ℤ :=
    { toFun := fun ⟨r, k⟩ => 5 * k + (r : ℕ)
      invFun := fun m => ⟨⟨(m % 5).toNat, by omega⟩, m / 5⟩
      left_inv := fun ⟨⟨r, hr⟩, k⟩ => by ext <;> dsimp only <;> omega
      right_inv := fun m => by dsimp only; omega }
  have hsumm : Summable (fun m : ℤ => z ^ ((2 * m + 1).natAbs ^ 2)) := summable_odd_sq hz
  have hse : Summable (fun rk : Fin 5 × ℤ => z ^ ((2 * e rk + 1).natAbs ^ 2)) :=
    hsumm.comp_injective e.injective
  have hsp_e : (∑' rk : Fin 5 × ℤ, z ^ ((2 * e rk + 1).natAbs ^ 2)) =
      ∑ r : Fin 5, ∑' k : ℤ, z ^ ((2 * e (r, k) + 1).natAbs ^ 2) :=
    (hse.tsum_prod' fun r => hse.comp_injective fun _ _ h => (Prod.mk.inj h).2).trans
      (tsum_fintype _)
  rw [t2Q_odd hz, ← Equiv.tsum_eq e, hsp_e, Fin.sum_univ_five]
  have hz5k : ∀ a b : ℕ, (zeta5 ^ (n : ℕ)) ^ (5 * a + b) = zeta5 ^ (b * (n : ℕ)) := by
    intro a b
    rw [pow_add, ← pow_mul, show (n : ℕ) * (5 * a) = 5 * ((n : ℕ) * a) by ring, pow_mul,
      z5_pow5, one_pow, one_mul, ← pow_mul, mul_comm]
  have hc1 : |(1 : ℤ)| ≤ 4 := by norm_num
  have hc3 : |(3 : ℤ)| ≤ 4 := by norm_num
  let sh : ℤ ≃ ℤ :=
    { toFun := fun k => -k - 1
      invFun := fun k => -k - 1
      left_inv := fun _ => by ring
      right_inv := fun _ => by ring }
  have hr2 : ∑' k : ℤ, z ^ ((2 * e (2, k) + 1).natAbs ^ 2) = theta2Quarter (t ^ 25) := by
    rw [t2Q_odd ht25]
    refine tsum_congr fun k => ?_
    dsimp only [z]; rw [mul_pow]
    have hexp : (2 * e (2, k) + 1).natAbs ^ 2 = 25 * (2 * k + 1).natAbs ^ 2 := by
      apply Nat.cast_injective (R := ℤ); push_cast
      simp only [sq_abs, e, Equiv.coe_fn_mk, Fin.val_two, Nat.cast_ofNat]; ring
    rw [hexp, show (zeta5 ^ (n : ℕ)) ^ (25 * (2 * k + 1).natAbs ^ 2) = 1 by
      rw [show 25 * (2 * k + 1).natAbs ^ 2 = 5 * (5 * (2 * k + 1).natAbs ^ 2) + 0 by omega,
        hz5k, Nat.zero_mul, pow_zero], one_mul, pow_mul]
  have hr0 : ∑' k : ℤ, z ^ ((2 * e (0, k) + 1).natAbs ^ 2) =
      t * (∑' k : ℤ, (t ^ 20) ^ (5 * k ^ 2 + k)) * zeta5 ^ (n : ℕ) := by
    rw [← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    dsimp only [z]; rw [mul_pow, show 5 * k ^ 2 + k = 5 * k ^ 2 + 1 * k by ring,
      q5_zpow hc1]
    have hexp : (2 * e (0, k) + 1).natAbs ^ 2 = 20 * (5 * k ^ 2 + 1 * k).toNat + 1 := by
      apply Nat.cast_injective (R := ℤ); push_cast
      rw [sq_abs, Int.toNat_of_nonneg (q5_nn hc1 k)]
      simp only [e, Equiv.coe_fn_mk, Fin.val_zero, Nat.cast_zero]; ring
    have he2 : 20 * (5 * k ^ 2 + 1 * k).toNat + 1 =
        5 * (4 * (5 * k ^ 2 + 1 * k).toNat) + 1 := by omega
    rw [hexp, he2, hz5k, one_mul, pow_add, pow_one, ← Nat.mul_assoc]; ring
  have hr4 : ∑' k : ℤ, z ^ ((2 * e (4, k) + 1).natAbs ^ 2) =
      t * (∑' k : ℤ, (t ^ 20) ^ (5 * k ^ 2 + k)) * zeta5 ^ (n : ℕ) := by
    rw [← Equiv.tsum_eq sh, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    dsimp only [z]; rw [mul_pow, show 5 * k ^ 2 + k = 5 * k ^ 2 + 1 * k by ring,
      q5_zpow hc1]
    have hexp : (2 * e (4, sh k) + 1).natAbs ^ 2 = 20 * (5 * k ^ 2 + 1 * k).toNat + 1 := by
      apply Nat.cast_injective (R := ℤ); push_cast
      rw [sq_abs, Int.toNat_of_nonneg (q5_nn hc1 k)]
      simp only [e, sh, Equiv.coe_fn_mk, show ((4 : Fin 5) : ℕ) = 4 from rfl]; push_cast; ring
    have he2 : 20 * (5 * k ^ 2 + 1 * k).toNat + 1 =
        5 * (4 * (5 * k ^ 2 + 1 * k).toNat) + 1 := by omega
    rw [hexp, he2, hz5k, one_mul, pow_add, pow_one, ← Nat.mul_assoc]; ring
  have hr1 : ∑' k : ℤ, z ^ ((2 * e (1, k) + 1).natAbs ^ 2) =
      t ^ 9 * (∑' k : ℤ, (t ^ 20) ^ (5 * k ^ 2 + 3 * k)) * zeta5 ^ (4 * (n : ℕ)) := by
    rw [← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    dsimp only [z]; rw [mul_pow, q5_zpow hc3]
    have hexp : (2 * e (1, k) + 1).natAbs ^ 2 = 20 * (5 * k ^ 2 + 3 * k).toNat + 9 := by
      apply Nat.cast_injective (R := ℤ); push_cast
      rw [sq_abs, Int.toNat_of_nonneg (q5_nn hc3 k)]
      simp only [e, Equiv.coe_fn_mk, Fin.val_one, Nat.cast_one]; ring
    have he2 : 20 * (5 * k ^ 2 + 3 * k).toNat + 9 =
        5 * (4 * (5 * k ^ 2 + 3 * k).toNat + 1) + 4 := by omega
    rw [hexp, he2, hz5k, ← he2, pow_add, pow_mul]; ring
  have hr3 : ∑' k : ℤ, z ^ ((2 * e (3, k) + 1).natAbs ^ 2) =
      t ^ 9 * (∑' k : ℤ, (t ^ 20) ^ (5 * k ^ 2 + 3 * k)) * zeta5 ^ (4 * (n : ℕ)) := by
    rw [← Equiv.tsum_eq sh, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    dsimp only [z]; rw [mul_pow, q5_zpow hc3]
    have hexp : (2 * e (3, sh k) + 1).natAbs ^ 2 = 20 * (5 * k ^ 2 + 3 * k).toNat + 9 := by
      apply Nat.cast_injective (R := ℤ); push_cast
      rw [sq_abs, Int.toNat_of_nonneg (q5_nn hc3 k)]
      simp only [e, sh, Equiv.coe_fn_mk, show ((3 : Fin 5) : ℕ) = 3 from rfl]; push_cast; ring
    have he2 : 20 * (5 * k ^ 2 + 3 * k).toNat + 9 =
        5 * (4 * (5 * k ^ 2 + 3 * k).toNat + 1) + 4 := by omega
    rw [hexp, he2, hz5k, ← he2, pow_add, pow_mul]; ring
  rw [hr0, hr1, hr2, hr3, hr4, rU2, rV2]
  generalize (∑' k : ℤ, (t ^ 20) ^ (5 * k ^ 2 + k)) = A,
    (∑' k : ℤ, (t ^ 20) ^ (5 * k ^ 2 + 3 * k)) = B
  ring
private def g5o : (ℤ × ℤ) ⊕ (Fin 4 × ℤ × ℤ) ≃ ℤ × ℤ :=
  { toFun := fun x => match x with
      | Sum.inl (j, k) => (2 * j + k + 1, j - 2 * k - 1)
      | Sum.inr (c, j, k) =>
        if c.1 = 0 then (2 * j - k, j + 2 * k)
        else if c.1 = 1 then (-(j + 2 * k) - 1, 2 * j - k)
        else if c.1 = 2 then (-(2 * j - k) - 1, -(j + 2 * k) - 1)
        else (j + 2 * k, -(2 * j - k) - 1)
    invFun := fun (m, n) =>
      let r := (2 * m - 4 * n - 1) % 5
      if r = 0 then Sum.inl ((4 * m + 2 * n - 2) / 10, (2 * m - 4 * n - 6) / 10)
      else if r = 4 then Sum.inr (0, (4 * m + 2 * n) / 10, (-2 * m + 4 * n) / 10)
      else if r = 2 then Sum.inr (1, (-2 * m + 4 * n - 2) / 10, (-4 * m - 2 * n - 4) / 10)
      else if r = 1 then Sum.inr (2, (-4 * m - 2 * n - 6) / 10, (2 * m - 4 * n - 2) / 10)
      else Sum.inr (3, (2 * m - 4 * n - 4) / 10, (4 * m + 2 * n + 2) / 10)
    left_inv := fun x => by
      rcases x with ⟨j, k⟩ | ⟨⟨c, hc⟩, j, k⟩
      · dsimp only; rw [if_pos (by omega)]
        exact congrArg Sum.inl (Prod.ext (by omega) (by omega))
      · rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
          dsimp only <;> norm_num [↓reduceIte]
        · rw [if_neg (by omega), if_pos (by omega)]
          exact congrArg Sum.inr (Prod.ext rfl (Prod.ext (by dsimp only; omega)
            (by dsimp only; omega)))
        · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          exact congrArg Sum.inr (Prod.ext rfl (Prod.ext (by dsimp only; omega)
            (by dsimp only; omega)))
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          exact congrArg Sum.inr (Prod.ext rfl (Prod.ext (by dsimp only; omega)
            (by dsimp only; omega)))
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact congrArg Sum.inr (Prod.ext rfl (Prod.ext (by dsimp only; omega)
            (by dsimp only; omega)))
    right_inv := fun ⟨m, n⟩ => by
      have hr : (2 * m - 4 * n - 1) % 5 = 0 ∨ (2 * m - 4 * n - 1) % 5 = 4 ∨
          (2 * m - 4 * n - 1) % 5 = 2 ∨ (2 * m - 4 * n - 1) % 5 = 1 ∨
          (2 * m - 4 * n - 1) % 5 = 3 := by omega
      dsimp only
      rcases hr with h | h | h | h | h
      · rw [if_pos h]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
      · rw [if_neg (by omega), if_pos h]; dsimp only; rw [Fin.val_zero, if_pos rfl]
        exact Prod.ext (by omega) (by omega)
      · rw [if_neg (by omega), if_neg (by omega), if_pos h]; dsimp only
        rw [Fin.val_one, if_neg (by omega), if_pos rfl]; exact Prod.ext (by omega) (by omega)
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]; dsimp only
        rw [Fin.val_two, if_neg (by omega), if_neg (by omega), if_pos rfl]
        exact Prod.ext (by omega) (by omega)
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        dsimp only; rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, if_neg (by omega),
          if_neg (by omega), if_neg (by omega)]
        exact Prod.ext (by omega) (by omega) }
private lemma rUV2 {t : ℂ} (ht : ‖t‖ < 1) :
    rU2 t * rV2 t = theta2Quarter (t ^ 5) ^ 2 - theta2Quarter (t ^ 25) ^ 2 := by
  let s := t ^ 5
  have hs : ‖s‖ < 1 := by
    dsimp only [s]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by omega)
  have hs5 : ‖s ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg s) hs (by omega)
  have hq : ‖t ^ 20‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by omega)
  have hsumm_odd : ∀ w : ℂ, ‖w‖ < 1 → Summable (fun m : ℤ => w ^ ((2 * m + 1).natAbs ^ 2)) :=
    fun _ hw => summable_odd_sq hw
  have hss := hsumm_odd s hs
  have hprod : Summable (fun uv : ℤ × ℤ =>
      s ^ ((2 * uv.1 + 1).natAbs ^ 2) * s ^ ((2 * uv.2 + 1).natAbs ^ 2)) :=
    Summable.of_norm ((hss.norm.mul_of_nonneg hss.norm (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)).congr fun _ => (norm_mul _ _).symm)
  have hcomp := hprod.comp_injective g5o.injective
  have h2sq : theta2Quarter s ^ 2 =
      (∑' jk : ℤ × ℤ, s ^ ((2 * (g5o (Sum.inl jk)).1 + 1).natAbs ^ 2) *
        s ^ ((2 * (g5o (Sum.inl jk)).2 + 1).natAbs ^ 2)) +
      (∑' cjk : Fin 4 × ℤ × ℤ, s ^ ((2 * (g5o (Sum.inr cjk)).1 + 1).natAbs ^ 2) *
        s ^ ((2 * (g5o (Sum.inr cjk)).2 + 1).natAbs ^ 2)) := by
    rw [t2Q_odd hs, sq, hss.tsum_mul_tsum hss hprod, ← Equiv.tsum_eq g5o]
    exact ((hcomp.comp_injective Sum.inl_injective).hasSum.sum
      (hcomp.comp_injective Sum.inr_injective).hasSum).tsum_eq
  have hinl : ∑' jk : ℤ × ℤ, s ^ ((2 * (g5o (Sum.inl jk)).1 + 1).natAbs ^ 2) *
      s ^ ((2 * (g5o (Sum.inl jk)).2 + 1).natAbs ^ 2) = theta2Quarter (s ^ 5) ^ 2 := by
    have hss5 := hsumm_odd (s ^ 5) hs5
    have hp5 : Summable (fun jk : ℤ × ℤ =>
        (s ^ 5) ^ ((2 * jk.1 + 1).natAbs ^ 2) * (s ^ 5) ^ ((2 * jk.2 + 1).natAbs ^ 2)) :=
      Summable.of_norm ((hss5.norm.mul_of_nonneg hss5.norm (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).congr fun _ => (norm_mul _ _).symm)
    rw [t2Q_odd hs5, sq, hss5.tsum_mul_tsum hss5 hp5]
    refine tsum_congr fun ⟨j, k⟩ => ?_
    simp only [g5o, Equiv.coe_fn_mk, ← pow_mul, ← pow_add]
    congr 1; apply Nat.cast_injective (R := ℤ)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq]; push_cast; ring
  have hc1 : |(1 : ℤ)| ≤ 4 := by norm_num
  have hc3 : |(3 : ℤ)| ≤ 4 := by norm_num
  have hinr : ∑' cjk : Fin 4 × ℤ × ℤ, s ^ ((2 * (g5o (Sum.inr cjk)).1 + 1).natAbs ^ 2) *
      s ^ ((2 * (g5o (Sum.inr cjk)).2 + 1).natAbs ^ 2) = rU2 t * rV2 t := by
    have hsr : Summable (fun cjk : Fin 4 × ℤ × ℤ =>
        s ^ ((2 * (g5o (Sum.inr cjk)).1 + 1).natAbs ^ 2) *
          s ^ ((2 * (g5o (Sum.inr cjk)).2 + 1).natAbs ^ 2)) :=
      hcomp.comp_injective Sum.inr_injective
    rw [hsr.tsum_prod' (fun c => hsr.comp_injective (fun _ _ h => (Prod.mk.inj h).2)),
      tsum_fintype]
    have hrot : ∀ c : Fin 4, ∀ jk : ℤ × ℤ, s ^ ((2 * (g5o (Sum.inr (c, jk))).1 + 1).natAbs ^ 2) *
          s ^ ((2 * (g5o (Sum.inr (c, jk))).2 + 1).natAbs ^ 2) =
        t ^ 10 * ((t ^ 20) ^ (5 * jk.1 ^ 2 + 3 * jk.1) *
          (t ^ 20) ^ (5 * jk.2 ^ 2 + 1 * jk.2)) := by
      intro ⟨c, hc⟩ ⟨j, k⟩; dsimp only [s]; rw [q5_zpow hc3, q5_zpow hc1]
      simp only [← pow_mul, ← pow_add]; congr 1; apply Nat.cast_injective (R := ℤ); push_cast
      rw [sq_abs, sq_abs, Int.toNat_of_nonneg (q5_nn hc3 j),
        Int.toNat_of_nonneg (q5_nn hc1 k)]
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
        (dsimp only [g5o, Equiv.coe_fn_mk]; norm_num [↓reduceIte]; ring)
    have hsU := sum_q5 hq hc1; have hsV := sum_q5 hq hc3
    have hpUV : Summable (fun jk : ℤ × ℤ =>
        (t ^ 20) ^ (5 * jk.1 ^ 2 + 3 * jk.1) * (t ^ 20) ^ (5 * jk.2 ^ 2 + 1 * jk.2)) :=
      Summable.of_norm ((hsV.norm.mul_of_nonneg hsU.norm (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).congr fun _ => (norm_mul _ _).symm)
    have heach : ∀ c : Fin 4, ∑' jk : ℤ × ℤ, s ^ ((2 * (g5o (Sum.inr (c, jk))).1 + 1).natAbs ^ 2) *
          s ^ ((2 * (g5o (Sum.inr (c, jk))).2 + 1).natAbs ^ 2) =
        t ^ 10 * ((∑' j : ℤ, (t ^ 20) ^ (5 * j ^ 2 + 3 * j)) *
          (∑' k : ℤ, (t ^ 20) ^ (5 * k ^ 2 + 1 * k))) := by
      intro c; simp_rw [hrot c]; rw [tsum_mul_left, ← hsV.tsum_mul_tsum hsU hpUV]
    simp_rw [heach, one_mul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      rU2, rV2]
    generalize (∑' k : ℤ, (t ^ 20) ^ (5 * k ^ 2 + k)) = A,
      (∑' k : ℤ, (t ^ 20) ^ (5 * k ^ 2 + 3 * k)) = B
    ring
  rw [show t ^ 25 = s ^ 5 by dsimp only [s]; ring,
    show theta2Quarter (t ^ 5) = theta2Quarter s from rfl, h2sq, hinl, hinr, add_sub_cancel_left]
private lemma tp_5s {s q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (ha : 0 < a) :
    ∏ r : Fin 5, (∏' m : ℕ, (1 + s * q ^ (5 * a * m + (a * (r : ℕ) + b)))) =
      ∏' k : ℕ, (1 + s * q ^ (a * k + b)) := by
  have ht1 : Tendsto
      (fun N : ℕ => ∏ r : Fin 5,
        ∏ m ∈ Finset.range N, (1 + s * q ^ (5 * a * m + (a * (r : ℕ) + b))))
      atTop (𝓝 (∏ r : Fin 5, ∏' m : ℕ, (1 + s * q ^ (5 * a * m + (a * (r : ℕ) + b))))) :=
    tendsto_finsetProd Finset.univ fun r _ =>
      (mg_ne0 (c := s) hq (5 * a) (a * (r : ℕ) + b)
        (by positivity)).1.hasProd.tendsto_prod_nat
  have ht2 : Tendsto (fun N : ℕ => ∏ k ∈ Finset.range (5 * N), (1 + s * q ^ (a * k + b)))
      atTop (𝓝 (∏' k : ℕ, (1 + s * q ^ (a * k + b)))) :=
    (mg_ne0 (c := s) hq a b ha).1.hasProd.tendsto_prod_nat.comp
      (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) fun M => ⟨M, by omega⟩)
  have hfeq : ∀ N : ℕ,
      (∏ r : Fin 5, ∏ m ∈ Finset.range N, (1 + s * q ^ (5 * a * m + (a * (r : ℕ) + b)))) =
        ∏ k ∈ Finset.range (5 * N), (1 + s * q ^ (a * k + b)) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one, Nat.mul_zero]
    | succ M ih =>
      simp_rw [Finset.prod_range_succ]
      rw [Finset.prod_mul_distrib, ih, Fin.prod_univ_five,
        show 5 * (M + 1) = 5 * M + 4 + 1 by omega,
        Finset.prod_range_succ _ (5 * M + 4), Finset.prod_range_succ _ (5 * M + 3),
        Finset.prod_range_succ _ (5 * M + 2), Finset.prod_range_succ _ (5 * M + 1),
        Finset.prod_range_succ _ (5 * M)]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
        show ((4 : Fin 5) : ℕ) = 4 from rfl]
      have he : ∀ r : ℕ, 5 * a * M + (a * r + b) = a * (5 * M + r) + b := fun _ => by ring
      simp only [he, Nat.add_zero]; ring
  simp_rw [hfeq] at ht1
  exact tendsto_nhds_unique ht1 ht2
private lemma prod_one_add_zeta5_pow (c : ℂ) (j : ℕ) :
    ∏ n : Fin 5, (1 + c * zeta5 ^ (j * (n : ℕ))) = if 5 ∣ j then (1 + c) ^ 5 else 1 + c ^ 5 := by
  by_cases h5 : 5 ∣ j
  · obtain ⟨m, rfl⟩ := h5
    simp only [dvd_mul_right, ↓reduceIte]
    have hterm : ∀ n : Fin 5, 1 + c * zeta5 ^ (5 * m * (n : ℕ)) = 1 + c := fun n => by
      rw [mul_assoc, pow_mul, z5_pow5, one_pow, mul_one]
    simp_rw [hterm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [h5, ↓reduceIte]
    have hmod : j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
    let perm : Fin 5 → Fin 5 := fun n => ⟨(j * (n : ℕ)) % 5, by omega⟩
    have hinj : Function.Injective perm := by
      intro ⟨u, hu⟩ ⟨v, hv⟩ huv
      have hmv : ((j % 5) * u) % 5 = ((j % 5) * v) % 5 := by
        have hv0 : (j * u) % 5 = (j * v) % 5 := congrArg Fin.val huv
        rw [Nat.mul_mod j u, Nat.mul_mod j v, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at hv0
        exact hv0
      ext; dsimp only; rcases hmod with h | h | h | h <;> rw [h] at hmv <;> omega
    have hbij : Function.Bijective perm :=
      (Fintype.bijective_iff_injective_and_card perm).mpr ⟨hinj, rfl⟩
    have hperm : ∏ n : Fin 5, (1 + c * zeta5 ^ (j * (n : ℕ))) =
        ∏ n : Fin 5, (1 + c * zeta5 ^ (n : ℕ)) :=
      Finset.prod_bij (fun n _ => perm n) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => hinj h)
        (fun m _ => let ⟨n, hn⟩ := hbij.2 m; ⟨n, Finset.mem_univ _, hn⟩)
        fun n _ => by dsimp only [perm]; rw [← z5_pmod (j * (n : ℕ))]
    rw [hperm]; have h0 := p5_smp 1 c 0
    simp only [zero_mul, add_zero] at h0; rw [h0]; ring
private lemma tprod_cyc5 {s p : ℂ} (hp : ‖p‖ < 1) (hs : s = 1 ∨ s = -1)
    {a c : ℕ} (hac : (a = 2 ∧ c = 2) ∨ (a = 2 ∧ c = 1) ∨ (a = 8 ∧ c = 8)) :
    (∏' m : ℕ, (1 + s * (p ^ 25) ^ (a * m + c))) *
      (∏ n : Fin 5, ∏' k : ℕ, (1 + s * (zeta5 ^ (n : ℕ) * p) ^ (a * k + c))) =
    (∏' k : ℕ, (1 + s * (p ^ 5) ^ (a * k + c))) ^ 6 := by
  have ha : 0 < a := by rcases hac with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hs5 : s ^ 5 = s := by rcases hs with rfl | rfl <;> norm_num
  have hzn : ∀ n : Fin 5, ‖zeta5 ^ (n : ℕ) * p‖ < 1 := fun n => by
    rw [norm_mul, norm_pow, norm_z5, one_pow, one_mul]; exact hp
  have hq : ‖p ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp (by omega)
  have hmul_n : ∀ n : Fin 5,
      Multipliable (fun k : ℕ => 1 + s * (zeta5 ^ (n : ℕ) * p) ^ (a * k + c)) := fun n =>
    (mg_ne0 (c := s) (hzn n) a c ha).1
  let g : ℕ → ℂ := fun k =>
    if 5 ∣ a * k + c then (1 + s * p ^ (a * k + c)) ^ 5 else 1 + s * (p ^ 5) ^ (a * k + c)
  have hprod_g : ∀ k : ℕ, ∏ n : Fin 5, (1 + s * (zeta5 ^ (n : ℕ) * p) ^ (a * k + c)) = g k := by
    intro k
    have hrew : ∀ n : Fin 5, 1 + s * (zeta5 ^ (n : ℕ) * p) ^ (a * k + c) =
        1 + (s * p ^ (a * k + c)) * zeta5 ^ ((a * k + c) * (n : ℕ)) := fun n => by
      rw [mul_pow, ← pow_mul, mul_comm (n : ℕ)]; ring
    simp_rw [hrew]; rw [prod_one_add_zeta5_pow]; dsimp only [g]
    split_ifs
    · rfl
    · rw [mul_pow, hs5, ← pow_mul, mul_comm (a * k + c) 5, pow_mul]
  have hg_all : Multipliable g := by
    have : ∀ S : Finset (Fin 5), Multipliable (fun k : ℕ =>
        ∏ n ∈ S, (1 + s * (zeta5 ^ (n : ℕ) * p) ^ (a * k + c))) := fun S => by
      induction S using Finset.cons_induction with
      | empty => simpa only [Finset.prod_empty] using (hasProd_one (α := ℂ)).multipliable
      | cons x T _ ih =>
        simpa only [Finset.prod_cons] using ((hmul_n x).hasProd.mul ih.hasProd).multipliable
    have hm := this Finset.univ
    rwa [show (fun k : ℕ => ∏ n : Fin 5, (1 + s * (zeta5 ^ (n : ℕ) * p) ^ (a * k + c))) = g
      from funext hprod_g] at hm
  have hcomb : (∏ n : Fin 5, ∏' k : ℕ, (1 + s * (zeta5 ^ (n : ℕ) * p) ^ (a * k + c))) =
      ∏' k : ℕ, g k := by
    have ht1 := tendsto_finsetProd (s := Finset.univ) fun n _ =>
      (hmul_n n).hasProd.tendsto_prod_nat
    have hsw : ∀ N : ℕ,
        (∏ n : Fin 5, ∏ k ∈ Finset.range N, (1 + s * (zeta5 ^ (n : ℕ) * p) ^ (a * k + c))) =
          ∏ k ∈ Finset.range N, g k := fun N => by
      rw [Finset.prod_comm]; exact Finset.prod_congr rfl fun k _ => hprod_g k
    simp_rw [hsw] at ht1
    exact tendsto_nhds_unique ht1 hg_all.hasProd.tendsto_prod_nat
  obtain ⟨r0, hr0_div, hr0_quot, hr0_uniq⟩ : ∃ r0 : Fin 5,
      (∀ m : ℕ, 5 ∣ a * (5 * m + (r0 : ℕ)) + c) ∧
      (∀ m : ℕ, a * (5 * m + (r0 : ℕ)) + c = 5 * (a * m + c)) ∧
      (∀ r : Fin 5, r ≠ r0 → ∀ m : ℕ, ¬(5 ∣ a * (5 * m + (r : ℕ)) + c)) := by
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨4, fun m => ⟨2 * m + 2, by change 2 * (5 * m + 4) + 2 = 5 * (2 * m + 2); omega⟩,
        fun m => by change 2 * (5 * m + 4) + 2 = 5 * (2 * m + 2); omega,
        fun ⟨r, hr⟩ hne m => ?_⟩
      have : r ≠ 4 := fun h => hne (Fin.ext h); dsimp only; omega
    · refine ⟨2, fun m => ⟨2 * m + 1, by change 2 * (5 * m + 2) + 1 = 5 * (2 * m + 1); omega⟩,
        fun m => by change 2 * (5 * m + 2) + 1 = 5 * (2 * m + 1); omega,
        fun ⟨r, hr⟩ hne m => ?_⟩
      have : r ≠ 2 := fun h => hne (Fin.ext h); dsimp only; omega
    · refine ⟨4, fun m => ⟨8 * m + 8, by change 8 * (5 * m + 4) + 8 = 5 * (8 * m + 8); omega⟩,
        fun m => by change 8 * (5 * m + 4) + 8 = 5 * (8 * m + 8); omega,
        fun ⟨r, hr⟩ hne m => ?_⟩
      have : r ≠ 4 := fun h => hne (Fin.ext h); dsimp only; omega
  have hg_r : ∀ r : Fin 5, Multipliable (fun m : ℕ => g (5 * m + (r : ℕ))) := by
    intro r
    by_cases hr : r = r0
    · subst hr
      have hfn : (fun m : ℕ => g (5 * m + (r : ℕ))) =
          fun m : ℕ => (1 + s * (p ^ 5) ^ (a * m + c)) ^ 5 := by
        ext m; dsimp only [g]; rw [if_pos (hr0_div m), hr0_quot m, pow_mul]
      rw [hfn]
      exact ((mg_ne0 (c := s) hq a c ha).1.hasProd.pow 5).multipliable
    · have hfn : (fun m : ℕ => g (5 * m + (r : ℕ))) =
          fun m : ℕ => 1 + s * (p ^ 5) ^ (5 * a * m + (a * (r : ℕ) + c)) := by
        ext m; simp only [g, hr0_uniq r hr m, ↓reduceIte]; congr 3; ring
      rw [hfn]
      exact (mg_ne0 (c := s) hq (5 * a) (a * (r : ℕ) + c) (by positivity)).1
  have hg_split : (∏' k : ℕ, g k) = ∏ r : Fin 5, ∏' m : ℕ, g (5 * m + (r : ℕ)) := by
    have ht_r := tendsto_finsetProd (s := Finset.univ) fun r _ =>
      (hg_r r).hasProd.tendsto_prod_nat
    have hfeq : ∀ N : ℕ, (∏ r : Fin 5, ∏ m ∈ Finset.range N, g (5 * m + (r : ℕ))) =
          ∏ k ∈ Finset.range (5 * N), g k := by
      intro N
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one, Nat.mul_zero]
      | succ M ih =>
        simp_rw [Finset.prod_range_succ]
        rw [Finset.prod_mul_distrib, ih, Fin.prod_univ_five,
          show 5 * (M + 1) = 5 * M + 4 + 1 by omega,
          Finset.prod_range_succ _ (5 * M + 4), Finset.prod_range_succ _ (5 * M + 3),
          Finset.prod_range_succ _ (5 * M + 2), Finset.prod_range_succ _ (5 * M + 1),
          Finset.prod_range_succ _ (5 * M)]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl, Nat.add_zero]
        ring
    simp_rw [hfeq] at ht_r
    exact tendsto_nhds_unique
      (hg_all.hasProd.tendsto_prod_nat.comp
        (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) fun M => ⟨M, by omega⟩)) ht_r
  have hr0_val : (∏' m : ℕ, g (5 * m + (r0 : ℕ))) =
      (∏' m : ℕ, (1 + s * (p ^ 5) ^ (a * m + c))) ^ 5 := by
    rw [← ((mg_ne0 (c := s) hq a c ha).1.hasProd.pow 5).tprod_eq]
    exact tprod_congr fun m => by dsimp only [g]; rw [if_pos (hr0_div m), hr0_quot m, pow_mul]
  have hq5_val : (∏' m : ℕ, (1 + s * (p ^ 25) ^ (a * m + c))) =
      ∏' m : ℕ, (1 + s * (p ^ 5) ^ (5 * a * m + (a * (r0 : ℕ) + c))) :=
    tprod_congr fun m => by
      rw [show p ^ 25 = (p ^ 5) ^ 5 by ring, ← pow_mul, ← hr0_quot m]; congr 3; ring
  have hother : ∀ r ∈ Finset.univ.erase r0, (∏' m : ℕ, g (5 * m + (r : ℕ))) =
        ∏' m : ℕ, (1 + s * (p ^ 5) ^ (5 * a * m + (a * (r : ℕ) + c))) := fun r hr =>
    tprod_congr fun m => by
      simp only [g, hr0_uniq r (Finset.ne_of_mem_erase hr) m, ↓reduceIte]; congr 3; ring
  rw [hcomb, hg_split, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0), hr0_val,
    Finset.prod_congr rfl hother, hq5_val]
  have hfive := tp_5s (s := s) hq a c ha
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0)] at hfive
  set X := ∏' m : ℕ, (1 + s * (p ^ 5) ^ (5 * a * m + (a * (r0 : ℕ) + c)))
  set Y := ∏ r ∈ Finset.univ.erase r0,
    ∏' m : ℕ, (1 + s * (p ^ 5) ^ (5 * a * m + (a * (r : ℕ) + c)))
  set Z := ∏' k : ℕ, (1 + s * (p ^ 5) ^ (a * k + c))
  calc X * (Z ^ 5 * Y) = (X * Y) * Z ^ 5 := by ring
    _ = Z ^ 6 := by rw [hfive]; ring
private lemma t3_l5q {p : ℂ} (hp : ‖p‖ < 1) :
    let q := p ^ 5; let b := theta3 q; let d := theta3 (q ^ 5)
    d * (∏ n : Fin 5, theta3 (zeta5 ^ (n : ℕ) * p)) = b ^ 6 ∧
      d * (rU3 p ^ 5 + rV3 p ^ 5) =
        (b ^ 2 - d ^ 2) * (b ^ 4 - 4 * b ^ 2 * d ^ 2 + 11 * d ^ 4) := by
  intro q b d
  have hzn : ∀ n : Fin 5, ‖zeta5 ^ (n : ℕ) * p‖ < 1 := fun n => by
    rw [norm_mul, norm_pow, norm_z5, one_pow, one_mul]; exact hp
  have hq : ‖q‖ < 1 := by
    dsimp only [q]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp (by omega)
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hnorm : d * (∏ n : Fin 5, theta3 (zeta5 ^ (n : ℕ) * p)) = b ^ 6 := by
    have he := tprod_cyc5 (s := -1) hp (Or.inr rfl) (Or.inl ⟨rfl, rfl⟩)
    have ho := tprod_cyc5 (s := 1) hp (Or.inl rfl) (Or.inr (Or.inl ⟨rfl, rfl⟩))
    simp only [neg_one_mul, ← sub_eq_add_neg, one_mul, show p ^ 25 = q ^ 5 by dsimp only [q]; ring,
      show p ^ 5 = q from rfl] at he ho
    dsimp only [b, d]
    rw [t3_pr hq5, t3_pr hq,
      Finset.prod_congr rfl fun n _ => t3_pr (hzn n),
      Finset.prod_mul_distrib, Finset.prod_pow]
    set E5 := ∏' m : ℕ, (1 - (q ^ 5) ^ (2 * m + 2))
    set O5 := ∏' m : ℕ, (1 + (q ^ 5) ^ (2 * m + 1))
    set Pe := ∏ n : Fin 5, ∏' k : ℕ, (1 - (zeta5 ^ (n : ℕ) * p) ^ (2 * k + 2))
    set Po := ∏ n : Fin 5, ∏' k : ℕ, (1 + (zeta5 ^ (n : ℕ) * p) ^ (2 * k + 1))
    set E1 := ∏' k : ℕ, (1 - q ^ (2 * k + 2))
    set O1 := ∏' k : ℕ, (1 + q ^ (2 * k + 1))
    calc E5 * O5 ^ 2 * (Pe * Po ^ 2) = (E5 * Pe) * (O5 * Po) ^ 2 := by ring
      _ = (E1 * O1 ^ 2) ^ 6 := by rw [he, ho]; ring
  refine ⟨hnorm, ?_⟩
  have hdis : ∏ n : Fin 5, theta3 (zeta5 ^ (n : ℕ) * p) =
      d ^ 5 + rU3 p ^ 5 + rV3 p ^ 5 - 5 * d ^ 3 * (rU3 p * rV3 p) +
        5 * d * (rU3 p * rV3 p) ^ 2 := by
    rw [Finset.prod_congr rfl fun n _ => t3_diss5 hp n]
    exact p5_smp d (rU3 p) (rV3 p)
  have hUV : rU3 p * rV3 p = b ^ 2 - d ^ 2 := rUV3 hp
  rw [hdis, hUV] at hnorm
  linear_combination hnorm
private lemma t2Q_l5q {t : ℂ} (ht : ‖t‖ < 1) :
    let b2 := theta2Quarter (t ^ 5); let d2 := theta2Quarter (t ^ 25)
    d2 * (∏ n : Fin 5, theta2Quarter (zeta5 ^ (n : ℕ) * t)) = b2 ^ 6 ∧
      d2 * (rU2 t ^ 5 + rV2 t ^ 5) =
        (b2 ^ 2 - d2 ^ 2) * (b2 ^ 4 - 4 * b2 ^ 2 * d2 ^ 2 + 11 * d2 ^ 4) := by
  intro b2 d2
  have hzn : ∀ n : Fin 5, ‖zeta5 ^ (n : ℕ) * t‖ < 1 := fun n => by
    rw [norm_mul, norm_pow, norm_z5, one_pow, one_mul]; exact ht
  have ht5 : ‖t ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by omega)
  have ht25 : ‖t ^ 25‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by omega)
  have hnorm : d2 * (∏ n : Fin 5, theta2Quarter (zeta5 ^ (n : ℕ) * t)) = b2 ^ 6 := by
    have he := tprod_cyc5 (s := -1) ht (Or.inr rfl) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have ho := tprod_cyc5 (s := 1) ht (Or.inl rfl) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at he ho
    have hpow4 : ∀ w : ℂ, ∀ k : ℕ, (w ^ 4) ^ (2 * k + 2) = w ^ (8 * k + 8) := fun w k => by
      rw [← pow_mul]; congr 1; omega
    dsimp only [b2, d2]
    rw [t2Q_pr ht25, t2Q_pr ht5,
      Finset.prod_congr rfl fun n _ => t2Q_pr (hzn n)]
    simp_rw [hpow4]
    have hlead : ∏ n : Fin 5, (2 * (zeta5 ^ (n : ℕ) * t)) = 2 ^ 5 * t ^ 5 := by
      rw [Fin.prod_univ_five]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
        show ((4 : Fin 5) : ℕ) = 4 from rfl]
      calc 2 * (zeta5 ^ 0 * t) * (2 * (zeta5 ^ 1 * t)) * (2 * (zeta5 ^ 2 * t)) *
              (2 * (zeta5 ^ 3 * t)) * (2 * (zeta5 ^ 4 * t))
          = 2 ^ 5 * t ^ 5 * (zeta5 ^ 5) ^ 2 := by ring
        _ = 2 ^ 5 * t ^ 5 := by rw [z5_pow5, one_pow, mul_one]
    rw [Finset.prod_mul_distrib, hlead, Finset.prod_mul_distrib, Finset.prod_pow]
    set E5 := ∏' m : ℕ, (1 - (t ^ 25) ^ (8 * m + 8))
    set O5 := ∏' m : ℕ, (1 + (t ^ 25) ^ (8 * m + 8))
    set Pe := ∏ n : Fin 5, ∏' k : ℕ, (1 - (zeta5 ^ (n : ℕ) * t) ^ (8 * k + 8))
    set Po := ∏ n : Fin 5, ∏' k : ℕ, (1 + (zeta5 ^ (n : ℕ) * t) ^ (8 * k + 8))
    set E1 := ∏' k : ℕ, (1 - (t ^ 5) ^ (8 * k + 8))
    set O1 := ∏' k : ℕ, (1 + (t ^ 5) ^ (8 * k + 8))
    calc 2 * t ^ 25 * (E5 * O5 ^ 2) * (2 ^ 5 * t ^ 5 * (Pe * Po ^ 2))
        = 2 ^ 6 * t ^ 30 * ((E5 * Pe) * (O5 * Po) ^ 2) := by ring
      _ = (2 * t ^ 5 * (E1 * O1 ^ 2)) ^ 6 := by rw [he, ho]; ring
  refine ⟨hnorm, ?_⟩
  have hdis : ∏ n : Fin 5, theta2Quarter (zeta5 ^ (n : ℕ) * t) =
      d2 ^ 5 + rU2 t ^ 5 + rV2 t ^ 5 -
        5 * d2 ^ 3 * (rU2 t * rV2 t) +
        5 * d2 * (rU2 t * rV2 t) ^ 2 := by
    rw [Finset.prod_congr rfl fun n _ => t2Q_diss5 ht n]
    exact p5_smp d2 (rU2 t) (rV2 t)
  rw [hdis, rUV2 ht] at hnorm
  linear_combination hnorm

/- Ramanujan-Jacobi product identity `a_2 a_4 (a_3^2 - b_3^2)^6 = 256 (a_3 b_3)^2 (b_2 b_4)^5`. -/
private lemma l5_s6 {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    let q := t ^ 4; let a2 := theta2Quarter t; let a3 := theta3 q; let a4 := theta4 q
    let b2 := theta2Quarter (t ^ 5); let b3 := theta3 (q ^ 5); let b4 := theta4 (q ^ 5)
    a2 * a4 * (a3 ^ 2 - b3 ^ 2) ^ 6 = 256 * (a3 * b3) ^ 2 * (b2 * b4) ^ 5 := by
  intro q a2 a3 a4 b2 b3 b4; have hq0 : q ≠ 0 := pow_ne_zero 4 ht0
  have hq : ‖q‖ < 1 := by
    dsimp only [q]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by omega)
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have ht5 : ‖t ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by omega)
  have hjtp_a : (∑' k : ℤ, q ^ (5 * k ^ 2 + 2 * k)) =
      (∏' m : ℕ, (1 - q ^ (10 * m + 10))) * (∏' m : ℕ, (1 + q ^ (10 * m + 7))) *
        (∏' m : ℕ, (1 + q ^ (10 * m + 3))) := by
    have h := jacobi_triple_product (q ^ 5) (q ^ 2) hq5 (pow_ne_zero 2 hq0)
    have hser : (∑' k : ℤ, (q ^ 2) ^ k * (q ^ 5) ^ (k ^ 2)) = ∑' k : ℤ, q ^ (5 * k ^ 2 + 2 * k) :=
      tsum_congr fun k => by
        rw [← zpow_natCast q 2, ← zpow_natCast q 5, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq0]
        congr 1; push_cast; ring
    have hfac : ∀ m : ℕ, (1 - (q ^ 5) ^ (2 * m + 2)) * (1 + q ^ 2 * (q ^ 5) ^ (2 * m + 1)) *
          (1 + (q ^ 2)⁻¹ * (q ^ 5) ^ (2 * m + 1)) =
        (1 - q ^ (10 * m + 10)) * (1 + q ^ (10 * m + 7)) * (1 + q ^ (10 * m + 3)) := fun m => by
      simp only [← pow_mul]
      rw [show q ^ 2 * q ^ (5 * (2 * m + 1)) = q ^ (10 * m + 7) by
          rw [← pow_add]; congr 1; omega,
        show (q ^ 2)⁻¹ * q ^ (5 * (2 * m + 1)) = q ^ (10 * m + 3) by
          rw [show 5 * (2 * m + 1) = 2 + (10 * m + 3) by omega, pow_add,
            inv_mul_cancel_left₀ (pow_ne_zero 2 hq0)],
        show 5 * (2 * m + 2) = 10 * m + 10 by omega]
    have hm1 := ms_q hq 10 10 (by omega)
    have hm2 := ma_q hq 10 7 (by omega)
    have hm3 := ma_q hq 10 3 (by omega)
    rw [← hser, ← h.tprod_eq, tprod_congr hfac,
      ((hm1.hasProd.mul hm2.hasProd).mul hm3.hasProd).tprod_eq]
  have hjtp_b : (∑' k : ℤ, q ^ (5 * k ^ 2 + 4 * k)) =
      (∏' m : ℕ, (1 - q ^ (10 * m + 10))) * (∏' m : ℕ, (1 + q ^ (10 * m + 9))) *
        (∏' m : ℕ, (1 + q ^ (10 * m + 1))) := by
    have h := jacobi_triple_product (q ^ 5) (q ^ 4) hq5 (pow_ne_zero 4 hq0)
    have hser : (∑' k : ℤ, (q ^ 4) ^ k * (q ^ 5) ^ (k ^ 2)) = ∑' k : ℤ, q ^ (5 * k ^ 2 + 4 * k) :=
      tsum_congr fun k => by
        rw [← zpow_natCast q 4, ← zpow_natCast q 5, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq0]
        congr 1; push_cast; ring
    have hfac : ∀ m : ℕ, (1 - (q ^ 5) ^ (2 * m + 2)) * (1 + q ^ 4 * (q ^ 5) ^ (2 * m + 1)) *
          (1 + (q ^ 4)⁻¹ * (q ^ 5) ^ (2 * m + 1)) =
        (1 - q ^ (10 * m + 10)) * (1 + q ^ (10 * m + 9)) * (1 + q ^ (10 * m + 1)) := fun m => by
      simp only [← pow_mul]
      rw [show q ^ 4 * q ^ (5 * (2 * m + 1)) = q ^ (10 * m + 9) by
          rw [← pow_add]; congr 1; omega,
        show (q ^ 4)⁻¹ * q ^ (5 * (2 * m + 1)) = q ^ (10 * m + 1) by
          rw [show 5 * (2 * m + 1) = 4 + (10 * m + 1) by omega, pow_add,
            inv_mul_cancel_left₀ (pow_ne_zero 4 hq0)],
        show 5 * (2 * m + 2) = 10 * m + 10 by omega]
    have hm1 := ms_q hq 10 10 (by omega)
    have hm2 := ma_q hq 10 9 (by omega)
    have hm3 := ma_q hq 10 1 (by omega)
    rw [← hser, ← h.tprod_eq, tprod_congr hfac,
      ((hm1.hasProd.mul hm2.hasProd).mul hm3.hasProd).tprod_eq]
  let p : ℂ := q ^ ((1 : ℂ) / 5)
  have hp5 : p ^ 5 = q := by
    dsimp only [p]; rw [← cpow_nat_mul, show ((5 : ℕ) : ℂ) * (1 / 5) = 1 by norm_num, cpow_one]
  have hp_norm : ‖p‖ < 1 := by
    by_contra hge; push Not at hge
    have : 1 ≤ ‖q‖ := by rw [← hp5, norm_pow]; exact one_le_pow₀ hge
    linarith
  have hdiff_prod : (a3 ^ 2 - b3 ^ 2) * (∏' m : ℕ, (1 + (q ^ 5) ^ (2 * m + 1))) =
      4 * q * (∏' m : ℕ, (1 - (q ^ 5) ^ (2 * m + 2))) ^ 2 * (∏' k : ℕ, (1 + q ^ (2 * k + 1))) := by
    have huv := rUV3 hp_norm; rw [rU3, rV3, hp5] at huv
    have hmul_uv : a3 ^ 2 - b3 ^ 2 =
        4 * q * (∑' k : ℤ, q ^ (5 * k ^ 2 + 2 * k)) * (∑' k : ℤ, q ^ (5 * k ^ 2 + 4 * k)) := by
      dsimp only [a3, b3]; rw [← huv, ← hp5]
      generalize (∑' k : ℤ, (p ^ 5) ^ (5 * k ^ 2 + 2 * k)) = X,
        (∑' k : ℤ, (p ^ 5) ^ (5 * k ^ 2 + 4 * k)) = Y
      ring
    have hfive := tp_5s (s := 1) hq 2 1 (by omega)
    rw [Fin.prod_univ_five] at hfive
    simp only [one_mul, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
      show 5 * 2 = 10 by omega, show 2 * 0 + 1 = 1 by omega, show 2 * 1 + 1 = 3 by omega,
      show 2 * 2 + 1 = 5 by omega, show 2 * 3 + 1 = 7 by omega,
      show 2 * 4 + 1 = 9 by omega] at hfive
    have he5 : (∏' m : ℕ, (1 - (q ^ 5) ^ (2 * m + 2))) = ∏' m : ℕ, (1 - q ^ (10 * m + 10)) :=
      tprod_congr fun m => by rw [← pow_mul, show 5 * (2 * m + 2) = 10 * m + 10 by omega]
    have ho5 : (∏' m : ℕ, (1 + (q ^ 5) ^ (2 * m + 1))) = ∏' m : ℕ, (1 + q ^ (10 * m + 5)) :=
      tprod_congr fun m => by rw [← pow_mul, show 5 * (2 * m + 1) = 10 * m + 5 by omega]
    rw [hmul_uv, hjtp_a, hjtp_b, he5, ho5, ← hfive]
    set P10 := ∏' m : ℕ, (1 - q ^ (10 * m + 10))
    set Q1 := ∏' m : ℕ, (1 + q ^ (10 * m + 1))
    set Q3 := ∏' m : ℕ, (1 + q ^ (10 * m + 3))
    set Q5 := ∏' m : ℕ, (1 + q ^ (10 * m + 5))
    set Q7 := ∏' m : ℕ, (1 + q ^ (10 * m + 7))
    set Q9 := ∏' m : ℕ, (1 + q ^ (10 * m + 9))
    ring
  set E1 := ∏' k : ℕ, (1 - q ^ (2 * k + 2))
  set O1 := ∏' k : ℕ, (1 + q ^ (2 * k + 1))
  set E5 := ∏' m : ℕ, (1 - (q ^ 5) ^ (2 * m + 2))
  set O5 := ∏' m : ℕ, (1 + (q ^ 5) ^ (2 * m + 1))
  have hO1_ne : O1 ≠ 0 := tp_add_ne0 hq 2 1 (by omega) (by omega)
  have hO5_ne : O5 ≠ 0 := tp_add_ne0 hq5 2 1 (by omega) (by omega)
  have ha3 : a3 = E1 * O1 ^ 2 := t3_pr hq
  have hb3 : b3 = E5 * O5 ^ 2 := t3_pr hq5
  have ha24 : a2 * a4 * O1 ^ 2 = 2 * t * E1 ^ 2 := t2Q_t4 ht
  have hb24 : b2 * b4 * O5 ^ 2 = 2 * t ^ 5 * E5 ^ 2 := by
    simpa only [show (t ^ 5) ^ 4 = q ^ 5 by dsimp only [q]; ring] using
      t2Q_t4 ht5
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hO1_ne) (pow_ne_zero 10 hO5_ne))
  calc a2 * a4 * (a3 ^ 2 - b3 ^ 2) ^ 6 * (O1 ^ 2 * O5 ^ 10)
      = (a2 * a4 * O1 ^ 2) * ((a3 ^ 2 - b3 ^ 2) * O5) ^ 6 * O5 ^ 4 := by ring
    _ = (2 * t * E1 ^ 2) * (4 * t ^ 4 * E5 ^ 2 * O1) ^ 6 * O5 ^ 4 := by rw [ha24, hdiff_prod]
    _ = 256 * (E1 * O1 ^ 2 * (E5 * O5 ^ 2)) ^ 2 * (2 * t ^ 5 * E5 ^ 2) ^ 5 * O1 ^ 2 := by ring
    _ = 256 * (a3 * b3) ^ 2 * (b2 * b4 * O5 ^ 2) ^ 5 * O1 ^ 2 := by rw [← ha3, ← hb3, ← hb24]
    _ = 256 * (a3 * b3) ^ 2 * (b2 * b4) ^ 5 * (O1 ^ 2 * O5 ^ 10) := by ring

private lemma l5_berndt (σ : ℂ) (hσ : 0 < σ.im) :
    let qs := exp (↑Real.pi * I * σ)
    (theta3 qs ^ 2 ≠ theta3 (qs ^ 5) ^ 2 ∧ 5 * theta3 (qs ^ 5) ^ 2 ≠ theta3 qs ^ 2) ∧
      theta2Tau σ * theta4 qs * (theta3 qs ^ 2 - theta3 (qs ^ 5) ^ 2) =
        theta2Tau (5 * σ) * theta4 (qs ^ 5) * (5 * theta3 (qs ^ 5) ^ 2 - theta3 qs ^ 2) ∧
      theta2Tau σ * theta4 qs * (theta3 qs ^ 2 - theta3 (qs ^ 5) ^ 2) ^ 6 =
        256 * (theta3 qs * theta3 (qs ^ 5)) ^ 2 *
          (theta2Tau (5 * σ) * theta4 (qs ^ 5)) ^ 5 := by
  have hm1_tau : ∀ σ : ℂ, 0 < σ.im →
      let qs := exp (↑Real.pi * I * σ)
      theta2Tau σ * theta4 qs * (theta3 qs ^ 2 - theta3 (qs ^ 5) ^ 2) ^ 6 =
        256 * (theta3 qs * theta3 (qs ^ 5)) ^ 2 * (theta2Tau (5 * σ) * theta4 (qs ^ 5)) ^ 5 := by
    intro σ hσ; let ts := exp (↑Real.pi * I * σ / 4)
    have hts : ‖ts‖ < 1 := by
      simpa only [ofReal_ofNat] using
        ne_lt1 hσ (d := (4 : ℝ)) (by norm_num)
    have h := l5_s6 (exp_ne_zero _) hts
    have ht4 : ts ^ 4 = exp (↑Real.pi * I * σ) := eq4_4 σ
    have ht5 : ts ^ 5 = exp (↑Real.pi * I * (5 * σ) / 4) := by
      dsimp only [ts]; rw [← exp_nat_mul]; congr 1; push_cast; ring
    dsimp only at h ⊢; rwa [← theta2Tau, ht5, ← theta2Tau, ht4] at h
  have hm4_tau : ∀ σ : ℂ, 0 < σ.im →
      let qs := exp (↑Real.pi * I * σ)
      theta2Tau (5 * σ) * theta4 (qs ^ 5) * (5 * theta3 (qs ^ 5) ^ 2 - theta3 qs ^ 2) ^ 6 =
        256 * (theta3 qs * theta3 (qs ^ 5)) ^ 2 * (theta2Tau σ * theta4 qs) ^ 5 := by
    intro σ hσ
    have h5σ : 0 < (5 * σ).im := by
      simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; linarith
    have hσ' : 0 < (-1 / (5 * σ)).im := n1_im h5σ
    have h1 := hm1_tau (-1 / (5 * σ)) hσ'
    have h5inv : 5 * (-1 / (5 * σ)) = -1 / σ := by
      have hne : σ ≠ 0 := fun h => by simp only [h, zero_im, lt_self_iff_false] at hσ
      field_simp [hne]
    have hq5_eq : ∀ z : ℂ, exp (↑Real.pi * I * z) ^ 5 =
        exp (↑Real.pi * I * (5 * z)) := fun z => by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    obtain ⟨hs3_1, hs2_1, hs4_1⟩ := theta_S hσ
    obtain ⟨hs3_5, hs2_5, hs4_5⟩ := theta_S h5σ
    dsimp only at h1
    rw [hq5_eq, h5inv, hs3_5, hs2_5, hs4_5, hs3_1, hs2_1, hs4_1, ← hq5_eq σ] at h1
    set s1 := (-I * σ) ^ ((1 : ℂ) / 2)
    set s5 := (-I * (5 * σ)) ^ ((1 : ℂ) / 2)
    have hs1_sq : s1 ^ 2 = -I * σ := by
      dsimp only [s1]; rw [← cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by norm_num, cpow_one]
    have hs5_sq : s5 ^ 2 = 5 * (-I * σ) := by
      dsimp only [s5]; rw [← cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by norm_num, cpow_one]
      ring
    have hw_ne : -I * σ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
      (fun h => by simp only [h, zero_im, lt_self_iff_false] at hσ)
    have hscale : 5 * (-I * σ) ^ 7 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 7 hw_ne)
    apply mul_left_cancel₀ hscale
    set qs := exp (↑Real.pi * I * σ)
    calc 5 * (-I * σ) ^ 7 *
          (theta2Tau (5 * σ) * theta4 (qs ^ 5) * (5 * theta3 (qs ^ 5) ^ 2 - theta3 qs ^ 2) ^ 6)
        = s5 ^ 2 * theta4 (qs ^ 5) * theta2Tau (5 * σ) *
            (s5 ^ 2 * theta3 (qs ^ 5) ^ 2 - s1 ^ 2 * theta3 qs ^ 2) ^ 6 := by
          rw [hs1_sq, hs5_sq]; ring
      _ = (s5 * theta4 (qs ^ 5)) * (s5 * theta2Tau (5 * σ)) *
            ((s5 * theta3 (qs ^ 5)) ^ 2 - (s1 * theta3 qs) ^ 2) ^ 6 := by ring
      _ = 256 * (s5 * theta3 (qs ^ 5) * (s1 * theta3 qs)) ^ 2 *
            (s1 * theta4 qs * (s1 * theta2Tau σ)) ^ 5 := h1
      _ = 256 * (s5 ^ 2 * s1 ^ 2 * (theta3 qs * theta3 (qs ^ 5)) ^ 2) *
            ((s1 ^ 2) ^ 5 * (theta2Tau σ * theta4 qs) ^ 5) := by ring
      _ = 5 * (-I * σ) ^ 7 *
            (256 * (theta3 qs * theta3 (qs ^ 5)) ^ 2 * (theta2Tau σ * theta4 qs) ^ 5) := by
          rw [hs1_sq, hs5_sq]; ring
  have hnonvan : ∀ σ : ℂ, 0 < σ.im →
      let qs := exp (↑Real.pi * I * σ)
      theta3 qs ^ 2 ≠ theta3 (qs ^ 5) ^ 2 ∧ 5 * theta3 (qs ^ 5) ^ 2 ≠ theta3 qs ^ 2 := by
    intro σ hσ
    have h5σ : 0 < (5 * σ).im := by
      simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; linarith
    have hqs : ‖exp (↑Real.pi * I * σ)‖ < 1 := nq_lt1 hσ
    have hqs5 : ‖exp (↑Real.pi * I * σ) ^ 5‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqs (by omega)
    have hrhs1 : 256 * (theta3 (exp (↑Real.pi * I * σ)) *
        theta3 (exp (↑Real.pi * I * σ) ^ 5)) ^ 2 *
        (theta2Tau (5 * σ) * theta4 (exp (↑Real.pi * I * σ) ^ 5)) ^ 5 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 (mul_ne_zero (t3_ne0 hqs) (t3_ne0 hqs5))))
        (pow_ne_zero 5 (mul_ne_zero (t2T_ne0 h5σ) (t4_ne0 hqs5)))
    have hrhs4 : 256 * (theta3 (exp (↑Real.pi * I * σ)) *
        theta3 (exp (↑Real.pi * I * σ) ^ 5)) ^ 2 *
        (theta2Tau σ * theta4 (exp (↑Real.pi * I * σ))) ^ 5 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 (mul_ne_zero (t3_ne0 hqs) (t3_ne0 hqs5))))
        (pow_ne_zero 5 (mul_ne_zero (t2T_ne0 hσ) (t4_ne0 hqs)))
    refine ⟨fun he => hrhs1 (by rw [← hm1_tau σ hσ, he, sub_self, zero_pow (by omega), mul_zero]),
      fun he => hrhs4 (by rw [← hm4_tau σ hσ, he, sub_self, zero_pow (by omega), mul_zero])⟩
  have hberndt : ∀ σ : ℂ, 0 < σ.im →
      let qs := exp (↑Real.pi * I * σ)
      theta2Tau σ * theta4 qs * (theta3 qs ^ 2 - theta3 (qs ^ 5) ^ 2) =
        theta2Tau (5 * σ) * theta4 (qs ^ 5) * (5 * theta3 (qs ^ 5) ^ 2 - theta3 qs ^ 2) := by
    let g : ℂ → ℂ := fun σ =>
      let qs := exp (↑Real.pi * I * σ)
      (theta2Tau σ * theta4 qs * (theta3 qs ^ 2 - theta3 (qs ^ 5) ^ 2)) /
        (theta2Tau (5 * σ) * theta4 (qs ^ 5) * (5 * theta3 (qs ^ 5) ^ 2 - theta3 qs ^ 2))
    have hden_ne : ∀ σ : ℂ, 0 < σ.im →
        let qs := exp (↑Real.pi * I * σ)
        theta2Tau (5 * σ) * theta4 (qs ^ 5) *
          (5 * theta3 (qs ^ 5) ^ 2 - theta3 qs ^ 2) ≠ 0 := fun σ hσ => by
      have h5σ : 0 < (5 * σ).im := by
        simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; linarith
      have hqs5 : ‖exp (↑Real.pi * I * σ) ^ 5‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (nq_lt1 hσ) (by omega)
      exact mul_ne_zero (mul_ne_zero (t2T_ne0 h5σ) (t4_ne0 hqs5))
        (sub_ne_zero.mpr (hnonvan σ hσ).2)
    have hg_pow6 : ∀ σ : ℂ, 0 < σ.im → g σ ^ 6 = 1 := by
      intro σ hσ; have h1 := hm1_tau σ hσ; have h4 := hm4_tau σ hσ
      have h5σ : 0 < (5 * σ).im := by
        simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; linarith
      have hqs := nq_lt1 hσ
      have hqs5 : ‖exp (↑Real.pi * I * σ) ^ 5‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqs (by omega)
      have ha := mul_ne_zero (t2T_ne0 hσ) (t4_ne0 hqs)
      have hb := mul_ne_zero (t2T_ne0 h5σ) (t4_ne0 hqs5)
      have hcd := pow_ne_zero 2 (mul_ne_zero (t3_ne0 hqs) (t3_ne0 hqs5))
      have hdne := hden_ne σ hσ
      dsimp only [g]; rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 6 hdne)]
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 (by norm_num : (256 : ℂ) ≠ 0))
        (mul_ne_zero hcd (mul_ne_zero (pow_ne_zero 5 ha) (pow_ne_zero 5 hb))))
      set qs := exp (↑Real.pi * I * σ)
      set A := theta2Tau σ * theta4 qs
      set B := theta2Tau (5 * σ) * theta4 (qs ^ 5)
      set X := theta3 qs ^ 2 - theta3 (qs ^ 5) ^ 2
      set Y := 5 * theta3 (qs ^ 5) ^ 2 - theta3 qs ^ 2
      set K := (theta3 qs * theta3 (qs ^ 5)) ^ 2
      have heq : (A * X ^ 6) * (256 * K * A ^ 5) = (256 * K * B ^ 5) * (B * Y ^ 6) := by
        rw [h1, h4]
      linear_combination 256 * A ^ 5 * B ^ 5 * heq
    have hcont_3 : ∀ σ : ℂ, 0 < σ.im →
        ContinuousAt (fun z => theta3 (exp (↑Real.pi * I * z))) σ := fun σ hσ => by
      have hc : ContinuousAt (fun z => jacobiTheta₂ 0 z) σ :=
        ContinuousAt.comp (g := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
          (f := fun z : ℂ => ((0 : ℂ), z)) (continuousAt_jacobiTheta₂ 0 hσ)
          (continuousAt_const.prodMk continuousAt_id)
      exact hc.congr (Filter.Eventually.of_forall fun z => (t3_eq_jT2 z).symm)
    have hcont_4 : ∀ σ : ℂ, 0 < σ.im →
        ContinuousAt (fun z => theta4 (exp (↑Real.pi * I * z))) σ := fun σ hσ => by
      have hc : ContinuousAt (fun z => jacobiTheta₂ (1 / 2) z) σ :=
        ContinuousAt.comp (g := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
          (f := fun z : ℂ => ((1 / 2 : ℂ), z)) (continuousAt_jacobiTheta₂ (1 / 2) hσ)
          (continuousAt_const.prodMk continuousAt_id)
      exact hc.congr (Filter.Eventually.of_forall fun z => (t4_eq_jT2 z).symm)
    have hcont_2 : ∀ σ : ℂ, 0 < σ.im → ContinuousAt theta2Tau σ := fun σ hσ => by
      have hc1 : ContinuousAt (fun z => exp (↑Real.pi * I * z / 4)) σ :=
        (((continuousAt_const.mul continuousAt_id).div_const 4)).cexp
      have hc2 : ContinuousAt (fun z => jacobiTheta₂ (z / 2) z) σ :=
        ContinuousAt.comp (g := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
          (f := fun z : ℂ => (z / 2, z)) (continuousAt_jacobiTheta₂ (σ / 2) hσ)
          ((continuousAt_id.div_const 2).prodMk continuousAt_id)
      exact (hc1.mul hc2).congr (eventually_of_mem
        (isOpen_lt continuous_const continuous_im |>.mem_nhds hσ)
        fun z hz => (t2_eq_jT2 z hz).symm)
    have hg_diff_zero : ∀ σ : ℂ, 0 < σ.im → ContinuousAt g σ := by
      intro σ hσ
      have h5σ : 0 < (5 * σ).im := by
        simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; linarith
      have hc5 : ContinuousAt (fun z : ℂ => 5 * z) σ := continuousAt_const.mul continuousAt_id
      have hq5_eq : ∀ z : ℂ, exp (↑Real.pi * I * z) ^ 5 =
          exp (↑Real.pi * I * (5 * z)) := fun z => by
        rw [← exp_nat_mul]; congr 1; push_cast; ring
      have hc3_5 : ContinuousAt (fun z => theta3 (exp (↑Real.pi * I * z) ^ 5)) σ := by
        simp_rw [hq5_eq]; exact (hcont_3 (5 * σ) h5σ).comp hc5
      have hc4_5 : ContinuousAt (fun z => theta4 (exp (↑Real.pi * I * z) ^ 5)) σ := by
        simp_rw [hq5_eq]; exact (hcont_4 (5 * σ) h5σ).comp hc5
      have hc2_5 : ContinuousAt (fun z => theta2Tau (5 * z)) σ := (hcont_2 (5 * σ) h5σ).comp hc5
      exact (((hcont_2 σ hσ).mul (hcont_4 σ hσ)).mul
          (((hcont_3 σ hσ).pow 2).sub (hc3_5.pow 2))).div
        ((hc2_5.mul hc4_5).mul
          ((continuousAt_const.mul (hc3_5.pow 2)).sub ((hcont_3 σ hσ).pow 2)))
        (hden_ne σ hσ)
    have hg_loc_const : ∀ σ : ℂ, 0 < σ.im → ∀ᶠ z in 𝓝 σ, g z = g σ := by
      intro σ hσ
      have hne0 : g σ ≠ 0 := fun h0 => by
        have := hg_pow6 σ hσ; rw [h0, zero_pow (by omega)] at this; exact zero_ne_one this
      have hsep : ∀ w : ℂ, w ^ 6 = 1 → w ≠ g σ → ‖g σ‖ / 3 ≤ ‖w - g σ‖ := by
        intro w hw hne; have hrat : (w / g σ) ^ 6 = 1 := by rw [div_pow, hw, hg_pow6 σ hσ, div_one]
        have hrne : w / g σ ≠ 1 := fun h1 => hne (div_eq_one_iff_eq hne0 |>.mp h1)
        have hhalf : (1 / 3 : ℝ) ≤ ‖w / g σ - 1‖ := by
          by_contra hlt; push Not at hlt
          let u := w / g σ; have hu1 : u ≠ 1 := hrne
          have hfac : (u - 1) * ((u ^ 2 + u + 1) * (u ^ 3 + 1)) = 0 := by
            calc (u - 1) * ((u ^ 2 + u + 1) * (u ^ 3 + 1)) = u ^ 6 - 1 := by ring
              _ = 0 := by rw [hrat, sub_self]
          rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hu1))
            with hq2 | hq3
          · have h3 : (u - 1) ^ 2 + 3 * (u - 1) = -3 := by linear_combination hq2
            have hn3 : (3 : ℝ) ≤ ‖u - 1‖ ^ 2 + 3 * ‖u - 1‖ := by
              calc (3 : ℝ) = ‖(-3 : ℂ)‖ := by norm_num
                _ = ‖(u - 1) ^ 2 + 3 * (u - 1)‖ := by rw [h3]
                _ ≤ ‖(u - 1) ^ 2‖ + ‖3 * (u - 1)‖ := norm_add_le _ _
                _ = ‖u - 1‖ ^ 2 + 3 * ‖u - 1‖ := by
                    rw [norm_pow, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
            nlinarith [norm_nonneg (u - 1)]
          · have h2 : (u - 1) ^ 3 + 3 * (u - 1) ^ 2 + 3 * (u - 1) = -2 := by
              linear_combination hq3
            have hn2 : (2 : ℝ) ≤ ‖u - 1‖ ^ 3 + 3 * ‖u - 1‖ ^ 2 + 3 * ‖u - 1‖ := by
              calc (2 : ℝ) = ‖(-2 : ℂ)‖ := by norm_num
                _ = ‖(u - 1) ^ 3 + 3 * (u - 1) ^ 2 + 3 * (u - 1)‖ := by rw [h2]
                _ ≤ ‖(u - 1) ^ 3 + 3 * (u - 1) ^ 2‖ + ‖3 * (u - 1)‖ := norm_add_le _ _
                _ ≤ ‖(u - 1) ^ 3‖ + ‖3 * (u - 1) ^ 2‖ + ‖3 * (u - 1)‖ := by
                    gcongr; exact norm_add_le _ _
                _ = ‖u - 1‖ ^ 3 + 3 * ‖u - 1‖ ^ 2 + 3 * ‖u - 1‖ := by
                    simp only [norm_pow, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
            have hu13 : ‖u - 1‖ < 1 / 3 := hlt
            have hu2 : ‖u - 1‖ ^ 2 ≤ 1 / 9 := by nlinarith [norm_nonneg (u - 1), hu13]
            have hu3 : ‖u - 1‖ ^ 3 ≤ 1 / 27 := by nlinarith [norm_nonneg (u - 1), hu2, hu13]
            linarith
        have heq : ‖w - g σ‖ = ‖w / g σ - 1‖ * ‖g σ‖ := by
          rw [← norm_mul, sub_mul, div_mul_cancel₀ _ hne0, one_mul]
        rw [heq]; nlinarith [norm_pos_iff.mpr hne0]
      obtain ⟨δ0, hδ0, hclose⟩ := (Metric.continuousAt_iff.mp (hg_diff_zero σ hσ))
        (‖g σ‖ / 3) (by positivity)
      filter_upwards [eventually_iff_exists_mem.mpr
        ⟨Metric.ball σ δ0, Metric.ball_mem_nhds σ hδ0, fun z hz => hclose hz⟩,
        (isOpen_lt continuous_const continuous_im).mem_nhds hσ] with z hz hz_im
      by_contra hne
      rw [dist_eq_norm] at hz; linarith [hsep (g z) (hg_pow6 z hz_im) hne]
    have hgI : g I = 1 := by
      obtain ⟨hr, h3I, h2I, h2p, h3gt, h3m, ⟨v4, hv4p, _, hv4e⟩, ⟨v45, hv45p, hv45e⟩⟩ :=
        theta_im one_pos
      obtain ⟨_, h3_5, h2_5, h2_5p, h3_5gt, _, _, _⟩ :=
        theta_im (show (0 : ℝ) < 5 by norm_num)
      obtain ⟨hr_f, h3_f, _, _, h3_fgt, h3_fm, _, _⟩ :=
        theta_im (show (0 : ℝ) < 1 / 5 by norm_num)
      simp only [ofReal_one, one_mul, ofReal_ofNat] at h3I h2I hv4e hv45e h3_5 h2_5
      have hq5I : exp (↑Real.pi * I * I) ^ 5 = exp (↑Real.pi * I * (5 * I)) := by
        rw [← exp_nat_mul]; congr 1; push_cast; ring
      have hr5_eq : Real.exp (-Real.pi * 1) ^ 5 = Real.exp (-Real.pi * 5) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h5diff_pos : 0 < 5 * t3R (Real.exp (-Real.pi * 5)) ^ 2 -
          t3R (Real.exp (-Real.pi * 1)) ^ 2 := by
        have h5I_im : 0 < (5 * I : ℂ).im := by simp only [mul_I_im, re_ofNat]; norm_num
        have hs3 := (theta_S h5I_im).1
        have hinv5 : (-1 : ℂ) / (5 * I) = ((1 / 5 : ℝ) : ℂ) * I := by
          have hI0 : (I : ℂ) ≠ 0 := I_ne_zero; push_cast; field_simp [hI0]; exact I_sq.symm
        have hsq5 : ((-I * (5 * I)) ^ ((1 : ℂ) / 2)) ^ 2 = (5 : ℂ) := by
          rw [← cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by norm_num, cpow_one]
          linear_combination -5 * (I_sq : I ^ 2 = -1)
        have hs3_sq := congrArg (· ^ 2) hs3; rw [mul_pow, hsq5, hinv5, h3_f, h3_5] at hs3_sq
        have hreal1 : t3R (Real.exp (-Real.pi * (1 / 5))) ^ 2 =
            5 * t3R (Real.exp (-Real.pi * 5)) ^ 2 := by exact_mod_cast hs3_sq
        have hrf5 : Real.exp (-Real.pi * (1 / 5)) ^ 5 = Real.exp (-Real.pi * 1) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hlt_sq : t3R (Real.exp (-Real.pi * 1)) ^ 2 <
            t3R (Real.exp (-Real.pi * (1 / 5))) ^ 2 := by
          rw [← hrf5]; exact pow_lt_pow_left₀ h3_fm (by linarith [h3gt, hrf5 ▸ h3gt]) (by omega)
        linarith
      have hnum_pos : 0 < t2R 1 * v4 * (t3R (Real.exp (-Real.pi * 1)) ^ 2 -
            t3R (Real.exp (-Real.pi * 5)) ^ 2) := by
        refine mul_pos (mul_pos h2p hv4p) ?_
        rw [← hr5_eq]
        exact sub_pos.mpr (pow_lt_pow_left₀ h3m (by linarith [hr5_eq ▸ h3_5gt]) (by omega))
      have hden_pos : 0 < t2R 5 * v45 * (5 * t3R (Real.exp (-Real.pi * 5)) ^ 2 -
            t3R (Real.exp (-Real.pi * 1)) ^ 2) :=
        mul_pos (mul_pos h2_5p hv45p) h5diff_pos
      let gr : ℝ := (t2R 1 * v4 * (t3R (Real.exp (-Real.pi * 1)) ^ 2 -
            t3R (Real.exp (-Real.pi * 5)) ^ 2)) /
        (t2R 5 * v45 * (5 * t3R (Real.exp (-Real.pi * 5)) ^ 2 -
            t3R (Real.exp (-Real.pi * 1)) ^ 2))
      have hgr_pos : 0 < gr := div_pos hnum_pos hden_pos
      have hgI_cast : g I = (gr : ℂ) := by
        dsimp only [g, gr]; rw [hq5I, h2I, hv4e, h3I, h3_5, h2_5, hv45e]; push_cast; rfl
      have hgr6 : gr ^ 6 = 1 := by
        have := hg_pow6 I (by simp only [I_im, zero_lt_one])
        rw [hgI_cast] at this; exact_mod_cast this
      have hgr1 : gr = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [pow_lt_one₀ hgr_pos.le hlt (by omega : 6 ≠ 0)]
        · linarith [one_lt_pow₀ hgt (by omega : 6 ≠ 0)]
      rw [hgI_cast, hgr1, ofReal_one]
    intro σ hσ
    have hgeq : g σ = 1 := by
      let γ : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * I + (s : ℂ) * σ
      have hγ_im : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (γ s).im := by
        intro s hs; dsimp only [γ]
        simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero,
          zero_mul]
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · simp only [sub_zero, zero_mul, add_zero, zero_lt_one]
        · nlinarith [hs.2]
      have hγ_cont : Continuous γ :=
        ((continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
          ((continuous_ofReal.comp continuous_id).mul continuous_const)
      have hloc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ u in 𝓝[Set.Icc 0 1] s, g (γ u) = g (γ s) :=
        fun s hs =>
          nhdsWithin_le_nhds (hγ_cont.continuousAt.eventually (hg_loc_const _ (hγ_im s hs)))
      have hU_open : IsOpen {s : Set.Icc (0 : ℝ) 1 | g (γ s.1) = g (γ 0)} := by
        rw [isOpen_iff_eventually]
        intro ⟨s, hs⟩ hgs; have := hloc s hs; rw [eventually_nhdsWithin_iff] at this
        exact (continuous_subtype_val.continuousAt.eventually this).mono fun ⟨u, hu⟩ h =>
          (h hu).trans hgs
      have hV_open : IsOpen {s : Set.Icc (0 : ℝ) 1 | g (γ s.1) ≠ g (γ 0)} := by
        rw [isOpen_iff_eventually]
        intro ⟨s, hs⟩ hgs; have := hloc s hs; rw [eventually_nhdsWithin_iff] at this
        exact (continuous_subtype_val.continuousAt.eventually this).mono fun ⟨u, hu⟩ h heq =>
          hgs ((h hu).symm.trans heq)
      have hconn : IsPreconnected (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := by
        have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
          Subtype.connectedSpace (isConnected_Icc zero_le_one)
        exact isPreconnected_univ
      have hsub := hconn _ _ hU_open hV_open
        (fun x _ => by
          by_cases h : g (γ x.1) = g (γ 0)
          · exact Set.mem_union_left _ h
          · exact Set.mem_union_right _ h)
        ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, Set.mem_univ _, rfl⟩
      have hnoV : ¬(Set.univ ∩ {s : Set.Icc (0 : ℝ) 1 | g (γ s.1) ≠ g (γ 0)}).Nonempty := by
        rintro ⟨x, _, hx⟩
        have : x ∈ {s : Set.Icc (0 : ℝ) 1 | g (γ s.1) = g (γ 0)} ∩
            {s : Set.Icc (0 : ℝ) 1 | g (γ s.1) ≠ g (γ 0)} := by
          obtain ⟨y, _, hy1, hy2⟩ := hsub ⟨x, Set.mem_univ _, hx⟩
          exact False.elim (hy2 hy1)
        exact this.2 this.1
      have h1_eq : g (γ 1) = g (γ 0) := by
        by_contra hne
        exact hnoV ⟨⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, Set.mem_univ _, hne⟩
      have hγ0 : γ 0 = I := by dsimp only [γ]; push_cast; ring
      have hγ1 : γ 1 = σ := by dsimp only [γ]; push_cast; ring
      rw [hγ1, hγ0, hgI] at h1_eq; exact h1_eq
    exact (div_eq_one_iff_eq (hden_ne σ hσ)).mp hgeq
  exact ⟨hnonvan σ hσ, hberndt σ hσ, hm1_tau σ hσ⟩

/-- Berndt's degree-5 theta identity (Entry 13), the degree-5 multiplier equation, and the
exact degree-5 Bring-Legendre modular invariant identities on the entire upper half-plane (both for
`ϑ_3` and, under the half-period shift `τ ↦ τ + 5`, for `ϑ_4`, plus the dual `θ_2` identity). -/
theorem level5_berndt_and_bring_legendre (τ : ℂ) (hτ : 0 < τ.im) :
    let q := Complex.exp (Real.pi * Complex.I * τ); let a2 := theta2Tau τ
    let a3 := theta3 q; let a4 := theta4 q; let b2 := theta2Tau (5 * τ); let b3 := theta3 (q ^ 5)
    let b4 := theta4 (q ^ 5); let m := a3 ^ 2 / b3 ^ 2; let lam := modularLambda τ
    a3 ^ 2 ≠ b3 ^ 2 ∧ 5 * b3 ^ 2 ≠ a3 ^ 2 ∧
      a2 * a4 * (a3 ^ 2 - b3 ^ 2) = b2 * b4 * (5 * b3 ^ 2 - a3 ^ 2) ∧
      256 * lam * (1 - lam) = (m - 1) * (5 - m) ^ 5 / m ^ 5 ∧
      level5Hauptmodul τ ≠ 0 ∧
      16 * (2 * lam - 1) ^ 4 / (lam * (1 - lam)) = fiedlerInvariant (level5Hauptmodul τ) ∧
      level5Hauptmodul (τ + 5) ≠ 0 ∧
      16 * (1 + lam) ^ 4 / (lam * (1 - lam) ^ 2) =
        -fiedlerInvariant (level5Hauptmodul (τ + 5)) := by
  have hnonvan := fun σ (hσ : 0 < σ.im) => (l5_berndt σ hσ).1
  have hberndt := fun σ (hσ : 0 < σ.im) => (l5_berndt σ hσ).2.1
  have hm1_tau := fun σ (hσ : 0 < σ.im) => (l5_berndt σ hσ).2.2
  have hmult_and_inv : ∀ σ : ℂ, 0 < σ.im →
      let qs := exp (↑Real.pi * I * σ); let ms := theta3 qs ^ 2 / theta3 (qs ^ 5) ^ 2
      let ls := modularLambda σ
      256 * ls * (1 - ls) = (ms - 1) * (5 - ms) ^ 5 / ms ^ 5 ∧ level5Hauptmodul σ ≠ 0 ∧
        16 * (2 * ls - 1) ^ 4 / (ls * (1 - ls)) = fiedlerInvariant (level5Hauptmodul σ) := by
    intro σ hσ qs ms ls; have hqs : ‖qs‖ < 1 := nq_lt1 hσ
    have hqs5 : ‖qs ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqs (by omega)
    have ha3 := t3_ne0 hqs; have hb3 := t3_ne0 hqs5
    have ha2 := t2T_ne0 hσ; have ha4 := t4_ne0 hqs
    obtain ⟨hne1, hne5⟩ := hnonvan σ hσ
    have hb5_eq : theta2Tau (5 * σ) * theta4 (qs ^ 5) =
        theta2Tau σ * theta4 qs * (theta3 qs ^ 2 - theta3 (qs ^ 5) ^ 2) /
          (5 * theta3 (qs ^ 5) ^ 2 - theta3 qs ^ 2) :=
      eq_div_of_mul_eq (sub_ne_zero.mpr hne5) (hberndt σ hσ).symm
    have hm1s := hm1_tau σ hσ
    change _ = 256 * _ * (theta2Tau (5 * σ) * theta4 (qs ^ 5)) ^ 5 at hm1s
    rw [hb5_eq] at hm1s
    have hcancel : (theta3 qs ^ 2 - theta3 (qs ^ 5) ^ 2) *
        (5 * theta3 (qs ^ 5) ^ 2 - theta3 qs ^ 2) ^ 5 =
        256 * (theta3 qs * theta3 (qs ^ 5)) ^ 2 * (theta2Tau σ * theta4 qs) ^ 4 := by
      have hd5 : 5 * theta3 (qs ^ 5) ^ 2 - theta3 qs ^ 2 ≠ 0 := sub_ne_zero.mpr hne5
      have hd1 : theta3 qs ^ 2 - theta3 (qs ^ 5) ^ 2 ≠ 0 := sub_ne_zero.mpr hne1
      have ha24 : theta2Tau σ * theta4 qs ≠ 0 := mul_ne_zero ha2 ha4
      apply mul_left_cancel₀ (mul_ne_zero ha24 (pow_ne_zero 5 hd1))
      have hclr : 256 * (theta3 qs * theta3 (qs ^ 5)) ^ 2 *
          (theta2Tau σ * theta4 qs * (theta3 qs ^ 2 - theta3 (qs ^ 5) ^ 2) /
            (5 * theta3 (qs ^ 5) ^ 2 - theta3 qs ^ 2)) ^ 5 *
          (5 * theta3 (qs ^ 5) ^ 2 - theta3 qs ^ 2) ^ 5 =
          256 * (theta3 qs * theta3 (qs ^ 5)) ^ 2 *
            (theta2Tau σ * theta4 qs * (theta3 qs ^ 2 - theta3 (qs ^ 5) ^ 2)) ^ 5 := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 5 hd5)]
      have hmul5 := congrArg (· * (5 * theta3 (qs ^ 5) ^ 2 - theta3 qs ^ 2) ^ 5) hm1s
      rw [hclr] at hmul5; linear_combination hmul5
    obtain ⟨h1ls, hls0, hls1, _, _, _⟩ := mlam_p hσ
    have hmult : 256 * ls * (1 - ls) = (ms - 1) * (5 - ms) ^ 5 / ms ^ 5 := by
      dsimp only [ls, ms]; rw [h1ls, modularLambda]
      have ha32 : theta3 qs ^ 2 ≠ 0 := pow_ne_zero 2 ha3
      have hb32 : theta3 (qs ^ 5) ^ 2 ≠ 0 := pow_ne_zero 2 hb3
      have ha34 : theta3 qs ^ 4 ≠ 0 := pow_ne_zero 4 ha3
      have hlhs : 256 * (theta2Tau σ ^ 4 / theta3 qs ^ 4) * (theta4 qs ^ 4 / theta3 qs ^ 4) =
          256 * (theta2Tau σ * theta4 qs) ^ 4 / theta3 qs ^ 8 := by
        field_simp [ha34]
      have hrhs : (theta3 qs ^ 2 / theta3 (qs ^ 5) ^ 2 - 1) *
          (5 - theta3 qs ^ 2 / theta3 (qs ^ 5) ^ 2) ^ 5 /
          (theta3 qs ^ 2 / theta3 (qs ^ 5) ^ 2) ^ 5 =
          (theta3 qs ^ 2 - theta3 (qs ^ 5) ^ 2) * (5 * theta3 (qs ^ 5) ^ 2 - theta3 qs ^ 2) ^ 5 /
            (theta3 qs ^ 10 * theta3 (qs ^ 5) ^ 2) := by
        field_simp [ha32, hb32]
      rw [hlhs, hrhs, hcancel]; field_simp [ha3, hb3]
    have hms0 : ms ≠ 0 := div_ne_zero (pow_ne_zero 2 ha3) (pow_ne_zero 2 hb3)
    have hms1 : ms - 1 ≠ 0 := by
      dsimp only [ms]; rw [div_sub_one (pow_ne_zero 2 hb3)]
      exact div_ne_zero (sub_ne_zero.mpr hne1) (pow_ne_zero 2 hb3)
    have h5ms : 5 - ms ≠ 0 := by
      dsimp only [ms]; rw [sub_div' (pow_ne_zero 2 hb3)]
      exact div_ne_zero (sub_ne_zero.mpr hne5) (pow_ne_zero 2 hb3)
    have hA_ne : level5Hauptmodul σ ≠ 0 := by
      rw [level5Hauptmodul]
      exact div_ne_zero (mul_ne_zero (by norm_num) hms1) (mul_ne_zero hms0 h5ms)
    have hinv : 16 * (2 * ls - 1) ^ 4 / (ls * (1 - ls)) =
        fiedlerInvariant (level5Hauptmodul σ) := by
      have hll : ls * (1 - ls) = (ms - 1) * (5 - ms) ^ 5 / (256 * ms ^ 5) := by
        have : 256 * (ls * (1 - ls)) = (ms - 1) * (5 - ms) ^ 5 / ms ^ 5 := by
          linear_combination hmult
        rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 5 hms0))]
        have h2 := congrArg (· * ms ^ 5) this
        rw [div_mul_cancel₀ _ (pow_ne_zero 5 hms0)] at h2; linear_combination h2
      have h2l : (2 * ls - 1) ^ 4 = ((1 - 4 * (ls * (1 - ls))) ^ 2) := by ring
      have hll_ne : ls * (1 - ls) ≠ 0 := mul_ne_zero hls0 (sub_ne_zero.mpr hls1.symm)
      rw [h2l, hll, fiedlerInvariant, show level5Hauptmodul σ = 25 * (ms - 1) / (ms * (5 - ms))
        from rfl]
      field_simp [hms0, hms1, h5ms]; ring
    exact ⟨hmult, hA_ne, hinv⟩
  obtain ⟨h1, h2⟩ := hnonvan τ hτ
  obtain ⟨hmult, hA0, hinv⟩ := hmult_and_inv τ hτ
  have hτ5 : 0 < (τ + 5).im := by simp only [add_im, im_ofNat, add_zero]; exact hτ
  obtain ⟨_, hA5_0, hinv5⟩ := hmult_and_inv (τ + 5) hτ5
  obtain ⟨_, hlam0, hlam1, _, hT1, hT2⟩ := mlam_p hτ
  have hlam5 : modularLambda (τ + 5) = modularLambda τ / (modularLambda τ - 1) := by
    have hτ1 : 0 < (τ + 1).im := by simp only [add_im, one_im, add_zero]; exact hτ
    have hτ3 : 0 < (τ + 3).im := by simp only [add_im, im_ofNat, add_zero]; exact hτ
    rw [show τ + 5 = (τ + 3) + 2 by ring, (mlam_p hτ3).2.2.2.2.2,
      show τ + 3 = (τ + 1) + 2 by ring, (mlam_p hτ1).2.2.2.2.2, hT1]
  have hshift_alg : 16 * (1 + modularLambda τ) ^ 4 /
      (modularLambda τ * (1 - modularLambda τ) ^ 2) =
      -(16 * (2 * modularLambda (τ + 5) - 1) ^ 4 /
        (modularLambda (τ + 5) * (1 - modularLambda (τ + 5)))) := by
    rw [hlam5]; have hm1_ne : modularLambda τ - 1 ≠ 0 := sub_ne_zero.mpr hlam1
    have h1m_ne : 1 - modularLambda τ ≠ 0 := sub_ne_zero.mpr hlam1.symm
    field_simp [hlam0, hm1_ne, h1m_ne]; ring
  exact ⟨h1, h2, hberndt τ hτ, hmult, hA0, hinv, hA5_0, by rw [hshift_alg, hinv5]⟩
private lemma l5_t2_s6 {τ' : ℂ} (hτ' : 0 < τ'.im) :
    let q' := exp (↑Real.pi * I * τ'); let b2 := theta2Tau τ'; let d2 := theta2Tau (5 * τ')
    0 < (5 * τ').im ∧
      theta3 q' * theta4 q' * (b2 ^ 2 - d2 ^ 2) =
        -(theta3 (q' ^ 5) * theta4 (q' ^ 5) * (5 * d2 ^ 2 - b2 ^ 2)) ∧
      theta3 q' * theta4 q' * (b2 ^ 2 - d2 ^ 2) ^ 6 =
        256 * (b2 * d2) ^ 2 * (theta3 (q' ^ 5) * theta4 (q' ^ 5)) ^ 5 := by
  intro q' b2 d2
  have h5τ' : 0 < (5 * τ').im := by
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; linarith
  let σ : ℂ := -1 / (5 * τ'); have hσ : 0 < σ.im := n1_im h5τ'
  have hσ1 : 0 < (σ + 1).im := by simp only [add_im, one_im, add_zero]; exact hσ
  have h5σ : 5 * σ = -1 / τ' := by
    dsimp only [σ]
    have hne : τ' ≠ 0 := fun h => by simp only [h, zero_im, lt_self_iff_false] at hτ'
    field_simp [hne]
  have hinv_σ : -1 / σ = 5 * τ' := by
    dsimp only [σ]
    have hne : τ' ≠ 0 := fun h => by simp only [h, zero_im, lt_self_iff_false] at hτ'
    field_simp [hne]
  have hinv_5σ : -1 / (5 * σ) = τ' := by
    rw [h5σ]; have hne : τ' ≠ 0 := fun h => by simp only [h, zero_im, lt_self_iff_false] at hτ'
    field_simp [hne]
  have hq_s1 : exp (↑Real.pi * I * (σ + 1)) = -exp (↑Real.pi * I * σ) := by
    simpa only [mul_zero, zero_add, Int.cast_one] using exp_pi_I_add_odd σ 0
  have hq5_s1 : exp (↑Real.pi * I * (σ + 1)) ^ 5 = -exp (↑Real.pi * I * (5 * σ)) := by
    rw [hq_s1, show (-exp (↑Real.pi * I * σ)) ^ 5 = -(exp (↑Real.pi * I * σ) ^ 5)
      by ring, ← exp_nat_mul]
    congr 2; push_cast; ring
  have h2_shift : ∀ z : ℂ, ∀ k : ℕ, theta2Tau (z + (2 * k + 1 : ℕ)) =
        exp (↑Real.pi * I * (2 * k + 1 : ℕ) / 4) * theta2Tau z := by
    intro z k; rw [theta2Tau, theta2Tau, theta2Quarter, theta2Quarter]
    have hexp : exp (↑Real.pi * I * (z + (2 * k + 1 : ℕ)) / 4) =
        exp (↑Real.pi * I * (2 * k + 1 : ℕ) / 4) * exp (↑Real.pi * I * z / 4) := by
      rw [← exp_add]; congr 1; ring
    have he4 : exp (↑Real.pi * I * (2 * k + 1 : ℕ) / 4) ^ 4 = -1 := by
      rw [← exp_nat_mul, show ((4 : ℕ) : ℂ) * (↑Real.pi * I * (2 * k + 1 : ℕ) / 4) =
          ↑Real.pi * I * ((2 * (k : ℤ) + 1 : ℤ) : ℂ) by push_cast; ring,
        show ↑Real.pi * I * ((2 * (k : ℤ) + 1 : ℤ) : ℂ) =
          ((k : ℤ) : ℂ) * (2 * ↑Real.pi * I) + ↑Real.pi * I by push_cast; ring,
        exp_add, exp_int_mul, exp_two_pi_mul_I, one_zpow, one_mul,
        exp_pi_mul_I]
    have hser : ∑' n : ℕ, exp (↑Real.pi * I * (z + (2 * k + 1 : ℕ)) / 4) ^ (4 * (n * (n + 1))) =
        ∑' n : ℕ, exp (↑Real.pi * I * z / 4) ^ (4 * (n * (n + 1))) :=
      tsum_congr fun n => by
        rw [hexp, mul_pow, pow_mul, he4, (Nat.even_mul_succ_self n).neg_one_pow, one_mul]
    rw [hser, hexp]; ring
  have hberndt_s1 := (level5_berndt_and_bring_legendre (σ + 1) hσ1).2.2.1
  have hmult_s1 := (level5_berndt_and_bring_legendre (σ + 1) hσ1).2.2.2.1
  have h2_1 : theta2Tau (σ + 1) = exp (↑Real.pi * I / 4) * theta2Tau σ := by
    simpa only [Nat.mul_zero, Nat.zero_add, Nat.cast_one, mul_one] using h2_shift σ 0
  have h2_5 : theta2Tau (5 * (σ + 1)) = -exp (↑Real.pi * I / 4) * theta2Tau (5 * σ) := by
    rw [show 5 * (σ + 1) = 5 * σ + ((2 * 2 + 1 : ℕ) : ℂ) by push_cast; ring, h2_shift (5 * σ) 2]
    have hph : exp (↑Real.pi * I * ((2 * 2 + 1 : ℕ) : ℂ) / 4) = -exp (↑Real.pi * I / 4) := by
      rw [show ↑Real.pi * I * ((2 * 2 + 1 : ℕ) : ℂ) / 4 = ↑Real.pi * I + ↑Real.pi * I / 4 by
        push_cast; ring, exp_add, exp_pi_mul_I, neg_one_mul]
    rw [hph]
  rw [hq5_s1, hq_s1, t3_ng, theta4_neg, t3_ng, theta4_neg, h2_1, h2_5] at hberndt_s1
  obtain ⟨hs3_1, hs2_1, hs4_1⟩ := theta_S hτ'
  obtain ⟨hs3_5, hs2_5, hs4_5⟩ := theta_S h5τ'
  have hσ_eq : -1 / (5 * τ') = σ := rfl; have h5σ_eq : -1 / τ' = 5 * σ := h5σ.symm
  rw [hσ_eq] at hs3_5 hs2_5 hs4_5
  rw [h5σ_eq] at hs3_1 hs2_1 hs4_1
  let m2 := b2 ^ 2 / d2 ^ 2; have _ : q' = exp (↑Real.pi * I * τ') := rfl
  have hq5' : exp (↑Real.pi * I * (5 * τ')) = q' ^ 5 := by
    dsimp only [q']; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hberndt_2 : theta3 q' * theta4 q' * (b2 ^ 2 - d2 ^ 2) =
      -(theta3 (q' ^ 5) * theta4 (q' ^ 5) * (5 * d2 ^ 2 - b2 ^ 2)) := by
    rw [hs3_5, hs2_5, hs4_5, hs3_1, hs2_1, hs4_1, hq5'] at hberndt_s1
    set s1 := (-I * τ') ^ ((1 : ℂ) / 2)
    set s5 := (-I * (5 * τ')) ^ ((1 : ℂ) / 2)
    have hs1_sq : s1 ^ 2 = -I * τ' := by
      dsimp only [s1]; rw [← cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by norm_num, cpow_one]
    have hs5_sq : s5 ^ 2 = 5 * (-I * τ') := by
      dsimp only [s5]; rw [← cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by norm_num, cpow_one]
      ring
    have hw_ne : -I * τ' ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
      (fun h => by simp only [h, zero_im, lt_self_iff_false] at hτ')
    have hfac_ne : exp (↑Real.pi * I / 4) * (5 * (-I * τ') ^ 2) ≠ 0 :=
      mul_ne_zero (exp_ne_zero _) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw_ne))
    apply mul_left_cancel₀ hfac_ne
    have hrew_l : exp (↑Real.pi * I / 4) * s5 * theta4 (q' ^ 5) * (s5 * theta3 (q' ^ 5)) *
        ((s5 * d2) ^ 2 - (s1 * b2) ^ 2) =
        exp (↑Real.pi * I / 4) * (5 * (-I * τ') ^ 2) *
          (theta3 (q' ^ 5) * theta4 (q' ^ 5) * (5 * d2 ^ 2 - b2 ^ 2)) := by
      calc exp (↑Real.pi * I / 4) * s5 * theta4 (q' ^ 5) * (s5 * theta3 (q' ^ 5)) *
              ((s5 * d2) ^ 2 - (s1 * b2) ^ 2)
          = exp (↑Real.pi * I / 4) * s5 ^ 2 * (theta3 (q' ^ 5) * theta4 (q' ^ 5)) *
              (s5 ^ 2 * d2 ^ 2 - s1 ^ 2 * b2 ^ 2) := by ring
        _ = _ := by rw [hs1_sq, hs5_sq]; ring
    have hrew_r : -exp (↑Real.pi * I / 4) * (s1 * theta4 q') * (s1 * theta3 q') *
        (5 * (s1 * b2) ^ 2 - (s5 * d2) ^ 2) =
        -(exp (↑Real.pi * I / 4) * (5 * (-I * τ') ^ 2) *
          (theta3 q' * theta4 q' * (b2 ^ 2 - d2 ^ 2))) := by
      calc -exp (↑Real.pi * I / 4) * (s1 * theta4 q') * (s1 * theta3 q') *
              (5 * (s1 * b2) ^ 2 - (s5 * d2) ^ 2)
          = -exp (↑Real.pi * I / 4) * s1 ^ 2 * (theta3 q' * theta4 q') *
              (5 * s1 ^ 2 * b2 ^ 2 - s5 ^ 2 * d2 ^ 2) := by ring
        _ = _ := by rw [hs1_sq, hs5_sq]; ring
    dsimp only [b2, d2] at hrew_l hrew_r ⊢; simp only [← mul_assoc] at hrew_l hrew_r hberndt_s1
    rw [hrew_l, hrew_r] at hberndt_s1; linear_combination hberndt_s1
  have hsextic_2 : theta3 q' * theta4 q' * (b2 ^ 2 - d2 ^ 2) ^ 6 =
      256 * (b2 * d2) ^ 2 * (theta3 (q' ^ 5) * theta4 (q' ^ 5)) ^ 5 := by
    let t := exp (↑Real.pi * I * τ' / 20)
    have ht : ‖t‖ < 1 := by
      simpa only [ofReal_ofNat] using
        ne_lt1 hτ' (d := (20 : ℝ)) (by norm_num)
    have ht5_eq : t ^ 5 = exp (↑Real.pi * I * τ' / 4) := by
      dsimp only [t]; rw [← exp_nat_mul]; congr 1; push_cast; ring
    have ht20_eq : t ^ 20 = q' := by
      dsimp only [t, q']; rw [← exp_nat_mul]; congr 1; push_cast; ring
    have ht25_eq : t ^ 25 = exp (↑Real.pi * I * (5 * τ') / 4) := by
      dsimp only [t]; rw [← exp_nat_mul]; congr 1; push_cast; ring
    have hq'0 : q' ≠ 0 := exp_ne_zero _; have hq' : ‖q'‖ < 1 := nq_lt1 hτ'
    have hq'5 : ‖q' ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq' (by omega)
    have hjtp1 : (∑' k : ℤ, q' ^ (5 * k ^ 2 + k)) =
        (∏' m : ℕ, (1 - q' ^ (10 * m + 10))) * (∏' m : ℕ, (1 + q' ^ (10 * m + 6))) *
          (∏' m : ℕ, (1 + q' ^ (10 * m + 4))) := by
      have h := jacobi_triple_product (q' ^ 5) q' hq'5 hq'0
      have hser : (∑' k : ℤ, q' ^ k * (q' ^ 5) ^ (k ^ 2)) = ∑' k : ℤ, q' ^ (5 * k ^ 2 + k) :=
        tsum_congr fun k => by
          rw [← zpow_natCast q' 5, ← zpow_mul, ← zpow_add₀ hq'0]; congr 1; push_cast; ring
      have hfac : ∀ m : ℕ, (1 - (q' ^ 5) ^ (2 * m + 2)) * (1 + q' * (q' ^ 5) ^ (2 * m + 1)) *
            (1 + q'⁻¹ * (q' ^ 5) ^ (2 * m + 1)) =
          (1 - q' ^ (10 * m + 10)) * (1 + q' ^ (10 * m + 6)) *
            (1 + q' ^ (10 * m + 4)) := fun m => by
        simp only [← pow_mul]
        rw [show q' * q' ^ (5 * (2 * m + 1)) = q' ^ (10 * m + 6) by
            rw [← pow_succ']; congr 1; omega,
          show q'⁻¹ * q' ^ (5 * (2 * m + 1)) = q' ^ (10 * m + 4) by
            rw [show 5 * (2 * m + 1) = 1 + (10 * m + 4) by omega, pow_add, pow_one,
              inv_mul_cancel_left₀ hq'0],
          show 5 * (2 * m + 2) = 10 * m + 10 by omega]
      rw [← hser, ← h.tprod_eq, tprod_congr hfac,
        (((ms_q hq' 10 10 (by omega)).hasProd.mul
          (ma_q hq' 10 6 (by omega)).hasProd).mul
          (ma_q hq' 10 4 (by omega)).hasProd).tprod_eq]
    have hjtp3 : (∑' k : ℤ, q' ^ (5 * k ^ 2 + 3 * k)) =
        (∏' m : ℕ, (1 - q' ^ (10 * m + 10))) * (∏' m : ℕ, (1 + q' ^ (10 * m + 8))) *
          (∏' m : ℕ, (1 + q' ^ (10 * m + 2))) := by
      have h := jacobi_triple_product (q' ^ 5) (q' ^ 3) hq'5 (pow_ne_zero 3 hq'0)
      have hser : (∑' k : ℤ, (q' ^ 3) ^ k * (q' ^ 5) ^ (k ^ 2)) =
          ∑' k : ℤ, q' ^ (5 * k ^ 2 + 3 * k) :=
        tsum_congr fun k => by
          rw [← zpow_natCast q' 3, ← zpow_natCast q' 5, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq'0]
          congr 1; push_cast; ring
      have hfac : ∀ m : ℕ, (1 - (q' ^ 5) ^ (2 * m + 2)) * (1 + q' ^ 3 * (q' ^ 5) ^ (2 * m + 1)) *
            (1 + (q' ^ 3)⁻¹ * (q' ^ 5) ^ (2 * m + 1)) =
          (1 - q' ^ (10 * m + 10)) * (1 + q' ^ (10 * m + 8)) *
            (1 + q' ^ (10 * m + 2)) := fun m => by
        simp only [← pow_mul]
        rw [show q' ^ 3 * q' ^ (5 * (2 * m + 1)) = q' ^ (10 * m + 8) by
            rw [← pow_add]; congr 1; omega,
          show (q' ^ 3)⁻¹ * q' ^ (5 * (2 * m + 1)) = q' ^ (10 * m + 2) by
            rw [show 5 * (2 * m + 1) = 3 + (10 * m + 2) by omega, pow_add,
              inv_mul_cancel_left₀ (pow_ne_zero 3 hq'0)],
          show 5 * (2 * m + 2) = 10 * m + 10 by omega]
      rw [← hser, ← h.tprod_eq, tprod_congr hfac,
        (((ms_q hq' 10 10 (by omega)).hasProd.mul
          (ma_q hq' 10 8 (by omega)).hasProd).mul
          (ma_q hq' 10 2 (by omega)).hasProd).tprod_eq]
    have hdiff2 : (b2 ^ 2 - d2 ^ 2) * (∏' m : ℕ, (1 + (q' ^ 5) ^ (2 * m + 2))) =
        4 * t ^ 10 * (∏' m : ℕ, (1 - (q' ^ 5) ^ (2 * m + 2))) ^ 2 *
          (∏' k : ℕ, (1 + q' ^ (2 * k + 2))) := by
      have huv := rUV2 ht
      rw [rU2, rV2, ht20_eq, ht5_eq, ht25_eq, ← theta2Tau, ← theta2Tau] at huv
      have hmv : b2 ^ 2 - d2 ^ 2 = 4 * t ^ 10 *
          (∑' k : ℤ, q' ^ (5 * k ^ 2 + k)) * (∑' k : ℤ, q' ^ (5 * k ^ 2 + 3 * k)) := by
        dsimp only [b2, d2]; rw [← huv]
        generalize (∑' k : ℤ, q' ^ (5 * k ^ 2 + k)) = X, (∑' k : ℤ, q' ^ (5 * k ^ 2 + 3 * k)) = Y
        ring
      have hfive := tp_5s (s := 1) hq' 2 2 (by omega)
      rw [Fin.prod_univ_five] at hfive
      simp only [one_mul, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
        show 5 * 2 = 10 by omega, show 2 * 0 + 2 = 2 by omega, show 2 * 1 + 2 = 4 by omega,
        show 2 * 2 + 2 = 6 by omega, show 2 * 3 + 2 = 8 by omega,
        show 2 * 4 + 2 = 10 by omega] at hfive
      have he5 : (∏' m : ℕ, (1 - (q' ^ 5) ^ (2 * m + 2))) = ∏' m : ℕ, (1 - q' ^ (10 * m + 10)) :=
        tprod_congr fun m => by rw [← pow_mul, show 5 * (2 * m + 2) = 10 * m + 10 by omega]
      have hp5 : (∏' m : ℕ, (1 + (q' ^ 5) ^ (2 * m + 2))) = ∏' m : ℕ, (1 + q' ^ (10 * m + 10)) :=
        tprod_congr fun m => by rw [← pow_mul, show 5 * (2 * m + 2) = 10 * m + 10 by omega]
      rw [hmv, hjtp1, hjtp3, he5, hp5, ← hfive]
      generalize (∏' m : ℕ, (1 - q' ^ (10 * m + 10))) = P10,
        (∏' m : ℕ, (1 + q' ^ (10 * m + 2))) = Q2, (∏' m : ℕ, (1 + q' ^ (10 * m + 4))) = Q4,
        (∏' m : ℕ, (1 + q' ^ (10 * m + 6))) = Q6, (∏' m : ℕ, (1 + q' ^ (10 * m + 8))) = Q8,
        (∏' m : ℕ, (1 + q' ^ (10 * m + 10))) = Q10
      ring
    have h34_prod : ∀ w : ℂ, ‖w‖ < 1 →
        theta3 w * theta4 w * (∏' k : ℕ, (1 + w ^ (2 * k + 2))) ^ 2 =
          (∏' k : ℕ, (1 - w ^ (2 * k + 2))) ^ 2 := fun w hw => by
      rw [t3_pr hw, t4_pr hw]; have he := eul_od hw
      set Ew := ∏' k : ℕ, (1 - w ^ (2 * k + 2))
      set Ow := ∏' k : ℕ, (1 + w ^ (2 * k + 1))
      set Mw := ∏' k : ℕ, (1 - w ^ (2 * k + 1))
      set Pw := ∏' k : ℕ, (1 + w ^ (2 * k + 2))
      calc Ew * Ow ^ 2 * (Ew * Mw ^ 2) * Pw ^ 2 = Ew ^ 2 * (Mw * Pw * Ow) ^ 2 := by ring
        _ = Ew ^ 2 := by rw [he, one_pow, mul_one]
    set E1 := ∏' k : ℕ, (1 - q' ^ (2 * k + 2))
    set P1 := ∏' k : ℕ, (1 + q' ^ (2 * k + 2))
    set E5 := ∏' m : ℕ, (1 - (q' ^ 5) ^ (2 * m + 2))
    set P5 := ∏' m : ℕ, (1 + (q' ^ 5) ^ (2 * m + 2))
    have hP1_ne : P1 ≠ 0 := tp_add_ne0 hq' 2 2 (by omega) (by omega)
    have hP5_ne : P5 ≠ 0 := tp_add_ne0 hq'5 2 2 (by omega) (by omega)
    have ht5n : ‖t ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by omega)
    have ht25n : ‖t ^ 25‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by omega)
    have hb2p : b2 = 2 * t ^ 5 * (E1 * P1 ^ 2) := by
      dsimp only [b2]; rw [theta2Tau, ← ht5_eq, t2Q_pr ht5n,
        show (t ^ 5) ^ 4 = q' by rw [← ht20_eq]; ring]
    have hd2p : d2 = 2 * t ^ 25 * (E5 * P5 ^ 2) := by
      dsimp only [d2]; rw [theta2Tau, ← ht25_eq, t2Q_pr ht25n,
        show (t ^ 25) ^ 4 = q' ^ 5 by rw [← ht20_eq]; ring]
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hP1_ne) (pow_ne_zero 10 hP5_ne))
    calc theta3 q' * theta4 q' * (b2 ^ 2 - d2 ^ 2) ^ 6 * (P1 ^ 2 * P5 ^ 10)
        = (theta3 q' * theta4 q' * P1 ^ 2) * ((b2 ^ 2 - d2 ^ 2) * P5) ^ 6 * P5 ^ 4 := by ring
      _ = E1 ^ 2 * (4 * t ^ 10 * E5 ^ 2 * P1) ^ 6 * P5 ^ 4 := by rw [h34_prod q' hq', hdiff2]
      _ = 256 * (2 * t ^ 5 * (E1 * P1 ^ 2) * (2 * t ^ 25 * (E5 * P5 ^ 2))) ^ 2 *
            (E5 ^ 2) ^ 5 * P1 ^ 2 := by ring
      _ = 256 * (b2 * d2) ^ 2 * (theta3 (q' ^ 5) * theta4 (q' ^ 5) * P5 ^ 2) ^ 5 * P1 ^ 2 := by
          rw [← hb2p, ← hd2p, ← h34_prod (q' ^ 5) hq'5]
      _ = 256 * (b2 * d2) ^ 2 * (theta3 (q' ^ 5) * theta4 (q' ^ 5)) ^ 5 *
            (P1 ^ 2 * P5 ^ 10) := by ring
  let _ := hmult_s1; exact ⟨h5τ', hberndt_2, hsextic_2⟩
private lemma l5_t2_bl {τ : ℂ} (hτ : 0 < τ.im) :
    let τ' := -1 / τ; let b2 := theta2Tau τ'
    let d2 := theta2Tau (5 * τ'); let lam := modularLambda τ
    b2 ^ 2 ≠ d2 ^ 2 ∧ 5 * d2 ^ 2 ≠ b2 ^ 2 ∧ level5HauptmodulTheta2 τ' ≠ 0 ∧
      16 * (1 + lam) ^ 4 / (lam * (1 - lam) ^ 2) =
        -fiedlerInvariant (level5HauptmodulTheta2 τ') := by
  intro τ' b2 d2 lam; have hτ' : 0 < τ'.im := n1_im hτ
  let m2 := b2 ^ 2 / d2 ^ 2; set q' := exp (↑Real.pi * I * τ')
  obtain ⟨h5τ', hberndt_2, hsextic_2⟩ := l5_t2_s6 hτ'
  have hq' : ‖q'‖ < 1 := nq_lt1 hτ'
  have hq'5 : ‖q' ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq' (by omega)
  have hb2_ne : b2 ≠ 0 := t2T_ne0 hτ'; have hd2_ne : d2 ≠ 0 := t2T_ne0 h5τ'
  have h34_ne : theta3 q' * theta4 q' ≠ 0 := mul_ne_zero (t3_ne0 hq') (t4_ne0 hq')
  have h345_ne : theta3 (q' ^ 5) * theta4 (q' ^ 5) ≠ 0 :=
    mul_ne_zero (t3_ne0 hq'5) (t4_ne0 hq'5)
  have hne1 : b2 ^ 2 ≠ d2 ^ 2 := fun he =>
    mul_ne_zero (mul_ne_zero (by norm_num : (256 : ℂ) ≠ 0)
      (pow_ne_zero 2 (mul_ne_zero hb2_ne hd2_ne)))
      (pow_ne_zero 5 h345_ne)
      (by rw [← hsextic_2, he, sub_self, zero_pow (by omega), mul_zero])
  have hne5 : 5 * d2 ^ 2 ≠ b2 ^ 2 := fun he =>
    mul_ne_zero h34_ne (sub_ne_zero.mpr hne1)
      (by rw [hberndt_2, he, sub_self, mul_zero, neg_zero])
  have h345_eq : theta3 (q' ^ 5) * theta4 (q' ^ 5) =
      -(theta3 q' * theta4 q' * (b2 ^ 2 - d2 ^ 2)) / (5 * d2 ^ 2 - b2 ^ 2) :=
    eq_div_of_mul_eq (sub_ne_zero.mpr hne5) (by linear_combination hberndt_2)
  rw [h345_eq] at hsextic_2
  have hcancel : (b2 ^ 2 - d2 ^ 2) * (5 * d2 ^ 2 - b2 ^ 2) ^ 5 =
      -256 * (b2 * d2) ^ 2 * (theta3 q' * theta4 q') ^ 4 := by
    have hd5 := sub_ne_zero.mpr hne5; have hd1 := sub_ne_zero.mpr hne1
    apply mul_left_cancel₀ (mul_ne_zero h34_ne (pow_ne_zero 5 hd1))
    have hm : theta3 q' * theta4 q' * (b2 ^ 2 - d2 ^ 2) ^ 6 * (5 * d2 ^ 2 - b2 ^ 2) ^ 5 =
        256 * (b2 * d2) ^ 2 *
          (-(theta3 q' * theta4 q' * (b2 ^ 2 - d2 ^ 2)) / (5 * d2 ^ 2 - b2 ^ 2)) ^ 5 *
          (5 * d2 ^ 2 - b2 ^ 2) ^ 5 := congrArg (· * (5 * d2 ^ 2 - b2 ^ 2) ^ 5) hsextic_2
    rw [div_pow, mul_assoc (256 * (b2 * d2) ^ 2), div_mul_cancel₀ _ (pow_ne_zero 5 hd5)] at hm
    linear_combination hm
  have hm2_0 : m2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hb2_ne) (pow_ne_zero 2 hd2_ne)
  have hm2_1 : m2 - 1 ≠ 0 := by
    dsimp only [m2]; rw [div_sub_one (pow_ne_zero 2 hd2_ne)]
    exact div_ne_zero (sub_ne_zero.mpr hne1) (pow_ne_zero 2 hd2_ne)
  have h5m2 : 5 - m2 ≠ 0 := by
    dsimp only [m2]; rw [sub_div' (pow_ne_zero 2 hd2_ne)]
    exact div_ne_zero (sub_ne_zero.mpr fun h => hne5 (by linear_combination h))
      (pow_ne_zero 2 hd2_ne)
  have hA2_0 : level5HauptmodulTheta2 τ' ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hm2_1) (mul_ne_zero hm2_0 h5m2)
  obtain ⟨h1lp, hlp0, hlp1, _, _, _⟩ := mlam_p hτ'
  obtain ⟨_, hlam0, hlam1, hS_lam, _, _⟩ := mlam_p hτ
  have hlp_eq : modularLambda τ' = 1 - lam := hS_lam
  have hmult2 : (m2 - 1) * (5 - m2) ^ 5 / m2 ^ 5 = -256 * lam / (1 - lam) ^ 2 := by
    have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.symm
    have hrat : -256 * lam / (1 - lam) ^ 2 = -256 * (theta3 q' * theta4 q') ^ 4 / b2 ^ 8 := by
      have hlam_eq : lam = 1 - modularLambda τ' := by linear_combination hlp_eq
      rw [hlam_eq, show 1 - (1 - modularLambda τ') = modularLambda τ' by ring,
        h1lp, modularLambda]
      have h3ne : theta3 q' ≠ 0 := t3_ne0 hq'
      have hb24 : b2 ^ 4 ≠ 0 := pow_ne_zero 4 hb2_ne
      dsimp only [b2, q'] at hb24 h3ne ⊢; field_simp [h3ne, hb24]
    have hlhs : (m2 - 1) * (5 - m2) ^ 5 / m2 ^ 5 =
        (b2 ^ 2 - d2 ^ 2) * (5 * d2 ^ 2 - b2 ^ 2) ^ 5 / (b2 ^ 10 * d2 ^ 2) := by
      dsimp only [m2]; have hb22 := pow_ne_zero 2 hb2_ne
      have hd22 := pow_ne_zero 2 hd2_ne; field_simp [hb22, hd22]
    rw [hlhs, hcancel, hrat]; field_simp [hb2_ne, hd2_ne]
  have hinv2 : 16 * (1 + lam) ^ 4 / (lam * (1 - lam) ^ 2) =
      -fiedlerInvariant (level5HauptmodulTheta2 τ') := by
    have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.symm
    have hmu : lam / (1 - lam) ^ 2 = -((m2 - 1) * (5 - m2) ^ 5) / (256 * m2 ^ 5) := by
      rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 5 hm2_0))]
      have h1 : (m2 - 1) * (5 - m2) ^ 5 / m2 ^ 5 * m2 ^ 5 =
          -256 * lam / (1 - lam) ^ 2 * m2 ^ 5 := congrArg (· * m2 ^ 5) hmult2
      rw [div_mul_cancel₀ _ (pow_ne_zero 5 hm2_0)] at h1
      have h2 : -256 * lam / (1 - lam) ^ 2 * m2 ^ 5 =
          -(lam / (1 - lam) ^ 2 * (256 * m2 ^ 5)) := by ring
      rw [h2] at h1; linear_combination h1
    have h1pl : (1 + lam) ^ 4 / (1 - lam) ^ 4 = (1 + 4 * (lam / (1 - lam) ^ 2)) ^ 2 := by
      field_simp [h1m]; ring
    have hrew : 16 * (1 + lam) ^ 4 / (lam * (1 - lam) ^ 2) =
        16 * ((1 + lam) ^ 4 / (1 - lam) ^ 4) / (lam / (1 - lam) ^ 2) := by
      field_simp [hlam0, h1m]
    rw [hrew, h1pl, hmu, fiedlerInvariant,
      show level5HauptmodulTheta2 τ' = 25 * (m2 - 1) / (m2 * (5 - m2)) from rfl]
    field_simp [hm2_0, hm2_1, h5m2]; ring
  exact ⟨hne1, hne5, hA2_0, hinv2⟩

end

/-- The complete elliptic integral of the first kind
`K(k) = ∫_0^1 (1 / √((1 - t^2)(1 - k^2 t^2))) dt`. -/
noncomputable def ellipticK (k : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, 1 / Real.sqrt ((1 - t ^ 2) * (1 - k ^ 2 * t ^ 2))

/-- The imaginary period ratio `τ(k) = i K'(k) / K(k)` where `K'(k) = K(√(1 - k^2))`. -/
noncomputable def ellipticTau (k : ℝ) : ℂ :=
  (ellipticK (Real.sqrt (1 - k ^ 2)) / ellipticK k : ℝ) * Complex.I

/-- The elliptic nome `q(k) = exp(π i τ(k)) = exp(-π K'(k) / K(k))`. -/
noncomputable def nome (k : ℝ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ellipticTau k)

/-- The canonical positive fifth root of the nome `q(k)^(1/5) = exp(π i τ(k) / 5)`. -/
noncomputable def nomeFifth (k : ℝ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ellipticTau k / 5)

/-- Gauss's symmetric elliptic integral `I(a, b) = ∫_0^(π/2) (a^2 sin^2 θ + b^2 cos^2 θ)^(-1/2) dθ`,
which equals `π / (2 AGM(a, b))` for `a, b > 0`. -/
noncomputable def gaussEllipticIntegral (a b : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2)

section

open Complex Filter Topology
private lemma gden_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    0 < a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2 := by
  have hm : 0 < min (a ^ 2) (b ^ 2) := lt_min (sq_pos_of_pos ha) (sq_pos_of_pos hb)
  have hge : min (a ^ 2) (b ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) ≤
      a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2 := by
    nlinarith [min_le_left (a ^ 2) (b ^ 2), min_le_right (a ^ 2) (b ^ 2),
      sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
  rw [Real.sin_sq_add_cos_sq, mul_one] at hge; linarith
private lemma gI_ct {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (fun θ : ℝ =>
      1 / Real.sqrt (a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2)) :=
  continuous_const.div
    (Real.continuous_sqrt.comp
      (((continuous_const.mul (Real.continuous_sin.pow 2)).add
        (continuous_const.mul (Real.continuous_cos.pow 2)))))
    fun θ => (Real.sqrt_pos.mpr (gden_pos ha hb θ)).ne'
private lemma gauss_tan_sub {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : -(Real.pi / 2) < α) (hαβ : α ≤ β) (hβ : β < Real.pi / 2) :
    ∫ θ in α..β, 1 / Real.sqrt (a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2) =
      ∫ x in (a * Real.tan α)..(a * Real.tan β),
        1 / Real.sqrt ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) := by
  have hcos : ∀ θ ∈ Set.uIcc α β, 0 < Real.cos θ := fun θ hθ => by
    rw [Set.uIcc_of_le hαβ] at hθ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hderiv : ∀ θ ∈ Set.uIcc α β,
      HasDerivAt (fun t : ℝ => a * Real.tan t) (a * (1 / Real.cos θ ^ 2)) θ := fun θ hθ =>
    (Real.hasDerivAt_tan (hcos θ hθ).ne').const_mul a
  have hdcont : ContinuousOn (fun θ : ℝ => a * (1 / Real.cos θ ^ 2)) (Set.uIcc α β) :=
    continuousOn_const.mul (continuousOn_const.div (Real.continuous_cos.continuousOn.pow 2)
      fun θ hθ => pow_ne_zero 2 (hcos θ hθ).ne')
  let g : ℝ → ℝ := fun x => 1 / Real.sqrt ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2))
  have hgcont : Continuous g :=
    continuous_const.div (Real.continuous_sqrt.comp
      (((continuous_id.pow 2).add continuous_const).mul
        ((continuous_id.pow 2).add continuous_const)))
      fun x => (Real.sqrt_pos.mpr (mul_pos (by positivity) (by positivity))).ne'
  rw [← intervalIntegral.integral_comp_mul_deriv hderiv hdcont hgcont]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  dsimp only [g, Function.comp_apply]; have hc : 0 < Real.cos θ := hcos θ hθ
  have htan : Real.tan θ = Real.sin θ / Real.cos θ := Real.tan_eq_sin_div_cos θ
  have h1 : (a * Real.tan θ) ^ 2 + a ^ 2 = a ^ 2 / Real.cos θ ^ 2 := by
    rw [htan, ← mul_div_assoc, div_pow, div_add' _ _ _ (pow_ne_zero 2 hc.ne')]; congr 1
    calc (a * Real.sin θ) ^ 2 + a ^ 2 * Real.cos θ ^ 2
        = a ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = a ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have h2 : (a * Real.tan θ) ^ 2 + b ^ 2 =
      (a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2) / Real.cos θ ^ 2 := by
    rw [htan, ← mul_div_assoc, div_pow, div_add' _ _ _ (pow_ne_zero 2 hc.ne')]; ring
  have hprod : ((a * Real.tan θ) ^ 2 + a ^ 2) * ((a * Real.tan θ) ^ 2 + b ^ 2) =
      (a / Real.cos θ ^ 2) ^ 2 * (a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2) := by
    rw [h1, h2]; field_simp [hc.ne']
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs_ne : Real.sqrt (a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (gden_pos ha hb θ)).ne'
  field_simp [ha.ne', hc.ne', hs_ne]
private lemma gInt_agm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gaussEllipticIntegral a b = gaussEllipticIntegral ((a + b) / 2) (Real.sqrt (a * b)) := by
  let a1 := (a + b) / 2; let b1 := Real.sqrt (a * b)
  have ha1 : 0 < a1 := by dsimp only [a1]; linarith
  have hb1 : 0 < b1 := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hb1_sq : b1 ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  have hfin : ∀ R : ℝ, b1 < R → ∫ θ in Real.arctan (b / R)..Real.arctan (R / a),
        1 / Real.sqrt (a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2) =
      ∫ ψ in (0 : ℝ)..Real.arctan ((R - a * b / R) / (2 * a1)),
        1 / Real.sqrt (a1 ^ 2 * Real.sin ψ ^ 2 + b1 ^ 2 * Real.cos ψ ^ 2) := by
    intro R hR; have hRpos : 0 < R := lt_trans hb1 hR
    have hlo_lt : a * b / R < R := by rw [div_lt_iff₀ hRpos, ← hb1_sq]; nlinarith
    have hαβ : Real.arctan (b / R) ≤ Real.arctan (R / a) :=
      Real.arctan_mono (by
        rw [div_le_div_iff₀ hRpos ha]; have : a * b < R ^ 2 := by rw [← hb1_sq]; nlinarith
        linarith)
    have hlhs := gauss_tan_sub ha hb (Real.neg_pi_div_two_lt_arctan _) hαβ
      (Real.arctan_lt_pi_div_two _)
    rw [Real.tan_arctan, Real.tan_arctan, ← mul_div_assoc a b R, mul_div_cancel₀ R ha.ne'] at hlhs
    let S := (R - a * b / R) / 2; have hSpos : 0 < S := by dsimp only [S]; linarith
    have hrhs := gauss_tan_sub ha1 hb1 (by linarith [Real.pi_pos])
      (Real.arctan_nonneg.mpr (div_nonneg (by linarith) (by positivity)))
      (Real.arctan_lt_pi_div_two (S / a1))
    rw [Real.tan_zero, mul_zero, Real.tan_arctan, mul_div_cancel₀ S ha1.ne'] at hrhs
    rw [show (R - a * b / R) / (2 * a1) = S / a1 by dsimp only [S]; rw [div_div], hlhs, hrhs]
    let φ : ℝ → ℝ := fun x => (x - a * b / x) / 2
    let φ' : ℝ → ℝ := fun x => (x ^ 2 + a * b) / (2 * x ^ 2)
    have hxpos : ∀ x ∈ Set.uIcc (a * b / R) R, 0 < x := fun x hx => by
      rw [Set.uIcc_of_le hlo_lt.le] at hx; exact lt_of_lt_of_le (by positivity) hx.1
    have hderiv : ∀ x ∈ Set.uIcc (a * b / R) R, HasDerivAt φ (φ' x) x := fun x hx => by
      have hx0 : x ≠ 0 := (hxpos x hx).ne'
      have h1 : HasDerivAt φ ((1 - a * b * (-(x ^ 2)⁻¹)) / 2) x := by
        have hd := ((hasDerivAt_id' x).sub ((hasDerivAt_inv hx0).const_mul (a * b))).div_const 2
        exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
          dsimp only [φ, Pi.sub_apply]; ring)
      have h2 : (1 - a * b * (-(x ^ 2)⁻¹)) / 2 = φ' x := by dsimp only [φ']; field_simp [hx0]; ring
      rwa [h2] at h1
    have hdcont : ContinuousOn φ' (Set.uIcc (a * b / R) R) :=
      ((continuousOn_id.pow 2).add continuousOn_const).div
        (continuousOn_const.mul (continuousOn_id.pow 2))
        fun x hx => mul_ne_zero two_ne_zero (pow_ne_zero 2 (hxpos x hx).ne')
    let g1 : ℝ → ℝ := fun u => 1 / Real.sqrt ((u ^ 2 + a1 ^ 2) * (u ^ 2 + b1 ^ 2))
    have hg1 : Continuous g1 :=
      continuous_const.div (Real.continuous_sqrt.comp
        (((continuous_id.pow 2).add continuous_const).mul
          ((continuous_id.pow 2).add continuous_const)))
        fun u => (Real.sqrt_pos.mpr (mul_pos (by positivity) (by positivity))).ne'
    have hcomp := intervalIntegral.integral_comp_mul_deriv hderiv hdcont hg1
    have hφ_lo : φ (a * b / R) = -S := by
      dsimp only [φ, S]; field_simp [ha.ne', hb.ne', hRpos.ne']; ring
    have hφ_hi : φ R = S := rfl; rw [hφ_lo, hφ_hi] at hcomp
    have heven : ∫ u in (-S)..S, g1 u = 2 * ∫ u in (0 : ℝ)..S, g1 u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg1.intervalIntegrable (-S) 0) (hg1.intervalIntegrable 0 S)]
      have hneg : ∫ u in (-S)..(0 : ℝ), g1 u = ∫ u in (0 : ℝ)..S, g1 u := by
        have := intervalIntegral.integral_comp_neg g1 (a := 0) (b := S)
        simp only [neg_zero] at this; rw [← this]
        exact intervalIntegral.integral_congr fun u _ => by dsimp only [g1]; rw [neg_sq]
      rw [hneg, two_mul]
    have hpoint : ∫ x in (a * b / R)..R, (g1 ∘ φ) x * φ' x =
        2 * ∫ x in (a * b / R)..R, 1 / Real.sqrt ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx => ?_
      have hxp : 0 < x := hxpos x hx; dsimp only [g1, φ, φ', Function.comp_apply]
      have hu1 : ((x - a * b / x) / 2) ^ 2 + a1 ^ 2 =
          (x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2) / (4 * x ^ 2) := by
        dsimp only [a1]; field_simp [hxp.ne']; ring
      have hu2 : ((x - a * b / x) / 2) ^ 2 + b1 ^ 2 = (x ^ 2 + a * b) ^ 2 / (4 * x ^ 2) := by
        rw [hb1_sq]; field_simp [hxp.ne']; ring
      have hpr : (((x - a * b / x) / 2) ^ 2 + a1 ^ 2) * (((x - a * b / x) / 2) ^ 2 + b1 ^ 2) =
          ((x ^ 2 + a * b) / (4 * x ^ 2)) ^ 2 * ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) := by
        rw [hu1, hu2]; field_simp [hxp.ne']
      rw [hpr, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hs_ne : Real.sqrt ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos (by positivity) (by positivity))).ne'
      have hnum_ne : x ^ 2 + a * b ≠ 0 := by positivity
      field_simp [hxp.ne', hs_ne, hnum_ne]; ring
    rw [hpoint, heven] at hcomp; linarith
  have hprim_cont : ∀ {p q : ℝ}, 0 < p → 0 < q → ∀ {u v : ℝ → ℝ} {u0 v0 : ℝ},
      Tendsto u atTop (𝓝 u0) → Tendsto v atTop (𝓝 v0) →
      Tendsto (fun R : ℝ => ∫ θ in (u R)..(v R),
        1 / Real.sqrt (p ^ 2 * Real.sin θ ^ 2 + q ^ 2 * Real.cos θ ^ 2))
        atTop (𝓝 (∫ θ in u0..v0,
          1 / Real.sqrt (p ^ 2 * Real.sin θ ^ 2 + q ^ 2 * Real.cos θ ^ 2))) := by
    intro p q hp hq u v u0 v0 hu hv
    let F : ℝ → ℝ := fun x => ∫ θ in (0 : ℝ)..x,
      1 / Real.sqrt (p ^ 2 * Real.sin θ ^ 2 + q ^ 2 * Real.cos θ ^ 2)
    have hFc : Continuous F := intervalIntegral.continuous_primitive
      (fun a' b' => (gI_ct hp hq).intervalIntegrable a' b') 0
    have hsplit : ∀ x y : ℝ, F y - F x = ∫ θ in x..y,
        1 / Real.sqrt (p ^ 2 * Real.sin θ ^ 2 + q ^ 2 * Real.cos θ ^ 2) := fun x y => by
      dsimp only [F]
      rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
        ((gI_ct hp hq).intervalIntegrable 0 x)
        ((gI_ct hp hq).intervalIntegrable x y)]
    simpa only [Function.comp_def, hsplit] using
      (hFc.continuousAt.tendsto.comp hv).sub (hFc.continuousAt.tendsto.comp hu)
  have hatan_top : ∀ {f : ℝ → ℝ}, Tendsto f atTop atTop →
      Tendsto (fun R => Real.arctan (f R)) atTop (𝓝 (Real.pi / 2)) := fun hf =>
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hf
  have hu_l : Tendsto (fun R : ℝ => Real.arctan (b / R)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ => b / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [Function.comp_def, Real.arctan_zero] using
      (Real.continuous_arctan.continuousAt (x := 0)).tendsto.comp h0
  have hv_l : Tendsto (fun R : ℝ => Real.arctan (R / a)) atTop (𝓝 (Real.pi / 2)) :=
    hatan_top (Tendsto.atTop_div_const ha tendsto_id)
  have hv_r : Tendsto (fun R : ℝ => Real.arctan ((R - a * b / R) / (2 * a1)))
      atTop (𝓝 (Real.pi / 2)) := by
    refine hatan_top (Tendsto.atTop_div_const (by positivity) ?_)
    refine tendsto_atTop.mpr fun M =>
      eventually_atTop.mpr ⟨max 1 (M + a * b), fun R hR => ?_⟩
    have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
    have hRM : M + a * b ≤ R := le_trans (le_max_right _ _) hR
    have hdiv : a * b / R ≤ a * b := div_le_self (by positivity) hR1
    linarith
  have htl := hprim_cont ha hb hu_l hv_l
  have htr := hprim_cont ha1 hb1 (tendsto_const_nhds (x := (0 : ℝ))) hv_r
  have htl' := htl.congr' (eventually_atTop.mpr ⟨b1 + 1, fun R hR => hfin R (by linarith)⟩)
  exact tendsto_nhds_unique htl' htr
private lemma gInt_symm (a b : ℝ) :
    gaussEllipticIntegral a b = gaussEllipticIntegral b a := by
  rw [gaussEllipticIntegral, gaussEllipticIntegral]
  have h := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ => 1 / Real.sqrt (a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2))
    (Real.pi / 2) (a := 0) (b := Real.pi / 2)
  simp only [sub_self, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, add_comm]
private lemma gInt_self {a : ℝ} (ha : 0 < a) :
    gaussEllipticIntegral a a = Real.pi / (2 * a) := by
  rw [gaussEllipticIntegral]
  have hcongr : ∀ θ : ℝ,
      1 / Real.sqrt (a ^ 2 * Real.sin θ ^ 2 + a ^ 2 * Real.cos θ ^ 2) = 1 / a := fun θ => by
    rw [← mul_add, Real.sin_sq_add_cos_sq, mul_one, Real.sqrt_sq ha.le]
  simp_rw [hcongr]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
private lemma gInt_bds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    Real.pi / (2 * a) ≤ gaussEllipticIntegral a b ∧
      gaussEllipticIntegral a b ≤ Real.pi / (2 * b) := by
  have hlo : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      1 / a ≤ 1 / Real.sqrt (a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2) := fun θ _ => by
    refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (gden_pos ha hb θ)) ?_
    have hba2 : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb.le hba 2
    have hle : a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2 ≤ a ^ 2 :=
      calc a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2
        ≤ a ^ 2 * Real.sin θ ^ 2 + a ^ 2 * Real.cos θ ^ 2 := by gcongr
      _ = a ^ 2 := by rw [← mul_add, Real.sin_sq_add_cos_sq, mul_one]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq ha.le)
  have hhi : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      1 / Real.sqrt (a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2) ≤ 1 / b := fun θ _ => by
    refine one_div_le_one_div_of_le hb ?_
    have hba2 : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb.le hba 2
    have hle : b ^ 2 ≤ a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2 :=
      calc b ^ 2 = b ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
            rw [Real.sin_sq_add_cos_sq, mul_one]
        _ = b ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2 := by ring
        _ ≤ a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2 := by gcongr
    exact (Real.sqrt_sq hb.le).symm.trans_le (Real.sqrt_le_sqrt hle)
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [← gInt_self ha, gaussEllipticIntegral, gaussEllipticIntegral]
    have h1 := intervalIntegral.integral_mono_on hpi
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      ((gI_ct ha hb).intervalIntegrable _ _) hlo
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      show Real.pi / 2 * (1 / a) = Real.pi / (2 * a) by ring, ← gInt_self ha,
      gaussEllipticIntegral] using h1
  · have h1 := intervalIntegral.integral_mono_on hpi
      ((gI_ct ha hb).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := MeasureTheory.volume)) hhi
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, gaussEllipticIntegral,
      show Real.pi / 2 * (1 / b) = Real.pi / (2 * b) by ring] using h1
private lemma eK_gauss {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    ellipticK k = gaussEllipticIntegral (Real.sqrt (1 - k ^ 2)) 1 := by
  have hk2 : k ^ 2 < 1 := pow_lt_one₀ hk0 hk1 (by omega)
  have hkp : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hfin : ∀ β ∈ Set.Ico (0 : ℝ) (Real.pi / 2),
      ∫ t in (0 : ℝ)..Real.sin β, 1 / Real.sqrt ((1 - t ^ 2) * (1 - k ^ 2 * t ^ 2)) =
        ∫ θ in (0 : ℝ)..β, 1 / Real.sqrt (Real.sqrt (1 - k ^ 2) ^ 2 * Real.sin θ ^ 2 +
            1 ^ 2 * Real.cos θ ^ 2) := by
    intro β hβ
    have hcos : ∀ θ ∈ Set.uIcc 0 β, 0 < Real.cos θ := fun θ hθ => by
      rw [Set.uIcc_of_le hβ.1] at hθ
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], lt_of_le_of_lt hθ.2 hβ.2⟩
    have hsin_lt : Real.sin β < 1 := by
      have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hβ.1], hβ.2⟩
      have hsq := Real.sin_sq_add_cos_sq β; have hle := Real.sin_le_one β; by_contra heq
      have h1 : Real.sin β = 1 := by linarith
      rw [h1] at hsq; nlinarith [sq_pos_of_pos this]
    have hderiv : ∀ θ ∈ Set.uIcc 0 β, HasDerivAt Real.sin (Real.cos θ) θ := fun θ _ =>
      Real.hasDerivAt_sin θ
    let f : ℝ → ℝ := fun t => 1 / Real.sqrt ((1 - t ^ 2) * (1 - k ^ 2 * t ^ 2))
    have hf_cont : ContinuousOn f (Set.uIcc (Real.sin 0) (Real.sin β)) := by
      rw [Real.sin_zero, Set.uIcc_of_le (Real.sin_nonneg_of_nonneg_of_le_pi hβ.1
        (by linarith [hβ.2, Real.pi_pos]))]
      refine continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_const.sub (continuousOn_id.pow 2)).mul
          (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))))) fun t ht => ?_
      refine (Real.sqrt_pos.mpr (mul_pos ?_ ?_)).ne'
      · have : t < 1 := lt_of_le_of_lt ht.2 hsin_lt
        nlinarith [ht.1]
      · have : t ^ 2 < 1 := by have : t < 1 := lt_of_le_of_lt ht.2 hsin_lt; nlinarith [ht.1]
        nlinarith [sq_nonneg k, sq_nonneg t]
    have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv
      Real.continuous_cos.continuousOn (hf_cont.mono (by
        have hs0 : Real.sin 0 ≤ Real.sin β := by
          rw [Real.sin_zero]
          exact Real.sin_nonneg_of_nonneg_of_le_pi hβ.1 (by linarith [Real.pi_pos, hβ.2])
        rw [Set.uIcc_of_le hs0, Real.sin_zero]
        rintro _ ⟨θ, hθ, rfl⟩
        rw [Set.uIcc_of_le hβ.1] at hθ
        exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
            (by linarith [Real.pi_pos, hβ.2, hθ.2]),
          Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos, hθ.1]) hβ.2.le hθ.2⟩))
    rw [Real.sin_zero] at hsub; rw [← hsub]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    dsimp only [f, Function.comp_apply]; have hc : 0 < Real.cos θ := hcos θ hθ
    have h1s : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
      linear_combination -(Real.sin_sq_add_cos_sq θ)
    have htrig : Real.sqrt (1 - k ^ 2) ^ 2 * Real.sin θ ^ 2 + 1 ^ 2 * Real.cos θ ^ 2 =
        1 - k ^ 2 * Real.sin θ ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      linear_combination Real.sin_sq_add_cos_sq θ
    rw [h1s, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le, htrig]
    have hs_ne : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by rw [← htrig]; exact gden_pos hkp one_pos θ)).ne'
    field_simp [hc.ne', hs_ne]
  let f : ℝ → ℝ := fun t => 1 / Real.sqrt ((1 - t ^ 2) * (1 - k ^ 2 * t ^ 2))
  let g : ℝ → ℝ := fun t => (1 / Real.sqrt (1 - k ^ 2)) * (1 / Real.sqrt (1 - t))
  have hg_int : ∀ a ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable g MeasureTheory.volume a 1 ∧
        ∫ t in a..1, g t = 2 / Real.sqrt (1 - k ^ 2) * Real.sqrt (1 - a) := by
    intro a ha
    have hsub : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ)))
        MeasureTheory.volume 0 (1 - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hval : ∫ u in (0 : ℝ)..(1 - a), u ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt (1 - a) := by
      rw [integral_rpow (Or.inl (by norm_num))]
      rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num,
        Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
      ring
    have hcomp_i : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ)))
        MeasureTheory.volume a 1 := by
      have := hsub.comp_sub_left 1
      simpa only [sub_zero, show 1 - (1 - a) = a by ring] using this.symm
    have hcomp_v : ∫ t in a..1, (1 - t) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt (1 - a) := by
      have := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) 1 (a := a) (b := 1)
      simp only [sub_self] at this; rw [this, hval]
    have hfeq : ∀ t : ℝ, 1 / Real.sqrt (1 - t) =
        if t < 1 then (1 - t) ^ (-(1 / 2 : ℝ)) else 0 := fun t => by
      by_cases ht : t < 1
      · rw [if_pos ht, show -(1 / 2 : ℝ) = -(1 / 2) from rfl,
          Real.rpow_neg (by linarith : 0 ≤ 1 - t), ← Real.sqrt_eq_rpow, one_div]
      · rw [if_neg ht, Real.sqrt_eq_zero_of_nonpos (by linarith : 1 - t ≤ 0), div_zero]
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc a 1 →
        g t = (1 / Real.sqrt (1 - k ^ 2)) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
      have hne1 : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (1 : ℝ) := by
        rw [MeasureTheory.ae_iff]
        have hs : {t : ℝ | ¬t ≠ (1 : ℝ)} = {(1 : ℝ)} := by
          ext t; simp only [Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff]
        rw [hs, MeasureTheory.measure_singleton]
      filter_upwards [hne1] with t ht1 hmem
      rw [Set.uIoc_of_le ha.2] at hmem
      have hlt : t < 1 := lt_of_le_of_ne hmem.2 ht1; dsimp only [g]; rw [hfeq t, if_pos hlt]
    have hint_g : IntervalIntegrable g MeasureTheory.volume a 1 :=
      (hcomp_i.const_mul (1 / Real.sqrt (1 - k ^ 2))).congr fun t ht => by
        rw [Set.uIoc_of_le ha.2] at ht
        by_cases h1 : t = 1
        · subst h1; dsimp only [g]
          rw [sub_self, Real.sqrt_zero, div_zero, Real.zero_rpow (by norm_num), mul_zero]
        · have hlt : t < 1 := lt_of_le_of_ne ht.2 h1
          dsimp only [g]; rw [hfeq t, if_pos hlt]
    refine ⟨hint_g, ?_⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul, hcomp_v]; ring
  have hf_le_g : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ g t := by
    intro t ht
    refine ⟨by dsimp only [f]; positivity, ?_⟩
    have h1 : 1 - t ≤ 1 - t ^ 2 := sub_le_sub_left (pow_le_of_le_one ht.1 ht.2.le (by omega)) 1
    have h2 : 1 - k ^ 2 ≤ 1 - k ^ 2 * t ^ 2 := by
      have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2.le
      nlinarith [sq_nonneg k]
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2; have h1k : 0 < 1 - k ^ 2 := sub_pos.mpr hk2
    dsimp only [f, g]; rw [one_div_mul_one_div, ← Real.sqrt_mul h1k.le]
    refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos h1k h1t))
      (Real.sqrt_le_sqrt ?_)
    rw [mul_comm (1 - t ^ 2)]; exact mul_le_mul h2 h1 h1t.le (by linarith)
  have hf_int : ∀ a ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable f MeasureTheory.volume a 1 := by
    intro a ha
    have hmeas : MeasureTheory.AEStronglyMeasurable f
        (MeasureTheory.volume.restrict (Set.Ioc a 1)) := by
      have hcont : ContinuousOn f (Set.Ioo a 1) :=
        continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
          ((continuousOn_const.sub (continuousOn_id.pow 2)).mul
            (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2)))))
          fun t ht => (Real.sqrt_pos.mpr (mul_pos
            (by have h0 : 0 ≤ t := le_trans ha.1 ht.1.le; nlinarith [ht.2])
            (by
              have h0 : 0 ≤ t := le_trans ha.1 ht.1.le; have ht2 : t ^ 2 < 1 := by nlinarith [ht.2]
              nlinarith [sq_nonneg k, hk2]))).ne'
      rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    have hempty : MeasureTheory.IntegrableOn f (Set.Ioc 1 a) MeasureTheory.volume := by
      rw [Set.Ioc_eq_empty (not_lt.mpr ha.2)]; exact MeasureTheory.integrableOn_empty
    refine ⟨?_, hempty⟩
    refine (hg_int a ha).1.1.mono' hmeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
      MeasureTheory.ae_restrict_of_ae (show ∀ᵐ t ∂MeasureTheory.volume, t ≠ (1 : ℝ) by
        rw [MeasureTheory.ae_iff]
        have hs : {t : ℝ | ¬t ≠ (1 : ℝ)} = {(1 : ℝ)} := by
          ext t; simp only [Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff]
        rw [hs, MeasureTheory.measure_singleton])] with t ht hne1
    have hmem : t ∈ Set.Ico (0 : ℝ) 1 := ⟨le_trans ha.1 ht.1.le, lt_of_le_of_ne ht.2 hne1⟩
    rw [Real.norm_of_nonneg (hf_le_g t hmem).1]; exact (hf_le_g t hmem).2
  let β : ℕ → ℝ := fun n => Real.pi / 2 - 1 / ((n : ℝ) + 2)
  have hβ_mem : ∀ n : ℕ, β n ∈ Set.Ico (0 : ℝ) (Real.pi / 2) := fun n => by
    dsimp only [β]; have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ (1 : ℝ) / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith [Real.two_le_pi], by linarith⟩
  have hβ_tend : Tendsto β atTop (𝓝 (Real.pi / 2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := Real.pi / 2)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr fun n => by
        simp only [Function.comp_apply, one_div, Nat.cast_add, Nat.cast_one]
        exact congrArg Inv.inv (by ring))
  have htr : Tendsto (fun n : ℕ => ∫ θ in (0 : ℝ)..β n,
      1 / Real.sqrt (Real.sqrt (1 - k ^ 2) ^ 2 * Real.sin θ ^ 2 + 1 ^ 2 * Real.cos θ ^ 2))
      atTop (𝓝 (gaussEllipticIntegral (Real.sqrt (1 - k ^ 2)) 1)) :=
    ((intervalIntegral.continuous_primitive
      (fun a' b' => (gI_ct hkp one_pos).intervalIntegrable a' b')
      0).continuousAt.tendsto).comp hβ_tend
  have htl : Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..Real.sin (β n), f t)
      atTop (𝓝 (ellipticK k)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsin_tend : Tendsto (fun n : ℕ => 2 / Real.sqrt (1 - k ^ 2) *
        Real.sqrt (1 - Real.sin (β n))) atTop (𝓝 0) := by
      have hs : Tendsto (fun n : ℕ => Real.sin (β n)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.sin_pi_div_two] using
          (Real.continuous_sin.continuousAt.tendsto).comp hβ_tend
      have h1s : Tendsto (fun n : ℕ => (1 : ℝ) - Real.sin (β n)) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hs
      have hsq : Tendsto (fun n : ℕ => Real.sqrt (1 - Real.sin (β n))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.continuousAt.tendsto).comp h1s
      simpa only [mul_zero] using hsq.const_mul (2 / Real.sqrt (1 - k ^ 2))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hsin_tend).2 ε hε)
    refine ⟨N, fun n hn => ?_⟩
    have hsb := hβ_mem n
    have hs_mem : Real.sin (β n) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.sin_nonneg_of_nonneg_of_le_pi hsb.1 (by linarith [hsb.2, Real.pi_pos]),
        Real.sin_le_one _⟩
    have hdiff : ellipticK k - ∫ t in (0 : ℝ)..Real.sin (β n), f t =
        ∫ t in Real.sin (β n)..1, f t := by
      rw [ellipticK, show (∫ t in (0 : ℝ)..1,
          1 / Real.sqrt ((1 - t ^ 2) * (1 - k ^ 2 * t ^ 2))) = ∫ t in (0 : ℝ)..1, f t from rfl,
        sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
          ((hf_int 0 ⟨le_rfl, zero_le_one⟩).mono_set (by
            simp only [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hs_mem.1]
            exact fun x hx => ⟨hx.1, le_trans hx.2 hs_mem.2⟩))
          (hf_int _ hs_mem)]
    have hnn : 0 ≤ ∫ t in Real.sin (β n)..1, f t :=
      intervalIntegral.integral_nonneg hs_mem.2 fun t _ => by dsimp only [f]; positivity
    have hle : ∫ t in Real.sin (β n)..1, f t ≤ ∫ t in Real.sin (β n)..1, g t := by
      refine intervalIntegral.integral_mono_ae_restrict hs_mem.2 (hf_int _ hs_mem)
        (hg_int _ hs_mem).1 ((MeasureTheory.ae_restrict_iff'
          (measurableSet_Icc : MeasurableSet (Set.Icc (Real.sin (β n)) 1))).mpr ?_)
      filter_upwards [show ∀ᵐ t ∂MeasureTheory.volume, t ≠ (1 : ℝ) by
        rw [MeasureTheory.ae_iff]
        have hs : {t : ℝ | ¬t ≠ (1 : ℝ)} = {(1 : ℝ)} := by
          ext t; simp only [Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff]
        rw [hs, MeasureTheory.measure_singleton]] with t ht1 ht
      exact (hf_le_g t ⟨le_trans hs_mem.1 ht.1, lt_of_le_of_ne ht.2 ht1⟩).2
    rw [dist_comm, Real.dist_eq, hdiff, abs_of_nonneg hnn]
    linarith [hle, (hg_int _ hs_mem).2, hN n hn]
  exact tendsto_nhds_unique (htl.congr fun n => hfin (β n) (hβ_mem n)) htr
private lemma eK_pos {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) : 0 < ellipticK k := by
  have hk2 : k ^ 2 < 1 := pow_lt_one₀ hk.1.le hk.2 (by omega)
  have hkp : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hkle : Real.sqrt (1 - k ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg k])
  rw [eK_gauss hk.1.le hk.2, gInt_symm]
  exact lt_of_lt_of_le (by positivity) (gInt_bds one_pos hkp hkle).1
private lemma eK_mono : StrictMonoOn ellipticK (Set.Ioo (0 : ℝ) 1) := by
  intro k1 hk1 k2 hk2 hlt
  rw [eK_gauss hk1.1.le hk1.2, eK_gauss hk2.1.le hk2.2,
    gaussEllipticIntegral, gaussEllipticIntegral]
  have hk1_sq : k1 ^ 2 < 1 := pow_lt_one₀ hk1.1.le hk1.2 (by omega)
  have hk2_sq : k2 ^ 2 < 1 := pow_lt_one₀ hk2.1.le hk2.2 (by omega)
  have hp1 : 0 < Real.sqrt (1 - k1 ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hp2 : 0 < Real.sqrt (1 - k2 ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hsub : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      0 ≤ 1 / Real.sqrt (Real.sqrt (1 - k2 ^ 2) ^ 2 * Real.sin θ ^ 2 + 1 ^ 2 * Real.cos θ ^ 2) -
        1 / Real.sqrt (Real.sqrt (1 - k1 ^ 2) ^ 2 * Real.sin θ ^ 2 + 1 ^ 2 * Real.cos θ ^ 2) := by
    intro θ _; rw [sub_nonneg]
    refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (gden_pos hp2 one_pos θ))
      (Real.sqrt_le_sqrt ?_)
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have : k1 ^ 2 ≤ k2 ^ 2 := pow_le_pow_left₀ hk1.1.le hlt.le 2
    nlinarith [sq_nonneg (Real.sin θ)]
  have hpos_mid : 0 <
      1 / Real.sqrt (Real.sqrt (1 - k2 ^ 2) ^ 2 * Real.sin (Real.pi / 4) ^ 2 +
          1 ^ 2 * Real.cos (Real.pi / 4) ^ 2) -
        1 / Real.sqrt (Real.sqrt (1 - k1 ^ 2) ^ 2 * Real.sin (Real.pi / 4) ^ 2 +
          1 ^ 2 * Real.cos (Real.pi / 4) ^ 2) := by
    rw [sub_pos]
    refine one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (gden_pos hp2 one_pos _))
      (Real.sqrt_lt_sqrt (gden_pos hp2 one_pos _).le ?_)
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have hsp : 0 < Real.sin (Real.pi / 4) ^ 2 :=
      sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
    have hksq : k1 ^ 2 < k2 ^ 2 := pow_lt_pow_left₀ hlt hk1.1.le (by omega)
    nlinarith
  let d : ℝ → ℝ := fun θ =>
    1 / Real.sqrt (Real.sqrt (1 - k2 ^ 2) ^ 2 * Real.sin θ ^ 2 + 1 ^ 2 * Real.cos θ ^ 2) -
      1 / Real.sqrt (Real.sqrt (1 - k1 ^ 2) ^ 2 * Real.sin θ ^ 2 + 1 ^ 2 * Real.cos θ ^ 2)
  have hd_cont : Continuous d :=
    (gI_ct hp2 one_pos).sub (gI_ct hp1 one_pos)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hd_cont.continuousAt
    (d (Real.pi / 4) / 2) (half_pos hpos_mid)
  let lo := max (0 : ℝ) (Real.pi / 4 - δ / 2); let hi := min (Real.pi / 2) (Real.pi / 4 + δ / 2)
  have h0lo : 0 ≤ lo := le_max_left _ _
  have hlohi : lo < hi := by
    simp only [lo, hi, lt_min_iff, max_lt_iff]
    exact ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ⟨by linarith [Real.pi_pos], by linarith⟩⟩
  have hhi2 : hi ≤ Real.pi / 2 := min_le_left _ _
  have hlow_d : ∀ θ ∈ Set.Icc lo hi, d (Real.pi / 4) / 2 ≤ d θ := fun θ hθ => by
    have hdist : dist θ (Real.pi / 4) < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : Real.pi / 4 - δ / 2 ≤ θ := le_trans (le_max_right _ _) hθ.1
      have h2 : θ ≤ Real.pi / 4 + δ / 2 := le_trans hθ.2 (min_le_right _ _)
      constructor <;> linarith
    have hc := hball hdist; rw [Real.dist_eq, abs_lt] at hc; linarith
  rw [← sub_pos, ← intervalIntegral.integral_sub
    ((gI_ct hp2 one_pos).intervalIntegrable _ _)
    ((gI_ct hp1 one_pos).intervalIntegrable _ _)]
  change 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2), d θ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hd_cont.intervalIntegrable 0 lo)
      (hd_cont.intervalIntegrable lo (Real.pi / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hd_cont.intervalIntegrable lo hi)
      (hd_cont.intervalIntegrable hi (Real.pi / 2))]
  have h1 : 0 ≤ ∫ θ in (0 : ℝ)..lo, d θ :=
    intervalIntegral.integral_nonneg h0lo fun θ hθ =>
      hsub θ ⟨hθ.1, le_trans hθ.2 (hlohi.le.trans hhi2)⟩
  have h3 : 0 ≤ ∫ θ in hi..(Real.pi / 2), d θ :=
    intervalIntegral.integral_nonneg hhi2 fun θ hθ =>
      hsub θ ⟨le_trans h0lo (hlohi.le.trans hθ.1), hθ.2⟩
  have h2 : (hi - lo) * (d (Real.pi / 4) / 2) ≤ ∫ θ in lo..hi, d θ := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hlohi.le
        intervalIntegrable_const
        (hd_cont.intervalIntegrable lo hi) hlow_d
  have h2pos : 0 < (hi - lo) * (d (Real.pi / 4) / 2) :=
    mul_pos (sub_pos.mpr hlohi) (half_pos hpos_mid)
  linarith

section
private lemma t3R_ub {s : ℝ} (hs0 : 0 < s) (hs12 : s < 1 / 2) :
    t3R s ≤ 1 + 4 * s := by
  have hs1 : s < 1 := by linarith
  let g : ℤ → ℝ := fun n => s ^ (n.natAbs ^ 2)
  have hsumm : Summable g := by
    simpa only [g, one_pow, one_mul] using sum_jtp_bd hs0.le hs1 zero_le_one
  obtain ⟨hs_p, hs_n⟩ := summable_int_iff_summable_nat_and_neg.mp hsumm
  have hsp : t3R s = (∑' n : ℕ, g (n : ℤ)) + ∑' m : ℕ, g (-(m + 1 : ℤ)) :=
    tsum_of_nat_of_neg_add_one hs_p
      ((summable_nat_add_iff (f := fun m : ℕ => g (-(m : ℤ))) 1).mpr hs_n)
  have hgp : (fun n : ℕ => g (n : ℤ)) = fun n : ℕ => s ^ (n ^ 2) :=
    funext fun n => by dsimp only [g]; rw [Int.natAbs_natCast]
  have hgn : (fun m : ℕ => g (-(m + 1 : ℤ))) = fun m : ℕ => s ^ ((m + 1) ^ 2) :=
    funext fun m => by dsimp only [g]; rw [show (-(m + 1 : ℤ)).natAbs = m + 1 by omega]
  have hp1 : Summable (fun n : ℕ => s ^ (n ^ 2)) := hgp ▸ hs_p
  rw [hsp, hgp, hgn, hp1.tsum_eq_zero_add, zero_pow (by omega : 2 ≠ 0), pow_zero]
  have hgs : Summable (fun m : ℕ => s * s ^ m) :=
    (summable_geometric_of_lt_one hs0.le hs1).mul_left s
  have hle : ∀ m : ℕ, s ^ ((m + 1) ^ 2) ≤ s * s ^ m := fun m => by
    rw [← pow_succ']; exact pow_le_pow_of_le_one hs0.le hs1.le (Nat.le_self_pow (by omega) _)
  have h1 : (∑' m : ℕ, s ^ ((m + 1) ^ 2)) ≤ s * (1 - s)⁻¹ :=
    (((summable_nat_add_iff 1).mpr hp1).tsum_le_tsum hle hgs).trans
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one hs0.le hs1])
  have h2 : s * (1 - s)⁻¹ ≤ 2 * s := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (1 - s) by linarith) hs0.le]
  linarith

end

private lemma theta_agm (y : ℝ) (hy : 0 < y) :
    let r := Real.exp (-Real.pi * y); let ky := t2R y ^ 2 / t3R r ^ 2
    ky ∈ Set.Ioo (0 : ℝ) 1 ∧ ellipticK ky = Real.pi / 2 * t3R r ^ 2 := by
  intro r ky
  obtain ⟨hr, h3e, h2e, h2p, h3gt, _, ⟨v4, hv4p, hv4lt, hv4e⟩, _⟩ := theta_im hy
  have h3p : 0 < t3R r := lt_trans zero_lt_one h3gt
  have hτ_im : 0 < ((y : ℂ) * I).im := by simp only [mul_I_im, ofReal_re]; exact hy
  have hjq := (jacobi_quartic_and_landen.1 ((y : ℂ) * I) hτ_im).1; rw [h2e, hv4e, h3e] at hjq
  have hjq_r : t2R y ^ 4 + v4 ^ 4 = t3R r ^ 4 := by exact_mod_cast hjq
  have hky_pos : 0 < ky := div_pos (sq_pos_of_pos h2p) (sq_pos_of_pos h3p)
  have hky_lt : ky < 1 := by
    dsimp only [ky]; rw [div_lt_one (sq_pos_of_pos h3p)]
    have : t2R y ^ 4 < t3R r ^ 4 := by linarith [pow_pos hv4p 4]
    by_contra hge; push Not at hge
    have : t3R r ^ 4 ≤ t2R y ^ 4 := by
      calc t3R r ^ 4 = (t3R r ^ 2) ^ 2 := by ring
        _ ≤ (t2R y ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hge 2
        _ = t2R y ^ 4 := by ring
    linarith
  have hky_comp : Real.sqrt (1 - ky ^ 2) = v4 ^ 2 / t3R r ^ 2 := by
    have h1 : 1 - ky ^ 2 = (v4 ^ 2 / t3R r ^ 2) ^ 2 := by
      dsimp only [ky]; field_simp [h3p.ne']; linear_combination -hjq_r
    rw [h1, Real.sqrt_sq (by positivity)]
  have hstep : ∀ w : ℝ, 0 < w → ∀ u4 : ℝ, 0 < u4 →
      theta4 (Complex.exp (↑Real.pi * I * ((w : ℂ) * I))) = (u4 : ℂ) →
      ∃ u4' : ℝ, 0 < u4' ∧ u4' ≤ t3R (Real.exp (-Real.pi * (2 * w))) ∧
        theta4 (Complex.exp (↑Real.pi * I * (((2 * w : ℝ) : ℂ) * I))) = (u4' : ℂ) ∧
        gaussEllipticIntegral (t3R (Real.exp (-Real.pi * w)) ^ 2) (u4 ^ 2) =
          gaussEllipticIntegral (t3R (Real.exp (-Real.pi * (2 * w))) ^ 2) (u4' ^ 2) := by
    intro w hw u4 hu4 hu4e
    obtain ⟨_, h3w, _, _, h3w_gt, _, _, _⟩ := theta_im hw
    obtain ⟨_, h3w2, _, _, _, _, ⟨u4', hu4'p, hu4'lt, hu4'e⟩, _⟩ :=
      theta_im (mul_pos two_pos hw)
    have hw_im : 0 < ((w : ℂ) * I).im := by simp only [mul_I_im, ofReal_re]; exact hw
    obtain ⟨_, hl_add, hl_mul⟩ := jacobi_quartic_and_landen.1 ((w : ℂ) * I) hw_im
    have hq2 : Complex.exp (↑Real.pi * I * ((w : ℂ) * I)) ^ 2 =
        Complex.exp (↑Real.pi * I * (((2 * w : ℝ) : ℂ) * I)) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hq2, h3w, hu4e, h3w2] at hl_add; rw [hq2, h3w, hu4e, hu4'e] at hl_mul
    have hadd_r : (t3R (Real.exp (-Real.pi * w)) ^ 2 + u4 ^ 2) / 2 =
        t3R (Real.exp (-Real.pi * (2 * w))) ^ 2 := by
      have : t3R (Real.exp (-Real.pi * w)) ^ 2 + u4 ^ 2 =
          2 * t3R (Real.exp (-Real.pi * (2 * w))) ^ 2 := by exact_mod_cast hl_add
      linarith
    have hmul_r : Real.sqrt (t3R (Real.exp (-Real.pi * w)) ^ 2 * u4 ^ 2) = u4' ^ 2 := by
      have h3wp : 0 < t3R (Real.exp (-Real.pi * w)) := lt_trans zero_lt_one h3w_gt
      rw [← mul_pow, Real.sqrt_sq (mul_pos h3wp hu4).le]
      exact_mod_cast hl_mul
    refine ⟨u4', hu4'p, hu4'lt.le, hu4'e, ?_⟩
    rw [gInt_agm (sq_pos_of_pos (lt_trans zero_lt_one h3w_gt))
      (sq_pos_of_pos hu4), hadd_r, hmul_r]
  have hiter : ∀ n : ℕ, ∃ un : ℝ, 0 < un ∧ un ≤ t3R (Real.exp (-Real.pi * (2 ^ n * y))) ∧
      theta4 (Complex.exp (↑Real.pi * I * (((2 ^ n * y : ℝ) : ℂ) * I))) = (un : ℂ) ∧
      (Real.exp (-Real.pi * (2 ^ n * y)) < 1 / 2 →
        1 - 4 * Real.exp (-Real.pi * (2 ^ n * y)) ≤ un) ∧
      gaussEllipticIntegral (t3R r ^ 2) (v4 ^ 2) =
        gaussEllipticIntegral (t3R (Real.exp (-Real.pi * (2 ^ n * y))) ^ 2) (un ^ 2) := by
    have h4_low : ∀ w : ℝ, 0 < w → ∀ u : ℝ,
        theta4 (Complex.exp (↑Real.pi * I * ((w : ℂ) * I))) = (u : ℂ) →
        Real.exp (-Real.pi * w) < 1 / 2 → 1 - 4 * Real.exp (-Real.pi * w) ≤ u := by
      intro w hw u hue hsmall; let s := Real.exp (-Real.pi * w)
      have hs0 : 0 < s := Real.exp_pos _; have hs1 : s < 1 := by linarith
      have hqeq : Complex.exp (↑Real.pi * I * ((w : ℂ) * I)) = (s : ℂ) := exp_pi_I_mul_I_y w
      rw [hqeq, theta4] at hue
      have hsc : ‖(s : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]; exact hs1
      have hsumm := summable_theta4 hsc
      obtain ⟨hp1, _⟩ := summable_int_iff_summable_nat_and_neg.mp hsumm
      have hsp : (u : ℂ) - 1 =
          (∑' m : ℕ, (-1 : ℂ) ^ ((m + 1 : ℕ) : ℤ) * (s : ℂ) ^ (((m + 1 : ℕ) : ℤ) ^ 2)) +
          (∑' m : ℕ, (-1 : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) *
            (s : ℂ) ^ ((-((m + 1 : ℕ) : ℤ)) ^ 2)) := by
        rw [← hue, ts_sp hsumm, hp1.tsum_eq_zero_add]
        simp only [Nat.cast_zero, zpow_zero, zero_pow (by omega : 2 ≠ 0), one_mul]
        ring
      have htail : ∀ sgn : ℕ → ℤ, (∀ m : ℕ, (sgn m).natAbs = m + 1) →
          ‖∑' m : ℕ, (-1 : ℂ) ^ (sgn m) * (s : ℂ) ^ ((sgn m) ^ 2)‖ ≤ 2 * s := by
        intro sgn hsgn
        have hbd : ∀ m : ℕ, ‖(-1 : ℂ) ^ (sgn m) * (s : ℂ) ^ ((sgn m) ^ 2)‖ ≤ s ^ (m + 1) := by
          intro m
          rw [norm_mul, zsq_pw, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le,
            hsgn m]
          have h1 : ‖(-1 : ℂ) ^ (sgn m)‖ = 1 := by
            rcases Int.even_or_odd (sgn m) with he | ho
            · rw [he.neg_one_zpow, norm_one]
            · rw [ho.neg_one_zpow, norm_neg, norm_one]
          rw [h1, one_mul]
          exact pow_le_pow_of_le_one hs0.le hs1.le (Nat.le_self_pow (by omega) _)
        have hgs : Summable (fun m : ℕ => s ^ (m + 1)) :=
          ((summable_geometric_of_lt_one hs0.le hs1).mul_left s).congr fun m => (pow_succ' s m).symm
        calc ‖∑' m : ℕ, (-1 : ℂ) ^ (sgn m) * (s : ℂ) ^ ((sgn m) ^ 2)‖
            ≤ ∑' m : ℕ, s ^ (m + 1) :=
              (norm_tsum_le_tsum_norm
                (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hgs)).trans
                ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hgs).tsum_le_tsum
                  hbd hgs)
          _ = s / (1 - s) := by
              have : (fun m : ℕ => s ^ (m + 1)) = fun m : ℕ => s * s ^ m := funext (pow_succ' s)
              rw [this, tsum_mul_left, tsum_geometric_of_lt_one hs0.le hs1, ← div_eq_mul_inv]
          _ ≤ 2 * s := by
              rw [div_le_iff₀ (by linarith)]
              linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (1 - s) by linarith) hs0.le]
      have hnorm : |u - 1| ≤ 4 * s := by
        have hc : ‖(u : ℂ) - 1‖ ≤ 4 * s := by
          rw [hsp]
          linarith [norm_add_le
            (∑' m : ℕ, (-1 : ℂ) ^ ((m + 1 : ℕ) : ℤ) * (s : ℂ) ^ (((m + 1 : ℕ) : ℤ) ^ 2))
            (∑' m : ℕ, (-1 : ℂ) ^ (-(m + 1 : ℕ) : ℤ) * (s : ℂ) ^ ((-(m + 1 : ℕ) : ℤ) ^ 2)),
            htail (fun m => ((m + 1 : ℕ) : ℤ)) (fun m => Int.natAbs_natCast (m + 1)),
            htail (fun m => -((m + 1 : ℕ) : ℤ)) (fun m => by
              rw [Int.natAbs_neg, Int.natAbs_natCast])]
        have : ‖((u - 1 : ℝ) : ℂ)‖ = |u - 1| := Complex.norm_real (u - 1)
        push_cast at this; linarith
      linarith [(abs_le.mp hnorm).1]
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]; exact ⟨v4, hv4p, hv4lt.le, hv4e, h4_low y hy v4 hv4e, rfl⟩
    | succ m ih =>
      obtain ⟨um, hump, _, hume, _, hgeq⟩ := ih
      obtain ⟨um', hum'p, hum'le, hum'e, hst⟩ := hstep (2 ^ m * y) (by positivity) um hump hume
      rw [show 2 * (2 ^ m * y) = 2 ^ (m + 1) * y by rw [pow_succ', mul_assoc]] at hum'le hum'e hst
      exact ⟨um', hum'p, hum'le, hum'e,
        h4_low (2 ^ (m + 1) * y) (by positivity) um' hum'e, hgeq.trans hst⟩
  have h3_up : ∀ s : ℝ, 0 < s → s < 1 / 2 → t3R s ≤ 1 + 4 * s :=
    fun _ hs0 hs12 => t3R_ub hs0 hs12
  have hg_val : gaussEllipticIntegral (t3R r ^ 2) (v4 ^ 2) = Real.pi / 2 := by
    have hrn_tend : Tendsto (fun n : ℕ => Real.exp (-Real.pi * (2 ^ n * y))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h2n : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt one_lt_two
      have hmul : Tendsto (fun n : ℕ => Real.pi * y * (2 : ℝ) ^ n) atTop atTop :=
        Tendsto.const_mul_atTop (mul_pos Real.pi_pos hy) h2n
      exact tendsto_neg_atTop_atBot.comp hmul |>.congr fun n => by
        dsimp only [Function.comp_apply]; ring
    have hlo_t : Tendsto
        (fun n : ℕ => Real.pi / (2 * (1 + 4 * Real.exp (-Real.pi * (2 ^ n * y))) ^ 2))
        atTop (𝓝 (Real.pi / 2)) := by
      simpa only [← div_eq_mul_inv, mul_zero, add_zero, one_pow, mul_one] using
        (((((hrn_tend.const_mul 4).const_add (1 : ℝ)).pow 2).const_mul (2 : ℝ)).inv₀
          (by norm_num)).const_mul Real.pi
    have hhi_t : Tendsto
        (fun n : ℕ => Real.pi / (2 * (1 - 4 * Real.exp (-Real.pi * (2 ^ n * y))) ^ 2))
        atTop (𝓝 (Real.pi / 2)) := by
      simpa only [← div_eq_mul_inv, mul_zero, sub_zero, one_pow, mul_one] using
        (((((tendsto_const_nhds (x := (1 : ℝ))).sub (hrn_tend.const_mul 4)).pow 2).const_mul
          (2 : ℝ)).inv₀ (by norm_num)).const_mul Real.pi
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp hrn_tend).2 (1 / 8) (by norm_num))
    have hconst_t : Tendsto
        (fun _n : ℕ => gaussEllipticIntegral (t3R r ^ 2) (v4 ^ 2))
        atTop (𝓝 (Real.pi / 2)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t
        (Filter.eventually_atTop.mpr ⟨N0, fun n hn => ?_⟩)
        (Filter.eventually_atTop.mpr ⟨N0, fun n hn => ?_⟩)
      · obtain ⟨un, hunp, hunle, _, _, hge⟩ := hiter n
        let sn := Real.exp (-Real.pi * (2 ^ n * y)); have hsn : sn < 1 / 8 := hN0 n hn
        have h3up := h3_up sn (Real.exp_pos _) (by linarith)
        obtain ⟨_, _, _, _, h3ngt, _, _, _⟩ :=
          theta_im (mul_pos (by positivity : (0 : ℝ) < 2 ^ n) hy)
        have h3np : 0 < t3R sn := lt_trans zero_lt_one h3ngt
        have hb1 := (gInt_bds (sq_pos_of_pos h3np) (sq_pos_of_pos hunp)
          (pow_le_pow_left₀ hunp.le hunle 2)).1
        rw [hge]
        refine le_trans ?_ hb1
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3np.le h3up 2) zero_le_two)
      · obtain ⟨un, hunp, hunle, _, hunlow, hge⟩ := hiter n
        let sn := Real.exp (-Real.pi * (2 ^ n * y)); have hsn : sn < 1 / 8 := hN0 n hn
        have hlow := hunlow (by linarith)
        have hlowp : 0 < 1 - 4 * sn := by linarith
        obtain ⟨_, _, _, _, h3ngt, _, _, _⟩ :=
          theta_im (mul_pos (by positivity : (0 : ℝ) < 2 ^ n) hy)
        have h3np : 0 < t3R sn := lt_trans zero_lt_one h3ngt
        have hb2 := (gInt_bds (sq_pos_of_pos h3np) (sq_pos_of_pos hunp)
          (pow_le_pow_left₀ hunp.le hunle 2)).2
        rw [hge]
        refine le_trans hb2 ?_
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlowp.le hlow 2) zero_le_two)
    exact tendsto_nhds_unique tendsto_const_nhds hconst_t
  refine ⟨⟨hky_pos, hky_lt⟩, ?_⟩
  rw [eK_gauss hky_pos.le hky_lt, gInt_symm, hky_comp, ← hg_val,
    gaussEllipticIntegral, gaussEllipticIntegral, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hscale : 1 ^ 2 * Real.sin θ ^ 2 + (v4 ^ 2 / t3R r ^ 2) ^ 2 * Real.cos θ ^ 2 =
      (1 / t3R r ^ 2) ^ 2 *
        (t3R r ^ 4 * Real.sin θ ^ 2 + v4 ^ 4 * Real.cos θ ^ 2) := by
    field_simp [h3p.ne']
  have hs_pos : 0 < t3R r ^ 4 * Real.sin θ ^ 2 + v4 ^ 4 * Real.cos θ ^ 2 := by
    linarith [gden_pos (sq_pos_of_pos h3p) (sq_pos_of_pos hv4p) θ]
  rw [hscale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    show (t3R r ^ 2) ^ 2 = t3R r ^ 4 by ring,
    show (v4 ^ 2) ^ 2 = v4 ^ 4 by ring]
  have hs_ne := (Real.sqrt_pos.mpr hs_pos).ne'; field_simp [h3p.ne', hs_ne]

/-- Jacobi's elliptic-integral inversion theorem via the Gauss-Landen AGM: for every elliptic
modulus `k ∈ (0, 1)`, both `K(k)` and `K'(k) = K(√(1 - k^2))` are strictly positive, the period
`τ(k) = i K'(k) / K(k)` lies in the upper half-plane, `ϑ_3(q(k))^2 = 2 K(k) / π`, and the modular
lambda invariant recovers `λ(τ(k)) = k^2` together with `1 - λ(τ(k)) = 1 - k^2`. -/
theorem jacobi_elliptic_inversion (k : ℝ) (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    let k' := Real.sqrt (1 - k ^ 2)
    0 < ellipticK k ∧ 0 < ellipticK k' ∧ 0 < (ellipticTau k).im ∧ (nomeFifth k) ^ 5 = nome k ∧
      theta3 (nome k) ^ 2 = ((2 * ellipticK k / Real.pi : ℝ) : ℂ) ∧
      modularLambda (ellipticTau k) = ((k ^ 2 : ℝ) : ℂ) := by
  intro k'
  have hcomp_mem : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Real.sqrt (1 - s ^ 2) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro s hs; have hs2 : s ^ 2 < 1 := pow_lt_one₀ hs.1.le hs.2 (by omega)
    exact ⟨Real.sqrt_pos.mpr (by linarith),
      (Real.sqrt_lt_sqrt_iff (by linarith)).mpr (by linarith [sq_pos_of_pos hs.1]) |>.trans_eq
        Real.sqrt_one⟩
  have htheta_agm := theta_agm
  let kfun : ℝ → ℝ := fun y => t2R y ^ 2 / t3R (Real.exp (-Real.pi * y)) ^ 2
  have hkfun_inv : ∀ y : ℝ, 0 < y → Real.sqrt (1 - kfun y ^ 2) = kfun (1 / y) ∧
        ellipticK (Real.sqrt (1 - kfun y ^ 2)) / ellipticK (kfun y) = y := by
    intro y hy; have hy' : 0 < 1 / y := one_div_pos.mpr hy
    have hτ_im : 0 < ((y : ℂ) * I).im := by simp only [mul_I_im, ofReal_re]; exact hy
    have hS_lam := (mlam_p hτ_im).2.2.2.1
    have hinv_eq : (-1 : ℂ) / ((y : ℂ) * I) = ((1 / y : ℝ) : ℂ) * I := by
      have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      have hI0 : (I : ℂ) ≠ 0 := I_ne_zero; push_cast; field_simp [hy0, hI0]; exact I_sq.symm
    have hlam_cast : ∀ w : ℝ, 0 < w → modularLambda ((w : ℂ) * I) = ((kfun w ^ 2 : ℝ) : ℂ) := by
      intro w hw
      obtain ⟨_, h3w, h2w, _, _, _, _, _⟩ := theta_im hw
      rw [modularLambda, h2w, h3w, div_pow, ← pow_mul, ← pow_mul]; push_cast; rfl
    rw [hinv_eq, hlam_cast y hy, hlam_cast (1 / y) hy'] at hS_lam
    have hsum1 : kfun (1 / y) ^ 2 = 1 - kfun y ^ 2 := by exact_mod_cast hS_lam
    have hky' := (htheta_agm (1 / y) hy').1
    have hcomp_eq : Real.sqrt (1 - kfun y ^ 2) = kfun (1 / y) := by
      rw [← hsum1, Real.sqrt_sq hky'.1.le]
    refine ⟨hcomp_eq, ?_⟩
    rw [hcomp_eq, (htheta_agm (1 / y) hy').2, (htheta_agm y hy).2]
    have hs3 := (theta_S hτ_im).1
    obtain ⟨_, h3y, _, _, h3ygt, _, _, _⟩ := theta_im hy
    obtain ⟨_, h3y', _, _, _, _, _, _⟩ := theta_im hy'
    have hs3_sq := congrArg (· ^ 2) hs3
    rw [hinv_eq, h3y', h3y, mul_pow, ← Complex.cpow_nat_mul,
      show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by norm_num, Complex.cpow_one,
      show -I * ((y : ℂ) * I) = (y : ℂ) by linear_combination -(y : ℂ) * (I_sq : I ^ 2 = -1)]
      at hs3_sq
    have h3_rel : t3R (Real.exp (-Real.pi * (1 / y))) ^ 2 =
        y * t3R (Real.exp (-Real.pi * y)) ^ 2 := by exact_mod_cast hs3_sq
    rw [h3_rel]; have h3p : 0 < t3R (Real.exp (-Real.pi * y)) := lt_trans zero_lt_one h3ygt
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    simp only [neg_mul] at h3p ⊢; field_simp [h3p.ne', hpi]
  obtain ⟨y, hy, hyk⟩ : ∃ y : ℝ, 0 < y ∧ kfun y = k := by
    have hkfun_cont : ContinuousOn kfun (Set.Ioi 0) := by
      intro w hw; have hw_im : 0 < ((w : ℂ) * I).im := by simp only [mul_I_im, ofReal_re]; exact hw
      have hc2 : ContinuousAt (fun u : ℝ => (theta2Tau ((u : ℂ) * I)).re) w := by
        have h1 : ContinuousAt (fun z : ℂ => Complex.exp (↑Real.pi * I * z / 4)) ((w : ℂ) * I) :=
          (((continuousAt_const.mul continuousAt_id).div_const 4)).cexp
        have h2 : ContinuousAt (fun z : ℂ => jacobiTheta₂ (z / 2) z) ((w : ℂ) * I) :=
          ContinuousAt.comp (g := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
            (f := fun z : ℂ => (z / 2, z))
              (continuousAt_jacobiTheta₂ (((w : ℂ) * I) / 2) hw_im)
            ((continuousAt_id.div_const 2).prodMk continuousAt_id)
        have h2t : ContinuousAt theta2Tau ((w : ℂ) * I) :=
          (h1.mul h2).congr (Filter.eventually_of_mem
            ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw_im)
            fun z hz => (t2_eq_jT2 z hz).symm)
        exact Complex.continuous_re.continuousAt.comp
          (h2t.comp (f := fun u : ℝ => (u : ℂ) * I)
            (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
      have hc3 : ContinuousAt
          (fun u : ℝ => (theta3 (Complex.exp (↑Real.pi * I * ((u : ℂ) * I)))).re) w := by
        have h3t : ContinuousAt (fun z : ℂ => theta3 (Complex.exp (↑Real.pi * I * z)))
            ((w : ℂ) * I) := by
          exact (ContinuousAt.comp (g := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
            (f := fun z : ℂ => ((0 : ℂ), z)) (continuousAt_jacobiTheta₂ 0 hw_im)
            (continuousAt_const.prodMk continuousAt_id)).congr
            (Filter.Eventually.of_forall fun z => (t3_eq_jT2 z).symm)
        exact Complex.continuous_re.continuousAt.comp
          (h3t.comp (f := fun u : ℝ => (u : ℂ) * I)
            (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
      obtain ⟨_, h3w, _, _, h3wgt, _, _, _⟩ := theta_im hw
      have h3ne : (theta3 (Complex.exp (↑Real.pi * I * ((w : ℂ) * I)))).re ^ 2 ≠ 0 := by
        rw [h3w, ofReal_re]; exact (sq_pos_of_pos (lt_trans zero_lt_one h3wgt)).ne'
      have hrat : ContinuousAt kfun w := ((hc2.pow 2).div (hc3.pow 2) h3ne).congr
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hw) fun u hu => by
          obtain ⟨_, h3u, h2u, _, _, _, _, _⟩ := theta_im hu
          dsimp only [Pi.div_apply, Pi.pow_apply, kfun]; rw [h2u, h3u, ofReal_re, ofReal_re])
      exact hrat.continuousWithinAt
    have hkfun_ub : ∀ w : ℝ, 1 ≤ w → kfun w ≤ 16 * Real.exp (-Real.pi * w / 2) := by
      intro w hw
      obtain ⟨_, _, _, h2p, h3gt, _, _, _⟩ := theta_im (lt_of_lt_of_le one_pos hw)
      let sw := Real.exp (-Real.pi * w); have hsw0 : 0 < sw := Real.exp_pos _
      have hsw_half : sw ≤ 1 / 2 := by
        have h2w : 2 ≤ Real.pi * w :=
          le_trans Real.two_le_pi (le_mul_of_one_le_right Real.pi_pos.le hw)
        calc sw ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 1 / 2 := by
              rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
              linarith [Real.add_one_le_exp (2 : ℝ)]
      have hser : ∑' n : ℕ, sw ^ (n * (n + 1)) ≤ 2 := by
        calc ∑' n : ℕ, sw ^ (n * (n + 1))
            ≤ ∑' n : ℕ, sw ^ n := by
              have hsw1 : sw < 1 := by linarith
              have hle : ∀ n : ℕ, sw ^ (n * (n + 1)) ≤ sw ^ n := fun n =>
                pow_le_pow_of_le_one hsw0.le hsw1.le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
              have hgs := summable_geometric_of_lt_one hsw0.le hsw1
              exact (Summable.of_nonneg_of_le (fun _ => pow_nonneg hsw0.le _) hle hgs).tsum_le_tsum
                hle hgs
          _ = 1 / (1 - sw) := by rw [tsum_geometric_of_lt_one hsw0.le (by linarith), one_div]
          _ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h2ub : t2R w ≤ 4 * Real.exp (-Real.pi * w / 4) := by
        rw [t2R]; have he := (Real.exp_pos (-Real.pi * w / 4)).le
        linarith [mul_le_mul_of_nonneg_left hser (mul_nonneg zero_le_two he)]
      dsimp only [kfun]
      calc t2R w ^ 2 / t3R sw ^ 2
          ≤ t2R w ^ 2 / 1 :=
            div_le_div_of_nonneg_left (sq_nonneg _) one_pos (one_le_pow₀ h3gt.le)
        _ ≤ (4 * Real.exp (-Real.pi * w / 4)) ^ 2 := by
            rw [div_one]; exact pow_le_pow_left₀ h2p.le h2ub 2
        _ = 16 * Real.exp (-Real.pi * w / 2) := by
            rw [mul_pow, ← Real.exp_nat_mul, show (4 : ℝ) ^ 2 = 16 by norm_num]
            congr 2; push_cast; ring
    have ht0 : Tendsto (fun w : ℝ => 16 * Real.exp (-Real.pi * w / 2)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun w : ℝ => -Real.pi * w / 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp
          (Tendsto.const_mul_atTop (half_pos Real.pi_pos) tendsto_id)).congr
          fun w => by dsimp only [Function.comp_apply, id]; ring
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp hlin).const_mul (16 : ℝ)
    obtain ⟨M1, hM1⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht0).2 k hk.1)
    let y_hi := max 1 M1; have hy_hi_pos : 0 < y_hi := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h_hi : kfun y_hi ≤ k :=
      le_trans (hkfun_ub y_hi (le_max_left _ _)) (hM1 y_hi (le_max_right _ _)).le
    obtain ⟨M2, hM2⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp ht0).2 k' (hcomp_mem k hk).1)
    let y_lo := 1 / max (max 1 M2) y_hi
    have hM2_pos : 0 < max (max 1 M2) y_hi := lt_of_lt_of_le hy_hi_pos (le_max_right _ _)
    have hy_lo_pos : 0 < y_lo := one_div_pos.mpr hM2_pos
    have hylo_le_hi : y_lo ≤ y_hi := by
      dsimp only [y_lo]
      have h1 : 1 ≤ max (max 1 M2) y_hi := le_trans (le_max_left 1 M2) (le_max_left _ _)
      exact le_trans (one_div_le_one_div_of_le one_pos h1) (by
        rw [one_div_one]; exact le_max_left 1 M1)
    have h_lo : k ≤ kfun y_lo := by
      let W := max (max 1 M2) y_hi; have hW_pos : 0 < W := hM2_pos
      have hinv_lo : 1 / y_lo = W := one_div_one_div W
      have hkW : kfun W < k' := lt_of_le_of_lt
        (hkfun_ub W (le_trans (le_max_left 1 M2) (le_max_left _ _)))
        (hM2 W (le_trans (le_max_right 1 M2) (le_max_left _ _)))
      have hcomp_lo : Real.sqrt (1 - kfun y_lo ^ 2) = kfun W := by
        rw [← hinv_lo]; exact (hkfun_inv y_lo hy_lo_pos).1
      rw [← hcomp_lo] at hkW
      have hsq_lt : 1 - kfun y_lo ^ 2 < 1 - k ^ 2 := by
        have h1 := pow_lt_pow_left₀ hkW (Real.sqrt_nonneg _) (by omega : 2 ≠ 0)
        have hk2 : k ^ 2 < 1 := pow_lt_one₀ hk.1.le hk.2 (by omega)
        have hylo_m := (htheta_agm y_lo hy_lo_pos).1
        have hylo2 : kfun y_lo ^ 2 < 1 := pow_lt_one₀ hylo_m.1.le hylo_m.2 (by omega)
        rwa [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] at h1
      have hylo_pos : 0 < kfun y_lo := (htheta_agm y_lo hy_lo_pos).1.1
      by_contra hlt; push Not at hlt
      linarith [pow_lt_pow_left₀ hlt hylo_pos.le (by omega : 2 ≠ 0)]
    obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' hylo_le_hi
      (hkfun_cont.mono fun u hu => lt_of_lt_of_le hy_lo_pos hu.1) ⟨h_hi, h_lo⟩
    exact ⟨y, lt_of_lt_of_le hy_lo_pos hy_mem.1, hy_eq⟩
  have hKk : 0 < ellipticK k := eK_pos hk
  have hKk' : 0 < ellipticK k' := eK_pos (hcomp_mem k hk)
  have hy_eq : ellipticK k' / ellipticK k = y := by
    dsimp only [k']; rw [← hyk]; exact (hkfun_inv y hy).2
  have htau_eq : ellipticTau k = (y : ℂ) * I := by rw [ellipticTau, hy_eq]
  have htau_im : 0 < (ellipticTau k).im := by
    rw [htau_eq]; simp only [mul_I_im, ofReal_re]; exact hy
  have hfifth : nomeFifth k ^ 5 = nome k := by
    rw [nomeFifth, nome, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨_, h3y, h2y, _, _, _, _, _⟩ := theta_im hy
  have h3_K : theta3 (nome k) ^ 2 = ((2 * ellipticK k / Real.pi : ℝ) : ℂ) := by
    have hKeq := (htheta_agm y hy).2
    rw [show t2R y ^ 2 / t3R (Real.exp (-Real.pi * y)) ^ 2 = k from hyk] at hKeq
    rw [nome, htau_eq, h3y, ← Complex.ofReal_pow]; congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; rw [hKeq]; field_simp [hpi]
  have hlam_k : modularLambda (ellipticTau k) = ((k ^ 2 : ℝ) : ℂ) := by
    rw [htau_eq, modularLambda, h2y, h3y, ← hyk, div_pow, ← pow_mul, ← pow_mul]; push_cast; rfl
  exact ⟨hKk, hKk', htau_im, hfifth, h3_K, hlam_k⟩

end

/-- The theta-parameter denominator
`ϑ(ζ_5^n q^{1/5})^2 - 4 ϑ(q)^2 + 5 ϑ(q^5)^2` shared by Formulas I, II, and III. -/
noncomputable def thetaParamDenom (θ : ℂ → ℂ) (q15 q : ℂ) (n : Fin 5) : ℂ :=
  θ (zeta5 ^ (n : ℕ) * q15) ^ 2 - 4 * θ q ^ 2 + 5 * θ (q ^ 5) ^ 2

/-- The five-dissection theta parameter
`u_n = (ϑ(ζ_5^n q^{1/5}) ϑ(q^5) - ϑ(q)^2) / (ϑ(ζ_5^n q^{1/5})^2 - 4 ϑ(q)^2 + 5 ϑ(q^5)^2)`
indexing the five roots of the Bring quintic as `n` ranges over `Fin 5`. -/
noncomputable def thetaParam (θ : ℂ → ℂ) (q15 q : ℂ) (n : Fin 5) : ℂ :=
  (θ (zeta5 ^ (n : ℕ) * q15) * θ (q ^ 5) - θ q ^ 2) / thetaParamDenom θ q15 q n

/-- The Bring--Legendre octic relation for the elliptic modulus `k` of Formula I:
`256 k^8 - 512 k^6 + (384 + c^4) k^4 - (128 + c^4) k^2 + 16 = 0`. -/
noncomputable def bringOctic (c k : ℝ) : Prop :=
  256 * k ^ 8 - 512 * k ^ 6 + (384 + c ^ 4) * k ^ 4 - (128 + c ^ 4) * k ^ 2 + 16 = 0

/-- The explicit closed-form elliptic modulus `k ∈ (0, 1)` of Formula I for `x^5 + 5 x + c = 0`. -/
noncomputable def modulusI (c : ℝ) : ℝ :=
  Real.sqrt (1 / 2 + c * Real.sqrt (-c ^ 2 + Real.sqrt (c ^ 4 + 256)) / (16 * Real.sqrt 2))

/-- Formula I for the five roots of the Bring quintic `x^5 + 5 x + c = 0`, expressed solely in
terms of `ϑ_3`. -/
noncomputable def rootI (c k : ℝ) (n : Fin 5) : ℂ :=
  -(c : ℂ) * bringFactor (thetaParam theta3 (nomeFifth k) (nome k) n)

/-- Hermite's quartic relation for the elliptic modulus `k` of Formula II:
`k^4 + (c / 2)^2 k^3 + 2 k^2 - (c / 2)^2 k + 1 = 0`. -/
noncomputable def bringQuartic (c k : ℝ) : Prop :=
  k ^ 4 + (c / 2) ^ 2 * k ^ 3 + 2 * k ^ 2 - (c / 2) ^ 2 * k + 1 = 0

/-- The trigonometric elliptic modulus `k = tan((1 / 4) arcsin(16 / c^2)) ∈ (0, 1)` of Formula II
for `x^5 - 5 x + c = 0` with `|c| ≥ 4`. -/
noncomputable def modulusIITrig (c : ℝ) : ℝ :=
  Real.tan (1 / 4 * Real.arcsin (16 / c ^ 2))

/-- The nested-radical elliptic modulus of Formula II for `x^5 - 5 x + c = 0` (which lies in
`(0, 1)` and equals `modulusIITrig c` for `c ≥ 4`, and equals `1 / modulusIITrig c > 1` for
`c ≤ -4`). -/
noncomputable def modulusIIRad (c : ℝ) : ℝ :=
  Real.sqrt
    ((Real.sqrt 2 * c - Real.sqrt (c ^ 2 + Real.sqrt (c ^ 4 - 256))) /
      (Real.sqrt 2 * c + Real.sqrt (c ^ 2 + Real.sqrt (c ^ 4 - 256))))

/-- Formula II for the five roots of the Bring quintic `x^5 - 5 x + c = 0`, expressed solely in
terms of `ϑ_4`. -/
noncomputable def rootII (c k : ℝ) (n : Fin 5) : ℂ :=
  (c : ℂ) * bringFactor (thetaParam theta4 (nomeFifth k) (nome k) n)

/-- Formula I evaluated at an arbitrary upper-half-plane period ratio `τ` and complex parameter
`c`, using `q = exp(π i τ)` and `q^{1/5} = exp(π i τ / 5)`. -/
noncomputable def rootITau (c τ : ℂ) (n : Fin 5) : ℂ :=
  -c * bringFactor
    (thetaParam theta3 (Complex.exp (Real.pi * Complex.I * τ / 5))
      (Complex.exp (Real.pi * Complex.I * τ)) n)

/-- Formula II evaluated at an arbitrary upper-half-plane period ratio `τ` and complex parameter
`c`, using `q = exp(π i τ)` and `q^{1/5} = exp(π i τ / 5)`; extends Formula II across the
three-real-root casus irreducibilis `0 < |c| < 4`. -/
noncomputable def rootIITau (c τ : ℂ) (n : Fin 5) : ℂ :=
  c * bringFactor
    (thetaParam theta4 (Complex.exp (Real.pi * Complex.I * τ / 5))
      (Complex.exp (Real.pi * Complex.I * τ)) n)

/-- The complementary period ratio `τ'(k) = -1 / τ(k) = i K(k) / K(k')` in the upper half-plane,
governing the `ϑ_2` variants of Formula III. -/
noncomputable def compTau (k : ℝ) : ℂ :=
  -1 / ellipticTau k

/-- Naive Formula III using the principal-branch nome series `ϑ_2(ζ_5^n (q')^{1/5})` at the
complementary nome `q' = exp(π i τ'(k))`: yields the real root at `n = 0` but fails for all
`n ∈ {1, 2, 3, 4}` because `ϑ_2` carries the fractional factor `q^{1/4}`. -/
noncomputable def rootIIIPrincipal (c k : ℝ) (n : Fin 5) : ℂ :=
  (c : ℂ) * bringFactor
    (thetaParam theta2 (Complex.exp (Real.pi * Complex.I * compTau k / 5))
      (Complex.exp (Real.pi * Complex.I * compTau k)) n)

/-- Naive upper-half-plane shift `ϑ_2((τ' + 2 n) / 5)` for Formula III: yields exact roots of
`x^5 - 5 x + c = 0` at `n = 0` and `n = 4` (since `2 · 4 = 8 · 1`), and fails for `n ∈ {1, 2, 3}`.
-/
noncomputable def rootIIITauShift (c k : ℝ) (n : Fin 5) : ℂ :=
  let τ' := compTau k; let a := theta2Tau ((τ' + 2 * (n : ℕ)) / 5)
  let b := theta2Tau τ'; let d := theta2Tau (5 * τ')
  (c : ℂ) * bringFactor ((a * d - b ^ 2) / (a ^ 2 - 4 * b ^ 2 + 5 * d ^ 2))

/-- Five-root modular-shift `ϑ_2` completion transferring each index `n` of Formula II via Jacobi's
imaginary transformation `τ'_n = -1 / (τ(k) + 2 n)`. -/
noncomputable def rootIIIModular (c k : ℝ) (n : Fin 5) : ℂ :=
  let τ' := -1 / (ellipticTau k + 2 * (n : ℕ)); let a := theta2Tau (τ' / 5)
  let b := theta2Tau τ'; let d := theta2Tau (5 * τ')
  (c : ℂ) * bringFactor ((a * d - b ^ 2) / (a ^ 2 - 4 * b ^ 2 + 5 * d ^ 2))

/-- Single-modulus five-root Formula III expressed solely in terms of the single-valued
quarter-nome series `ϑ_2(t) = 2 t ∑_{m ≥ 0} t^{4 m(m+1)}` at `t = (q')^{1/20} = exp(π i τ'(k)/20)`
(equivalently `ϑ_2((τ' + 8 n) / 5)` at the single fixed complementary period `τ' = -1 / τ(k)`),
with the identical `thetaParam` algebraic shape as Formulas I and II. -/
noncomputable def rootIIIQuarter (c k : ℝ) (n : Fin 5) : ℂ :=
  let t := Complex.exp (Real.pi * Complex.I * compTau k / 20)
  (c : ℂ) * bringFactor (thetaParam theta2Quarter t (t ^ 5) n)

/-- The even-spin-structure `Γ(2)` Bring--Legendre invariant attached to `ϑ_3`:
`I_3(λ) = 16 (2 λ - 1)^4 / (λ (1 - λ))`. -/
noncomputable def spinInvariant3 (lam : ℂ) : ℂ :=
  16 * (2 * lam - 1) ^ 4 / (lam * (1 - lam))

/-- The even-spin-structure `Γ(2)` Bring--Legendre invariant attached to `ϑ_4`:
`I_4(λ) = 16 (1 + λ)^4 / (λ (1 - λ)^2)`. -/
noncomputable def spinInvariant4 (lam : ℂ) : ℂ :=
  16 * (1 + lam) ^ 4 / (lam * (1 - lam) ^ 2)

/-- The even-spin-structure `Γ(2)` Bring--Legendre invariant attached to `ϑ_2`:
`I_2(λ) = 16 (λ - 2)^4 / (λ^2 (1 - λ))`. -/
noncomputable def spinInvariant2 (lam : ℂ) : ℂ :=
  16 * (lam - 2) ^ 4 / (lam ^ 2 * (1 - lam))

/-- Klein's modular `j`-invariant expressed as a rational function of `λ`:
`j(λ) = 256 (1 - λ + λ^2)^3 / (λ^2 (1 - λ)^2)`. -/
noncomputable def kleinJFromLambda (lam : ℂ) : ℂ :=
  256 * (1 - lam + lam ^ 2) ^ 3 / (lam ^ 2 * (1 - lam) ^ 2)

/-- The Bring--Legendre octic polynomial over `ℚ` associated with Formula I:
`256 X^8 - 512 X^6 + (384 + c^4) X^4 - (128 + c^4) X^2 + 16`. -/
noncomputable def bringOcticRatPoly (c : ℚ) : Polynomial ℚ :=
  256 * Polynomial.X ^ 8 - 512 * Polynomial.X ^ 6 + Polynomial.C (384 + c ^ 4) * Polynomial.X ^ 4 -
    Polynomial.C (128 + c ^ 4) * Polynomial.X ^ 2 + 16

section
open Complex Polynomial Filter Topology
private lemma ep5_5 (τ : ℂ) :
    exp (↑Real.pi * I * τ / 5) ^ 5 = exp (↑Real.pi * I * τ) := by
  rw [← exp_nat_mul]; congr 1; push_cast; ring
private lemma star_theta3 (q : ℂ) :
    starRingEnd ℂ (theta3 q) = theta3 (starRingEnd ℂ q) := by
  simp only [theta3, conj_tsum, map_zpow₀]
private lemma star_theta4 (q : ℂ) :
    starRingEnd ℂ (theta4 q) = theta4 (starRingEnd ℂ q) := by
  rw [← t3_ng, star_theta3, map_neg, t3_ng]
private lemma st_t2Q (t : ℂ) :
    starRingEnd ℂ (theta2Quarter t) = theta2Quarter (starRingEnd ℂ t) := by
  simp only [theta2Quarter, map_mul, map_ofNat, conj_tsum, map_pow]
private lemma st_bF (u : ℂ) :
    starRingEnd ℂ (bringFactor u) = bringFactor (starRingEnd ℂ u) := by
  simp only [bringFactor, map_div₀, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
private lemma star_zeta5_pow_fin5 (n : Fin 5) :
    starRingEnd ℂ (zeta5 ^ (n : ℕ)) = zeta5 ^ (((-n : Fin 5) : ℕ)) := by
  rw [map_pow, star_zeta5, ← pow_mul, z5_pmod]
  fin_cases n <;> rfl
private lemma st_tPar {θ : ℂ → ℂ}
    (hθ : ∀ z : ℂ, starRingEnd ℂ (θ z) = θ (starRingEnd ℂ z))
    {p q : ℂ} (hp : starRingEnd ℂ p = p) (hq : starRingEnd ℂ q = q) (n : Fin 5) :
    starRingEnd ℂ (thetaParam θ p q n) = thetaParam θ p q (-n) := by
  simp only [thetaParam, thetaParamDenom, map_div₀, map_sub, map_add, map_pow, map_mul,
    map_ofNat, hθ, hp, hq]
  simp only [← map_pow (starRingEnd ℂ) zeta5, star_zeta5_pow_fin5]
private lemma theta3_real_of_real {r : ℝ} (hr : |r| < 1) :
    ∃ v : ℝ, theta3 (r : ℂ) = (v : ℂ) :=
  ⟨(theta3 (r : ℂ)).re, by
    have _ := hr
    have hc : starRingEnd ℂ (theta3 (r : ℂ)) = theta3 (r : ℂ) := by rw [star_theta3, conj_ofReal]
    exact (conj_eq_iff_re.mp hc).symm⟩
private lemma theta4_real_of_real {r : ℝ} :
    ∃ v : ℝ, theta4 (r : ℂ) = (v : ℂ) :=
  ⟨(theta4 (r : ℂ)).re, by
    have hc : starRingEnd ℂ (theta4 (r : ℂ)) = theta4 (r : ℂ) := by rw [star_theta4, conj_ofReal]
    exact (conj_eq_iff_re.mp hc).symm⟩
private lemma bq_ne0 {b d : ℂ} (hd : d ≠ 0)
    (hb : ∃ br : ℝ, b = (br : ℂ)) (hd_r : ∃ dr : ℝ, d = (dr : ℂ)) :
    b ^ 4 - 4 * b ^ 2 * d ^ 2 + 5 * d ^ 4 ≠ 0 := by
  rcases hb with ⟨br, rfl⟩
  rcases hd_r with ⟨dr, rfl⟩
  have hdr : dr ≠ 0 := fun h => hd (by simp only [h, ofReal_zero])
  have hpos : 0 < br ^ 4 - 4 * br ^ 2 * dr ^ 2 + 5 * dr ^ 4 := by
    have hdr4 : 0 < (dr ^ 2) ^ 2 := sq_pos_of_pos (sq_pos_of_ne_zero hdr)
    have hsq : br ^ 4 - 4 * br ^ 2 * dr ^ 2 + 5 * dr ^ 4 =
        (br ^ 2 - 2 * dr ^ 2) ^ 2 + (dr ^ 2) ^ 2 := by ring
    linarith only [hdr4, hsq, sq_nonneg (br ^ 2 - 2 * dr ^ 2)]
  intro h0
  have hr : br ^ 4 - 4 * br ^ 2 * dr ^ 2 + 5 * dr ^ 4 = 0 :=
    ofReal_injective (by push_cast; exact h0)
  linarith
private lemma nome_real_pos {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r5 : ℝ, 0 < r5 ∧ r5 < 1 ∧ nomeFifth k = (r5 : ℂ) ∧ nome k = ((r5 ^ 5 : ℝ) : ℂ) := by
  obtain ⟨hK, hKp, _, hpow5, _, _⟩ := jacobi_elliptic_inversion k hk
  let y : ℝ := ellipticK (Real.sqrt (1 - k ^ 2)) / ellipticK k; have hy : 0 < y := div_pos hKp hK
  refine ⟨Real.exp (-Real.pi * y / 5), Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by linarith [mul_pos Real.pi_pos hy]), ?_, ?_⟩
  · rw [nomeFifth, ellipticTau, ofReal_exp]
    congr 1
    have hI2 : I * I = -1 := I_mul_I; dsimp only [y]; push_cast
    linear_combination (↑Real.pi * (↑(ellipticK (Real.sqrt (1 - k ^ 2))) /
      ↑(ellipticK k)) / 5) * hI2
  · rw [← hpow5]
    have h1 : nomeFifth k = ((Real.exp (-Real.pi * y / 5) : ℝ) : ℂ) := by
      rw [nomeFifth, ellipticTau, ofReal_exp]; congr 1
      have hI2 : I * I = -1 := I_mul_I; dsimp only [y]; push_cast
      linear_combination (↑Real.pi * (↑(ellipticK (Real.sqrt (1 - k ^ 2))) /
        ↑(ellipticK k)) / 5) * hI2
    rw [h1, ofReal_pow]

/-- Upper-half-plane master theorem for Formula I: for every `τ` with `0 < τ.im` and every nonzero
`c ∈ ℂ` satisfying `c^4 = I_3(λ(τ)) = 16 (2 λ(τ) - 1)^4 / (λ(τ)(1 - λ(τ)))` outside the removable
parameter locus `ϑ_3(q)^4 - 4 ϑ_3(q)^2 ϑ_3(q^5)^2 + 5 ϑ_3(q^5)^4 = 0` (in particular whenever
`c^4 ≠ -648`, hence for all nonzero real `c`), all ten denominators are nonzero and
`rootITau c τ` produces the complete factorization of `X^5 + 5 X + c`. -/
theorem bring_theta3_general_tau (τ c : ℂ) (hτ : 0 < τ.im) (hc : c ≠ 0)
    (hc4 : c ^ 4 = spinInvariant3 (modularLambda τ))
    (hrem : let q := Complex.exp (Real.pi * Complex.I * τ)
      theta3 q ^ 4 - 4 * theta3 q ^ 2 * theta3 (q ^ 5) ^ 2 + 5 * theta3 (q ^ 5) ^ 4 ≠ 0 ∨
        c ^ 4 ≠ -648) :
    let p := Complex.exp (Real.pi * Complex.I * τ / 5)
    let q := Complex.exp (Real.pi * Complex.I * τ)
    (∀ n : Fin 5, thetaParamDenom theta3 p q n ≠ 0) ∧ (∀ n : Fin 5,
        10 * thetaParam theta3 p q n ^ 2 - 6 * thetaParam theta3 p q n + 1 ≠ 0) ∧
      ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootITau c τ n)) =
        Polynomial.X ^ 5 + 5 * Polynomial.X + Polynomial.C c := by
  intro p q
  have hp : ‖p‖ < 1 := by
    simpa only [p, ofReal_ofNat] using
      ne_lt1 hτ (d := (5 : ℝ)) (by norm_num)
  have hq : ‖q‖ < 1 := nq_lt1 hτ
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hp5 : p ^ 5 = q := ep5_5 τ
  obtain ⟨hbd, h5bd, _, hmult, hA0, hinv, _, _⟩ := level5_berndt_and_bring_legendre τ hτ
  have hb_ne : theta3 q ≠ 0 := t3_ne0 hq
  have hd_ne : theta3 (q ^ 5) ≠ 0 := t3_ne0 hq5
  obtain ⟨_, hlam0, hlam1, _, _, _⟩ := mlam_p hτ
  have hrem_ok :
      theta3 q ^ 4 - 4 * theta3 q ^ 2 * theta3 (q ^ 5) ^ 2 + 5 * theta3 (q ^ 5) ^ 4 ≠ 0 := by
    rcases hrem with hr | hc648
    · exact hr
    · intro hr0
      apply hc648
      let m : ℂ := theta3 q ^ 2 / theta3 (q ^ 5) ^ 2
      have hd2 : theta3 (q ^ 5) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
      have hm_eq : m ^ 2 - 4 * m + 5 = 0 := by
        dsimp only [m]; field_simp [hd2]; linear_combination hr0
      have hm_ne : m ≠ 0 := div_ne_zero (pow_ne_zero 2 hb_ne) hd2
      have hprod8 : (m - 1) * (5 - m) ^ 5 / m ^ 5 = -8 := by
        rw [div_eq_iff (pow_ne_zero 5 hm_ne)]
        linear_combination
          (-1 * m ^ 4 + 30 * m ^ 3 + (-150) * m ^ 2 + 750 * m + (-625)) * hm_eq
      have hlam_prod : modularLambda τ * (1 - modularLambda τ) = -(1 / 32) := by
        have h1 : 256 * (modularLambda τ * (1 - modularLambda τ)) = -8 := by
          calc 256 * (modularLambda τ * (1 - modularLambda τ))
              = 256 * modularLambda τ * (1 - modularLambda τ) := by ring
            _ = (m - 1) * (5 - m) ^ 5 / m ^ 5 := hmult
            _ = -8 := hprod8
        linear_combination (1 / 256 : ℂ) * h1
      have h2lam : (2 * modularLambda τ - 1) ^ 2 = 9 / 8 := by linear_combination -4 * hlam_prod
      have h2lam4 : (2 * modularLambda τ - 1) ^ 4 = 81 / 64 := by
        calc (2 * modularLambda τ - 1) ^ 4 = ((2 * modularLambda τ - 1) ^ 2) ^ 2 := by ring
          _ = (9 / 8) ^ 2 := by rw [h2lam]
          _ = 81 / 64 := by norm_num
      rw [hc4, spinInvariant3, h2lam4, hlam_prod]; norm_num
  have hlem_ok :
      theta3 q ^ 4 + 20 * theta3 q ^ 2 * theta3 (q ^ 5) ^ 2 - 25 * theta3 (q ^ 5) ^ 4 ≠ 0 := by
    intro hl0; have hd2 : theta3 (q ^ 5) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
    let m : ℂ := theta3 q ^ 2 / theta3 (q ^ 5) ^ 2
    have hm_ne : m ≠ 0 := div_ne_zero (pow_ne_zero 2 hb_ne) hd2
    have h5m : 5 - m ≠ 0 := by
      dsimp only [m]; intro h
      have := (sub_eq_zero.mp h).symm; rw [div_eq_iff hd2] at this; exact h5bd this.symm
    have hA1 : level5Hauptmodul τ = 1 := by
      change 25 * (m - 1) / (m * (5 - m)) = 1
      rw [div_eq_iff (mul_ne_zero hm_ne h5m)]; dsimp only [m]; field_simp [hd2]
      linear_combination hl0
    have hc40 : c ^ 4 = 0 := by rw [hc4, spinInvariant3, hinv, hA1, fiedlerInvariant]; norm_num
    exact pow_ne_zero 4 hc hc40
  have hUV : rU3 p * rV3 p = theta3 q ^ 2 - theta3 (q ^ 5) ^ 2 := by
    simpa only [hp5] using rUV3 hp
  have hU5V5 : theta3 (q ^ 5) * (rU3 p ^ 5 + rV3 p ^ 5) =
      (theta3 q ^ 2 - theta3 (q ^ 5) ^ 2) *
        (theta3 q ^ 4 - 4 * theta3 q ^ 2 * theta3 (q ^ 5) ^ 2 + 11 * theta3 (q ^ 5) ^ 4) := by
    simpa only [hp5] using (t3_l5q hp).2
  have hdis : ∀ n : Fin 5, theta3 (zeta5 ^ (n : ℕ) * p) =
      theta3 (q ^ 5) + rU3 p * zeta5 ^ (n : ℕ) +
        rV3 p * zeta5 ^ (4 * (n : ℕ)) := fun n => by
    simpa only [hp5] using t3_diss5 hp n
  obtain ⟨_, _, hden_ne, hres⟩ :=
    diss_res hb_ne hd_ne hbd h5bd hrem_ok hlem_ok hUV hU5V5
  have hden_eq : ∀ n : Fin 5, thetaParamDenom theta3 p q n =
      (theta3 (q ^ 5) + rU3 p * zeta5 ^ (n : ℕ) +
        rV3 p * zeta5 ^ (4 * (n : ℕ))) ^ 2 -
        4 * theta3 q ^ 2 + 5 * theta3 (q ^ 5) ^ 2 := fun n => by
    simp only [thetaParamDenom, hdis n]
  have hu_eq : ∀ n : Fin 5, thetaParam theta3 p q n =
      ((theta3 (q ^ 5) + rU3 p * zeta5 ^ (n : ℕ) +
        rV3 p * zeta5 ^ (4 * (n : ℕ))) * theta3 (q ^ 5) - theta3 q ^ 2) /
        thetaParamDenom theta3 p q n := fun n => by
    simp only [thetaParam, hdis n]
  have hres' : C (25 * (level5Hauptmodul τ - 1) ^ 2) *
      ∏ n : Fin 5, (X - C (thetaParam theta3 p q n)) =
      fiedlerResolvent (level5Hauptmodul τ) := by
    dsimp only [level5Hauptmodul, q] at hres ⊢; rw [← hres]
    exact congrArg _ (Finset.prod_congr rfl fun n _ => by rw [hu_eq n, hden_eq n])
  have hc4_inv : c ^ 4 = fiedlerInvariant (level5Hauptmodul τ) := by rw [hc4, spinInvariant3, hinv]
  obtain ⟨hbf_den, hfac⟩ :=
    (fiedlerResolvent_bring_factorizations (level5Hauptmodul τ) c
      (fun n => thetaParam theta3 p q n) hA0 hc hres').1 hc4_inv
  exact ⟨fun n => by rw [hden_eq n]; exact hden_ne n, hbf_den, hfac⟩

/-- Upper-half-plane master theorem for Formula II: for every `τ` with `0 < τ.im` and every nonzero
`c ∈ ℂ` satisfying `c^4 = I_4(λ(τ)) = 16 (1 + λ(τ))^4 / (λ(τ)(1 - λ(τ))^2)` outside the removable
parameter locus `ϑ_4(q)^4 - 4 ϑ_4(q)^2 ϑ_4(q^5)^2 + 5 ϑ_4(q^5)^4 = 0` (in particular whenever
`c^4 ≠ 648`, or whenever `ϑ_4(q)` and `ϑ_4(q^5)` are real), all ten denominators are nonzero and
`rootIITau c τ` produces the complete factorization of `X^5 - 5 X + c`. -/
theorem bring_theta4_general_tau (τ c : ℂ) (hτ : 0 < τ.im) (hc : c ≠ 0)
    (hc4 : c ^ 4 = spinInvariant4 (modularLambda τ))
    (hrem : let q := Complex.exp (Real.pi * Complex.I * τ)
      theta4 q ^ 4 - 4 * theta4 q ^ 2 * theta4 (q ^ 5) ^ 2 + 5 * theta4 (q ^ 5) ^ 4 ≠ 0 ∨
        c ^ 4 ≠ 648) :
    let p := Complex.exp (Real.pi * Complex.I * τ / 5)
    let q := Complex.exp (Real.pi * Complex.I * τ)
    (∀ n : Fin 5, thetaParamDenom theta4 p q n ≠ 0) ∧ (∀ n : Fin 5,
        10 * thetaParam theta4 p q n ^ 2 - 6 * thetaParam theta4 p q n + 1 ≠ 0) ∧
      ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootIITau c τ n)) =
        Polynomial.X ^ 5 - 5 * Polynomial.X + Polynomial.C c := by
  intro p q; let σ : ℂ := τ + 5
  have hσ : 0 < σ.im := by
    dsimp only [σ]; rw [add_im, show (5 : ℂ).im = 0 by norm_num, add_zero]; exact hτ
  let pσ : ℂ := exp (↑Real.pi * I * σ / 5); let qσ : ℂ := exp (↑Real.pi * I * σ)
  have hpσ_eq : pσ = -p := by
    dsimp only [pσ, p, σ]
    rw [show ↑Real.pi * I * (τ + 5) / 5 = ↑Real.pi * I * τ / 5 + ↑Real.pi * I by ring,
      exp_add, exp_pi_mul_I, mul_neg_one]
  have hqσ_eq : qσ = -q := by
    dsimp only [qσ, q, σ]
    rw [show ↑Real.pi * I * (τ + 5) =
        ↑Real.pi * I * τ + ((2 : ℤ) : ℂ) * (2 * ↑Real.pi * I) + ↑Real.pi * I by push_cast; ring,
      exp_add, exp_add, exp_int_mul, exp_two_pi_mul_I, one_zpow,
      mul_one, exp_pi_mul_I, mul_neg_one]
  have hqσ5_eq : qσ ^ 5 = -q ^ 5 := by rw [hqσ_eq]; ring
  have ha_eq : ∀ n : Fin 5, theta3 (zeta5 ^ (n : ℕ) * pσ) = theta4 (zeta5 ^ (n : ℕ) * p) :=
    fun n => by rw [hpσ_eq, mul_neg, t3_ng]
  have hb_eq : theta3 qσ = theta4 q := by rw [hqσ_eq, t3_ng]
  have hd_eq : theta3 (qσ ^ 5) = theta4 (q ^ 5) := by rw [hqσ5_eq, t3_ng]
  have hpσ : ‖pσ‖ < 1 := by
    simpa only [pσ, ofReal_ofNat] using
      ne_lt1 hσ (d := (5 : ℝ)) (by norm_num)
  have hqσ : ‖qσ‖ < 1 := nq_lt1 hσ
  have hqσ5 : ‖qσ ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg qσ) hqσ (by omega)
  have hpσ5 : pσ ^ 5 = qσ := ep5_5 σ
  obtain ⟨hbd, h5bd, _, hmultσ, hA0, _, _, _⟩ := level5_berndt_and_bring_legendre σ hσ
  obtain ⟨_, _, _, _, _, _, _, hinv5⟩ := level5_berndt_and_bring_legendre τ hτ
  obtain ⟨_, hlam0, hlam1, _, hT1, hT2⟩ := mlam_p hτ
  have hlamσ : modularLambda σ = modularLambda τ / (modularLambda τ - 1) := by
    have h1 : 0 < (τ + 1).im := by simp only [add_im, one_im, add_zero]; exact hτ
    have h3 : 0 < (τ + 3).im := by simp only [add_im]; norm_num; exact hτ
    calc modularLambda (τ + 5) = modularLambda ((τ + 3) + 2) := by congr 1; ring
      _ = modularLambda (τ + 3) := (mlam_p h3).2.2.2.2.2
      _ = modularLambda ((τ + 1) + 2) := by congr 1; ring
      _ = modularLambda (τ + 1) := (mlam_p h1).2.2.2.2.2
      _ = modularLambda τ / (modularLambda τ - 1) := hT1
  have hb_ne : theta3 qσ ≠ 0 := t3_ne0 hqσ
  have hd_ne : theta3 (qσ ^ 5) ≠ 0 := t3_ne0 hqσ5
  have hrem_ok :
      theta3 qσ ^ 4 - 4 * theta3 qσ ^ 2 * theta3 (qσ ^ 5) ^ 2 + 5 * theta3 (qσ ^ 5) ^ 4 ≠ 0 := by
    rw [hb_eq, hd_eq]
    rcases hrem with hr | hc648
    · exact hr
    · intro hr0
      apply hc648
      let m : ℂ := theta3 qσ ^ 2 / theta3 (qσ ^ 5) ^ 2
      have hd2 : theta3 (qσ ^ 5) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
      have hm_eq : m ^ 2 - 4 * m + 5 = 0 := by
        dsimp only [m]; field_simp [hd2]; rw [hb_eq, hd_eq]; linear_combination hr0
      have hm_ne : m ≠ 0 := div_ne_zero (pow_ne_zero 2 hb_ne) hd2
      have hprod8 : (m - 1) * (5 - m) ^ 5 / m ^ 5 = -8 := by
        rw [div_eq_iff (pow_ne_zero 5 hm_ne)]
        linear_combination
          (-1 * m ^ 4 + 30 * m ^ 3 + (-150) * m ^ 2 + 750 * m + (-625)) * hm_eq
      have hlam_rel : (1 - modularLambda τ) ^ 2 = 32 * modularLambda τ := by
        have h1 : 256 * modularLambda σ * (1 - modularLambda σ) = -8 := hmultσ.trans hprod8
        have hsub : modularLambda τ - 1 ≠ 0 := sub_ne_zero.mpr hlam1
        rw [hlamσ] at h1; field_simp [hsub] at h1; linear_combination (1 / 8 : ℂ) * h1
      have h1add : (1 + modularLambda τ) ^ 2 = 36 * modularLambda τ := by
        linear_combination hlam_rel
      have h1add4 : (1 + modularLambda τ) ^ 4 = 1296 * modularLambda τ ^ 2 := by
        calc (1 + modularLambda τ) ^ 4 = ((1 + modularLambda τ) ^ 2) ^ 2 := by ring
          _ = (36 * modularLambda τ) ^ 2 := by rw [h1add]
          _ = 1296 * modularLambda τ ^ 2 := by ring
      have h1sub : 1 - modularLambda τ ≠ 0 := sub_ne_zero.mpr hlam1.symm
      rw [hc4, spinInvariant4, h1add4, hlam_rel]; field_simp [hlam0]; norm_num
  have hlem_ok :
      theta3 qσ ^ 4 + 20 * theta3 qσ ^ 2 * theta3 (qσ ^ 5) ^ 2 - 25 * theta3 (qσ ^ 5) ^ 4 ≠ 0 := by
    intro hl0; have hd2 : theta3 (qσ ^ 5) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
    let m : ℂ := theta3 qσ ^ 2 / theta3 (qσ ^ 5) ^ 2
    have hm_ne : m ≠ 0 := div_ne_zero (pow_ne_zero 2 hb_ne) hd2
    have h5m : 5 - m ≠ 0 := by
      dsimp only [m]; intro h
      have := (sub_eq_zero.mp h).symm; rw [div_eq_iff hd2] at this; exact h5bd this.symm
    have hA1 : level5Hauptmodul σ = 1 := by
      change 25 * (m - 1) / (m * (5 - m)) = 1
      rw [div_eq_iff (mul_ne_zero hm_ne h5m)]
      dsimp only [m]; field_simp [hd2]; linear_combination hl0
    have hc40 : c ^ 4 = 0 := by
      rw [hc4, spinInvariant4, hinv5]; change -fiedlerInvariant (level5Hauptmodul σ) = 0
      rw [hA1, fiedlerInvariant]; norm_num
    exact pow_ne_zero 4 hc hc40
  have hUV : rU3 pσ * rV3 pσ = theta3 qσ ^ 2 - theta3 (qσ ^ 5) ^ 2 := by
    simpa only [hpσ5] using rUV3 hpσ
  have hU5V5 : theta3 (qσ ^ 5) * (rU3 pσ ^ 5 + rV3 pσ ^ 5) =
      (theta3 qσ ^ 2 - theta3 (qσ ^ 5) ^ 2) *
        (theta3 qσ ^ 4 - 4 * theta3 qσ ^ 2 * theta3 (qσ ^ 5) ^ 2 + 11 * theta3 (qσ ^ 5) ^ 4) := by
    simpa only [hpσ5] using (t3_l5q hpσ).2
  have hdis : ∀ n : Fin 5, theta4 (zeta5 ^ (n : ℕ) * p) =
      theta3 (qσ ^ 5) + rU3 pσ * zeta5 ^ (n : ℕ) +
        rV3 pσ * zeta5 ^ (4 * (n : ℕ)) := fun n => by
    rw [← ha_eq n]; simpa only [hpσ5] using t3_diss5 hpσ n
  obtain ⟨_, _, hden_ne, hres⟩ :=
    diss_res hb_ne hd_ne hbd h5bd hrem_ok hlem_ok hUV hU5V5
  have hden_eq : ∀ n : Fin 5, thetaParamDenom theta4 p q n =
      (theta3 (qσ ^ 5) + rU3 pσ * zeta5 ^ (n : ℕ) +
        rV3 pσ * zeta5 ^ (4 * (n : ℕ))) ^ 2 -
        4 * theta3 qσ ^ 2 + 5 * theta3 (qσ ^ 5) ^ 2 := fun n => by
    simp only [thetaParamDenom, hdis n, hb_eq, hd_eq]
  have hu_eq : ∀ n : Fin 5, thetaParam theta4 p q n =
      ((theta3 (qσ ^ 5) + rU3 pσ * zeta5 ^ (n : ℕ) +
        rV3 pσ * zeta5 ^ (4 * (n : ℕ))) * theta3 (qσ ^ 5) - theta3 qσ ^ 2) /
        thetaParamDenom theta4 p q n := fun n => by
    simp only [thetaParam, hdis n, hb_eq, hd_eq]
  have hres' : C (25 * (level5Hauptmodul σ - 1) ^ 2) *
      ∏ n : Fin 5, (X - C (thetaParam theta4 p q n)) =
      fiedlerResolvent (level5Hauptmodul σ) := by
    dsimp only [level5Hauptmodul, qσ] at hres ⊢; rw [← hres]
    exact congrArg _ (Finset.prod_congr rfl fun n _ => by rw [hu_eq n, hden_eq n])
  have hc4_inv : c ^ 4 = -fiedlerInvariant (level5Hauptmodul σ) := by
    rw [hc4, spinInvariant4, hinv5]
  obtain ⟨hbf_den, hfac⟩ :=
    (fiedlerResolvent_bring_factorizations (level5Hauptmodul σ) c
      (fun n => thetaParam theta4 p q n) hA0 hc hres').2 hc4_inv
  exact ⟨fun n => by rw [hden_eq n]; exact hden_ne n, hbf_den, hfac⟩

/-- Complete classification of the real roots of the Bring--Legendre octic in `(0, 1)`: for every
nonzero `c ∈ ℝ`, `modulusI c` and `modulusI (-c)` are distinct complementary moduli in `(0, 1)`
satisfying `k_+^2 + k_-^2 = 1`, they are the exact two roots of `bringOctic c` in `(0, 1)`, and
`bringOctic c k` on `(0, 1)` is equivalent to `I_3(k^2) = c^4`. -/
theorem bringOctic_classification (c : ℝ) (hc : c ≠ 0) :
    modulusI c ∈ Set.Ioo (0 : ℝ) 1 ∧ modulusI (-c) ∈ Set.Ioo (0 : ℝ) 1 ∧
      modulusI c ≠ modulusI (-c) ∧
      modulusI c ^ 2 + modulusI (-c) ^ 2 = 1 ∧
      (∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 → (bringOctic c k ↔ k = modulusI c ∨ k = modulusI (-c))) ∧
      (∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 →
        (bringOctic c k ↔ spinInvariant3 ((k ^ 2 : ℝ) : ℂ) = ((c : ℂ) ^ 4))) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hc4 : 0 < c ^ 4 := by simpa only [← pow_mul] using sq_pos_of_pos hc2
  obtain ⟨R, hR⟩ : ∃ x : ℝ, x = Real.sqrt (c ^ 4 + 256) := ⟨_, rfl⟩
  have hR_pos : 0 < R := hR ▸ Real.sqrt_pos.mpr (by linarith only [hc4])
  have hR_sq : R ^ 2 = c ^ 4 + 256 := hR ▸ Real.sq_sqrt (by linarith only [hc4])
  have hR_gt : c ^ 2 < R := lt_of_pow_lt_pow_left₀ 2 hR_pos.le (by linarith only [hR_sq])
  obtain ⟨S, hS⟩ : ∃ x : ℝ, x = Real.sqrt (-c ^ 2 + R) := ⟨_, rfl⟩
  have hS_pos : 0 < S := hS ▸ Real.sqrt_pos.mpr (by linarith only [hR_gt])
  have hS_sq : S ^ 2 = -c ^ 2 + R := hS ▸ Real.sq_sqrt (by linarith only [hR_gt])
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = c * S / (16 * Real.sqrt 2) := ⟨_, rfl⟩
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hδ_ne : δ ≠ 0 := hδ ▸ div_ne_zero (mul_ne_zero hc hS_pos.ne')
    (mul_ne_zero (by norm_num) hs2_pos.ne')
  have hδ_sq : δ ^ 2 = c ^ 2 * (-c ^ 2 + R) / 512 := by
    rw [hδ, div_pow, mul_pow, mul_pow, hs2_sq, hS_sq]; ring
  have hδ_lt : δ ^ 2 < 1 / 4 := by
    rw [hδ_sq, div_lt_iff₀ (by norm_num : (0 : ℝ) < 512)]
    have h1 : (c ^ 2 * R) ^ 2 < (c ^ 4 + 128) ^ 2 := by rw [mul_pow, hR_sq]; linarith only [hc4]
    have h2 := lt_of_pow_lt_pow_left₀ 2 (by linarith only [hc4] : 0 ≤ c ^ 4 + 128) h1
    linarith only [h2]
  have hδ_abs : -(1 / 2 : ℝ) < δ ∧ δ < 1 / 2 :=
    abs_lt.mp (lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [sq_abs]; linarith only [hδ_lt]))
  have hmod_pos : modulusI c = Real.sqrt (1 / 2 + δ) := by rw [modulusI, hδ, hS, hR]
  have hmod_neg : modulusI (-c) = Real.sqrt (1 / 2 - δ) := by
    rw [modulusI, neg_sq, show (-c) ^ 4 = c ^ 4 by ring, hδ, hS, hR]; congr 1; ring
  have h12p : 0 < 1 / 2 + δ := by linarith only [hδ_abs.1]
  have h12p1 : 1 / 2 + δ < 1 := by linarith only [hδ_abs.2]
  have h12m : 0 < 1 / 2 - δ := by linarith only [hδ_abs.2]
  have h12m1 : 1 / 2 - δ < 1 := by linarith only [hδ_abs.1]
  have hpos_mem : modulusI c ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hmod_pos]
    exact ⟨Real.sqrt_pos.mpr h12p,
      calc Real.sqrt (1 / 2 + δ) < Real.sqrt 1 := Real.sqrt_lt_sqrt h12p.le h12p1
        _ = 1 := Real.sqrt_one⟩
  have hneg_mem : modulusI (-c) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hmod_neg]
    exact ⟨Real.sqrt_pos.mpr h12m,
      calc Real.sqrt (1 / 2 - δ) < Real.sqrt 1 := Real.sqrt_lt_sqrt h12m.le h12m1
        _ = 1 := Real.sqrt_one⟩
  have hsq_pos : modulusI c ^ 2 = 1 / 2 + δ := by rw [hmod_pos, Real.sq_sqrt h12p.le]
  have hsq_neg : modulusI (-c) ^ 2 = 1 / 2 - δ := by rw [hmod_neg, Real.sq_sqrt h12m.le]
  have hne : modulusI c ≠ modulusI (-c) := fun h =>
    hδ_ne (by have h0 := congrArg (· ^ 2) h; rw [hsq_pos, hsq_neg] at h0; linarith only [h0])
  have hcomp : modulusI c ^ 2 + modulusI (-c) ^ 2 = 1 := by linarith only [hsq_pos, hsq_neg]
  have hoctic_iff_δ : ∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 →
      (bringOctic c k ↔ (k ^ 2 - 1 / 2) ^ 2 = δ ^ 2) := by
    intro k _; let w : ℝ := (k ^ 2 - 1 / 2) ^ 2
    have hpoly : 256 * k ^ 8 - 512 * k ^ 6 + (384 + c ^ 4) * k ^ 4 - (128 + c ^ 4) * k ^ 2 + 16 =
        256 * w ^ 2 + c ^ 4 * w - c ^ 4 / 4 := by dsimp only [w]; ring
    have hδ_root : 256 * (δ ^ 2) ^ 2 + c ^ 4 * δ ^ 2 - c ^ 4 / 4 = 0 := by
      rw [hδ_sq]
      have : 256 * (c ^ 2 * (-c ^ 2 + R) / 512) ^ 2 +
          c ^ 4 * (c ^ 2 * (-c ^ 2 + R) / 512) - c ^ 4 / 4 =
          c ^ 4 * (R ^ 2 - (c ^ 4 + 256)) / 1024 := by ring
      rw [this, hR_sq, sub_self, mul_zero, zero_div]
    rw [bringOctic, hpoly]
    constructor
    · intro hw
      have hdiff : (w - δ ^ 2) * (256 * (w + δ ^ 2) + c ^ 4) = 0 := by
        linear_combination hw - hδ_root
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · exact sub_eq_zero.mp h1
      · exfalso
        linarith only [h2, show 0 ≤ w from sq_nonneg _, sq_nonneg δ, hc4]
    · intro hw; change w = δ ^ 2 at hw; rwa [hw]
  refine ⟨hpos_mem, hneg_mem, hne, hcomp, ?_, ?_⟩
  · intro k hk
    rw [hoctic_iff_δ k hk, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h1 | h2)
      · left; exact (sq_eq_sq₀ hk.1.le hpos_mem.1.le).mp (by linarith only [h1, hsq_pos])
      · right; exact (sq_eq_sq₀ hk.1.le hneg_mem.1.le).mp (by linarith only [h2, hsq_neg])
    · rintro (rfl | rfl)
      · left; linarith only [hsq_pos]
      · right; linarith only [hsq_neg]
  · intro k hk
    have hk2_pos : 0 < k ^ 2 := sq_pos_of_pos hk.1
    have hk2_lt : k ^ 2 < 1 := pow_lt_one₀ hk.1.le hk.2 (by omega)
    have hden_ne : (((k ^ 2 : ℝ) : ℂ) * (1 - ((k ^ 2 : ℝ) : ℂ))) ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.mpr hk2_pos.ne')
        (by
          have : (1 : ℂ) - ((k ^ 2 : ℝ) : ℂ) = ((1 - k ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this]; exact ofReal_ne_zero.mpr (by linarith))
    rw [bringOctic, spinInvariant3, div_eq_iff hden_ne]
    constructor
    · intro h
      have hC : ((256 * k ^ 8 - 512 * k ^ 6 + (384 + c ^ 4) * k ^ 4 -
          (128 + c ^ 4) * k ^ 2 + 16 : ℝ) : ℂ) = 0 := by rw [h, ofReal_zero]
      push_cast at hC ⊢; linear_combination hC
    · intro h
      apply ofReal_injective
      rw [ofReal_zero]; push_cast at h ⊢; linear_combination h

/-- Complete proof of Formula I for `x^5 + 5 x + c = 0` using only Jacobi `ϑ_3`: for every nonzero
real `c`, `modulusI c ∈ (0, 1)` solves the Bring octic, and for every octic root `k ∈ (0, 1)` the
five quantities `rootI c k n` (`n ∈ Fin 5`) have all ten denominators nonzero, factor
`X^5 + 5 X + c` completely over `ℂ`, are pairwise distinct, and decompose into the unique real root
`rootI c k 0` together with the two complex-conjugate pairs `(rootI c k 1, rootI c k 4)` and
`(rootI c k 2, rootI c k 3)`. -/
theorem bring_formula_I (c : ℝ) (hc : c ≠ 0) :
    modulusI c ∈ Set.Ioo (0 : ℝ) 1 ∧ bringOctic c (modulusI c) ∧
      ∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 → bringOctic c k →
        (∀ n : Fin 5, thetaParamDenom theta3 (nomeFifth k) (nome k) n ≠ 0) ∧
        (∀ n : Fin 5, 10 * thetaParam theta3 (nomeFifth k) (nome k) n ^ 2 -
            6 * thetaParam theta3 (nomeFifth k) (nome k) n + 1 ≠ 0) ∧
        ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootI c k n)) =
          Polynomial.X ^ 5 + 5 * Polynomial.X + Polynomial.C (c : ℂ) ∧
        Function.Injective (rootI c k) ∧
        (rootI c k 0).im = 0 ∧
        starRingEnd ℂ (rootI c k 1) = rootI c k 4 ∧
        starRingEnd ℂ (rootI c k 2) = rootI c k 3 := by
  obtain ⟨hmod, _, _, _, hroots, hspin⟩ := bringOctic_classification c hc
  have hmod_oct : bringOctic c (modulusI c) := (hroots (modulusI c) hmod).mpr (Or.inl rfl)
  refine ⟨hmod, hmod_oct, fun k hk hoct => ?_⟩
  obtain ⟨_, _, hτ, _, _, hlam⟩ := jacobi_elliptic_inversion k hk
  have hcC : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc
  have hc4 : (c : ℂ) ^ 4 = spinInvariant3 (modularLambda (ellipticTau k)) := by
    rw [hlam]; exact ((hspin k hk).mp hoct).symm
  have hc4_ne : (c : ℂ) ^ 4 ≠ -648 := by
    intro h; have hr : c ^ 4 = -648 := ofReal_injective (by push_cast; exact h)
    have : 0 ≤ c ^ 4 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring]; exact sq_nonneg _
    linarith
  obtain ⟨hden1, hden2, hfac⟩ :=
    bring_theta3_general_tau (ellipticTau k) (c : ℂ) hτ hcC hc4 (Or.inr hc4_ne)
  have hc4_256 : (c : ℂ) ^ 4 + 256 ≠ 0 := by
    intro h; have hr : c ^ 4 + 256 = 0 := ofReal_injective (by push_cast; exact h)
    have : 0 ≤ c ^ 4 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring]; exact sq_nonneg _
    linarith
  have hinj : Function.Injective (rootI c k) := bp_nd hc4_256 (rootI c k) hfac
  obtain ⟨r5, _, _, hr5, hr⟩ := nome_real_pos hk
  have hp_conj : starRingEnd ℂ (nomeFifth k) = nomeFifth k := by rw [hr5, conj_ofReal]
  have hq_conj : starRingEnd ℂ (nome k) = nome k := by rw [hr, conj_ofReal]
  have hconj : ∀ n : Fin 5, starRingEnd ℂ (rootI c k n) = rootI c k (-n) := fun n => by
    simp only [rootI, map_mul, map_neg, conj_ofReal, st_bF,
      st_tPar star_theta3 hp_conj hq_conj]
  have h0 : (rootI c k 0).im = 0 :=
    conj_eq_iff_im.mp (by simpa only [show (-0 : Fin 5) = 0 from rfl] using hconj 0)
  exact ⟨hden1, hden2, hfac, hinj, h0, hconj 1, hconj 2⟩

/-- Lemniscatic degenerate boundary `c = 0` of Formula I: `modulusI 0 = 1 / √2` solves
`bringOctic 0` with period ratio `τ = i` and nome `q = e^{-π}`, where `λ(i) = 1 / 2`, the degree-`5`
theta multiplier takes Ramanujan's exact value `ϑ_3(e^{-π})^2 / ϑ_3(e^{-5 π})^2 = 5 (√5 - 2)`,
`level5Hauptmodul i = 1`, `fiedlerInvariant 1 = 0`, and two of the five parameter denominators
`thetaParamDenom theta3 (e^{-π/5}) (e^{-π}) n` vanish while `fiedlerResolvent 1` drops to degree `3`
with roots `1 / 5` and `(3 ± i) / 10`. -/
theorem bring_formula_I_lemniscatic :
    modulusI 0 = 1 / Real.sqrt 2 ∧ bringOctic 0 (1 / Real.sqrt 2) ∧
      ellipticTau (1 / Real.sqrt 2) = Complex.I ∧
      modularLambda Complex.I = 1 / 2 ∧
      theta3 (Complex.exp (-Real.pi)) ^ 2 / theta3 (Complex.exp (-5 * Real.pi)) ^ 2 =
        ((5 * (Real.sqrt 5 - 2) : ℝ) : ℂ) ∧
      level5Hauptmodul Complex.I = 1 ∧
      fiedlerInvariant (level5Hauptmodul Complex.I) = 0 ∧
      (∃ n : Fin 5,
        thetaParamDenom theta3 (Complex.exp (-Real.pi / 5)) (Complex.exp (-Real.pi)) n = 0) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmod0 : modulusI 0 = 1 / Real.sqrt 2 := by
    simp only [modulusI, zero_mul, zero_div, add_zero, one_div, Real.sqrt_inv]
  have hoct0 : bringOctic 0 (1 / Real.sqrt 2) := by
    rw [bringOctic]; have hk2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hs2_sq]
    calc 256 * (1 / Real.sqrt 2) ^ 8 - 512 * (1 / Real.sqrt 2) ^ 6 +
          (384 + 0 ^ 4) * (1 / Real.sqrt 2) ^ 4 - (128 + 0 ^ 4) * (1 / Real.sqrt 2) ^ 2 + 16
        = 256 * ((1 / Real.sqrt 2) ^ 2) ^ 4 - 512 * ((1 / Real.sqrt 2) ^ 2) ^ 3 +
          384 * ((1 / Real.sqrt 2) ^ 2) ^ 2 - 128 * (1 / Real.sqrt 2) ^ 2 + 16 := by ring
      _ = 0 := by rw [hk2]; norm_num
  have hk_mem : 1 / Real.sqrt 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_lt_one hs2).mpr ?_⟩
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hkp : Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) = 1 / Real.sqrt 2 := by
    have : 1 - (1 / Real.sqrt 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, one_pow, hs2_sq]; norm_num
    rw [this, Real.sqrt_sq (by positivity)]
  have htau0 : ellipticTau (1 / Real.sqrt 2) = I := by
    obtain ⟨hK, _, _, _, _, _⟩ := jacobi_elliptic_inversion (1 / Real.sqrt 2) hk_mem
    rw [ellipticTau, hkp, div_self hK.ne', ofReal_one, one_mul]
  have hI_im : 0 < I.im := by simp only [I_im, zero_lt_one]
  have hlamI : modularLambda I = 1 / 2 := by
    have hS := (mlam_p hI_im).2.2.2.1
    have hinvI : (-1 : ℂ) / I = I := by rw [div_eq_iff I_ne_zero]; simp only [I_mul_I]
    rw [hinvI] at hS; linear_combination (1 / 2 : ℂ) * hS
  have hqI : exp (↑Real.pi * I * I) = exp (-↑Real.pi) := by congr 1; rw [mul_assoc, I_mul_I]; ring
  have hqI5 : exp (-↑Real.pi) ^ 5 = exp (-5 * ↑Real.pi) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hpI : exp (↑Real.pi * I * I / 5) = exp (-↑Real.pi / 5) := by
    congr 1; rw [mul_assoc, I_mul_I]; ring
  obtain ⟨_, h5bd, _, _, hA0, hinvI, _, _⟩ := level5_berndt_and_bring_legendre I hI_im
  have hfinv0 : fiedlerInvariant (level5Hauptmodul I) = 0 := by rw [← hinvI, hlamI]; norm_num
  have hA_cases : level5Hauptmodul I = 1 ∨ level5Hauptmodul I ^ 2 - 6 * level5Hauptmodul I + 25 =
      0 := by
    rw [fiedlerInvariant, div_eq_zero_iff] at hfinv0
    rcases hfinv0 with hnum | hA
    · rcases mul_eq_zero.mp hnum with h1 | h2
      · left; exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
      · right; exact h2
    · exact absurd hA hA0
  have hr_eq : exp (-↑Real.pi) = ((Real.exp (-Real.pi) : ℝ) : ℂ) := by rw [ofReal_exp, ofReal_neg]
  have hr5_eq : exp (-5 * ↑Real.pi) = ((Real.exp (-5 * Real.pi) : ℝ) : ℂ) := by
    rw [show (-5 : ℂ) * ↑Real.pi = ((-5 * Real.pi : ℝ) : ℂ) by push_cast; ring, ofReal_exp]
  obtain ⟨b_r, hb_r⟩ := theta3_real_of_real (r := Real.exp (-Real.pi))
    (by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith [Real.pi_pos])
  obtain ⟨d_r, hd_r⟩ := theta3_real_of_real (r := Real.exp (-5 * Real.pi))
    (by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith [Real.pi_pos])
  have hq_norm : ‖exp (-↑Real.pi)‖ < 1 := by rw [← hqI]; exact nq_lt1 hI_im
  have hq5_norm : ‖exp (-5 * ↑Real.pi)‖ < 1 := by
    rw [← hqI5, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq_norm (by omega)
  have hb_ne : theta3 (exp (-↑Real.pi)) ≠ 0 := t3_ne0 hq_norm
  have hd_ne : theta3 (exp (-5 * ↑Real.pi)) ≠ 0 := t3_ne0 hq5_norm
  have hbr_ne : b_r ≠ 0 := fun h => hb_ne (by rw [hr_eq, hb_r, h, ofReal_zero])
  have hdr_ne : d_r ≠ 0 := fun h => hd_ne (by rw [hr5_eq, hd_r, h, ofReal_zero])
  let mr : ℝ := b_r ^ 2 / d_r ^ 2
  have hmr_pos : 0 < mr := div_pos (sq_pos_of_ne_zero hbr_ne) (sq_pos_of_ne_zero hdr_ne)
  have hm_eq : theta3 (exp (↑Real.pi * I * I)) ^ 2 /
      theta3 (exp (↑Real.pi * I * I) ^ 5) ^ 2 = (mr : ℂ) := by
    rw [hqI, hqI5, hr_eq, hr5_eq, hb_r, hd_r]; dsimp only [mr]; push_cast; rfl
  have hA_real : ∃ Ar : ℝ, level5Hauptmodul I = (Ar : ℂ) :=
    ⟨25 * (mr - 1) / (mr * (5 - mr)), by
      simp only [level5Hauptmodul, hm_eq]; push_cast; rfl⟩
  have hA1 : level5Hauptmodul I = 1 := by
    rcases hA_cases with h1 | h2
    · exact h1
    · exfalso
      rcases hA_real with ⟨Ar, hAr⟩
      rw [hAr] at h2
      have h2r : Ar ^ 2 - 6 * Ar + 25 = 0 := ofReal_injective (by push_cast; exact h2)
      linarith [sq_nonneg (Ar - 3)]
  have h5mr_ne : 5 - mr ≠ 0 := by
    intro h; apply h5bd
    rw [hqI, hqI5, hr_eq, hr5_eq, hb_r, hd_r]; have hmr5 : mr = 5 := by linarith
    dsimp only [mr] at hmr5; rw [div_eq_iff (pow_ne_zero 2 hdr_ne)] at hmr5
    exact_mod_cast hmr5.symm
  have hmr_quad : mr ^ 2 + 20 * mr - 25 = 0 := by
    have hA1' : 25 * (mr - 1) / (mr * (5 - mr)) = 1 := by
      apply ofReal_injective
      have : level5Hauptmodul I = ((25 * (mr - 1) / (mr * (5 - mr)) : ℝ) : ℂ) := by
        simp only [level5Hauptmodul, hm_eq]; push_cast; rfl
      rw [← this, hA1, ofReal_one]
    rw [div_eq_iff (mul_ne_zero hmr_pos.ne' h5mr_ne)] at hA1'; linarith
  have hmr_val : mr = 5 * (Real.sqrt 5 - 2) := by
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hfac : (mr - 5 * (Real.sqrt 5 - 2)) * (mr + 5 * (Real.sqrt 5 + 2)) = 0 := by
      linear_combination hmr_quad - 25 * hs5
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · exfalso
      have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      linarith
  have hm_closed :
      theta3 (exp (-↑Real.pi)) ^ 2 / theta3 (exp (-5 * ↑Real.pi)) ^ 2 =
        ((5 * (Real.sqrt 5 - 2) : ℝ) : ℂ) := by
    rw [← hqI5, ← hqI, hm_eq, hmr_val]
  have hex_zero : ∃ n : Fin 5,
      thetaParamDenom theta3 (exp (-↑Real.pi / 5)) (exp (-↑Real.pi)) n = 0 := by
    let p := exp (↑Real.pi * I * I / 5); let q := exp (↑Real.pi * I * I)
    have hp : ‖p‖ < 1 := by
      simpa only [p, ofReal_ofNat] using
        ne_lt1 hI_im (d := (5 : ℝ)) (by norm_num)
    have hp5 : p ^ 5 = q := ep5_5 I
    have hd_q : theta3 (q ^ 5) ≠ 0 := by dsimp only [q]; rw [hqI, hqI5]; exact hd_ne
    have hUV : rU3 p * rV3 p = theta3 q ^ 2 - theta3 (q ^ 5) ^ 2 := by
      simpa only [hp5] using rUV3 hp
    have hU5V5 := (t3_l5q hp).2; simp only [hp5] at hU5V5
    have hprod := dp_den hd_q hUV hU5V5
    have hlem0 :
        theta3 q ^ 4 + 20 * theta3 q ^ 2 * theta3 (q ^ 5) ^ 2 - 25 * theta3 (q ^ 5) ^ 4 = 0 := by
      dsimp only [q]; rw [hqI, hqI5, hr_eq, hr5_eq, hb_r, hd_r]
      have hdr4 : b_r ^ 4 + 20 * b_r ^ 2 * d_r ^ 2 - 25 * d_r ^ 4 = 0 := by
        have h1 : b_r ^ 2 = mr * d_r ^ 2 := (div_eq_iff (pow_ne_zero 2 hdr_ne)).mp rfl
        calc b_r ^ 4 + 20 * b_r ^ 2 * d_r ^ 2 - 25 * d_r ^ 4
            = (mr ^ 2 + 20 * mr - 25) * d_r ^ 4 := by
              rw [show b_r ^ 4 = (b_r ^ 2) ^ 2 by ring, h1]; ring
          _ = 0 := by rw [hmr_quad, zero_mul]
      exact_mod_cast hdr4
    rw [hlem0, zero_pow (by omega), mul_zero] at hprod
    have hprod0 : ∏ n : Fin 5,
        thetaParamDenom theta3 (exp (-↑Real.pi / 5)) (exp (-↑Real.pi)) n = 0 := by
      have hp0 := (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 hd_q); rw [← hp0]
      refine Finset.prod_congr rfl fun n _ => ?_
      have hdis := t3_diss5 hp n
      simp only [hp5] at hdis; rw [thetaParamDenom, ← hpI, ← hqI, hdis]
    obtain ⟨n, _, hn⟩ := Finset.prod_eq_zero_iff.mp hprod0
    exact ⟨n, hn⟩
  refine ⟨hmod0, hoct0, htau0, hlamI, ?_, hA1, by rw [hA1, fiedlerInvariant]; norm_num, ?_⟩
  · simpa only [neg_mul] using hm_closed
  · simpa only [neg_div] using hex_zero
private lemma bQ_s4 (c k : ℝ) (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    bringQuartic c k ↔ spinInvariant4 ((k ^ 2 : ℝ) : ℂ) = (c : ℂ) ^ 4 := by
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_pos hk.1
  have hk2_lt : k ^ 2 < 1 := pow_lt_one₀ hk.1.le hk.2 (by omega)
  have hden_ne : ((k ^ 2 : ℝ) : ℂ) * (1 - ((k ^ 2 : ℝ) : ℂ)) ^ 2 ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr hk2_pos.ne')
      (pow_ne_zero 2 (by
        rw [show (1 : ℂ) - ((k ^ 2 : ℝ) : ℂ) = ((1 - k ^ 2 : ℝ) : ℂ) by push_cast; ring]
        exact ofReal_ne_zero.mpr (by linarith)))
  have ham : bringQuartic c k ↔ 4 * (1 + k ^ 2) ^ 2 = c ^ 2 * k * (1 - k ^ 2) := by
    rw [bringQuartic]; exact ⟨fun h => by linarith, fun h => by linarith⟩
  rw [ham, spinInvariant4, div_eq_iff hden_ne]
  have hreal_iff :
      (16 : ℂ) * (1 + ((k ^ 2 : ℝ) : ℂ)) ^ 4 =
        (c : ℂ) ^ 4 * (((k ^ 2 : ℝ) : ℂ) * (1 - ((k ^ 2 : ℝ) : ℂ)) ^ 2) ↔
      (4 * (1 + k ^ 2) ^ 2) ^ 2 = (c ^ 2 * k * (1 - k ^ 2)) ^ 2 :=
    ⟨fun hC => ofReal_injective (by push_cast at hC ⊢; linear_combination hC),
     fun hR => by
       have hC : (((4 * (1 + k ^ 2) ^ 2) ^ 2 : ℝ) : ℂ) =
           (((c ^ 2 * k * (1 - k ^ 2)) ^ 2 : ℝ) : ℂ) := congrArg _ hR
       push_cast at hC ⊢; linear_combination hC⟩
  rw [hreal_iff]
  exact ⟨fun heq => by rw [heq],
    (sq_eq_sq₀ (by positivity) (mul_nonneg (mul_nonneg (sq_nonneg c) hk.1.le) (by linarith))).mp⟩
private lemma radII_eq {c k1 k2 : ℝ} (hc : 4 ≤ |c|)
    (hk2_eq : k2 = (1 - k1) / (1 + k1)) (hk1_pos : 0 < k1) (hk1_le : k1 ≤ Real.sqrt 2 - 1)
    (hroots : ∀ k ∈ Set.Ioo (0 : ℝ) 1, bringQuartic c k ↔ k = k1 ∨ k = k2) :
    modulusIIRad |c| = k1 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc2_ge : 16 ≤ c ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hc 2; rw [sq_abs] at h; linarith
  have hc4_ge : 256 ≤ c ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hc2_ge 2; linarith
  have hc2_pos : 0 < c ^ 2 := by linarith
  have hquartic_am : ∀ a k : ℝ, 0 < k → k < 1 →
      (bringQuartic a k ↔ 4 * (1 + k ^ 2) ^ 2 = a ^ 2 * k * (1 - k ^ 2)) := fun a k _ _ => by
    rw [bringQuartic]; exact ⟨fun h => by linarith, fun h => by linarith⟩
  obtain ⟨A, hA⟩ : ∃ x : ℝ, x = Real.sqrt 2 * |c| := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ x : ℝ, x = Real.sqrt (c ^ 4 - 256) := ⟨_, rfl⟩
  have hD_nonneg : 0 ≤ D := hD ▸ Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = c ^ 4 - 256 := hD ▸ Real.sq_sqrt (by linarith only [hc4_ge])
  obtain ⟨B, hB⟩ : ∃ x : ℝ, x = Real.sqrt (c ^ 2 + D) := ⟨_, rfl⟩
  have hB_pos : 0 < B := hB ▸ Real.sqrt_pos.mpr (by linarith only [hc2_pos, hD_nonneg])
  have hB_sq : B ^ 2 = c ^ 2 + D := hB ▸ Real.sq_sqrt (by linarith only [hc2_pos, hD_nonneg])
  have hA_pos : 0 < A := hA ▸ mul_pos hs2_pos (by linarith only [hc])
  have hA_sq : A ^ 2 = 2 * c ^ 2 := by rw [hA, mul_pow, hs2_sq, sq_abs]
  have hAB_diff : A ^ 2 - B ^ 2 = c ^ 2 - D := by linarith only [hA_sq, hB_sq]
  have hD_lt : D < c ^ 2 := lt_of_pow_lt_pow_left₀ 2 hc2_pos.le (by linarith only [hD_sq])
  have hB_lt_A : B < A := lt_of_pow_lt_pow_left₀ 2 hA_pos.le (by linarith only [hAB_diff, hD_lt])
  have hAmB : 0 < A - B := sub_pos.mpr hB_lt_A
  have hApB : 0 < A + B := add_pos hA_pos hB_pos
  obtain ⟨kr, hkr⟩ : ∃ x : ℝ, x = modulusIIRad |c| := ⟨_, rfl⟩
  rw [← hkr]
  have hkr_eq : kr = Real.sqrt ((A - B) / (A + B)) := by
    rw [hkr, modulusIIRad, hA, hB, hD, sq_abs,
      show |c| ^ 4 = c ^ 4 by rw [show |c| ^ 4 = (|c| ^ 2) ^ 2 by ring, sq_abs]; ring]
  have hkr_pos : 0 < kr := hkr_eq ▸ Real.sqrt_pos.mpr (div_pos hAmB hApB)
  have hkr_sq : kr ^ 2 = (A - B) / (A + B) := hkr_eq ▸ Real.sq_sqrt (div_nonneg hAmB.le hApB.le)
  have h1add : 1 + kr ^ 2 = 2 * A / (A + B) := by rw [hkr_sq]; field_simp [hApB.ne']; ring
  have h1sub : 1 - kr ^ 2 = 2 * B / (A + B) := by rw [hkr_sq]; field_simp [hApB.ne']; ring
  have hAB_prod : (A - B) * (A + B) = c ^ 2 - D := by linear_combination hAB_diff
  have hB2_prod : B ^ 2 * (c ^ 2 - D) = 256 := by linear_combination (c ^ 2 - D) * hB_sq - hD_sq
  have hkr_lt1 : kr < 1 := by
    rw [hkr_eq, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_nonneg hAmB.le hApB.le)
      ((div_lt_one hApB).mpr (by linarith only [hB_pos]))
  have hkr_quart : bringQuartic c kr := by
    rw [hquartic_am c kr hkr_pos hkr_lt1]
    have hsq_eq : (4 * (1 + kr ^ 2) ^ 2) ^ 2 = (c ^ 2 * kr * (1 - kr ^ 2)) ^ 2 := by
      have h1 : 16 * (2 * A) ^ 4 = (c ^ 2) ^ 2 * (A - B) * (2 * B) ^ 2 * (A + B) := by
        rw [show 16 * (2 * A) ^ 4 = 256 * (A ^ 2) ^ 2 by ring, ← hB2_prod, hA_sq, ← hAB_prod]; ring
      rw [show (c ^ 2 * kr * (1 - kr ^ 2)) ^ 2 = (c ^ 2) ^ 2 * kr ^ 2 * (1 - kr ^ 2) ^ 2 by ring,
        h1add, h1sub, hkr_sq]
      field_simp [hApB.ne']; linear_combination h1 / 4
    have hl : 0 ≤ 4 * (1 + kr ^ 2) ^ 2 := by positivity
    have h1kr : 0 ≤ 1 - kr ^ 2 := h1sub ▸ div_nonneg (by linarith only [hB_pos]) hApB.le
    exact (sq_eq_sq₀ hl (mul_nonneg (mul_nonneg (sq_nonneg c) hkr_pos.le) h1kr)).mp hsq_eq
  have hkr_le_s2 : kr ≤ Real.sqrt 2 - 1 := by
    have hkr_sq_le : kr ^ 2 ≤ 3 - 2 * Real.sqrt 2 := by
      rw [hkr_sq, div_le_iff₀ hApB]
      have hcoef : (1 - (3 - 2 * Real.sqrt 2)) = 2 * (Real.sqrt 2 - 1) := by ring
      have hcoef2 : (1 + (3 - 2 * Real.sqrt 2)) = 2 * (2 - Real.sqrt 2) := by ring
      have hneed : (Real.sqrt 2 - 1) * A ≤ (2 - Real.sqrt 2) * B := by
        have hAB2 : A ≤ Real.sqrt 2 * B := le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0)
          (mul_nonneg hs2_pos.le hB_pos.le)
          (by rw [hA_sq, mul_pow, hs2_sq, hB_sq]; linarith only [hD_nonneg])
        have hs2gt : (1 : ℝ) < Real.sqrt 2 :=
          lt_of_pow_lt_pow_left₀ 2 hs2_pos.le (by linarith [hs2_sq])
        calc (Real.sqrt 2 - 1) * A ≤ (Real.sqrt 2 - 1) * (Real.sqrt 2 * B) :=
              mul_le_mul_of_nonneg_left hAB2 (by linarith only [hs2gt])
          _ = (2 - Real.sqrt 2) * B := by linear_combination B * hs2_sq
      linarith only [hneed]
    have hs2m1_sq : (Real.sqrt 2 - 1) ^ 2 = 3 - 2 * Real.sqrt 2 := by linear_combination hs2_sq
    have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 :=
      lt_of_pow_lt_pow_left₀ 2 hs2_pos.le (by rw [hs2_sq]; norm_num)
    exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (by linarith only [hs2_gt1])
      (by linarith only [hkr_sq_le, hs2m1_sq])
  have hkr_mem : kr ∈ Set.Ioo (0 : ℝ) 1 := ⟨hkr_pos, hkr_lt1⟩
  rcases (hroots kr hkr_mem).mp hkr_quart with h1' | h2'
  · exact h1'
  · have hk2_ge : Real.sqrt 2 - 1 ≤ k2 := by
      rw [hk2_eq]; rw [le_div_iff₀ (by linarith : 0 < 1 + k1)]
      linarith [mul_le_mul_of_nonneg_left hk1_le hs2_pos.le,
        show Real.sqrt 2 * (Real.sqrt 2 - 1) = 2 - Real.sqrt 2 by linear_combination hs2_sq]
    have hk2_eq_s2 : k2 = Real.sqrt 2 - 1 := by linarith only [h2', hkr_le_s2, hk2_ge]
    have hkr_eq_s2 : kr = Real.sqrt 2 - 1 := h2'.trans hk2_eq_s2
    rw [hk2_eq, div_eq_iff (by linarith only [hk1_pos] : 1 + k1 ≠ 0)] at hk2_eq_s2
    have hk1_eq_s2 : k1 = Real.sqrt 2 - 1 :=
      mul_left_cancel₀ hs2_pos.ne' (by linear_combination -hk2_eq_s2 - hs2_sq)
    exact hkr_eq_s2.trans hk1_eq_s2.symm

/-- Complete classification of Hermite's quartic `bringQuartic c k = 0` in `(0, 1)`:
(1) for `|c| < 4`, `bringQuartic c` has no roots in `(0, 1)`;
(2) for `|c| ≥ 4`, the roots of `bringQuartic c` in `(0, 1)` are precisely `k_1 = modulusIITrig c`
and its Landen dual `k_2 = (1 - k_1) / (1 + k_1)`, which are distinct for `|c| > 4` and coalesce at
`√2 - 1` when `|c| = 4`;
(3) `bringQuartic c k` on `(0, 1)` is equivalent to `I_4(k^2) = c^4`; and
(4) `modulusIIRad |c| = modulusIITrig c`, so `modulusIIRad c = modulusIITrig c ∈ (0, 1)` for
`c ≥ 4`, whereas for `c ≤ -4` one has `modulusIIRad c = 1 / modulusIITrig c > 1`, with
`-modulusIIRad c` solving `bringQuartic c` and `¬bringQuartic c (modulusIIRad c)`. -/
theorem bringQuartic_classification :
    (∀ c k : ℝ, |c| < 4 → k ∈ Set.Ioo (0 : ℝ) 1 → ¬bringQuartic c k) ∧ (∀ c : ℝ, 4 ≤ |c| →
        let k1 := modulusIITrig c; let k2 := (1 - k1) / (1 + k1)
        k1 ∈ Set.Ioo (0 : ℝ) 1 ∧ k2 ∈ Set.Ioo (0 : ℝ) 1 ∧ (4 < |c| → k1 ≠ k2) ∧
          (|c| = 4 → k1 = Real.sqrt 2 - 1 ∧ k2 = Real.sqrt 2 - 1) ∧
          (∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 → (bringQuartic c k ↔ k = k1 ∨ k = k2)) ∧
          (∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 →
            (bringQuartic c k ↔ spinInvariant4 ((k ^ 2 : ℝ) : ℂ) = (c : ℂ) ^ 4)) ∧
          modulusIIRad |c| = k1 ∧
          (4 ≤ c → modulusIIRad c = k1) ∧
          (c ≤ -4 → modulusIIRad c = 1 / k1 ∧ 1 < modulusIIRad c ∧
            bringQuartic c (-modulusIIRad c) ∧ ¬bringQuartic c (modulusIIRad c))) := by
  have hquartic_am : ∀ c k : ℝ, 0 < k → k < 1 →
      (bringQuartic c k ↔ 4 * (1 + k ^ 2) ^ 2 = c ^ 2 * k * (1 - k ^ 2)) := by
    intro c k _ _; rw [bringQuartic]
    constructor <;> intro h <;> linarith
  have hsin4 : ∀ θ : ℝ, Real.sin (4 * θ) * (1 + Real.tan θ ^ 2) ^ 2 =
        4 * Real.tan θ * (1 - Real.tan θ ^ 2) := by
    intro θ
    by_cases hc : Real.cos θ = 0
    · have ht : Real.tan θ = 0 := by rw [Real.tan_eq_sin_div_cos, hc, div_zero]
      have hs4 : Real.sin (4 * θ) = 0 := by
        rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul, Real.sin_two_mul, hc]
        ring
      rw [ht, hs4]; ring
    · rw [Real.tan_eq_sin_div_cos,
        show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul, Real.sin_two_mul,
        Real.cos_two_mul']
      have hcs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ; field_simp [hc]
      linear_combination 4 * Real.sin θ * (Real.cos θ ^ 2 - Real.sin θ ^ 2) *
        (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1) * hcs
  refine ⟨?_, ?_⟩
  · intro c k hc hk hq
    rw [hquartic_am c k hk.1 hk.2] at hq
    have hc2 : c ^ 2 < 16 := by
      rw [← sq_abs]; exact (pow_lt_pow_left₀ hc (abs_nonneg c) (by omega)).trans_eq (by norm_num)
    have hprod_pos : 0 < k * (1 - k ^ 2) :=
      mul_pos hk.1 (sub_pos.mpr (pow_lt_one₀ hk.1.le hk.2 (by omega)))
    have hstrict : c ^ 2 * k * (1 - k ^ 2) < 16 * k * (1 - k ^ 2) := by
      have : c ^ 2 * (k * (1 - k ^ 2)) < 16 * (k * (1 - k ^ 2)) :=
        mul_lt_mul_of_pos_right hc2 hprod_pos
      linarith
    have hineq : 16 * k * (1 - k ^ 2) ≤ 4 * (1 + k ^ 2) ^ 2 := by
      have : 4 * (1 + k ^ 2) ^ 2 - 16 * k * (1 - k ^ 2) = 4 * (k ^ 2 + 2 * k - 1) ^ 2 := by ring
      linarith [sq_nonneg (k ^ 2 + 2 * k - 1)]
    linarith
  · intro c hc
    have hc2_ge : 16 ≤ c ^ 2 := by
      have : 4 ^ 2 ≤ |c| ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
      rw [sq_abs] at this; linarith
    have hc2_pos : 0 < c ^ 2 := by linarith
    obtain ⟨α, hα⟩ : ∃ x : ℝ, x = Real.arcsin (16 / c ^ 2) := ⟨_, rfl⟩
    have harg_pos : 0 < 16 / c ^ 2 := div_pos (by norm_num) hc2_pos
    have harg_le : 16 / c ^ 2 ≤ 1 := (div_le_one hc2_pos).mpr hc2_ge
    have hα_pos : 0 < α := hα ▸ Real.arcsin_pos.mpr harg_pos
    have hα_le : α ≤ Real.pi / 2 := hα ▸ Real.arcsin_le_pi_div_two _
    have hsinα : Real.sin α = 16 / c ^ 2 :=
      hα ▸ Real.sin_arcsin (by linarith only [harg_pos]) harg_le
    obtain ⟨θ, hθ⟩ : ∃ x : ℝ, x = 1 / 4 * α := ⟨_, rfl⟩
    have hθ_pos : 0 < θ := hθ ▸ mul_pos (by norm_num) hα_pos
    have hθ_le : θ ≤ Real.pi / 8 := by linarith only [hθ, hα_le]
    obtain ⟨k1, hk1_def⟩ : ∃ x : ℝ, x = modulusIITrig c := ⟨_, rfl⟩
    obtain ⟨k2, hk2_def⟩ : ∃ x : ℝ, x = (1 - k1) / (1 + k1) := ⟨_, rfl⟩
    dsimp only; rw [← hk1_def, ← hk2_def]
    have hk1_eq : k1 = Real.tan θ := by rw [hk1_def, modulusIITrig, hθ, hα]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have htan_pi8 : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
      have hpi8_pos : 0 < Real.tan (Real.pi / 8) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
      have h1 : Real.sin (4 * (Real.pi / 8)) = 1 := by
        rw [show 4 * (Real.pi / 8) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      have h2 := hsin4 (Real.pi / 8); rw [h1, one_mul] at h2
      have hsq : (Real.tan (Real.pi / 8) ^ 2 + 2 * Real.tan (Real.pi / 8) - 1) ^ 2 = 0 := by
        linear_combination h2
      have hquad : Real.tan (Real.pi / 8) ^ 2 + 2 * Real.tan (Real.pi / 8) - 1 = 0 :=
        eq_zero_of_pow_eq_zero hsq
      have hfac : (Real.tan (Real.pi / 8) - (Real.sqrt 2 - 1)) *
          (Real.tan (Real.pi / 8) + (Real.sqrt 2 + 1)) = 0 := by linear_combination hquad - hs2_sq
      rcases mul_eq_zero.mp hfac with ha | hb
      · linarith
      · exfalso; linarith
    have hs2_lt2 : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hk1_pos : 0 < k1 := by
      rw [hk1_eq]; exact Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos (by linarith [Real.pi_pos])
    have hk1_le_s2 : k1 ≤ Real.sqrt 2 - 1 := by
      rw [hk1_eq, ← htan_pi8]
      rcases eq_or_lt_of_le hθ_le with h | h
      · rw [h]
      · exact (Real.strictMonoOn_tan
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h).le
    have hk1_lt1 : k1 < 1 := by linarith
    have hk1_mem : k1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hk1_pos, hk1_lt1⟩
    have hk2_mem : k2 ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [hk2_def]; exact ⟨div_pos (by linarith only [hk1_lt1]) (by linarith only [hk1_pos]),
        (div_lt_one (by linarith only [hk1_pos])).mpr (by linarith only [hk1_pos])⟩
    have hk1_quart : bringQuartic c k1 := by
      rw [hquartic_am c k1 hk1_pos hk1_lt1, hk1_eq]; have h4 := hsin4 θ
      rw [show 4 * θ = α by linarith only [hθ], hsinα] at h4
      rw [div_mul_eq_mul_div, div_eq_iff hc2_pos.ne'] at h4; linarith
    have hk1_ne_k2 : 4 < |c| → k1 ≠ k2 := by
      intro hgt heq
      have hc2_gt : 16 < c ^ 2 := by
        have : 4 ^ 2 < |c| ^ 2 := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
        rw [sq_abs] at this; linarith
      have harg_lt : 16 / c ^ 2 < 1 := (div_lt_one hc2_pos).mpr hc2_gt
      have hα_lt : α < Real.pi / 2 := hα ▸ Real.arcsin_lt_pi_div_two.mpr harg_lt
      have hθ_lt : θ < Real.pi / 8 := by linarith only [hθ, hα_lt]
      have hk1_lt : k1 < Real.sqrt 2 - 1 := by
        rw [hk1_eq, ← htan_pi8]
        exact Real.strictMonoOn_tan
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_lt
      rw [hk2_def, eq_div_iff (by linarith only [hk1_pos] : 1 + k1 ≠ 0)] at heq
      have := mul_lt_mul hk1_lt (by linarith : 1 + k1 ≤ Real.sqrt 2)
        (by linarith : 0 < 1 + k1) (by linarith : 0 ≤ Real.sqrt 2 - 1)
      linarith [show Real.sqrt 2 * (Real.sqrt 2 - 1) = 2 - Real.sqrt 2 by
        linear_combination hs2_sq]
    have hc_eq4 : |c| = 4 → k1 = Real.sqrt 2 - 1 ∧ k2 = Real.sqrt 2 - 1 := by
      intro h4; have hc2_16 : c ^ 2 = 16 := by rw [← sq_abs, h4]; norm_num
      have h1 : k1 = Real.sqrt 2 - 1 := by
        rw [hk1_def, modulusIITrig]
        rw [hc2_16, div_self (by norm_num : (16 : ℝ) ≠ 0), Real.arcsin_one,
          show 1 / 4 * (Real.pi / 2) = Real.pi / 8 by ring, htan_pi8]
      refine ⟨h1, ?_⟩
      rw [hk2_def, h1, div_eq_iff (by linarith only [hs2_pos] : 1 + (Real.sqrt 2 - 1) ≠ 0)]
      linear_combination -hs2_sq
    have hroots : ∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 → (bringQuartic c k ↔ k = k1 ∨ k = k2) := by
      intro k hk; have h1 := (hquartic_am c k1 hk1_pos hk1_lt1).mp hk1_quart
      rw [hquartic_am c k hk.1 hk.2]
      have hpoly : ∀ x y : ℝ,
          4 * (1 + x ^ 2) ^ 2 * (y * (1 - y ^ 2)) - 4 * (1 + y ^ 2) ^ 2 * (x * (1 - x ^ 2)) =
            -4 * (y - x) * ((1 + x) * y - (1 - x)) * ((1 - x) * y + (1 + x)) * (1 + x * y) := by
        intro x y; ring
      constructor
      · intro hk_q
        have hcross :
            4 * (1 + k1 ^ 2) ^ 2 * (k * (1 - k ^ 2)) -
              4 * (1 + k ^ 2) ^ 2 * (k1 * (1 - k1 ^ 2)) = 0 := by
          rw [h1, hk_q]; ring
        rw [hpoly k1 k] at hcross
        have h1mk1 : 0 < 1 - k1 := by linarith
        have hk0 : 0 < k := hk.1; have hf3 : 0 < (1 - k1) * k + (1 + k1) := by positivity
        have hf4 : 0 < 1 + k1 * k := by positivity
        have h12 : -4 * (k - k1) * ((1 + k1) * k - (1 - k1)) = 0 := by
          have := (mul_eq_zero.mp hcross).resolve_right hf4.ne'
          exact (mul_eq_zero.mp this).resolve_right hf3.ne'
        rcases mul_eq_zero.mp h12 with ha | hb
        · left; linarith
        · right; rw [hk2_def, eq_div_iff (by linarith only [hk1_pos])]; linarith only [hb]
      · intro hkk
        have hcross :
            4 * (1 + k1 ^ 2) ^ 2 * (k * (1 - k ^ 2)) -
              4 * (1 + k ^ 2) ^ 2 * (k1 * (1 - k1 ^ 2)) = 0 := by
          rw [hpoly k1 k]
          rcases hkk with rfl | hk2e
          · ring
          · have hsub : (1 + k1) * k - (1 - k1) = 0 := by
              rw [hk2e, hk2_def, mul_div_cancel₀ _ (by linarith only [hk1_pos]), sub_self]
            rw [hsub]; ring
        have hd1 : 0 < k1 * (1 - k1 ^ 2) :=
          mul_pos hk1_pos (sub_pos.mpr (pow_lt_one₀ hk1_pos.le hk1_lt1 (by omega)))
        rw [h1] at hcross
        have : (4 * (1 + k ^ 2) ^ 2 - c ^ 2 * k * (1 - k ^ 2)) * (k1 * (1 - k1 ^ 2)) = 0 := by
          linarith
        linarith [(mul_eq_zero.mp this).resolve_right hd1.ne']
    have hspin : ∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 →
        (bringQuartic c k ↔ spinInvariant4 ((k ^ 2 : ℝ) : ℂ) = (c : ℂ) ^ 4) :=
      bQ_s4 c
    have hrad_abs : modulusIIRad |c| = k1 :=
      radII_eq hc hk2_def hk1_pos hk1_le_s2 hroots
    have hrad_pos : 4 ≤ c → modulusIIRad c = k1 := fun h => by
      rw [← hrad_abs, abs_of_pos (by linarith)]
    have hrad_neg : c ≤ -4 → modulusIIRad c = 1 / k1 ∧ 1 < modulusIIRad c ∧
        bringQuartic c (-modulusIIRad c) ∧ ¬bringQuartic c (modulusIIRad c) := by
      intro hneg; have habs : |c| = -c := abs_of_neg (by linarith)
      let A : ℝ := Real.sqrt 2 * (-c); let B : ℝ := Real.sqrt (c ^ 2 + Real.sqrt (c ^ 4 - 256))
      have hinv : modulusIIRad c = 1 / k1 := by
        rw [← hrad_abs, habs, modulusIIRad, modulusIIRad, neg_sq, show (-c) ^ 4 = c ^ 4 by ring,
          one_div, ← Real.sqrt_inv, inv_div]
        congr 1
        change (Real.sqrt 2 * c - B) / (Real.sqrt 2 * c + B) = (A + B) / (A - B)
        rw [show Real.sqrt 2 * c - B = -(A + B) by dsimp only [A]; ring,
          show Real.sqrt 2 * c + B = -(A - B) by dsimp only [A]; ring, neg_div_neg_eq]
      have hgt1 : 1 < modulusIIRad c := by rw [hinv]; exact one_lt_div hk1_pos |>.mpr hk1_lt1
      have hq1 : k1 ^ 4 + (c / 2) ^ 2 * k1 ^ 3 + 2 * k1 ^ 2 - (c / 2) ^ 2 * k1 + 1 = 0 := hk1_quart
      have hq_neg : bringQuartic c (-modulusIIRad c) := by
        rw [hinv, bringQuartic]; field_simp [hk1_pos.ne']; linarith only [hq1]
      have hq_not : ¬bringQuartic c (modulusIIRad c) := by
        rw [hinv, bringQuartic]; intro h0; field_simp [hk1_pos.ne'] at h0
        have hp : 0 < c ^ 2 * (k1 * (1 - k1 ^ 2)) := mul_pos hc2_pos
          (mul_pos hk1_pos (sub_pos.mpr (pow_lt_one₀ hk1_pos.le hk1_lt1 (by omega))))
        linarith only [hq1, h0, hp]
      exact ⟨hinv, hgt1, hq_neg, hq_not⟩
    exact ⟨hk1_mem, hk2_mem, hk1_ne_k2, hc_eq4, hroots, hspin, hrad_abs, hrad_pos, hrad_neg⟩

/-- Complete proof of Formula II for `x^5 - 5 x + c = 0` (`|c| ≥ 4`) using only Jacobi `ϑ_4`:
`modulusIITrig c ∈ (0, 1)` solves Hermite's quartic, `modulusIIRad c = modulusIITrig c` for
`c ≥ 4`, and for every quartic root `k ∈ (0, 1)` the five quantities `rootII c k n` (`n ∈ Fin 5`)
have all ten denominators nonzero, factor `X^5 - 5 X + c` completely over `ℂ`, are pairwise
distinct for `|c| > 4` (with `±1` appearing as an exact double root when `c = ±4`), and comprise
the real root `rootII c k 0` and the complex-conjugate pairs `(rootII c k 1, rootII c k 4)`
and `(rootII c k 2, rootII c k 3)`. -/
theorem bring_formula_II (c : ℝ) (hc : 4 ≤ |c|) :
    modulusIITrig c ∈ Set.Ioo (0 : ℝ) 1 ∧ bringQuartic c (modulusIITrig c) ∧
      (4 ≤ c → modulusIIRad c = modulusIITrig c) ∧
      ∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 → bringQuartic c k →
        (∀ n : Fin 5, thetaParamDenom theta4 (nomeFifth k) (nome k) n ≠ 0) ∧
        (∀ n : Fin 5, 10 * thetaParam theta4 (nomeFifth k) (nome k) n ^ 2 -
            6 * thetaParam theta4 (nomeFifth k) (nome k) n + 1 ≠ 0) ∧
        ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootII c k n)) =
          Polynomial.X ^ 5 - 5 * Polynomial.X + Polynomial.C (c : ℂ) ∧
        (4 < |c| → Function.Injective (rootII c k)) ∧
        (rootII c k 0).im = 0 ∧
        starRingEnd ℂ (rootII c k 1) = rootII c k 4 ∧
        starRingEnd ℂ (rootII c k 2) = rootII c k 3 := by
  obtain ⟨hk1, _, _, _, hroots, hspin, _, hrad_pos, _⟩ := bringQuartic_classification.2 c hc
  have hk1_q : bringQuartic c (modulusIITrig c) := (hroots _ hk1).mpr (Or.inl rfl)
  have hc_ne : c ≠ 0 := fun h => by simp only [h, abs_zero] at hc; linarith
  refine ⟨hk1, hk1_q, hrad_pos, fun k hk hq => ?_⟩
  obtain ⟨_, _, hτ, _, _, hlam⟩ := jacobi_elliptic_inversion k hk
  have hcC : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc_ne
  have hc4 : (c : ℂ) ^ 4 = spinInvariant4 (modularLambda (ellipticTau k)) := by
    rw [hlam]; exact ((hspin k hk).mp hq).symm
  obtain ⟨r5, hr5_pos, hr5_lt, hr5, hr⟩ := nome_real_pos hk
  have hq_eq : exp (↑Real.pi * I * ellipticTau k) = ((r5 ^ 5 : ℝ) : ℂ) := hr
  have hq5_eq : exp (↑Real.pi * I * ellipticTau k) ^ 5 = (((r5 ^ 5) ^ 5 : ℝ) : ℂ) := by
    rw [hq_eq, ← ofReal_pow]
  have hd_ne : theta4 (exp (↑Real.pi * I * ellipticTau k) ^ 5) ≠ 0 :=
    t4_ne0 (by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (nq_lt1 hτ) (by omega))
  have hrem_real :
      theta4 (exp (↑Real.pi * I * ellipticTau k)) ^ 4 -
        4 * theta4 (exp (↑Real.pi * I * ellipticTau k)) ^ 2 *
          theta4 (exp (↑Real.pi * I * ellipticTau k) ^ 5) ^ 2 +
        5 * theta4 (exp (↑Real.pi * I * ellipticTau k) ^ 5) ^ 4 ≠ 0 :=
    bq_ne0 hd_ne
      (by rw [hq_eq]; exact theta4_real_of_real)
      (by rw [hq5_eq]; exact theta4_real_of_real)
  obtain ⟨hden1, hden2, hfac⟩ :=
    bring_theta4_general_tau (ellipticTau k) (c : ℂ) hτ hcC hc4 (Or.inl hrem_real)
  have _ := hr5_pos; have _ := hr5_lt
  have hinj : 4 < |c| → Function.Injective (rootII c k) := fun hgt => by
    have hc4_gt : 256 < c ^ 4 := by
      have : 4 ^ 4 < |c| ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
      rw [show |c| ^ 4 = (|c| ^ 2) ^ 2 by ring, sq_abs] at this
      linarith
    have hc4_ne : (c : ℂ) ^ 4 - 256 ≠ 0 := fun h => by
      have : c ^ 4 - 256 = 0 := ofReal_injective (by push_cast; exact h)
      linarith
    exact bm_nd hc4_ne (rootII c k) hfac
  have hp_conj : starRingEnd ℂ (nomeFifth k) = nomeFifth k := by rw [hr5, conj_ofReal]
  have hq_conj : starRingEnd ℂ (nome k) = nome k := by rw [hr, conj_ofReal]
  have hconj : ∀ n : Fin 5, starRingEnd ℂ (rootII c k n) = rootII c k (-n) := fun n => by
    simp only [rootII, map_mul, conj_ofReal, st_bF,
      st_tPar star_theta4 hp_conj hq_conj]
  have h0 : (rootII c k 0).im = 0 :=
    conj_eq_iff_im.mp (by simpa only [show (-0 : Fin 5) = 0 from rfl] using hconj 0)
  exact ⟨hden1, hden2, hfac, hinj, h0, hconj 1, hconj 2⟩
private lemma sI4_fricke {τ : ℂ} (hτ : 0 < τ.im) :
    spinInvariant4 (modularLambda (-2 / τ)) = spinInvariant4 (modularLambda τ) := by
  let σ : ℂ := -1 / τ
  have hτ_ne : τ ≠ 0 := fun h => by rw [h, zero_im] at hτ; exact lt_irrefl 0 hτ
  have hσ : 0 < σ.im := by
    have hnorm : 0 < normSq τ := normSq_pos.mpr hτ_ne
    simp only [σ, neg_div, one_div, neg_im, inv_im, neg_neg]; exact div_pos hτ hnorm
  have h2σ_eq : (-2 : ℂ) / τ = 2 * σ := by dsimp only [σ]; ring
  let t : ℂ := exp (↑Real.pi * I * σ / 4)
  have ht : ‖t‖ < 1 := by
    simpa only [t, ofReal_ofNat] using
      ne_lt1 hσ (d := (4 : ℝ)) (by norm_num)
  let qσ : ℂ := exp (↑Real.pi * I * σ)
  have ht4 : t ^ 4 = qσ := by dsimp only [t, qσ]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have ht2 : t ^ 2 = exp (↑Real.pi * I * (2 * σ) / 4) := by
    dsimp only [t]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hq2σ : qσ ^ 2 = exp (↑Real.pi * I * (2 * σ)) := by
    dsimp only [qσ]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨hadd, hsub⟩ := landen_34 ht
  rw [ht4, hq2σ] at hadd
  rw [ht4, ht2] at hsub
  have h3σ : theta3 qσ ≠ 0 := t3_ne0 (nq_lt1 hσ)
  let μ : ℂ := theta4 qσ ^ 2 / theta3 qσ ^ 2
  obtain ⟨h1subσ, _, _, _, _, _⟩ := mlam_p hσ
  obtain ⟨_, hlam0, hlam1, hSτ, _, _⟩ := mlam_p hτ
  have hμ_sq : μ ^ 2 = modularLambda τ := by
    dsimp only [μ]; rw [div_pow, ← pow_mul, ← pow_mul, show 2 * 2 = 4 by omega, ← h1subσ]
    change 1 - modularLambda (-1 / τ) = modularLambda τ
    rw [hSτ]; ring
  have hμ_ne : μ ≠ 0 := fun h => hlam0 (by rw [← hμ_sq, h, zero_pow (by omega)])
  have h1pμ : 1 + μ ≠ 0 := fun h => by
    have : μ = -1 := by linear_combination h
    exact hlam1 (by rw [← hμ_sq, this]; norm_num)
  have h1mμ : 1 - μ ≠ 0 := fun h => by
    have : μ = 1 := by linear_combination -h
    exact hlam1 (by rw [← hμ_sq, this]; norm_num)
  have hlam2σ : modularLambda (2 * σ) = ((1 - μ) / (1 + μ)) ^ 2 := by
    rw [modularLambda, show theta2Tau (2 * σ) = theta2Quarter
      (exp (↑Real.pi * I * (2 * σ) / 4)) from rfl]
    have h24 : 4 * theta2Quarter (exp (↑Real.pi * I * (2 * σ) / 4)) ^ 4 =
        (theta3 qσ ^ 2 - theta4 qσ ^ 2) ^ 2 := by
      calc 4 * theta2Quarter (exp (↑Real.pi * I * (2 * σ) / 4)) ^ 4
          = (2 * theta2Quarter (exp (↑Real.pi * I * (2 * σ) / 4)) ^ 2) ^ 2 := by ring
        _ = (theta3 qσ ^ 2 - theta4 qσ ^ 2) ^ 2 := by rw [← hsub]
    have h34 : 4 * theta3 (exp (↑Real.pi * I * (2 * σ))) ^ 4 =
        (theta3 qσ ^ 2 + theta4 qσ ^ 2) ^ 2 := by
      calc 4 * theta3 (exp (↑Real.pi * I * (2 * σ))) ^ 4
          = (2 * theta3 (exp (↑Real.pi * I * (2 * σ))) ^ 2) ^ 2 := by ring
        _ = (theta3 qσ ^ 2 + theta4 qσ ^ 2) ^ 2 := by rw [← hadd]
    have h3_2σ : theta3 (exp (↑Real.pi * I * (2 * σ))) ≠ 0 :=
      t3_ne0 (nq_lt1 (by
        rw [mul_im, show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
        linarith))
    have h3σ2 : theta3 qσ ^ 2 ≠ 0 := pow_ne_zero 2 h3σ; dsimp only [μ]
    rw [show theta2Quarter (exp (↑Real.pi * I * (2 * σ) / 4)) ^ 4 /
        theta3 (exp (↑Real.pi * I * (2 * σ))) ^ 4 =
        (4 * theta2Quarter (exp (↑Real.pi * I * (2 * σ) / 4)) ^ 4) /
        (4 * theta3 (exp (↑Real.pi * I * (2 * σ))) ^ 4) by
          field_simp [h3_2σ], h24, h34]
    have hsum_ne : theta3 qσ ^ 2 + theta4 qσ ^ 2 ≠ 0 := fun h0 =>
      h1pμ (by dsimp only [μ]; rw [one_add_div h3σ2, h0, zero_div])
    field_simp [h3σ2, hsum_ne]
  rw [h2σ_eq, hlam2σ, ← hμ_sq, spinInvariant4, spinInvariant4]
  have h1sub_μ2 : 1 - μ ^ 2 ≠ 0 := by
    rw [show 1 - μ ^ 2 = (1 - μ) * (1 + μ) by ring]
    exact mul_ne_zero h1mμ h1pμ
  have h4 : 1 - ((1 - μ) / (1 + μ)) ^ 2 = 4 * μ / (1 + μ) ^ 2 := by
    rw [div_pow, one_sub_div (pow_ne_zero 2 h1pμ)]; congr 1; ring
  have ha : 1 + ((1 - μ) / (1 + μ)) ^ 2 = 2 * (1 + μ ^ 2) / (1 + μ) ^ 2 := by
    rw [div_pow, one_add_div (pow_ne_zero 2 h1pμ)]; congr 1; ring
  have hp2 := pow_ne_zero 2 h1pμ
  have hd1 : ((1 - μ) / (1 + μ)) ^ 2 * (4 * μ / (1 + μ) ^ 2) ^ 2 =
      (1 - μ) ^ 2 * (4 * μ) ^ 2 / ((1 + μ) ^ 2 * ((1 + μ) ^ 2) ^ 2) := by
    rw [div_pow, div_pow, div_mul_div_comm]
  have hn1 : 16 * (2 * (1 + μ ^ 2) / (1 + μ) ^ 2) ^ 4 =
      16 * (2 * (1 + μ ^ 2)) ^ 4 / ((1 + μ) ^ 2) ^ 4 := by rw [div_pow, mul_div_assoc]
  rw [h4, ha, hd1, hn1, div_div_div_eq, div_eq_div_iff
    (mul_ne_zero (pow_ne_zero 4 hp2)
      (mul_ne_zero (pow_ne_zero 2 h1mμ) (pow_ne_zero 2 (mul_ne_zero (by norm_num) hμ_ne))))
    (mul_ne_zero (pow_ne_zero 2 hμ_ne) (pow_ne_zero 2 h1sub_μ2))]
  ring
private lemma star_lam {τ : ℂ} (hτ : 0 < τ.im) :
    starRingEnd ℂ (modularLambda τ) = modularLambda (-starRingEnd ℂ τ) := by
  have _ := hτ
  have hexp1 : starRingEnd ℂ (exp (↑Real.pi * I * τ)) =
      exp (↑Real.pi * I * (-starRingEnd ℂ τ)) := by
    rw [← exp_conj]; congr 1
    simp only [map_mul, conj_ofReal, conj_I]; ring
  have hexp4 : starRingEnd ℂ (exp (↑Real.pi * I * τ / 4)) =
      exp (↑Real.pi * I * (-starRingEnd ℂ τ) / 4) := by
    rw [← exp_conj]; congr 1
    simp only [map_div₀, map_mul, conj_ofReal, conj_I, map_ofNat]; ring
  simp only [modularLambda, theta2Tau, map_div₀, map_pow, st_t2Q, star_theta3,
    hexp1, hexp4]
private lemma continuousOn_modularLambda :
    ContinuousOn modularLambda {τ : ℂ | 0 < τ.im} := by
  refine ContinuousOn.div ?_ ?_ fun τ hτ =>
    pow_ne_zero 4 (t3_ne0 (nq_lt1 hτ))
  · refine ContinuousOn.pow (s := {τ : ℂ | 0 < τ.im})
      (fun τ (hτ : 0 < τ.im) => ContinuousAt.continuousWithinAt ?_) 4
    have h1 : ContinuousAt (fun z : ℂ => exp (↑Real.pi * I * z / 4) * jacobiTheta₂ (z / 2) z) τ :=
      (continuous_exp.comp
        ((continuous_const.mul continuous_id).div_const 4)).continuousAt.mul
        ((continuousAt_jacobiTheta₂ (τ / 2) hτ).comp
          (f := fun z : ℂ => (z / 2, z))
          ((continuous_id.div_const 2).prodMk continuous_id).continuousAt)
    exact h1.congr (eventually_of_mem
      (isOpen_lt continuous_const continuous_im |>.mem_nhds hτ)
      fun z hz => (t2_eq_jT2 z hz).symm)
  · refine ContinuousOn.pow (s := {τ : ℂ | 0 < τ.im})
      (fun τ (hτ : 0 < τ.im) => ContinuousAt.continuousWithinAt ?_) 4
    have h1 : ContinuousAt (fun z : ℂ => jacobiTheta₂ 0 z) τ :=
      (continuousAt_jacobiTheta₂ 0 hτ).comp (f := fun z : ℂ => (0, z))
        (continuous_const.prodMk continuous_id).continuousAt
    exact h1.congr (eventually_of_mem
      (isOpen_lt continuous_const continuous_im |>.mem_nhds hτ)
      fun z _ => (t3_eq_jT2 z).symm)

/-- Extension of Formula II across the entire three-real-root casus irreducibilis `0 < |c| < 4`:
although Hermite's quartic has no root `k ∈ (0, 1)`, there exists an explicit period ratio
`τ = √2 exp(i φ)` with `φ ∈ (π / 4, π / 2)` on the Fricke circle `|τ| = √2` (connecting `τ = 1 + i`
at `c = 0` to `τ = i √2` at `|c| = 4`) at which `I_4(λ(τ)) = c^4`, all ten denominators of
Formula II are nonzero, and the five distinct `ϑ_4`-values `rootIITau c τ n` (`n ∈ Fin 5`) factor
`X^5 - 5 X + c` completely over `ℂ`. -/
theorem bring_formula_II_casus_irreducibilis (c : ℝ) (hc0 : c ≠ 0) (hc4 : |c| < 4) :
    ∃ φ : ℝ, φ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2) ∧
      let τ : ℂ := (Real.sqrt 2 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
      let p : ℂ := Complex.exp (Real.pi * Complex.I * τ / 5)
      let q : ℂ := Complex.exp (Real.pi * Complex.I * τ)
      0 < τ.im ∧ spinInvariant4 (modularLambda τ) = (c : ℂ) ^ 4 ∧
        (∀ n : Fin 5, thetaParamDenom theta4 p q n ≠ 0) ∧
        (∀ n : Fin 5, 10 * thetaParam theta4 p q n ^ 2 - 6 * thetaParam theta4 p q n + 1 ≠ 0) ∧
        ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootIITau (c : ℂ) τ n)) =
          Polynomial.X ^ 5 - 5 * Polynomial.X + Polynomial.C (c : ℂ) ∧
        Function.Injective (rootIITau (c : ℂ) τ) := by
  let γ : ℝ → ℂ := fun φ => (Real.sqrt 2 : ℂ) * exp ((φ : ℂ) * I)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hγ_im : ∀ φ ∈ Set.Icc (Real.pi / 4) (Real.pi / 2), 0 < (γ φ).im := by
    intro φ hφ; dsimp only [γ]
    rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, exp_ofReal_mul_I_im]
    exact mul_pos hs2_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hφ.1])
      (by linarith [Real.pi_pos, hφ.2]))
  have hγ_fricke : ∀ φ : ℝ, (-2 : ℂ) / γ φ = -starRingEnd ℂ (γ φ) := by
    intro φ
    have hγ_ne : γ φ ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hs2_pos.ne')
      (exp_ne_zero _)
    rw [div_eq_iff hγ_ne]; dsimp only [γ]
    rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I]
    have hexp : exp (-((φ : ℂ) * I)) * exp ((φ : ℂ) * I) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    symm
    calc -((Real.sqrt 2 : ℂ) * exp ((φ : ℂ) * (-I))) *
          ((Real.sqrt 2 : ℂ) * exp ((φ : ℂ) * I))
        = -(((Real.sqrt 2 ^ 2 : ℝ) : ℂ) * (exp (-((φ : ℂ) * I)) * exp ((φ : ℂ) * I))) := by
          rw [mul_neg]; push_cast; ring
      _ = -2 := by rw [hs2_sq, hexp]; norm_num
  let S : ℝ → ℂ := fun φ => spinInvariant4 (modularLambda (γ φ))
  have hS_im : ∀ φ ∈ Set.Icc (Real.pi / 4) (Real.pi / 2), (S φ).im = 0 := by
    intro φ hφ; apply conj_eq_iff_im.mp; dsimp only [S]
    simp only [spinInvariant4, map_div₀, map_mul, map_pow, map_add, map_sub, map_one, map_ofNat]
    change spinInvariant4 (starRingEnd ℂ (modularLambda (γ φ))) =
      spinInvariant4 (modularLambda (γ φ))
    rw [star_lam (hγ_im φ hφ), ← hγ_fricke φ, sI4_fricke (hγ_im φ hφ)]
  have hγ_pi4 : γ (Real.pi / 4) = 1 + I := by
    dsimp only [γ]
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    apply Complex.ext <;>
      simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, one_re, one_im]
    · have : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by nlinarith [hs2_sq]
      linarith
    · have : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by nlinarith [hs2_sq]
      linarith
  have hS_pi4 : S (Real.pi / 4) = 0 := by
    dsimp only [S]
    rw [hγ_pi4, add_comm (1 : ℂ) I,
      (mlam_p (by simp only [I_im, zero_lt_one] : 0 < I.im)).2.2.2.2.1,
      bring_formula_I_lemniscatic.2.2.2.1, spinInvariant4]
    norm_num
  have hγ_pi2 : γ (Real.pi / 2) = (Real.sqrt 2 : ℂ) * I := by
    dsimp only [γ]
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two, ofReal_zero, ofReal_one,
      zero_add, one_mul]
  have hS_pi2 : S (Real.pi / 2) = 256 := by
    let σ : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * I
    have h2σ : (2 : ℂ) * σ = (Real.sqrt 2 : ℂ) * I := by
      dsimp only [σ]
      have : (2 : ℝ) * (1 / Real.sqrt 2) = Real.sqrt 2 := by
        field_simp [hs2_pos.ne']; linarith [hs2_sq]
      calc (2 : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * I)
          = (((2 * (1 / Real.sqrt 2) : ℝ) : ℂ)) * I := by push_cast; ring
        _ = (Real.sqrt 2 : ℂ) * I := by rw [this]
    have hinv_s2 : (-1 : ℂ) / ((Real.sqrt 2 : ℂ) * I) = σ := by
      dsimp only [σ]; rw [div_eq_iff (mul_ne_zero (ofReal_ne_zero.mpr hs2_pos.ne') I_ne_zero)]
      have hI2 : I * I = -1 := I_mul_I; push_cast; field_simp [hs2_pos.ne']; simp only [I_sq]
    have hτ2_im : 0 < ((Real.sqrt 2 : ℂ) * I).im := by
      simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_mul, add_zero]
      exact hs2_pos
    have hσ_im : 0 < σ.im := by
      simp only [σ, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_mul, add_zero]
      positivity
    obtain ⟨_, h3r, h2r, h2p, h3gt, _, _, _⟩ := theta_im hs2_pos
    have h3p : 0 < t3R (Real.exp (-Real.pi * Real.sqrt 2)) := zero_lt_one.trans h3gt
    have hlam_real : ∃ L : ℝ, 0 < L ∧ L < 1 ∧ modularLambda ((Real.sqrt 2 : ℂ) * I) = (L : ℂ) := by
      let L : ℝ := t2R (Real.sqrt 2) ^ 4 /
        t3R (Real.exp (-Real.pi * Real.sqrt 2)) ^ 4
      have hL_eq : modularLambda ((Real.sqrt 2 : ℂ) * I) = (L : ℂ) := by
        rw [modularLambda, h2r, h3r]; dsimp only [L]; push_cast; rfl
      have hL_pos : 0 < L := by dsimp only [L]; positivity
      have h1mL_pos : 0 < 1 - L := by
        obtain ⟨_, h3sr, h2sr, h2sp, h3sgt, _, _, _⟩ := theta_im
          (show 0 < 1 / Real.sqrt 2 by positivity)
        have h3sp : 0 < t3R (Real.exp (-Real.pi * (1 / Real.sqrt 2))) :=
          zero_lt_one.trans h3sgt
        have hS := (mlam_p hτ2_im).2.2.2.1; rw [hinv_s2, hL_eq] at hS
        have hLs_eq : modularLambda σ = ((t2R (1 / Real.sqrt 2) ^ 4 /
              t3R (Real.exp (-Real.pi * (1 / Real.sqrt 2))) ^ 4 : ℝ) : ℂ) := by
          dsimp only [σ]; rw [modularLambda, h2sr, h3sr]; push_cast; rfl
        rw [hLs_eq] at hS
        have hr : 1 - L = t2R (1 / Real.sqrt 2) ^ 4 /
            t3R (Real.exp (-Real.pi * (1 / Real.sqrt 2))) ^ 4 :=
          ofReal_injective (by simp only [ofReal_sub, ofReal_one, hS])
        rw [hr]; positivity
      exact ⟨L, hL_pos, by linarith, hL_eq⟩
    rcases hlam_real with ⟨L, hL0, hL1, hL_eq⟩
    let k0 : ℝ := Real.sqrt L; have hk0_pos : 0 < k0 := Real.sqrt_pos.mpr hL0
    have hk0_sq : k0 ^ 2 = L := Real.sq_sqrt hL0.le; let t : ℂ := exp (↑Real.pi * I * σ / 4)
    have ht : ‖t‖ < 1 := by
      simpa only [t, ofReal_ofNat] using
        ne_lt1 hσ_im (d := (4 : ℝ)) (by norm_num)
    obtain ⟨hadd, hsub⟩ := landen_34 ht
    let qσ : ℂ := exp (↑Real.pi * I * σ)
    have ht4 : t ^ 4 = qσ := by dsimp only [t, qσ]; rw [← exp_nat_mul]; congr 1; push_cast; ring
    have ht2 : t ^ 2 = exp (↑Real.pi * I * ((Real.sqrt 2 : ℂ) * I) / 4) := by
      rw [← h2σ]; dsimp only [t]; rw [← exp_nat_mul]; congr 1; push_cast; ring
    have hq2σ : qσ ^ 2 = exp (↑Real.pi * I * ((Real.sqrt 2 : ℂ) * I)) := by
      rw [← h2σ]; dsimp only [qσ]; rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [ht4, hq2σ] at hadd; rw [ht4, ht2] at hsub
    have h4σ_sq : theta4 qσ ^ 2 / theta3 qσ ^ 2 = (k0 : ℂ) := by
      obtain ⟨h3sr, h3sp, _, _, _⟩ := theta_im (show 0 < 1 / Real.sqrt 2 by positivity)
      obtain ⟨hs3, hs2, _⟩ := theta_S hτ2_im
      rw [hinv_s2] at hs3 hs2
      have h4_div : theta4 qσ ^ 2 / theta3 qσ ^ 2 = ((t2R (Real.sqrt 2) ^ 2 /
            t3R (Real.exp (-Real.pi * Real.sqrt 2)) ^ 2 : ℝ) : ℂ) := by
        obtain ⟨_, _, hs4'⟩ := theta_S hσ_im
        have hinvσ : (-1 : ℂ) / σ = (Real.sqrt 2 : ℂ) * I := by
          rw [← hinv_s2]; field_simp [mul_ne_zero (ofReal_ne_zero.mpr hs2_pos.ne')
            I_ne_zero]
        obtain ⟨hs3', hs2', _⟩ := theta_S hσ_im
        rw [hinvσ] at hs3' hs2'
        have hs_ne : (-I * σ) ^ ((1 : ℂ) / 2) ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at hs3'; exact t3_ne0 (nq_lt1 hτ2_im) hs3'
        have hrat : theta4 qσ / theta3 qσ = theta2Tau ((Real.sqrt 2 : ℂ) * I) /
              theta3 (exp (↑Real.pi * I * ((Real.sqrt 2 : ℂ) * I))) := by
          rw [hs2', hs3']; exact (mul_div_mul_left _ _ hs_ne).symm
        rw [← div_pow, hrat, h2r, h3r, ← ofReal_div, ← ofReal_pow, div_pow]
      have hval : t2R (Real.sqrt 2) ^ 2 /
          t3R (Real.exp (-Real.pi * Real.sqrt 2)) ^ 2 = k0 := by
        have hpos : 0 < t2R (Real.sqrt 2) ^ 2 /
            t3R (Real.exp (-Real.pi * Real.sqrt 2)) ^ 2 := by positivity
        have hsq : (t2R (Real.sqrt 2) ^ 2 /
            t3R (Real.exp (-Real.pi * Real.sqrt 2)) ^ 2) ^ 2 = k0 ^ 2 := by
          rw [hk0_sq, div_pow, ← pow_mul, ← pow_mul]
          exact ofReal_injective (by rw [← hL_eq, modularLambda, h2r, h3r]; push_cast; rfl)
        exact (sq_eq_sq₀ hpos.le hk0_pos.le).mp hsq
      rw [h4_div, hval]
    have hland : L = ((1 - k0) / (1 + k0)) ^ 2 := by
      have h3σ : theta3 qσ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (t3_ne0 (nq_lt1 hσ_im))
      have h4eq : theta4 qσ ^ 2 = (k0 : ℂ) * theta3 qσ ^ 2 := (div_eq_iff h3σ).mp h4σ_sq
      have hadd' : 2 * theta3 (exp (↑Real.pi * I * ((Real.sqrt 2 : ℂ) * I))) ^ 2 =
          (1 + (k0 : ℂ)) * theta3 qσ ^ 2 := by rw [← hadd, h4eq]; ring
      have hsub' : 2 * theta2Tau ((Real.sqrt 2 : ℂ) * I) ^ 2 = (1 - (k0 : ℂ)) * theta3 qσ ^ 2 := by
        change 2 * theta2Quarter (exp (↑Real.pi * I * ((Real.sqrt 2 : ℂ) * I) / 4)) ^ 2 = _
        rw [← hsub, h4eq]; ring
      have hL_C : (L : ℂ) = (((1 - k0) / (1 + k0)) ^ 2 : ℂ) := by
        rw [← hL_eq, modularLambda]
        have h3_ne : theta3 (exp (↑Real.pi * I * ((Real.sqrt 2 : ℂ) * I))) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (t3_ne0 (nq_lt1 hτ2_im))
        have h1pk : (1 : ℂ) + (k0 : ℂ) ≠ 0 := by exact_mod_cast (show (1 : ℝ) + k0 ≠ 0 by linarith)
        calc theta2Tau ((Real.sqrt 2 : ℂ) * I) ^ 4 /
              theta3 (exp (↑Real.pi * I * ((Real.sqrt 2 : ℂ) * I))) ^ 4
            = (2 * theta2Tau ((Real.sqrt 2 : ℂ) * I) ^ 2) ^ 2 /
              (2 * theta3 (exp (↑Real.pi * I * ((Real.sqrt 2 : ℂ) * I))) ^ 2) ^ 2 := by
              field_simp [h3_ne]
          _ = ((1 - (k0 : ℂ)) * theta3 qσ ^ 2) ^ 2 / ((1 + (k0 : ℂ)) * theta3 qσ ^ 2) ^ 2 := by
              rw [hsub', hadd']
          _ = (((1 - k0) / (1 + k0)) ^ 2 : ℂ) := by
              rw [mul_pow, mul_pow, mul_div_mul_right _ _ (pow_ne_zero 2 h3σ), ← div_pow]
      exact ofReal_injective (by push_cast; exact hL_C)
    have hk0_lt1 : k0 < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith)
    have hk0_eq : k0 = (1 - k0) / (1 + k0) :=
      (sq_eq_sq₀ hk0_pos.le (div_nonneg (by linarith) (by linarith))).mp (hk0_sq.trans hland)
    rw [eq_div_iff (by linarith : 1 + k0 ≠ 0)] at hk0_eq
    have hL_val : L = 3 - 2 * Real.sqrt 2 := by
      have hk1s := (sq_eq_sq₀ (by linarith : 0 ≤ k0 + 1) hs2_pos.le).mp
        (by linear_combination hk0_eq - hs2_sq)
      rw [← hk0_sq, show k0 = Real.sqrt 2 - 1 by linarith]; linear_combination hs2_sq
    dsimp only [S]; rw [hγ_pi2, hL_eq, spinInvariant4]
    have hL0C : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL0.ne'
    have h1L0C : (1 : ℂ) - (L : ℂ) ≠ 0 := by
      have : (1 : ℂ) - (L : ℂ) = ((1 - L : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact ofReal_ne_zero.mpr (by linarith)
    rw [div_eq_iff (mul_ne_zero hL0C (pow_ne_zero 2 h1L0C))]
    have hR : 16 * (1 + L) ^ 4 = 256 * (L * (1 - L) ^ 2) := by
      rw [hL_val]
      linear_combination (256 * Real.sqrt 2 ^ 2 - 512) * hs2_sq
    exact_mod_cast hR
  have hγ_cont : Continuous γ :=
    continuous_const.mul (continuous_exp.comp
      (continuous_ofReal.mul continuous_const))
  have hlam_cont : ContinuousOn (fun φ => modularLambda (γ φ))
      (Set.Icc (Real.pi / 4) (Real.pi / 2)) :=
    continuousOn_modularLambda.comp hγ_cont.continuousOn fun φ hφ => hγ_im φ hφ
  have hS_cont : ContinuousOn (fun φ => (S φ).re) (Set.Icc (Real.pi / 4) (Real.pi / 2)) := by
    refine continuous_re.comp_continuousOn ?_
    refine ContinuousOn.div
      (continuousOn_const.mul ((continuousOn_const.add hlam_cont).pow 4))
      (hlam_cont.mul ((continuousOn_const.sub hlam_cont).pow 2)) ?_
    intro φ hφ
    obtain ⟨_, h0, h1, _, _, _⟩ := mlam_p (hγ_im φ hφ)
    exact mul_ne_zero h0 (pow_ne_zero 2 (sub_ne_zero.mpr h1.symm))
  have hc4_pos : 0 < c ^ 4 := by have : 0 < c ^ 2 := sq_pos_of_ne_zero hc0; positivity
  have hc4_lt : c ^ 4 < 256 := by
    have : |c| ^ 4 < 4 ^ 4 := pow_lt_pow_left₀ hc4 (abs_nonneg c) (by omega)
    rw [show |c| ^ 4 = (|c| ^ 2) ^ 2 by ring, sq_abs] at this
    linarith
  have hc4_mem : c ^ 4 ∈ Set.Ioo (S (Real.pi / 4)).re (S (Real.pi / 2)).re := by
    rw [hS_pi4, hS_pi2, zero_re, show ((256 : ℂ)).re = 256 by norm_num]; exact ⟨hc4_pos, hc4_lt⟩
  obtain ⟨φ, hφ, hφ_eq⟩ := intermediate_value_Ioo
    (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi / 2) hS_cont hc4_mem
  have hφ_Icc : φ ∈ Set.Icc (Real.pi / 4) (Real.pi / 2) := ⟨hφ.1.le, hφ.2.le⟩
  have hS_eq : S φ = (c : ℂ) ^ 4 := by
    apply Complex.ext
    · dsimp only at hφ_eq; rw [hφ_eq]; simp only [← ofReal_pow, ofReal_re]
    · rw [hS_im φ hφ_Icc]
      have : ((c : ℂ) ^ 4) = ((c ^ 4 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ofReal_im]
  have hcC : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc0
  have hc4_ne648 : (c : ℂ) ^ 4 ≠ 648 := fun h => by
    have : c ^ 4 = 648 := ofReal_injective (by push_cast; exact h)
    linarith
  have hc4_ne256 : (c : ℂ) ^ 4 - 256 ≠ 0 := fun h => by
    have : c ^ 4 - 256 = 0 := ofReal_injective (by push_cast; exact h)
    linarith
  obtain ⟨hden1, hden2, hfac⟩ :=
    bring_theta4_general_tau (γ φ) (c : ℂ) (hγ_im φ hφ_Icc) hcC hS_eq.symm (Or.inr hc4_ne648)
  exact ⟨φ, hφ, hγ_im φ hφ_Icc, hS_eq, hden1, hden2, hfac, bm_nd hc4_ne256 _ hfac⟩

end

section
open Complex Polynomial
private lemma compTau_pos_im {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (compTau k).im ∧ ∃ yp : ℝ, 0 < yp ∧ compTau k = (yp : ℂ) * I ∧
        ellipticTau k = ((1 / yp : ℝ) : ℂ) * I := by
  obtain ⟨hK, hKp, _, _, _, _⟩ := jacobi_elliptic_inversion k hk
  let yp : ℝ := ellipticK k / ellipticK (Real.sqrt (1 - k ^ 2))
  have hyp : 0 < yp := div_pos hK hKp
  have htau : ellipticTau k = ((1 / yp : ℝ) : ℂ) * I := by
    rw [ellipticTau]; dsimp only [yp]; rw [one_div_div]
  have hct : compTau k = (yp : ℂ) * I := by
    rw [compTau, htau]
    have hne : ((1 / yp : ℝ) : ℂ) * I ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) I_ne_zero
    rw [div_eq_iff hne]; have hI2 : I * I = -1 := I_mul_I
    have hypc : (yp : ℂ) ≠ 0 := ofReal_ne_zero.mpr hyp.ne'
    push_cast; field_simp [hypc]; simp only [I_sq]
  refine ⟨by rw [hct]; simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_mul,
    add_zero]; exact hyp, yp, hyp, hct, htau⟩
private lemma t2_t2Q {s : ℝ} (hs : 0 < s) :
    theta2 (((s ^ 4 : ℝ) : ℂ)) = theta2Quarter (s : ℂ) := by
  have hs4 : 0 < s ^ 4 := by positivity
  have hcpow : (((s ^ 4 : ℝ) : ℂ)) ^ ((1 : ℂ) / 4) = (s : ℂ) := by
    rw [show ((1 : ℂ) / 4) = (((1 / 4 : ℝ) : ℂ)) by push_cast; ring,
      ← ofReal_cpow hs4.le, ← Real.rpow_natCast s 4, ← Real.rpow_mul hs.le]
    congr 1; norm_num
  rw [theta2, theta2Quarter, hcpow]; congr 1
  refine tsum_congr fun n => ?_
  rw [ofReal_pow, ← pow_mul]

/-- Complete resolution of the `ϑ_2` analogue (Formula III) for `x^5 - 5 x + c = 0` (`|c| ≥ 4`):
for every Hermite quartic root `k ∈ (0, 1)` with complementary period ratio
`τ' = compTau k = -1 / τ(k)` and `t = exp(π i τ' / 20)`:
(1) the single-modulus quarter-nome formula `rootIIIQuarter c k n` (`n ∈ Fin 5`) has all ten
denominators nonzero, factors `X^5 - 5 X + c` completely over `ℂ` using only `ϑ_2` at the single
fixed period ratio `τ'` (equivalently via the `8 n`-shifts `ϑ_2((τ' + 8 n) / 5)`), is pairwise
distinct for `|c| > 4`, has real `n = 0` root, and has conjugate pairs `(1, 4)` and `(2, 3)`;
(2) at `n = 0`, `rootIIIPrincipal c k 0 = rootIIITauShift c k 0 = rootIIIQuarter c k 0 =
rootII c k 0` gives the exact real root via Jacobi's imaginary transformation;
(3) at `n = 4`, `rootIIITauShift c k 4 = rootIIIQuarter c k 1` is also an exact root of
`x^5 - 5 x + c = 0` (since `2 · 4 = 8 · 1`); and
(4) the five-root modular-shift completion `rootIIIModular c k n` equals `rootII c k n` for every
`n ∈ Fin 5`, hence also factors `X^5 - 5 X + c` completely over `ℂ`. -/
theorem bring_formula_III_resolutions (c : ℝ) (hc : 4 ≤ |c|) (k : ℝ)
    (hk : k ∈ Set.Ioo (0 : ℝ) 1) (hq : bringQuartic c k) :
    let t : ℂ := Complex.exp (Real.pi * Complex.I * compTau k / 20)
    (∀ n : Fin 5, thetaParamDenom theta2Quarter t (t ^ 5) n ≠ 0) ∧ (∀ n : Fin 5,
        10 * thetaParam theta2Quarter t (t ^ 5) n ^ 2 -
          6 * thetaParam theta2Quarter t (t ^ 5) n + 1 ≠ 0) ∧
      ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootIIIQuarter c k n)) =
        Polynomial.X ^ 5 - 5 * Polynomial.X + Polynomial.C (c : ℂ) ∧
      (4 < |c| → Function.Injective (rootIIIQuarter c k)) ∧
      (rootIIIQuarter c k 0).im = 0 ∧
      starRingEnd ℂ (rootIIIQuarter c k 1) = rootIIIQuarter c k 4 ∧
      starRingEnd ℂ (rootIIIQuarter c k 2) = rootIIIQuarter c k 3 ∧
      (∀ n : Fin 5,
        theta2Quarter (zeta5 ^ (n : ℕ) * t) = theta2Tau ((compTau k + 8 * (n : ℕ)) / 5)) ∧
      rootIIIPrincipal c k 0 = rootII c k 0 ∧
      rootIIITauShift c k 0 = rootII c k 0 ∧
      rootIIIQuarter c k 0 = rootII c k 0 ∧
      rootIIITauShift c k 4 = rootIIIQuarter c k 1 ∧
      rootIIITauShift c k 4 ^ 5 - 5 * rootIIITauShift c k 4 + (c : ℂ) = 0 ∧
      (∀ n : Fin 5, rootIIIModular c k n = rootII c k n) := by
  intro t; have hc_ne : c ≠ 0 := fun h => by simp only [h, abs_zero] at hc; linarith
  have hcC : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc_ne
  obtain ⟨_, _, _, _, _, hspin, _, _, _⟩ := bringQuartic_classification.2 c hc
  obtain ⟨_, _, hτ, _, _, hlam⟩ := jacobi_elliptic_inversion k hk
  obtain ⟨hτ', yp, hyp, hct, _⟩ := compTau_pos_im hk
  let tr : ℝ := Real.exp (-Real.pi * yp / 20); have htr_pos : 0 < tr := Real.exp_pos _
  have htr_lt : tr < 1 := Real.exp_lt_one_iff.mpr (by linarith [mul_pos Real.pi_pos hyp])
  have ht_real : t = (tr : ℂ) := by
    dsimp only [t, tr]; rw [hct, ofReal_exp]; congr 1
    have hI2 : I * I = -1 := I_mul_I; push_cast; linear_combination (↑Real.pi * ↑yp / 20) * hI2
  have ht_norm : ‖t‖ < 1 := by
    rw [ht_real, norm_real, Real.norm_of_nonneg htr_pos.le]; exact htr_lt
  have ht5_eq : t ^ 5 = exp (↑Real.pi * I * compTau k / 4) := by
    dsimp only [t]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have ht25_eq : (t ^ 5) ^ 5 = exp (↑Real.pi * I * (5 * compTau k) / 4) := by
    rw [← pow_mul]; dsimp only [t]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have ht25_flat : t ^ 25 = (t ^ 5) ^ 5 := by rw [← pow_mul]
  let b2 : ℂ := theta2Quarter (t ^ 5); let d2 : ℂ := theta2Quarter ((t ^ 5) ^ 5)
  have hb2_tau : b2 = theta2Tau (compTau k) := by dsimp only [b2, theta2Tau]; rw [ht5_eq]
  have hd2_tau : d2 = theta2Tau (5 * compTau k) := by dsimp only [d2, theta2Tau]; rw [ht25_eq]
  have hb2_ne : b2 ≠ 0 := by rw [hb2_tau]; exact t2T_ne0 hτ'
  have hd2_ne : d2 ≠ 0 := by
    rw [hd2_tau]
    exact t2T_ne0 (by
      rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, mul_im, ofReal_re, ofReal_im]
      linarith [hτ'])
  obtain ⟨hbd2, h5bd2, hA2_0, hinv2⟩ := l5_t2_bl hτ
  change theta2Tau (compTau k) ^ 2 ≠ theta2Tau (5 * compTau k) ^ 2 at hbd2
  change 5 * theta2Tau (5 * compTau k) ^ 2 ≠ theta2Tau (compTau k) ^ 2 at h5bd2
  change level5HauptmodulTheta2 (compTau k) ≠ 0 at hA2_0
  change 16 * (1 + modularLambda (ellipticTau k)) ^ 4 /
      (modularLambda (ellipticTau k) * (1 - modularLambda (ellipticTau k)) ^ 2) =
      -fiedlerInvariant (level5HauptmodulTheta2 (compTau k)) at hinv2
  rw [← hb2_tau, ← hd2_tau] at hbd2 h5bd2
  have hc4_inv : (c : ℂ) ^ 4 = -fiedlerInvariant (level5HauptmodulTheta2 (compTau k)) := by
    rw [← hinv2, ← spinInvariant4, hlam, ((hspin k hk).mp hq)]
  have hb2_real : ∃ br : ℝ, b2 = (br : ℂ) :=
    ⟨b2.re, (conj_eq_iff_re.mp (by
      dsimp only [b2]; rw [st_t2Q, map_pow, ht_real, conj_ofReal])).symm⟩
  have hd2_real : ∃ dr : ℝ, d2 = (dr : ℂ) :=
    ⟨d2.re, (conj_eq_iff_re.mp (by
      dsimp only [d2]; rw [st_t2Q, map_pow, map_pow, ht_real, conj_ofReal])).symm⟩
  have hrem2 : b2 ^ 4 - 4 * b2 ^ 2 * d2 ^ 2 + 5 * d2 ^ 4 ≠ 0 :=
    bq_ne0 hd2_ne hb2_real hd2_real
  have hlem2 : b2 ^ 4 + 20 * b2 ^ 2 * d2 ^ 2 - 25 * d2 ^ 4 ≠ 0 := by
    intro hl0; have hd2_sq : d2 ^ 2 ≠ 0 := pow_ne_zero 2 hd2_ne; let m2 : ℂ := b2 ^ 2 / d2 ^ 2
    have hm2_eq : m2 = theta2Tau (compTau k) ^ 2 / theta2Tau (5 * compTau k) ^ 2 := by
      rw [← hb2_tau, ← hd2_tau]
    have hm2_ne : m2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hb2_ne) hd2_sq
    have h5m2 : 5 - m2 ≠ 0 := fun h =>
      h5bd2 ((div_eq_iff hd2_sq).mp (sub_eq_zero.mp h).symm).symm
    have hA2_1 : level5HauptmodulTheta2 (compTau k) = 1 := by
      rw [level5HauptmodulTheta2, ← hm2_eq]; rw [div_eq_iff (mul_ne_zero hm2_ne h5m2)]
      dsimp only [m2]; field_simp [hd2_sq]; linear_combination hl0
    have : (c : ℂ) ^ 4 = 0 := by rw [hc4_inv, hA2_1, fiedlerInvariant]; norm_num
    exact pow_ne_zero 4 hcC this
  have hUV2 : rU2 t * rV2 t = b2 ^ 2 - d2 ^ 2 := by
    simpa only [b2, d2, ht25_flat] using rUV2 ht_norm
  have hU5V5_2 : d2 * (rU2 t ^ 5 + rV2 t ^ 5) =
      (b2 ^ 2 - d2 ^ 2) * (b2 ^ 4 - 4 * b2 ^ 2 * d2 ^ 2 + 11 * d2 ^ 4) := by
    simpa only [b2, d2, ht25_flat] using (t2Q_l5q ht_norm).2
  have hdis2 : ∀ n : Fin 5, theta2Quarter (zeta5 ^ (n : ℕ) * t) =
      d2 + rU2 t * zeta5 ^ (n : ℕ) + rV2 t * zeta5 ^ (4 * (n : ℕ)) := fun n => by
    simpa only [d2, ht25_flat] using t2Q_diss5 ht_norm n
  obtain ⟨_, _, hden2_ne, hres2⟩ :=
    diss_res hb2_ne hd2_ne hbd2 h5bd2 hrem2 hlem2 hUV2 hU5V5_2
  have hden2_eq : ∀ n : Fin 5, thetaParamDenom theta2Quarter t (t ^ 5) n =
      (d2 + rU2 t * zeta5 ^ (n : ℕ) + rV2 t * zeta5 ^ (4 * (n : ℕ))) ^ 2 -
        4 * b2 ^ 2 + 5 * d2 ^ 2 := fun n => by
    simp only [thetaParamDenom, hdis2 n, b2, d2]
  have hres2' : C (25 * (level5HauptmodulTheta2 (compTau k) - 1) ^ 2) *
      ∏ n : Fin 5, (X - C (thetaParam theta2Quarter t (t ^ 5) n)) =
      fiedlerResolvent (level5HauptmodulTheta2 (compTau k)) := by
    have hAeq : 25 * (b2 ^ 2 / d2 ^ 2 - 1) / ((b2 ^ 2 / d2 ^ 2) * (5 - b2 ^ 2 / d2 ^ 2)) =
        level5HauptmodulTheta2 (compTau k) := by
      simp only [level5HauptmodulTheta2, hb2_tau, hd2_tau]
    rw [← hAeq]; rw [← hres2]
    exact congrArg _ (Finset.prod_congr rfl fun n _ => by
      simp only [thetaParam, thetaParamDenom, hdis2 n, b2, d2])
  obtain ⟨hbf2_den, hfac2⟩ :=
    (fiedlerResolvent_bring_factorizations (level5HauptmodulTheta2 (compTau k)) (c : ℂ)
      (fun n => thetaParam theta2Quarter t (t ^ 5) n) hA2_0 hcC hres2').2 hc4_inv
  have hinj2 : 4 < |c| → Function.Injective (rootIIIQuarter c k) := fun hgt => by
    have hc4_gt : 256 < c ^ 4 := by
      have : 4 ^ 4 < |c| ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
      rw [show |c| ^ 4 = (|c| ^ 2) ^ 2 by ring, sq_abs] at this; linarith
    exact bm_nd (fun h => by
      have : c ^ 4 - 256 = 0 := ofReal_injective (by push_cast; exact h); linarith)
      (rootIIIQuarter c k) hfac2
  have ht_conj : starRingEnd ℂ t = t := by rw [ht_real, conj_ofReal]
  have ht5_conj : starRingEnd ℂ (t ^ 5) = t ^ 5 := by rw [map_pow, ht_conj]
  have hconj2 : ∀ n : Fin 5, starRingEnd ℂ (rootIIIQuarter c k n) = rootIIIQuarter c k (-n) :=
    fun n => by
      simp only [rootIIIQuarter, map_mul, conj_ofReal, st_bF]
      exact congrArg ((c : ℂ) * bringFactor ·)
        (st_tPar st_t2Q ht_conj ht5_conj n)
  have h0_im : (rootIIIQuarter c k 0).im = 0 :=
    conj_eq_iff_im.mp (by simpa only [show (-0 : Fin 5) = 0 from rfl] using hconj2 0)
  have h8shift : ∀ n : Fin 5,
      theta2Quarter (zeta5 ^ (n : ℕ) * t) = theta2Tau ((compTau k + 8 * (n : ℕ)) / 5) := fun n => by
    dsimp only [theta2Tau, t, zeta5]; congr 1
    rw [← exp_nat_mul, ← exp_add]; congr 1; ring
  have hmod_eq : ∀ n : Fin 5, rootIIIModular c k n = rootII c k n := fun n => by
    let σ : ℂ := ellipticTau k + 2 * (n : ℕ)
    have hσ : 0 < σ.im := by
      dsimp only [σ]
      rw [add_im, mul_im, show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num,
        natCast_im, mul_zero, zero_mul, add_zero, add_zero]
      exact hτ
    have hσ5 : 0 < (5 * σ).im := by
      rw [mul_im, show (5 : ℂ).re = 5 by norm_num, show (5 : ℂ).im = 0 by norm_num]
      linarith
    have hσd5 : 0 < (σ / 5).im := by
      rw [div_eq_mul_inv, show (5 : ℂ)⁻¹ = ((1 / 5 : ℝ) : ℂ) by push_cast; ring]
      simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]; positivity
    obtain ⟨_, hs2_1, _⟩ := theta_S hσ
    obtain ⟨_, hs2_5, _⟩ := theta_S hσ5
    obtain ⟨_, hs2_d5, _⟩ := theta_S hσd5
    have h5pos : ∀ z : ℂ, z ≠ 0 → (((5 : ℝ) : ℂ) * z) ^ ((1 : ℂ) / 2) =
          ((Real.sqrt 5 : ℝ) : ℂ) * z ^ ((1 : ℂ) / 2) := fun z hz => by
      have h5c : ((5 : ℝ) : ℂ) ≠ 0 := by norm_num
      have h5half : ((5 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = ((Real.sqrt 5 : ℝ) : ℂ) := by
        rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num : (0 : ℝ) ≤ 5)]; push_cast; rfl
      have h5l : ((Real.log 5 : ℝ) : ℂ) = Complex.log ((5 : ℝ) : ℂ) :=
        Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 5)
      rw [cpow_def_of_ne_zero (mul_ne_zero h5c hz),
        log_ofReal_mul (by norm_num : (0 : ℝ) < 5) hz, h5l, add_mul, exp_add,
        ← cpow_def_of_ne_zero h5c, ← cpow_def_of_ne_zero hz, h5half]
    have hσ_ne : -I * σ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
      (fun h => by rw [h, zero_im] at hσ; exact lt_irrefl 0 hσ)
    have h5s : (-I * (5 * σ)) ^ ((1 : ℂ) / 2) =
        ((Real.sqrt 5 : ℝ) : ℂ) * (-I * σ) ^ ((1 : ℂ) / 2) := by
      rw [show -I * (5 * σ) = ((5 : ℝ) : ℂ) * (-I * σ) by push_cast; ring]
      exact h5pos (-I * σ) hσ_ne
    have hd5s : (-I * (σ / 5)) ^ ((1 : ℂ) / 2) =
        ((1 / Real.sqrt 5 : ℝ) : ℂ) * (-I * σ) ^ ((1 : ℂ) / 2) := by
      have hs5c : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hm := h5pos (-I * (σ / 5)) (by
        rw [show -I * (σ / 5) = (-I * σ) / 5 by ring]; exact div_ne_zero hσ_ne (by norm_num))
      rw [show ((5 : ℝ) : ℂ) * (-I * (σ / 5)) = -I * σ by push_cast; ring] at hm
      rw [hm]; push_cast; field_simp [hs5c]
    have hq_σ : exp (↑Real.pi * I * σ) = nome k := by
      dsimp only [σ, nome]
      rw [show ↑Real.pi * I * (ellipticTau k + 2 * (n : ℕ)) =
        ↑Real.pi * I * ellipticTau k + ((n : ℕ) : ℂ) * (2 * ↑Real.pi * I) by ring,
        exp_add, exp_nat_mul, exp_two_pi_mul_I, one_pow, mul_one]
    have hq5_σ : exp (↑Real.pi * I * (5 * σ)) = nome k ^ 5 := by
      rw [← hq_σ, ← exp_nat_mul]; congr 1; push_cast; ring
    have hqd5_σ : exp (↑Real.pi * I * (σ / 5)) = zeta5 ^ (n : ℕ) * nomeFifth k := by
      dsimp only [σ, nomeFifth, zeta5]; rw [← exp_nat_mul, ← exp_add]; congr 1; ring
    let s : ℂ := (-I * σ) ^ ((1 : ℂ) / 2)
    have hs_ne : s ≠ 0 := fun h0 => by
      change _ = s * _ at hs2_1
      rw [h0, zero_mul] at hs2_1
      exact t2T_ne0 (by
        have hne : σ ≠ 0 := fun h => by rw [h, zero_im] at hσ; exact lt_irrefl 0 hσ
        simp only [neg_div, one_div, neg_im, inv_im, neg_neg]
        exact div_pos hσ (normSq_pos.mpr hne)) hs2_1
    have hs2_sq : s ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
    have ha_m : theta2Tau ((-1 / σ) / 5) = ((Real.sqrt 5 : ℝ) : ℂ) * s * theta4 (nome k ^ 5) := by
      rw [show (-1 / σ) / 5 = -1 / (5 * σ) by rw [div_div, mul_comm], hs2_5, h5s, hq5_σ]
    have hb_m : theta2Tau (-1 / σ) = s * theta4 (nome k) := by rw [hs2_1, hq_σ]
    have hd_m : theta2Tau (5 * (-1 / σ)) =
        ((1 / Real.sqrt 5 : ℝ) : ℂ) * s * theta4 (zeta5 ^ (n : ℕ) * nomeFifth k) := by
      have hσ_ne : σ ≠ 0 := fun h => by rw [h, zero_im] at hσ; exact lt_irrefl 0 hσ
      rw [show 5 * (-1 / σ) = -1 / (σ / 5) by field_simp [hσ_ne], hs2_d5, hd5s, hqd5_σ]
    have hs5_sq : (((Real.sqrt 5 : ℝ) : ℂ)) ^ 2 = 5 := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have hs5c : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    dsimp only [rootIIIModular, rootII, thetaParam, thetaParamDenom]
    change (c : ℂ) * bringFactor
        ((theta2Tau ((-1 / σ) / 5) * theta2Tau (5 * (-1 / σ)) - theta2Tau (-1 / σ) ^ 2) /
          (theta2Tau ((-1 / σ) / 5) ^ 2 - 4 * theta2Tau (-1 / σ) ^ 2 +
            5 * theta2Tau (5 * (-1 / σ)) ^ 2)) = _
    rw [ha_m, hb_m, hd_m]; congr 2
    have hnum : (((Real.sqrt 5 : ℝ) : ℂ) * s * theta4 (nome k ^ 5)) *
          (((1 / Real.sqrt 5 : ℝ) : ℂ) * s * theta4 (zeta5 ^ (n : ℕ) * nomeFifth k)) -
          (s * theta4 (nome k)) ^ 2 =
        s ^ 2 * (theta4 (zeta5 ^ (n : ℕ) * nomeFifth k) * theta4 (nome k ^ 5) -
          theta4 (nome k) ^ 2) := by
      push_cast; field_simp [hs5c]
    have hden : (((Real.sqrt 5 : ℝ) : ℂ) * s * theta4 (nome k ^ 5)) ^ 2 -
          4 * (s * theta4 (nome k)) ^ 2 +
          5 * (((1 / Real.sqrt 5 : ℝ) : ℂ) * s * theta4 (zeta5 ^ (n : ℕ) * nomeFifth k)) ^ 2 =
        s ^ 2 * (theta4 (zeta5 ^ (n : ℕ) * nomeFifth k) ^ 2 - 4 * theta4 (nome k) ^ 2 +
          5 * theta4 (nome k ^ 5) ^ 2) := by
      push_cast
      calc (((Real.sqrt 5 : ℝ) : ℂ) * s * theta4 (nome k ^ 5)) ^ 2 -
            4 * (s * theta4 (nome k)) ^ 2 +
            5 * (1 / ((Real.sqrt 5 : ℝ) : ℂ) * s * theta4 (zeta5 ^ (n : ℕ) * nomeFifth k)) ^ 2
          = ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 * s ^ 2 * theta4 (nome k ^ 5) ^ 2 -
            4 * s ^ 2 * theta4 (nome k) ^ 2 +
            (5 / ((Real.sqrt 5 : ℝ) : ℂ) ^ 2) * s ^ 2 *
              theta4 (zeta5 ^ (n : ℕ) * nomeFifth k) ^ 2 := by ring
        _ = s ^ 2 * (theta4 (zeta5 ^ (n : ℕ) * nomeFifth k) ^ 2 - 4 * theta4 (nome k) ^ 2 +
            5 * theta4 (nome k ^ 5) ^ 2) := by rw [hs5_sq]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hs2_sq]
  have hq0_mod : rootIIIQuarter c k 0 = rootII c k 0 := by
    rw [← hmod_eq 0]
    simp only [rootIIIQuarter, rootIIIModular, thetaParam, thetaParamDenom, Fin.val_zero,
      pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero]
    change (c : ℂ) * bringFactor
        ((theta2Quarter t * d2 - b2 ^ 2) / (theta2Quarter t ^ 2 - 4 * b2 ^ 2 + 5 * d2 ^ 2)) = _
    have ha0 : theta2Quarter t = theta2Tau (compTau k / 5) := by
      simpa only [Fin.val_zero, pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero] using
        h8shift 0
    rw [ha0, hb2_tau, hd2_tau]; rfl
  have htau0_eq : rootIIITauShift c k 0 = rootII c k 0 := by
    rw [← hq0_mod]
    simp only [rootIIITauShift, rootIIIQuarter, thetaParam, thetaParamDenom, Fin.val_zero,
      pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero]
    have ha0 : theta2Quarter t = theta2Tau (compTau k / 5) := by
      simpa only [Fin.val_zero, pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero] using
        h8shift 0
    change _ = (c : ℂ) * bringFactor
        ((theta2Quarter t * d2 - b2 ^ 2) / (theta2Quarter t ^ 2 - 4 * b2 ^ 2 + 5 * d2 ^ 2))
    rw [ha0, hb2_tau, hd2_tau]
  have hprinc0_eq : rootIIIPrincipal c k 0 = rootII c k 0 := by
    rw [← hq0_mod]
    simp only [rootIIIPrincipal, rootIIIQuarter, thetaParam, thetaParamDenom, Fin.val_zero,
      pow_zero, one_mul]
    have hqp15 : exp (↑Real.pi * I * compTau k / 5) = ((tr ^ 4 : ℝ) : ℂ) := by
      rw [ofReal_pow, ← ht_real]; dsimp only [t]; rw [← exp_nat_mul]; congr 1; push_cast; ring
    have hqp : exp (↑Real.pi * I * compTau k) = (((tr ^ 5) ^ 4 : ℝ) : ℂ) := by
      rw [ofReal_pow, ofReal_pow, ← ht_real, ← pow_mul]; dsimp only [t]
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    have hqp5 : exp (↑Real.pi * I * compTau k) ^ 5 = ((((tr ^ 5) ^ 5) ^ 4 : ℝ) : ℂ) := by
      rw [hqp, ← ofReal_pow]; congr 1; ring
    have ha0 : theta2 (exp (↑Real.pi * I * compTau k / 5)) = theta2Quarter t := by
      rw [hqp15, t2_t2Q htr_pos, ht_real]
    have hb0 : theta2 (exp (↑Real.pi * I * compTau k)) = theta2Quarter (t ^ 5) := by
      rw [hqp, t2_t2Q (by positivity), ofReal_pow, ht_real]
    have hd0 : theta2 (exp (↑Real.pi * I * compTau k) ^ 5) = theta2Quarter ((t ^ 5) ^ 5) := by
      rw [hqp5, t2_t2Q (by positivity), ofReal_pow, ofReal_pow, ht_real]
    change (c : ℂ) * bringFactor _ = (c : ℂ) * bringFactor
        ((theta2Quarter t * theta2Quarter ((t ^ 5) ^ 5) - theta2Quarter (t ^ 5) ^ 2) /
          (theta2Quarter t ^ 2 - 4 * theta2Quarter (t ^ 5) ^ 2 +
            5 * theta2Quarter ((t ^ 5) ^ 5) ^ 2))
    rw [hd0, ha0, hb0]
  have htau4_eq : rootIIITauShift c k 4 = rootIIIQuarter c k 1 := by
    have ha4 : theta2Tau ((compTau k + 2 * ((4 : Fin 5) : ℕ)) / 5) =
        theta2Quarter (zeta5 ^ ((1 : Fin 5) : ℕ) * t) := by
      rw [h8shift 1]; congr 1
      simp only [show ((4 : Fin 5) : ℕ) = 4 from rfl, Fin.val_one]; norm_num
    dsimp only [rootIIITauShift, rootIIIQuarter, thetaParam, thetaParamDenom]
    change _ = (c : ℂ) * bringFactor
        ((theta2Quarter (zeta5 ^ ((1 : Fin 5) : ℕ) * t) * d2 - b2 ^ 2) /
          (theta2Quarter (zeta5 ^ ((1 : Fin 5) : ℕ) * t) ^ 2 - 4 * b2 ^ 2 + 5 * d2 ^ 2))
    rw [ha4, hb2_tau, hd2_tau]
  have htau4_root : rootIIITauShift c k 4 ^ 5 - 5 * rootIIITauShift c k 4 + (c : ℂ) = 0 := by
    rw [htau4_eq]; have hev := congrArg (Polynomial.eval (rootIIIQuarter c k 1)) hfac2
    simp only [eval_prod, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
      eval_ofNat] at hev
    rw [← hev]; exact Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 5)) (sub_self _)
  exact ⟨fun n => by rw [hden2_eq n]; exact hden2_ne n, hbf2_den, hfac2, hinj2, h0_im,
    hconj2 1, hconj2 2, h8shift, hprinc0_eq, htau0_eq, hq0_mod, htau4_eq, htau4_root, hmod_eq⟩
private lemma t2Q_approx {w : ℂ} {tr : ℝ}
    (hw : ‖w‖ = 1) (ht0 : 0 < tr) (ht1 : tr < 1 / 2) :
    ‖theta2Quarter (w * (tr : ℂ)) - 2 * w * (tr : ℂ)‖ ≤ (1 / 100 : ℝ) * tr ∧
      (199 / 100 : ℝ) * tr ≤ ‖theta2Quarter (w * (tr : ℂ))‖ ∧
      ‖theta2Quarter (w * (tr : ℂ))‖ ≤ (201 / 100 : ℝ) * tr := by
  let z : ℂ := w * (tr : ℂ)
  have hz_norm : ‖z‖ = tr := by
    dsimp only [z]; rw [norm_mul, hw, one_mul, norm_real, Real.norm_of_nonneg ht0.le]
  have hz_lt : ‖z‖ < 1 := by rw [hz_norm]; linarith
  have hsum : Summable (fun m : ℕ => z ^ (4 * (m * (m + 1)))) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one ht0.le (by linarith)) fun m => ?_
    rw [norm_pow, hz_norm]; exact pow_le_pow_of_le_one ht0.le (by linarith) (by nlinarith)
  have hsplit : (∑' m : ℕ, z ^ (4 * (m * (m + 1)))) =
      1 + ∑' k : ℕ, z ^ (4 * ((k + 1) * (k + 2))) := by
    have h0 := hsum.tsum_eq_zero_add
    simp only [Nat.zero_mul, Nat.mul_zero, pow_zero] at h0; exact h0
  have hdiff : theta2Quarter z - 2 * z = 2 * z * ∑' k : ℕ, z ^ (4 * ((k + 1) * (k + 2))) := by
    rw [theta2Quarter, hsplit]; ring
  have ht8 : tr ^ 8 < 1 / 256 := by
    calc tr ^ 8 < (1 / 2 : ℝ) ^ 8 := pow_lt_pow_left₀ ht1 ht0.le (by omega)
      _ = 1 / 256 := by norm_num
  have hgeom : Summable (fun k : ℕ => (tr ^ 8) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_right (tr ^ 8)
  have htail : ‖∑' k : ℕ, z ^ (4 * ((k + 1) * (k + 2)))‖ ≤ 1 / 200 := by
    have hle : ∀ k : ℕ, ‖z ^ (4 * ((k + 1) * (k + 2)))‖ ≤ (tr ^ 8) ^ (k + 1) := fun k => by
      rw [norm_pow, hz_norm, ← pow_mul]
      exact pow_le_pow_of_le_one ht0.le (by linarith) (by nlinarith)
    have hsn : Summable (fun k : ℕ => ‖z ^ (4 * ((k + 1) * (k + 2)))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeom
    calc ‖∑' k : ℕ, z ^ (4 * ((k + 1) * (k + 2)))‖
        ≤ ∑' k : ℕ, ‖z ^ (4 * ((k + 1) * (k + 2)))‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' k : ℕ, (tr ^ 8) ^ (k + 1) := hsn.tsum_le_tsum hle hgeom
      _ = tr ^ 8 * (1 - tr ^ 8)⁻¹ := by
          have : (fun k : ℕ => (tr ^ 8) ^ (k + 1)) = fun k : ℕ => tr ^ 8 * (tr ^ 8) ^ k :=
            funext fun k => by ring
          rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
      _ ≤ 1 / 200 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
          linarith
  have herr : ‖theta2Quarter z - 2 * z‖ ≤ (1 / 100 : ℝ) * tr := by
    rw [hdiff, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hz_norm]
    nlinarith
  have h2z : ‖(2 : ℂ) * z‖ = 2 * tr := by rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hz_norm]
  have hlo : (199 / 100 : ℝ) * tr ≤ ‖theta2Quarter z‖ := by
    have htri := norm_add_le (theta2Quarter z) (-(theta2Quarter z - 2 * z))
    rw [show theta2Quarter z + -(theta2Quarter z - 2 * z) = (2 : ℂ) * z by ring,
      norm_neg, h2z] at htri
    linarith
  have hhi : ‖theta2Quarter z‖ ≤ (201 / 100 : ℝ) * tr := by
    have htri := norm_add_le (2 * z) (theta2Quarter z - 2 * z)
    simp only [add_sub_cancel, h2z] at htri; linarith
  simpa only [z, mul_assoc] using And.intro herr (And.intro hlo hhi)
private lemma qparam_du {w : ℂ} {tr : ℝ}
    (hw : ‖w‖ = 1) (ht0 : 0 < tr) (ht1 : tr < 1 / 2) :
    let a := theta2Quarter (w * (tr : ℂ)); let b := theta2Quarter (((tr ^ 5 : ℝ) : ℂ))
    let d := theta2Quarter (((tr ^ 25 : ℝ) : ℂ)); let den := a ^ 2 - 4 * b ^ 2 + 5 * d ^ 2
    let u := (a * d - b ^ 2) / den
    (7 / 2 : ℝ) * tr ^ 2 ≤ ‖den‖ ∧ den ≠ 0 ∧
      ‖u - (-w⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ))‖ ≤ (1 / 16 : ℝ) * tr ^ 8 := by
  obtain ⟨a, ha_d⟩ : ∃ x, x = theta2Quarter (w * (tr : ℂ)) := ⟨_, rfl⟩
  obtain ⟨b, hb_d⟩ : ∃ x, x = theta2Quarter (((tr ^ 5 : ℝ) : ℂ)) := ⟨_, rfl⟩
  obtain ⟨d, hd_d⟩ : ∃ x, x = theta2Quarter (((tr ^ 25 : ℝ) : ℂ)) := ⟨_, rfl⟩
  obtain ⟨den, hden_d⟩ : ∃ x, x = a ^ 2 - 4 * b ^ 2 + 5 * d ^ 2 := ⟨_, rfl⟩
  obtain ⟨u, hu_d⟩ : ∃ x, x = (a * d - b ^ 2) / den := ⟨_, rfl⟩
  dsimp only; rw [← ha_d, ← hb_d, ← hd_d, ← hden_d, ← hu_d]
  have hw_ne : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; norm_num at hw
  have ht8 : tr ^ 8 < 1 / 256 :=
    (pow_lt_pow_left₀ ht1 ht0.le (by omega)).trans_eq (by norm_num)
  have ht5_lt : tr ^ 5 < 1 / 2 :=
    (pow_lt_pow_left₀ ht1 ht0.le (by omega)).trans (by norm_num)
  have ht25_lt : tr ^ 25 < 1 / 2 :=
    (pow_lt_pow_left₀ ht1 ht0.le (by omega)).trans (by norm_num)
  obtain ⟨ha_e, _, ha_hi⟩ := t2Q_approx hw ht0 ht1; rw [← ha_d] at ha_e ha_hi
  obtain ⟨hb_e, _, hb_hi⟩ := t2Q_approx (w := 1) norm_one (pow_pos ht0 5) ht5_lt
  simp only [one_mul, mul_one, ← hb_d] at hb_e hb_hi
  obtain ⟨_, _, hd_hi⟩ := t2Q_approx (w := 1) norm_one (pow_pos ht0 25) ht25_lt
  simp only [one_mul, ← hd_d] at hd_hi
  have ha2_e : ‖a ^ 2 - 4 * w ^ 2 * ((tr ^ 2 : ℝ) : ℂ)‖ ≤ (1 / 20 : ℝ) * tr ^ 2 := by
    have hfac : a ^ 2 - 4 * w ^ 2 * ((tr ^ 2 : ℝ) : ℂ) =
        (a - 2 * w * (tr : ℂ)) * (a + 2 * w * (tr : ℂ)) := by push_cast; ring
    have hsum_bd : ‖a + 2 * w * (tr : ℂ)‖ ≤ (401 / 100 : ℝ) * tr := by
      calc ‖a + 2 * w * (tr : ℂ)‖ ≤ ‖a‖ + ‖2 * w * (tr : ℂ)‖ := norm_add_le _ _
        _ = ‖a‖ + 2 * tr := by
            rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hw, mul_one,
              norm_real, Real.norm_of_nonneg ht0.le]
        _ ≤ (401 / 100 : ℝ) * tr := by linarith only [ha_hi]
    rw [hfac, norm_mul]
    calc ‖a - 2 * w * (tr : ℂ)‖ * ‖a + 2 * w * (tr : ℂ)‖
        ≤ ((1 / 100 : ℝ) * tr) * ((401 / 100 : ℝ) * tr) :=
          mul_le_mul ha_e hsum_bd (norm_nonneg _) (by positivity)
      _ ≤ (1 / 20 : ℝ) * tr ^ 2 := by have h := sq_nonneg tr; linarith only [h]
  have hbd_e : ‖-4 * b ^ 2 + 5 * d ^ 2‖ ≤ (2 / 25 : ℝ) * tr ^ 2 := by
    have ht40 : tr ^ 40 ≤ 1 := pow_le_one₀ ht0.le (by linarith)
    calc ‖-4 * b ^ 2 + 5 * d ^ 2‖ ≤ ‖-4 * b ^ 2‖ + ‖5 * d ^ 2‖ := norm_add_le _ _
      _ = 4 * ‖b‖ ^ 2 + 5 * ‖d‖ ^ 2 := by
          simp only [norm_mul, norm_neg, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num,
            show ‖(5 : ℂ)‖ = 5 by norm_num]
      _ ≤ 4 * ((201 / 100 : ℝ) * tr ^ 5) ^ 2 + 5 * ((201 / 100 : ℝ) * tr ^ 25) ^ 2 := by gcongr
      _ ≤ 17 * tr ^ 10 + 1 * tr ^ 10 := by
          have h1 : 4 * ((201 / 100 : ℝ) * tr ^ 5) ^ 2 ≤ 17 * tr ^ 10 := by
            have h := pow_nonneg ht0.le 10; linarith only [h]
          have h2 : 5 * ((201 / 100 : ℝ) * tr ^ 25) ^ 2 ≤ 1 * tr ^ 10 := by
            have : tr ^ 50 = tr ^ 10 * (tr ^ 8) ^ 5 := by ring
            have ht85 := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (pow_nonneg ht0.le 8) ht8.le 5) (pow_nonneg ht0.le 10)
            rw [mul_pow, ← pow_mul, this]; linarith only [ht85, pow_nonneg ht0.le 10]
          linarith only [h1, h2]
      _ = 18 * tr ^ 8 * tr ^ 2 := by ring
      _ ≤ (2 / 25 : ℝ) * tr ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [ht8]) (sq_nonneg tr)
  have hden_e : ‖den - 4 * w ^ 2 * ((tr ^ 2 : ℝ) : ℂ)‖ ≤ (13 / 100 : ℝ) * tr ^ 2 := by
    have : den - 4 * w ^ 2 * ((tr ^ 2 : ℝ) : ℂ) =
        (a ^ 2 - 4 * w ^ 2 * ((tr ^ 2 : ℝ) : ℂ)) + (-4 * b ^ 2 + 5 * d ^ 2) := by
      rw [hden_d]; ring
    rw [this]
    linarith [norm_add_le (a ^ 2 - 4 * w ^ 2 * ((tr ^ 2 : ℝ) : ℂ)) (-4 * b ^ 2 + 5 * d ^ 2)]
  have h4w2 : ‖4 * w ^ 2 * ((tr ^ 2 : ℝ) : ℂ)‖ = 4 * tr ^ 2 := by
    rw [norm_mul, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow, hw, one_pow, mul_one,
      norm_real, Real.norm_of_nonneg (sq_nonneg tr)]
  have hden_lo : (7 / 2 : ℝ) * tr ^ 2 ≤ ‖den‖ := by
    have htri := norm_add_le den (-(den - 4 * w ^ 2 * ((tr ^ 2 : ℝ) : ℂ)))
    rw [show den + -(den - 4 * w ^ 2 * ((tr ^ 2 : ℝ) : ℂ)) =
      4 * w ^ 2 * ((tr ^ 2 : ℝ) : ℂ) by ring, norm_neg, h4w2] at htri
    linarith [sq_nonneg tr]
  have hden_ne : den ≠ 0 := fun h => by
    rw [h, norm_zero] at hden_lo; linarith [sq_pos_of_pos ht0]
  have hnum_e : ‖(a * d - b ^ 2) + 4 * ((tr ^ 10 : ℝ) : ℂ)‖ ≤ (3 / 50 : ℝ) * tr ^ 10 := by
    have hb2_e : ‖b ^ 2 - 4 * ((tr ^ 10 : ℝ) : ℂ)‖ ≤ (1 / 20 : ℝ) * tr ^ 10 := by
      have hfac : b ^ 2 - 4 * ((tr ^ 10 : ℝ) : ℂ) =
          (b - 2 * ((tr ^ 5 : ℝ) : ℂ)) * (b + 2 * ((tr ^ 5 : ℝ) : ℂ)) := by push_cast; ring
      have hsb : ‖b + 2 * ((tr ^ 5 : ℝ) : ℂ)‖ ≤ (401 / 100 : ℝ) * tr ^ 5 := by
        calc ‖b + 2 * ((tr ^ 5 : ℝ) : ℂ)‖ ≤ ‖b‖ + ‖2 * ((tr ^ 5 : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖b‖ + 2 * tr ^ 5 := by
              rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_real,
                Real.norm_of_nonneg (by positivity)]
          _ ≤ (401 / 100 : ℝ) * tr ^ 5 := by linarith
      rw [hfac, norm_mul]
      calc ‖b - 2 * ((tr ^ 5 : ℝ) : ℂ)‖ * ‖b + 2 * ((tr ^ 5 : ℝ) : ℂ)‖
          ≤ ((1 / 100 : ℝ) * tr ^ 5) * ((401 / 100 : ℝ) * tr ^ 5) :=
            mul_le_mul hb_e hsb (norm_nonneg _) (by positivity)
        _ ≤ (1 / 20 : ℝ) * tr ^ 10 := by have h := pow_nonneg ht0.le 10; linarith only [h]
    have had_e : ‖a * d‖ ≤ (1 / 100 : ℝ) * tr ^ 10 := by
      rw [norm_mul]
      have h82 := pow_le_pow_left₀ (pow_nonneg ht0.le 8) ht8.le 2
      calc ‖a‖ * ‖d‖ ≤ ((201 / 100 : ℝ) * tr) * ((201 / 100 : ℝ) * tr ^ 25) := mul_le_mul
              ha_hi hd_hi (norm_nonneg _) (mul_nonneg (by norm_num) ht0.le)
        _ = (201 / 100 : ℝ) ^ 2 * (tr ^ 8) ^ 2 * tr ^ 10 := by ring
        _ ≤ (1 / 100 : ℝ) * tr ^ 10 :=
            mul_le_mul_of_nonneg_right (by linarith only [h82]) (pow_nonneg ht0.le 10)
    have hsplit : (a * d - b ^ 2) + 4 * ((tr ^ 10 : ℝ) : ℂ) =
        a * d - (b ^ 2 - 4 * ((tr ^ 10 : ℝ) : ℂ)) := by ring
    rw [hsplit]; linarith [norm_sub_le (a * d) (b ^ 2 - 4 * ((tr ^ 10 : ℝ) : ℂ))]
  have hu_e : ‖u - (-w⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ))‖ ≤ (1 / 16 : ℝ) * tr ^ 8 := by
    have hrew : u - (-w⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ)) =
        (((a * d - b ^ 2) + 4 * ((tr ^ 10 : ℝ) : ℂ)) +
          w⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ) * (den - 4 * w ^ 2 * ((tr ^ 2 : ℝ) : ℂ))) / den := by
      rw [hu_d]; field_simp [hden_ne, hw_ne]; push_cast; ring
    rw [hrew, norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hden_lo)]
    have h2 : ‖w⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ) * (den - 4 * w ^ 2 * ((tr ^ 2 : ℝ) : ℂ))‖ ≤
        (13 / 100 : ℝ) * tr ^ 10 := by
      rw [norm_mul, norm_mul, norm_pow, norm_inv, hw, inv_one, one_pow, one_mul,
        norm_real, Real.norm_of_nonneg (by positivity)]
      calc tr ^ 8 * ‖den - 4 * w ^ 2 * ((tr ^ 2 : ℝ) : ℂ)‖
          ≤ tr ^ 8 * ((13 / 100 : ℝ) * tr ^ 2) :=
            mul_le_mul_of_nonneg_left hden_e (pow_nonneg ht0.le 8)
        _ = (13 / 100 : ℝ) * tr ^ 10 := by ring
    have htop : ‖((a * d - b ^ 2) + 4 * ((tr ^ 10 : ℝ) : ℂ)) +
        w⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ) * (den - 4 * w ^ 2 * ((tr ^ 2 : ℝ) : ℂ))‖ ≤
        (19 / 100 : ℝ) * tr ^ 10 := by
      linarith [norm_add_le ((a * d - b ^ 2) + 4 * ((tr ^ 10 : ℝ) : ℂ))
        (w⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ) * (den - 4 * w ^ 2 * ((tr ^ 2 : ℝ) : ℂ)))]
    have hbot : (1 / 16 : ℝ) * tr ^ 8 * ((7 / 2 : ℝ) * tr ^ 2) ≤ (1 / 16 : ℝ) * tr ^ 8 * ‖den‖ :=
      mul_le_mul_of_nonneg_left hden_lo (by positivity)
    have hp10 := pow_nonneg ht0.le 10; linarith only [htop, hbot, hp10]
  exact ⟨hden_lo, hden_ne, hu_e⟩
private lemma qparam_as {w : ℂ} {tr : ℝ}
    (hw : ‖w‖ = 1) (ht0 : 0 < tr) (ht1 : tr < 1 / 2) :
    let a := theta2Quarter (w * (tr : ℂ)); let b := theta2Quarter (((tr ^ 5 : ℝ) : ℂ))
    let d := theta2Quarter (((tr ^ 25 : ℝ) : ℂ)); let den := a ^ 2 - 4 * b ^ 2 + 5 * d ^ 2
    let u := (a * d - b ^ 2) / den
    (7 / 2 : ℝ) * tr ^ 2 ≤ ‖den‖ ∧ den ≠ 0 ∧ ‖u‖ ≤ 1 / 100 ∧ 10 * u ^ 2 - 6 * u + 1 ≠ 0 ∧
      ‖bringFactor u - (-w⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ))‖ ≤ (1 / 12 : ℝ) * tr ^ 8 := by
  obtain ⟨hden_lo, hden_ne, hu_e⟩ := qparam_du hw ht0 ht1
  dsimp only at hden_lo hden_ne hu_e ⊢
  generalize theta2Quarter (w * (tr : ℂ)) ^ 2 - 4 * theta2Quarter (((tr ^ 5 : ℝ) : ℂ)) ^ 2 +
    5 * theta2Quarter (((tr ^ 25 : ℝ) : ℂ)) ^ 2 = den at hden_lo hden_ne hu_e ⊢
  generalize (theta2Quarter (w * (tr : ℂ)) * theta2Quarter (((tr ^ 25 : ℝ) : ℂ)) -
    theta2Quarter (((tr ^ 5 : ℝ) : ℂ)) ^ 2) / den = u at hu_e ⊢
  have ht8 : tr ^ 8 < 1 / 256 := by
    calc tr ^ 8 < (1 / 2 : ℝ) ^ 8 := pow_lt_pow_left₀ ht1 ht0.le (by omega)
      _ = 1 / 256 := by norm_num
  have hu_t8 : ‖u‖ ≤ (17 / 16 : ℝ) * tr ^ 8 := by
    have htri := norm_add_le (-w⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ))
      (u - (-w⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ)))
    simp only [add_sub_cancel, norm_mul, norm_neg, norm_pow, norm_inv, hw, inv_one, one_pow,
      one_mul, norm_real, Real.norm_of_nonneg (pow_nonneg ht0.le 8)] at htri
    linarith
  have hu_100 : ‖u‖ ≤ 1 / 100 := by linarith
  have hD_lo : (9 / 10 : ℝ) ≤ ‖10 * u ^ 2 - 6 * u + 1‖ := by
    have h1 : ‖10 * u ^ 2 - 6 * u‖ ≤ 1 / 10 := by
      calc ‖10 * u ^ 2 - 6 * u‖ ≤ ‖10 * u ^ 2‖ + ‖6 * u‖ := norm_sub_le _ _
        _ = 10 * ‖u‖ ^ 2 + 6 * ‖u‖ := by
            simp only [norm_mul, norm_pow, show ‖(10 : ℂ)‖ = 10 by norm_num,
              show ‖(6 : ℂ)‖ = 6 by norm_num]
        _ ≤ 1 / 10 := by linarith [pow_le_pow_left₀ (norm_nonneg u) hu_100 2]
    have htri := norm_sub_le (10 * u ^ 2 - 6 * u + 1) (10 * u ^ 2 - 6 * u)
    rw [show 10 * u ^ 2 - 6 * u + 1 - (10 * u ^ 2 - 6 * u) = (1 : ℂ) by ring, norm_one] at htri
    linarith
  have hD_ne : 10 * u ^ 2 - 6 * u + 1 ≠ 0 := fun h => by rw [h, norm_zero] at hD_lo; linarith
  have hbf_u : ‖bringFactor u - u‖ ≤ 3 * ‖u‖ ^ 2 := by
    have hrew : bringFactor u - u = u ^ 2 * (-5 * u + 1) / (10 * u ^ 2 - 6 * u + 1) := by
      rw [bringFactor, div_sub' hD_ne]; congr 1; ring
    rw [hrew, norm_div, norm_mul, norm_pow, div_le_iff₀ (by linarith)]
    have h5u : ‖-5 * u + 1‖ ≤ 2 := by
      calc ‖-5 * u + 1‖ ≤ ‖-5 * u‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = 5 * ‖u‖ + 1 := by rw [norm_mul, norm_neg, show ‖(5 : ℂ)‖ = 5 by norm_num, norm_one]
        _ ≤ 2 := by linarith
    calc ‖u‖ ^ 2 * ‖-5 * u + 1‖ ≤ ‖u‖ ^ 2 * 2 := mul_le_mul_of_nonneg_left h5u (sq_nonneg _)
      _ ≤ 3 * ‖u‖ ^ 2 * (9 / 10) := by linarith [sq_nonneg ‖u‖]
      _ ≤ 3 * ‖u‖ ^ 2 * ‖10 * u ^ 2 - 6 * u + 1‖ :=
          mul_le_mul_of_nonneg_left hD_lo (mul_nonneg (by norm_num) (sq_nonneg _))
  have hbf_e : ‖bringFactor u - (-w⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ))‖ ≤ (1 / 12 : ℝ) * tr ^ 8 := by
    have hsplit : bringFactor u - (-w⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ)) =
        (bringFactor u - u) + (u - (-w⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ))) := by ring
    rw [hsplit]
    have h3u2 : 3 * ‖u‖ ^ 2 ≤ (1 / 48 : ℝ) * tr ^ 8 := by
      calc 3 * ‖u‖ ^ 2 ≤ 3 * ((17 / 16 : ℝ) * tr ^ 8) ^ 2 := by gcongr
        _ = 3 * (17 / 16 : ℝ) ^ 2 * tr ^ 8 * tr ^ 8 := by ring
        _ ≤ (1 / 48 : ℝ) * tr ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht0.le 8)
    linarith [norm_add_le (bringFactor u - u) (u - (-w⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ)))]
  exact ⟨hden_lo, hden_ne, hu_100, hD_ne, hbf_e⟩
private lemma bf_lip {u v : ℂ} (hu : ‖u‖ ≤ 1 / 100) (hv : ‖v‖ ≤ 1 / 100) :
    (bringFactor u = bringFactor v → u = v) ∧ ‖bringFactor u - bringFactor v‖ ≤ 2 * ‖u - v‖ := by
  have hD : ∀ z : ℂ, ‖z‖ ≤ 1 / 100 → (9 / 10 : ℝ) ≤ ‖10 * z ^ 2 - 6 * z + 1‖ ∧
      10 * z ^ 2 - 6 * z + 1 ≠ 0 := fun z hz => by
    have h1 : ‖10 * z ^ 2 - 6 * z‖ ≤ 1 / 10 := by
      calc ‖10 * z ^ 2 - 6 * z‖ ≤ ‖10 * z ^ 2‖ + ‖6 * z‖ := norm_sub_le _ _
        _ = 10 * ‖z‖ ^ 2 + 6 * ‖z‖ := by
            simp only [norm_mul, norm_pow, show ‖(10 : ℂ)‖ = 10 by norm_num,
              show ‖(6 : ℂ)‖ = 6 by norm_num]
        _ ≤ 1 / 10 := by linarith [pow_le_pow_left₀ (norm_nonneg z) hz 2]
    have htri := norm_sub_le (10 * z ^ 2 - 6 * z + 1) (10 * z ^ 2 - 6 * z)
    rw [show 10 * z ^ 2 - 6 * z + 1 - (10 * z ^ 2 - 6 * z) = (1 : ℂ) by ring, norm_one] at htri
    exact ⟨by linarith, fun h0 => by rw [h0, norm_zero] at htri; linarith⟩
  obtain ⟨Q, hQ⟩ : ∃ x : ℂ, x = 1 + (50 * u ^ 2 * v ^ 2 - 30 * u * v * (u + v) +
    5 * (u ^ 2 + u * v + v ^ 2) + 20 * u * v - 5 * (u + v)) := ⟨_, rfl⟩
  have hdiff : bringFactor u - bringFactor v =
      (u - v) * Q / ((10 * u ^ 2 - 6 * u + 1) * (10 * v ^ 2 - 6 * v + 1)) := by
    have h1 := (hD u hu).2; have h2 := (hD v hv).2
    rw [bringFactor, bringFactor, div_sub_div _ _ h1 h2]; congr 1; rw [hQ]; ring
  have hQm1 : ‖Q - 1‖ ≤ 1 / 5 := by
    have hnu : 0 ≤ ‖u‖ := norm_nonneg u; have hnv : 0 ≤ ‖v‖ := norm_nonneg v
    have h1 : ‖50 * u ^ 2 * v ^ 2‖ ≤ 1 / 100 := by
      simp only [norm_mul, norm_pow, show ‖(50 : ℂ)‖ = 50 by norm_num]
      have hu2 : ‖u‖ ^ 2 ≤ 1 / 10000 := (pow_le_pow_left₀ hnu hu 2).trans_eq (by norm_num)
      have hv2 : ‖v‖ ^ 2 ≤ 1 / 10000 := (pow_le_pow_left₀ hnv hv 2).trans_eq (by norm_num)
      linarith [mul_le_mul hu2 hv2 (sq_nonneg _) (by norm_num)]
    have h2 : ‖30 * u * v * (u + v)‖ ≤ 1 / 100 := by
      rw [norm_mul, norm_mul, norm_mul, show ‖(30 : ℂ)‖ = 30 by norm_num]
      have hsum : ‖u + v‖ ≤ 1 / 50 := by linarith [norm_add_le u v]
      have huv : ‖u‖ * ‖v‖ ≤ 1 / 10000 := (mul_le_mul hu hv hnv (by norm_num)).trans (by norm_num)
      have : (‖u‖ * ‖v‖) * ‖u + v‖ ≤ (1 / 10000) * (1 / 50) :=
        mul_le_mul huv hsum (norm_nonneg _) (by norm_num)
      linarith
    have h3 : ‖5 * (u ^ 2 + u * v + v ^ 2)‖ ≤ 1 / 100 := by
      rw [norm_mul, show ‖(5 : ℂ)‖ = 5 by norm_num]
      have : ‖u ^ 2 + u * v + v ^ 2‖ ≤ ‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2 := by
        calc ‖u ^ 2 + u * v + v ^ 2‖ ≤ ‖u ^ 2 + u * v‖ + ‖v ^ 2‖ := norm_add_le _ _
          _ ≤ ‖u ^ 2‖ + ‖u * v‖ + ‖v ^ 2‖ := by gcongr; exact norm_add_le _ _
          _ = ‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2 := by simp only [norm_pow, norm_mul]
      linarith [pow_le_pow_left₀ hnu hu 2, pow_le_pow_left₀ hnv hv 2,
        mul_le_mul hu hv hnv (by norm_num)]
    have h4 : ‖20 * u * v‖ ≤ 1 / 100 := by
      rw [norm_mul, norm_mul, show ‖(20 : ℂ)‖ = 20 by norm_num]
      linarith [mul_le_mul hu hv hnv (by norm_num)]
    have h5 : ‖5 * (u + v)‖ ≤ 1 / 10 := by
      rw [norm_mul, show ‖(5 : ℂ)‖ = 5 by norm_num]; linarith [norm_add_le u v]
    rw [hQ, add_sub_cancel_left]
    have ht1 := norm_sub_le (50 * u ^ 2 * v ^ 2 - 30 * u * v * (u + v) +
      5 * (u ^ 2 + u * v + v ^ 2) + 20 * u * v) (5 * (u + v))
    have ht2 := norm_add_le (50 * u ^ 2 * v ^ 2 - 30 * u * v * (u + v) +
      5 * (u ^ 2 + u * v + v ^ 2)) (20 * u * v)
    have ht3 := norm_add_le (50 * u ^ 2 * v ^ 2 - 30 * u * v * (u + v))
      (5 * (u ^ 2 + u * v + v ^ 2))
    have ht4 := norm_sub_le (50 * u ^ 2 * v ^ 2) (30 * u * v * (u + v)); linarith
  have hQ_ne : Q ≠ 0 := fun h0 => by
    rw [h0, zero_sub, norm_neg, norm_one] at hQm1; linarith
  have hQ_hi : ‖Q‖ ≤ 6 / 5 := by
    have := norm_add_le (1 : ℂ) (Q - 1); simp only [add_sub_cancel, norm_one] at this; linarith
  refine ⟨fun heq => ?_, ?_⟩
  · have h0 : bringFactor u - bringFactor v = 0 := sub_eq_zero.mpr heq
    rw [hdiff, div_eq_zero_iff] at h0
    have hmul0 := h0.resolve_right (mul_ne_zero (hD u hu).2 (hD v hv).2)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hQ_ne)
  · rw [hdiff, norm_div, norm_mul, norm_mul]
    have hden_prod : (81 / 100 : ℝ) ≤
        ‖10 * u ^ 2 - 6 * u + 1‖ * ‖10 * v ^ 2 - 6 * v + 1‖ := by
      calc (81 / 100 : ℝ) = (9 / 10) * (9 / 10) := by norm_num
        _ ≤ ‖10 * u ^ 2 - 6 * u + 1‖ * ‖10 * v ^ 2 - 6 * v + 1‖ :=
            mul_le_mul (hD u hu).1 (hD v hv).1 (by norm_num) (norm_nonneg _)
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden_prod)]
    calc ‖u - v‖ * ‖Q‖ ≤ ‖u - v‖ * (6 / 5) :=
          mul_le_mul_of_nonneg_left hQ_hi (norm_nonneg _)
      _ ≤ 2 * ‖u - v‖ * (81 / 100) := by linarith [norm_nonneg (u - v)]
      _ ≤ 2 * ‖u - v‖ * (‖10 * u ^ 2 - 6 * u + 1‖ * ‖10 * v ^ 2 - 6 * v + 1‖) :=
          mul_le_mul_of_nonneg_left hden_prod (by positivity)
private lemma obst_sign {c tr : ℝ} (hc : 2000 ≤ c) (htr_pos : 0 < tr)
    (htr_half : tr < 1 / 2) {w : ℂ} (hw : ‖w‖ = 1) (hw10 : w ^ 10 = -1) :
    let a := theta2Quarter (w * (tr : ℂ)); let b := theta2Quarter (((tr ^ 5 : ℝ) : ℂ))
    let d := theta2Quarter (((tr ^ 25 : ℝ) : ℂ))
    let x := (c : ℂ) * bringFactor ((a * d - b ^ 2) / (a ^ 2 - 4 * b ^ 2 + 5 * d ^ 2))
    x ^ 5 - 5 * x + (c : ℂ) ≠ 0 := by
  obtain ⟨_, _, _, _, hbf_e⟩ := qparam_as hw htr_pos htr_half
  dsimp only at hbf_e ⊢
  generalize bringFactor ((theta2Quarter (w * (tr : ℂ)) * theta2Quarter (((tr ^ 25 : ℝ) : ℂ)) -
    theta2Quarter (((tr ^ 5 : ℝ) : ℂ)) ^ 2) /
    (theta2Quarter (w * (tr : ℂ)) ^ 2 - 4 * theta2Quarter (((tr ^ 5 : ℝ) : ℂ)) ^ 2 +
      5 * theta2Quarter (((tr ^ 25 : ℝ) : ℂ)) ^ 2)) = bf at hbf_e ⊢
  obtain ⟨x, hx_d⟩ : ∃ z : ℂ, z = (c : ℂ) * bf := ⟨_, rfl⟩; rw [← hx_d]
  obtain ⟨v, hv_d⟩ : ∃ z : ℂ, z = bf / ((tr ^ 8 : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨w0, hw0_d⟩ : ∃ z : ℂ, z = -w⁻¹ ^ 2 := ⟨_, rfl⟩; rw [← hw0_d] at hbf_e
  have hv_e : ‖v - w0‖ ≤ 1 / 12 := by
    have ht8_pos : 0 < tr ^ 8 := pow_pos htr_pos 8
    have : v - w0 = (bf - w0 * ((tr ^ 8 : ℝ) : ℂ)) / ((tr ^ 8 : ℝ) : ℂ) := by
      rw [hv_d, sub_div, mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr ht8_pos.ne')]
    rw [this, norm_div, norm_real, Real.norm_of_nonneg ht8_pos.le, div_le_iff₀ ht8_pos]
    exact hbf_e
  have hw0_norm : ‖w0‖ = 1 := by
    rw [hw0_d, norm_neg, norm_pow, norm_inv, hw, inv_one, one_pow]
  have hv_norm : ‖v‖ ≤ 13 / 12 := by
    have := norm_add_le w0 (v - w0); rw [add_sub_cancel, hw0_norm] at this; linarith
  have hw0_5 : w0 ^ 5 = 1 := by
    rw [hw0_d]
    have : (-w⁻¹ ^ 2) ^ 5 = -(w ^ 10)⁻¹ := by
      rw [show (-w⁻¹ ^ 2) ^ 5 = -(w⁻¹ ^ 10) by ring, inv_pow]
    rw [this, hw10, inv_neg, inv_one, neg_neg]
  have hv5_e : ‖v ^ 5 - 1‖ ≤ 3 / 5 := by
    rw [← hw0_5, show v ^ 5 - w0 ^ 5 =
      (v - w0) * (v ^ 4 + v ^ 3 * w0 + v ^ 2 * w0 ^ 2 + v * w0 ^ 3 + w0 ^ 4) by ring, norm_mul]
    have hsum5 : ‖v ^ 4 + v ^ 3 * w0 + v ^ 2 * w0 ^ 2 + v * w0 ^ 3 + w0 ^ 4‖ ≤
        5 * (13 / 12 : ℝ) ^ 4 := by
      have hp : ∀ j : ℕ, j ≤ 4 → ‖v ^ j * w0 ^ (4 - j)‖ ≤ (13 / 12 : ℝ) ^ 4 := fun j hj => by
        rw [norm_mul, norm_pow, norm_pow, hw0_norm, one_pow, mul_one]
        calc ‖v‖ ^ j ≤ (13 / 12 : ℝ) ^ j := pow_le_pow_left₀ (norm_nonneg v) hv_norm j
          _ ≤ (13 / 12 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hj
      have h0 := hp 0 (by omega); simp only [pow_zero, one_mul] at h0
      have h1 := hp 1 (by omega); norm_num only [pow_one] at h1
      have h2 := hp 2 (by omega); norm_num only at h2
      have h3 := hp 3 (by omega); norm_num only [pow_one] at h3
      have h4 := hp 4 (by omega); simp only [Nat.sub_self, pow_zero, mul_one] at h4
      have t1 := norm_add_le (v ^ 4 + v ^ 3 * w0 + v ^ 2 * w0 ^ 2 + v * w0 ^ 3) (w0 ^ 4)
      have t2 := norm_add_le (v ^ 4 + v ^ 3 * w0 + v ^ 2 * w0 ^ 2) (v * w0 ^ 3)
      have t3 := norm_add_le (v ^ 4 + v ^ 3 * w0) (v ^ 2 * w0 ^ 2)
      have t4 := norm_add_le (v ^ 4) (v ^ 3 * w0); linarith
    calc ‖v - w0‖ * ‖v ^ 4 + v ^ 3 * w0 + v ^ 2 * w0 ^ 2 + v * w0 ^ 3 + w0 ^ 4‖
        ≤ (1 / 12 : ℝ) * (5 * (13 / 12 : ℝ) ^ 4) :=
          mul_le_mul hv_e hsum5 (norm_nonneg _) (by norm_num)
      _ ≤ 3 / 5 := by norm_num
  have hv5_re : (2 / 5 : ℝ) ≤ (v ^ 5).re := by
    have := Complex.abs_re_le_norm (v ^ 5 - 1)
    rw [abs_le] at this; simp only [sub_re, one_re] at this; linarith
  have hbf_eq : bf = v * ((tr ^ 8 : ℝ) : ℂ) := by
    rw [hv_d, div_mul_cancel₀ _ (ofReal_ne_zero.mpr (pow_ne_zero 8 htr_pos.ne'))]
  have hquot : (x ^ 5 - 5 * x + (c : ℂ)) / (c : ℂ) =
      (((c * tr ^ 10) ^ 4 : ℝ) : ℂ) * v ^ 5 - 5 * bf + 1 := by
    have hcC : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    rw [hx_d]
    rw [show (((c : ℂ) * bf) ^ 5 - 5 * ((c : ℂ) * bf) + (c : ℂ)) / (c : ℂ) =
      (c : ℂ) ^ 4 * bf ^ 5 - 5 * bf + 1 by field_simp [hcC], hbf_eq]
    push_cast; ring
  have h5bf : ‖(5 : ℂ) * bf‖ ≤ 1 / 10 := by
    rw [hbf_eq, norm_mul, norm_mul, show ‖(5 : ℂ)‖ = 5 by norm_num, norm_real,
      Real.norm_of_nonneg (by positivity)]
    have ht8 : tr ^ 8 < 1 / 256 := by
      calc tr ^ 8 < (1 / 2 : ℝ) ^ 8 := pow_lt_pow_left₀ htr_half htr_pos.le (by omega)
        _ = 1 / 256 := by norm_num
    linarith [mul_le_mul hv_norm ht8.le (by positivity) (by norm_num)]
  intro h0
  have hq0 : ((x ^ 5 - 5 * x + (c : ℂ)) / (c : ℂ)).re = 0 := by
    rw [h0, zero_div, zero_re]
  rw [hquot] at hq0
  simp only [add_re, sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hq0
  rw [show (5 : ℂ).re = 5 by norm_num, show (5 : ℂ).im = 0 by norm_num] at hq0
  have h5re : 5 * bf.re ≤ 1 / 10 := by
    have := (abs_le.mp (Complex.abs_re_le_norm ((5 : ℂ) * bf))).2
    rw [show ((5 : ℂ) * bf).re = 5 * bf.re by rw [mul_re]; norm_num] at this; linarith
  have hs4_pos : 0 < (c * tr ^ 10) ^ 4 := by positivity
  linarith [mul_pos hs4_pos (show (0 : ℝ) < (v ^ 5).re by linarith)]
private lemma zeta5_sep (r : Fin 5) (hr : r ≠ 0) :
    (1 : ℝ) ≤ ‖zeta5 ^ (r : ℕ) - 1‖ := by
  by_contra hlt; push Not at hlt
  have hsq : ‖zeta5 ^ (r : ℕ) - 1‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hlt (by omega)
  have hnorm1 : (zeta5 ^ (r : ℕ)).re ^ 2 + (zeta5 ^ (r : ℕ)).im ^ 2 = 1 := by
    have h1 : normSq (zeta5 ^ (r : ℕ)) = 1 := by
      rw [normSq_eq_norm_sq, norm_pow, norm_z5, one_pow, one_pow]
    rw [normSq_apply] at h1; linarith
  have hdiff_sq : ‖zeta5 ^ (r : ℕ) - 1‖ ^ 2 =
      ((zeta5 ^ (r : ℕ)).re - 1) ^ 2 + (zeta5 ^ (r : ℕ)).im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, sub_zero]; ring
  have hre_gt : (1 / 2 : ℝ) < (zeta5 ^ (r : ℕ)).re := by linarith
  have hre_eq : (zeta5 ^ (r : ℕ)).re = Real.cos (2 * Real.pi * (r : ℕ) / 5) := by
    dsimp only [zeta5]
    rw [← exp_nat_mul, show ((r : ℕ) : ℂ) * (2 * ↑Real.pi * I / 5) =
        ((2 * Real.pi * (r : ℕ) / 5 : ℝ) : ℂ) * I by push_cast; ring,
      exp_ofReal_mul_I_re]
  rw [hre_eq] at hre_gt
  have hcos_lt : ∀ j : ℕ, j = 1 ∨ j = 2 →
      Real.cos (2 * Real.pi * j / 5) < 1 / 2 := fun j hj => by
    rw [← Real.cos_pi_div_three]
    rcases hj with rfl | rfl
    · exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by push_cast; linarith [Real.pi_pos])
    · exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by push_cast; linarith [Real.pi_pos])
  fin_cases r <;> dsimp only at *
  · exact hr rfl
  · linarith [hcos_lt 1 (Or.inl rfl)]
  · linarith [hcos_lt 2 (Or.inr rfl)]
  · have h32 : Real.cos (2 * Real.pi * (3 : ℕ) / 5) = Real.cos (2 * Real.pi * (2 : ℕ) / 5) := by
      rw [show 2 * Real.pi * (3 : ℕ) / 5 = 2 * Real.pi - 2 * Real.pi * (2 : ℕ) / 5 by
        push_cast; ring, Real.cos_two_pi_sub]
    linarith [hcos_lt 2 (Or.inr rfl)]
  · have h41 : Real.cos (2 * Real.pi * (4 : ℕ) / 5) = Real.cos (2 * Real.pi * (1 : ℕ) / 5) := by
      rw [show 2 * Real.pi * (4 : ℕ) / 5 = 2 * Real.pi - 2 * Real.pi * (1 : ℕ) / 5 by
        push_cast; ring, Real.cos_two_pi_sub]
    linarith [hcos_lt 1 (Or.inl rfl)]
private lemma obst_odd {c k tr : ℝ} (hc : 2000 ≤ c) (hc_abs : 4 ≤ |c|)
    (hk : k ∈ Set.Ioo (0 : ℝ) 1) (hk_q : bringQuartic c k) (htr_pos : 0 < tr)
    (htr_half : tr < 1 / 2) (hct10 : (9 / 10 : ℝ) ≤ c * tr ^ 10 ∧ c * tr ^ 10 ≤ 11 / 10)
    (ht_eq : exp (↑Real.pi * I * compTau k / 20) = (tr : ℂ)) (m0 : Fin 5) :
    let candX : ℂ → ℂ := fun w =>
      let a := theta2Quarter (w * (tr : ℂ)); let b := theta2Quarter (((tr ^ 5 : ℝ) : ℂ))
      let d := theta2Quarter (((tr ^ 25 : ℝ) : ℂ))
      (c : ℂ) * bringFactor ((a * d - b ^ 2) / (a ^ 2 - 4 * b ^ 2 + 5 * d ^ 2))
    candX (-zeta5 ^ (m0 : ℕ)) ^ 5 - 5 * candX (-zeta5 ^ (m0 : ℕ)) + (c : ℂ) ≠ 0 := by
  let t : ℂ := exp (↑Real.pi * I * compTau k / 20)
  intro candX
  let w0 : ℂ := zeta5 ^ (m0 : ℕ)
  have hw0 : ‖w0‖ = 1 := by dsimp only [w0]; rw [norm_pow, norm_z5, one_pow]
  have hnw0 : ‖-w0‖ = 1 := by rw [norm_neg, hw0]
  have hodd : ∀ z : ℂ, theta2Quarter (-z) = -theta2Quarter z := fun z => by
    simp only [theta2Quarter]
    have hser : (∑' m : ℕ, (-z) ^ (4 * (m * (m + 1)))) = ∑' m : ℕ, z ^ (4 * (m * (m + 1))) :=
      tsum_congr fun m => Even.neg_pow ⟨2 * (m * (m + 1)), by ring⟩ z
    rw [hser]; ring
  obtain ⟨a0, ha0_d⟩ : ∃ z, z = theta2Quarter (w0 * (tr : ℂ)) := ⟨_, rfl⟩
  obtain ⟨b, hb_d⟩ : ∃ z, z = theta2Quarter (((tr ^ 5 : ℝ) : ℂ)) := ⟨_, rfl⟩
  obtain ⟨d, hd_d⟩ : ∃ z, z = theta2Quarter (((tr ^ 25 : ℝ) : ℂ)) := ⟨_, rfl⟩
  obtain ⟨den0, hden0_d⟩ : ∃ z, z = a0 ^ 2 - 4 * b ^ 2 + 5 * d ^ 2 := ⟨_, rfl⟩
  obtain ⟨u0, hu0_d⟩ : ∃ z, z = (a0 * d - b ^ 2) / den0 := ⟨_, rfl⟩
  obtain ⟨un, hun_d⟩ : ∃ z, z = (-a0 * d - b ^ 2) / den0 := ⟨_, rfl⟩
  have ha_neg : theta2Quarter (-w0 * (tr : ℂ)) = -a0 := by rw [neg_mul, hodd, ha0_d]
  obtain ⟨hden0_lo, hden0_ne, hu0_100, _, hbf_0⟩ := qparam_as hw0 htr_pos htr_half
  rw [← ha0_d, ← hb_d, ← hd_d, ← hden0_d] at hden0_lo hden0_ne hu0_100 hbf_0
  rw [← hu0_d] at hu0_100 hbf_0
  obtain ⟨_, _, hun_100, _, _⟩ := qparam_as hnw0 htr_pos htr_half
  rw [← hb_d, ← hd_d] at hun_100
  have hun_eq : (theta2Quarter (-w0 * (tr : ℂ)) * d - b ^ 2) /
      (theta2Quarter (-w0 * (tr : ℂ)) ^ 2 - 4 * b ^ 2 + 5 * d ^ 2) = un := by
    rw [ha_neg, neg_sq, ← hden0_d, ← hun_d]
  have ha0_ne : a0 ≠ 0 := ha0_d ▸ t2Q_ne0
    (mul_ne_zero (pow_ne_zero _ z5_ne0) (ofReal_ne_zero.mpr htr_pos.ne'))
    (by rw [norm_mul, hw0, one_mul, norm_real, Real.norm_of_nonneg htr_pos.le]; linarith)
  have hd_ne : d ≠ 0 := hd_d ▸ t2Q_ne0
    (ofReal_ne_zero.mpr (by positivity))
    (by
      rw [norm_real, Real.norm_of_nonneg (by positivity)]
      exact pow_lt_one₀ htr_pos.le (by linarith) (by omega))
  have hu_diff : un - u0 = -2 * a0 * d / den0 := by
    rw [hun_d, hu0_d]; field_simp [hden0_ne]; ring
  have hu_ne : un ≠ u0 := fun h => by
    have h0 : un - u0 = 0 := sub_eq_zero.mpr h; rw [hu_diff, div_eq_zero_iff] at h0
    have := h0.resolve_right hden0_ne
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha0_ne) hd_ne this
  rw [hun_eq] at hun_100
  obtain ⟨hbf_inj, hbf_lip⟩ := bf_lip hun_100 hu0_100
  have hx_eq_n : candX (-w0) = (c : ℂ) * bringFactor un := by
    dsimp only [candX]; rw [← hb_d, ← hd_d, hun_eq]
  have hx_eq_0 : rootIIIQuarter c k m0 = (c : ℂ) * bringFactor u0 := by
    simp only [rootIIIQuarter, thetaParam, thetaParamDenom]
    change (c : ℂ) * bringFactor ((theta2Quarter (w0 * t) *
      theta2Quarter ((t ^ 5) ^ 5) - theta2Quarter (t ^ 5) ^ 2) /
      (theta2Quarter (w0 * t) ^ 2 - 4 * theta2Quarter (t ^ 5) ^ 2 +
        5 * theta2Quarter ((t ^ 5) ^ 5) ^ 2)) = _
    have ht5r : t ^ 5 = ((tr ^ 5 : ℝ) : ℂ) := by dsimp only [t]; rw [ht_eq, ofReal_pow]
    have ht25r : (t ^ 5) ^ 5 = ((tr ^ 25 : ℝ) : ℂ) := by
      rw [← pow_mul]; dsimp only [t]; rw [ht_eq, ofReal_pow]
    rw [ht25r, ht5r]; dsimp only [t]; rw [ht_eq, ← ha0_d, ← hb_d, ← hd_d, ← hden0_d, ← hu0_d]
  have hx_ne_m0 : candX (-w0) ≠ rootIIIQuarter c k m0 := fun h => by
    rw [hx_eq_n, hx_eq_0] at h
    exact hu_ne (hbf_inj (mul_left_cancel₀ (ofReal_ne_zero.mpr (by linarith)) h))
  have hx_close : ‖candX (-w0) - rootIIIQuarter c k m0‖ < 1 := by
    have ha0_hi := (t2Q_approx hw0 htr_pos htr_half).2.2; rw [← ha0_d] at ha0_hi
    have ht25_lt : tr ^ 25 < 1 / 2 := by
      calc tr ^ 25 < (1 / 2 : ℝ) ^ 25 := pow_lt_pow_left₀ htr_half htr_pos.le (by omega)
        _ < 1 / 2 := by norm_num
    have hd_hi := (t2Q_approx (w := 1) norm_one
      (pow_pos htr_pos 25) ht25_lt).2.2
    simp only [one_mul, ← hd_d] at hd_hi
    have hud : ‖un - u0‖ ≤ 3 * tr ^ 24 := by
      rw [hu_diff, norm_div, norm_mul, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num,
        div_le_iff₀ (lt_of_lt_of_le (by positivity) hden0_lo)]
      have h1 : 2 * ‖a0‖ * ‖d‖ ≤ 2 * ((201 / 100 : ℝ) * tr) * ((201 / 100 : ℝ) * tr ^ 25) := by
        gcongr
      have h2 : 3 * tr ^ 24 * ((7 / 2 : ℝ) * tr ^ 2) ≤ 3 * tr ^ 24 * ‖den0‖ :=
        mul_le_mul_of_nonneg_left hden0_lo (by positivity)
      linarith [pow_nonneg htr_pos.le 26]
    rw [hx_eq_n, hx_eq_0, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
    have ht14 : tr ^ 14 < 1 / 1000 := by
      calc tr ^ 14 < (1 / 2 : ℝ) ^ 14 := pow_lt_pow_left₀ htr_half htr_pos.le (by omega)
        _ < 1 / 1000 := by norm_num
    calc c * ‖bringFactor un - bringFactor u0‖ ≤ c * (2 * ‖un - u0‖) :=
          mul_le_mul_of_nonneg_left hbf_lip (by linarith)
      _ ≤ c * (2 * (3 * tr ^ 24)) := by gcongr
      _ = 6 * (c * tr ^ 10) * tr ^ 14 := by ring
      _ ≤ 6 * (11 / 10) * (1 / 1000) := by
          linarith [mul_le_mul hct10.2 ht14.le (by positivity) (by norm_num)]
      _ < 1 := by norm_num
  have hx_far : ∀ m : Fin 5, m ≠ m0 → 1 < ‖rootIIIQuarter c k m - rootIIIQuarter c k m0‖ := by
    intro m hm; let wm : ℂ := zeta5 ^ (m : ℕ)
    have hwm : ‖wm‖ = 1 := by dsimp only [wm]; rw [norm_pow, norm_z5, one_pow]
    obtain ⟨_, _, _, _, hbf_m⟩ := qparam_as hwm htr_pos htr_half
    have hsep : (1 : ℝ) ≤ ‖(-wm⁻¹ ^ 2) - (-w0⁻¹ ^ 2)‖ := by
      let r : Fin 5 := 3 * (m - m0)
      have hr_ne : r ≠ 0 := by
        dsimp only [r]; fin_cases m <;> fin_cases m0 <;> intro h <;>
          first | exact hm rfl | exact absurd (congrArg Fin.val h) (by omega)
      have hratio : (-wm⁻¹ ^ 2) - (-w0⁻¹ ^ 2) = (-w0⁻¹ ^ 2) * (zeta5 ^ (r : ℕ) - 1) := by
        have h1 : wm⁻¹ ^ 2 = zeta5 ^ ((3 * m : Fin 5) : ℕ) := by
          dsimp only [wm]
          have hz5_inv : zeta5⁻¹ = zeta5 ^ 4 := by
            rw [inv_eq_iff_eq_inv]; symm; rw [inv_eq_of_mul_eq_one_right]
            rw [← pow_succ, z5_pow5]
          rw [← inv_pow, hz5_inv, ← pow_mul, ← pow_mul, z5_pmod]
          fin_cases m <;> rfl
        have h2 : w0⁻¹ ^ 2 = zeta5 ^ ((3 * m0 : Fin 5) : ℕ) := by
          dsimp only [w0]
          have hz5_inv : zeta5⁻¹ = zeta5 ^ 4 := by
            rw [inv_eq_iff_eq_inv]; symm; rw [inv_eq_of_mul_eq_one_right]
            rw [← pow_succ, z5_pow5]
          rw [← inv_pow, hz5_inv, ← pow_mul, ← pow_mul, z5_pmod]
          fin_cases m0 <;> rfl
        have h3 : zeta5 ^ ((3 * m0 : Fin 5) : ℕ) * zeta5 ^ (r : ℕ) =
            zeta5 ^ ((3 * m : Fin 5) : ℕ) := by
          rw [← pow_add, z5_pmod]; dsimp only [r]
          fin_cases m <;> fin_cases m0 <;> rfl
        rw [h1, h2, ← h3]; ring
      rw [hratio, norm_mul, norm_neg, norm_pow, norm_inv, hw0, inv_one, one_pow, one_mul]
      exact zeta5_sep r hr_ne
    have hroot_eq : ∀ j : Fin 5, rootIIIQuarter c k j = candX (zeta5 ^ (j : ℕ)) := fun j => by
      simp only [rootIIIQuarter, thetaParam, thetaParamDenom, candX]
      have ht5r : t ^ 5 = ((tr ^ 5 : ℝ) : ℂ) := by dsimp only [t]; rw [ht_eq, ofReal_pow]
      have ht25r : (t ^ 5) ^ 5 = ((tr ^ 25 : ℝ) : ℂ) := by
        rw [← pow_mul]; dsimp only [t]; rw [ht_eq, ofReal_pow]
      change (c : ℂ) * bringFactor ((theta2Quarter (zeta5 ^ (j : ℕ) * t) *
        theta2Quarter ((t ^ 5) ^ 5) - theta2Quarter (t ^ 5) ^ 2) /
        (theta2Quarter (zeta5 ^ (j : ℕ) * t) ^ 2 - 4 * theta2Quarter (t ^ 5) ^ 2 +
          5 * theta2Quarter ((t ^ 5) ^ 5) ^ 2)) = _
      rw [ht25r, ht5r]; dsimp only [t]; rw [ht_eq]
    rw [hroot_eq m, hroot_eq m0]
    dsimp only [candX]
    rw [← hb_d, ← hd_d] at hbf_m ⊢; rw [show zeta5 ^ (m : ℕ) = wm from rfl,
      show zeta5 ^ (m0 : ℕ) = w0 from rfl, ← ha0_d, ← hden0_d, ← hu0_d]
    generalize bringFactor ((theta2Quarter (wm * (tr : ℂ)) * d - b ^ 2) /
      (theta2Quarter (wm * (tr : ℂ)) ^ 2 - 4 * b ^ 2 + 5 * d ^ 2)) = bfm at hbf_m ⊢
    generalize bringFactor u0 = bf0 at hbf_0 ⊢
    rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
    have hbf_sep : (5 / 6 : ℝ) * tr ^ 8 ≤ ‖bfm - bf0‖ := by
      have hrew : ((-wm⁻¹ ^ 2) - (-w0⁻¹ ^ 2)) * ((tr ^ 8 : ℝ) : ℂ) =
          (bfm - bf0) - (bfm - (-wm⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ))) +
            (bf0 - (-w0⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ))) := by ring
      have hlo : (1 : ℝ) * tr ^ 8 ≤ ‖((-wm⁻¹ ^ 2) - (-w0⁻¹ ^ 2)) * ((tr ^ 8 : ℝ) : ℂ)‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right hsep (by positivity)
      have htri1 := norm_add_le ((bfm - bf0) - (bfm - (-wm⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ))))
        (bf0 - (-w0⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ)))
      have htri2 := norm_sub_le (bfm - bf0) (bfm - (-wm⁻¹ ^ 2 * ((tr ^ 8 : ℝ) : ℂ)))
      rw [← hrew] at htri1; linarith
    have htr2 : tr ^ 2 < 1 / 4 :=
      (pow_lt_pow_left₀ htr_half htr_pos.le (by omega)).trans_eq (by norm_num)
    have hprod : (3 / 4 : ℝ) ≤ c * ‖bfm - bf0‖ * tr ^ 2 := by
      calc (3 / 4 : ℝ) = (9 / 10) * (5 / 6) := by norm_num
        _ ≤ (c * tr ^ 10) * (‖bfm - bf0‖ / tr ^ 8) :=
            mul_le_mul hct10.1 ((le_div_iff₀ (by positivity)).mpr hbf_sep)
              (by norm_num) (by positivity)
        _ = c * ‖bfm - bf0‖ * tr ^ 2 := by field_simp [pow_ne_zero 8 htr_pos.ne']
    linarith [mul_le_mul_of_nonneg_left htr2.le
      (mul_nonneg (show 0 ≤ c by linarith) (norm_nonneg (bfm - bf0)))]
  have hne_all : ∀ m : Fin 5, candX (-w0) ≠ rootIIIQuarter c k m := fun m => by
    by_cases hm : m = m0
    · subst hm; exact hx_ne_m0
    · intro heq
      have hfm := hx_far m hm; rw [← heq] at hfm; dsimp only [w0] at hfm; linarith
  have hfac := (bring_formula_III_resolutions c hc_abs k hk hk_q).2.2.1
  have hev := congrArg (Polynomial.eval (candX (-w0))) hfac
  simp only [eval_prod, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    eval_ofNat] at hev
  rw [← hev]; exact Finset.prod_ne_zero_iff.mpr fun m _ => sub_ne_zero.mpr (hne_all m)
private lemma t2_zeta5_mul {tr : ℝ} (htr_pos : 0 < tr) (n : Fin 5) :
    let wP : ℂ := if (n : ℕ) ≤ 2 then exp (↑Real.pi * I * (n : ℕ) / 10)
      else exp (-↑Real.pi * I * ((5 - (n : ℕ) : ℕ) : ℂ) / 10)
    theta2 (zeta5 ^ (n : ℕ) * ((tr ^ 4 : ℝ) : ℂ)) = theta2Quarter (wP * (tr : ℂ)) := by
  intro wP
  have hcpow : (zeta5 ^ (n : ℕ) * ((tr ^ 4 : ℝ) : ℂ)) ^ ((1 : ℂ) / 4) = wP * (tr : ℂ) := by
    have harg_angle : ∃ θ : ℝ, -Real.pi < θ ∧ θ ≤ Real.pi ∧ zeta5 ^ (n : ℕ) = exp ((θ : ℂ) * I) ∧
        wP = exp (((θ / 4 : ℝ) : ℂ) * I) := by
      fin_cases n <;> dsimp only
      · refine ⟨0, by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_, ?_⟩
        · simp only [pow_zero, ofReal_zero, zero_mul, exp_zero]
        · simp only [wP, Nat.zero_le, ↓reduceIte, Nat.cast_zero, mul_zero,
            zero_div, ofReal_zero, zero_mul]
      · refine ⟨2 * Real.pi / 5, by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_, ?_⟩
        · simp only [pow_one, zeta5]; congr 1; push_cast; ring
        · simp only [wP, show (1 : ℕ) ≤ 2 by omega, ↓reduceIte, Nat.cast_one]
          congr 1; push_cast; ring
      · refine ⟨4 * Real.pi / 5, by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_, ?_⟩
        · simp only [zeta5, ← exp_nat_mul]; congr 1; push_cast; ring
        · simp only [wP, le_refl, ↓reduceIte, Nat.cast_ofNat]
          congr 1; push_cast; ring
      · refine ⟨-(4 * Real.pi / 5), by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_, ?_⟩
        · rw [zeta5, ← exp_nat_mul,
            show ((3 : ℕ) : ℂ) * (2 * ↑Real.pi * I / 5) =
              ((-(4 * Real.pi / 5) : ℝ) : ℂ) * I + 2 * ↑Real.pi * I by push_cast; ring,
            exp_add, exp_two_pi_mul_I, mul_one]
        · simp only [wP, show ¬(3 : ℕ) ≤ 2 by omega, ↓reduceIte,
            show (5 - 3 : ℕ) = 2 by omega, Nat.cast_ofNat]
          congr 1; push_cast; ring
      · refine ⟨-(2 * Real.pi / 5), by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_, ?_⟩
        · rw [zeta5, ← exp_nat_mul,
            show ((4 : ℕ) : ℂ) * (2 * ↑Real.pi * I / 5) =
              ((-(2 * Real.pi / 5) : ℝ) : ℂ) * I + 2 * ↑Real.pi * I by push_cast; ring,
            exp_add, exp_two_pi_mul_I, mul_one]
        · simp only [wP, show ¬(4 : ℕ) ≤ 2 by omega, ↓reduceIte,
            show (5 - 4 : ℕ) = 1 by omega, Nat.cast_one]
          congr 1; push_cast; ring
    rcases harg_angle with ⟨θ, hθ1, hθ2, hz_eq, hw_eq⟩
    rw [hz_eq, hw_eq]
    have hlog : Complex.log (exp ((θ : ℂ) * I) * ((tr ^ 4 : ℝ) : ℂ)) =
        ((Real.log (tr ^ 4) : ℝ) : ℂ) + (θ : ℂ) * I := by
      have hre : ((Real.log (tr ^ 4) : ℝ) : ℂ) + (θ : ℂ) * I =
          Complex.log (exp (((Real.log (tr ^ 4) : ℝ) : ℂ) + (θ : ℂ) * I)) := by
        refine (log_exp ?_ ?_).symm
        · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, zero_mul,
            add_zero, zero_add]; exact hθ1
        · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, zero_mul,
            add_zero, zero_add]; exact hθ2
      rw [hre]; congr 1
      rw [exp_add, ← ofReal_exp, Real.exp_log (by positivity), mul_comm]
    have hne : exp ((θ : ℂ) * I) * ((tr ^ 4 : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (exp_ne_zero _) (ofReal_ne_zero.mpr (by positivity))
    rw [cpow_def_of_ne_zero hne, hlog,
      show (((Real.log (tr ^ 4) : ℝ) : ℂ) + (θ : ℂ) * I) * ((1 : ℂ) / 4) =
        (((θ / 4 : ℝ) : ℂ) * I) + ((Real.log tr : ℝ) : ℂ) by
        rw [Real.log_pow]; push_cast; ring,
      exp_add, ← ofReal_exp, Real.exp_log htr_pos]
  have h4 : (wP * (tr : ℂ)) ^ 4 = zeta5 ^ (n : ℕ) * ((tr ^ 4 : ℝ) : ℂ) := by
    rw [mul_pow, ofReal_pow]; congr 1
    dsimp only [wP, zeta5]; split_ifs with hle
    · rw [← exp_nat_mul, ← exp_nat_mul]; congr 1; push_cast; ring
    · rw [← exp_nat_mul, ← exp_nat_mul]
      have hsub : ((4 : ℕ) : ℂ) * (-↑Real.pi * I * ((5 - (n : ℕ) : ℕ) : ℂ) / 10) =
          ((n : ℕ) : ℂ) * (2 * ↑Real.pi * I / 5) - 2 * ↑Real.pi * I := by
        have hn5 : (n : ℕ) ≤ 5 := by omega
        rw [Nat.cast_sub hn5]; push_cast; ring
      rw [hsub, exp_sub, exp_two_pi_mul_I, div_one]
  rw [theta2, theta2Quarter, hcpow]; congr 1; refine tsum_congr fun m => ?_; rw [← h4, ← pow_mul]
private lemma obst_tr_half {k yp tr : ℝ} {τ' : ℂ} (hτ' : 0 < τ'.im) (hyp : 0 < yp)
    (hct : τ' = (yp : ℂ) * I) (htr_def : tr = Real.exp (-Real.pi * yp / 20))
    (htr_pos : 0 < tr) (htr_lt1 : tr < 1)
    (ht_eq : exp (↑Real.pi * I * τ' / 20) = (tr : ℂ))
    (hqp_eq : exp (↑Real.pi * I * τ') = ((tr ^ 20 : ℝ) : ℂ))
    (hlam'_val : modularLambda τ' = ((1 - k ^ 2 : ℝ) : ℂ))
    (h1mk2_small : 1 - k ^ 2 < 1 / 65537) : tr < 1 / 2 := by
  by_contra hge; push Not at hge
  let r : ℝ := tr ^ 20; have hr0 : 0 < r := pow_pos htr_pos 20
  have hr1 : r < 1 := pow_lt_one₀ htr_pos.le htr_lt1 (by omega)
  have h2_ge : 2 * tr ^ 5 ≤ t2R yp := by
    have h2eq : (t2R yp : ℂ) = theta2Quarter (((tr ^ 5 : ℝ) : ℂ)) := by
      rw [← (theta_im hyp).2.2.1, ← hct]; dsimp only [theta2Tau]
      congr 1; rw [ofReal_pow, ← ht_eq]
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    have hreal_ser : t2R yp = 2 * tr ^ 5 * ∑' m : ℕ, (tr ^ 5) ^ (4 * (m * (m + 1))) := by
      apply ofReal_injective
      rw [h2eq, theta2Quarter, ofReal_mul, ofReal_tsum]; push_cast; rfl
    have hsum_r : Summable (fun m : ℕ => (tr ^ 5) ^ (4 * (m * (m + 1)))) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun m => pow_le_pow_of_le_one (by positivity)
          (pow_lt_one₀ htr_pos.le htr_lt1 (by omega)).le
          ((Nat.le_mul_of_pos_right m m.succ_pos).trans (Nat.le_mul_of_pos_left _ (by omega))))
        (summable_geometric_of_lt_one (by positivity)
          (pow_lt_one₀ htr_pos.le htr_lt1 (by omega)))
    have hge1 : 1 ≤ ∑' m : ℕ, (tr ^ 5) ^ (4 * (m * (m + 1))) := by
      rw [hsum_r.tsum_eq_zero_add]; simp only [Nat.zero_mul, Nat.mul_zero, pow_zero]
      have htnn : 0 ≤ ∑' m : ℕ, (tr ^ 5) ^ (4 * ((m + 1) * (m + 1 + 1))) :=
        tsum_nonneg fun _ => by positivity
      linarith
    rw [hreal_ser]; linarith [mul_le_mul_of_nonneg_left hge1 (pow_nonneg htr_pos.le 5)]
  have h2_16 : (1 / 16 : ℝ) ≤ t2R yp := by
    have : (1 / 32 : ℝ) ≤ tr ^ 5 := by
      calc (1 / 32 : ℝ) = (1 / 2) ^ 5 := by norm_num
        _ ≤ tr ^ 5 := pow_le_pow_left₀ (by norm_num) hge 5
    linarith
  have h4_le1 : ‖theta4 (r : ℂ)‖ ≤ 1 := by
    rw [t4_pr (by rw [norm_real, Real.norm_of_nonneg hr0.le]; exact hr1)]
    have h1 : ∀ m : ℕ, ‖(1 : ℂ) - (r : ℂ) ^ (2 * m + 2)‖ ≤ 1 := fun m => by
      have hrm : 0 < r ^ (2 * m + 2) ∧ r ^ (2 * m + 2) < 1 :=
        ⟨by positivity, pow_lt_one₀ hr0.le hr1 (by omega)⟩
      have : (1 : ℂ) - (r : ℂ) ^ (2 * m + 2) = ((1 - r ^ (2 * m + 2) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have h2 : ∀ m : ℕ, ‖(1 : ℂ) - (r : ℂ) ^ (2 * m + 1)‖ ≤ 1 := fun m => by
      have hrm : 0 < r ^ (2 * m + 1) ∧ r ^ (2 * m + 1) < 1 :=
        ⟨by positivity, pow_lt_one₀ hr0.le hr1 (by omega)⟩
      have : (1 : ℂ) - (r : ℂ) ^ (2 * m + 1) = ((1 - r ^ (2 * m + 1) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have hq_r : ‖(r : ℂ)‖ < 1 := by rw [norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
    have hp1 : ‖∏' m : ℕ, ((1 : ℂ) - (r : ℂ) ^ (2 * m + 2))‖ ≤ 1 := by
      refine le_of_tendsto (Filter.Tendsto.norm
        (ms_q hq_r 2 2 (by omega)).hasProd.tendsto_prod_nat)
        (Filter.Eventually.of_forall fun N => ?_)
      rw [norm_prod]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun m _ => h1 m
    have hp2 : ‖∏' m : ℕ, ((1 : ℂ) - (r : ℂ) ^ (2 * m + 1))‖ ≤ 1 := by
      refine le_of_tendsto (Filter.Tendsto.norm
        (ms_q hq_r 2 1 (by omega)).hasProd.tendsto_prod_nat)
        (Filter.Eventually.of_forall fun N => ?_)
      rw [norm_prod]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun m _ => h2 m
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ hp1 (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hp2)
  obtain ⟨_, h3r, h2r, _, h3gt, _⟩ := theta_im hyp
  have hrexp : Real.exp (-Real.pi * yp) = r := by
    dsimp only [r]; rw [htr_def, ← Real.exp_nat_mul]; congr 1; ring
  have h3p : 0 < t3R r := lt_trans zero_lt_one (hrexp ▸ h3gt)
  have hjac := (jacobi_quartic_and_landen.1 τ' hτ').1
  have hq_r_eq : exp (↑Real.pi * I * τ') = (r : ℂ) := hqp_eq
  rw [hct, h2r, h3r, hrexp] at hjac
  have h4_eq : theta4 (exp (↑Real.pi * I * ((yp : ℂ) * I))) = theta4 (r : ℂ) := by
    rw [← hct, hq_r_eq]
  rw [h4_eq] at hjac
  have h34_le : t3R r ^ 4 ≤ t2R yp ^ 4 + 1 := by
    have h44 : ‖theta4 (r : ℂ) ^ 4‖ ≤ 1 := by
      rw [norm_pow]
      calc ‖theta4 (r : ℂ)‖ ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h4_le1 4
        _ = 1 := one_pow 4
    have hsub : theta4 (r : ℂ) ^ 4 = ((t3R r ^ 4 - t2R yp ^ 4 : ℝ) : ℂ) := by
      push_cast; linear_combination hjac
    rw [hsub, norm_real, Real.norm_eq_abs] at h44
    linarith [le_abs_self (t3R r ^ 4 - t2R yp ^ 4)]
  have hlam'_eq : 1 - k ^ 2 = t2R yp ^ 4 / t3R r ^ 4 := by
    apply ofReal_injective
    rw [← hlam'_val, modularLambda]; rw [hct, h2r, h3r, hrexp]; push_cast; rfl
  have h24_ge : (1 / 65536 : ℝ) ≤ t2R yp ^ 4 := by
    calc (1 / 65536 : ℝ) = (1 / 16) ^ 4 := by norm_num
      _ ≤ t2R yp ^ 4 := pow_le_pow_left₀ (by norm_num) h2_16 4
  have h1mk2_ge : (1 / 65537 : ℝ) ≤ 1 - k ^ 2 := by
    rw [hlam'_eq, le_div_iff₀ (pow_pos h3p 4)]; linarith
  linarith
private lemma obst_tr_bds (c : ℝ) (hc : 2000 ≤ c) :
    let k : ℝ := (1 - modulusIITrig c) / (1 + modulusIITrig c); let τ' : ℂ := compTau k
    let qp15 : ℂ := exp (↑Real.pi * I * τ' / 5); let qp : ℂ := exp (↑Real.pi * I * τ')
    ∃ tr : ℝ, 0 < tr ∧ tr < 1 / 2 ∧ ((9 / 10 : ℝ) ≤ c * tr ^ 10 ∧ c * tr ^ 10 ≤ 11 / 10) ∧
      exp (↑Real.pi * I * τ' / 20) = (tr : ℂ) ∧ qp15 = ((tr ^ 4 : ℝ) : ℂ) ∧
      qp = ((tr ^ 20 : ℝ) : ℂ) ∧ qp ^ 5 = ((tr ^ 100 : ℝ) : ℂ) := by
  intro k τ' qp15 qp; have hc_abs : 4 ≤ |c| := by rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨hk1, hk, _, _, hroots, hspin, _, _, _⟩ := bringQuartic_classification.2 c hc_abs
  let k1 : ℝ := modulusIITrig c; have hk1_q : bringQuartic c k1 := (hroots k1 hk1).mpr (Or.inl rfl)
  have hk_q : bringQuartic c k := (hroots k hk).mpr (Or.inr rfl)
  obtain ⟨_, _, hτ, _, _, hlam⟩ := jacobi_elliptic_inversion k hk
  obtain ⟨hτ', yp, hyp, hct, _⟩ := compTau_pos_im hk
  obtain ⟨tr, htr_def⟩ : ∃ x : ℝ, x = Real.exp (-Real.pi * yp / 20) := ⟨_, rfl⟩
  have htr_pos : 0 < tr := htr_def ▸ Real.exp_pos _
  have htr_lt1 : tr < 1 :=
    htr_def ▸ Real.exp_lt_one_iff.mpr (by linarith [mul_pos Real.pi_pos hyp])
  let t : ℂ := exp (↑Real.pi * I * τ' / 20)
  have ht_eq : t = (tr : ℂ) := by
    dsimp only [t, τ']; rw [htr_def, hct, ofReal_exp]; congr 1
    have hI2 : I * I = -1 := I_mul_I; push_cast; linear_combination (↑Real.pi * ↑yp / 20) * hI2
  have hqp15_eq : qp15 = ((tr ^ 4 : ℝ) : ℂ) := by
    rw [ofReal_pow, ← ht_eq]; dsimp only [qp15, t]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hqp_eq : qp = ((tr ^ 20 : ℝ) : ℂ) := by
    rw [ofReal_pow, ← ht_eq]; dsimp only [qp, t]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hqp5_eq : qp ^ 5 = ((tr ^ 100 : ℝ) : ℂ) := by rw [hqp_eq, ← ofReal_pow]; congr 1; ring
  have hlam'_val : modularLambda τ' = ((1 - k ^ 2 : ℝ) : ℂ) := by
    dsimp only [τ', compTau]; rw [(mlam_p hτ).2.2.2.1, hlam]; push_cast; ring
  have hk1_small : k1 ≤ 25 / (3 * c ^ 2) := by
    have hq1 : 4 * (1 + k1 ^ 2) ^ 2 = c ^ 2 * k1 * (1 - k1 ^ 2) := by
      rw [bringQuartic] at hk1_q; linarith
    have hk1_half : k1 ≤ 1 / 2 := by
      have ha0 : 0 ≤ Real.arcsin (16 / c ^ 2) := Real.arcsin_nonneg.mpr (by positivity)
      have ha1 : Real.arcsin (16 / c ^ 2) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
      have hmod4 : Real.tan (1 / 4 * (Real.pi / 2)) = Real.sqrt 2 - 1 := by
        have h := ((bringQuartic_classification.2 4 (by norm_num)).2.2.2.1 (by norm_num)).1
        simpa only [modulusIITrig, show (16 : ℝ) / 4 ^ 2 = 1 by norm_num, Real.arcsin_one] using h
      have htan_le : k1 ≤ Real.sqrt 2 - 1 := by
        rw [← hmod4]; dsimp only [k1, modulusIITrig]
        rcases eq_or_lt_of_le (by linarith : 1 / 4 * Real.arcsin (16 / c ^ 2) ≤
            1 / 4 * (Real.pi / 2)) with heq | hlt
        · rw [heq]
        · exact (Real.strictMonoOn_tan
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt).le
      have hs2_lt : Real.sqrt 2 < 3 / 2 := by
        rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by
          rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hk1_pos : 0 < k1 := hk1.1
    have hk1_sq : k1 ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ hk1_pos.le hk1_half 2).trans_eq (by norm_num)
    have hnum : 4 * (1 + k1 ^ 2) ^ 2 ≤ 25 / 4 := by
      linarith [pow_le_pow_left₀ (by positivity) (by linarith : 1 + k1 ^ 2 ≤ 5 / 4) 2]
    have hden : (3 / 4 : ℝ) * (c ^ 2 * k1) ≤ c ^ 2 * k1 * (1 - k1 ^ 2) := by
      linarith [mul_le_mul_of_nonneg_left (show (3 / 4 : ℝ) ≤ 1 - k1 ^ 2 by linarith)
        (show (0 : ℝ) ≤ c ^ 2 * k1 by positivity)]
    rw [le_div_iff₀ (by positivity : 0 < 3 * c ^ 2)]; linarith
  have h1mk2_small : 1 - k ^ 2 < 1 / 65537 := by
    have h1k1 : 0 < 1 + k1 := by linarith [hk1.1]
    have hid : 1 - k ^ 2 = 4 * k1 / (1 + k1) ^ 2 := by
      dsimp only [k]; rw [div_pow, one_sub_div (pow_ne_zero 2 h1k1.ne')]; congr 1; ring
    have hle4 : 1 - k ^ 2 ≤ 4 * k1 := by
      rw [hid, div_le_iff₀ (sq_pos_of_pos h1k1)]
      have h1le : (1 : ℝ) ≤ (1 + k1) ^ 2 := one_le_pow₀ (by linarith [hk1.1])
      linarith [mul_le_mul_of_nonneg_left h1le hk1.1.le]
    have hc2 : (4000000 : ℝ) ≤ c ^ 2 := by
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2000) hc 2]
    have hk1_num : k1 ≤ 25 / 12000000 :=
      hk1_small.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    linarith
  have htr_half : tr < 1 / 2 := obst_tr_half hτ' hyp hct htr_def htr_pos htr_lt1 ht_eq hqp_eq
    hlam'_val h1mk2_small
  have hct10 : (9 / 10 : ℝ) ≤ c * tr ^ 10 ∧ c * tr ^ 10 ≤ 11 / 10 := by
    have ht5_lt : tr ^ 5 < 1 / 2 := by
      calc tr ^ 5 < (1 / 2 : ℝ) ^ 5 := pow_lt_pow_left₀ htr_half htr_pos.le (by omega)
        _ < 1 / 2 := by norm_num
    obtain ⟨_, hb_lo, hb_hi⟩ := t2Q_approx (w := 1) norm_one
      (pow_pos htr_pos 5) ht5_lt
    simp only [one_mul] at hb_lo hb_hi
    have h3_bounds : (1 : ℝ) ≤ ‖theta3 (((tr ^ 20 : ℝ) : ℂ))‖ ∧
        ‖theta3 (((tr ^ 20 : ℝ) : ℂ))‖ ≤ 101 / 100 := by
      obtain ⟨_, h3r, _, _, h3gt1, _, _, _⟩ := theta_im hyp
      have hrexp : Real.exp (-Real.pi * yp) = tr ^ 20 := by
        rw [htr_def, ← Real.exp_nat_mul]; congr 1; ring
      have h3_eq : theta3 (((tr ^ 20 : ℝ) : ℂ)) = ((t3R (tr ^ 20) : ℝ) : ℂ) := by
        rw [← hqp_eq]; dsimp only [qp, τ']; rw [hct, h3r, hrexp]
      have hlo : (1 : ℝ) ≤ ‖theta3 (((tr ^ 20 : ℝ) : ℂ))‖ := by
        rw [h3_eq, norm_real, ← hrexp, Real.norm_of_nonneg (by linarith)]; exact h3gt1.le
      let r : ℝ := tr ^ 20; have hr0 : 0 < r := pow_pos htr_pos 20
      have hr_small : r < 1 / 1000000 := by
        calc r < (1 / 2 : ℝ) ^ 20 := pow_lt_pow_left₀ htr_half htr_pos.le (by omega)
          _ < 1 / 1000000 := by norm_num
      have h3up : t3R r ≤ 1 + 4 * r := t3R_ub hr0 (by linarith)
      have hhi : ‖theta3 (r : ℂ)‖ ≤ 101 / 100 := by
        have hnn : 0 ≤ t3R r := by dsimp only [r]; rw [← hrexp]; linarith
        rw [h3_eq, norm_real, Real.norm_of_nonneg hnn]
        change t3R r ≤ 101 / 100; linarith
      exact ⟨hlo, hhi⟩
    obtain ⟨Lp, hLp_def⟩ : ∃ x : ℝ, x = 1 - k ^ 2 := ⟨_, rfl⟩
    obtain ⟨u, hu_def⟩ : ∃ x : ℝ, x = tr ^ 20 := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := hu_def ▸ pow_nonneg htr_pos.le 20
    have hu5 : (tr ^ 5) ^ 4 = u := by rw [hu_def, ← pow_mul]
    have hu10 : (tr ^ 10) ^ 4 = u ^ 2 := by rw [hu_def, ← pow_mul, ← pow_mul]
    have hLp_pos : 0 < Lp := hLp_def ▸ sub_pos.mpr (pow_lt_one₀ hk.1.le hk.2 (by omega))
    have hLp_norm : Lp = ‖theta2Quarter (((tr ^ 5 : ℝ) : ℂ))‖ ^ 4 /
        ‖theta3 (((tr ^ 20 : ℝ) : ℂ))‖ ^ 4 := by
      have h1 := congrArg norm hlam'_val; rw [← hLp_def] at h1
      rw [norm_real, Real.norm_of_nonneg hLp_pos.le, modularLambda, norm_div, norm_pow,
        norm_pow] at h1
      have h2eq : theta2Tau τ' = theta2Quarter (((tr ^ 5 : ℝ) : ℂ)) := by
        dsimp only [theta2Tau]; congr 1; rw [ofReal_pow, ← ht_eq]; dsimp only [t]
        rw [← exp_nat_mul]; congr 1; push_cast; ring
      rw [← h1, h2eq]; dsimp only [qp] at hqp_eq; rw [hqp_eq]
    have hLp_lo : 14 * u ≤ Lp := by
      rw [hLp_norm, le_div_iff₀ (lt_of_lt_of_le zero_lt_one (one_le_pow₀ h3_bounds.1))]
      have h1 : 14 * u * ‖theta3 (((tr ^ 20 : ℝ) : ℂ))‖ ^ 4 ≤
          (14 * (101 / 100 : ℝ) ^ 4) * u := by
        rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3_bounds.2 4)
            (by norm_num)) hu0
      have h2 : (14 * (101 / 100 : ℝ) ^ 4) * u ≤ ((199 / 100 : ℝ) * tr ^ 5) ^ 4 := by
        rw [mul_pow, hu5]; exact mul_le_mul_of_nonneg_right (by norm_num) hu0
      exact le_trans h1 (le_trans h2 (pow_le_pow_left₀
        (mul_nonneg (by norm_num) (pow_nonneg htr_pos.le 5)) hb_lo 4))
    have hLp_hi : Lp ≤ 17 * u := by
      rw [hLp_norm, div_le_iff₀ (lt_of_lt_of_le zero_lt_one (one_le_pow₀ h3_bounds.1))]
      have h1 : ‖theta2Quarter (((tr ^ 5 : ℝ) : ℂ))‖ ^ 4 ≤ 17 * u :=
        le_trans (pow_le_pow_left₀ (norm_nonneg _) hb_hi 4)
          (by rw [mul_pow, hu5]; exact mul_le_mul_of_nonneg_right (by norm_num) hu0)
      exact le_trans h1 (le_mul_of_one_le_right (mul_nonneg (by norm_num) hu0)
        (one_le_pow₀ h3_bounds.1))
    have hc4_eq : c ^ 4 = 16 * (2 - Lp) ^ 4 / ((1 - Lp) * Lp ^ 2) := by
      have hsp := (hspin k hk).mp hk_q; rw [spinInvariant4] at hsp
      have h1p : (1 : ℝ) + k ^ 2 = 2 - Lp := by linarith only [hLp_def]
      have hk2 : k ^ 2 = 1 - Lp := by linarith only [hLp_def]
      apply ofReal_injective; push_cast at hsp ⊢; rw [← hsp]
      rw [show (1 : ℂ) + (k : ℂ) ^ 2 = 2 - (Lp : ℂ) by exact_mod_cast h1p,
          show (1 : ℂ) - (k : ℂ) ^ 2 = (Lp : ℂ) by exact_mod_cast hLp_def.symm,
          show (k : ℂ) ^ 2 = 1 - (Lp : ℂ) by exact_mod_cast hk2]
    have hLp_tiny : Lp < 1 / 100 := by linarith only [hLp_def, h1mk2_small]
    have hLp9 : (9 / 10 : ℝ) ≤ 1 - Lp := by linarith only [hLp_tiny]
    have hLp2 : (39 / 20 : ℝ) ≤ 2 - Lp := by linarith only [hLp_tiny]
    have hden_p : 0 < (1 - Lp) * Lp ^ 2 :=
      mul_pos (lt_of_lt_of_le (by norm_num) hLp9) (sq_pos_of_pos hLp_pos)
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    have h4_lo : (9 / 10 : ℝ) ^ 4 ≤ (c * tr ^ 10) ^ 4 := by
      rw [mul_pow, hc4_eq, hu10, div_mul_eq_mul_div, le_div_iff₀ hden_p]
      have h1 : (9 / 10 : ℝ) ^ 4 * ((1 - Lp) * Lp ^ 2) ≤ ((9 / 10 : ℝ) ^ 4 * 17 ^ 2) * u ^ 2 := by
        rw [show ((9 / 10 : ℝ) ^ 4 * 17 ^ 2) * u ^ 2 = (9 / 10 : ℝ) ^ 4 * (1 * (17 * u) ^ 2) by
          ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (sub_le_self 1 hLp_pos.le)
          (pow_le_pow_left₀ hLp_pos.le hLp_hi 2) (sq_nonneg _) zero_le_one) (by norm_num)
      have h2 : ((9 / 10 : ℝ) ^ 4 * 17 ^ 2) * u ^ 2 ≤ 16 * (2 - Lp) ^ 4 * u ^ 2 :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hLp2 4) (by norm_num))) hu2
      exact le_trans h1 h2
    have h4_hi : (c * tr ^ 10) ^ 4 ≤ (11 / 10 : ℝ) ^ 4 := by
      rw [mul_pow, hc4_eq, hu10, div_mul_eq_mul_div, div_le_iff₀ hden_p]
      have h1 : 16 * (2 - Lp) ^ 4 * u ^ 2 ≤ ((11 / 10 : ℝ) ^ 4 * ((9 / 10) * 14 ^ 2)) * u ^ 2 :=
        mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_trans (by norm_num) hLp2) (sub_le_self 2 hLp_pos.le) 4)
          (by norm_num)) (by norm_num)) hu2
      have h2 : ((11 / 10 : ℝ) ^ 4 * ((9 / 10) * 14 ^ 2)) * u ^ 2 ≤
          (11 / 10 : ℝ) ^ 4 * ((1 - Lp) * Lp ^ 2) := by
        rw [show ((11 / 10 : ℝ) ^ 4 * ((9 / 10) * 14 ^ 2)) * u ^ 2 =
          (11 / 10 : ℝ) ^ 4 * ((9 / 10) * (14 * u) ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hLp9
          (pow_le_pow_left₀ (mul_nonneg (by norm_num) hu0) hLp_lo 2) (sq_nonneg _)
          (le_trans (by norm_num) hLp9)) (by norm_num)
      exact le_trans h1 h2
    have hpos : (0 : ℝ) ≤ c * tr ^ 10 :=
      mul_nonneg (le_trans (by norm_num) hc) (pow_nonneg htr_pos.le 10)
    exact ⟨le_of_not_gt fun h => not_lt_of_ge h4_lo (pow_lt_pow_left₀ h hpos (by omega)),
      le_of_not_gt fun h => not_lt_of_ge h4_hi (pow_lt_pow_left₀ h (by norm_num) (by omega))⟩
  exact ⟨tr, htr_pos, htr_half, hct10, ht_eq, hqp15_eq, hqp_eq, hqp5_eq⟩

/-- Exact fractional-power branch-cut obstruction for Formula III: across the entire half-line
`c ≥ 2000`, at the Hermite quartic root `k = (1 - modulusIITrig c) / (1 + modulusIITrig c) ∈ (0, 1)`
with complementary nome `q' = exp(π i compTau k)`, all denominators of both naive `ϑ_2` variants are
strictly nonzero, yet:
(1) principal-branch `rootIIIPrincipal c k n` (using `ϑ_2(ζ_5^n (q')^{1/5})`) fails to satisfy
`x^5 - 5 x + c = 0` for EVERY `n ∈ {1, 2, 3, 4}`; and
(2) upper-half-plane shift `rootIIITauShift c k n` (using `ϑ_2((τ' + 2 n) / 5)`) satisfies
`x^5 - 5 x + c = 0` for `n = 0` and `n = 4`, and fails for EVERY `n ∈ {1, 2, 3}`. -/
theorem bring_formula_III_branch_obstruction (c : ℝ) (hc : 2000 ≤ c) :
    let k : ℝ := (1 - modulusIITrig c) / (1 + modulusIITrig c); let τ' : ℂ := compTau k
    let qp15 : ℂ := Complex.exp (Real.pi * Complex.I * τ' / 5)
    let qp : ℂ := Complex.exp (Real.pi * Complex.I * τ')
    k ∈ Set.Ioo (0 : ℝ) 1 ∧ bringQuartic c k ∧
      (∀ n : Fin 5, thetaParamDenom theta2 qp15 qp n ≠ 0) ∧
      (∀ n : Fin 5,
        10 * thetaParam theta2 qp15 qp n ^ 2 - 6 * thetaParam theta2 qp15 qp n + 1 ≠ 0) ∧
      (∀ n : Fin 5, theta2Tau ((τ' + 2 * (n : ℕ)) / 5) ^ 2 - 4 * theta2Tau τ' ^ 2 +
          5 * theta2Tau (5 * τ') ^ 2 ≠ 0) ∧
      (∀ n : Fin 5,
        n ≠ 0 → rootIIIPrincipal c k n ^ 5 - 5 * rootIIIPrincipal c k n + (c : ℂ) ≠ 0) ∧
      rootIIITauShift c k 0 ^ 5 - 5 * rootIIITauShift c k 0 + (c : ℂ) = 0 ∧
      rootIIITauShift c k 4 ^ 5 - 5 * rootIIITauShift c k 4 + (c : ℂ) = 0 ∧
      (∀ n : Fin 5,
        n ≠ 0 → n ≠ 4 → rootIIITauShift c k n ^ 5 - 5 * rootIIITauShift c k n + (c : ℂ) ≠ 0) := by
  intro k τ' qp15 qp; have hc_abs : 4 ≤ |c| := by rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨hk1, hk, _, _, hroots, hspin, _, _, _⟩ := bringQuartic_classification.2 c hc_abs
  have hk_q : bringQuartic c k := (hroots k hk).mpr (Or.inr rfl)
  let t : ℂ := exp (↑Real.pi * I * τ' / 20)
  obtain ⟨tr, htr_pos, htr_half, hct10, ht_eq, hqp15_eq, hqp_eq, hqp5_eq⟩ := obst_tr_bds c hc
  let candX : ℂ → ℂ := fun w =>
    let a := theta2Quarter (w * (tr : ℂ)); let b := theta2Quarter (((tr ^ 5 : ℝ) : ℂ))
    let d := theta2Quarter (((tr ^ 25 : ℝ) : ℂ))
    (c : ℂ) * bringFactor ((a * d - b ^ 2) / (a ^ 2 - 4 * b ^ 2 + 5 * d ^ 2))
  have hcase_sign : ∀ w : ℂ, ‖w‖ = 1 → w ^ 10 = -1 → candX w ^ 5 - 5 * candX w + (c : ℂ) ≠ 0 :=
    fun _ hw hw10 => obst_sign hc htr_pos htr_half hw hw10
  have hcase_neg : ∀ m0 : Fin 5,
      candX (-zeta5 ^ (m0 : ℕ)) ^ 5 - 5 * candX (-zeta5 ^ (m0 : ℕ)) + (c : ℂ) ≠ 0 :=
    obst_odd hc hc_abs hk hk_q htr_pos htr_half hct10 ht_eq
  let wTau : Fin 5 → ℂ := fun n => exp (↑Real.pi * I * (n : ℕ) / 10)
  have hwTau_norm : ∀ n : Fin 5, ‖wTau n‖ = 1 := fun n => by
    dsimp only [wTau]
    rw [show ↑Real.pi * I * (n : ℕ) / 10 = ((Real.pi * (n : ℕ) / 10 : ℝ) : ℂ) * I by
      push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  have htau_a : ∀ n : Fin 5, theta2Tau ((τ' + 2 * (n : ℕ)) / 5) =
      theta2Quarter (wTau n * (tr : ℂ)) := fun n => by
    dsimp only [theta2Tau, wTau, τ', k]; rw [← ht_eq]
    congr 1; rw [← exp_add]; congr 1; ring
  have htau_b : theta2Tau τ' = theta2Quarter (((tr ^ 5 : ℝ) : ℂ)) := by
    dsimp only [theta2Tau, τ', k]; rw [ofReal_pow, ← ht_eq]
    congr 1; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have htau_d : theta2Tau (5 * τ') = theta2Quarter (((tr ^ 25 : ℝ) : ℂ)) := by
    dsimp only [theta2Tau, τ', k]; rw [ofReal_pow, ← ht_eq]
    congr 1; rw [← exp_nat_mul]; congr 1; push_cast; ring
  let wPrinc : Fin 5 → ℂ := fun n =>
    if (n : ℕ) ≤ 2 then exp (↑Real.pi * I * (n : ℕ) / 10)
    else exp (-↑Real.pi * I * ((5 - (n : ℕ) : ℕ) : ℂ) / 10)
  have hwPrinc_norm : ∀ n : Fin 5, ‖wPrinc n‖ = 1 := fun n => by
    dsimp only [wPrinc]; split_ifs
    · exact hwTau_norm n
    · rw [show -↑Real.pi * I * ((5 - (n : ℕ) : ℕ) : ℂ) / 10 =
        ((-Real.pi * (5 - (n : ℕ) : ℕ) / 10 : ℝ) : ℂ) * I by push_cast; ring]
      exact norm_exp_ofReal_mul_I _
  have hprinc_a : ∀ n : Fin 5, theta2 (zeta5 ^ (n : ℕ) * qp15) =
      theta2Quarter (wPrinc n * (tr : ℂ)) := fun n => by
    dsimp only [qp15, τ', k]; rw [hqp15_eq]; exact t2_zeta5_mul htr_pos n
  have hprinc_b : theta2 qp = theta2Quarter (((tr ^ 5 : ℝ) : ℂ)) := by
    dsimp only [qp, τ', k]; rw [hqp_eq, show (tr ^ 20 : ℝ) = (tr ^ 5) ^ 4 by ring,
      t2_t2Q (pow_pos htr_pos _)]
  have hprinc_d : theta2 (qp ^ 5) = theta2Quarter (((tr ^ 25 : ℝ) : ℂ)) := by
    dsimp only [qp, τ', k]; rw [hqp5_eq, show (tr ^ 100 : ℝ) = (tr ^ 25) ^ 4 by ring,
      t2_t2Q (pow_pos htr_pos _)]
  have hprinc_den1 : ∀ n : Fin 5, thetaParamDenom theta2 qp15 qp n ≠ 0 := fun n => by
    simp only [thetaParamDenom, hprinc_a n, hprinc_b, hprinc_d]
    exact (qparam_as (hwPrinc_norm n) htr_pos htr_half).2.1
  have hprinc_den2 : ∀ n : Fin 5,
      10 * thetaParam theta2 qp15 qp n ^ 2 - 6 * thetaParam theta2 qp15 qp n + 1 ≠ 0 := fun n => by
    simp only [thetaParam, thetaParamDenom, hprinc_a n, hprinc_b, hprinc_d]
    exact (qparam_as (hwPrinc_norm n) htr_pos htr_half).2.2.2.1
  have htau_den1 : ∀ n : Fin 5, theta2Tau ((τ' + 2 * (n : ℕ)) / 5) ^ 2 - 4 * theta2Tau τ' ^ 2 +
        5 * theta2Tau (5 * τ') ^ 2 ≠ 0 := fun n => by
    rw [htau_a n, htau_b, htau_d]
    exact (qparam_as (hwTau_norm n) htr_pos htr_half).2.1
  have hprinc_cand : ∀ n : Fin 5, rootIIIPrincipal c k n = candX (wPrinc n) := fun n => by
    simp only [rootIIIPrincipal, thetaParam, thetaParamDenom]
    change (c : ℂ) * bringFactor ((theta2 (zeta5 ^ (n : ℕ) * qp15) * theta2 (qp ^ 5) -
      theta2 qp ^ 2) / (theta2 (zeta5 ^ (n : ℕ) * qp15) ^ 2 - 4 * theta2 qp ^ 2 +
      5 * theta2 (qp ^ 5) ^ 2)) = _
    rw [hprinc_a n, hprinc_b, hprinc_d]
  have htau_cand : ∀ n : Fin 5, rootIIITauShift c k n = candX (wTau n) := fun n => by
    simp only [rootIIITauShift]
    change (c : ℂ) * bringFactor ((theta2Tau ((τ' + 2 * (n : ℕ)) / 5) * theta2Tau (5 * τ') -
      theta2Tau τ' ^ 2) / (theta2Tau ((τ' + 2 * (n : ℕ)) / 5) ^ 2 - 4 * theta2Tau τ' ^ 2 +
      5 * theta2Tau (5 * τ') ^ 2)) = _
    rw [htau_a n, htau_b, htau_d]
  have hwTau1_10 : wTau 1 ^ 10 = -1 := by
    dsimp only [wTau]; rw [← exp_nat_mul, Fin.val_one, Nat.cast_one,
      show ((10 : ℕ) : ℂ) * (↑Real.pi * I * 1 / 10) = ↑Real.pi * I by push_cast; ring,
      exp_pi_mul_I]
  have hwTau2_neg : wTau 2 = -zeta5 ^ ((3 : Fin 5) : ℕ) := by
    dsimp only [wTau, zeta5]
    rw [Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl, ← exp_nat_mul,
      show ((3 : ℕ) : ℂ) * (2 * ↑Real.pi * I / 5) =
        ↑Real.pi * I * ((2 : ℕ) : ℂ) / 10 + ↑Real.pi * I by push_cast; ring,
      exp_add, exp_pi_mul_I, mul_neg_one, neg_neg]
  have hwTau3_10 : wTau 3 ^ 10 = -1 := by
    dsimp only [wTau]
    rw [← exp_nat_mul, show ((3 : Fin 5) : ℕ) = 3 from rfl,
      show ((10 : ℕ) : ℂ) * (↑Real.pi * I * ((3 : ℕ) : ℂ) / 10) =
        2 * ↑Real.pi * I + ↑Real.pi * I by push_cast; ring,
      exp_add, exp_two_pi_mul_I, one_mul, exp_pi_mul_I]
  have hwPrinc3_neg : wPrinc 3 = -zeta5 ^ ((2 : Fin 5) : ℕ) := by
    dsimp only [wPrinc, zeta5]
    simp only [show ((3 : Fin 5) : ℕ) = 3 from rfl, show ¬(3 : ℕ) ≤ 2 by omega, ↓reduceIte,
      show (5 - 3 : ℕ) = 2 by omega, Fin.val_two, ← exp_nat_mul]
    rw [show ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * I / 5) =
        -↑Real.pi * I * ((2 : ℕ) : ℂ) / 10 + ↑Real.pi * I by push_cast; ring,
      exp_add, exp_pi_mul_I, mul_neg_one, neg_neg]
  have hwPrinc4_10 : wPrinc 4 ^ 10 = -1 := by
    dsimp only [wPrinc]
    simp only [show ((4 : Fin 5) : ℕ) = 4 from rfl, show ¬(4 : ℕ) ≤ 2 by omega, ↓reduceIte,
      show (5 - 4 : ℕ) = 1 by omega, Nat.cast_one, ← exp_nat_mul]
    rw [show ((10 : ℕ) : ℂ) * (-↑Real.pi * I * 1 / 10) =
        ↑Real.pi * I - 2 * ↑Real.pi * I by push_cast; ring,
      exp_sub, exp_pi_mul_I, exp_two_pi_mul_I, div_one]
  have hprinc_fail : ∀ n : Fin 5,
      n ≠ 0 → rootIIIPrincipal c k n ^ 5 - 5 * rootIIIPrincipal c k n + (c : ℂ) ≠ 0 := by
    intro n hn; rw [hprinc_cand n]
    fin_cases n
    · exact absurd rfl hn
    · exact hcase_sign (wTau 1) (hwTau_norm 1) hwTau1_10
    · change candX (wTau 2) ^ 5 - 5 * candX (wTau 2) + (c : ℂ) ≠ 0
      rw [hwTau2_neg]; exact hcase_neg 3
    · exact hwPrinc3_neg ▸ hcase_neg 2
    · exact hcase_sign (wPrinc 4) (hwPrinc_norm 4) hwPrinc4_10
  have hres3 := bring_formula_III_resolutions c hc_abs k hk hk_q
  have htau0_ok : rootIIITauShift c k 0 ^ 5 - 5 * rootIIITauShift c k 0 + (c : ℂ) = 0 := by
    rw [hres3.2.2.2.2.2.2.2.2.2.1, ← hres3.2.2.2.2.2.2.2.2.2.2.1]
    have hev := congrArg (Polynomial.eval (rootIIIQuarter c k 0)) hres3.2.2.1
    simp only [eval_prod, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
      eval_ofNat] at hev
    rw [← hev]; exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 5)) (sub_self _)
  have htau4_ok : rootIIITauShift c k 4 ^ 5 - 5 * rootIIITauShift c k 4 + (c : ℂ) = 0 :=
    hres3.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htau_fail : ∀ n : Fin 5, n ≠ 0 → n ≠ 4 →
      rootIIITauShift c k n ^ 5 - 5 * rootIIITauShift c k n + (c : ℂ) ≠ 0 := by
    intro n hn0 hn4; rw [htau_cand n]
    fin_cases n
    · exact absurd rfl hn0
    · exact hcase_sign (wTau 1) (hwTau_norm 1) hwTau1_10
    · exact hwTau2_neg ▸ hcase_neg 3
    · exact hcase_sign (wTau 3) (hwTau_norm 3) hwTau3_10
    · exact absurd rfl hn4
  exact ⟨hk, hk_q, hprinc_den1, hprinc_den2, htau_den1, hprinc_fail, htau0_ok, htau4_ok, htau_fail⟩
private lemma octic2_irred : Irreducible (bringOcticRatPoly 2) := by
  let Q : Polynomial ℤ := X ^ 8 - 8 * X ^ 6 + 25 * X ^ 4 - 36 * X ^ 2 + 16
  have hQc : ∀ n : ℕ, Q.coeff n = (if n = 8 then 1 else 0) - 8 * (if n = 6 then 1 else 0) +
      25 * (if n = 4 then 1 else 0) - 36 * (if n = 2 then 1 else 0) +
      (if n = 0 then 16 else 0) := fun n => by
    simp only [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_ofNat_mul,
      show (16 : Polynomial ℤ) = C 16 from rfl, coeff_C]
  have hQ_deg : Q.natDegree = 8 := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by rw [hQc n]; split_ifs <;> omega)
    (by rw [hQc 8]; omega)
  have hQm : Q.Monic := by rw [Monic, leadingCoeff, hQ_deg, hQc 8]; omega
  have hm2 : ∀ u v : ℤ, u * v = -2 →
      (u = -2 ∨ u = -1 ∨ u = 1 ∨ u = 2) ∧ (u + v = -1 ∨ u + v = 1) := fun u v h => by
    have h1 : u.natAbs * v.natAbs = 2 := by rw [← Int.natAbs_mul, h]; rfl
    have hv1 : 1 ≤ v.natAbs := Nat.pos_of_ne_zero fun z => by rw [z, mul_zero] at h1; omega
    have hu2 : u.natAbs ≤ 2 := by have := Nat.mul_le_mul_left u.natAbs hv1; omega
    rcases (by omega : u.natAbs = 0 ∨ u.natAbs = 1 ∨ u.natAbs = 2) with z | z | z
    · rw [z, zero_mul] at h1; omega
    · rcases Int.natAbs_eq_iff.mp z with rfl | rfl <;> omega
    · rcases Int.natAbs_eq_iff.mp z with rfl | rfl <;> omega
  have h16 : ∀ u v : ℤ, u * v = 16 → u = -16 ∨ u = -8 ∨ u = -4 ∨ u = -2 ∨ u = -1 ∨
      u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 8 ∨ u = 16 := fun u v h => by
    have h1 : u.natAbs * v.natAbs = 16 := by rw [← Int.natAbs_mul, h]; rfl
    have hv1 : 1 ≤ v.natAbs := Nat.pos_of_ne_zero fun z => by rw [z, mul_zero] at h1; omega
    have hu : u.natAbs = 1 ∨ u.natAbs = 2 ∨ u.natAbs = 4 ∨ u.natAbs = 8 ∨ u.natAbs = 16 := by
      have : u.natAbs ≤ 16 := by have := Nat.mul_le_mul_left u.natAbs hv1; omega
      by_cases h4 : u.natAbs ≤ 4
      · rcases (by omega : u.natAbs = 0 ∨ u.natAbs = 1 ∨ u.natAbs = 2 ∨ u.natAbs = 3 ∨
          u.natAbs = 4) with z | z | z | z | z <;> rw [z] at h1 <;> omega
      · rcases (by omega : v.natAbs = 1 ∨ v.natAbs = 2 ∨ v.natAbs = 3 ∨ 4 ≤ v.natAbs)
          with z | z | z | z
        · rw [z] at h1; omega
        · rw [z] at h1; omega
        · rw [z] at h1; omega
        · exfalso; have := Nat.mul_le_mul (show 5 ≤ u.natAbs by omega) z; omega
    rcases hu with z | z | z | z | z <;> rcases Int.natAbs_eq_iff.mp z with rfl | rfl <;> omega
  have hev4 : ∀ P : Polynomial ℤ, P.natDegree ≤ 4 → ∀ x : ℤ,
      P.eval x = P.coeff 4 * x ^ 4 + P.coeff 3 * x ^ 3 + P.coeff 2 * x ^ 2 +
        P.coeff 1 * x + P.coeff 0 := fun P hle x => by
    rw [eval_eq_sum_range' (lt_of_le_of_lt hle (by omega) : P.natDegree < 5)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
  have hm2b : ∀ u v : ℤ, u * v = -2 → -2 ≤ u ∧ u ≤ 2 ∧ u ≠ 0 := fun u v h => by
    rcases (hm2 u v h).1 with rfl | rfl | rfl | rfl <;> omega
  have h16b : ∀ u v : ℤ, u * v = 16 → -16 ≤ u ∧ u ≤ 16 ∧ u ≠ 0 := fun u v h => by
    rcases h16 u v h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hno : ∀ A B : Polynomial ℤ, A.Monic → B.Monic → Q = A * B →
      1 ≤ A.natDegree → A.natDegree ≤ 4 → False := fun A B hAm hBm hAB hA1 hA4 => by
    have hds : A.natDegree + B.natDegree = 8 := by rw [← hAm.natDegree_mul hBm, ← hAB, hQ_deg]
    have hv : ∀ x : ℤ, A.eval x * B.eval x =
        x ^ 8 - 8 * x ^ 6 + 25 * x ^ 4 - 36 * x ^ 2 + 16 := fun x => by
      have := congrArg (eval x) hAB
      simpa only [Q, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_ofNat] using this.symm
    have hAev := hev4 A hA4
    have h0 := hv 0; have h1 := hv 1; have hn1 := hv (-1)
    have h2 := hv 2; have hn2 := hv (-2); have h3 := hv 3; have hn3 := hv (-3)
    norm_num only at h0 h1 hn1 h2 hn2 h3 hn3
    rcases (by omega : A.natDegree = 1 ∨ A.natDegree = 2 ∨ A.natDegree = 3 ∨
      A.natDegree = 4) with hd | hd | hd | hd
    · have b0 := h16b _ _ h0; have b1 := hm2b _ _ h1; have bn1 := hm2b _ _ hn1
      simp only [hAev, show A.coeff 1 = 1 by rw [← hd]; exact hAm.coeff_natDegree,
        A.coeff_eq_zero_of_natDegree_lt (show A.natDegree < 2 by omega),
        A.coeff_eq_zero_of_natDegree_lt (show A.natDegree < 3 by omega),
        A.coeff_eq_zero_of_natDegree_lt (show A.natDegree < 4 by omega)] at b0 b1 bn1
      omega
    · have c2 : A.coeff 2 = 1 := by rw [← hd]; exact hAm.coeff_natDegree
      have c3 : A.coeff 3 = 0 := A.coeff_eq_zero_of_natDegree_lt (by omega)
      have c4 : A.coeff 4 = 0 := A.coeff_eq_zero_of_natDegree_lt (by omega)
      have b0 := h16b _ _ h0; have b1 := hm2b _ _ h1; have bn1 := hm2b _ _ hn1
      simp only [hAev, c2, c3, c4] at b0 b1 bn1 h0 h2 hn2 h3
      rcases (by omega : A.coeff 0 = -3 ∨ A.coeff 0 = -2 ∨ A.coeff 0 = -1 ∨ A.coeff 0 = 1)
          with r0 | r0 | r0 | r0
      · rw [r0] at h0; norm_num only at h0; omega
      · have r1 : A.coeff 1 = 0 := by omega
        rw [r0, r1] at h3; norm_num only at h3; omega
      · rcases (by omega : A.coeff 1 = -2 ∨ A.coeff 1 = -1 ∨ A.coeff 1 = 1 ∨ A.coeff 1 = 2)
            with r1 | r1 | r1 | r1
        · rw [r0, r1] at hn2; norm_num only at hn2; omega
        · rw [r0, r1] at hn2; norm_num only at hn2; omega
        · rw [r0, r1] at h2; norm_num only at h2; omega
        · rw [r0, r1] at h2; norm_num only at h2; omega
      · have r1 : A.coeff 1 = 0 := by omega
        rw [r0, r1] at h2; norm_num only at h2; omega
    · have c3 : A.coeff 3 = 1 := by rw [← hd]; exact hAm.coeff_natDegree
      have c4 : A.coeff 4 = 0 := A.coeff_eq_zero_of_natDegree_lt (by omega)
      have b1 := hm2b _ _ h1; have bn1 := hm2b _ _ hn1
      have b2 := h16b _ _ h2; have bn2 := h16b _ _ hn2
      have d0 : A.eval 0 = A.coeff 0 := by rw [hAev 0]; ring
      have ha0 : A.coeff 0 = -4 ∨ A.coeff 0 = -2 ∨ A.coeff 0 = -1 ∨
          A.coeff 0 = 1 ∨ A.coeff 0 = 2 ∨ A.coeff 0 = 4 := by
        have h0c := h16 _ _ h0; rw [d0] at h0c
        simp only [hAev, c3, c4] at b1 bn1 b2 bn2
        rcases h0c with r | r | r | r | r | r | r | r | r | r <;> omega
      have h16o : ∀ u v : ℤ, u * v = 16 → u % 2 ≠ 0 → -1 ≤ u ∧ u ≤ 1 := fun u v h _ => by
        rcases h16 u v h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have h16f : ∀ u v : ℤ, u * v = 16 → u % 4 = 2 → -2 ≤ u ∧ u ≤ 2 := fun u v h _ => by
        rcases h16 u v h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have k3 : ∀ x y z c : ℤ, A.coeff 0 = x → A.coeff 1 = y → A.coeff 2 = z →
          27 + 9 * z + 3 * y + x = c → (c * B.eval 3 = 2446 → False) → False := by
        intro x y z c rx ry rz hc hk; apply hk
        rw [hAev 3, c3, c4, rx, ry, rz] at h3; rw [← hc]; linarith only [h3]
      have kn3 : ∀ x y z c : ℤ, A.coeff 0 = x → A.coeff 1 = y → A.coeff 2 = z →
          -27 + 9 * z - 3 * y + x = c → (c * B.eval (-3) = 2446 → False) → False := by
        intro x y z c rx ry rz hc hk; apply hk
        rw [hAev (-3), c3, c4, rx, ry, rz] at hn3; rw [← hc]; linarith only [hn3]
      simp only [hAev, c3, c4] at b1 bn1 b2 bn2
      rcases ha0 with rx | rx | rx | rx | rx | rx
      · have hyz : A.coeff 1 = -2 ∧ A.coeff 2 = 4 := by
          by_cases h1e : A.coeff 1 % 2 = 0
          · rcases (by omega : A.coeff 1 = -2 ∨ A.coeff 1 = 0) with r1 | r1
            · refine ⟨r1, ?_⟩
              rcases h16 _ _ h2 with d | d | d | d | d | d | d | d | d | d <;>
                (rw [hAev 2, c3, c4, rx, r1] at d; omega)
            · omega
          · have f2 := h16f _ _ h2 (by rw [hAev 2, c3, c4, rx]; omega)
            have fn2 := h16f _ _ hn2 (by rw [hAev (-2), c3, c4, rx]; omega)
            rw [hAev 2, c3, c4, rx] at f2; rw [hAev (-2), c3, c4, rx] at fn2; omega
        clear b1 bn1 b2 bn2; exact k3 (-4) (-2) 4 53 rx hyz.1 hyz.2 rfl fun _ => by omega
      · have h2c : (A.coeff 1 = -3 ∧ A.coeff 2 = 2) ∨
            (A.coeff 1 = -1 ∧ (A.coeff 2 = 0 ∨ A.coeff 2 = 1 ∨ A.coeff 2 = 3)) ∨
            (A.coeff 1 = 1 ∧ A.coeff 2 = 2) := by
          by_cases h1e : A.coeff 1 % 2 = 0
          · have f2 := h16f _ _ h2 (by rw [hAev 2, c3, c4, rx]; omega)
            have fn2 := h16f _ _ hn2 (by rw [hAev (-2), c3, c4, rx]; omega)
            rw [hAev 2, c3, c4, rx] at f2; rw [hAev (-2), c3, c4, rx] at fn2; omega
          · rcases (by omega : A.coeff 1 = -3 ∨ A.coeff 1 = -1 ∨ A.coeff 1 = 1) with r1 | r1 | r1
            · exact Or.inl ⟨r1, by omega⟩
            · refine Or.inr (Or.inl ⟨r1, ?_⟩)
              rcases h16 _ _ h2 with d | d | d | d | d | d | d | d | d | d <;>
                (rw [hAev 2, c3, c4, rx, r1] at d; omega)
            · exact Or.inr (Or.inr ⟨r1, by omega⟩)
        clear b1 bn1 b2 bn2
        rcases h2c with ⟨ry, rz⟩ | ⟨ry, rz | rz | rz⟩ | ⟨ry, rz⟩
        · exact k3 (-2) (-3) 2 34 rx ry rz rfl fun _ => by omega
        · exact k3 (-2) (-1) 0 22 rx ry rz rfl fun _ => by omega
        · exact k3 (-2) (-1) 1 31 rx ry rz rfl fun _ => by omega
        · exact k3 (-2) (-1) 3 49 rx ry rz rfl fun _ => by omega
        · exact k3 (-2) 1 2 46 rx ry rz rfl fun _ => by omega
      · have o2 := h16o _ _ h2 (by rw [hAev 2, c3, c4, rx]; omega)
        have on2 := h16o _ _ hn2 (by rw [hAev (-2), c3, c4, rx]; omega)
        rw [hAev 2, c3, c4, rx] at o2; rw [hAev (-2), c3, c4, rx] at on2; omega
      · have o2 := h16o _ _ h2 (by rw [hAev 2, c3, c4, rx]; omega)
        have on2 := h16o _ _ hn2 (by rw [hAev (-2), c3, c4, rx]; omega)
        rw [hAev 2, c3, c4, rx] at o2; rw [hAev (-2), c3, c4, rx] at on2; omega
      · have h2c : (A.coeff 1 = -3 ∧ A.coeff 2 = -2) ∨
            (A.coeff 1 = -1 ∧ (A.coeff 2 = -3 ∨ A.coeff 2 = -1 ∨ A.coeff 2 = 0)) ∨
            (A.coeff 1 = 1 ∧ A.coeff 2 = -2) := by
          by_cases h1e : A.coeff 1 % 2 = 0
          · have f2 := h16f _ _ h2 (by rw [hAev 2, c3, c4, rx]; omega)
            have fn2 := h16f _ _ hn2 (by rw [hAev (-2), c3, c4, rx]; omega)
            rw [hAev 2, c3, c4, rx] at f2; rw [hAev (-2), c3, c4, rx] at fn2; omega
          · rcases (by omega : A.coeff 1 = -3 ∨ A.coeff 1 = -1 ∨ A.coeff 1 = 1) with r1 | r1 | r1
            · exact Or.inl ⟨r1, by omega⟩
            · refine Or.inr (Or.inl ⟨r1, ?_⟩)
              rcases h16 _ _ hn2 with d | d | d | d | d | d | d | d | d | d <;>
                (rw [hAev (-2), c3, c4, rx, r1] at d; omega)
            · exact Or.inr (Or.inr ⟨r1, by omega⟩)
        clear b1 bn1 b2 bn2
        rcases h2c with ⟨ry, rz⟩ | ⟨ry, rz | rz | rz⟩ | ⟨ry, rz⟩
        · exact kn3 2 (-3) (-2) (-34) rx ry rz rfl fun _ => by omega
        · exact kn3 2 (-1) (-3) (-49) rx ry rz rfl fun _ => by omega
        · exact k3 2 (-1) (-1) 17 rx ry rz rfl fun _ => by omega
        · exact k3 2 (-1) 0 26 rx ry rz rfl fun _ => by omega
        · exact k3 2 1 (-2) 14 rx ry rz rfl fun _ => by omega
      · have hyz : A.coeff 1 = -2 ∧ A.coeff 2 = -4 := by
          by_cases h1e : A.coeff 1 % 2 = 0
          · rcases (by omega : A.coeff 1 = -2 ∨ A.coeff 1 = 0) with r1 | r1
            · refine ⟨r1, ?_⟩
              rcases h16 _ _ hn2 with d | d | d | d | d | d | d | d | d | d <;>
                (rw [hAev (-2), c3, c4, rx, r1] at d; omega)
            · omega
          · have f2 := h16f _ _ h2 (by rw [hAev 2, c3, c4, rx]; omega)
            have fn2 := h16f _ _ hn2 (by rw [hAev (-2), c3, c4, rx]; omega)
            rw [hAev 2, c3, c4, rx] at f2; rw [hAev (-2), c3, c4, rx] at fn2; omega
        clear b1 bn1 b2 bn2; exact kn3 4 (-2) (-4) (-53) rx hyz.1 hyz.2 rfl fun _ => by omega
    · have hdB : B.natDegree = 4 := by omega
      have hBev := hev4 B hdB.le
      have cA4 : A.coeff 4 = 1 := by rw [← hd]; exact hAm.coeff_natDegree
      have cB4 : B.coeff 4 = 1 := by rw [← hdB]; exact hBm.coeff_natDegree
      have hck : ∀ k : ℕ, Q.coeff k = ∑ i ∈ Finset.range (k + 1), A.coeff i * B.coeff (k - i) :=
        fun k => by rw [hAB, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have e1 : A.coeff 0 * B.coeff 1 + A.coeff 1 * B.coeff 0 = 0 := by
        have h := hck 1; rw [show Q.coeff 1 = 0 by rw [hQc 1]; omega] at h
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
        linarith only [h]
      have e7 : A.coeff 3 + B.coeff 3 = 0 := by
        have h := hck 7; rw [show Q.coeff 7 = 0 by rw [hQc 7]; omega] at h
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          A.coeff_eq_zero_of_natDegree_lt (show A.natDegree < 5 by omega),
          A.coeff_eq_zero_of_natDegree_lt (show A.natDegree < 6 by omega),
          A.coeff_eq_zero_of_natDegree_lt (show A.natDegree < 7 by omega),
          B.coeff_eq_zero_of_natDegree_lt (show B.natDegree < 5 by omega),
          B.coeff_eq_zero_of_natDegree_lt (show B.natDegree < 6 by omega),
          B.coeff_eq_zero_of_natDegree_lt (show B.natDegree < 7 by omega), cA4, cB4] at h
        linarith only [h]
      have e6 : A.coeff 2 + B.coeff 2 + A.coeff 3 * B.coeff 3 = -8 := by
        have h := hck 6; rw [show Q.coeff 6 = -8 by rw [hQc 6]; omega] at h
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          A.coeff_eq_zero_of_natDegree_lt (show A.natDegree < 5 by omega),
          A.coeff_eq_zero_of_natDegree_lt (show A.natDegree < 6 by omega),
          B.coeff_eq_zero_of_natDegree_lt (show B.natDegree < 5 by omega),
          B.coeff_eq_zero_of_natDegree_lt (show B.natDegree < 6 by omega), cA4, cB4] at h
        linarith only [h]
      have s1 := (hm2 _ _ h1).2; have sn1 := (hm2 _ _ hn1).2
      have hsq_eq : A.coeff 3 * A.coeff 3 = A.coeff 2 + B.coeff 2 + 8 := by
        rw [show B.coeff 3 = -A.coeff 3 by omega] at e6; linarith only [e6]
      have hsum2 : (A.eval 1 + B.eval 1) + (A.eval (-1) + B.eval (-1)) =
          2 * (A.coeff 3 * A.coeff 3 + A.coeff 0 + B.coeff 0 - 6) := by
        rw [hAev 1, hBev 1, hAev (-1), hBev (-1), cA4, cB4, hsq_eq]; ring
      have hdif2 : (A.eval 1 + B.eval 1) - (A.eval (-1) + B.eval (-1)) =
          2 * (A.coeff 1 + B.coeff 1) := by
        rw [hAev 1, hBev 1, hAev (-1), hBev (-1), cA4, cB4,
          show B.coeff 3 = -A.coeff 3 by omega]; ring
      have h0eq : A.coeff 0 * B.coeff 0 = 16 := by rw [hAev 0, hBev 0] at h0; linarith only [h0]
      have hsqc : ∀ t : ℤ, t * t ≤ 24 →
          t * t = 0 ∨ t * t = 1 ∨ t * t = 4 ∨ t * t = 9 ∨ t * t = 16 := fun t ht => by
        have ha : t.natAbs * t.natAbs ≤ 24 := by
          have : ((t.natAbs * t.natAbs : ℕ) : ℤ) = t * t := by
            rw [Nat.cast_mul]; exact Int.natAbs_mul_self
          omega
        have hlt5 : t.natAbs < 5 := Nat.lt_of_not_ge fun z => by
          have := Nat.mul_le_mul z z; omega
        rcases (by omega : t.natAbs = 0 ∨ t.natAbs = 1 ∨ t.natAbs = 2 ∨ t.natAbs = 3 ∨
          t.natAbs = 4) with z | z | z | z | z <;>
          rcases Int.natAbs_eq_iff.mp z with rfl | rfl <;> omega
      have h0d := h16 _ _ h0eq
      have hsc := hsqc (A.coeff 3) (by
        rcases h0d with z | z | z | z | z | z | z | z | z | z <;> rw [z] at h0eq hsum2 <;> omega)
      have step4 : ∀ a0 b0 : ℤ, a0 * b0 = 16 → A.coeff 0 = a0 →
          (A.coeff 0 = a0 → B.coeff 0 = b0 → False) → False := by
        intro a0 b0 hab ha hk
        have ha0z : a0 ≠ 0 := fun r => by rw [r, zero_mul] at hab; omega
        exact hk ha (mul_left_cancel₀ ha0z (by rw [ha] at h0eq; exact h0eq.trans hab.symm))
      rcases h0d with z | z | z | z | z | z | z | z | z | z
      · exact step4 (-16) (-1) rfl z fun ha hb => by rw [ha, hb] at hsum2 e1; omega
      · exact step4 (-8) (-2) rfl z fun ha hb => by rw [ha, hb] at hsum2 e1; omega
      · exact step4 (-4) (-4) rfl z fun ha hb => by rw [ha, hb] at hsum2 e1; omega
      · exact step4 (-2) (-8) rfl z fun ha hb => by rw [ha, hb] at hsum2 e1; omega
      · exact step4 (-1) (-16) rfl z fun ha hb => by rw [ha, hb] at hsum2 e1; omega
      · exact step4 1 16 rfl z fun ha hb => by rw [ha, hb] at hsum2 e1; omega
      · exact step4 2 8 rfl z fun ha hb => by rw [ha, hb] at hsum2 e1; omega
      · exact step4 4 4 rfl z fun ha hb => by rw [ha, hb] at hsum2 e1; omega
      · exact step4 8 2 rfl z fun ha hb => by rw [ha, hb] at hsum2 e1; omega
      · exact step4 16 1 rfl z fun ha hb => by rw [ha, hb] at hsum2 e1; omega
  have hclr : ∀ f : Polynomial ℚ, ∃ d : ℕ, 0 < d ∧ ∃ F : Polynomial ℤ,
      C (d : ℚ) * f = Polynomial.map (Int.castRingHom ℚ) F := fun f => by
    let d : ℕ := ∏ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).den
    have hd : 0 < d := Finset.prod_pos fun i _ => (f.coeff i).pos
    refine ⟨d, hd, ∑ i ∈ Finset.range (f.natDegree + 1),
      C ((f.coeff i).num * ↑(d / (f.coeff i).den)) * X ^ i, ext fun n => ?_⟩
    have hsc : (∑ i ∈ Finset.range (f.natDegree + 1),
          C ((f.coeff i).num * ↑(d / (f.coeff i).den)) * (X : Polynomial ℤ) ^ i).coeff n =
        if n < f.natDegree + 1 then (f.coeff n).num * ↑(d / (f.coeff n).den) else 0 := by
      rw [finsetSum_coeff, Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, coeff_X_pow]]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    rw [coeff_C_mul, coeff_map, eq_intCast, hsc]
    by_cases hn : n < f.natDegree + 1
    · rw [if_pos hn]
      have hdv : (f.coeff n).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hn)
      have hde : ((d / (f.coeff n).den : ℕ) : ℚ) * ((f.coeff n).den : ℚ) = (d : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdv
      have hdn0 : ((f.coeff n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.coeff n).pos.ne'
      have hnd : ((f.coeff n).num : ℚ) = f.coeff n * ((f.coeff n).den : ℚ) :=
        (div_eq_iff hdn0).mp (Rat.num_div_den (f.coeff n))
      rw [Int.cast_mul, Int.cast_natCast]
      linear_combination -f.coeff n * hde - ((d / (f.coeff n).den : ℕ) : ℚ) * hnd
    · rw [if_neg hn, f.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, Int.cast_zero]
  have hgauss : ∀ m : ℕ, 0 < m → ∀ A B : Polynomial ℤ, C (m : ℤ) * Q = A * B →
      ∃ A' B' : Polynomial ℤ, Q = A' * B' ∧ A'.natDegree = A.natDegree := by
    intro m; refine Nat.strongRecOn m fun m ih hm A B hAB => ?_
    by_cases hm1 : m = 1
    · exact ⟨A, B, by simpa only [hm1, Nat.cast_one, map_one, one_mul] using hAB, rfl⟩
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      let pz : ℤ := (p : ℤ)
      have hpz0 : pz ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hpdvd : ∀ u v : ℤ, pz ∣ u * v → pz ∣ u ∨ pz ∣ v := fun u v h => by
        have hn : p ∣ u.natAbs * v.natAbs := by
          rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp h
        exact (hp.dvd_mul.mp hn).imp Int.natCast_dvd.mpr Int.natCast_dvd.mpr
      have hall : (∀ i, pz ∣ A.coeff i) ∨ (∀ j, pz ∣ B.coeff j) := by
        by_contra h; push Not at h
        obtain ⟨⟨i0, hi0⟩, ⟨j0, hj0⟩⟩ := h
        let r := Nat.find (⟨i0, hi0⟩ : ∃ i, ¬pz ∣ A.coeff i)
        let s := Nat.find (⟨j0, hj0⟩ : ∃ j, ¬pz ∣ B.coeff j)
        have hr : ¬pz ∣ A.coeff r := Nat.find_spec (⟨i0, hi0⟩ : ∃ i, ¬pz ∣ A.coeff i)
        have hs : ¬pz ∣ B.coeff s := Nat.find_spec (⟨j0, hj0⟩ : ∃ j, ¬pz ∣ B.coeff j)
        have hcs : pz ∣ (A * B).coeff (r + s) := by
          rw [← hAB, coeff_C_mul]
          exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpm) _
        have hrm : r ∈ Finset.range (r + s + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right r s))
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          ← Finset.add_sum_erase _ _ hrm] at hcs
        have hrest : pz ∣ ∑ k ∈ (Finset.range (r + s + 1)).erase r,
            A.coeff k * B.coeff (r + s - k) := Finset.dvd_sum fun k hk => by
          have hne : k ≠ r := (Finset.mem_erase.mp hk).1
          have hlt : k < r + s + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
          by_cases hkr : k < r
          · exact dvd_mul_of_dvd_left (not_not.mp (Nat.find_min _ hkr)) _
          · exact dvd_mul_of_dvd_right (not_not.mp (Nat.find_min _ (show r + s - k < s by omega))) _
        have hmid : pz ∣ A.coeff r * B.coeff s := by
          simpa only [Nat.add_sub_cancel_left] using (dvd_add_left hrest).mp hcs
        exact (hpdvd _ _ hmid).elim hr hs
      obtain ⟨k, rfl⟩ := hpm
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk; · simp only [mul_zero] at hm; omega
        · exact hk
      have hkl : k < p * k := lt_mul_of_one_lt_left hk0 hp.one_lt
      have hdivP : ∀ F : Polynomial ℤ, (∀ i, pz ∣ F.coeff i) →
          ∃ F1 : Polynomial ℤ, F = C pz * F1 ∧ F1.natDegree = F.natDegree := fun F hF => by
        let F1 : Polynomial ℤ := ∑ i ∈ Finset.range (F.natDegree + 1), C (F.coeff i / pz) * X ^ i
        have hFF : F = C pz * F1 := ext fun n => by
          have hsc : F1.coeff n = if n < F.natDegree + 1 then F.coeff n / pz else 0 := by
            dsimp only [F1]
            rw [finsetSum_coeff, Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, coeff_X_pow]]
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
          rw [coeff_C_mul, hsc]
          by_cases hn : n < F.natDegree + 1
          · rw [if_pos hn, Int.mul_ediv_cancel' (hF n)]
          · rw [if_neg hn, mul_zero, F.coeff_eq_zero_of_natDegree_lt (by omega)]
        exact ⟨F1, hFF, by rw [hFF, natDegree_C_mul hpz0]⟩
      rcases hall with hA | hB
      · obtain ⟨A1, hAA, hd1⟩ := hdivP A hA
        have hAB1 : C (k : ℤ) * Q = A1 * B := mul_left_cancel₀ (C_ne_zero.mpr hpz0) (by
          calc C pz * (C (k : ℤ) * Q) = C ((p * k : ℕ) : ℤ) * Q := by
                rw [← mul_assoc, ← C_mul]; push_cast; rfl
            _ = C pz * (A1 * B) := by rw [hAB, hAA, mul_assoc])
        obtain ⟨A', B', h', hd'⟩ := ih k hkl hk0 A1 B hAB1
        exact ⟨A', B', h', hd'.trans hd1⟩
      · obtain ⟨B1, hBB, _⟩ := hdivP B hB
        have hAB1 : C (k : ℤ) * Q = A * B1 := mul_left_cancel₀ (C_ne_zero.mpr hpz0) (by
          calc C pz * (C (k : ℤ) * Q) = C ((p * k : ℕ) : ℤ) * Q := by
                rw [← mul_assoc, ← C_mul]; push_cast; rfl
            _ = C pz * (A * B1) := by rw [hAB, hBB, mul_left_comm])
        exact ih k hkl hk0 A B1 hAB1
  let Qq : Polynomial ℚ := Polynomial.map (Int.castRingHom ℚ) Q
  have hQq_deg : Qq.natDegree = 8 := (hQm.natDegree_map (Int.castRingHom ℚ)).trans hQ_deg
  have hQ_irred : Irreducible Qq := by
    refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab => ?_⟩
    by_cases ha0 : a.natDegree = 0
    · left; rw [eq_C_of_natDegree_eq_zero ha0] at hab ⊢
      refine isUnit_C.mpr (IsUnit.mk0 _ fun z => ?_)
      rw [z, map_zero, zero_mul] at hab
      exact absurd (congrArg natDegree hab) (by rw [hQq_deg, natDegree_zero]; omega)
    · by_cases hb0 : b.natDegree = 0
      · right; rw [eq_C_of_natDegree_eq_zero hb0] at hab ⊢
        refine isUnit_C.mpr (IsUnit.mk0 _ fun z => ?_)
        rw [z, map_zero, mul_zero] at hab
        exact absurd (congrArg natDegree hab) (by rw [hQq_deg, natDegree_zero]; omega)
      · exfalso
        obtain ⟨da, hda, A0, hA0⟩ := hclr a; obtain ⟨db, hdb, B0, hB0⟩ := hclr b
        have hZ : C ((da * db : ℕ) : ℤ) * Q = A0 * B0 :=
          map_injective (Int.castRingHom ℚ) Int.cast_injective (by
            rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, Polynomial.map_mul,
              ← hA0, ← hB0]
            change C (((da * db : ℕ) : ℤ) : ℚ) * Qq = _
            rw [hab, Int.cast_natCast, Nat.cast_mul, C_mul]; ring)
        obtain ⟨A, B, hAB, hdA⟩ := hgauss (da * db) (Nat.mul_pos hda hdb) A0 B0 hZ
        have hdA0 : A0.natDegree = a.natDegree := by
          have := congrArg natDegree hA0
          rw [natDegree_C_mul (Nat.cast_ne_zero.mpr hda.ne'),
            natDegree_map_eq_of_injective Int.cast_injective] at this
          exact this.symm
        have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
          rw [← leadingCoeff_mul, ← hAB, hQm.leadingCoeff]
        have huA := Int.eq_one_or_neg_one_of_mul_eq_one hlc
        let A' := C A.leadingCoeff * A; let B' := C A.leadingCoeff * B
        have hA'm : A'.Monic := by
          rw [Monic, leadingCoeff_mul, leadingCoeff_C]; rcases huA with h | h <;> rw [h] <;> rfl
        have hB'm : B'.Monic := by rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc]
        have hAB' : Q = A' * B' := by
          dsimp only [A', B']; rw [mul_mul_mul_comm, ← C_mul]
          rcases huA with h | h <;> simp only [h, mul_one, mul_neg, neg_neg, map_one, one_mul, hAB]
        have hdA' : A'.natDegree = a.natDegree :=
          (natDegree_C_mul (by rcases huA with h | h <;> omega)).trans (hdA.trans hdA0)
        have hsum : A'.natDegree + B'.natDegree = 8 := by
          rw [← hA'm.natDegree_mul hB'm, ← hAB', hQ_deg]
        have hab_deg : a.natDegree + b.natDegree = 8 := by
          have ha_ne : a ≠ 0 := fun z => ha0 (by simp only [z, natDegree_zero])
          have hb_ne : b ≠ 0 := fun z => hb0 (by simp only [z, natDegree_zero])
          rw [← natDegree_mul ha_ne hb_ne, ← hab, hQq_deg]
        by_cases hle : A'.natDegree ≤ 4
        · exact hno A' B' hA'm hB'm hAB' (by omega) hle
        · exact hno B' A' hB'm hA'm (mul_comm A' B' ▸ hAB') (by omega) (by omega)
  let P : Polynomial ℚ := bringOcticRatPoly 2
  have hQP : Qq = P.comp (C (1 / 2 : ℚ) * X) := by
    apply Polynomial.funext; intro x
    simp only [Qq, Q, P, bringOcticRatPoly, eval_map, eval_comp, eval_add, eval_sub, eval_mul,
      eval_pow, eval_X, eval_C, eval_ofNat, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X,
      eval₂_ofNat]
    ring
  refine ⟨fun hu => hQ_irred.not_isUnit ?_, fun a b hab => ?_⟩
  · obtain ⟨r, hr, hrP⟩ := isUnit_iff.mp hu
    rw [hQP]; dsimp only [P]; rw [← hrP, C_comp]; exact isUnit_C.mpr hr
  · have hcomp : Qq =
        a.comp (C (1 / 2 : ℚ) * X) * b.comp (C (1 / 2 : ℚ) * X) := by
      rw [hQP]; dsimp only [P]; rw [hab, mul_comp]
    have back : ∀ u : Polynomial ℚ, IsUnit (u.comp (C (1 / 2 : ℚ) * X)) → IsUnit u := fun u hu => by
      obtain ⟨r, hr, hru⟩ := isUnit_iff.mp hu
      have hx : (C (1 / 2 : ℚ) * X).comp (C (2 : ℚ) * X) = X := by
        simp only [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul]; norm_num
      have hu2 : u = (u.comp (C (1 / 2 : ℚ) * X)).comp (C (2 : ℚ) * X) := by
        rw [comp_assoc, hx, comp_X]
      rw [hu2, ← hru, C_comp]; exact isUnit_C.mpr hr
    exact (hQ_irred.isUnit_or_isUnit hcomp).imp (back a) (back b)

/-- Full modular unification across the three even spin structures `(ϑ_3, ϑ_4, ϑ_2)`:
(1) `S_3 = PSL_2(ℤ) / Γ(2)` transitively permutes `(spinInvariant3, -spinInvariant4,
-spinInvariant2)` under `S : λ ↦ 1 - λ` and `T : λ ↦ λ / (λ - 1)`;
(2) `spinInvariant4 (k^2)` is the exact square `(4 (1 + k^2)^2 / (k (1 - k^2)))^2` in `ℚ(k)`,
splitting the Formula II modulus equation into the pair of signed Hermite quartics, whereas the
Formula I octic is genuinely of degree `8` (`bringOcticRatPoly 2` is irreducible over `ℚ`);
(3) the Klein `j`-invariant `j = kleinJFromLambda λ` satisfies the exact quadratic equations
`j^2 - (c^8 + 207 c^4 + 3456) j + (144 - c^4)^3 = 0` (for `c^4 = I_3(λ)`, Formula I) and
`j^2 - (c^8 - 207 c^4 + 3456) j + (144 + c^4)^3 = 0` (for `c^4 = I_4(λ)` or `c^4 = I_2(λ)`,
Formulas II and III), with exact discriminants `c^4 (c^4 + 256) (c^4 + 81)^2` and
`c^4 (c^4 - 256) (c^4 - 81)^2`, reducing to the class-number-`1` CM double roots
`(j - 1728)^2 = 0` at `c = 0`, `(j - 8000)^2 = 0` at `|c| = 4`, and `(j + 3375)^2 = 0` at
`|c| = 3` (`c^4 = 81`). -/
theorem bring_spin_orbit_octic_and_kleinJ :
    (∀ lam : ℂ, lam ≠ 0 → lam ≠ 1 → spinInvariant3 (1 - lam) = spinInvariant3 lam ∧
        spinInvariant4 (1 - lam) = spinInvariant2 lam ∧
        spinInvariant2 (1 - lam) = spinInvariant4 lam ∧
        spinInvariant3 (lam / (lam - 1)) = -spinInvariant4 lam ∧
        spinInvariant4 (lam / (lam - 1)) = -spinInvariant3 lam ∧
        spinInvariant2 (lam / (lam - 1)) = spinInvariant2 lam) ∧
      (∀ k : ℂ, k ≠ 0 → k ^ 2 ≠ 1 →
        spinInvariant4 (k ^ 2) = (4 * (1 + k ^ 2) ^ 2 / (k * (1 - k ^ 2))) ^ 2) ∧
      (∀ c k : ℂ, k ≠ 0 → k ^ 2 ≠ 1 → (spinInvariant4 (k ^ 2) = c ^ 4 ↔
          (k ^ 4 + (c / 2) ^ 2 * k ^ 3 + 2 * k ^ 2 - (c / 2) ^ 2 * k + 1) *
            (k ^ 4 - (c / 2) ^ 2 * k ^ 3 + 2 * k ^ 2 + (c / 2) ^ 2 * k + 1) = 0)) ∧
      Irreducible (bringOcticRatPoly 2) ∧
      (∀ lam : ℂ, lam ≠ 0 → lam ≠ 1 →
        let j := kleinJFromLambda lam; let s3 := spinInvariant3 lam
        let s4 := spinInvariant4 lam; let s2 := spinInvariant2 lam
        j ^ 2 - (s3 ^ 2 + 207 * s3 + 3456) * j + (144 - s3) ^ 3 = 0 ∧
          j ^ 2 - (s4 ^ 2 - 207 * s4 + 3456) * j + (144 + s4) ^ 3 = 0 ∧
          j ^ 2 - (s2 ^ 2 - 207 * s2 + 3456) * j + (144 + s2) ^ 3 = 0) ∧
      (∀ t : ℂ, (t ^ 2 + 207 * t + 3456) ^ 2 - 4 * (144 - t) ^ 3 = t * (t + 256) * (t + 81) ^ 2 ∧
          (t ^ 2 - 207 * t + 3456) ^ 2 - 4 * (144 + t) ^ 3 = t * (t - 256) * (t - 81) ^ 2) ∧
      (∀ j : ℂ, j ^ 2 - ((0 : ℂ) ^ 2 - 207 * 0 + 3456) * j + (144 + 0) ^ 3 = (j - 1728) ^ 2 ∧
          j ^ 2 - ((256 : ℂ) ^ 2 - 207 * 256 + 3456) * j + (144 + 256) ^ 3 = (j - 8000) ^ 2 ∧
          j ^ 2 - ((81 : ℂ) ^ 2 - 207 * 81 + 3456) * j + (144 + 81) ^ 3 = (j + 3375) ^ 2) := by
  refine ⟨?_, ?_, ?_, octic2_irred, ?_, ?_, ?_⟩
  · intro lam h0 h1
    have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm; have hm1 : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hsubT : 1 - lam / (lam - 1) = -1 / (lam - 1) := by field_simp [hm1]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [spinInvariant3]; field_simp [h0, h1m]; ring
    · simp only [spinInvariant4, spinInvariant2]; field_simp [h0, h1m]; ring
    · simp only [spinInvariant2, spinInvariant4]; field_simp [h0, h1m]; ring
    · simp only [spinInvariant3, spinInvariant4, hsubT]; field_simp [h0, h1m, hm1]; ring
    · simp only [spinInvariant4, spinInvariant3, hsubT]; field_simp [h0, h1m, hm1]; ring
    · simp only [spinInvariant2, hsubT]; field_simp [h0, h1m, hm1]; ring
  · intro k hk0 hk1
    have h1m : 1 - k ^ 2 ≠ 0 := sub_ne_zero.mpr hk1.symm
    rw [spinInvariant4]; field_simp [hk0, h1m]; ring
  · intro c k hk0 hk1
    have h1m : 1 - k ^ 2 ≠ 0 := sub_ne_zero.mpr hk1.symm
    rw [spinInvariant4, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hk0) (pow_ne_zero 2 h1m))]
    have hid : 16 * (1 + k ^ 2) ^ 4 - c ^ 4 * (k ^ 2 * (1 - k ^ 2) ^ 2) =
        16 * (k ^ 4 + (c / 2) ^ 2 * k ^ 3 + 2 * k ^ 2 - (c / 2) ^ 2 * k + 1) *
          (k ^ 4 - (c / 2) ^ 2 * k ^ 3 + 2 * k ^ 2 + (c / 2) ^ 2 * k + 1) := by ring
    constructor
    · intro h
      have h0 : 16 * (1 + k ^ 2) ^ 4 - c ^ 4 * (k ^ 2 * (1 - k ^ 2) ^ 2) = 0 := sub_eq_zero.mpr h
      rw [hid, mul_assoc] at h0; exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    · intro h
      apply sub_eq_zero.mp
      rw [hid, mul_assoc, h, mul_zero]
  · intro lam h0 h1
    have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
    have hj3 : ∀ L : ℂ, L ≠ 0 → 1 - L ≠ 0 → kleinJFromLambda L ^ 2 -
          (spinInvariant3 L ^ 2 + 207 * spinInvariant3 L + 3456) * kleinJFromLambda L +
          (144 - spinInvariant3 L) ^ 3 = 0 := by
      intro L hL0 hL1; simp only [kleinJFromLambda, spinInvariant3]
      obtain ⟨P, hP⟩ : ∃ x : ℂ, x = L * (1 - L) := ⟨_, rfl⟩
      have hP0 : P ≠ 0 := hP ▸ mul_ne_zero hL0 hL1
      rw [show 1 - L + L ^ 2 = 1 - P by rw [hP]; ring,
        show (2 * L - 1) ^ 4 = (1 - 4 * P) ^ 2 by rw [hP]; ring,
        show L ^ 2 * (1 - L) ^ 2 = P ^ 2 by rw [hP]; ring, ← hP]
      field_simp [hP0]; ring
    have hj4 : ∀ L : ℂ, L ≠ 0 → 1 - L ≠ 0 → kleinJFromLambda L ^ 2 -
          (spinInvariant4 L ^ 2 - 207 * spinInvariant4 L + 3456) * kleinJFromLambda L +
          (144 + spinInvariant4 L) ^ 3 = 0 := by
      intro L hL0 hL1; have hLm1 : L - 1 ≠ 0 := fun h => hL1 (by linear_combination -h)
      have h1T : 1 - L / (L - 1) = -1 / (L - 1) := by field_simp [hLm1]; ring
      have hjT : kleinJFromLambda (L / (L - 1)) = kleinJFromLambda L := by
        simp only [kleinJFromLambda, h1T]; field_simp [hL0, hL1, hLm1]; ring
      have hsT : spinInvariant3 (L / (L - 1)) = -spinInvariant4 L := by
        simp only [spinInvariant3, spinInvariant4, h1T]; field_simp [hL0, hL1, hLm1]; ring
      have h := hj3 (L / (L - 1)) (div_ne_zero hL0 hLm1)
        (by rw [h1T]; exact div_ne_zero (by norm_num) hLm1)
      rw [hjT, hsT] at h; linear_combination h
    refine ⟨hj3 lam h0 h1m, hj4 lam h0 h1m, ?_⟩
    have hjS : kleinJFromLambda (1 - lam) = kleinJFromLambda lam := by
      simp only [kleinJFromLambda]; field_simp [h0, h1m]; ring
    have hsS : spinInvariant4 (1 - lam) = spinInvariant2 lam := by
      simp only [spinInvariant4, spinInvariant2]; field_simp [h0, h1m]; ring
    have h2 := hj4 (1 - lam) h1m (by rw [sub_sub_cancel]; exact h0)
    rwa [hjS, hsS] at h2
  · intro t; constructor <;> ring
  · intro j; refine ⟨by ring, by ring, by ring⟩

/-- Main theorem resolving the Bring quintic question: both Formula I (solving `x^5 + 5 x + c = 0`
for every nonzero `c ∈ ℝ` using only Jacobi `ϑ_3` and every root `k ∈ (0, 1)` of the Bring octic,
including `modulusI c`) and Formula II (solving `x^5 - 5 x + c = 0` for every `c ∈ ℝ` with
`|c| ≥ 4` using only Jacobi `ϑ_4` and every root `k ∈ (0, 1)` of Hermite's quartic, including
`modulusIITrig c`, which coincides with `modulusIIRad c` for `c ≥ 4`) are valid with all
denominators strictly nonzero and factor the respective Bring quintics completely over `ℂ`. -/
theorem bring_formulas_main :
    (∀ c : ℝ, c ≠ 0 → modulusI c ∈ Set.Ioo (0 : ℝ) 1 ∧ bringOctic c (modulusI c) ∧
        ∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 → bringOctic c k →
          (∀ n : Fin 5, thetaParamDenom theta3 (nomeFifth k) (nome k) n ≠ 0) ∧
          (∀ n : Fin 5, 10 * thetaParam theta3 (nomeFifth k) (nome k) n ^ 2 -
              6 * thetaParam theta3 (nomeFifth k) (nome k) n + 1 ≠ 0) ∧
          ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootI c k n)) =
            Polynomial.X ^ 5 + 5 * Polynomial.X + Polynomial.C (c : ℂ)) ∧
    (∀ c : ℝ, 4 ≤ |c| → modulusIITrig c ∈ Set.Ioo (0 : ℝ) 1 ∧ bringQuartic c (modulusIITrig c) ∧
        (4 ≤ c → modulusIIRad c = modulusIITrig c) ∧
        ∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 → bringQuartic c k →
          (∀ n : Fin 5, thetaParamDenom theta4 (nomeFifth k) (nome k) n ≠ 0) ∧
          (∀ n : Fin 5, 10 * thetaParam theta4 (nomeFifth k) (nome k) n ^ 2 -
              6 * thetaParam theta4 (nomeFifth k) (nome k) n + 1 ≠ 0) ∧
          ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootII c k n)) =
            Polynomial.X ^ 5 - 5 * Polynomial.X + Polynomial.C (c : ℂ)) :=
  ⟨fun c hc =>
    let ⟨h1, h2, h3⟩ := bring_formula_I c hc
    ⟨h1, h2, fun k hk ho =>
      let ⟨d1, d2, hf, _⟩ := h3 k hk ho; ⟨d1, d2, hf⟩⟩,
   fun c hc =>
    let ⟨h1, h2, h3, h4⟩ := bring_formula_II c hc
    ⟨h1, h2, h3, fun k hk hq =>
      let ⟨d1, d2, hf, _⟩ := h4 k hk hq; ⟨d1, d2, hf⟩⟩⟩

end

end Mathoverflow481673

theorem OMA.solution : type_of% @OMA.S_mo_481673.main :=
  Mathoverflow481673.bring_formulas_main
