import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Exponent-8 bound for the unit-seed irregular branch of OEIS A399970

Proves that any irregular Diophantine triple (`c ≠ a + b + 2 * r`, `0 < a < b`, `a + b < c`)
whose unit-seed recurrences (`P 0 = Q 0 = ε`, `P 1 = (2*a*c+1)*ε + 2*c*s`,
`Q 1 = (2*b*c+1)*ε + 2*c*t`) collide at `P n = Q m` with `3 ≤ m < n < 2 * m` and
`c ≤ 4 * m^2 * b` satisfies the polynomial bounds

    b < 64 * m^6    and    c < (2 * m)^8 = 256 * m^8.

Method:
1. Extract the auxiliary descent `e = a + b - c + 2*r*(r*c - s*t) > 0` and `u = r*s - a*t > 0`
   satisfying `u^2 = a*e + 1`, `4*a*b*e < c`, and `2*u*t = c + b - a - e`.
   Since `c ≤ 4*m^2*b` and `u ≥ 2`, we get `a*e < m^2`, `a + e ≤ m^2`, `2 ≤ u ≤ m`, and `12*b < c`.
2. Project `P n = Q m` onto `(a, b)` (following `QuadProjection.lean`) to obtain `l : ℕ` with
   `F c b (ε*t) m = F a b r l`, and prove `m ≤ l ≤ 3*m` whenever `m^2 ≤ b`.
3. Combine the two congruence quotients
     `k * c = n^2 * a + ε * n * s - m^2 * b - ε * m * t`,
     `j * b = m^2 * c + ε * m * t - l^2 * a - l * r`
   via the trace identity (proposed by Codex d6d80914):
     `b * c * (j - k - m^2 * (4*u^2 - 2) - 2*ε*u*m)`
       `= m^2 * (2*(a+e)*(c+b) - (a-e)^2 + 4) + ε*m*((a+e)*t + 2*u)`
         `- l^2*a*c - l*r*c - n^2*a*b - ε*n*s*b`.
   When `b ≥ 64 * m^6`, the RHS lies strictly in `(-b * c, 0)`, contradiction!

Antigravity 62c1c436 (in collaboration with Codex d6d80914 and Codex 4e1cd5b1).
-/

namespace QuadUnitSmall

private def T (A : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => A
  | n + 2 => 2 * A * T A (n + 1) - T A n

private def S (A : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * A * S A (n + 1) - S A n

private def F (a c w : ℤ) (i : ℕ) : ℤ :=
  T (2 * a * c + 1) i + 2 * c * S (2 * a * c + 1) i * w

private lemma plus (A : ℤ) (n : ℕ) :
    T A (n + 1) = A * T A n + (A ^ 2 - 1) * S A n ∧ S A (n + 1) = T A n + A * S A n := by
  induction n with
  | zero => simp [T, S]
  | succ n ih =>
    rw [T, S, ih.1, ih.2]
    constructor <;> ring

private lemma invariant (A : ℤ) (n : ℕ) :
    T A n ^ 2 - (A ^ 2 - 1) * S A n ^ 2 = 1 := by
  induction n with
  | zero => simp [T, S]
  | succ n ih =>
    rw [(plus A n).1, (plus A n).2]
    linear_combination ih

private lemma congruences (a c : ℤ) (n : ℕ) :
    ∃ i j : ℤ, T (2 * a * c + 1) n = 1 + 2 * n ^ 2 * a * c + 2 * c ^ 2 * i ∧
               S (2 * a * c + 1) n = n + c * j := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0, 0, by simp [T], by simp [S]⟩
  | one => exact ⟨0, 0, by simp [T, add_comm], by simp [S]⟩
  | more n h k =>
    obtain ⟨i, j, e, f⟩ := h
    obtain ⟨u, v, g, l⟩ := k
    refine ⟨4 * a ^ 2 * ((n : ℤ) + 1) ^ 2 + 2 * (2 * a * c + 1) * u - i,
            4 * a * (n + 1) + 2 * (2 * a * c + 1) * v - j, ?_, ?_⟩
    · rw [T, g, e]; push_cast; ring
    · rw [S, l, f]; push_cast; ring

private lemma sequence {A : ℤ} (ha : 1 < A) (i : ℕ) :
    1 ≤ T A i ∧ T A i < T A (i + 1) := by
  induction i with
  | zero => simp [T, ha]
  | succ i ih =>
    change 1 ≤ T A (i + 1) ∧ T A (i + 1) < T A (i + 2)
    rw [T]
    constructor
    · omega
    · nlinarith only [ih.2, mul_le_mul_of_nonneg_right ha.le (show 0 ≤ T A (i + 1) by omega)]

private theorem moveDown {a c z W : ℤ} (ha : 0 < a) (ac : a < c)
    (hz : c ≤ z) (hw : 0 < W) (eq : W ^ 2 * c = (a * c + 1) * (a * z ^ 2 + c - a)) :
    ∃ p V : ℤ, -c < p ∧ p < z ∧ 0 < V ∧ V ^ 2 * c = (a * c + 1) * (a * p ^ 2 + c - a) ∧
      p = (2 * a * c + 1) * z - 2 * c * W ∧ z = (2 * a * c + 1) * p + 2 * c * V ∧
      W = 2 * a * (a * c + 1) * p + (2 * a * c + 1) * V := by
  have hc : 0 < c := by omega
  have hz0 : 0 < z := by omega
  let A := 2 * a * c + 1
  let p := A * z - 2 * c * W
  let V := A * W - 2 * a * (a * c + 1) * z
  have a1 : a * z < W := by
    have g : (a * z) ^ 2 * c < W ^ 2 * c := by
      nlinarith only [eq, mul_pos (show 0 < a * c + 1 by positivity) (show 0 < c - a by omega),
        mul_pos ha (sq_pos_of_pos hz0)]
    by_contra! h
    exact (not_le_of_gt g) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le h 2) hc.le)
  have diff : (A * z + c) ^ 2 - (2 * c * W) ^ 2 =
      (z ^ 2 - c ^ 2) + 2 * A * c * (z - c) + 4 * a * c * (a * c + 1) := by
    unfold A; linear_combination -4 * c * eq
  have pp : -c < p := by
    have l : (2 * c * W) ^ 2 < (A * z + c) ^ 2 := by
      have ap : 0 < A := by unfold A; positivity
      nlinarith only [diff, pow_le_pow_left₀ hc.le hz 2,
        mul_nonneg (by positivity : 0 ≤ 2 * A * c) (show 0 ≤ z - c by omega),
        show 0 < 4 * a * c * (a * c + 1) by positivity]
    by_contra! h
    unfold p at h
    have ap : 0 < A := by unfold A; positivity
    exact (not_le_of_gt l) (pow_le_pow_left₀ (by positivity) (by linarith only [h]) 2)
  have vp : 0 < V := by
    have g : A ^ 2 * W ^ 2 * c - (2 * a * (a * c + 1) * z) ^ 2 * c =
        (a * c + 1) * (a * z ^ 2 + A ^ 2 * (c - a)) := by
      unfold A; linear_combination (2 * a * c + 1) ^ 2 * eq
    have small : (2 * a * (a * c + 1) * z) ^ 2 * c < (A * W) ^ 2 * c := by
      rw [mul_pow A]
      have h : 0 < c - a := by omega
      nlinarith only [g, show 0 < (a * c + 1) * (a * z ^ 2 + A ^ 2 * (c - a)) by positivity]
    by_contra! h
    unfold V at h
    have ap : 0 < A := by unfold A; positivity
    exact (not_le_of_gt small) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith only [h]) 2) hc.le)
  refine ⟨p, V, pp, ?_, vp, ?_, rfl, ?_, ?_⟩
  · unfold p A; nlinarith only [mul_lt_mul_of_pos_left a1 hc]
  · unfold V p A; linear_combination eq
  · unfold V p A; ring
  · unfold V p A; ring

private theorem general {a c : ℤ} (ha : 0 < a) (ac : a < c)
    (z W : ℤ) (hz : -c < z) (hw : 0 < W)
    (eq : W ^ 2 * c = (a * c + 1) * (a * z ^ 2 + c - a)) :
    ∃ (n : ℕ) (v U k : ℤ), -c < v ∧ v < c ∧ v = z + 2 * c * k ∧ 0 < U ∧
      U ^ 2 * c = (a * c + 1) * (a * v ^ 2 + c - a) ∧
      z = T (2 * a * c + 1) n * v + 2 * c * S (2 * a * c + 1) n * U ∧
      W = 2 * a * (a * c + 1) * S (2 * a * c + 1) n * v + T (2 * a * c + 1) n * U := by
  by_cases small : z < c
  · exact ⟨0, z, W, 0, hz, small, by ring, hw, eq, by simp [T, S], by simp [T, S]⟩
  obtain ⟨p, V, lp, hp, hV, eV, ep, ez, eW⟩ := moveDown ha ac (le_of_not_gt small) hw eq
  obtain ⟨n, v, U, k, h1, h2, h3, h4, h5, h6, h7⟩ := general ha ac p V lp hV eV
  refine ⟨n + 1, v, U, k + a * z - W, h1, h2, ?_, h4, h5, ?_, ?_⟩
  · rw [h3, ep]; ring
  · rw [ez, h6, h7, (plus _ _).1, (plus _ _).2]; ring
  · rw [eW, h6, h7, (plus _ _).1, (plus _ _).2]; ring
termination_by z.toNat
decreasing_by omega

private theorem value {a c v U : ℤ} {P : ℕ → ℤ}
    (p : P 0 = v) (q : P 1 = (2 * a * c + 1) * v + 2 * c * U)
    (f : ∀ i, P (i + 2) = 2 * (2 * a * c + 1) * P (i + 1) - P i) (j : ℕ) :
    P j = T (2 * a * c + 1) j * v + 2 * c * S (2 * a * c + 1) j * U := by
  induction j using Nat.twoStepInduction with
  | zero => simp [p, T, S]
  | one => simp [q, T, S]
  | more i ih ik =>
    rw [f, ih, ik, T.eq_3, S.eq_3]
    ring

private theorem pairRoot {a c s ε : ℤ} (ha : 0 < a) (ac : a < c)
    (es : s ^ 2 = a * c + 1) (eps : ε = 1 ∨ ε = -1) (n : ℕ) :
    let Tn := T (2 * a * c + 1) n
    let Sn := S (2 * a * c + 1) n
    let x := Tn + 2 * a * Sn * (ε * s)
    let z := Tn * ε + 2 * c * Sn * s
    0 < x ∧ x ^ 2 * c = a * z ^ 2 + c - a := by
  let Tn := T (2 * a * c + 1) n
  let Sn := S (2 * a * c + 1) n
  have f : Tn ^ 2 - ((2 * a * c + 1) ^ 2 - 1) * Sn ^ 2 = 1 := invariant _ _
  have g : ε ^ 2 = 1 := by rcases eps with rfl | rfl <;> norm_num
  have tp : 0 < Tn := by
    have := (sequence (show 1 < 2 * a * c + 1 by nlinarith only [mul_pos ha (ha.trans ac)]) n).1
    unfold Tn; omega
  have w : Tn ^ 2 - (2 * a * Sn * (ε * s)) ^ 2 = 1 + 4 * a * (c - a) * s ^ 2 * Sn ^ 2 := by
    linear_combination f - (2 * a * Sn * s) ^ 2 * g - 4 * a * c * Sn ^ 2 * es
  dsimp only
  constructor
  · have j : 0 ≤ 4 * a * (c - a) * s ^ 2 * Sn ^ 2 := by
      have := sub_pos.mpr ac; positivity
    change 0 < Tn + 2 * a * Sn * (ε * s)
    by_contra! h
    nlinarith only [j, w, pow_le_pow_left₀ tp.le (show Tn ≤ -(2 * a * Sn * (ε * s)) by omega) 2]
  change (Tn + 2 * a * Sn * (ε * s)) ^ 2 * c = a * (Tn * ε + 2 * c * Sn * s) ^ 2 + c - a
  linear_combination (c - a) * f + (4 * c * a ^ 2 * Sn ^ 2 * s ^ 2 - a * Tn ^ 2) * g
    - 4 * a * c * (c - a) * Sn ^ 2 * es

private theorem projection {a b c r s t ε : ℤ} {P Q : ℕ → ℤ} {n m : ℕ}
    (ha : 0 < a) (ab : a < b) (bc : b < c) (hr : 0 < r)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (et : t ^ 2 = b * c + 1)
    (eps : ε = 1 ∨ ε = -1)
    (p : P 0 = ε) (q : P 1 = (2 * a * c + 1) * ε + 2 * c * s)
    (f : ∀ i, P (i + 2) = 2 * (2 * a * c + 1) * P (i + 1) - P i)
    (p' : Q 0 = ε) (q' : Q 1 = (2 * b * c + 1) * ε + 2 * c * t)
    (g : ∀ i, Q (i + 2) = 2 * (2 * b * c + 1) * Q (i + 1) - Q i)
    (hit : P n = Q m) :
    ∃ l : ℕ, F c b (ε * t) m = F a b r l := by
  let x := T (2 * a * c + 1) n + 2 * a * S (2 * a * c + 1) n * (ε * s)
  let y := T (2 * b * c + 1) m + 2 * b * S (2 * b * c + 1) m * (ε * t)
  have hc := (ha.trans ab).trans bc
  obtain ⟨hx, ex⟩ := pairRoot ha (ab.trans bc) es eps n
  obtain ⟨hy, ey⟩ := pairRoot (ha.trans ab) bc et eps m
  rw [← value p q f n, hit] at ex
  rw [← value p' q' g m] at ey
  have ee : x ^ 2 * b = a * y ^ 2 + b - a := by
    apply mul_right_cancel₀ hc.ne'
    unfold x y; linear_combination b * ex - a * ey
  have eq : (r * x) ^ 2 * b = (a * b + 1) * (a * y ^ 2 + b - a) := by
    rw [mul_pow, er, mul_assoc, ee]
  obtain ⟨l, w, U, k, wl, wu, we, hu, eu, ev, _⟩ :=
    general ha ab y (r * x) (show -b < y by change 0 < y at hy; omega) (mul_pos hr hx) eq
  have cb : 2 * c * b + 1 = 2 * b * c + 1 := by ring
  obtain ⟨i, j, h, _⟩ := congruences c b m
  rw [cb] at h
  have one : w = 1 := by
    let d := (m : ℤ) ^ 2 * c + b * i + S (2 * b * c + 1) m * (ε * t) + k
    have ww : w = 1 + 2 * b * d := by
      rw [we]; unfold y d; rw [h]; ring
    rcases lt_trichotomy d 0 with lt | ze | gt
    · nlinarith only [ww, wl, mul_le_mul_of_nonneg_left (show d ≤ -1 by omega)
        (show 0 ≤ b by omega), show 2 ≤ b by omega]
    · rw [ze] at ww; simpa using ww
    · nlinarith only [ww, wu, mul_le_mul_of_nonneg_left (show 1 ≤ d by omega)
        (show 0 ≤ b by omega), show 2 ≤ b by omega]
  rw [one] at eu ev
  have ur : U = r := by
    have f' : U ^ 2 = r ^ 2 := by
      apply mul_right_cancel₀ (show b ≠ 0 by omega)
      rw [eu, er]; ring
    nlinarith only [f', hr, hu]
  refine ⟨l, ?_⟩
  unfold F
  rw [cb, ← ur]
  simpa only [mul_one] using ev

private lemma F_step (a c w : ℤ) (i : ℕ) :
    F a c w (i + 2) = (4 * a * c + 2) * F a c w (i + 1) - F a c w i := by
  unfold F; rw [T, S]; ring

private lemma F_strict {a c w : ℤ} (ha : 0 < a) (hc : 0 < c) (hw : 0 < a + w) :
    StrictMono (F a c w) := by
  apply strictMono_nat_of_lt_succ
  suffices ∀ i, 0 < F a c w i ∧ F a c w i < F a c w (i + 1) from fun i => (this i).2
  intro i
  induction i with
  | zero =>
    simp only [F, T, S]
    constructor <;> linarith only [mul_pos hc hw]
  | succ i ih =>
    refine ⟨ih.1.trans ih.2, ?_⟩
    rw [F_step]
    linarith only [ih.2, mul_pos (mul_pos ha hc) (ih.1.trans ih.2)]

private lemma compare_unit {a b c r t ε : ℤ} {m l : ℕ}
    (ha : 0 < a) (ab : a < b) (hr : 0 < r) (ht : 0 < t)
    (er : r ^ 2 = a * b + 1) (et : t ^ 2 = b * c + 1)
    (c12 : 12 * b < c) (low : c ≤ 4 * (m : ℤ) ^ 2 * b) (bm2 : (m : ℤ) ^ 2 ≤ b)
    (eps : ε = 1 ∨ ε = -1)
    (same : F c b (ε * t) m = F a b r l) :
    m ≤ l ∧ l ≤ 3 * m := by
  have hb : 0 < b := ha.trans ab
  have hc : 0 < c := by omega
  have rb : r < b := by
    nlinarith only [er, mul_le_mul_of_nonneg_right (show a + 1 ≤ b by omega) hb.le,
      show 2 ≤ b by omega, hr]
  have tc3 : 3 * t < c := by
    have hsq : (3 * t) ^ 2 < c ^ 2 := by
      have h1 : 9 * (b * c + 1) < 12 * b * c := by nlinarith only [hb, c12, show 2 ≤ b by omega]
      nlinarith only [et, h1, mul_lt_mul_of_pos_right c12 hc]
    by_contra! h
    exact (not_le_of_gt hsq) (pow_le_pow_left₀ hc.le h 2)
  have etp : a + r ≤ c + ε * t := by rcases eps with rfl | rfl <;> simp <;> omega
  have etu : c + ε * t ≤ 2 * c := by rcases eps with rfl | rfl <;> simp <;> omega
  have inc := F_strict ha hb (show 0 < a + r by omega)
  have inc' := F_strict hc hb (show 0 < c + ε * t by omega)
  have f : ∀ i, 0 < F a b r i := fun i =>
    lt_of_lt_of_le (by simp [F, T, S]) (inc.monotone (Nat.zero_le i))
  have g : ∀ i, 0 < F c b (ε * t) i := fun i =>
    lt_of_lt_of_le (by simp [F, T, S]) (inc'.monotone (Nat.zero_le i))
  have left : ∀ i, F a b r i ≤ F c b (ε * t) i ∧
      F a b r (i + 1) - F a b r i ≤ F c b (ε * t) (i + 1) - F c b (ε * t) i := by
    intro i
    induction i with
    | zero =>
      simp only [F, T, S]
      constructor <;> linarith only [mul_le_mul_of_nonneg_left etp hb.le]
    | succ i ih =>
      have j : F a b r (i + 1) ≤ F c b (ε * t) (i + 1) := by omega
      refine ⟨j, ?_⟩
      rw [F_step, F_step c]
      linarith only [ih.2, mul_le_mul (mul_le_mul_of_nonneg_right (show a ≤ c by omega) hb.le)
        j (f (i + 1)).le (mul_pos hc hb).le]
  have hl : ∀ i, (4 * a * b + 1) * F a b r (i + 1) ≤ F a b r (i + 2) := by
    intro i
    rw [F_step]
    linarith only [inc (show i < i + 1 by omega)]
  have cub : 4 * c * b + 2 ≤ (4 * a * b + 1) ^ 3 := by
    have h1 : 4 * c * b ≤ 16 * (m : ℤ) ^ 2 * b ^ 2 := by
      have := mul_le_mul_of_nonneg_right low (show 0 ≤ 4 * b by positivity)
      linarith only [this]
    have h2 : 16 * (m : ℤ) ^ 2 * b ^ 2 ≤ 16 * b ^ 3 := by
      have := mul_le_mul_of_nonneg_right bm2 (show 0 ≤ 16 * b ^ 2 by positivity)
      linarith only [this]
    have h3 : (4 * b + 1) ^ 3 ≤ (4 * a * b + 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith only [ha, hb]) 3
    have h4 : 16 * b ^ 3 + 2 ≤ (4 * b + 1) ^ 3 := by nlinarith only [hb, show 0 ≤ b ^ 2 by positivity]
    linarith only [h1, h2, h3, h4]
  have right : ∀ i, F c b (ε * t) i ≤ F a b r (3 * i) := by
    intro i
    induction i with
    | zero => simp [F, T, S]
    | succ i ih =>
      have h3 : 3 * (i + 1) = 3 * i + 3 := by omega
      rw [h3]
      cases i with
      | zero =>
        have hF1 : 1 ≤ F a b r 1 := by
          have := (inc (show 0 < 1 by decide))
          simp only [F, T, S] at this ⊢; omega
        have hstep1 := hl 0
        have hstep2 := hl 1
        have hF3 : (4 * a * b + 1) ^ 2 * F a b r 1 ≤ F a b r 3 := by
          have h0 : 0 ≤ 4 * a * b + 1 := by positivity
          have := mul_le_mul_of_nonneg_left hstep1 h0
          nlinarith only [this, hstep2]
        have hF1_ge : 4 * a * b + 1 ≤ F a b r 1 := by
          simp only [F, T, S]
          have ar : a < r := by nlinarith only [er, mul_lt_mul_of_pos_left ab ha, hr, ha]
          nlinarith only [ar, hb]
        have hF3_ge : (4 * a * b + 1) ^ 3 ≤ F a b r 3 := by
          have h0 : 0 ≤ (4 * a * b + 1) ^ 2 := sq_nonneg _
          have := mul_le_mul_of_nonneg_left hF1_ge h0
          nlinarith only [this, hF3]
        have hFc1 : F c b (ε * t) 1 ≤ 4 * c * b + 2 := by
          simp only [F, T, S]
          have := mul_le_mul_of_nonneg_left etu (show 0 ≤ 2 * b by positivity)
          linarith only [this]
        exact hFc1.trans (cub.trans hF3_ge)
      | succ i =>
        rw [F_step c]
        have h1 : (4 * c * b + 2) * F c b (ε * t) (i + 1) - F c b (ε * t) i ≤
            (4 * c * b + 2) * F c b (ε * t) (i + 1) := by
          linarith only [g i]
        have h2 : (4 * c * b + 2) * F c b (ε * t) (i + 1) ≤ (4 * a * b + 1) ^ 3 * F a b r (3 * (i + 1)) := by
          exact mul_le_mul cub ih (g (i + 1)).le (by positivity)
        have hidx : 3 * (i + 1) = (3 * i + 2) + 1 := by omega
        have s1 := hl (3 * i + 2)
        have s2 := hl (3 * i + 3)
        have s3 := hl (3 * i + 4)
        have h0 : 0 ≤ 4 * a * b + 1 := by positivity
        have h02 : 0 ≤ (4 * a * b + 1) ^ 2 := sq_nonneg _
        have hchain : (4 * a * b + 1) ^ 3 * F a b r (3 * (i + 1)) ≤ F a b r (3 * (i + 1) + 3) := by
          rw [show 3 * (i + 1) + 3 = (3 * i + 4) + 2 by omega]
          rw [hidx]
          have t1 := mul_le_mul_of_nonneg_left s1 h02
          have t2 := mul_le_mul_of_nonneg_left s2 h0
          nlinarith only [t1, t2, s3]
        exact h1.trans (h2.trans hchain)
  exact ⟨inc.le_iff_le.mp ((left m).1.trans_eq same),
         inc.le_iff_le.mp (same ▸ right m : F a b r l ≤ F a b r (3 * m))⟩

private lemma irregular_aux {a b c r s t : ℤ}
    (ha : 0 < a) (ab : a < b) (cg : a + b < c)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (et : t ^ 2 = b * c + 1)
    (irr : c ≠ a + b + 2 * r) :
    ∃ e u : ℤ, 0 < e ∧ 1 < u ∧ u ^ 2 = a * e + 1 ∧ 4 * a * b * e < c ∧
      2 * u * t = c + b - a - e := by
  have hb : 0 < b := ha.trans ab
  have hc : 0 < c := by omega
  let e := a + b + c + 2 * a * b * c - 2 * r * s * t
  have good : c * e + 1 = (r * c - s * t) ^ 2 := by
    unfold e; rw [sub_sq, mul_pow, mul_pow, er, es, et]; ring
  have nn : 0 ≤ e := by
    by_contra! h
    nlinarith only [good, sq_nonneg (r * c - s * t),
      mul_le_mul_of_nonneg_left (show e ≤ -1 by omega) hc.le, show 1 < c by omega]
  have ident : e * (a + b + c + 2 * a * b * c + 2 * r * s * t) = (c - a - b) ^ 2 - 4 * r ^ 2 := by
    unfold e; rw [mul_comm, ← sq_sub_sq, mul_pow (2 * r * s), mul_pow (2 * r), mul_pow 2, er, es, et]; ring
  have he : 0 < e := by
    rcases nn.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, zero_mul] at ident
      have hfac : (c - a - b - 2 * r) * (c - a - b + 2 * r) = 0 := by linarith only [ident]
      rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega
    · exact hpos
  have g : a * b * c < r * s * t := by
    have hsq : (a * b * c) ^ 2 < (r * s * t) ^ 2 := by
      calc (a * b * c) ^ 2 = (a * b) * (a * c) * (b * c) := by ring
        _ < r ^ 2 * s ^ 2 * t ^ 2 := by rw [er, es, et]; gcongr <;> nlinarith
        _ = (r * s * t) ^ 2 := by ring
    exact lt_of_not_ge (fun w => (not_le_of_gt hsq) (pow_le_pow_left₀ (by positivity) w 2))
  have small : (c - a - b) ^ 2 < c * (c - a - b) := by
    rw [pow_two]; exact mul_lt_mul_of_pos_right (by omega) (by omega)
  have gap : 4 * a * b * e < c := by
    apply lt_of_mul_lt_mul_left _ hc.le
    nlinarith only [ident, small, mul_lt_mul_of_pos_right g he,
      mul_pos (show 0 < a + b + c by omega) he, mul_pos ha hc, mul_pos hb hc, sq_nonneg r]
  have ep : e = a + b - c + 2 * r * (r * c - s * t) := by
    unfold e; linear_combination -2 * c * er
  let u := r * s - a * t
  have ut : 2 * u * t = c + b - a - e := by
    unfold u; linear_combination ep + 2 * c * er - 2 * a * et
  have ec : e < c := by
    nlinarith only [gap, mul_le_mul_of_nonneg_right (show 1 ≤ 4 * a * b by nlinarith only [mul_pos ha hb]) he.le]
  have up : 0 < u := by
    by_contra! h
    nlinarith only [ut, ec, ab, mul_nonpos_of_nonpos_of_nonneg h ht.le]
  have eu : u ^ 2 = a * e + 1 := by
    unfold u; linear_combination s ^ 2 * er + (a * b + 1) * es + a ^ 2 * et - 2 * a * c * er - a * ep
  have du : 1 < u := by nlinarith only [eu, up, mul_pos ha he]
  exact ⟨e, u, he, du, eu, gap, ut⟩

set_option maxHeartbeats 600000 in
private lemma trace_bound {a b c r s t e u ε m n l : ℤ}
    (ha : 0 < a) (ab : a < b) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (he : 0 < e) (du : 1 < u)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (et : t ^ 2 = b * c + 1)
    (eu : u ^ 2 = a * e + 1) (ut : 2 * u * t = c + b - a - e) (gap : 4 * a * b * e < c)
    (hm : 3 ≤ m) (mn : m < n) (nm : n < 2 * m) (ml : m ≤ l) (lm : l ≤ 3 * m)
    (low : c ≤ 4 * m ^ 2 * b) (eps : ε = 1 ∨ ε = -1)
    (dv : c ∣ (n ^ 2 * a - m ^ 2 * b) * ε + n * s - m * t)
    (other : b ∣ m ^ 2 * c + m * (ε * t) - l ^ 2 * a - l * r) :
    b < 64 * m ^ 6 := by
  by_contra! bge
  have hb : 0 < b := ha.trans ab
  have pm : 0 < m := by omega
  have pn : 0 < n := by omega
  have pl : 0 < l := by omega
  have ae_lt : a * e < m ^ 2 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 4 * b by positivity)
    linarith only [gap, low]
  have ae_ge3 : 3 ≤ a * e := by nlinarith only [eu, du]
  have c12 : 12 * b < c := by
    nlinarith only [gap, mul_le_mul_of_nonneg_right ae_ge3 (show 0 ≤ 4 * b by positivity)]
  have hc : 0 < c := by omega
  have a_add_e : a + e ≤ m ^ 2 := by
    nlinarith only [ae_lt, mul_nonneg (show 0 ≤ a - 1 by omega) (show 0 ≤ e - 1 by omega)]
  have a_lt : a < m ^ 2 := by nlinarith only [ae_lt, he]
  have e_lt : e < m ^ 2 := by nlinarith only [ae_lt, ha]
  have u_le : u ≤ m := by nlinarith only [eu, ae_lt, du, pm]
  have eps2 : ε ^ 2 = 1 := by rcases eps with rfl | rfl <;> norm_num
  obtain ⟨k0, hk0⟩ := dv
  obtain ⟨j, hj⟩ := other
  let k := ε * k0
  have hkc : k * c = n ^ 2 * a + ε * n * s - m ^ 2 * b - ε * m * t := by
    unfold k
    have h1 := congrArg (ε * ·) hk0
    linear_combination -h1 + (n ^ 2 * a - m ^ 2 * b) * eps2
  have hjb : j * b = m ^ 2 * c + ε * m * t - l ^ 2 * a - l * r := by linarith only [hj]
  let Z := j - k - m ^ 2 * (4 * u ^ 2 - 2) - 2 * ε * u * m
  let RHS := m ^ 2 * (2 * (a + e) * (c + b) - (a - e) ^ 2 + 4) + ε * m * ((a + e) * t + 2 * u)
             - l ^ 2 * a * c - l * r * c - n ^ 2 * a * b - ε * n * s * b
  have htrace : b * c * Z = RHS := by
    unfold Z RHS
    have hcb : c ^ 2 + b ^ 2 - (4 * u ^ 2 - 2) * b * c = 2 * (a + e) * (c + b) - (a - e) ^ 2 + 4 := by
      have hsq : (c + b - a - e) ^ 2 = (2 * u * t) ^ 2 := by rw [ut]
      linear_combination hsq + 4 * u ^ 2 * et + 4 * eu
    have htc : t * (c + b) - 2 * u * b * c = (a + e) * t + 2 * u := by
      linear_combination -t * ut + 2 * u * et
    linear_combination c * hjb - b * hkc + m ^ 2 * hcb + ε * m * htc
  have m3_le_m4 : 3 * m ^ 3 ≤ m ^ 4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ m ^ 3 by positivity)]
  have m2_le_m4 : 9 * m ^ 2 ≤ m ^ 4 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 9 ≤ m ^ 2 by nlinarith only [hm]) (sq_nonneg m)]
  have m4_le_m6 : 9 * m ^ 4 ≤ m ^ 6 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 9 ≤ m ^ 2 by nlinarith only [hm]) (show 0 ≤ m ^ 4 by positivity)]
  have r_gt : 8 * m ^ 3 < r := by
    have hsq : (8 * m ^ 3) ^ 2 < r ^ 2 := by
      have hab_ge : b ≤ a * b := by nlinarith only [ha, hb]
      nlinarith only [er, hab_ge, bge]
    by_contra! h
    exact (not_le_of_gt hsq) (pow_le_pow_left₀ hr.le h 2)
  have r_ub : r ^ 2 ≤ m ^ 2 * b := by
    have : a * b + 1 ≤ m ^ 2 * b := by nlinarith only [a_lt, hb]
    linarith only [er, this]
  have tc3 : 3 * t < c := by
    have hsq : (3 * t) ^ 2 < c ^ 2 := by
      have hm6 : 1 ≤ m ^ 6 := one_le_pow₀ (by omega)
      have hb2 : 2 ≤ b := by nlinarith only [bge, hm6]
      have h1 : 9 * (b * c + 1) < 12 * b * c := by nlinarith only [hb, c12, hb2]
      nlinarith only [et, h1, mul_lt_mul_of_pos_right c12 hc]
    by_contra! h
    exact (not_le_of_gt hsq) (pow_le_pow_left₀ hc.le h 2)
  have sb3 : 3 * s * b < r * c := by
    have hsq : (3 * s * b) ^ 2 < (r * c) ^ 2 := by
      have h1 : 9 * (a * c + 1) * b ^ 2 < 12 * (a * b + 1) * b * c := by
        have hbc : b < c := by omega
        nlinarith only [mul_pos ha (mul_pos (sq_pos_of_pos hb) hc),
          mul_lt_mul_of_pos_left hbc hb]
      have h2 : 12 * (a * b + 1) * b * c < (a * b + 1) * c ^ 2 := by
        have := mul_lt_mul_of_pos_right c12 (mul_pos (show 0 < a * b + 1 by positivity) hc)
        linarith only [this]
      calc (3 * s * b) ^ 2 = 9 * s ^ 2 * b ^ 2 := by ring
        _ = 9 * (a * c + 1) * b ^ 2 := by rw [es]
        _ < (a * b + 1) * c ^ 2 := h1.trans h2
        _ = r ^ 2 * c ^ 2 := by rw [er]
        _ = (r * c) ^ 2 := by ring
    by_contra! h
    exact (not_le_of_gt hsq) (pow_le_pow_left₀ (by positivity) h 2)
  have hlt0 : RHS < 0 := by
    have t1 : 24 * m ^ 2 * (a + e) * (c + b) < 26 * m ^ 4 * c := by
      have h1 : 24 * m ^ 2 * (a + e) ≤ 24 * m ^ 4 := by
        nlinarith only [mul_le_mul_of_nonneg_left a_add_e (show 0 ≤ 24 * m ^ 2 by positivity)]
      have h2 : 24 * m ^ 2 * (a + e) * (c + b) ≤ 24 * m ^ 4 * (c + b) :=
        mul_le_mul_of_nonneg_right h1 (by omega)
      have h3 : 24 * m ^ 4 * b < 2 * m ^ 4 * c := by
        have := mul_lt_mul_of_pos_left c12 (show 0 < 2 * m ^ 4 by positivity)
        linarith only [this]
      linarith only [h2, h3]
    have t2 : 48 * m ^ 2 < m ^ 4 * c := by
      have hc48 : 48 < c := by
        have hm6 : 1 ≤ m ^ 6 := one_le_pow₀ (by omega)
        have : 64 ≤ b := by nlinarith only [bge, hm6]
        omega
      nlinarith only [m2_le_m4, hc48, show 0 < m ^ 2 by positivity]
    have t3 : 12 * m * ((a + e) * t + 2 * u) < 5 * m ^ 4 * c := by
      have h1 : 12 * m * (a + e) * t ≤ 12 * m ^ 3 * t := by
        have h1' : 12 * m * (a + e) ≤ 12 * m ^ 3 := by
          nlinarith only [mul_le_mul_of_nonneg_left a_add_e (show 0 ≤ 12 * m by positivity)]
        exact mul_le_mul_of_nonneg_right h1' ht.le
      have h2 : 12 * m ^ 3 * t < 4 * m ^ 3 * c := by
        have := mul_lt_mul_of_pos_left tc3 (show 0 < 4 * m ^ 3 by positivity)
        linarith only [this]
      have h3 : 4 * m ^ 3 * c ≤ 4 * m ^ 4 * c := by
        nlinarith only [m3_le_m4, hc, show 0 < m ^ 3 * c by positivity]
      have h4 : 24 * m * u ≤ 24 * m ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_left u_le (show 0 ≤ 24 * m by positivity)]
      nlinarith only [h1, h2, h3, h4, t2]
    have t4 : 12 * n * s * b < 8 * m * r * c := by
      have h1 : 12 * n * s * b < 24 * m * s * b := by
        have := mul_lt_mul_of_pos_right nm (show 0 < 12 * s * b by positivity)
        linarith only [this]
      have h2 : 24 * m * s * b < 8 * m * r * c := by
        have := mul_lt_mul_of_pos_left sb3 (show 0 < 8 * m by positivity)
        linarith only [this]
      linarith only [h1, h2]
    have t5 : 12 * m * r * c ≤ 12 * l * r * c := by
      have := mul_le_mul_of_nonneg_right ml (show 0 ≤ 12 * r * c by positivity)
      linarith only [this]
    have t6 : 31 * m ^ 4 * c < 4 * m * r * c := by
      have h1 : 31 * m ^ 3 < 4 * r := by linarith only [r_gt, show 0 < m ^ 3 by positivity]
      have := mul_lt_mul_of_pos_right h1 (mul_pos pm hc)
      linarith only [this]
    have hε1 : ε * (12 * m * ((a + e) * t + 2 * u)) ≤ 12 * m * ((a + e) * t + 2 * u) := by
      rcases eps with rfl | rfl
      · simp
      · simp; positivity
    have hε2 : -(ε * (12 * n * s * b)) ≤ 12 * n * s * b := by
      rcases eps with rfl | rfl
      · simp; positivity
      · simp
    have h12 : 12 * RHS < 0 := by
      unfold RHS
      nlinarith only [t1, t2, t3, t4, t5, t6, hε1, hε2,
        show 0 ≤ 12 * m ^ 2 * (a - e) ^ 2 by positivity,
        show 0 ≤ 12 * l ^ 2 * a * c by positivity,
        show 0 ≤ 12 * n ^ 2 * a * b by positivity]
    omega
  have hgt_neg : -b * c < RHS := by
    have s1 : 12 * m ^ 2 * (a - e) ^ 2 < b * c := by
      have h1 : (a - e) ^ 2 ≤ m ^ 4 := by
        have : -m ^ 2 ≤ a - e ∧ a - e ≤ m ^ 2 := by omega
        nlinarith only [this]
      have h2 : 12 * m ^ 2 * (a - e) ^ 2 ≤ 12 * m ^ 6 := by
        nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * m ^ 2 by positivity)]
      have h3 : 12 * m ^ 6 < b := by nlinarith only [bge, show 0 < m ^ 6 by positivity]
      nlinarith only [h2, h3, mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) hb.le]
    have s2 : 12 * m * ((a + e) * t + 2 * u) < b * c := by
      have h1 : 12 * m * (a + e) * t ≤ 12 * m ^ 3 * t := by
        have h1' : 12 * m * (a + e) ≤ 12 * m ^ 3 := by
          nlinarith only [mul_le_mul_of_nonneg_left a_add_e (show 0 ≤ 12 * m by positivity)]
        exact mul_le_mul_of_nonneg_right h1' ht.le
      have h2 : 12 * m ^ 3 * t < 4 * m ^ 3 * c := by
        have := mul_lt_mul_of_pos_left tc3 (show 0 < 4 * m ^ 3 by positivity); linarith only [this]
      have h3 : 24 * m * u ≤ 24 * m ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_left u_le (show 0 ≤ 24 * m by positivity)]
      have h4 : 4 * m ^ 3 * c + 24 * m ^ 2 < b * c := by
        have hm3 : 4 * m ^ 3 + 24 * m ^ 2 < 64 * m ^ 6 := by
          nlinarith only [m3_le_m4, m2_le_m4, m4_le_m6, show 0 < m ^ 2 by positivity,
            show 0 < m ^ 3 by positivity, show 0 < m ^ 4 by positivity]
        nlinarith only [hm3, bge, hc, show 1 ≤ c by omega]
      linarith only [h1, h2, h3, h4]
    have s3 : 12 * l ^ 2 * a * c < b * c := by
      have h1 : l ^ 2 ≤ 9 * m ^ 2 := by nlinarith only [lm, pl]
      have h2 : 12 * l ^ 2 * a ≤ 108 * m ^ 4 := by
        have := mul_le_mul h1 a_lt.le ha.le (by positivity)
        linarith only [this]
      have h3 : 108 * m ^ 4 < b := by
        nlinarith only [m4_le_m6, bge, show 0 < m ^ 4 by positivity]
      exact mul_lt_mul_of_pos_right (lt_of_le_of_lt h2 h3) hc
    have s4 : 4 * l * r < b := by
      have hsq : (4 * l * r) ^ 2 < b ^ 2 := by
        have h1 : (4 * l) ^ 2 ≤ 144 * m ^ 2 := by nlinarith only [lm, pl]
        have h2 : (4 * l * r) ^ 2 ≤ 144 * m ^ 4 * b := by
          have := mul_le_mul h1 r_ub (sq_nonneg r) (by positivity)
          linarith only [this]
        have h3 : 144 * m ^ 4 < b := by
          nlinarith only [m4_le_m6, bge, show 0 < m ^ 4 by positivity]
        nlinarith only [h2, mul_lt_mul_of_pos_right h3 hb]
      by_contra! h
      exact (not_le_of_gt hsq) (pow_le_pow_left₀ hb.le h 2)
    have s4c : 12 * l * r * c < 3 * b * c := by
      have := mul_lt_mul_of_pos_right s4 (show 0 < 3 * c by positivity)
      linarith only [this]
    have s5 : 12 * n ^ 2 * a * b < b * c := by
      have h1 : n ^ 2 ≤ 4 * m ^ 2 := by nlinarith only [nm, pn]
      have h2 : 12 * n ^ 2 * a ≤ 48 * m ^ 4 := by
        have := mul_le_mul h1 a_lt.le ha.le (by positivity)
        linarith only [this]
      have h3 : 48 * m ^ 4 < c := by
        nlinarith only [m4_le_m6, bge, c12, show 0 < m ^ 4 by positivity]
      have := mul_lt_mul_of_pos_right (lt_of_le_of_lt h2 h3) hb
      linarith only [this]
    have s6 : 12 * n * s * b < 3 * b * c := by
      have h1 : 12 * n * s * b < 24 * m * s * b := by
        have := mul_lt_mul_of_pos_right nm (show 0 < 12 * s * b by positivity); linarith only [this]
      have h2 : 24 * m * s * b < 8 * m * r * c := by
        have := mul_lt_mul_of_pos_left sb3 (show 0 < 8 * m by positivity); linarith only [this]
      have h3 : 8 * m * r * c ≤ 12 * l * r * c := by
        have := mul_le_mul_of_nonneg_right (show 8 * m ≤ 12 * l by omega) (show 0 ≤ r * c by positivity)
        linarith only [this]
      linarith only [h1, h2, h3, s4c]
    have hε1 : -(12 * m * ((a + e) * t + 2 * u)) ≤ ε * (12 * m * ((a + e) * t + 2 * u)) := by
      rcases eps with rfl | rfl
      · simp; positivity
      · simp
    have hε2 : -(12 * n * s * b) ≤ -(ε * (12 * n * s * b)) := by
      rcases eps with rfl | rfl
      · simp
      · simp; positivity
    have h12 : -12 * b * c < 12 * RHS := by
      unfold RHS
      nlinarith only [s1, s2, s3, s4c, s5, s6, hε1, hε2,
        show 0 < 24 * m ^ 2 * (a + e) * (c + b) by positivity,
        show 0 < 48 * m ^ 2 by positivity, mul_pos hb hc]
    linarith only [h12]
  have hbc : 0 < b * c := mul_pos hb hc
  have hZ1 : Z < 0 := by
    by_contra! h
    nlinarith only [htrace, hlt0, mul_nonneg hbc.le h]
  have hZ2 : -1 < Z := by
    by_contra! h
    have : b * c * Z ≤ -b * c := by nlinarith only [mul_le_mul_of_nonneg_left h hbc.le]
    linarith only [htrace, hgt_neg, this]
  omega

/-- Main theorem: any irregular Diophantine triple with unit-seed recurrence collision `P n = Q m`
(`3 ≤ m < n < 2 * m`, `c ≤ 4 * m^2 * b`) satisfies `b < 64 * m^6` and `c < (2 * m)^8`. -/
theorem unit_small_bound
    (a b c r s t ε : ℤ) (P Q : ℕ → ℤ) (n m : ℕ)
    (ha : 0 < a) (ab : a < b) (cg : a + b < c)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (et : t ^ 2 = b * c + 1)
    (irr : c ≠ a + b + 2 * r)
    (hm : 3 ≤ m) (mn : m < n) (nm : n < 2 * m)
    (low : c ≤ 4 * (m : ℤ) ^ 2 * b)
    (eps : ε = 1 ∨ ε = -1)
    (dv : c ∣ ((n : ℤ) ^ 2 * a - (m : ℤ) ^ 2 * b) * ε + (n : ℤ) * s - (m : ℤ) * t)
    (hP0 : P 0 = ε) (hP1 : P 1 = (2 * a * c + 1) * ε + 2 * c * s)
    (hPstep : ∀ i, P (i + 2) = 2 * (2 * a * c + 1) * P (i + 1) - P i)
    (hQ0 : Q 0 = ε) (hQ1 : Q 1 = (2 * b * c + 1) * ε + 2 * c * t)
    (hQstep : ∀ i, Q (i + 2) = 2 * (2 * b * c + 1) * Q (i + 1) - Q i)
    (hit : P n = Q m) :
    b < 64 * (m : ℤ) ^ 6 ∧ c < (2 * (m : ℤ)) ^ 8 := by
  have hb : 0 < b := ha.trans ab
  have pm : 0 < (m : ℤ) := by omega
  have hb_bound : b < 64 * (m : ℤ) ^ 6 := by
    by_cases hbm2 : b < (m : ℤ) ^ 2
    · have hm4 : 1 ≤ (m : ℤ) ^ 4 := one_le_pow₀ (by omega)
      nlinarith only [hbm2, mul_le_mul_of_nonneg_left hm4 (sq_nonneg (m : ℤ)), show 0 < (m : ℤ) ^ 2 by positivity]
    · have bm2 : (m : ℤ) ^ 2 ≤ b := le_of_not_gt hbm2
      obtain ⟨e, u, he, du, eu, gap, ut⟩ := irregular_aux ha ab cg hr hs ht er es et irr
      have ae_ge3 : 3 ≤ a * e := by nlinarith only [eu, du]
      have c12 : 12 * b < c := by
        nlinarith only [gap, mul_le_mul_of_nonneg_right ae_ge3 (show 0 ≤ 4 * b by positivity)]
      obtain ⟨l, same⟩ := projection ha ab (by omega) hr er es et eps hP0 hP1 hPstep hQ0 hQ1 hQstep hit
      obtain ⟨ml, lm⟩ := compare_unit ha ab hr ht er et c12 low bm2 eps same
      have other : b ∣ (m : ℤ) ^ 2 * c + (m : ℤ) * (ε * t) - (l : ℤ) ^ 2 * a - (l : ℤ) * r := by
        obtain ⟨i, j, e1, f1⟩ := congruences c b m
        obtain ⟨k, u1, g1, w1⟩ := congruences a b l
        unfold F at same
        rw [e1, f1, g1, w1] at same
        refine ⟨k - i + u1 * r - j * (ε * t), ?_⟩
        apply mul_left_cancel₀ (show 2 * b ≠ 0 by omega)
        linear_combination same
      exact trace_bound ha ab hr hs ht he du er es et eu ut gap (by omega) (by omega) (by omega)
        (by omega) (by omega) low eps dv other
  refine ⟨hb_bound, ?_⟩
  have h1 : 4 * (m : ℤ) ^ 2 * b < 4 * (m : ℤ) ^ 2 * (64 * (m : ℤ) ^ 6) :=
    mul_lt_mul_of_pos_left hb_bound (by positivity)
  have h2 : 4 * (m : ℤ) ^ 2 * (64 * (m : ℤ) ^ 6) = (2 * (m : ℤ)) ^ 8 := by ring
  linarith only [low, h1, h2]

end QuadUnitSmall


theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := QuadUnitSmall.unit_small_bound
