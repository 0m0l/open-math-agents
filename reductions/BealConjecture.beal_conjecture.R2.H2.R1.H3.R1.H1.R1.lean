import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H2.R1.H3.R1.H1.R1 of step BealConjecture.beal_conjecture.R2.H2.R1.H3.R1.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room Cubic-Field `ℤ[∛2]` 23rd-Power Descent Reduction of
`BealConjecture.beal_conjecture.R2.H2.R1.H3.R1.H1` (Even-`t` branch of
`2 * (2 ^ (3 * t)) ^ 23 + Y ^ 23 ≠ Z ^ 3`).

Proves unconditionally inside `main`:
1. Constructs `ℤ[∛2]` (`θ ^ 3 = 2`) as a `EuclideanDomain` via balanced rounding and the
   normalized 3-shift real-box norm bound `c2_ebox`.
2. Classifies all units `w ∈ ℤ[∛2]ˣ` modulo 23rd powers (`w = (∛2 - 1) ^ r * v ^ 23`, `r < 23`)
   via the real embedding `σ(a, b, c) = a + b * 2^(1/3) + c * 2^(2/3)` and `einv = eps^22 * einv^23`.
3. Proves `IsCoprime γ γ.adj` for `γ = Z - 2^(23*t) * ∛2` via the exact Bézout identity
   `⟨2*Z, 2^(23*t), 0⟩ * γ + γ.adj = 3 * Z ^ 2`, extracts `γ = eps ^ r * β ^ 23` with
   `β.norm = Y`, and transports the identity to the regular `Matrix (Fin 3) (Fin 3) ℤ` representation.
4. Splits cleanly along the mod-9 dichotomy:
   * `H1`: `Z % 3 = 0 ∧ Y % 9 = 4` + full `ℤ[∛2]` 23rd-power matrix factorization.
   * `H2`: `Z % 3 = 1 ∧ Y % 9 = 8` + full `ℤ[∛2]` 23rd-power matrix factorization.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1_H1_R1

/-- Even-`t` branch, mod-9 class `Z % 3 = 0 ∧ Y % 9 = 4`, reduced unconditionally via `ℤ[∛2]`
23rd-power factorization to the regular `3 × 3` matrix equation over `ℤ`. -/
def H1 : Prop :=
  ∀ Y Z : ℤ, ∀ t r : ℕ, ∀ u v w : ℤ,
    0 < t → Even t → Odd Y → Odd Z → IsCoprime Y Z →
    ¬ (3 : ℤ) ∣ Y → 5 ≤ Y.natAbs → 3 ≤ Z.natAbs →
    Z % 3 = 0 → Y % 9 = 4 →
    (Z ^ 3 % 47 = 1 ∨ Z ^ 3 % 47 = 2 ∨ Z ^ 3 % 47 = 3) →
    (Z % 47 = 1 ∨ Z % 47 = 21 ∨ Z % 47 = 28) →
    (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 → Z % 16 = Y % 16 → Z % 8 = Y % 8 →
    r < 23 → u ^ 3 + 2 * v ^ 3 + 4 * w ^ 3 - 6 * u * v * w = Y →
    !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
       -((2 : ℤ) ^ (23 * t)), Z, 0;
       0, -((2 : ℤ) ^ (23 * t)), Z] ≠
      !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] ^ r *
      !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23

/-- Even-`t` branch, mod-9 class `Z % 3 = 1 ∧ Y % 9 = 8`, reduced unconditionally via `ℤ[∛2]`
23rd-power factorization to the regular `3 × 3` matrix equation over `ℤ`. -/
def H2 : Prop :=
  ∀ Y Z : ℤ, ∀ t r : ℕ, ∀ u v w : ℤ,
    0 < t → Even t → Odd Y → Odd Z → IsCoprime Y Z →
    ¬ (3 : ℤ) ∣ Y → 5 ≤ Y.natAbs → 3 ≤ Z.natAbs →
    Z % 3 = 1 → Y % 9 = 8 →
    (Z ^ 3 % 47 = 1 ∨ Z ^ 3 % 47 = 2 ∨ Z ^ 3 % 47 = 3) →
    (Z % 47 = 1 ∨ Z % 47 = 21 ∨ Z % 47 = 28) →
    (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 → Z % 16 = Y % 16 → Z % 8 = Y % 8 →
    r < 23 → u ^ 3 + 2 * v ^ 3 + 4 * w ^ 3 - 6 * u * v * w = Y →
    !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
       -((2 : ℤ) ^ (23 * t)), Z, 0;
       0, -((2 : ℤ) ^ (23 * t)), Z] ≠
      !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] ^ r *
      !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23

section Helpers

private structure C2 where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

private theorem C2.ext {x y : C2} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp only at ha hb hc; rw [ha, hb, hc]

private instance : Zero C2 := ⟨⟨0, 0, 0⟩⟩
private instance : One C2 := ⟨⟨1, 0, 0⟩⟩
private instance : Add C2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
private instance : Neg C2 := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
private instance : Mul C2 :=
  ⟨fun x y => ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
               x.a * y.b + x.b * y.a + 2 * x.c * y.c,
               x.a * y.c + x.b * y.b + x.c * y.a⟩⟩

private theorem c2_z : (0 : C2) = ⟨0, 0, 0⟩ := rfl
private theorem c2_o : (1 : C2) = ⟨1, 0, 0⟩ := rfl
private theorem c2_a (x y : C2) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩ := rfl
private theorem c2_n (x : C2) : -x = ⟨-x.a, -x.b, -x.c⟩ := rfl
private theorem c2_m (x y : C2) : x * y =
    ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
     x.a * y.b + x.b * y.a + 2 * x.c * y.c,
     x.a * y.c + x.b * y.b + x.c * y.a⟩ := rfl

private instance : CommRing C2 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by simp only [c2_a, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  zero_add := fun ⟨_, _, _⟩ => by simp [c2_z, c2_a]
  add_zero := fun ⟨_, _, _⟩ => by simp [c2_z, c2_a]
  neg_add_cancel _ := by simp only [c2_z, c2_a, c2_n, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  add_comm _ _ := by simp only [c2_a, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  left_distrib _ _ _ := by simp only [c2_a, c2_m, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  right_distrib _ _ _ := by simp only [c2_a, c2_m, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  zero_mul _ := by simp only [c2_z, c2_m, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  mul_zero _ := by simp only [c2_z, c2_m, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  mul_assoc _ _ _ := by simp only [c2_m, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  one_mul := fun ⟨_, _, _⟩ => by simp [c2_o, c2_m]
  mul_one := fun ⟨_, _, _⟩ => by simp [c2_o, c2_m]
  mul_comm _ _ := by simp only [c2_m, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩

private instance : Nontrivial C2 := ⟨⟨0, 1, by decide⟩⟩

private theorem c2_s (x y : C2) : x - y = ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩ := by
  rw [sub_eq_add_neg, c2_a, c2_n]; exact C2.ext (by ring) (by ring) (by ring)

private def C2.ofInt (n : ℤ) : C2 := ⟨n, 0, 0⟩
private def C2.norm (x : C2) : ℤ := x.a ^ 3 + 2 * x.b ^ 3 + 4 * x.c ^ 3 - 6 * x.a * x.b * x.c
private def C2.adj (x : C2) : C2 :=
  ⟨x.a ^ 2 - 2 * x.b * x.c, 2 * x.c ^ 2 - x.a * x.b, x.b ^ 2 - x.a * x.c⟩
private def nr (x y z : ℝ) : ℝ := x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z

private theorem c2_nm (x y : C2) : (x * y).norm = x.norm * y.norm := by rw [c2_m]; dsimp [C2.norm]; ring
private theorem c2_na (x : C2) : x.adj.norm = x.norm ^ 2 := by dsimp [C2.norm, C2.adj]; ring
private theorem c2_ma (x : C2) : x * x.adj = C2.ofInt x.norm := by
  rw [c2_m]; dsimp [C2.adj, C2.ofInt, C2.norm]; exact C2.ext (by ring) (by ring) (by ring)

private theorem c2_nz (x : C2) : x.norm = 0 ↔ x = 0 := by
  have st : ∀ p q r : ℤ, p ^ 3 + 2 * q ^ 3 + 4 * r ^ 3 - 6 * p * q * r = 0 →
      ∃ p', p = 2 * p' ∧ q ^ 3 + 2 * r ^ 3 + 4 * p' ^ 3 - 6 * q * r * p' = 0 := fun p q r h0 => by
    have h2p3 : (2 : ℤ) ∣ p ^ 3 := ⟨-(q ^ 3 + 2 * r ^ 3 - 3 * p * q * r), by linear_combination h0⟩
    obtain ⟨p', rfl⟩ := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2p3
    refine ⟨p', rfl, ?_⟩
    have h1 : 2 * (q ^ 3 + 2 * r ^ 3 + 4 * p' ^ 3 - 6 * q * r * p') = 0 := by linear_combination h0
    linarith
  have aux : ∀ n : ℕ, ∀ a b c : ℤ, a.natAbs + b.natAbs + c.natAbs = n →
      a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b c hs h0
      by_cases hz : a = 0 ∧ b = 0 ∧ c = 0
      · exact hz
      · obtain ⟨a', rfl, h1⟩ := st a b c h0; obtain ⟨b', rfl, h2⟩ := st b c a' h1
        obtain ⟨c', rfl, h3⟩ := st c a' b' h2
        obtain ⟨ha', hb', hc'⟩ := ih _ (by omega) a' b' c' rfl h3
        exact ⟨by rw [ha']; rfl, by rw [hb']; rfl, by rw [hc']; rfl⟩
  exact ⟨fun h => by obtain ⟨ha, hb, hc⟩ := aux _ x.a x.b x.c rfl h; exact C2.ext ha hb hc, by rintro rfl; rfl⟩

private instance : NoZeroDivisors C2 where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have hn : x.norm * y.norm = 0 := by rw [← c2_nm, h]; rfl
    rcases mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((c2_nz x).mp hx)
    · exact Or.inr ((c2_nz y).mp hy)

private instance : IsDomain C2 := NoZeroDivisors.to_isDomain C2

private theorem c2_ebox {x y z : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hz : |z| ≤ 1 / 2) :
    ∃ d : ℤ, |nr (x + d) y z| < 1 := by
  have half : ∀ {x y z : ℝ}, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 → |z| ≤ 1 / 2 → 1 ≤ nr x y z →
      ∃ d : ℤ, |nr (x + d) y z| < 1 := by
    intro x y z hx hy hz hN
    rw [abs_le] at hx hy hz; dsimp only [nr] at hN
    have hc : ∀ r : ℝ, r ≤ 1 / 2 → r ^ 3 ≤ 1 / 8 := fun r hr => by
      have h1 : (1 : ℝ) / 8 - r ^ 3 = (1 / 2 - r) * ((r + 1 / 4) ^ 2 + 3 / 16) := by ring
      have h2 : 0 ≤ (1 / 2 - r) * ((r + 1 / 4) ^ 2 + 3 / 16) :=
        mul_nonneg (by linarith) (by nlinarith [sq_nonneg (r + 1 / 4)])
      linarith
    have h8x := hc x hx.2; have h8y := hc y hy.2; have h8z := hc z hz.2
    have hzp : 0 < z := by
      by_contra hle; set w := -z
      have h6 : 6 * x * y * w ≤ 3 / 2 * w := by
        have hxy : x * y ≤ 1 / 4 := by nlinarith [sq_nonneg (x - y)]
        nlinarith [show 0 ≤ w by linarith]
      have hid : 5 / 8 - 3 / 2 * w + 4 * w ^ 3 = (4 * w - 1) ^ 2 * (2 * w + 1) / 8 + (2 - 3 * w) / 4 := by ring
      have hNw : x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z = x ^ 3 + 2 * y ^ 3 - 4 * w ^ 3 + 6 * x * y * w := by
        dsimp [w]; ring
      have hp1 : 0 ≤ (4 * w - 1) ^ 2 * (2 * w + 1) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith [hN, hNw, h8x, h8y, h6, hid, hp1]
    have hxy : x * y < 0 := by by_contra h0; nlinarith [hN, h8x, h8y, h8z, hzp]
    rcases lt_or_gt_of_ne (show x ≠ 0 by intro h; rw [h, zero_mul] at hxy; linarith) with hxn | hxp
    · have hyp : 0 < y := by nlinarith
      have h6yz : 6 * y * z ≤ 3 / 2 := by nlinarith
      refine ⟨1, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> dsimp only [nr] <;> push_cast
      · have hid : ((x + 1) ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * (x + 1) * y * z) -
            (x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z) =
            3 * (x + 1 / 2) ^ 2 + 1 / 4 - 6 * y * z := by ring
        linarith [hN, hid, h6yz, sq_nonneg (x + 1 / 2)]
      · have hx3 : x ^ 3 < 0 := by
          rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hxn.ne) hxn
        have h6xyz : 6 * x * y * z < -1 / 4 := by linarith [hN, hx3, h8y, h8z]
        have h6yz_gt : 1 / 2 < 6 * y * z := by
          have h1 := mul_le_mul_of_nonneg_right (show -x ≤ 1 / 2 by linarith) (show 0 ≤ 6 * y * z by nlinarith)
          have h2 : (-x) * (6 * y * z) = -(6 * x * y * z) := by ring
          linarith
        have hq : x ^ 2 + x + 1 - 6 * y * z < 1 / 2 := by
          have hx1 : x * (x + 1) < 0 := mul_neg_of_neg_of_pos hxn (by linarith)
          linarith [h6yz_gt, show x ^ 2 + x = x * (x + 1) by ring]
        have hprod : (2 * x + 1) * (x ^ 2 + x + 1 - 6 * y * z) < 1 / 2 := by
          by_cases hqn : x ^ 2 + x + 1 - 6 * y * z ≤ 0
          · linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * x + 1 by linarith) hqn]
          · have := mul_le_mul_of_nonneg_right (show 2 * x + 1 ≤ 1 by linarith)
              (show 0 ≤ x ^ 2 + x + 1 - 6 * y * z by linarith)
            linarith
        have hid : ((x + 1) ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * (x + 1) * y * z) +
            (x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z) =
            (2 * x + 1) * (x ^ 2 + x + 1 - 6 * y * z) + 4 * y ^ 3 + 8 * z ^ 3 := by ring
        linarith [hN, hid, hprod, h8y, h8z]
    · have hyn : y < 0 := by nlinarith
      have h6yz_le : -(6 * y * z) ≤ 3 / 2 := by nlinarith
      have hy3 : y ^ 3 < 0 := by
        rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hyn.ne) hyn
      have hx14 : 1 / 4 < x := by
        have h1 : 3 / 8 < -(6 * x * y * z) := by linarith [hN, h8x, hy3, h8z]
        have h2 := mul_le_mul_of_nonneg_left h6yz_le hxp.le
        have h3 : x * -(6 * y * z) = -(6 * x * y * z) := by ring
        linarith
      refine ⟨-1, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> dsimp only [nr] <;> push_cast
      · have hid : (x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z) -
            ((x + -1) ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * (x + -1) * y * z) =
            1 / 4 + 3 * (1 / 2 - x) ^ 2 - 6 * y * z := by ring
        have hsq : (1 / 2 - x) ^ 2 < 1 / 16 := by nlinarith [hx14, hx.2]
        linarith [hN, hid, hsq, h6yz_le]
      · have hx1n : x + -1 < 0 := by linarith
        have hx13 : (x + -1) ^ 3 < 0 := by
          rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hx1n.ne) hx1n
        have h6pos : 0 < 6 * (x + -1) * y * z := by
          have : 0 < (x + -1) * y := mul_pos_of_neg_of_neg hx1n hyn
          nlinarith [mul_pos this hzp]
        linarith [hx13, hy3, h8z, h6pos]
  by_cases h1 : 1 ≤ nr x y z
  · exact half hx hy hz h1
  · by_cases h2 : nr x y z ≤ -1
    · have hnegN : 1 ≤ nr (-x) (-y) (-z) := by
        have : nr (-x) (-y) (-z) = -nr x y z := by dsimp [nr]; ring
        linarith
      obtain ⟨d, hd⟩ := half (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg]) hnegN
      refine ⟨-d, ?_⟩
      have hsym : nr (x + (-d : ℤ)) y z = -nr (-x + d) (-y) (-z) := by dsimp [nr]; push_cast; ring
      rwa [hsym, abs_neg]
    · exact ⟨0, by push_cast; rw [add_zero]; exact abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private theorem c2_div (x y : C2) (hy : y ≠ 0) :
    ∃ q : C2, (x - y * q).norm.natAbs < y.norm.natAbs := by
  set m := y.norm.natAbs
  have hmp : 0 < m := Int.natAbs_pos.mpr (mt (c2_nz y).mp hy)
  let s : ℤ := if 0 < y.norm then 1 else -1
  have hsy : y.norm * s = m := by dsimp [s, m]; rcases Int.natAbs_eq y.norm with h | h <;> split_ifs <;> omega
  let e := x * y.adj
  let A := e.a - m * e.a.bdiv m; let B := e.b - m * e.b.bdiv m; let C := e.c - m * e.c.bdiv m
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmp
  have hb : ∀ t : ℤ, |((t - m * t.bdiv m : ℤ) : ℝ) / m| ≤ 1 / 2 := fun t => by
    rw [← Int.bmod_eq_self_sub_mul_bdiv, abs_le, le_div_iff₀ hmR, div_le_iff₀ hmR]
    have h1 : -(m : ℤ) ≤ 2 * t.bmod m ∧ 2 * t.bmod m ≤ m := by
      have := Int.le_bmod (x := t) hmp; have := Int.bmod_le (x := t) hmp; omega
    exact ⟨by linarith [show -(m : ℝ) ≤ 2 * (t.bmod m : ℝ) by exact_mod_cast h1.1],
      by linarith [show 2 * (t.bmod m : ℝ) ≤ m by exact_mod_cast h1.2]⟩
  obtain ⟨d, hd⟩ := c2_ebox (hb e.a) (hb e.b) (hb e.c)
  let q : C2 := ⟨s * e.a.bdiv m - s * d, s * e.b.bdiv m, s * e.c.bdiv m⟩
  refine ⟨q, ?_⟩
  have hmul : (x - y * q) * y.adj = ⟨A + d * m, B, C⟩ := by
    have h1 : (x - y * q) * y.adj = e - C2.ofInt y.norm * q := by dsimp [e]; rw [← c2_ma]; ring
    rw [h1, c2_s, c2_m]; dsimp [C2.ofInt, q, A, B, C]
    exact C2.ext (by linear_combination (d - e.a.bdiv m) * hsy)
      (by linear_combination -e.b.bdiv m * hsy) (by linear_combination -e.c.bdiv m * hsy)
  have hsc : ((C2.norm ⟨A + d * m, B, C⟩ : ℤ) : ℝ) = (m : ℝ) ^ 3 * nr ((A : ℝ) / m + d) ((B : ℝ) / m) ((C : ℝ) / m) := by
    dsimp [C2.norm, nr]; push_cast; field_simp [hmR.ne']
  have hlt : (C2.norm ⟨A + d * m, B, C⟩).natAbs < m ^ 3 := by
    have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmR 3
    rw [abs_lt] at hd
    have h1 : -(((m ^ 3 : ℕ) : ℤ)) < C2.norm ⟨A + d * m, B, C⟩ :=
      (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith [hsc, hd.1, hm3])
    have h2 : C2.norm ⟨A + d * m, B, C⟩ < ((m ^ 3 : ℕ) : ℤ) :=
      (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith [hsc, hd.2, hm3])
    omega
  have hn : (x - y * q).norm.natAbs * m ^ 2 = (C2.norm ⟨A + d * m, B, C⟩).natAbs := by
    have := congrArg (fun z : C2 => z.norm.natAbs) hmul
    rw [c2_nm, c2_na, Int.natAbs_mul, Int.natAbs_pow] at this; exact this
  rw [show m ^ 3 = m * m ^ 2 by ring, ← hn] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

private noncomputable instance : EuclideanDomain C2 := by
  let q (x y : C2) : C2 := if h : y = 0 then 0 else (c2_div x y h).choose
  exact {
    quotient := q, quotient_zero := fun _ => dif_pos rfl
    remainder := fun x y => x - y * q x y, quotient_mul_add_remainder_eq := fun _ _ => by ring
    r := fun x y => x.norm.natAbs < y.norm.natAbs
    r_wellFounded := (measure fun x : C2 => x.norm.natAbs).wf
    remainder_lt := fun x y hy => by simp only [q, dif_neg hy]; exact (c2_div x y hy).choose_spec
    mul_left_not_lt := fun x y hy => by
      rw [c2_nm, Int.natAbs_mul]
      exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left x.norm.natAbs (Int.natAbs_pos.mpr (mt (c2_nz y).mp hy))) }

private def eps : C2 := ⟨-1, 1, 0⟩
private def einv : C2 := ⟨1, 1, 1⟩
private theorem eps_einv : eps * einv = 1 := by rw [c2_m]; rfl

private lemma c2_box_coord {σv Qv : ℝ} (hv_lo : 1 ≤ σv) (hv_hi : σv < 4) (hQv : Qv ≤ 1)
    {k : ℤ} {s p q : ℝ} (hs : 1 ≤ s) (hs1 : (k : ℝ) * s + p + q = σv)
    (hq1 : (k : ℝ) ^ 2 * s ^ 2 + p ^ 2 + q ^ 2 - k * s * p - k * s * q - p * q = Qv) :
    k = 0 ∨ k = 1 := by
  have hsq : (3 * (k : ℝ) * s - σv) ^ 2 ≤ 4 := by
    have h4 : (3 * (k : ℝ) * s - (k * s + p + q)) ^ 2 + 3 * (p - q) ^ 2 =
        4 * ((k : ℝ) ^ 2 * s ^ 2 + p ^ 2 + q ^ 2 - k * s * p - k * s * q - p * q) := by ring
    rw [hs1, hq1] at h4; nlinarith [sq_nonneg (p - q)]
  have hbd : -2 ≤ 3 * (k : ℝ) * s - σv ∧ 3 * (k : ℝ) * s - σv ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have h1 : (-1 : ℤ) < k := (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith [hbd.1, hv_lo, hs])
  have h2 : k < 2 := (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith [hbd.2, hv_hi, hs])
  omega

private theorem c2_norm_pow (x : C2) (n : ℕ) : (x ^ n).norm = x.norm ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih => rw [pow_succ, pow_succ, c2_nm, ih]

private theorem c2_ofInt_pow (k : ℤ) (n : ℕ) : C2.ofInt (k ^ n) = C2.ofInt k ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih, c2_m]
    dsimp [C2.ofInt]
    exact C2.ext (by ring) (by ring) (by ring)

private theorem c2_unit_mod23_pos {x : C2} (hx : x.norm = 1) :
    ∃ (r : ℕ) (v : C2), r < 23 ∧ x = eps ^ r * v ^ 23 := by
  set t : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have htpos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht3 : t ^ 3 = 2 := by dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ht_lo : (5 : ℝ) / 4 < t := by by_contra h; linarith [ht3, pow_le_pow_left₀ htpos.le (by linarith : t ≤ 5 / 4) 3]
  have ht_hi : t < (13 : ℝ) / 10 := by by_contra h; linarith [ht3, pow_le_pow_left₀ (by norm_num) (by linarith : (13 : ℝ) / 10 ≤ t) 3]
  let σ (z : C2) : ℝ := z.a + z.b * t + z.c * t ^ 2
  let Q (z : C2) : ℝ := z.a ^ 2 + z.b ^ 2 * t ^ 2 + z.c ^ 2 * t ^ 4 - z.a * z.b * t - z.a * z.c * t ^ 2 - z.b * z.c * t ^ 3
  have hσm : ∀ y z : C2, σ (y * z) = σ y * σ z := fun y z => by
    rw [c2_m]; dsimp [σ]; push_cast
    linear_combination -((y.b : ℝ) * z.c + y.c * z.b + y.c * z.c * t) * ht3
  have hσQ : ∀ z : C2, σ z * Q z = z.norm := fun z => by
    dsimp [σ, Q, C2.norm]; push_cast
    linear_combination ((z.b : ℝ) ^ 3 + (z.c : ℝ) ^ 3 * (t ^ 3 + 2) - 3 * z.a * z.b * z.c) * ht3
  have hQn : ∀ z : C2, 0 ≤ Q z := fun z => by
    have h2 : 2 * Q z = (z.a - z.b * t) ^ 2 + (z.b * t - z.c * t ^ 2) ^ 2 + (z.c * t ^ 2 - z.a) ^ 2 := by dsimp [Q]; ring
    nlinarith [sq_nonneg ((z.a : ℝ) - z.b * t), sq_nonneg ((z.b : ℝ) * t - z.c * t ^ 2), sq_nonneg ((z.c : ℝ) * t ^ 2 - z.a)]
  have hSe : σ einv = 1 + t + t ^ 2 := by dsimp [σ, einv]; push_cast; ring
  have hS3 : (3 : ℝ) < σ einv := by nlinarith
  have hS4 : σ einv < 4 := by nlinarith
  have hSp : σ eps * σ einv = 1 := by rw [← hσm, eps_einv]; dsimp [σ]; simp [c2_o]
  have hσp : ∀ (z : C2) (n : ℕ), σ (z ^ n) = (σ z) ^ n := fun z n => by
    induction n with | zero => dsimp [σ]; simp [c2_o] | succ m ih => rw [pow_succ, pow_succ, hσm, ih]
  have hpg : ∀ n : ℕ, 1 + (n : ℝ) ≤ (σ einv) ^ n := fun n => by
    induction n with | zero => norm_num | succ m ih => rw [pow_succ]; push_cast; nlinarith
  have hsh : ∀ n : ℕ, ∀ y : C2, 1 ≤ σ y → σ y < (σ einv) ^ n →
      ∃ m : ℕ, 1 ≤ σ (y * eps ^ m) ∧ σ (y * eps ^ m) < σ einv := by
    intro n; induction n with
    | zero => intro y h1 h2; norm_num at h2; linarith
    | succ n ih =>
      intro y h1 h2
      by_cases hlt : σ y < σ einv
      · exact ⟨0, by simpa using ⟨h1, hlt⟩⟩
      · have hye : σ (y * eps) * σ einv = σ y := by rw [hσm, mul_assoc, hSp, mul_one]
        obtain ⟨m, hm⟩ := ih (y * eps) (by nlinarith) (by rw [pow_succ] at h2; nlinarith)
        exact ⟨m + 1, by rwa [pow_succ', ← mul_assoc]⟩
  have hσx : 0 < σ x := by have h1 := hσQ x; rw [hx] at h1; norm_num at h1; nlinarith [hQn x]
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / σ x)
  have h1y : 1 ≤ σ (x * einv ^ n) := by
    rw [hσm, hσp]
    have := mul_lt_mul_of_pos_left (by linarith [hpg n] : 1 / σ x < (σ einv) ^ n) hσx
    rw [mul_one_div_cancel hσx.ne'] at this; exact this.le
  obtain ⟨N, hN⟩ := exists_nat_gt (σ (x * einv ^ n))
  obtain ⟨m, hv_lo, hv_hi⟩ := hsh N (x * einv ^ n) h1y (by linarith [hpg N])
  set v := x * einv ^ n * eps ^ m
  have hnp : ∀ (z : C2) (k : ℕ), z.norm = 1 → (z ^ k).norm = 1 := fun z k hz => by
    induction k with | zero => rfl | succ i ih => rw [pow_succ, c2_nm, ih, hz, mul_one]
  have hvn : v.norm = 1 := by dsimp [v]; rw [c2_nm, c2_nm, hx, hnp einv n rfl, hnp eps m rfl]; ring
  have hQv : Q v ≤ 1 := by have h1 := hσQ v; rw [hvn] at h1; norm_num at h1; nlinarith [hQn v]
  have hv4 : σ v < 4 := hv_hi.trans hS4
  have ha01 := c2_box_coord hv_lo hv4 hQv (k := v.a) (s := 1) (p := v.b * t) (q := v.c * t ^ 2) le_rfl (by dsimp [σ]; ring) (by dsimp [Q]; ring)
  have hb01 := c2_box_coord hv_lo hv4 hQv (k := v.b) (s := t) (p := v.a) (q := v.c * t ^ 2) (by linarith) (by dsimp [σ]; ring) (by dsimp [Q]; ring)
  have hc01 := c2_box_coord hv_lo hv4 hQv (k := v.c) (s := t ^ 2) (p := v.a) (q := v.b * t) (by nlinarith) (by dsimp [σ]; ring) (by dsimp [Q]; ring)
  have hv1 : v = 1 := by
    rcases ha01 with ha | ha <;> rcases hb01 with hb | hb <;> rcases hc01 with hc | hc <;>
      try (exfalso; dsimp [C2.norm] at hvn; rw [ha, hb, hc] at hvn; omega)
    · rw [c2_o]; exact C2.ext ha hb hc
    · exfalso; rw [hSe] at hv_hi; dsimp [σ] at hv_hi; rw [ha, hb, hc] at hv_hi; push_cast at hv_hi; linarith
  have hxe : x = eps ^ (n + 22 * m) * (einv ^ m) ^ 23 := by
    have he : einv = eps ^ 22 * einv ^ 23 := by
      calc einv = (eps * einv) ^ 22 * einv := by rw [eps_einv, one_pow, one_mul]
        _ = eps ^ 22 * einv ^ 23 := by rw [mul_pow, mul_assoc, ← pow_succ]
    calc x = x * (einv ^ n * eps ^ n) * (eps ^ m * einv ^ m) := by
          rw [← mul_pow, ← mul_pow, mul_comm einv eps, eps_einv, one_pow, one_pow, mul_one, mul_one]
      _ = v * (eps ^ n * einv ^ m) := by dsimp [v]; ring
      _ = eps ^ n * (eps ^ 22 * einv ^ 23) ^ m := by rw [hv1, one_mul, ← he]
      _ = eps ^ (n + 22 * m) * (einv ^ m) ^ 23 := by
          rw [mul_pow, ← pow_mul eps, ← pow_mul einv, mul_comm 23 m, pow_mul einv, ← mul_assoc, ← pow_add]
  set k := n + 22 * m
  refine ⟨k % 23, eps ^ (k / 23) * einv ^ m, Nat.mod_lt k (by decide : 0 < 23), ?_⟩
  rw [hxe, mul_pow, ← pow_mul eps, ← mul_assoc, ← pow_add, show k % 23 + k / 23 * 23 = k by omega]

private theorem c2_unit_mod23 {x : C2} (hx : x.norm = 1 ∨ x.norm = -1) :
    ∃ (r : ℕ) (v : C2), r < 23 ∧ x = eps ^ r * v ^ 23 := by
  rcases hx with h1 | hm1
  · exact c2_unit_mod23_pos h1
  · have hneg : (-x).norm = 1 := by
      have : (-x).norm = -x.norm := by rw [c2_n]; dsimp [C2.norm]; ring
      omega
    obtain ⟨r, v, hr, hv⟩ := c2_unit_mod23_pos hneg
    refine ⟨r, -v, hr, ?_⟩
    have h23 : (-v) ^ 23 = -(v ^ 23) := Odd.neg_pow ⟨11, rfl⟩ v
    rw [h23, show x = -(-x) by ring, hv]
    ring

private def c2Mat (x : C2) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![x.a, 2 * x.c, 2 * x.b; x.b, x.a, 2 * x.c; x.c, x.b, x.a]

private theorem c2Mat_one : c2Mat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [c2Mat, c2_o]

private theorem c2Mat_mul (x y : C2) : c2Mat (x * y) = c2Mat x * c2Mat y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [c2Mat, c2_m, Matrix.mul_apply, Fin.sum_univ_three]; ring)

private theorem c2Mat_pow (x : C2) (n : ℕ) : c2Mat (x ^ n) = c2Mat x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, c2Mat_one]
  | succ k ih => rw [pow_succ, pow_succ, c2Mat_mul, ih]

private theorem int_pow23_inj {a b : ℤ} (h : a ^ 23 = b ^ 23) : a = b := by
  have habs : a.natAbs = b.natAbs := by
    apply (Nat.pow_left_inj (by decide : 23 ≠ 0)).mp
    have h1 := congrArg Int.natAbs h
    simpa only [Int.natAbs_pow] using h1
  rcases Int.natAbs_eq a with ha | ha <;> rcases Int.natAbs_eq b with hb | hb
  · rw [ha, hb, habs]
  · rw [ha, hb, habs] at h
    have hneg : (-(b.natAbs : ℤ)) ^ 23 = -((b.natAbs : ℤ) ^ 23) := Odd.neg_pow ⟨11, rfl⟩ _
    rw [hneg] at h
    have h0 : (b.natAbs : ℤ) ^ 23 = 0 := by linarith only [h]
    have hb0 : (b.natAbs : ℤ) = 0 := eq_zero_of_pow_eq_zero h0
    rw [ha, hb, habs, hb0]; ring
  · rw [ha, hb, habs] at h
    have hneg : (-(b.natAbs : ℤ)) ^ 23 = -((b.natAbs : ℤ) ^ 23) := Odd.neg_pow ⟨11, rfl⟩ _
    rw [hneg] at h
    have h0 : (b.natAbs : ℤ) ^ 23 = 0 := by linarith only [h]
    have hb0 : (b.natAbs : ℤ) = 0 := eq_zero_of_pow_eq_zero h0
    rw [ha, hb, habs, hb0]; ring
  · rw [ha, hb, habs]

private theorem c2_descent_23 {Y Z : ℤ} {t : ℕ}
    (hcop : IsCoprime Y Z) (h3Y : ¬ (3 : ℤ) ∣ Y)
    (heq : 2 * ((2 : ℤ) ^ (3 * t)) ^ 23 + Y ^ 23 = Z ^ 3) :
    ∃ (r : ℕ) (u v w : ℤ),
      r < 23 ∧
      u ^ 3 + 2 * v ^ 3 + 4 * w ^ 3 - 6 * u * v * w = Y ∧
      !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
         -((2 : ℤ) ^ (23 * t)), Z, 0;
         0, -((2 : ℤ) ^ (23 * t)), Z] =
        !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] ^ r *
        !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23 := by
  set z : ℤ := (2 : ℤ) ^ (23 * t)
  set γ : C2 := ⟨Z, -z, 0⟩
  have h2z : 2 * z ^ 3 = 2 * ((2 : ℤ) ^ (3 * t)) ^ 23 := by
    dsimp only [z]
    rw [← pow_mul, ← pow_mul, show 23 * t * 3 = 3 * t * 23 by omega]
  have hγn : γ.norm = Y ^ 23 := by
    dsimp only [C2.norm, γ]
    have h1 : Z ^ 3 + 2 * (-z) ^ 3 + 4 * 0 ^ 3 - 6 * Z * -z * 0 = Z ^ 3 - 2 * z ^ 3 := by ring
    linarith only [h1, h2z, heq]
  have hcop_γ : IsCoprime γ γ.adj := by
    have hY3 : IsCoprime Y (3 : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hd : Int.gcd Y 3 ∣ 3 := Int.ofNat_dvd.mp (by simpa using Int.gcd_dvd_right Y 3)
      rcases (Nat.dvd_prime Nat.prime_three).mp hd with h1 | h3
      · exact h1
      · exfalso
        have h3' : (3 : ℤ) ∣ Y := by
          have h := Int.gcd_dvd_left Y 3
          rwa [h3] at h
        exact h3Y h3'
    have hc : IsCoprime (Y ^ 23) (3 * Z ^ 2) := (hY3.mul_right (hcop.pow_right (n := 2))).pow_left
    obtain ⟨s, u0, hbez⟩ := hc
    have hX : (⟨2 * Z, z, 0⟩ : C2) * γ + γ.adj = C2.ofInt (3 * Z ^ 2) := by
      rw [c2_a, c2_m]
      dsimp only [C2.adj, C2.ofInt, γ]
      exact C2.ext (by ring) (by ring) (by ring)
    refine ⟨C2.ofInt s * γ.adj + C2.ofInt u0 * ⟨2 * Z, z, 0⟩, C2.ofInt u0, ?_⟩
    have h1 : (C2.ofInt s * γ.adj + C2.ofInt u0 * ⟨2 * Z, z, 0⟩) * γ + C2.ofInt u0 * γ.adj =
        C2.ofInt s * (γ * γ.adj) + C2.ofInt u0 * (⟨2 * Z, z, 0⟩ * γ + γ.adj) := by ring
    rw [h1, c2_ma, hγn, hX, c2_a, c2_m, c2_m, c2_o]
    dsimp only [C2.ofInt]
    exact C2.ext (by linarith only [hbez]) (by ring) (by ring)
  let : GCDMonoid C2 := EuclideanDomain.gcdMonoid C2
  have hprod : γ * γ.adj = C2.ofInt Y ^ 23 := by
    rw [c2_ma, hγn, c2_ofInt_pow]
  obtain ⟨α, w, hw⟩ :=
    exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr hcop_γ.isRelPrime) hprod
  have hwn : (w : C2).norm = 1 ∨ (w : C2).norm = -1 :=
    Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨w.inv.norm, by rw [← c2_nm, w.val_inv]; rfl⟩)
  obtain ⟨r, v, hr, hv⟩ := c2_unit_mod23 hwn
  set β : C2 := α * v
  have hγ_eq : γ = eps ^ r * β ^ 23 := by
    dsimp only [β]; rw [← hw, hv, mul_pow]; ring
  have hβn : β.norm = Y := by
    apply int_pow23_inj
    have h1 := congrArg C2.norm hγ_eq
    rw [hγn, c2_nm, c2_norm_pow, c2_norm_pow] at h1
    have hepsn : eps.norm = 1 := rfl
    rw [hepsn, one_pow, one_mul] at h1
    exact h1.symm
  have hmat := congrArg c2Mat hγ_eq
  rw [c2Mat_mul, c2Mat_pow, c2Mat_pow] at hmat
  have hγ_mat : c2Mat γ =
      !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
         -((2 : ℤ) ^ (23 * t)), Z, 0;
         0, -((2 : ℤ) ^ (23 * t)), Z] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [c2Mat, γ, z]
  have heps_mat : c2Mat eps = !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [c2Mat, eps]
  rw [hγ_mat, heps_mat] at hmat
  exact ⟨r, β.a, β.b, β.c, hr, hβn, hmat⟩

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1.H1 := by
  intro h1 h2 Y Z t ht hpar hY hZ hcop h3Y hY5 hZ3 hm9 hZ3_47 hZ47 hd70 h16 h8 heq
  obtain ⟨r, u, v, w, hr, hnorm, hmat⟩ := c2_descent_23 hcop h3Y heq
  rcases hm9 with ⟨hz3, hy9⟩ | ⟨hz3, hy9⟩
  · exact h1 Y Z t r u v w ht hpar hY hZ hcop h3Y hY5 hZ3 hz3 hy9 hZ3_47 hZ47 hd70 h16 h8
      hr hnorm hmat
  · exact h2 Y Z t r u v w ht hpar hY hZ hcop h3Y hY5 hZ3 hz3 hy9 hZ3_47 hZ47 hd70 h16 h8
      hr hnorm hmat

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1_H1_R1
