import OMAReductions.R_oeis_a227864_R1_H2_R1_H2_R1
import Mathlib

/-! Standalone proof of oeis-a227864.R1.H2.R1.H2.R1.H3:
for every surviving dyadic Pell index j ≥ 4 (j % 20 ∈ {0, 4, 8}) with q and p prime,
24 is a fourth power modulo p, 3 divides y, and the third lower reversal at b = 2(y/3) + 1
equals 20t² - 4t + 1, is coprime to q, and is no e-th power for 2 ≤ e ≤ 18. -/

namespace A227864.DyadicPellThird

open Pell Pell.Solution₁ OMA.S_oeis_a227864

private def pellUnit : Solution₁ 2 := .mk 3 2 (by decide)

private lemma add_multiple (a k : ℤ) (n : ℕ) :
    jacobiSym (a + k * (n : ℤ)) n = jacobiSym a n := by
  rw [jacobiSym.mod_left, Int.add_mul_emod_self_right, ← jacobiSym.mod_left]

private theorem dyadic_step_mod12 {k : ℕ} (hk : 2 ≤ k) :
    ((pellUnit ^ (2 ^ k)).x : ZMod 12) = 1 ∧ ((pellUnit ^ (2 ^ k)).y : ZMod 12) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  clear hk
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ 2, pow_mul, pow_two,
      x_mul, y_mul]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, ih.1, ih.2]
    decide

private theorem pell_x_mono {m n : ℕ} (hle : m ≤ n) :
    (pellUnit ^ m).x ≤ (pellUnit ^ n).x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ, x_mul]
    have hx : 0 < (pellUnit ^ (m + d)).x := x_pow_pos (a := pellUnit) (by decide) _
    have hy : 0 ≤ (pellUnit ^ (m + d)).y := by
      cases h : m + d with
      | zero => simp
      | succ r => exact (y_pow_succ_pos (a := pellUnit) (by decide) (by decide) r).le
    change _ ≤ (pellUnit ^ (m + d)).x * 3 + 2 * ((pellUnit ^ (m + d)).y * 2)
    omega

private theorem pell_y_mono {m n : ℕ} (hle : m ≤ n) :
    (pellUnit ^ m).y ≤ (pellUnit ^ n).y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ, y_mul]
    have hx : 0 < (pellUnit ^ (m + d)).x := x_pow_pos (a := pellUnit) (by decide) _
    have hy : 0 ≤ (pellUnit ^ (m + d)).y := by
      cases h : m + d with
      | zero => simp
      | succ r => exact (y_pow_succ_pos (a := pellUnit) (by decide) (by decide) r).le
    change _ ≤ (pellUnit ^ (m + d)).x * 2 + (pellUnit ^ (m + d)).y * 3
    omega

/-! ### Part 1: 24 is a fourth power modulo p_j -/

private theorem coordinate_symbol {A X : ℕ} (norm : A ^ 2 = 2 * X ^ 2 + 1)
    (am : A % 12 = 1) (xm : X % 12 = 0) :
    jacobiSym ((A ^ 2 + 2 * X ^ 2 : ℕ) : ℤ) (4 * A * X + 1) = 1 := by
  let Y := A ^ 2 + 2 * X ^ 2
  let p := 4 * A * X + 1
  let D := A + 2 * X
  have af : A % 4 = 1 := by omega
  have dm : D % 12 = 1 := by dsimp [D]; omega
  have yf : Y % 4 = 1 := by dsimp [Y]; omega
  have oa : Odd A := ⟨A / 2, by omega⟩
  have od : Odd D := ⟨D / 2, by omega⟩
  have op : Odd p := ⟨2 * A * X, by dsimp [p]; ring⟩
  have hn : (A : ℤ) ^ 2 = 2 * (X : ℤ) ^ 2 + 1 := by exact_mod_cast norm
  have ya : (Y : ℤ) = -1 + (2 * (A : ℤ)) * A := by
    dsimp [Y]; linear_combination -hn
  have yd : (Y : ℤ) = 3 + (2 * (2 * (X : ℤ) - A)) * D := by
    dsimp [Y, D]; linear_combination 3 * hn
  have pa : (p : ℤ) * A = (D : ℤ) + (2 * (X : ℤ)) * Y := by
    dsimp [p, D, Y]; linear_combination 2 * (X : ℤ) * hn
  have ca : jacobiSym (A : ℤ) Y = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' oa yf, ya, add_multiple]
    simpa [af] using jacobiSym.mod_right (-1) oa
  have cd : jacobiSym (D : ℤ) Y = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' od yf, yd, add_multiple]
    have small := jacobiSym.mod_right' 3 od
    rw [show D % (4 * 3) = 1 by omega] at small
    exact small.trans (by decide +kernel)
  change jacobiSym (Y : ℤ) p = 1
  calc
    _ = jacobiSym (p : ℤ) Y := jacobiSym.quadratic_reciprocity_one_mod_four yf op
    _ = jacobiSym ((p : ℤ) * A) Y := by rw [jacobiSym.mul_left, ca, mul_one]
    _ = _ := by rw [pa, add_multiple, cd]

private theorem fourth_power_24 {j : ℕ} (hj : 4 ≤ j)
    (hp : (2 * (pellUnit ^ (2 ^ j)).y.toNat + 1).Prime) :
    ∃ s : ZMod (2 * (pellUnit ^ (2 ^ j)).y.toNat + 1), s ^ 4 = 24 := by
  let p := 2 * (pellUnit ^ (2 ^ j)).y.toNat + 1
  change ∃ s : ZMod p, s ^ 4 = 24
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk : 2 ≤ k := by omega
  let t := pellUnit ^ (2 ^ k)
  let A := t.x.toNat
  let X := t.y.toNat
  have ap : (A : ℤ) = t.x := Int.toNat_of_nonneg (x_pow_pos (a := pellUnit) (by decide) _).le
  have xp : (X : ℤ) = t.y := by
    apply Int.toNat_of_nonneg
    obtain ⟨n, h⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 ^ k ≠ 0 by positivity)
    dsimp [t]; rw [h]
    exact (y_pow_succ_pos (a := pellUnit) (by decide) (by decide) n).le
  have hn : A ^ 2 = 2 * X ^ 2 + 1 := by
    have z : (A : ℤ) ^ 2 = 2 * (X : ℤ) ^ 2 + 1 := by rw [ap, xp]; linear_combination t.prop
    exact_mod_cast z
  have dbl : pellUnit ^ (2 ^ (k + 1)) = t * t := by
    dsimp [t]; rw [pow_succ 2, pow_mul, pow_two]
  have hp_eq : p = 4 * A * X + 1 := by
    have z : (p : ℤ) = 4 * (A : ℤ) * X + 1 := by
      dsimp [p]; rw [dbl, y_mul, ← ap, ← xp]
      have hnn : 0 ≤ (A : ℤ) * X + (X : ℤ) * A := by positivity
      rw [Int.toNat_of_nonneg hnn]; ring
    exact_mod_cast z
  obtain ⟨am12, xm12⟩ := dyadic_step_mod12 hk
  have hA12 : A % 12 = 1 := by
    have h := congrArg ZMod.val am12
    rw [← ap, Int.cast_natCast, ZMod.val_natCast] at h; exact h.trans (by decide)
  have hX12 : X % 12 = 0 := by
    have h := congrArg ZMod.val xm12
    rw [← xp, Int.cast_natCast, ZMod.val_natCast] at h; exact h.trans (by decide)
  let Y := A ^ 2 + 2 * X ^ 2
  have sym : jacobiSym (Y : ℤ) p = 1 := hp_eq ▸ coordinate_symbol hn hA12 hX12
  obtain ⟨s, hs⟩ := ZMod.isSquare_of_jacobiSym_eq_one sym
  have sy : (Y : ZMod p) = s ^ 2 := by simpa [pow_two] using hs
  have hnz : (A : ZMod p) ^ 2 - 2 * (X : ZMod p) ^ 2 = 1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hn
    push_cast at h; linear_combination h
  have zp : 4 * (A : ZMod p) * X + 1 = 0 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hp_eq
    push_cast at h; rw [ZMod.natCast_self] at h; exact h.symm
  have y2 : (Y : ZMod p) ^ 2 = 8 * (A : ZMod p) ^ 2 * (X : ZMod p) ^ 2 + 1 := by
    dsimp [Y]; push_cast
    linear_combination ((A : ZMod p) ^ 2 - 2 * (X : ZMod p) ^ 2 + 1) * hnz
  refine ⟨2 * s, ?_⟩
  calc
    (2 * s) ^ 4 = 16 * (s ^ 2) ^ 2 := by ring
    _ = 16 * (Y : ZMod p) ^ 2 := by rw [sy]
    _ = 24 := by linear_combination 16 * y2 + (32 * (A : ZMod p) * X - 8) * zp

/-! ### Part 2: Third lower base digit formula and coprimality with q -/

private theorem third_base_reversal {t : ℕ} (ht : 7 ≤ t) :
    reversal (2 * t + 1) ((6 * t + 1) ^ 2) = 20 * t ^ 2 - 4 * t + 1 := by
  let b := 2 * t + 1
  have hb2 : 2 ≤ b := by dsimp [b]; omega
  have hdigits : (6 * t + 1) ^ 2 = 4 + b * ((2 * t - 11) + b * 8) := by
    dsimp [b]; zify [show 11 ≤ 2 * t by omega]; ring
  rw [reversal, hdigits,
    Nat.digits_add b hb2 4 _ (by dsimp [b]; omega) (Or.inl (by decide)),
    Nat.digits_add b hb2 (2 * t - 11) 8 (by dsimp [b]; omega) (Or.inr (by decide)),
    Nat.digits_of_lt b 8 (by decide) (by dsimp [b]; omega)]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Nat.ofDigits_cons, Nat.ofDigits_nil]
  dsimp [b]
  have h4t : 4 * t ≤ 20 * t ^ 2 := by nlinarith
  zify [show 11 ≤ 2 * t by omega, h4t]
  ring

private theorem half_third_gcd_dvd_73 {t : ℕ} (ht : 1 ≤ t) :
    Nat.gcd (18 * t ^ 2 + 1) (20 * t ^ 2 - 4 * t + 1) ∣ 73 := by
  set g := Nat.gcd (18 * t ^ 2 + 1) (20 * t ^ 2 - 4 * t + 1)
  have hg1 : ((g : ℤ) ∣ 18 * (t : ℤ) ^ 2 + 1) := by
    exact_mod_cast Nat.gcd_dvd_left (18 * t ^ 2 + 1) (20 * t ^ 2 - 4 * t + 1)
  have hg2 : ((g : ℤ) ∣ 20 * (t : ℤ) ^ 2 - 4 * (t : ℤ) + 1) := by
    have h4 : 4 * t ≤ 20 * t ^ 2 := by nlinarith
    have hz : ((g : ℤ) ∣ ((20 * t ^ 2 - 4 * t + 1 : ℕ) : ℤ)) := by
      exact_mod_cast Nat.gcd_dvd_right (18 * t ^ 2 + 1) (20 * t ^ 2 - 4 * t + 1)
    have hcast : ((20 * t ^ 2 - 4 * t + 1 : ℕ) : ℤ) = 20 * (t : ℤ) ^ 2 - 4 * (t : ℤ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub h4]; push_cast; ring
    rwa [hcast] at hz
  have hlin : (g : ℤ) ∣ 36 * (t : ℤ) + 1 := by
    rw [show 36 * (t : ℤ) + 1 =
        10 * (18 * (t : ℤ) ^ 2 + 1) - 9 * (20 * (t : ℤ) ^ 2 - 4 * (t : ℤ) + 1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hg1 10) (dvd_mul_of_dvd_right hg2 9)
  have h73 : (g : ℤ) ∣ 73 := by
    rw [show (73 : ℤ) =
        72 * (18 * (t : ℤ) ^ 2 + 1) - (36 * (t : ℤ) - 1) * (36 * (t : ℤ) + 1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hg1 72) (dvd_mul_of_dvd_right hlin _)
  exact_mod_cast h73

/-! ### Part 3: Periodic mod-q power exclusions for 2 ≤ e ≤ 18 -/

private def stepMod (m : ℕ) (s : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (s.1 * s.1 + 2 * (s.2 * s.2), s.1 * s.2 + s.2 * s.1)

private def step4 (m : ℕ) (s : ZMod m × ZMod m) : ZMod m × ZMod m :=
  stepMod m (stepMod m (stepMod m (stepMod m s)))

private def stateMod (m k : ℕ) : ZMod m × ZMod m :=
  (((pellUnit ^ (2 ^ k)).x : ZMod m), ((pellUnit ^ (2 ^ k)).y : ZMod m))

private theorem nextMod (m k : ℕ) : stateMod m (k + 1) = stepMod m (stateMod m k) := by
  simp only [stateMod, stepMod, pow_succ 2 k, pow_mul, pow_two, x_mul, y_mul,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat]

private theorem next4 (m k : ℕ) : stateMod m (k + 4) = step4 m (stateMod m k) := by
  simp only [step4, show k + 4 = (((k + 1) + 1) + 1) + 1 by omega, nextMod]

private theorem orbit5 (m : ℕ) : stateMod 5 (4 * (m + 1)) = (2, 3) := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [show 4 * (m + 1 + 1) = 4 * (m + 1) + 4 by omega, next4, ih]; decide

private theorem orbit19 (m : ℕ) : stateMod 19 (4 * (m + 1)) = (7, 10) := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [show 4 * (m + 1 + 1) = 4 * (m + 1) + 4 by omega, next4, ih]; decide

private theorem orbit11 (m : ℕ) : stateMod 11 (4 * (m + 1)) = (5, 1) := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [show 4 * (m + 1 + 1) = 4 * (m + 1) + 4 by omega, next4, ih]; decide

private theorem orbit29 (m : ℕ) : stateMod 29 (4 * (m + 1)) = (26, 27) := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [show 4 * (m + 1 + 1) = 4 * (m + 1) + 4 by omega, next4, ih]; decide

private theorem orbit103 (m : ℕ) :
    stateMod 103 (4 * m) = if m % 2 = 0 then (3, 2) else (3, 101) := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 4 by omega, next4, ih]
    by_cases h : m % 2 = 0
    · simp only [h, ↓reduceIte, show (m + 1) % 2 ≠ 0 by omega]; decide
    · simp only [h, ↓reduceIte, show (m + 1) % 2 = 0 by omega]; decide

private theorem orbit79 (m : ℕ) :
    stateMod 79 (4 * m) =
      if m % 3 = 0 then (3, 2) else if m % 3 = 1 then (20, 70) else (24, 66) := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 4 by omega, next4, ih]
    have hlt : m % 3 < 3 := Nat.mod_lt m (by decide)
    interval_cases h : m % 3
    · simp only [show (m + 1) % 3 = 1 by omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; decide
    · simp only [show (m + 1) % 3 = 2 by omega, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; decide
    · simp only [show (m + 1) % 3 = 0 by omega, ↓reduceIte]; decide

private theorem orbit23 (m : ℕ) :
    stateMod 23 (4 * m) =
      if m % 5 = 0 then (3, 2)
      else if m % 5 = 1 then (5, 9)
      else if m % 5 = 2 then (7, 1)
      else if m % 5 = 3 then (2, 17)
      else (17, 11) := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 4 by omega, next4, ih]
    have hlt : m % 5 < 5 := Nat.mod_lt m (by decide)
    interval_cases h : m % 5
    · simp only [show (m + 1) % 5 = 1 by omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; decide
    · simp only [show (m + 1) % 5 = 2 by omega, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; decide
    · simp only [show (m + 1) % 5 = 3 by omega, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; decide
    · simp only [show (m + 1) % 5 = 4 by omega, show (4 : ℕ) ≠ 0 by decide,
        show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]; decide
    · simp only [show (m + 1) % 5 = 0 by omega, ↓reduceIte]; decide

private theorem poly_cast_zmod {m t : ℕ} (ht : 1 ≤ t) (y : ℕ) (hy : 3 * t = y) :
    9 * ((20 * t ^ 2 - 4 * t : ℕ) + (1 : ZMod m)) =
      20 * (y : ZMod m) ^ 2 - 12 * (y : ZMod m) + 9 := by
  have h4t : 4 * t ≤ 20 * t ^ 2 := by nlinarith
  have hz : 9 * (((20 * t ^ 2 - 4 * t : ℕ) : ℤ) + 1) =
      20 * (y : ℤ) ^ 2 - 12 * (y : ℤ) + 9 := by
    have hyz : 3 * (t : ℤ) = (y : ℤ) := by exact_mod_cast hy
    zify [h4t]
    linear_combination (20 * (3 * (t : ℤ) + (y : ℤ)) - 12) * hyz
  have hc := congrArg (fun z : ℤ => (z : ZMod m)) hz
  push_cast at hc
  exact hc

private theorem no_prime_power_small {j t r d : ℕ} (hj : 4 ≤ j)
    (hmod : j % 20 = 0 ∨ j % 20 = 4 ∨ j % 20 = 8)
    (ht : 1 ≤ t) (hyt : 3 * t = (pellUnit ^ (2 ^ j)).y.toNat)
    (hd : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17) :
    r ^ d ≠ 20 * t ^ 2 - 4 * t + 1 := by
  intro heq
  have hy_nonneg : 0 ≤ (pellUnit ^ (2 ^ j)).y := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 ^ j ≠ 0 by positivity)
    rw [hn]; exact (y_pow_succ_pos (a := pellUnit) (by decide) (by decide) n).le
  have hy_cast : ∀ m : ℕ, (((pellUnit ^ (2 ^ j)).y.toNat : ℕ) : ZMod m) = (stateMod m j).2 := by
    intro m
    dsimp [stateMod]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hy_nonneg]
  have h4j : 4 ∣ j := by omega
  obtain ⟨m, rfl⟩ : ∃ m, j = 4 * m := h4j
  have hm1 : 1 ≤ m := by omega
  have hred : ∀ q : ℕ, 9 * (r : ZMod q) ^ d =
      20 * (stateMod q (4 * m)).2 ^ 2 - 12 * (stateMod q (4 * m)).2 + 9 := by
    intro q
    have h1 := congrArg (fun n : ℕ => (9 : ZMod q) * (n : ZMod q)) heq
    push_cast at h1
    rw [h1, poly_cast_zmod ht _ hyt, hy_cast q]
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := hred 5
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [orbit5 m'] at h
    exact (by decide : ∀ x : ZMod 5, 9 * x ^ 2 ≠ 20 * 3 ^ 2 - 12 * 3 + 9) r h
  · have h := hred 19
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [orbit19 m'] at h
    exact (by decide : ∀ x : ZMod 19, 9 * x ^ 3 ≠ 20 * 10 ^ 2 - 12 * 10 + 9) r h
  · have h := hred 11
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [orbit11 m'] at h
    exact (by decide : ∀ x : ZMod 11, 9 * x ^ 5 ≠ 20 * 1 ^ 2 - 12 * 1 + 9) r h
  · have h := hred 29
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [orbit29 m'] at h
    exact (by decide : ∀ x : ZMod 29, 9 * x ^ 7 ≠ 20 * 27 ^ 2 - 12 * 27 + 9) r h
  · have h := hred 23
    rw [orbit23 m] at h
    have hm5 : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 := by omega
    rcases hm5 with h0 | h1 | h2
    · simp only [h0, ↓reduceIte] at h
      exact (by decide : ∀ x : ZMod 23, 9 * x ^ 11 ≠ 20 * 2 ^ 2 - 12 * 2 + 9) r h
    · simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
      exact (by decide : ∀ x : ZMod 23, 9 * x ^ 11 ≠ 20 * 9 ^ 2 - 12 * 9 + 9) r h
    · simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h
      exact (by decide : ∀ x : ZMod 23, 9 * x ^ 11 ≠ 20 * 1 ^ 2 - 12 * 1 + 9) r h
  · have h := hred 79
    rw [orbit79 m] at h
    have hlt : m % 3 < 3 := Nat.mod_lt m (by decide)
    interval_cases hm3 : m % 3
    · simp only [↓reduceIte] at h
      exact (by decide +kernel : ∀ x : ZMod 79, 9 * x ^ 13 ≠ 20 * 2 ^ 2 - 12 * 2 + 9) r h
    · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
      exact (by decide +kernel : ∀ x : ZMod 79, 9 * x ^ 13 ≠ 20 * 70 ^ 2 - 12 * 70 + 9) r h
    · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h
      exact (by decide +kernel : ∀ x : ZMod 79, 9 * x ^ 13 ≠ 20 * 66 ^ 2 - 12 * 66 + 9) r h
  · have h := hred 103
    rw [orbit103 m] at h
    by_cases hm2 : m % 2 = 0
    · simp only [hm2, ↓reduceIte] at h
      exact (by decide +kernel : ∀ x : ZMod 103, 9 * x ^ 17 ≠ 20 * 2 ^ 2 - 12 * 2 + 9) r h
    · simp only [hm2, ↓reduceIte] at h
      exact (by decide +kernel : ∀ x : ZMod 103, 9 * x ^ 17 ≠ 20 * 101 ^ 2 - 12 * 101 + 9) r h

private theorem main_H3 : OMA.R_oeis_a227864_R1_H2_R1_H2_R1.H3 := by
  intro j hj hmod
  dsimp only
  intro hqp hpp
  change (pellUnit ^ (2 ^ j)).x.toNat.Prime at hqp
  change (2 * (pellUnit ^ (2 ^ j)).y.toNat + 1).Prime at hpp
  let q := (pellUnit ^ (2 ^ j)).x.toNat
  let y := (pellUnit ^ (2 ^ j)).y.toNat
  let p := 2 * y + 1
  have h24 : ∃ s : ZMod p, s ^ 4 = 24 := fourth_power_24 hj hpp
  have hy_nonneg : 0 ≤ (pellUnit ^ (2 ^ j)).y := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 ^ j ≠ 0 by positivity)
    rw [hn]; exact (y_pow_succ_pos (a := pellUnit) (by decide) (by decide) n).le
  have hq_nonneg : 0 ≤ (pellUnit ^ (2 ^ j)).x :=
    (x_pow_pos (a := pellUnit) (by decide) _).le
  have h3y : 3 ∣ y := by
    have hm12 := (dyadic_step_mod12 (by omega : 2 ≤ j)).2
    have hval := congrArg ZMod.val hm12
    have hycast : ((y : ℕ) : ZMod 12) = ((pellUnit ^ (2 ^ j)).y : ZMod 12) := by
      dsimp [y]; rw [← Int.cast_natCast, Int.toNat_of_nonneg hy_nonneg]
    rw [← hycast, ZMod.val_natCast] at hval
    have h12 : y % 12 = 0 := hval.trans (by decide)
    omega
  set t := y / 3
  have hyt : 3 * t = y := Nat.mul_div_cancel' h3y
  have hy_big : 470832 ≤ y := by
    have hle := pell_y_mono (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ j))
    have hy3 : (pellUnit ^ (2 ^ 3)).y = 470832 := by decide +kernel
    dsimp [y]; omega
  have hq_big : 665857 ≤ q := by
    have hle := pell_x_mono (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ j))
    have hq3 : (pellUnit ^ (2 ^ 3)).x = 665857 := by decide +kernel
    dsimp [q]; omega
  have ht7 : 7 ≤ t := by omega
  have hp6 : p = 6 * t + 1 := by dsimp [p]; omega
  have hrev : reversal (2 * t + 1) (p ^ 2) = 20 * t ^ 2 - 4 * t + 1 := by
    rw [hp6]; exact third_base_reversal ht7
  have hq2 : q ^ 2 = 18 * t ^ 2 + 1 := by
    have hnorm : (q : ℤ) ^ 2 = 2 * (y : ℤ) ^ 2 + 1 := by
      dsimp [q, y]
      rw [Int.toNat_of_nonneg hq_nonneg, Int.toNat_of_nonneg hy_nonneg]
      linear_combination (pellUnit ^ (2 ^ j)).prop
    have hn : q ^ 2 = 2 * y ^ 2 + 1 := by exact_mod_cast hnorm
    rw [hn, ← hyt]; ring
  have hcop : q.Coprime (reversal (2 * t + 1) (p ^ 2)) := by
    rw [hrev]
    have hd73 : Nat.gcd (q ^ 2) (20 * t ^ 2 - 4 * t + 1) ∣ 73 := by
      rw [hq2]; exact half_third_gcd_dvd_73 (by omega)
    have hdg : Nat.gcd q (20 * t ^ 2 - 4 * t + 1) ∣ 73 :=
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_pow_self q (by decide)))
        (Nat.gcd_dvd_right _ _)).trans hd73
    rcases (Nat.dvd_prime hqp).mp (Nat.gcd_dvd_left q (20 * t ^ 2 - 4 * t + 1)) with h1 | hqeq
    · exact h1
    · rw [hqeq] at hdg
      have hle73 : q ≤ 73 := Nat.le_of_dvd (by decide) hdg
      omega
  refine ⟨h24, h3y, hcop, ?_⟩
  intro r e he2 he18 heq
  change r ^ e = reversal (2 * t + 1) (p ^ 2) at heq
  rw [hrev] at heq
  obtain ⟨d, hd_choice, hd_dvd⟩ : ∃ d, (d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17) ∧ d ∣ e := by
    interval_cases e
    · exact ⟨2, by tauto, by decide⟩
    · exact ⟨3, by tauto, by decide⟩
    · exact ⟨2, by tauto, by decide⟩
    · exact ⟨5, by tauto, by decide⟩
    · exact ⟨2, by tauto, by decide⟩
    · exact ⟨7, by tauto, by decide⟩
    · exact ⟨2, by tauto, by decide⟩
    · exact ⟨3, by tauto, by decide⟩
    · exact ⟨2, by tauto, by decide⟩
    · exact ⟨11, by tauto, by decide⟩
    · exact ⟨2, by tauto, by decide⟩
    · exact ⟨13, by tauto, by decide⟩
    · exact ⟨2, by tauto, by decide⟩
    · exact ⟨3, by tauto, by decide⟩
    · exact ⟨2, by tauto, by decide⟩
    · exact ⟨17, by tauto, by decide⟩
    · exact ⟨2, by tauto, by decide⟩
  obtain ⟨k, rfl⟩ := hd_dvd
  have hpow : (r ^ k) ^ d = 20 * t ^ 2 - 4 * t + 1 := by rw [← pow_mul, Nat.mul_comm, heq]
  exact no_prime_power_small hj hmod (by omega) hyt hd_choice hpow

end A227864.DyadicPellThird

theorem OMA.solution : OMA.R_oeis_a227864_R1_H2_R1_H2_R1.H3 :=
  A227864.DyadicPellThird.main_H3
-- Post-merge submission for merged reduction PR 152881.
