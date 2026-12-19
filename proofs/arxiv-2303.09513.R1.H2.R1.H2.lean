import OMAReductions.R_arxiv_2303_09513_R1_H2_R1
import Mathlib

-- Adapted from merged Apache-2.0 proofs/arxiv-2303.09513.R1.H2.lean
-- The shell-walk parity argument comes from the root proof by @julianibarz.
/- References:
Jonathan Joe and Matt Noble, A Triangle-free, 4-chromatic ℚ³ Euclidean Distance Graph Scavenger Hunt!, 2023, https://arxiv.org/abs/2303.09513
Sergi Galán, The Hadwiger–Nelson problem over number fields, Theorem W and the five-power rotation structure lemma, 2026, https://github.com/decalion89/chromatic-number-of-the-plane/releases/tag/v1.2.0
-/

namespace OMA.RationalDistance

def gaussianPower : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let (a, b) := gaussianPower n
    (3 * a - 4 * b, 4 * a + 3 * b)

lemma gaussianPower_norm (n : ℕ) :
    (gaussianPower n).1 ^ 2 + (gaussianPower n).2 ^ 2 = (5 : ℤ) ^ (2 * n) := by
  induction n with
  | zero => norm_num [gaussianPower]
  | succ n ih =>
    simp only [gaussianPower]
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, ← ih]
    ring

lemma gaussianPower_parity (n : ℕ) :
    (gaussianPower n).1 % 2 = 1 ∧ (gaussianPower n).2 % 2 = 0 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [gaussianPower]; omega

lemma gaussianPower_mod_three (n : ℕ) :
    (((gaussianPower n).1 % 3 = 0) ∧ (gaussianPower n).2 % 3 ≠ 0) ∨
      (((gaussianPower n).2 % 3 = 0) ∧ (gaussianPower n).1 % 3 ≠ 0) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [gaussianPower]
    omega

lemma gaussianPower_mod_five (n : ℕ) :
    (gaussianPower (n + 1)).1 % 5 = 3 ∧ (gaussianPower (n + 1)).2 % 5 = 4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (3 * (gaussianPower (n + 1)).1 - 4 * (gaussianPower (n + 1)).2) % 5 = 3 ∧
      (4 * (gaussianPower (n + 1)).1 + 3 * (gaussianPower (n + 1)).2) % 5 = 4
    omega

def InMiddle (x : ℝ) : Prop := ∃ m : ℤ, 1 / 3 ≤ x - m ∧ x - m ≤ 2 / 3

lemma inMiddle_add_int (x : ℝ) (m : ℤ) : InMiddle (x + m) ↔ InMiddle x := by
  constructor
  · rintro ⟨k, h₁, h₂⟩
    exact ⟨k - m, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨k, h₁, h₂⟩
    exact ⟨k + m, by push_cast; linarith, by push_cast; linarith⟩

lemma inMiddle_neg (x : ℝ) : InMiddle (-x) ↔ InMiddle x := by
  constructor
  · rintro ⟨k, h₁, h₂⟩
    exact ⟨-k - 1, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨k, h₁, h₂⟩
    exact ⟨-k - 1, by push_cast; linarith, by push_cast; linarith⟩

lemma inMiddle_of_unit_interval {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (h : InMiddle x) : 1 / 3 ≤ x ∧ x ≤ 2 / 3 := by
  obtain ⟨m, hm₀, hm₁⟩ := h
  have hlo : (-1 : ℝ) < m := by linarith
  have hhi : (m : ℝ) < 1 := by linarith
  norm_cast at hlo hhi
  have : m = 0 := by omega
  subst m
  simpa using And.intro hm₀ hm₁

lemma inMiddle_offset (s : ℝ) :
    (∀ t : ℝ, InMiddle (t + s) → InMiddle (t - s) → InMiddle t) ∨
      (∀ t : ℝ, InMiddle (t + s) → InMiddle (t - s) → InMiddle (t + 1 / 2)) := by
  let m : ℤ := ⌊s + 1 / 2⌋
  have hs₁ : -(1 / 2 : ℝ) ≤ s - m := by
    have := Int.floor_le (s + 1 / 2)
    linarith
  have hs₂ : s - m ≤ (1 / 2 : ℝ) := by
    have := Int.lt_floor_add_one (s + 1 / 2)
    linarith
  have reduce (t : ℝ) (h₁ : InMiddle (t + s)) (h₂ : InMiddle (t - s)) :
      ∃ n : ℤ, |t - n| ≤ 1 / 2 ∧
        1 / 3 ≤ |t - n| + |s - m| ∧
        |t - n| + |s - m| ≤ 2 / 3 ∧ 1 / 3 ≤ |(|t - n| - |s - m|)| := by
    let n : ℤ := ⌊t + 1 / 2⌋
    have ht : |t - n| ≤ (1 / 2 : ℝ) := by
      have h₃ := Int.floor_le (t + 1 / 2)
      have h₄ := Int.lt_floor_add_one (t + 1 / 2)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hs : |s - m| ≤ (1 / 2 : ℝ) := abs_le.mpr ⟨hs₁, hs₂⟩
    have ha : InMiddle ((t - n) + (s - m)) := by
      apply (inMiddle_add_int _ (n + m)).mp
      convert h₁ using 1
      push_cast
      ring
    have hb : InMiddle ((t - n) - (s - m)) := by
      apply (inMiddle_add_int _ (n - m)).mp
      convert h₂ using 1
      push_cast
      ring
    have ha' := (inMiddle_neg _).mpr ha
    have hb' := (inMiddle_neg _).mpr hb
    have hc : InMiddle (|t - n| + |s - m|) ∧ InMiddle (|t - n| - |s - m|) := by
      rcases le_total 0 (t - n) with h | h <;> rcases le_total 0 (s - m) with h' | h'
      · simpa [abs_of_nonneg h, abs_of_nonneg h'] using And.intro ha hb
      · rw [abs_of_nonneg h, abs_of_nonpos h']
        exact ⟨by convert hb using 1; ring, by convert ha using 1; ring⟩
      · rw [abs_of_nonpos h, abs_of_nonneg h']
        exact ⟨by convert hb' using 1; ring, by convert ha' using 1; ring⟩
      · rw [abs_of_nonpos h, abs_of_nonpos h']
        exact ⟨by convert ha' using 1; ring, by convert hb' using 1; ring⟩
    have hsum := inMiddle_of_unit_interval (show 0 ≤ |t - n| + |s - m| by positivity)
      (by linarith) hc.1
    have hd : InMiddle (|(|t - n| - |s - m|)|) := by
      rcases le_total 0 (|t - n| - |s - m|) with h | h
      · simpa [abs_of_nonneg h] using hc.2
      · rw [abs_of_nonpos h]
        exact (inMiddle_neg _).mpr hc.2
    refine ⟨n, ht, hsum.1, hsum.2, (inMiddle_of_unit_interval (abs_nonneg _) ?_ hd).1⟩
    have hab := abs_sub (|t - n|) (|s - m|)
    simp only [abs_abs] at hab
    exact hab.trans (by linarith)
  by_cases hs : |s - m| < 1 / 3
  · left
    intro t h₁ h₂
    obtain ⟨n, ht, -, -, hd⟩ := reduce t h₁ h₂
    have hlo : 1 / 3 ≤ |t - n| := by
      rcases abs_cases (|t - n| - |s - m|) with h | h <;>
        rw [h.1] at hd <;> linarith [abs_nonneg (t - n), abs_nonneg (s - m)]
    rcases abs_cases (t - n) with h | h
    · exact ⟨n, by linarith, by linarith⟩
    · refine ⟨n - 1, ?_, ?_⟩ <;> push_cast <;> linarith
  · right
    intro t h₁ h₂
    obtain ⟨n, ht, -, hh, hd⟩ := reduce t h₁ h₂
    have hsmall : |t - n| ≤ (1 / 6 : ℝ) := by
      have hs' : |s - m| ≤ (1 / 2 : ℝ) := abs_le.mpr ⟨hs₁, hs₂⟩
      rcases abs_cases (|t - n| - |s - m|) with h | h <;>
        rw [h.1] at hd <;> linarith
    exact ⟨n, by linarith [(abs_le.mp hsmall).1], by linarith [(abs_le.mp hsmall).2]⟩


def RotationBounds (k : ℕ) (p q : ℝ) : Prop :=
  ∀ j ≤ k, ∀ e : ℤ, e = 1 ∨ e = -1 →
    let a := (gaussianPower j).1
    let b := e * (gaussianPower j).2
    InMiddle ((a * p + b * q) / 5 ^ j) ∧ InMiddle ((a * q - b * p) / 5 ^ j)

def RotationApproximation (k : ℕ) (p q : ℝ) : Prop :=
  ∃ a b : ℤ, ∃ x y : ℝ, p = 5 ^ k / 6 * a + x ∧ q = 5 ^ k / 6 * b + y ∧
    ((a % 6 = 3 ∧ b % 6 = 3 ∧ x ^ 2 + y ^ 2 < 1 / 18) ∨
     (a % 6 ∈ ({2, 4} : Finset ℤ) ∧ b % 6 ∈ ({2, 4} : Finset ℤ) ∧ x = 0 ∧ y = 0))

lemma approximation_zero {p q : ℝ} (h : RotationBounds 0 p q) :
    RotationApproximation 0 p q := by
  have ⟨hp, hq⟩ := h 0 le_rfl 1 (Or.inl rfl)
  simp [gaussianPower] at hp hq
  obtain ⟨m, hm, hm'⟩ := hp
  obtain ⟨n, hn, hn'⟩ := hq
  let x := p - m - 1 / 2
  let y := q - n - 1 / 2
  have hx : -(1 / 6 : ℝ) ≤ x ∧ x ≤ 1 / 6 := by dsimp [x]; constructor <;> linarith
  have hy : -(1 / 6 : ℝ) ≤ y ∧ y ≤ 1 / 6 := by dsimp [y]; constructor <;> linarith
  by_cases hxy : x ^ 2 + y ^ 2 < 1 / 18
  · refine ⟨6 * m + 3, 6 * n + 3, x, y, ?_, ?_, Or.inl ⟨by omega, by omega, hxy⟩⟩ <;>
      simp [x, y] <;> ring
  · have sq_bound (z : ℝ) (hz : -(1 / 6 : ℝ) ≤ z ∧ z ≤ 1 / 6) : z ^ 2 ≤ 1 / 36 := by
      have ha : 0 ≤ z + 1 / 6 := by linarith [hz.1]
      have hb : 0 ≤ 1 / 6 - z := by linarith [hz.2]
      nlinarith [mul_nonneg ha hb]
    have hx2 := sq_bound x hx
    have hy2 := sq_bound y hy
    have hx' : (x - 1 / 6) * (x + 1 / 6) = 0 := by nlinarith
    have hy' : (y - 1 / 6) * (y + 1 / 6) = 0 := by nlinarith
    have boundary (z : ℝ) (j : ℤ) (hz : (z - j - 1 / 2 - 1 / 6) * (z - j - 1 / 2 + 1 / 6) = 0) :
        ∃ a : ℤ, z = (1 / 6 : ℝ) * a ∧ a % 6 ∈ ({2, 4} : Finset ℤ) := by
      rcases mul_eq_zero.mp hz with hj | hj
      · exact ⟨6 * j + 4, by push_cast; linarith, by simp <;> omega⟩
      · exact ⟨6 * j + 2, by push_cast; linarith, by simp <;> omega⟩
    obtain ⟨a, ha, ha'⟩ := boundary p m hx'
    obtain ⟨b, hb, hb'⟩ := boundary q n hy'
    exact ⟨a, b, 0, 0, by simpa using ha, by simpa using hb, Or.inr ⟨ha', hb', rfl, rfl⟩⟩

lemma half_phase_carry {g X : ℤ} {s : ℝ} (hg : g % 2 = 1)
    (h : InMiddle (g / 2 + X / 5 + s)) :
    ∃ u : ℤ, u % 5 = X % 5 ∧ -(1 / 6 : ℝ) ≤ u / 5 + s ∧ u / 5 + s ≤ 1 / 6 := by
  obtain ⟨m, h₁, h₂⟩ := h
  have hge : g = 2 * (g / 2) + 1 := by omega
  have hgr : (g : ℝ) = 2 * ((g / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hge
  refine ⟨X + 5 * (g / 2 - m), by omega, ?_, ?_⟩ <;> push_cast <;> linarith

lemma third_phase_carry {g X : ℤ} (hg₁ : g % 2 = 0) (hg₂ : g % 3 ≠ 0)
    (h : InMiddle (g / 6 + X / 5)) : X % 5 = 0 ∨ X % 5 = 1 ∨ X % 5 = 4 := by
  obtain ⟨m, h₁, h₂⟩ := h
  have hlo : (10 : ℝ) ≤ 5 * g + 6 * X - 30 * m := by linarith
  have hhi : (5 : ℝ) * g + 6 * X - 30 * m ≤ 20 := by linarith
  norm_cast at hlo hhi
  have hg : g % 6 = 2 ∨ g % 6 = 4 := by omega
  rcases hg with hg | hg <;> omega

lemma carry_sq {a : ℤ} {x : ℝ} (h₁ : -(1 / 6 : ℝ) ≤ a / 5 + x)
    (h₂ : a / 5 + x ≤ 1 / 6) {n : ℤ} (hn : 0 ≤ n) (ha : n ≤ |a|) :
    ((n : ℝ) / 5 - 1 / 6) ≤ |x| := by
  rcases abs_cases a with h | h
  · have : (n : ℝ) ≤ a := by exact_mod_cast (h.1 ▸ ha)
    linarith [neg_abs_le x]
  · have : (n : ℝ) ≤ -a := by exact_mod_cast (h.1 ▸ ha)
    linarith [le_abs_self x]

lemma gaussian_carry {u v : ℤ} {x y : ℝ}
    (hcong : (u + 2 * v) % 5 = 0 ∨ (u - 2 * v) % 5 = 0)
    (hx₁ : -(1 / 6 : ℝ) ≤ u / 5 + x) (hx₂ : (u : ℝ) / 5 + x ≤ 1 / 6)
    (hy₁ : -(1 / 6 : ℝ) ≤ v / 5 + y) (hy₂ : (v : ℝ) / 5 + y ≤ 1 / 6)
    (hxy : x ^ 2 + y ^ 2 < 1 / 18) : u % 5 = 0 ∧ v % 5 = 0 := by
  by_contra hc
  have hu : u ≠ 0 := by rintro rfl; apply hc; omega
  have hv : v ≠ 0 := by rintro rfl; apply hc; omega
  have hbig : 2 ≤ |u| ∨ 2 ≤ |v| := by
    by_contra h
    simp only [not_or, not_le] at h
    simp only [abs_lt] at h
    have hu' : u = 1 ∨ u = -1 := by omega
    have hv' : v = 1 ∨ v = -1 := by omega
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> norm_num at hcong
  have hu₁ : 1 ≤ |u| := by rcases abs_cases u with h | h <;> omega
  have hv₁ : 1 ≤ |v| := by rcases abs_cases v with h | h <;> omega
  have hx := carry_sq hx₁ hx₂ (n := 1) (by decide) hu₁
  have hy := carry_sq hy₁ hy₂ (n := 1) (by decide) hv₁
  rcases hbig with hu₂ | hv₂
  · have hx' := carry_sq hx₁ hx₂ (n := 2) (by decide) hu₂
    norm_num at hx' hy
    have hx'' : (7 / 30 : ℝ) ≤ |x| := by linarith
    have hy'' : (1 / 30 : ℝ) ≤ |y| := by linarith
    have hxs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 30) hx'' 2
    have hys := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 30) hy'' 2
    rw [sq_abs] at hxs hys
    linarith
  · have hy' := carry_sq hy₁ hy₂ (n := 2) (by decide) hv₂
    norm_num at hy' hx
    have hx'' : (1 / 30 : ℝ) ≤ |x| := by linarith
    have hy'' : (7 / 30 : ℝ) ≤ |y| := by linarith
    have hxs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 30) hx'' 2
    have hys := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 30) hy'' 2
    rw [sq_abs] at hxs hys
    linarith

lemma gaussian_linear_carry {a b r t U V : ℤ} {x y N : ℝ} (hN : 0 < N)
    (ha : a % 2 = 1) (hb : b % 2 = 0)
    (hmod : (a - 2 * b) % 5 = 0 ∧ (2 * a + b) % 5 = 0 ∨
      (a + 2 * b) % 5 = 0 ∧ (2 * a - b) % 5 = 0)
    (hab₃ : (a % 3 = 0 ∧ b % 3 ≠ 0) ∨ (b % 3 = 0 ∧ a % 3 ≠ 0))
    (hnorm : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (5 * N) ^ 2)
    (hfamily : (r = 3 ∧ t = 3 ∧ x ^ 2 + y ^ 2 < 1 / 18) ∨
      (r ∈ ({2, 4} : Finset ℤ) ∧ t ∈ ({2, 4} : Finset ℤ) ∧ x = 0 ∧ y = 0))
    (h₁ : InMiddle (((a * r + b * t : ℤ) : ℝ) / 6 + ((a * U + b * V : ℤ) : ℝ) / 5 +
      (a * x + b * y) / (5 * N)))
    (h₂ : InMiddle (((a * t - b * r : ℤ) : ℝ) / 6 + ((a * V - b * U : ℤ) : ℝ) / 5 +
      (a * y - b * x) / (5 * N))) :
    (a * U + b * V) % 5 = 0 := by
  let X := a * U + b * V
  let Y := a * V - b * U
  have hXY : (X + 2 * Y) % 5 = 0 ∨ (X - 2 * Y) % 5 = 0 := by
    rcases hmod with h | h
    · left
      rw [show X + 2 * Y = (a - 2 * b) * U + (2 * a + b) * V by dsimp [X, Y]; ring,
        Int.add_emod, Int.mul_emod (a - 2 * b), Int.mul_emod (2 * a + b), h.1, h.2]
      simp
    · right
      rw [show X - 2 * Y = (a + 2 * b) * U - (2 * a - b) * V by dsimp [X, Y]; ring,
        Int.sub_emod, Int.mul_emod (a + 2 * b), Int.mul_emod (2 * a - b), h.1, h.2]
      simp
  rcases hfamily with ⟨rfl, rfl, hxy⟩ | ⟨hr, ht, rfl, rfl⟩
  · have h₁' : InMiddle (((a + b : ℤ) : ℝ) / 2 + (X : ℝ) / 5 + (a * x + b * y) / (5 * N)) := by
      convert h₁ using 1
      dsimp [X]
      push_cast
      ring
    have h₂' : InMiddle (((a - b : ℤ) : ℝ) / 2 + (Y : ℝ) / 5 + (a * y - b * x) / (5 * N)) := by
      convert h₂ using 1
      dsimp [Y]
      push_cast
      ring
    obtain ⟨u, hu, hu₁, hu₂⟩ := half_phase_carry (show (a + b) % 2 = 1 by omega) h₁'
    obtain ⟨v, hv, hv₁, hv₂⟩ := half_phase_carry (show (a - b) % 2 = 1 by omega) h₂'
    have hn : ((a * x + b * y) / (5 * N)) ^ 2 + ((a * y - b * x) / (5 * N)) ^ 2 < 1 / 18 := by
      rw [div_pow, div_pow, ← add_div,
        show ((a : ℝ) * x + b * y) ^ 2 + (a * y - b * x) ^ 2 =
          ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (x ^ 2 + y ^ 2) by ring, hnorm]
      calc
        _ = x ^ 2 + y ^ 2 := by field_simp
        _ < _ := hxy
    have h := gaussian_carry (show (u + 2 * v) % 5 = 0 ∨ (u - 2 * v) % 5 = 0 by omega)
      hu₁ hu₂ hv₁ hv₂ hn
    omega
  · simp only [mul_zero, add_zero, sub_zero, zero_div] at h₁ h₂
    have hdiv (r t : ℤ) (hr : r = 2 ∨ r = 4) (ht : t = 2 ∨ t = 4) :
        (a * r + b * t) % 2 = 0 ∧ (a * r + b * t) % 3 ≠ 0 := by
      rcases hr with rfl | rfl <;> rcases ht with rfl | rfl <;> omega
    have hdiv' (r t : ℤ) (hr : r = 2 ∨ r = 4) (ht : t = 2 ∨ t = 4) :
        (a * t - b * r) % 2 = 0 ∧ (a * t - b * r) % 3 ≠ 0 := by
      rcases hr with rfl | rfl <;> rcases ht with rfl | rfl <;> omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr ht
    have hX := third_phase_carry (hdiv r t hr ht).1 (hdiv r t hr ht).2 h₁
    have hY := third_phase_carry (hdiv' r t hr ht).1 (hdiv' r t hr ht).2 h₂
    change X % 5 = 0 ∨ X % 5 = 1 ∨ X % 5 = 4 at hX
    change Y % 5 = 0 ∨ Y % 5 = 1 ∨ Y % 5 = 4 at hY
    change X % 5 = 0
    omega

lemma paired_mod_five {U V : ℤ}
    (hp : (3 * (U % 5) % 5 + 4 * (V % 5) % 5) % 5 = 0)
    (hm : (3 * (U % 5) % 5 - 4 * (V % 5) % 5) % 5 = 0) :
    U % 5 = 0 ∧ V % 5 = 0 := by omega

lemma approximation_next_digits {E r U : ℤ} (he : E = 5 * r + 6 * U) (hu : U % 5 = 0) :
    E = 5 * (r + 6 * (U / 5)) := by omega

lemma approximation_step {k : ℕ} {p q : ℝ} (hr : RotationApproximation k p q)
    (h : RotationBounds (k + 1) p q) : RotationApproximation (k + 1) p q := by
  obtain ⟨E, F, x, y, rfl, rfl, htype⟩ := hr
  let N : ℝ := 5 ^ k
  have hN : 0 < N := by dsimp [N]; positivity
  have hN' : (5 : ℝ) ^ (k + 1) = 5 * N := by simp [N, pow_succ, mul_comm]
  let r := (5 * E) % 6
  let t := (5 * F) % 6
  let U := (E - 5 * r) / 6
  let V := (F - 5 * t) / 6
  have hE : E = 5 * r + 6 * U := by omega
  have hF : F = 5 * t + 6 * V := by omega
  have hfamily : (r = 3 ∧ t = 3 ∧ x ^ 2 + y ^ 2 < 1 / 18) ∨
      (r ∈ ({2, 4} : Finset ℤ) ∧ t ∈ ({2, 4} : Finset ℤ) ∧ x = 0 ∧ y = 0) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at htype ⊢
    rcases htype with htype | htype
    · exact Or.inl ⟨by omega, by omega, htype.2.2⟩
    · exact Or.inr ⟨by omega, by omega, htype.2.2⟩
  let a := (gaussianPower (k + 1)).1
  let b := (gaussianPower (k + 1)).2
  have ⟨ha, hb⟩ : a % 2 = 1 ∧ b % 2 = 0 := gaussianPower_parity (k + 1)
  have ⟨ha₅, hb₅⟩ : a % 5 = 3 ∧ b % 5 = 4 := gaussianPower_mod_five k
  have hab₃ : (a % 3 = 0 ∧ b % 3 ≠ 0) ∨ (b % 3 = 0 ∧ a % 3 ≠ 0) :=
    gaussianPower_mod_three (k + 1)
  have hnorm : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (5 * N) ^ 2 := by
    rw [← hN', ← pow_mul, mul_comm (k + 1)]
    exact_mod_cast gaussianPower_norm (k + 1)
  have step (b' : ℤ) (he : b' = b ∨ b' = -b)
      (hc₁ : InMiddle ((a * (N / 6 * E + x) + b' * (N / 6 * F + y)) / (5 * N)))
      (hc₂ : InMiddle ((a * (N / 6 * F + y) - b' * (N / 6 * E + x)) / (5 * N))) :
      (a * U + b' * V) % 5 = 0 := by
    have e₁ : (a * (N / 6 * E + x) + b' * (N / 6 * F + y)) / (5 * N) =
      ((a * r + b' * t : ℤ) : ℝ) / 6 + ((a * U + b' * V : ℤ) : ℝ) / 5 +
        (a * x + b' * y) / (5 * N) := by
      rw [hE, hF]
      push_cast
      field_simp
      ring
    have e₂ : (a * (N / 6 * F + y) - b' * (N / 6 * E + x)) / (5 * N) =
      ((a * t - b' * r : ℤ) : ℝ) / 6 + ((a * V - b' * U : ℤ) : ℝ) / 5 +
        (a * y - b' * x) / (5 * N) := by
      rw [hE, hF]
      push_cast
      field_simp
      ring
    rw [e₁] at hc₁
    rw [e₂] at hc₂
    exact gaussian_linear_carry hN ha (by omega) (by omega) (by omega)
      (by rcases he with rfl | rfl <;> simpa using hnorm) hfamily hc₁ hc₂
  have hp := h (k + 1) le_rfl 1 (Or.inl rfl)
  have hm := h (k + 1) le_rfl (-1) (Or.inr rfl)
  change InMiddle ((a * (N / 6 * E + x) + (1 * b : ℤ) * (N / 6 * F + y)) /
      (5 : ℝ) ^ (k + 1)) ∧
    InMiddle ((a * (N / 6 * F + y) - (1 * b : ℤ) * (N / 6 * E + x)) /
      (5 : ℝ) ^ (k + 1)) at hp
  change InMiddle ((a * (N / 6 * E + x) + (-1 * b : ℤ) * (N / 6 * F + y)) /
      (5 : ℝ) ^ (k + 1)) ∧
    InMiddle ((a * (N / 6 * F + y) - (-1 * b : ℤ) * (N / 6 * E + x)) /
      (5 : ℝ) ^ (k + 1)) at hm
  simp only [hN', one_mul, neg_mul] at hp hm
  have hp₅ := step b (Or.inl rfl) hp.1 hp.2
  have hm₅ := step (-b) (Or.inr rfl) hm.1 hm.2
  simp only [neg_mul, ← sub_eq_add_neg] at hm₅
  rw [Int.add_emod, Int.mul_emod a, Int.mul_emod b, ha₅, hb₅] at hp₅
  rw [Int.sub_emod, Int.mul_emod a, Int.mul_emod b, ha₅, hb₅] at hm₅
  obtain ⟨hu, hv⟩ := paired_mod_five hp₅ hm₅
  have hE' := approximation_next_digits hE hu
  have hF' := approximation_next_digits hF hv
  refine ⟨r + 6 * (U / 5), t + 6 * (V / 5), x, y, ?_, ?_, ?_⟩
  · rw [hN', hE']
    push_cast
    ring
  · rw [hN', hF']
    push_cast
    ring
  · clear h hp hm hp₅ hm₅ step hnorm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfamily ⊢
    rcases hfamily with hfamily | hfamily
    · exact Or.inl ⟨by omega, by omega, hfamily.2.2⟩
    · exact Or.inr ⟨by omega, by omega, hfamily.2.2⟩

lemma rotation_approximation (k : ℕ) {p q : ℝ} (h : RotationBounds k p q) :
    RotationApproximation k p q := by
  induction k with
  | zero => exact approximation_zero h
  | succ k ih => exact approximation_step (ih (fun j hj => h j (by omega))) h

lemma five_pow_mod_two (k : ℕ) : (5 : ℤ) ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Int.mul_emod, ih]; decide

lemma rotation_round (k : ℕ) {p q : ℝ} (h : RotationBounds k p q) :
    ∃ m : ℤ, ∃ x : ℝ, p = (5 : ℝ) ^ k / 6 * m + x ∧ |x| ≤ 1 / 6 := by
  obtain ⟨m, n, x, y, hp, -, hx⟩ := rotation_approximation k h
  refine ⟨m, x, hp, ?_⟩
  rcases hx with ⟨hm, -, hsq⟩ | ⟨-, -, rfl, -⟩
  · have hx : -(1 / 4 : ℝ) ≤ x ∧ x ≤ 1 / 4 := by
      constructor <;> nlinarith [sq_nonneg y]
    have hp' : InMiddle p := by
      have := (h 0 (by omega) 1 (Or.inl rfl)).1
      simpa [gaussianPower] using this
    have hk := five_pow_mod_two k
    have htwice : ((5 : ℤ) ^ k * m) % 6 = 3 := by
      rw [Int.mul_emod, hm]
      have hp : (5 : ℤ) ^ k % 6 % 2 = 1 := by omega
      omega
    let j := ((5 : ℤ) ^ k * m) / 6
    have hj : (5 : ℤ) ^ k * m = 6 * j + 3 := by omega
    have hpr : p = (1 / 2 + x) + j := by
      have hj' : ((5 : ℝ) ^ k) * m = 6 * (j : ℝ) + 3 := by exact_mod_cast hj
      rw [hp]
      linarith
    rw [hpr, inMiddle_add_int] at hp'
    have hh := inMiddle_of_unit_interval (by linarith [hx.1]) (by linarith [hx.2]) hp'
    exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  · norm_num

end OMA.RationalDistance

namespace OMA.RationalDistance
open Finset Filter Topology

section Winding
variable {G : Type*} [AddCommGroup G]

def edgeSign (c : G → ZMod 3) (g s : G) : ℤ :=
  if c (g + s) - c g = 1 then 1 else -1

lemma edgeSign_values (c : G → ZMod 3) (g s : G) :
    edgeSign c g s = 1 ∨ edgeSign c g s = -1 := by
  unfold edgeSign
  split_ifs <;> simp

lemma edgeSign_residue {c : G → ZMod 3} {g s : G} (h : c (g + s) ≠ c g) :
    ((edgeSign c g s : ℤ) : ZMod 3) = c (g + s) - c g := by
  have hcases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = -1 := by decide
  rcases hcases (c (g + s) - c g) with h₀ | h₁ | h₂
  · exact False.elim (h (sub_eq_zero.mp h₀))
  · simp [edgeSign, h₁]
  · rw [edgeSign, h₂, if_neg (by decide : (-1 : ZMod 3) ≠ 1)]
    norm_cast

lemma color_residue_zero {n : ℤ} (h : (n : ZMod 3) = 0) : (3 : ℤ) ∣ n := by
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp h

def walkSign (c : G → ZMod 3) : G → List G → ℤ
  | _, [] => 0
  | g, s :: l => edgeSign c g s + walkSign c (g + s) l

lemma walkSign_append (c : G → ZMod 3) (l l' : List G) (g : G) :
    walkSign c g (l ++ l') = walkSign c g l + walkSign c (g + l.sum) l' := by
  induction l generalizing g with
  | nil => simp [walkSign]
  | cons s l ih => simp [walkSign, ih, add_assoc]

variable {c : G → ZMod 3} {S : Set G}

lemma walkSign_residue (hc : ∀ g, ∀ s ∈ S, c (g + s) ≠ c g)
    (l : List G) (g : G) (hl : ∀ s ∈ l, s ∈ S) :
    ((walkSign c g l : ℤ) : ZMod 3) = c (g + l.sum) - c g := by
  induction l generalizing g with
  | nil => simp [walkSign]
  | cons x l ih =>
    simp only [walkSign, Int.cast_add, edgeSign_residue (hc g x (hl x (by simp))),
      ih (g + x) (fun y hy => hl y (by simp [hy])), List.sum_cons, ← add_assoc]
    abel

lemma walkSign_parity (c : G → ZMod 3) (l : List G) (g : G) :
    walkSign c g l % 2 = (l.length : ℤ) % 2 := by
  induction l generalizing g with
  | nil => simp [walkSign]
  | cons s l ih =>
    simp only [walkSign, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hh := ih (g + s)
    rcases edgeSign_values c g s with h | h <;> omega

lemma walkSign_permutation (hc : ∀ g, ∀ s ∈ S, c (g + s) ≠ c g)
    {l l' : List G} (he : l.Perm l') (g : G) (hl : ∀ s ∈ l, s ∈ S) :
    walkSign c g l = walkSign c g l' := by
  induction he generalizing g with
  | nil => rfl
  | cons s hp ih =>
    simp only [walkSign]
    rw [ih (g + s) (fun x hx => hl x (by simp [hx]))]
  | swap s t l =>
    have hs := hl s (by simp)
    have ht := hl t (by simp)
    have hp := walkSign_residue hc [t, s] g (by simpa using And.intro ht hs)
    have hp' := walkSign_residue hc [s, t] g (by simpa using And.intro hs ht)
    have hcomm : g + t + s = g + s + t := add_right_comm _ _ _
    have hd : (3 : ℤ) ∣ (edgeSign c g t + edgeSign c (g + t) s) -
        (edgeSign c g s + edgeSign c (g + s) t) := by
      apply color_residue_zero
      simp only [walkSign, add_zero, List.sum_cons, List.sum_nil, ← add_assoc, hcomm] at hp hp'
      push_cast at hp hp' ⊢
      rw [hp, hp', sub_self]
    simp only [walkSign, hcomm]
    rcases edgeSign_values c g t with h₁ | h₁ <;> rcases edgeSign_values c (g + t) s with h₂ | h₂ <;>
      rcases edgeSign_values c g s with h₃ | h₃ <;> rcases edgeSign_values c (g + s) t with h₄ | h₄ <;> omega
  | trans he he' ih ih' =>
    exact (ih g hl).trans (ih' g (fun s hs => hl s (he.symm.subset hs)))

lemma walkSign_closed_translation (hS : ∀ s ∈ S, -s ∈ S)
    (hc : ∀ g, ∀ s ∈ S, c (g + s) ≠ c g) {l : List G}
    (hl : ∀ s ∈ l, s ∈ S) (hzero : l.sum = 0)
    {t : G} (ht : t ∈ AddSubgroup.closure S) (g : G) : walkSign c (g + t) l = walkSign c g l := by
  induction ht using AddSubgroup.closure_induction generalizing g with
  | mem s hs =>
    have h :=
      walkSign_permutation hc (List.perm_middle (l₁ := l) (a := s) (l₂ := [-s])) g
        (by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hl x hx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hs
            · exact hS s hs)
    simp only [walkSign_append, hzero, add_zero, walkSign] at h
    omega
  | zero => rw [add_zero]
  | add x y _ _ ihx ihy => rw [← add_assoc, ihy, ihx]
  | neg x _ ih =>
    have h := ih (g + -x)
    rw [neg_add_cancel_right] at h
    exact h.symm

end Winding

section Averages
variable {G : Type*} [AddCommGroup G]

noncomputable def lineAverage (n : ℕ) (v : G) (f : G → ℝ) (x : G) : ℝ :=
  (∑ i ∈ range (n + 1), f (x + i • v)) / ((n : ℝ) + 1)

noncomputable def boxAverage (n : ℕ) : List G → (G → ℝ) → G → ℝ
  | [], f => f
  | v :: l, f => lineAverage n v (boxAverage n l f)

lemma lineAverage_bound (n : ℕ) (v : G) (f : G → ℝ) (x : G) {M : ℝ}
    (h : ∀ y, |f y| ≤ M) : |lineAverage n v f x| ≤ M := by
  unfold lineAverage
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc
    _ ≤ ∑ i ∈ range (n + 1), |f (x + i • v)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range (n + 1), M := sum_le_sum (fun _ _ => h _)
    _ = _ := by simp [mul_comm, nsmul_eq_mul]

lemma boxAverage_bound (n : ℕ) (l : List G) (f : G → ℝ) {M : ℝ}
    (h : ∀ y, |f y| ≤ M) : ∀ x, |boxAverage n l f x| ≤ M := by
  induction l with
  | nil => exact h
  | cons v l ih => exact fun x => lineAverage_bound n v _ x ih

lemma boxAverage_translate (n : ℕ) (l : List G) (f : G → ℝ) (v : G) :
    boxAverage n l (fun x => f (x + v)) = fun x => boxAverage n l f (x + v) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    funext x
    simp only [boxAverage, ih, lineAverage, add_right_comm]

lemma boxAverage_add (n : ℕ) (l : List G) (f g : G → ℝ) :
    boxAverage n l (fun x => f x + g x) = fun x => boxAverage n l f x + boxAverage n l g x := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    funext x
    simp only [boxAverage, ih, lineAverage, sum_add_distrib, add_div]

lemma lineAverage_step (n : ℕ) (v : G) (f : G → ℝ) (x : G) {M : ℝ}
    (h : ∀ y, |f y| ≤ M) :
    |lineAverage n v f (x + v) - lineAverage n v f x| ≤ 2 * M / ((n : ℝ) + 1) := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [lineAverage, ← sub_div, abs_div, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  have ht : (∑ i ∈ range (n + 1), f (x + v + i • v)) -
      ∑ i ∈ range (n + 1), f (x + i • v) = f (x + (n + 1) • v) - f x := by
    simpa [sum_sub_distrib, add_assoc, succ_nsmul'] using
      (Finset.sum_range_sub (fun i : ℕ => f (x + i • v)) (n + 1))
  rw [ht]
  exact (abs_sub _ _).trans (by linarith [h (x + (n + 1) • v), h x])

lemma boxAverage_step (n : ℕ) (l : List G) (f : G → ℝ) (x v : G) (hv : v ∈ l)
    {M : ℝ} (h : ∀ y, |f y| ≤ M) :
    |boxAverage n l f (x + v) - boxAverage n l f x| ≤ 2 * M / ((n : ℝ) + 1) := by
  induction l generalizing x with
  | nil => simp at hv
  | cons w l ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact lineAverage_step n v _ x (boxAverage_bound n l f h)
    · have h' := lineAverage_bound n w (fun y => boxAverage n l f (y + v) - boxAverage n l f y)
        x (ih · hv)
      simpa only [boxAverage, lineAverage, ← sub_div, ← sum_sub_distrib, add_right_comm] using h'

lemma boxAverage_constant_on (n : ℕ) (l : List G) (H : AddSubgroup G)
    (hl : ∀ v ∈ l, v ∈ H) {f : G → ℝ} {b : ℝ} (hf : ∀ x ∈ H, f x = b)
    (x : G) (hx : x ∈ H) : boxAverage n l f x = b := by
  induction l generalizing x with
  | nil => exact hf x hx
  | cons v l ih =>
    have ht i : boxAverage n l f (x + i • v) = b :=
      ih (fun w hw => hl w (by simp [hw])) _ (H.add_mem hx (H.nsmul_mem (hl v (by simp)) _))
    simp only [boxAverage, lineAverage, ht, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

noncomputable def boxMean (l : List G) (f : G → ℝ) : ℝ :=
  Filter.limUnder (hyperfilter ℕ) (fun n => boxAverage n l f 0)

lemma boxMean_tendsto (l : List G) (f : G → ℝ) {M : ℝ} (h : ∀ x, |f x| ≤ M) :
    Tendsto (fun n => boxAverage n l f 0) (hyperfilter ℕ) (𝓝 (boxMean l f)) := by
  obtain ⟨y, hy, hlim⟩ := (isCompact_Icc (a := -M) (b := M)).ultrafilter_le_nhds
    ((hyperfilter ℕ).map (fun n => boxAverage n l f 0)) (by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      exact univ_mem' (fun n => abs_le.mp (boxAverage_bound n l f h 0)))
  have ht : Tendsto (fun n => boxAverage n l f 0) (hyperfilter ℕ) (𝓝 y) := hlim
  unfold boxMean
  rwa [ht.limUnder_eq]

lemma boxMean_bound (l : List G) (f : G → ℝ) {M : ℝ} (h : ∀ x, |f x| ≤ M) :
    |boxMean l f| ≤ M := by
  exact le_of_tendsto' ((boxMean_tendsto l f h).abs) (fun n => boxAverage_bound n l f h 0)

lemma boxMean_add (l : List G) (f g : G → ℝ) {M N : ℝ}
    (hf : ∀ x, |f x| ≤ M) (hg : ∀ x, |g x| ≤ N) :
    boxMean l (fun x => f x + g x) = boxMean l f + boxMean l g := by
  have h : ∀ x, |f x + g x| ≤ M + N :=
    fun x => (abs_add_le _ _).trans (add_le_add (hf x) (hg x))
  apply tendsto_nhds_unique (boxMean_tendsto l _ h)
  simpa only [boxAverage_add] using (boxMean_tendsto l _ hf).add (boxMean_tendsto l _ hg)

lemma boxMean_translate (l : List G) (f : G → ℝ) (v : G) (hv : v ∈ l)
    {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    boxMean l (fun x => f (x + v)) = boxMean l f := by
  have hU : (hyperfilter ℕ : Filter ℕ) ≤ atTop :=
    hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le
  have hsmall : Tendsto (fun n : ℕ => 2 * M / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * M)
    rw [mul_zero] at h
    exact (h.congr (fun _ => by ring)).mono_left hU
  have hb n : |boxAverage n l (fun x => f (x + v)) 0 - boxAverage n l f 0| ≤ 2 * M / (n + 1) := by
    rw [boxAverage_translate]
    exact boxAverage_step n l f 0 v hv hf
  have hlim := (boxMean_tendsto l _ (fun x => hf (x + v))).sub (boxMean_tendsto l _ hf)
  have hab := le_of_tendsto_of_tendsto hlim.abs hsmall (Eventually.of_forall hb)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hab (abs_nonneg _)))

lemma boxMean_constant_on (l : List G) (H : AddSubgroup G) (hl : ∀ v ∈ l, v ∈ H)
    {f : G → ℝ} {b M : ℝ} (hf : ∀ x ∈ H, f x = b) (hM : ∀ x, |f x| ≤ M) :
    boxMean l f = b := by
  apply tendsto_nhds_unique (boxMean_tendsto l _ hM)
  exact (show Tendsto (fun _ : ℕ => b) (hyperfilter ℕ) (𝓝 b) from tendsto_const_nhds).congr
    (fun n => (boxAverage_constant_on n l H hl hf 0 H.zero_mem).symm)

end Averages

section Character
variable {G : Type*} [AddCommGroup G]

lemma sign_bound (c : G → ZMod 3) (g s : G) : |(edgeSign c g s : ℝ)| ≤ 1 := by
  rcases edgeSign_values c g s with h | h <;> simp [h]

lemma walkSign_bound (c : G → ZMod 3) (l : List G) (g : G) :
    |(walkSign c g l : ℝ)| ≤ l.length := by
  induction l generalizing g with
  | nil => simp [walkSign]
  | cons s l ih =>
    simp only [walkSign, Int.cast_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans (by linarith [sign_bound c g s, ih (g + s)])

lemma mean_walkSign (c : G → ZMod 3) (steps l : List G) (hl : ∀ s ∈ l, s ∈ steps) :
    boxMean steps (fun g => (walkSign c g l : ℝ)) =
      (l.map fun s => boxMean steps (fun g => (edgeSign c g s : ℝ))).sum := by
  induction l with
  | nil => simp only [walkSign, Int.cast_zero, List.map_nil, List.sum_nil]
           exact boxMean_constant_on steps ⊤ (by simp) (by simp) (M := 0) (by simp)
  | cons s l ih =>
    simp only [walkSign, Int.cast_add, List.map_cons, List.sum_cons]
    rw [boxMean_add _ _ _ (fun g => sign_bound c g s) (fun g => walkSign_bound c l (g + s)),
      boxMean_translate _ _ _ (hl s (by simp)) (fun g => walkSign_bound c l g),
      ih (fun v hv => hl v (by simp [hv]))]

lemma negated_directions_sum (l : List G) : (l.map Neg.neg).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons v l ih => simp [ih, add_comm]

lemma list_of_generators {S : Set G} (hS : ∀ s ∈ S, -s ∈ S) {g : G}
    (hg : g ∈ AddSubgroup.closure S) : ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.sum = g := by
  induction hg using AddSubgroup.closure_induction with
  | mem v hv => exact ⟨[v], by simpa using hv, by simp⟩
  | zero => exact ⟨[], by simp, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨l, hl, rfl⟩ := ihx
    obtain ⟨l', hl', rfl⟩ := ihy
    exact ⟨l ++ l', fun s hs => (List.mem_append.mp hs).elim (hl s) (hl' s), List.sum_append ..⟩
  | neg x _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨l.map Neg.neg, by
      intro s hs
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
      exact hS v (hl v hv), negated_directions_sum l⟩

lemma character_from_walks {S : Set G} (hS : ∀ s ∈ S, -s ∈ S)
    (a : G → AddCircle (1 : ℝ))
    (hclosed : ∀ l : List G, (∀ s ∈ l, s ∈ S) → l.sum = 0 → (l.map a).sum = 0) :
    ∃ χ : AddSubgroup.closure S →+ AddCircle (1 : ℝ),
      ∀ v (hv : v ∈ S), χ ⟨v, AddSubgroup.subset_closure hv⟩ = a v := by
  classical
  have hneg (v : G) (hv : v ∈ S) : a (-v) = -a v := by
    have hz := hclosed [v, -v] (by simpa using And.intro hv (hS v hv)) (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hz
    exact eq_neg_of_add_eq_zero_right hz
  have hnegs (l : List G) (hl : ∀ s ∈ l, s ∈ S) :
      ((l.map Neg.neg).map a).sum = -(l.map a).sum := by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons, hneg s (hl s (by simp)),
        ih (fun v hv => hl v (by simp [hv]))]
      abel
  have hm (l l' : List G) (hl : ∀ s ∈ l, s ∈ S) (hl' : ∀ s ∈ l', s ∈ S) (he : l.sum = l'.sum) :
      (l.map a).sum = (l'.map a).sum := by
    have hz := hclosed (l ++ l'.map Neg.neg) (by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hl v hv
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
        exact hS s (hl' s hs)) (by simp [List.sum_append, negated_directions_sum, he])
    rw [List.map_append, List.sum_append, hnegs l' hl', ← sub_eq_add_neg] at hz
    exact sub_eq_zero.mp hz
  choose L hL hs using (fun g : AddSubgroup.closure S => list_of_generators hS g.property)
  let value (g : AddSubgroup.closure S) := ((L g).map a).sum
  refine ⟨AddMonoidHom.mk' value (fun x y => ?_), fun v hv => ?_⟩
  · dsimp [value]
    rw [hm (L (x + y)) (L x ++ L y) (hL _) (fun v hv =>
      (List.mem_append.mp hv).elim (hL x v) (hL y v))
      (by rw [List.sum_append, hs, hs, hs, AddSubgroup.coe_add]), List.map_append, List.sum_append]
  · change ((L ⟨v, _⟩).map a).sum = a v
    have h := hm (L ⟨v, AddSubgroup.subset_closure hv⟩) [v] (hL _)
      (by simpa using hv) (by rw [hs]; simp)
    simpa using h

lemma character_of_coloring {S : Set G} (hfin : S.Finite) (hS : ∀ s ∈ S, -s ∈ S)
    (c : G → ZMod 3) (hc : ∀ g, ∀ s ∈ S, c (g + s) ≠ c g) :
    ∃ χ : AddSubgroup.closure S →+ AddCircle (1 : ℝ),
      ∀ v (hv : v ∈ S), ∃ a : ℝ, 1 / 3 ≤ a ∧ a ≤ 2 / 3 ∧
        (a : AddCircle (1 : ℝ)) = χ ⟨v, AddSubgroup.subset_closure hv⟩ := by
  classical
  let steps := hfin.toFinset.toList
  have hsteps (v : G) : v ∈ steps ↔ v ∈ S := by simp [steps]
  let F (v : G) := boxMean steps (fun g => (edgeSign c g v : ℝ))
  let a (v : G) := (F v + 3) / 6
  let π : ℝ →+ AddCircle (1 : ℝ) := QuotientAddGroup.mk' _
  obtain ⟨χ, hχ⟩ := character_from_walks hS (fun v => π (a v)) (by
    intro l hl hzero
    have hmean := mean_walkSign c steps l (fun v hv => (hsteps v).mpr (hl v hv))
    have hconst : ∀ g ∈ AddSubgroup.closure S, (walkSign c g l : ℝ) = walkSign c 0 l := by
      intro g hg
      exact_mod_cast (show walkSign c g l = walkSign c 0 l by
        simpa using walkSign_closed_translation hS hc hl hzero hg 0)
    rw [boxMean_constant_on steps _ (fun v hv => AddSubgroup.subset_closure ((hsteps v).mp hv))
      hconst (walkSign_bound c l)] at hmean
    have hreal (L : List G) : (L.map a).sum = ((L.map F).sum + 3 * L.length) / 6 := by
      induction L with
      | nil => simp
      | cons s L ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih, a]
        ring
    have hdvd : (3 : ℤ) ∣ walkSign c 0 l := by
      apply color_residue_zero
      simp [walkSign_residue hc l 0 hl, hzero]
    have hp := walkSign_parity c l 0
    let m : ℤ := (walkSign c 0 l / 3 + l.length) / 2
    have hm : walkSign c 0 l + 3 * (l.length : ℤ) = 6 * m := by omega
    have hm' : (walkSign c 0 l : ℝ) + 3 * (l.length : ℝ) = 6 * (m : ℝ) := by exact_mod_cast hm
    change (l.map (π ∘ a)).sum = _
    rw [← List.map_map, ← map_list_sum, hreal l, ← hmean]
    rw [show ((walkSign c 0 l : ℝ) + 3 * l.length) / 6 = m by linarith]
    exact (AddCircle.coe_eq_zero_iff _).2 ⟨m, by simp [zsmul_eq_mul]⟩)
  refine ⟨χ, fun v hv => ⟨a v, ?_, ?_, (hχ v hv).symm⟩⟩
  · have h := abs_le.mp (boxMean_bound steps _ (fun g => sign_bound c g v))
    dsimp [a, F]
    linarith
  · have h := abs_le.mp (boxMean_bound steps _ (fun g => sign_bound c g v))
    dsimp [a, F]
    linarith

end Character
end OMA.RationalDistance

namespace OMA.RationalDistance

abbrev Point := ℚ × ℚ × ℚ

def lengthSq (v : Point) : ℚ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

def Shell (d : ℝ) : Set Point := {v | (lengthSq v : ℝ) = d ^ 2}

lemma shell_neg (d : ℝ) {v : Point} (hv : v ∈ Shell d) : -v ∈ Shell d := by
  simpa [Shell, lengthSq] using hv

def cycle (v : Point) : Point := (v.2.1, v.2.2, v.1)

lemma shell_cycle (d : ℝ) {v : Point} (hv : v ∈ Shell d) : cycle v ∈ Shell d := by
  change (lengthSq (cycle v) : ℝ) = d ^ 2
  have he : lengthSq (cycle v) = lengthSq v := by
    simp only [lengthSq, cycle]
    ring
  rw [he]
  exact hv

def xy (v : Point) : Point := (v.1, v.2.1, 0)
def zaxis (v : Point) : Point := (0, 0, v.2.2)

def rotateXY (a b D : ℚ) (v : Point) : Point :=
  ((a * v.1 + b * v.2.1) / D, (a * v.2.1 - b * v.1) / D, v.2.2)

lemma shell_rotateXY (d : ℝ) {a b D : ℚ} (hD : D ≠ 0) (h : a ^ 2 + b ^ 2 = D ^ 2)
    {v : Point} (hv : v ∈ Shell d) : rotateXY a b D v ∈ Shell d := by
  change (lengthSq (rotateXY a b D v) : ℝ) = d ^ 2
  have he : lengthSq (rotateXY a b D v) = lengthSq v := by
    simp only [rotateXY, lengthSq, div_pow, ← add_div]
    rw [show (a * v.1 + b * v.2.1) ^ 2 + (a * v.2.1 - b * v.1) ^ 2 =
      (a ^ 2 + b ^ 2) * (v.1 ^ 2 + v.2.1 ^ 2) by ring, h]
    field_simp
  rw [he]
  exact hv

def signs (a b c : ℚ) (v : Point) : Point := (a * v.1, b * v.2.1, c * v.2.2)

lemma shell_signs (d : ℝ) {a b c : ℚ}
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    {v : Point} (hv : v ∈ Shell d) : signs a b c v ∈ Shell d := by
  change (lengthSq (signs a b c v) : ℝ) = d ^ 2
  have he : lengthSq (signs a b c v) = lengthSq v := by
    simp only [lengthSq, signs, mul_pow, ha, hb, hc, one_mul]
  rw [he]
  exact hv

def swapXY (v : Point) : Point := (v.2.1, v.1, v.2.2)

lemma shell_swapXY (d : ℝ) {v : Point} (hv : v ∈ Shell d) : swapXY v ∈ Shell d := by
  change (lengthSq (swapXY v) : ℝ) = d ^ 2
  have he : lengthSq (swapXY v) = lengthSq v := by
    simp only [lengthSq, swapXY, add_comm (v.2.1 ^ 2)]
  rw [he]
  exact hv

def reflect (a b : ℚ) (v : Point) : Point :=
  let t := (2 / 3 : ℚ) * (v.1 + a * v.2.1 + b * v.2.2)
  (v.1 - t, v.2.1 - a * t, v.2.2 - b * t)

lemma shell_reflect (d : ℝ) {a b : ℚ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    {v : Point} (hv : v ∈ Shell d) : reflect a b v ∈ Shell d := by
  change (lengthSq (reflect a b v) : ℝ) = d ^ 2
  have he : lengthSq (reflect a b v) = lengthSq v := by
    let t := (2 / 3 : ℚ) * (v.1 + a * v.2.1 + b * v.2.2)
    change (v.1 - t) ^ 2 + (v.2.1 - a * t) ^ 2 + (v.2.2 - b * t) ^ 2 = lengthSq v
    calc
      _ = lengthSq v + (1 + a ^ 2 + b ^ 2) * t ^ 2 -
          2 * t * (v.1 + a * v.2.1 + b * v.2.2) := by unfold lengthSq; ring
      _ = _ := by rw [ha, hb]; dsimp [t]; ring
  rw [he]
  exact hv

def turn (b : ℚ) (v : Point) : Point := rotateXY (-7) b 25 v

def turns (v : Point) : List (ℤ × Point) := [(14, v), (25, turn 24 v), (25, turn (-24) v)]

def conjugateTurn (b : ℚ) (v : Point) : Point := cycle (cycle (turn b (cycle v)))

def conjugateTurns (v : Point) : List (ℤ × Point) :=
  [(14, v), (25, conjugateTurn 24 v), (25, conjugateTurn (-24) v)]

def turnsGrid (v : Point) : List (ℤ × Point) :=
  (turns v).flatMap fun (m, w) => (conjugateTurns w).map fun (n, z) => (m * n, z)

def reflectionRelation (v : Point) : List (ℤ × Point) :=
  [(-4, v), (3, reflect 1 1 v), (3, reflect 1 (-1) v),
    (3, reflect (-1) 1 v), (3, reflect (-1) (-1) v)]

def turnRelation (b : ℤ) (v : Point) : List (ℤ × Point) :=
  [(25, turn (8 * b : ℤ) v), (-25, v),
    (16, v), (-16, signs (-1) 1 1 v),
    (16, v), (-16, signs 1 (-1) 1 v),
    (-4 * b, swapXY v), (4 * b, signs (-1) 1 1 (swapXY v)),
    (4 * b, swapXY v), (-4 * b, signs 1 (-1) 1 (swapXY v))]

def conjugateRelation (b : ℤ) (v : Point) : List (ℤ × Point) :=
  (turnRelation b (cycle v)).map fun (m, w) => (m, cycle (cycle w))

def directionSum (l : List (ℤ × Point)) : Point := (l.map fun (m, v) => m • v).sum

def relationWeight (l : List (ℤ × Point)) : ℕ := (l.map fun (m, _) => m.natAbs).sum

lemma directionSum_reflection (v : Point) : directionSum (reflectionRelation v) = 0 := by
  apply Prod.ext
  · simp [directionSum, reflectionRelation, reflect, zsmul_eq_mul]
    ring
  · apply Prod.ext <;> simp [directionSum, reflectionRelation, reflect, zsmul_eq_mul] <;> ring

lemma directionSum_turn (b : ℤ) (v : Point) : directionSum (turnRelation b v) = 0 := by
  apply Prod.ext
  · simp [directionSum, turnRelation, turn, rotateXY, signs, swapXY, zsmul_eq_mul]
    push_cast
    ring
  · apply Prod.ext <;>
      simp [directionSum, turnRelation, turn, rotateXY, signs, swapXY, zsmul_eq_mul] <;>
      push_cast <;> ring

lemma directionSum_conjugate (b : ℤ) (v : Point) : directionSum (conjugateRelation b v) = 0 := by
  apply Prod.ext
  · simp [directionSum, conjugateRelation, turnRelation, cycle, turn, rotateXY, signs, swapXY, zsmul_eq_mul] <;>
      push_cast <;> ring
  · apply Prod.ext <;>
      simp [directionSum, conjugateRelation, turnRelation, cycle, turn, rotateXY, signs, swapXY,
        zsmul_eq_mul] <;> push_cast <;> ring

lemma directionSum_grid (v : Point) : directionSum (turnsGrid v) = 0 := by
  apply Prod.ext
  · simp [directionSum, turnsGrid, conjugateTurns, turns, conjugateTurn, cycle, turn, rotateXY, zsmul_eq_mul]
    ring
  · apply Prod.ext <;>
      simp [directionSum, turnsGrid, conjugateTurns, turns, conjugateTurn, cycle, turn, rotateXY,
        zsmul_eq_mul] <;> ring

lemma shell_turn (d : ℝ) {v : Point} (hv : v ∈ Shell d) {b : ℚ} (hb : b = 24 ∨ b = -24) :
    turn b v ∈ Shell d := by
  apply shell_rotateXY d (by norm_num) _ hv
  rcases hb with rfl | rfl <;> norm_num

lemma shell_conjugateTurn (d : ℝ) {v : Point} (hv : v ∈ Shell d) {b : ℚ} (hb : b = 24 ∨ b = -24) :
    conjugateTurn b v ∈ Shell d := by
  exact shell_cycle d (shell_cycle d (shell_turn d (shell_cycle d hv) hb))

end OMA.RationalDistance
namespace OMA.RationalDistance

def phase (a : ℝ × ℝ × ℝ) (v : Point) : ℝ :=
  a.1 * v.1 + a.2.1 * v.2.1 + a.2.2 * v.2.2

lemma phase_add (a : ℝ × ℝ × ℝ) (v w : Point) :
    phase a (v + w) = phase a v + phase a w := by
  simp [phase, Rat.cast_add]
  ring

lemma phase_zsmul (a : ℝ × ℝ × ℝ) (v : Point) (n : ℤ) :
    phase a (n • v) = n * phase a v := by
  simp [phase, zsmul_eq_mul]
  push_cast
  ring

lemma phase_directionSum (a : ℝ × ℝ × ℝ) (l : List (ℤ × Point)) :
    phase a (directionSum l) = (l.map fun (m, v) => (m : ℝ) * phase a v).sum := by
  induction l with
  | nil => simp [phase, directionSum]
  | cons p l ih =>
    rcases p with ⟨m, v⟩
    change phase a (m • v + directionSum l) = (m : ℝ) * phase a v + _
    rw [phase_add, phase_zsmul, ih]
    rfl

lemma real_character_lift {M : Type*} [AddCommGroup M] [Module.Finite ℤ M] [Module.IsTorsionFree ℤ M]
    (χ : M →+ AddCircle (1 : ℝ)) : ∃ f : M →+ ℝ, ∀ v, (f v : AddCircle (1 : ℝ)) = χ v := by
  let basis := Module.Free.chooseBasis ℤ M
  let π : ℝ →+ AddCircle (1 : ℝ) := QuotientAddGroup.mk' _
  have hs : Function.Surjective π := QuotientAddGroup.mk_surjective
  let f := basis.constr ℤ (Function.surjInv hs ∘ χ ∘ basis)
  have h : (π.comp f.toAddMonoidHom).toIntLinearMap = χ.toIntLinearMap := by
    apply basis.ext
    intro i
    change π (f (basis i)) = χ (basis i)
    rw [basis.constr_basis]
    exact Function.surjInv_eq hs _
  exact ⟨f.toAddMonoidHom, fun v => congrArg (fun f : M →ₗ[ℤ] AddCircle (1 : ℝ) => f v) h⟩

lemma inMiddle_coe {a b : ℝ} (ha : 1 / 3 ≤ a ∧ a ≤ 2 / 3)
    (h : (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ))) : InMiddle b := by
  have hz : ((b - a : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
  rw [zsmul_eq_mul, mul_one] at hm
  exact ⟨m, by linarith [ha.1], by linarith [ha.2]⟩

lemma rational_clear (r a : ℚ) (ha : a ≠ 0) :
    ((r / a).den : ℚ) * r = ((r / a).num : ℚ) * a := by
  have h : ((r / a).num : ℚ) / ((r / a).den : ℚ) = r / a := Rat.num_div_den _
  have hd : ((r / a).den : ℚ) ≠ 0 := by exact_mod_cast (r / a).pos.ne'
  field_simp [ha, hd] at h
  linarith

lemma hom_has_phase (H : AddSubgroup Point) (f : H →+ ℝ) (a : ℚ) (ha : a ≠ 0)
    (h₀ : (a, 0, 0) ∈ H) (h₁ : (0, a, 0) ∈ H) (h₂ : (0, 0, a) ∈ H) :
    ∃ b : ℝ × ℝ × ℝ, ∀ v : H, phase b v = f v := by
  let e₀ : H := ⟨(a, 0, 0), h₀⟩
  let e₁ : H := ⟨(0, a, 0), h₁⟩
  let e₂ : H := ⟨(0, 0, a), h₂⟩
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  refine ⟨(f e₀ / a, f e₁ / a, f e₂ / a), ?_⟩
  intro v
  let x := v.val.1
  let y := v.val.2.1
  let z := v.val.2.2
  let r := x / a
  let s := y / a
  let t := z / a
  let D : ℤ := (r.den : ℤ) * (s.den : ℤ) * (t.den : ℤ)
  let m : ℤ := r.num * (s.den : ℤ) * (t.den : ℤ)
  let n : ℤ := (r.den : ℤ) * s.num * (t.den : ℤ)
  let p : ℤ := (r.den : ℤ) * (s.den : ℤ) * t.num
  have hx : (r.den : ℚ) * x = (r.num : ℚ) * a := rational_clear x a ha
  have hy : (s.den : ℚ) * y = (s.num : ℚ) * a := rational_clear y a ha
  have hz : (t.den : ℚ) * z = (t.num : ℚ) * a := rational_clear z a ha
  have hx' : (D : ℚ) * x = (m : ℚ) * a := by
    dsimp only [D, m]
    push_cast
    linear_combination (s.den : ℚ) * (t.den : ℚ) * hx
  have hy' : (D : ℚ) * y = (n : ℚ) * a := by
    dsimp only [D, n]
    push_cast
    linear_combination (r.den : ℚ) * (t.den : ℚ) * hy
  have hz' : (D : ℚ) * z = (p : ℚ) * a := by
    dsimp only [D, p]
    push_cast
    linear_combination (r.den : ℚ) * (s.den : ℚ) * hz
  have hrel : D • v = m • e₀ + n • e₁ + p • e₂ := by
    apply Subtype.ext
    apply Prod.ext
    · simpa [e₀, e₁, e₂, zsmul_eq_mul, x] using hx'
    · apply Prod.ext
      · simpa [e₀, e₁, e₂, zsmul_eq_mul, y] using hy'
      · simpa [e₀, e₁, e₂, zsmul_eq_mul, z] using hz'
  have hv := congrArg f hrel
  simp only [map_add, map_zsmul, zsmul_eq_mul] at hv
  have Dpos : 0 < D := by dsimp only [D]; positivity
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast Dpos.ne'
  have hxR : (D : ℝ) * x = (m : ℝ) * a := by exact_mod_cast hx'
  have hyR : (D : ℝ) * y = (n : ℝ) * a := by exact_mod_cast hy'
  have hzR : (D : ℝ) * z = (p : ℝ) * a := by exact_mod_cast hz'
  apply mul_left_cancel₀ hd
  change (D : ℝ) * (f e₀ / a * x + f e₁ / a * y + f e₂ / a * z) = _
  rw [show (D : ℝ) * (f e₀ / a * x + f e₁ / a * y + f e₂ / a * z) =
    f e₀ / a * (D * x) + f e₁ / a * (D * y) + f e₂ / a * (D * z) by ring, hxR, hyR, hzR, hv]
  field_simp <;> ring

lemma phase_of_coloring {S : Set Point} (hfin : S.Finite) (hs : ∀ v ∈ S, -v ∈ S)
    (a : ℚ) (ha : a ≠ 0) (h₀ : (a, 0, 0) ∈ AddSubgroup.closure S)
    (h₁ : (0, a, 0) ∈ AddSubgroup.closure S) (h₂ : (0, 0, a) ∈ AddSubgroup.closure S)
    (c : Point → ZMod 3) (hc : ∀ v, ∀ w ∈ S, c (v + w) ≠ c v) :
    ∃ b : ℝ × ℝ × ℝ, ∀ v ∈ S, InMiddle (phase b v) := by
  obtain ⟨χ, hχ⟩ := character_of_coloring hfin hs c hc
  letI : Finite S := hfin.to_subtype
  letI : Module.Finite ℤ (AddSubgroup.closure S) :=
    Module.Finite.iff_addGroup_fg.2 (AddGroup.closure_finite_fg S)
  letI : Module.IsTorsionFree ℤ (AddSubgroup.closure S) :=
    Module.IsTorsionFree.of_smul_eq_zero (fun n v h => by
      by_cases hn : n = 0
      · exact Or.inl hn
      · right
        apply Subtype.ext
        have he := congrArg Subtype.val h
        simp only [AddSubgroup.coe_zsmul, ZeroMemClass.coe_zero] at he
        exact (smul_eq_zero.mp he).resolve_left hn)
  obtain ⟨f, hf⟩ := real_character_lift χ
  obtain ⟨b, hb⟩ := hom_has_phase (AddSubgroup.closure S) f a ha h₀ h₁ h₂
  refine ⟨b, fun v hv => ?_⟩
  obtain ⟨t, ht₁, ht₂, ht⟩ := hχ v hv
  refine inMiddle_coe ⟨ht₁, ht₂⟩ ?_
  rw [← hf] at ht
  simpa only [← hb] using ht

end OMA.RationalDistance
namespace OMA.RationalDistance
open Finset

def gaussianChecks (k : ℕ) (v : Point) : List Point :=
  (List.range (k + 1)).flatMap fun j =>
    let a : ℚ := (gaussianPower j).1
    let b : ℚ := (gaussianPower j).2
    let D : ℚ := 5 ^ j
    [rotateXY a b D v, rotateXY a (-b) D v, rotateXY (-b) a D v, rotateXY b a D v].flatMap
      fun w => [w, signs 1 1 (-1) w]

def vectorChecks (k : ℕ) (v : Point) : List Point :=
  (gaussianChecks k v ++ (gaussianChecks k (cycle v)).map (cycle ∘ cycle)) ++
    (gaussianChecks k (cycle (cycle v))).map cycle

def cyclePhase (a : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (a.2.1, a.2.2, a.1)

lemma phase_cycle (a : ℝ × ℝ × ℝ) (v : Point) : phase a (cycle v) =
    phase (cyclePhase (cyclePhase a)) v := by simp [phase, cycle, cyclePhase]; ring

lemma phase_cycle_cycle (a : ℝ × ℝ × ℝ) (v : Point) : phase a (cycle (cycle v)) =
    phase (cyclePhase a) v := by simp [phase, cycle, cyclePhase]; ring

lemma gaussianChecks_shell (d : ℝ) (k : ℕ) {v w : Point}
    (hv : v ∈ Shell d) (hw : w ∈ gaussianChecks k v) : w ∈ Shell d := by
  simp only [gaussianChecks, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
  obtain ⟨j, -, r, hr, rfl | rfl⟩ := hw <;> try
    apply shell_signs d (by norm_num) (by norm_num) (by norm_num)
  all_goals
    have he : ((gaussianPower j).1 : ℚ) ^ 2 + ((gaussianPower j).2 : ℚ) ^ 2 =
        ((5 : ℚ) ^ j) ^ 2 := by
      rw [← pow_mul, mul_comm j]
      exact_mod_cast gaussianPower_norm j
    rcases hr with rfl | rfl | rfl | rfl
    · exact shell_rotateXY d (by positivity) he hv
    · exact shell_rotateXY d (by positivity) (by simpa using he) hv
    · exact shell_rotateXY d (by positivity) (by simpa [add_comm] using he) hv
    · exact shell_rotateXY d (by positivity) (by simpa [add_comm] using he) hv

lemma vectorChecks_shell (d : ℝ) (k : ℕ) {v w : Point}
    (hv : v ∈ Shell d) (hw : w ∈ vectorChecks k v) : w ∈ Shell d := by
  simp only [vectorChecks, List.mem_append, List.mem_map] at hw
  rcases hw with (hw | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
  · exact gaussianChecks_shell d k hv hw
  · exact shell_cycle d (shell_cycle d (gaussianChecks_shell d k (shell_cycle d hv) hw))
  · exact shell_cycle d (gaussianChecks_shell d k (shell_cycle d (shell_cycle d hv)) hw)

lemma gaussianChecks_self (k : ℕ) (v : Point) : v ∈ gaussianChecks k v := by
  apply List.mem_flatMap.mpr
  refine ⟨0, by simp, ?_⟩
  simp [gaussianPower, rotateXY, show (v.1, v.2.1, v.2.2) = v by rfl]

lemma vectorChecks_self (k : ℕ) (v : Point) : v ∈ vectorChecks k v := by
  simp only [vectorChecks, List.mem_append]
  exact Or.inl (Or.inl (gaussianChecks_self k v))

lemma phase_rotateXY (a : ℝ × ℝ × ℝ) (u w D : ℚ) (hD : D ≠ 0) (v : Point) :
    phase a (rotateXY u w D v) =
      (u * phase a (xy v) + w * phase a (rotateXY 0 1 1 (xy v))) / D + phase a (zaxis v) := by
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  simp [phase, rotateXY, xy, zaxis, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
  field_simp
  ring

lemma phase_flipLast_rotateXY (a : ℝ × ℝ × ℝ) (u w D : ℚ) (hD : D ≠ 0) (v : Point) :
    phase a (signs 1 1 (-1) (rotateXY u w D v)) =
      (u * phase a (xy v) + w * phase a (rotateXY 0 1 1 (xy v))) / D - phase a (zaxis v) := by
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  simp [phase, rotateXY, xy, zaxis, signs, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
  field_simp
  ring

lemma shifted_phase_rotation (k j : ℕ) (hj : j ≤ k) (a b : ℤ)
    (hodd : (a + b) % 2 = 1) (p q : ℝ)
    (h : InMiddle (((a : ℝ) * p + b * q) / 5 ^ j + 1 / 2)) :
    InMiddle (((a : ℝ) * (p + 5 ^ k / 2) + b * (q + 5 ^ k / 2)) / 5 ^ j) := by
  let N : ℤ := 5 ^ (k - j)
  have hN : N % 2 = 1 := five_pow_mod_two (k - j)
  have ho : ((a + b) * N) % 2 = 1 := by rw [Int.mul_emod, hodd, hN]; decide
  let m := ((a + b) * N) / 2
  have hm : (a + b) * N = 2 * m + 1 := by omega
  have hmR : ((a : ℝ) + b) * ((5 : ℝ) ^ (k - j)) = 2 * (m : ℝ) + 1 := by
    exact_mod_cast hm
  have hk : (5 : ℝ) ^ k = 5 ^ j * 5 ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hj]
  have hp : (5 : ℝ) ^ j ≠ 0 := by positivity
  rw [show ((a : ℝ) * (p + 5 ^ k / 2) + b * (q + 5 ^ k / 2)) / 5 ^ j =
      (((a : ℝ) * p + b * q) / 5 ^ j + 1 / 2) + m by
    rw [hk]
    field_simp
    linear_combination ((5 : ℝ) ^ j) * hmR]
  exact (inMiddle_add_int _ _).mpr h

lemma gaussianChecks_round (k : ℕ) (a : ℝ × ℝ × ℝ) (v : Point)
    (h : ∀ w ∈ gaussianChecks k v, InMiddle (phase a w)) :
    ∃ m : ℤ, ∃ e : ℝ, phase a (xy v) = (5 : ℝ) ^ k / 6 * m + e ∧ |e| ≤ 1 / 6 := by
  let p := phase a (xy v)
  let q := phase a (rotateXY 0 1 1 (xy v))
  let s := phase a (zaxis v)
  have hcheck (j : ℕ) (hj : j ≤ k) (b : ℤ) (hb : b = (gaussianPower j).2 ∨ b = -(gaussianPower j).2) :
      let A := (gaussianPower j).1
      (InMiddle ((A * p + b * q) / 5 ^ j + s) ∧ InMiddle ((A * p + b * q) / 5 ^ j - s)) ∧
      (InMiddle ((A * q - b * p) / 5 ^ j + s) ∧ InMiddle ((A * q - b * p) / 5 ^ j - s)) := by
    let A : ℚ := (gaussianPower j).1
    let B : ℚ := b
    let D : ℚ := 5 ^ j
    have hD : D ≠ 0 := by dsimp [D]; positivity
    have hmem (w : Point) (hw : w = rotateXY A B D v ∨ w = rotateXY (-B) A D v) :
        w ∈ gaussianChecks k v ∧ signs 1 1 (-1) w ∈ gaussianChecks k v := by
      constructor <;> apply List.mem_flatMap.mpr <;> refine ⟨j, by simp; omega, ?_⟩ <;>
        apply List.mem_flatMap.mpr <;> refine ⟨w, ?_, by simp⟩
      all_goals rcases hw with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [A, B, D]
    have h₁ := h _ (hmem _ (Or.inl rfl)).1
    have h₂ := h _ (hmem _ (Or.inl rfl)).2
    have h₃ := h _ (hmem _ (Or.inr rfl)).1
    have h₄ := h _ (hmem _ (Or.inr rfl)).2
    rw [phase_rotateXY _ _ _ _ hD] at h₁ h₃
    rw [phase_flipLast_rotateXY _ _ _ _ hD] at h₂ h₄
    dsimp [A, B, D] at h₁ h₂ h₃ h₄
    push_cast at h₁ h₂ h₃ h₄
    exact ⟨⟨h₁, h₂⟩, ⟨by simpa [sub_eq_add_neg, add_comm] using h₃,
      by simpa [sub_eq_add_neg, add_comm] using h₄⟩⟩
  rcases inMiddle_offset s with hs | hs
  · apply rotation_round k (q := q)
    intro j hj b hb
    have h' := hcheck j hj (b * (gaussianPower j).2) (by rcases hb with rfl | rfl <;> simp)
    exact ⟨hs _ h'.1.1 h'.1.2, hs _ h'.2.1 h'.2.2⟩
  · have hclass : RotationBounds k (p + 5 ^ k / 2) (q + 5 ^ k / 2) := by
      intro j hj e he
      let A := (gaussianPower j).1
      let B := e * (gaussianPower j).2
      have h' := hcheck j hj B (by rcases he with rfl | rfl <;> simp [B])
      have hpar := gaussianPower_parity j
      have hB : B % 2 = 0 := by
        rcases he with rfl | rfl <;> dsimp [B] <;> omega
      have hA : A % 2 = 1 := hpar.1
      refine ⟨shifted_phase_rotation k j hj A B (by omega) p q (hs _ h'.1.1 h'.1.2), ?_⟩
      have ht := shifted_phase_rotation k j hj A (-B) (by omega) q p (by
        simpa [sub_eq_add_neg] using hs _ h'.2.1 h'.2.2)
      simpa only [A, B, Int.cast_mul, Int.cast_neg, neg_mul, sub_eq_add_neg] using ht
    obtain ⟨m, e, hm, he⟩ := rotation_round k hclass
    refine ⟨m - 3, e, ?_, he⟩
    push_cast
    linarith

lemma vectorChecks_round (k : ℕ) (a : ℝ × ℝ × ℝ) (v : Point)
    (h : ∀ w ∈ vectorChecks k v, InMiddle (phase a w)) :
    ∃ m : ℤ, ∃ e : ℝ, phase a v = (5 : ℝ) ^ k / 12 * m + e ∧ |e| ≤ 1 / 4 := by
  obtain ⟨m₀, e₀, h₀, hb₀⟩ := gaussianChecks_round k a v (fun w hw =>
    h w (by simp [vectorChecks, hw]))
  obtain ⟨m₁, e₁, h₁, hb₁⟩ := gaussianChecks_round k (cyclePhase a) (cycle v) (fun w hw => by
    have hm : cycle (cycle w) ∈ vectorChecks k v :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩))
    have := h _ hm
    rwa [phase_cycle_cycle] at this)
  obtain ⟨m₂, e₂, h₂, hb₂⟩ := gaussianChecks_round k (cyclePhase (cyclePhase a)) (cycle (cycle v))
    (fun w hw => by
      have hm : cycle w ∈ vectorChecks k v :=
        List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
      have := h _ hm
      rwa [phase_cycle] at this)
  refine ⟨m₀ + m₁ + m₂, (e₀ + e₁ + e₂) / 2, ?_, ?_⟩
  · simp only [phase, xy, cyclePhase, cycle, Rat.cast_zero, mul_zero, add_zero] at h₀ h₁ h₂
    push_cast
    unfold phase
    linarith
  · rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact (abs_add_le _ _).trans (by linarith [abs_add_le e₀ e₁])

end OMA.RationalDistance
namespace OMA.RationalDistance

def integerValue (E : Point → ℤ) (R : List (ℤ × Point)) : ℤ :=
  (R.map fun (m, v) => m * E v).sum

def realValue (r : Point → ℝ) (R : List (ℤ × Point)) : ℝ :=
  (R.map fun (m, v) => (m : ℝ) * r v).sum

lemma realValue_bound (r : Point → ℝ) (R : List (ℤ × Point))
    (hb : ∀ p ∈ R, |r p.2| ≤ 1 / 4) : |realValue r R| ≤ relationWeight R / 4 := by
  induction R with
  | nil => simp [realValue, relationWeight]
  | cons p R ih =>
    rcases p with ⟨n, v⟩
    have he := hb (n, v) (by simp)
    have ht := ih (fun p hp => hb p (by simp [hp]))
    have hn : |(n : ℝ)| = (n.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hm := mul_le_mul_of_nonneg_left he (abs_nonneg (n : ℝ))
    rw [hn] at hm
    simp only [realValue, relationWeight, List.map_cons, List.sum_cons, Nat.cast_add] at ht ⊢
    exact (abs_add_le _ _).trans (by rw [abs_mul, hn]; linarith)

-- A relation of bounded weight cannot have a nonzero rounded value once the scale is large.
lemma exact_rounding (a : ℝ × ℝ × ℝ) (N : ℝ) (E : Point → ℤ) (e : Point → ℝ)
    (R : List (ℤ × Point)) (hzero : directionSum R = 0)
    (hlarge : 3 * (relationWeight R : ℝ) < N)
    (hb : ∀ p ∈ R, phase a p.2 = N / 12 * E p.2 + e p.2 ∧ |e p.2| ≤ 1 / 4) :
    integerValue E R = 0 ∧ realValue e R = 0 := by
  have hsum_aux (L : List (ℤ × Point))
      (hb : ∀ p ∈ L, phase a p.2 = N / 12 * E p.2 + e p.2) :
      (L.map fun (m, v) => (m : ℝ) * phase a v).sum =
        N / 12 * (integerValue E L : ℝ) + realValue e L := by
    induction L with
    | nil => simp [realValue, integerValue]
    | cons p L ih =>
      rcases p with ⟨m, v⟩
      have hh := ih (fun p hp => hb p (by simp [hp]))
      have hv : phase a v = N / 12 * E v + e v := hb (m, v) (by simp)
      simp only [realValue, integerValue, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul] at hh ⊢
      rw [hv]
      linear_combination hh
  have hsum := (phase_directionSum a R).trans (hsum_aux R (fun p hp => (hb p hp).1))
  rw [hzero] at hsum
  simp [phase] at hsum
  have hnorm := abs_le.mp (realValue_bound e R (fun p hp => (hb p hp).2))
  have hNz : 0 < N := by
    have hw : (0 : ℝ) ≤ relationWeight R := by positivity
    linarith
  have h1 : integerValue E R = 0 := by
    rcases lt_trichotomy (integerValue E R) 0 with hn | hn | hn
    · exfalso
      have hn' : ((integerValue E R : ℤ) : ℝ) ≤ -1 := by
        exact_mod_cast (show integerValue E R ≤ -1 by omega)
      nlinarith [mul_nonneg hNz.le (show 0 ≤ -1 - (integerValue E R : ℝ) by linarith), hnorm.2]
    · exact hn
    · exfalso
      have hn' : 1 ≤ ((integerValue E R : ℤ) : ℝ) := by
        exact_mod_cast (show 1 ≤ integerValue E R by omega)
      nlinarith [mul_nonneg hNz.le (show 0 ≤ (integerValue E R : ℝ) - 1 by linarith), hnorm.1]
  exact ⟨h1, by simpa [h1] using hsum.symm⟩

def stepRelations (v : Point) : List (List (ℤ × Point)) :=
  turnsGrid v :: turnRelation 3 v :: turnRelation (-3) v ::
    (((turns v).flatMap fun (_, w) => [conjugateRelation 3 w, conjugateRelation (-3) w]) ++
      (turnsGrid v).map (fun (_, w) => reflectionRelation w))

lemma grid_mem (v w : Point) (m : ℤ) (h : (m, w) ∈ turnsGrid v) :
    ∃ i u j, (i, u) ∈ turns v ∧ (j, w) ∈ conjugateTurns u ∧ m = i * j := by
  simp only [turnsGrid, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨i, u⟩, hi, ⟨j, z⟩, hj, h⟩ := h
  cases h
  exact ⟨i, u, j, hi, hj, rfl⟩

lemma shell_turnRelation (d : ℝ) {v : Point} (hv : v ∈ Shell d) {b : ℤ}
    (hb : b = 3 ∨ b = -3) {p : ℤ × Point} (hp : p ∈ turnRelation b v) :
    p.2 ∈ Shell d := by
  simp only [turnRelation, List.mem_cons, List.not_mem_nil, or_false] at hp
  have ht : turn (8 * b : ℤ) v ∈ Shell d :=
    shell_turn d hv (by rcases hb with rfl | rfl <;> norm_num)
  have hs := shell_swapXY d hv
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ht | exact hv | exact hs |
    exact shell_signs d (by norm_num) (by norm_num) (by norm_num) hv |
    exact shell_signs d (by norm_num) (by norm_num) (by norm_num) hs

lemma shell_grid (d : ℝ) {v : Point} (hv : v ∈ Shell d) {m : ℤ} {w : Point}
    (hw : (m, w) ∈ turnsGrid v) : w ∈ Shell d := by
  obtain ⟨i, u, j, hi, hj, -⟩ := grid_mem v w m hw
  have hu : u ∈ Shell d := by
    simp only [turns, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h
    · cases h; exact hv
    · cases h; exact shell_turn d hv (Or.inl rfl)
    · cases h; exact shell_turn d hv (Or.inr rfl)
  simp only [conjugateTurns, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with h | h | h
  · cases h; exact hu
  · cases h; exact shell_conjugateTurn d hu (Or.inl rfl)
  · cases h; exact shell_conjugateTurn d hu (Or.inr rfl)

lemma shell_stepRelations (d : ℝ) {v : Point} (hv : v ∈ Shell d)
    {R : List (ℤ × Point)} (hR : R ∈ stepRelations v) {p : ℤ × Point} (hp : p ∈ R) :
    p.2 ∈ Shell d := by
  simp only [stepRelations, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hR
  rcases hR with rfl | rfl | rfl | (⟨⟨m, w⟩, hw, h⟩ | ⟨⟨m, w⟩, hw, rfl⟩)
  · exact shell_grid d hv hp
  · exact shell_turnRelation d hv (Or.inl rfl) hp
  · exact shell_turnRelation d hv (Or.inr rfl) hp
  · have hw' : w ∈ Shell d := shell_grid d hv (List.mem_flatMap.mpr
      ⟨(m, w), hw, List.mem_map.mpr ⟨(14, w), by simp [conjugateTurns], rfl⟩⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨b, hb, rfl⟩ : ∃ b : ℤ, (b = 3 ∨ b = -3) ∧ R = conjugateRelation b w := by
      rcases h with rfl | rfl
      · exact ⟨3, Or.inl rfl, rfl⟩
      · exact ⟨-3, Or.inr rfl, rfl⟩
    obtain ⟨⟨n, z⟩, hz, rfl⟩ := List.mem_map.mp hp
    exact shell_cycle d (shell_cycle d (shell_turnRelation d (shell_cycle d hw') hb hz))
  · have hw' := shell_grid d hv hw
    simp only [reflectionRelation, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hw'
    all_goals exact shell_reflect d (by norm_num) (by norm_num) hw'

lemma sum_realValue_nonneg (e : Point → ℝ) (L : List (ℤ × Point)) (b : ℝ)
    (h : ∀ p ∈ L, 0 ≤ p.1 ∧ b ≤ e p.2) :
    b * (L.map fun p => (p.1 : ℝ)).sum ≤ realValue e L := by
  induction L with
  | nil => simp [realValue]
  | cons p L ih =>
    obtain ⟨hn, he⟩ := h p (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    have hp := mul_le_mul_of_nonneg_left he (show 0 ≤ (p.1 : ℝ) by exact_mod_cast hn)
    rcases p with ⟨m, v⟩
    simp only [realValue, List.map_cons, List.sum_cons] at ht ⊢
    linarith only [ht, hp]

lemma grid_weights (v : Point) :
    ((turnsGrid v).map fun p => (p.1 : ℝ)).sum = 4096 := by
  norm_num [turnsGrid, turns, conjugateTurns]

lemma grid_weight_pos (v : Point) (p : ℤ × Point) (hp : p ∈ turnsGrid v) : 0 ≤ p.1 := by
  rcases p with ⟨m, w⟩
  obtain ⟨i, u, j, hi, hj, hm⟩ := grid_mem v w m hp
  have hi' : 0 ≤ i := by
    simp only [turns, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h <;> cases h <;> decide
  have hj' : 0 ≤ j := by
    simp only [conjugateTurns, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with h | h | h <;> cases h <;> decide
  exact hm ▸ mul_nonneg hi' hj'

lemma turn_integerValue_mod_four (E : Point → ℤ) (b : ℤ) (v : Point)
    (hz : integerValue E (turnRelation b v) = 0) :
    E (turn (8 * b : ℤ) v) % 4 = E v % 4 := by
  simp only [integerValue, turnRelation, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hz
  let D := E (turn (8 * b : ℤ) v) - E v
  let K := 4 * (E v - E (signs (-1) 1 1 v)) + 4 * (E v - E (signs 1 (-1) 1 v)) +
    b * (E (signs (-1) 1 1 (swapXY v)) - E (signs 1 (-1) 1 (swapXY v)))
  have hh : 25 * D + 4 * K = 0 := by
    dsimp only [D, K]
    linear_combination hz
  have hd : D = 4 * (-6 * D - K) := by linarith only [hh]
  omega

lemma five_pow_mod_four (k : ℕ) : (5 : ℤ) ^ k % 4 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Int.mul_emod, ih]; decide

-- The reflections eliminate the factor of three. The turns then preserve the residue
-- of the remaining quarter-phase while their weighted average eliminates the real error.
lemma inMiddle_grid_residue (k : ℕ) (v : Point) (E : Point → ℤ) (e : Point → ℝ)
    (h : ∀ R ∈ stepRelations v, directionSum R = 0 → integerValue E R = 0 ∧ realValue e R = 0)
    (hphase : ∀ p ∈ turnsGrid v, InMiddle ((5 : ℝ) ^ k / 12 * E p.2 + e p.2) ∧ |e p.2| ≤ 1 / 4) :
    E v % 4 = 2 := by
  have hgrid := (h (turnsGrid v) (by simp [stepRelations]) (directionSum_grid v)).2
  have hmod₃ (m : ℤ) (w : Point) (hw : (m, w) ∈ turnsGrid v) : E w % 3 = 0 := by
    have hz := (h (reflectionRelation w) (by
      simp only [stepRelations, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(m, w), hw, rfl⟩)))) (directionSum_reflection w)).1
    simp only [integerValue, reflectionRelation, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hz
    omega
  have hturn (b : ℤ) (hb : b = 3 ∨ b = -3) : E (turn (8 * b : ℤ) v) % 4 = E v % 4 := by
    have hz := (h (turnRelation b v) (by rcases hb with rfl | rfl <;> simp [stepRelations])
      (directionSum_turn b v)).1
    exact turn_integerValue_mod_four E b v hz
  have hconjugate (i : ℤ) (u : Point) (hu : (i, u) ∈ turns v) (b : ℤ) (hb : b = 3 ∨ b = -3) :
      E (conjugateTurn (8 * b : ℤ) u) % 4 = E u % 4 := by
    have hz := (h (conjugateRelation b u) (by
      simp only [stepRelations, List.mem_cons, List.mem_append, List.mem_flatMap]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(i, u), hu, by rcases hb with rfl | rfl <;> simp⟩))))
      (directionSum_conjugate b u)).1
    let E' := fun w : Point => E (cycle (cycle w))
    have hz' : integerValue E' (turnRelation b (cycle u)) = 0 := by
      simpa only [integerValue, conjugateRelation, List.map_map, Function.comp_def, E'] using hz
    have hh := turn_integerValue_mod_four E' b (cycle u) hz'
    simpa only [E', conjugateTurn, show cycle (cycle (cycle u)) = u by rfl] using hh
  have hmod₄ (m : ℤ) (w : Point) (hw : (m, w) ∈ turnsGrid v) : E w % 4 = E v % 4 := by
    obtain ⟨i, u, j, hi, hj, -⟩ := grid_mem v w m hw
    have hu : E u % 4 = E v % 4 := by
      simp only [turns, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with h' | h' | h'
      · cases h'; rfl
      · cases h'; simpa using hturn 3 (Or.inl rfl)
      · cases h'; simpa using hturn (-3) (Or.inr rfl)
    rw [← hu]
    simp only [conjugateTurns, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with h' | h' | h'
    · cases h'; rfl
    · cases h'; simpa using hconjugate i u hi 3 (Or.inl rfl)
    · cases h'; simpa using hconjugate i u hi (-3) (Or.inr rfl)
  have hv : (196, v) ∈ turnsGrid v := by simp [turnsGrid, turns, conjugateTurns]
  let t := (E v / 3) % 4
  have hpmod := five_pow_mod_four k
  have hnormalized (m : ℤ) (w : Point) (hw : (m, w) ∈ turnsGrid v) :
      InMiddle ((t : ℝ) / 4 + e w) ∧ |e w| ≤ 1 / 4 := by
    have hthree := hmod₃ m w hw
    have hthree' := hmod₃ 196 v hv
    have hfour := hmod₄ m w hw
    have hediv : E w = 3 * (E w / 3) := by omega
    have ht : (E w / 3) % 4 = t := by omega
    have hm : ((5 : ℤ) ^ k * (E w / 3)) % 4 = t := by
      rw [Int.mul_emod, hpmod, ht]
      omega
    let n := ((5 : ℤ) ^ k * (E w / 3)) / 4
    have hn : (5 : ℤ) ^ k * (E w / 3) = 4 * n + t := by omega
    have hnR : (5 : ℝ) ^ k * ((E w / 3 : ℤ) : ℝ) = 4 * n + t := by exact_mod_cast hn
    have heR : (E w : ℝ) = 3 * ((E w / 3 : ℤ) : ℝ) := by exact_mod_cast hediv
    have hp := hphase (m, w) hw
    refine ⟨(inMiddle_add_int _ n).mp ?_, hp.2⟩
    convert hp.1 using 1
    rw [heR]
    linarith only [hnR]
  have hf : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases hf with ht | ht | ht | ht
  · have ⟨hg, he⟩ := hnormalized 196 v hv
    simp [ht] at hg
    have : InMiddle (e v + 1) := by simpa only [Int.cast_one] using (inMiddle_add_int (e v) 1).mpr hg
    rcases le_total 0 (e v) with hn | hn
    · have := inMiddle_of_unit_interval hn (by linarith [(abs_le.mp he).2]) hg
      linarith [(abs_le.mp he).2]
    · have := inMiddle_of_unit_interval (by linarith [(abs_le.mp he).1] : 0 ≤ e v + 1) (by linarith) this
      linarith [(abs_le.mp he).1]
  · have hpos := sum_realValue_nonneg e (turnsGrid v) (1 / 12) (by
      rintro ⟨m, w⟩ hw
      have ⟨hg, he⟩ := hnormalized m w hw
      rw [ht, Int.cast_one] at hg
      have hh := inMiddle_of_unit_interval (by linarith [(abs_le.mp he).1])
        (by linarith [(abs_le.mp he).2]) hg
      exact ⟨grid_weight_pos v _ hw, by linarith [hh.1]⟩)
    rw [grid_weights, hgrid] at hpos
    norm_num at hpos
  · have := hmod₃ 196 v hv
    omega
  · have hpos := sum_realValue_nonneg (fun w => -e w) (turnsGrid v) (1 / 12) (by
      rintro ⟨m, w⟩ hw
      have ⟨hg, he⟩ := hnormalized m w hw
      rw [ht, show ((3 : ℤ) : ℝ) = 3 by norm_num] at hg
      have hh := inMiddle_of_unit_interval (by linarith [(abs_le.mp he).1])
        (by linarith [(abs_le.mp he).2]) hg
      exact ⟨grid_weight_pos v _ hw, by linarith [hh.2]⟩)
    have hneg (L : List (ℤ × Point)) : realValue (fun w => -e w) L = -realValue e L := by
      induction L with
      | nil => simp [realValue]
      | cons p L ih => rcases p with ⟨m, w⟩; simp [realValue] at ih ⊢; linarith
    rw [grid_weights, hneg, hgrid] at hpos
    norm_num at hpos

end OMA.RationalDistance
namespace OMA.RationalDistance

lemma list_weight_le (R : List (ℤ × Point)) (L : List (List (ℤ × Point))) (h : R ∈ L) :
    relationWeight R ≤ (L.map relationWeight).sum := by
  induction L with
  | nil => simp at h
  | cons R' L ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

lemma five_pow_ge (k : ℕ) : (k : ℝ) + 1 ≤ (5 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    push_cast
    linarith

lemma directionSum_ones (l : List Point) : directionSum (l.map (fun v => (1, v))) = l.sum := by
  simp [directionSum, List.map_map, Function.comp_def]

lemma list_sum_residue (l : List Point) (E : Point → ℤ) (h : ∀ v ∈ l, E v % 4 = 2) :
    (integerValue E (l.map fun v => (1, v))) % 4 = (2 * (l.length : ℤ)) % 4 := by
  induction l with
  | nil => simp [integerValue]
  | cons v l ih =>
    have h₁ := h v (by simp)
    have h₂ := ih (fun w hw => h w (by simp [hw]))
    change (1 * E v + integerValue E (l.map fun w => (1, w))) % 4 = _
    simp only [List.length_cons, Nat.cast_succ]
    omega

def axialChecks (v : Point) : List Point :=
  [v, signs (-1) 1 1 v, cycle v, cycle (signs (-1) 1 1 v),
    cycle (cycle v), cycle (cycle (signs (-1) 1 1 v))]

lemma shell_axialChecks (d : ℝ) {v : Point} (hv : v ∈ Shell d) {p : Point} (hp : p ∈ axialChecks v) :
    p ∈ Shell d := by
  have h' := shell_signs d (a := -1) (b := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num) hv
  simp only [axialChecks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hv
  · exact h'
  · exact shell_cycle d hv
  · exact shell_cycle d h'
  · exact shell_cycle d (shell_cycle d hv)
  · exact shell_cycle d (shell_cycle d h')

lemma axialChecks_generate {S : Set Point} (v : Point) (h : ∀ w ∈ axialChecks v, w ∈ S) :
    (2 * v.1, 0, 0) ∈ AddSubgroup.closure S ∧ (0, 2 * v.1, 0) ∈ AddSubgroup.closure S ∧
      (0, 0, 2 * v.1) ∈ AddSubgroup.closure S := by
  have hm (w : Point) (hw : w ∈ axialChecks v) := AddSubgroup.subset_closure (h w hw)
  have h₀ := (AddSubgroup.closure S).sub_mem (hm v (by simp [axialChecks]))
    (hm (signs (-1) 1 1 v) (by simp [axialChecks]))
  have h₁ := (AddSubgroup.closure S).sub_mem (hm (cycle v) (by simp [axialChecks]))
    (hm (cycle (signs (-1) 1 1 v)) (by simp [axialChecks]))
  have h₂ := (AddSubgroup.closure S).sub_mem (hm (cycle (cycle v)) (by simp [axialChecks]))
    (hm (cycle (cycle (signs (-1) 1 1 v))) (by simp [axialChecks]))
  refine ⟨?_, ?_, ?_⟩
  · convert h₀ using 1
    apply Prod.ext
    · simp [signs]; ring
    · simp [signs]
  · convert h₂ using 1
    apply Prod.ext
    · simp [cycle, signs]
    · apply Prod.ext <;> simp [cycle, signs] <;> ring
  · convert h₁ using 1
    apply Prod.ext
    · simp [cycle, signs]
    · apply Prod.ext <;> simp [cycle, signs] <;> ring

lemma shell_has_nonzero_first (d : ℝ) (hd : 0 < d) {v : Point} (hv : v ∈ Shell d) :
    ∃ p ∈ Shell d, p.1 ≠ 0 := by
  by_cases h₀ : v.1 = 0
  · by_cases h₁ : v.2.1 = 0
    · refine ⟨cycle (cycle v), shell_cycle d (shell_cycle d hv), ?_⟩
      intro hz
      change v.2.2 = 0 at hz
      simp [Shell, lengthSq, h₀, h₁, hz] at hv
      nlinarith
    · exact ⟨cycle v, shell_cycle d hv, h₁⟩
  · exact ⟨v, hv, h₀⟩

lemma finite_phase_certificate (d : ℝ) (c : Point → ZMod 3)
    (hc : ∀ v, ∀ w ∈ Shell d, c (v + w) ≠ c v) {u : Point}
    (hu : u ∈ Shell d) (hu' : u.1 ≠ 0)
    (L : List (List (ℤ × Point))) (hL : ∀ R ∈ L, ∀ p ∈ R, p.2 ∈ Shell d) :
    ∃ (k : ℕ) (E : Point → ℤ) (e : Point → ℝ),
      (∀ R ∈ L, ∀ p ∈ R, InMiddle ((5 : ℝ) ^ k / 12 * E p.2 + e p.2) ∧ |e p.2| ≤ 1 / 4) ∧
      ∀ R ∈ L, directionSum R = 0 → integerValue E R = 0 ∧ realValue e R = 0 := by
  classical
  let k := 3 * (L.map relationWeight).sum
  let P := (L.flatMap (fun R => R.flatMap (fun p => vectorChecks k p.2))) ++ axialChecks u
  let S : Set Point := (P ++ P.map Neg.neg).toFinset
  have hs : ∀ p ∈ S, -p ∈ S := by
    intro p hp
    simp only [S, Finset.mem_coe, List.mem_toFinset, List.mem_append, List.mem_map] at hp ⊢
    rcases hp with hp | ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
    · exact Or.inl (by simpa using hp)
  have hP : ∀ p ∈ P, p ∈ Shell d := by
    intro p hp
    simp only [P, List.mem_append, List.mem_flatMap] at hp
    rcases hp with ⟨R, hR, q, hq, hp⟩ | hp
    · exact vectorChecks_shell d k (hL R hR q hq) hp
    · exact shell_axialChecks d hu hp
  have hS : S ⊆ Shell d := by
    intro p hp
    simp only [S, Finset.mem_coe, List.mem_toFinset, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨p, hp, rfl⟩
    · exact hP p hp
    · exact shell_neg d (hP p hp)
  have hS_mem (p : Point) (hp : p ∈ P) : p ∈ S := by simp [S, hp]
  obtain ⟨ha₀, ha₁, ha₂⟩ := axialChecks_generate (S := S) u (fun p hp => hS_mem p (by simp [P, hp]))
  obtain ⟨a, ha⟩ := phase_of_coloring (show S.Finite from Finset.finite_toSet _) hs
    (2 * u.1) (mul_ne_zero (by norm_num) hu') ha₀ ha₁ ha₂ c (fun g p hp => hc g p (hS hp))
  let B := L.flatMap fun R => R.map Prod.snd
  have hB (v : Point) (hv : v ∈ B) : ∀ w ∈ vectorChecks k v, w ∈ S := by
    simp only [B, List.mem_flatMap, List.mem_map] at hv
    obtain ⟨R, hR, p, hp, rfl⟩ := hv
    intro w hw
    refine hS_mem w (List.mem_append_left _ (List.mem_flatMap.mpr ⟨R, hR, ?_⟩))
    exact List.mem_flatMap.mpr ⟨p, hp, hw⟩
  have hr (v : Point) : ∃ m : ℤ, ∃ e : ℝ,
      v ∈ B → phase a v = (5 : ℝ) ^ k / 12 * m + e ∧ |e| ≤ 1 / 4 := by
    by_cases hv : v ∈ B
    · obtain ⟨m, e, he, hb⟩ := vectorChecks_round k a v (fun w hw => ha w (hB v hv w hw))
      exact ⟨m, e, fun _ => ⟨he, hb⟩⟩
    · exact ⟨0, 0, fun h => (hv h).elim⟩
  choose E e hE using hr
  have hp (R : List (ℤ × Point)) (hR : R ∈ L) (p : ℤ × Point) (hp : p ∈ R) : p.2 ∈ B := by
    exact List.mem_flatMap.mpr ⟨R, hR, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
  refine ⟨k, E, e, ?_, ?_⟩
  · intro R hR p hp'
    have hv := hp R hR p hp'
    have ⟨he, hbound⟩ := hE p.2 hv
    rw [← he]
    exact ⟨ha _ (hB _ hv _ (vectorChecks_self k p.2)), hbound⟩
  · intro R hR hzero
    apply exact_rounding a ((5 : ℝ) ^ k) E e R hzero _ (fun p hp' => hE p.2 (hp R hR p hp'))
    have hweight : (relationWeight R : ℝ) ≤ (L.map relationWeight).sum := by
      exact_mod_cast list_weight_le R L hR
    have hpow := five_pow_ge k
    have hk : (k : ℝ) = 3 * ((L.map relationWeight).sum : ℝ) := by
      dsimp only [k]
      rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [hk] at hpow
    linarith only [hweight, hpow]

lemma closed_shell_walk_even (d : ℝ) (hd : 0 < d) (c : Point → ZMod 3)
    (hc : ∀ v, ∀ w ∈ Shell d, c (v + w) ≠ c v)
    (l : List Point) (hl : ∀ w ∈ l, w ∈ Shell d) (hzero : l.sum = 0) : Even l.length := by
  cases l with
  | nil => simp
  | cons v l =>
    let W := v :: l
    change Even W.length
    have h₀ : v ∈ Shell d := hl v (by simp)
    obtain ⟨u, hu, hu'⟩ := shell_has_nonzero_first d hd h₀
    let R₀ := W.map fun v => ((1 : ℤ), v)
    let L := R₀ :: W.flatMap stepRelations
    obtain ⟨k, E, e, hphase, hexact⟩ := finite_phase_certificate d c hc hu hu' L (by
      intro R hR p hp
      simp only [L, List.mem_cons, List.mem_flatMap] at hR
      rcases hR with rfl | ⟨w, hw, hR⟩
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
        exact hl w hw
      · exact shell_stepRelations d (hl w hw) hR hp)
    have hE (w : Point) (hw : w ∈ W) : E w % 4 = 2 := by
      have hm (R : List (ℤ × Point)) (hR : R ∈ stepRelations w) : R ∈ L :=
        List.mem_cons_of_mem R₀ (List.mem_flatMap.mpr ⟨w, hw, hR⟩)
      exact inMiddle_grid_residue k w E e (fun R hR => hexact R (hm R hR))
        (hphase (turnsGrid w) (hm _ (by simp [stepRelations])))
    have hR₀ : directionSum R₀ = 0 := (directionSum_ones W).trans hzero
    have hsum := (hexact R₀ (by simp [L]) hR₀).1
    have hmod := list_sum_residue W E hE
    change integerValue E R₀ % 4 = _ at hmod
    rw [hsum] at hmod
    exact ⟨W.length / 2, by omega⟩

def vectorOf (v : Point) : Fin 3 → ℚ := ![v.1, v.2.1, v.2.2]

end OMA.RationalDistance

-- Adapted from merged Apache-2.0 proofs/oeis-a004215.lean
/-!
The following three-square proof in namespace Nat is adapted from ATLAS,
MathlibExt/NumberTheory/QuadraticForms/LegendreThreeSquare.lean, commit
dcb77c85757e945810657e5dce688ae82ff8eb25. The module header was removed
and conditional rewrite lemmas were updated for this Mathlib version.

Source: https://github.com/Deicyde/atlas-lean/blob/dcb77c85757e945810657e5dce688ae82ff8eb25/MathlibExt/NumberTheory/QuadraticForms/LegendreThreeSquare.lean
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
The upstream license is reproduced at the end of this file.
-/

namespace Nat

/-- Divisibility step of Ankeny's proof: a small nonzero lattice value divisible
by both `m` and `k` (which are coprime since `m ∣ k + 1`) and below `2 * m * k`
must equal `m * k`. -/
private theorem ankeny_lattice_value_eq {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hmk : m ∣ k + 1) {b : ℤ} (hb : (k : ℤ) ∣ b ^ 2 + (m : ℤ))
    {R X T : ℤ} (hne : ¬ (R = 0 ∧ X = 0 ∧ T = 0))
    (hRX : (m : ℤ) ∣ R - X) (hXT : (k : ℤ) ∣ X - b * T)
    (hlt : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 < 2 * (m : ℤ) * (k : ℤ)) :
    (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 = (m : ℤ) * (k : ℤ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hVnn : (0 : ℤ) ≤ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    positivity
  have hVne : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 ≠ 0 := by
    intro hV0
    have e1 : (0 : ℤ) ≤ (k : ℤ) * R ^ 2 := by positivity
    have e2 : (0 : ℤ) ≤ X ^ 2 := by positivity
    have e3 : (0 : ℤ) ≤ (m : ℤ) * T ^ 2 := by positivity
    have g1 : (k : ℤ) * R ^ 2 = 0 := le_antisymm (by linarith) e1
    have g2 : X ^ 2 = 0 := le_antisymm (by linarith) e2
    have g3 : (m : ℤ) * T ^ 2 = 0 := le_antisymm (by linarith) e3
    obtain ⟨hR, hX, hT⟩ : (k : ℤ) * R ^ 2 = 0 ∧ X ^ 2 = 0 ∧ (m : ℤ) * T ^ 2 = 0 :=
      ⟨g1, g2, g3⟩
    have hR0 : R = 0 := by
      by_contra hR
      have hpos2 : (0 : ℤ) < (k : ℤ) * R ^ 2 :=
        mul_pos hkZ (sq_pos_of_ne_zero hR)
      linarith
    have hX0 : X = 0 := by
      by_contra hX
      have hpos : (0 : ℤ) < X ^ 2 := sq_pos_of_ne_zero hX
      linarith
    have hT0 : T = 0 := by
      by_contra hT
      have hpos2 : (0 : ℤ) < (m : ℤ) * T ^ 2 :=
        mul_pos hmZ (sq_pos_of_ne_zero hT)
      linarith
    exact hne ⟨hR0, hX0, hT0⟩
  have hVpos : (0 : ℤ) < (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 :=
    lt_of_le_of_ne hVnn (Ne.symm hVne)
  -- `k` divides the value, via `X ≡ b * T`.
  have hX : b * T ≡ X [ZMOD (k : ℤ)] := Int.modEq_iff_dvd.mpr hXT
  have hkV : (k : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    have e1 : (b * T) ^ 2 ≡ X ^ 2 [ZMOD (k : ℤ)] := hX.pow 2
    have e2 : (b * T) ^ 2 + (m : ℤ) * T ^ 2 ≡ X ^ 2 + (m : ℤ) * T ^ 2
        [ZMOD (k : ℤ)] := e1.add_right _
    have hrr : (b * T) ^ 2 + (m : ℤ) * T ^ 2 = (b ^ 2 + (m : ℤ)) * T ^ 2 := by
      ring
    rw [hrr] at e2
    have hzero : (b ^ 2 + (m : ℤ)) * T ^ 2 ≡ 0 [ZMOD (k : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hb _)
    have hfin : X ^ 2 + (m : ℤ) * T ^ 2 ≡ 0 [ZMOD (k : ℤ)] := e2.symm.trans hzero
    have hdvd : (k : ℤ) ∣ X ^ 2 + (m : ℤ) * T ^ 2 := by
      have h := hfin.dvd
      rwa [zero_sub, dvd_neg] at h
    have h1 : (k : ℤ) ∣ (k : ℤ) * R ^ 2 := dvd_mul_right _ _
    have h := h1.add hdvd
    rwa [← add_assoc] at h
  -- `m` divides the value, via `R ≡ X` and `k + 1 ≡ 0`.
  have hR : X ≡ R [ZMOD (m : ℤ)] := Int.modEq_iff_dvd.mpr hRX
  have hmV : (m : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    have e1 : (k : ℤ) * X ^ 2 ≡ (k : ℤ) * R ^ 2 [ZMOD (m : ℤ)] :=
      (Int.ModEq.refl _).mul (hR.pow 2)
    have hmid : (k : ℤ) * X ^ 2 + X ^ 2 ≡ (k : ℤ) * R ^ 2 + X ^ 2
        [ZMOD (m : ℤ)] := e1.add (Int.ModEq.refl _)
    have hring : (k : ℤ) * X ^ 2 + X ^ 2 = ((k : ℤ) + 1) * X ^ 2 := by ring
    rw [hring] at hmid
    have hkm : ((k : ℤ) + 1) * X ^ 2 ≡ 0 [ZMOD (m : ℤ)] := by
      have hcast : (m : ℤ) ∣ ((k : ℤ) + 1) := by exact_mod_cast hmk
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hcast _)
    have hfin : (k : ℤ) * R ^ 2 + X ^ 2 ≡ 0 [ZMOD (m : ℤ)] :=
      hmid.symm.trans hkm
    have hdvd : (m : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 := by
      have h := hfin.dvd
      rwa [zero_sub, dvd_neg] at h
    have h2 : (m : ℤ) ∣ (m : ℤ) * T ^ 2 := dvd_mul_right _ _
    exact hdvd.add h2
  -- `(m : ℤ)` and `(k : ℤ)` are coprime since `m ∣ k + 1`, so their product
  -- divides the value.
  have hiso : IsCoprime (m : ℤ) (k : ℤ) := by
    obtain ⟨t, ht⟩ := hmk
    refine ⟨(t : ℤ), -1, ?_⟩
    have h2 : ((k + 1 : ℕ) : ℤ) = ((m * t : ℕ) : ℤ) := by exact_mod_cast ht
    push_cast at h2
    linear_combination -h2
  have hmkV : (m : ℤ) * (k : ℤ)
      ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := hiso.mul_dvd hmV hkV
  have hmkZ : (0 : ℤ) < (m : ℤ) * (k : ℤ) := mul_pos hmZ hkZ
  obtain ⟨j, hj⟩ := hmkV
  have hjpos : 0 < j := by
    by_contra h
    push Not at h
    have hle : (m : ℤ) * (k : ℤ) * j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmkZ) h
    linarith
  have hjlt : j < 2 := by
    by_contra h
    push Not at h
    have hle : 2 * ((m : ℤ) * (k : ℤ)) ≤ (m : ℤ) * (k : ℤ) * j := by
      calc 2 * ((m : ℤ) * (k : ℤ)) = ((m : ℤ) * (k : ℤ)) * 2 := by ring
        _ ≤ ((m : ℤ) * (k : ℤ)) * j :=
          mul_le_mul_of_nonneg_left h (le_of_lt hmkZ)
    linarith
  have hj1 : j = 1 := by omega
  rw [hj1, mul_one] at hj
  exact hj

/-- Valuation step: if `-d` is not a square in `ZMod p`, then every value of
`X ^ 2 + d * T ^ 2` has even `p`-adic valuation. -/
private theorem even_padicValInt_sq_add_mul_sq_of_not_isSquare {p : ℕ} [Fact p.Prime]
    {d : ℤ} (hd : ¬ IsSquare (-(d : ZMod p))) (X T : ℤ) :
    Even (padicValInt p (X ^ 2 + d * T ^ 2)) := by
  have hp2 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have key : ∀ N : ℕ, ∀ X T : ℤ, X.natAbs + T.natAbs = N →
      Even (padicValInt p (X ^ 2 + d * T ^ 2)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro X T hNT
      by_cases h0 : X ^ 2 + d * T ^ 2 = 0
      · rw [h0, padicValInt.zero]
        exact ⟨0, rfl⟩
      by_cases hdvd : (p : ℤ) ∣ X ^ 2 + d * T ^ 2
      · have hT : (p : ℤ) ∣ T := by
          by_contra hT
          have hTz : (T : ZMod p) ≠ 0 := fun hz =>
            hT ((ZMod.intCast_zmod_eq_zero_iff_dvd T p).mp hz)
          have hcast : (X : ZMod p) ^ 2 + (d : ZMod p) * (T : ZMod p) ^ 2 = 0 := by
            have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
            push_cast at h
            exact h
          set x : ZMod p := (X : ZMod p) with hx
          set t : ZMod p := (T : ZMod p) with ht
          set δ : ZMod p := (d : ZMod p) with hδ
          have hx2 : x ^ 2 = -(δ * t ^ 2) := by linear_combination hcast
          have e2 : (t⁻¹) ^ 2 * t ^ 2 = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hTz, one_pow]
          have e3 : -(δ * t ^ 2) * (t⁻¹) ^ 2 = -δ := by
            have e4 : -(δ * t ^ 2) * (t⁻¹) ^ 2 = -δ * ((t⁻¹) ^ 2 * t ^ 2) := by
              ring
            rw [e4, e2, mul_one]
          have hsq : -(δ) = (x * t⁻¹) * (x * t⁻¹) := by
            have e : (x * t⁻¹) * (x * t⁻¹) = x ^ 2 * (t⁻¹) ^ 2 := by ring
            rw [e, hx2, e3]
          exact hd ⟨x * t⁻¹, hsq⟩
        have hT2 : (p : ℤ) ∣ d * T ^ 2 :=
          dvd_mul_of_dvd_right (dvd_pow hT two_ne_zero) _
        have hX2 : (p : ℤ) ∣ X ^ 2 := (dvd_add_left hT2).mp hdvd
        have hX : (p : ℤ) ∣ X := hpZ.dvd_of_dvd_pow hX2
        obtain ⟨X', hX'⟩ := hX
        obtain ⟨T', hT'⟩ := hT
        have hfactor : X ^ 2 + d * T ^ 2
            = (p : ℤ) ^ 2 * (X' ^ 2 + d * T' ^ 2) := by
          rw [hX', hT']
          ring
        have hSne : X' ^ 2 + d * T' ^ 2 ≠ 0 := by
          intro hcon
          apply h0
          rw [hfactor, hcon, mul_zero]
        have hpp : padicValInt p ((p : ℤ) ^ 2) = 2 := by
          have h1 : (p : ℤ) ^ 2 = (p : ℤ) * (p : ℤ) := by ring
          have hp0 : (p : ℤ) ≠ 0 := by
            have := hp2
            omega
          rw [h1, padicValInt.mul hp0 hp0, padicValInt.self hp2]
        have hval : padicValInt p (X ^ 2 + d * T ^ 2)
            = 2 + padicValInt p (X' ^ 2 + d * T' ^ 2) := by
          rw [hfactor, padicValInt.mul (by positivity) hSne, hpp]
        have eX : X.natAbs = p * X'.natAbs := by
          rw [hX', Int.natAbs_mul, Int.natAbs_natCast]
        have eT : T.natAbs = p * T'.natAbs := by
          rw [hT', Int.natAbs_mul, Int.natAbs_natCast]
        have hXle : X'.natAbs ≤ X.natAbs := by
          rw [eX]
          exact le_mul_of_one_le_left (Nat.zero_le _) hp2.le
        have hTle : T'.natAbs ≤ T.natAbs := by
          rw [eT]
          exact le_mul_of_one_le_left (Nat.zero_le _) hp2.le
        have hne00 : X ≠ 0 ∨ T ≠ 0 := by
          by_contra hcon
          push Not at hcon
          apply h0
          rw [hcon.1, hcon.2]
          simp
        have hltN : X'.natAbs + T'.natAbs < N := by
          have hXlt : X ≠ 0 → X'.natAbs < X.natAbs := by
            intro hneX
            have hneX' : X' ≠ 0 := by
              intro hcon
              apply hneX
              rw [hX', hcon, mul_zero]
            rw [eX]
            have hpos : 0 < X'.natAbs := Int.natAbs_pos.mpr hneX'
            calc X'.natAbs = 1 * X'.natAbs := (one_mul _).symm
              _ < p * X'.natAbs := by
                rw [one_mul]
                exact lt_mul_of_one_lt_left hpos hp2
          have hTlt : T ≠ 0 → T'.natAbs < T.natAbs := by
            intro hneT
            have hneT' : T' ≠ 0 := by
              intro hcon
              apply hneT
              rw [hT', hcon, mul_zero]
            rw [eT]
            have hpos : 0 < T'.natAbs := Int.natAbs_pos.mpr hneT'
            calc T'.natAbs = 1 * T'.natAbs := (one_mul _).symm
              _ < p * T'.natAbs := by
                rw [one_mul]
                exact lt_mul_of_one_lt_left hpos hp2
          rcases hne00 with hneX | hneT
          · have := hXlt hneX
            omega
          · have := hTlt hneT
            omega
        have ihE := ih _ hltN X' T' rfl
        rw [hval]
        obtain ⟨r, hr⟩ := ihE
        exact ⟨r + 1, by omega⟩
      · rw [padicValInt.eq_zero_of_not_dvd hdvd]
        exact ⟨0, rfl⟩
  exact key _ X T rfl

/-- Two-square step: from `m = R ^ 2 + N` and `k * N = X ^ 2 + m * T ^ 2`,
with `m` squarefree and no prime factor of `k` congruent to `3 mod 4`,
conclude `N` is a sum of two natural squares. -/
private theorem ankeny_exists_two_sq_of_rep {m k : ℕ} (hm : Squarefree m)
    (hk : 0 < k) (hmk : m ∣ k + 1)
    (hk4 : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3)
    {R X T : ℤ} {N : ℕ} (hRm : (m : ℤ) = R ^ 2 + (N : ℤ))
    (hrep : (k : ℤ) * (N : ℤ) = X ^ 2 + (m : ℤ) * T ^ 2) :
    ∃ a c : ℕ, N = a ^ 2 + c ^ 2 := by
  by_cases hN0 : N = 0
  · subst hN0
    exact ⟨0, 0, by simp⟩
  rw [Nat.eq_sq_add_sq_iff]
  intro q hq hq4
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvdN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hqprime⟩
  have hpZq : _root_.Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqprime
  have hqN : (q : ℤ) ∣ (N : ℤ) := by exact_mod_cast hqdvdN
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hqprime.ne_zero
  by_cases hqm : (q : ℤ) ∣ (m : ℤ)
  · -- Case `q ∣ m`: derive a contradiction from `-1` being a square mod `q`.
    have hqmN : q ∣ m := Int.natCast_dvd_natCast.mp hqm
    have hqk1 : q ∣ k + 1 := dvd_trans hqmN hmk
    rcases hqmN with ⟨m₁, hm₁⟩
    have hqm1 : ¬ q ∣ m₁ := by
      intro hd
      obtain ⟨t, ht⟩ := hd
      have hqq : q * q ∣ m := ⟨t, by rw [hm₁, ht]; ring⟩
      exact (Nat.squarefree_iff_prime_squarefree.mp hm) q hqprime hqq
    have hR2 : (q : ℤ) ∣ R ^ 2 := by
      have e : R ^ 2 = (m : ℤ) - (N : ℤ) := by omega
      rw [e]
      obtain ⟨a, ha⟩ := hqm
      obtain ⟨b, hb⟩ := hqN
      exact ⟨a - b, by linear_combination ha - hb⟩
    have hR : (q : ℤ) ∣ R := hpZq.dvd_of_dvd_pow hR2
    have hX2 : (q : ℤ) ∣ X ^ 2 := by
      have e : X ^ 2 = (k : ℤ) * (N : ℤ) - (m : ℤ) * T ^ 2 := by omega
      rw [e]
      obtain ⟨a, ha⟩ := dvd_mul_of_dvd_right hqN ((k : ℤ))
      obtain ⟨b, hb⟩ := dvd_mul_of_dvd_right hqm (T ^ 2)
      exact ⟨a - b, by linear_combination ha - hb⟩
    have hX : (q : ℤ) ∣ X := hpZq.dvd_of_dvd_pow hX2
    obtain ⟨R₁, hR₁⟩ := hR
    obtain ⟨X₁, hX₁⟩ := hX
    obtain ⟨N₁, hN₁⟩ := hqdvdN
    have hdiv : (k : ℤ) * (N₁ : ℤ) = (q : ℤ) * X₁ ^ 2 + (m₁ : ℤ) * T ^ 2 := by
      have h := hrep
      rw [hN₁, hm₁, hX₁] at h
      push_cast at h
      have h2 : ((k : ℤ) * (N₁ : ℤ)) * (q : ℤ)
          = ((q : ℤ) * X₁ ^ 2 + (m₁ : ℤ) * T ^ 2) * (q : ℤ) := by
        linear_combination h
      exact mul_right_cancel₀ hq0 h2
    have hNm : (N₁ : ℤ) = (m₁ : ℤ) - (q : ℤ) * R₁ ^ 2 := by
      have h := hRm
      rw [hN₁, hm₁, hR₁] at h
      push_cast at h
      have hcan : ((m₁ : ℤ) - (N₁ : ℤ)) * (q : ℤ)
          = ((q : ℤ) * R₁ ^ 2) * (q : ℤ) := by
        linear_combination h
      have hcan2 := mul_right_cancel₀ hq0 hcan
      omega
    have hdivZ : (k : ZMod q) * ((N₁ : ℕ) : ZMod q)
        = ((m₁ : ℕ) : ZMod q) * (T : ZMod q) ^ 2 := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hdiv
      simpa using h
    have hNmZ : ((N₁ : ℕ) : ZMod q) = ((m₁ : ℕ) : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hNm
      simpa using h
    rw [hNmZ] at hdivZ
    have hm1z : ((m₁ : ℕ) : ZMod q) ≠ 0 := by
      intro hz
      apply hqm1
      have hz' : ((((m₁ : ℕ)) : ℤ) : ZMod q) = 0 := by exact_mod_cast hz
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz'
      exact Int.natCast_dvd_natCast.mp hdvd
    have hkT : (k : ZMod q) = (T : ZMod q) ^ 2 := by
      have h := hdivZ
      rw [mul_comm ((m₁ : ℕ) : ZMod q) _] at h
      exact mul_right_cancel₀ hm1z h
    have hk1 : ((k : ℕ) : ZMod q) = -1 := by
      have hdvd : (q : ℤ) ∣ ((k : ℕ) : ℤ) + 1 := by exact_mod_cast hqk1
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
      have hz2 : ((k : ℕ) : ZMod q) + 1 = 0 := by
        simpa using hz
      linear_combination hz2
    have hsqN : IsSquare (-1 : ZMod q) := ⟨(T : ZMod q), by rw [← hk1, hkT, pow_two]⟩
    exact absurd hq4 (ZMod.exists_sq_eq_neg_one_iff.mp hsqN)
  · -- Case `¬ q ∣ m`: the valuation of `N` is even.
    have hqmB : ¬ q ∣ m := fun hd => hqm (by exact_mod_cast hd)
    have hqk : ¬ q ∣ k := fun hd => (hk4 q hqprime hd) hq4
    have hNq : ((N : ℕ) : ZMod q) = 0 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqN
      exact_mod_cast h
    have hRmZ : ((m : ℕ) : ZMod q) = (R : ZMod q) ^ 2 + ((N : ℕ) : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hRm
      simpa using h
    have hnsqB : ¬ IsSquare (-((((m : ℕ)) : ℤ) : ZMod q)) := by
      intro hs
      have hRz : (R : ZMod q) ≠ 0 := by
        intro hz
        apply hqmB
        have h : ((m : ℕ) : ZMod q) = 0 := by
          rw [hRmZ, hz, hNq]
          simp
        have h' : ((((m : ℕ)) : ℤ) : ZMod q) = 0 := by exact_mod_cast h
        have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
        exact Int.natCast_dvd_natCast.mp hdvd
      obtain ⟨s, hs⟩ := hs
      have hRmz : (R : ZMod q) ^ 2 = ((((m : ℕ)) : ℤ) : ZMod q) := by
        have h := hRmZ
        rw [hNq, add_zero] at h
        exact_mod_cast h.symm
      have hsq1 : (-1 : ZMod q)
          = (s * (R : ZMod q)⁻¹) * (s * (R : ZMod q)⁻¹) := by
        have eR : (R : ZMod q) * (R : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ hRz
        have e : (s * (R : ZMod q)⁻¹) * (s * (R : ZMod q)⁻¹)
            = (s * s) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) := by ring
        have e3 : ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2 = 1 := by
          have e4 : ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2
              = ((R : ZMod q) * (R : ZMod q)⁻¹) ^ 2 := by ring
          rw [e4, eR, one_pow]
        have e6 : -((R : ZMod q) ^ 2) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹)
            = -1 := by
          have e7 : -((R : ZMod q) ^ 2) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹)
              = -(((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2) := by
            ring
          rw [e7, e3]
        rw [e, ← hs, ← hRmz]
        exact e6.symm
      exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨_, hsq1⟩) hq4
    have hmul : padicValInt q ((k : ℤ) * (N : ℤ))
        = padicValNat q k + padicValNat q N := by
      have hk0 : (k : ℤ) ≠ 0 := by
        have := hk
        omega
      have hN0' : (N : ℤ) ≠ 0 := by
        have := hN0
        omega
      rw [padicValInt.mul hk0 hN0', padicValInt.of_nat, padicValInt.of_nat]
    have heven := even_padicValInt_sq_add_mul_sq_of_not_isSquare (p := q) hnsqB X T
    rw [← hrep, hmul, padicValNat.eq_zero_of_not_dvd hqk, zero_add] at heven
    exact heven

/-- Jacobi step, case `m ≡ 1 (mod 4)`: `-m` is a nonzero square in `ZMod q`. -/
private theorem isSquare_neg_of_one_mod_four_case {q m : ℕ} [Fact q.Prime]
    (hq : q % 4 = 1) (hm : m % 4 = 1) (hdvd : m ∣ q + 1) :
    IsSquare (-((m : ℕ) : ZMod q)) ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 1, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  -- `q ≡ -1 (mod m)` as integers.
  have hmod : (q : ℤ) % ((m : ℕ) : ℤ) = (-1 : ℤ) % ((m : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hcast : ((m : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hdvd
    have h0 : ((q : ℤ) + 1) % ((m : ℕ) : ℤ) = 0 := Int.emod_eq_zero_of_dvd hcast
    have heq : (q : ℤ) - (-1) = (q : ℤ) + 1 := by ring
    rw [heq]
    exact h0
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq
  have hchim : ZMod.χ₄ (↑m : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hm
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ hqodd, hchiq, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four hm hqodd,
      jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hmodd, hchim]
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hsq, by simpa using hqm0⟩

/-- Jacobi step, case `m ≡ 3 (mod 8)`: `-m` is a nonzero square in `ZMod q`. -/
private theorem isSquare_neg_of_three_mod_eight_case {q m : ℕ} [Fact q.Prime]
    (hq : q % 4 = 1) (hm : m % 8 = 3) (hdvd : m ∣ 2 * q + 1) :
    IsSquare (-((m : ℕ) : ZMod q)) ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ 2 * q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ 2 * (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 2, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  -- `-2 * q ≡ 1 (mod m)` as integers.
  have hmod2 : (-2 * (q : ℤ)) % ((m : ℕ) : ℤ) = (1 : ℤ) % ((m : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd2 : ((m : ℕ) : ℤ) ∣ (-2 * (q : ℤ)) - 1 := by
      have hcast : ((m : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 := by exact_mod_cast hdvd
      obtain ⟨a, ha⟩ := hcast
      exact ⟨-a, by linear_combination -ha⟩
    exact Int.emod_eq_zero_of_dvd hdvd2
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq
  have hchi8 : ZMod.χ₈' (↑m : ZMod 8) = 1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight, if_neg (by omega : ¬ m % 2 = 0),
      if_pos (Or.inr hm)]
  have hJq : jacobiSym ((q : ℤ)) m = 1 := by
    have h2q1 : jacobiSym (-2 * (q : ℤ)) m = 1 := by
      rw [jacobiSym.mod_left' hmod2, jacobiSym.one_left]
    have hsplit := jacobiSym.mul_left (-2 : ℤ) ((q : ℤ)) m
    have hneg2 : jacobiSym (-2 : ℤ) m = 1 := by
      rw [jacobiSym.at_neg_two hmodd]
      exact hchi8
    rw [hsplit, hneg2, one_mul] at h2q1
    exact h2q1
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ hqodd, hchiq, one_mul,
      (jacobiSym.quadratic_reciprocity_one_mod_four hq hmodd).symm, hJq]
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hsq, by simpa using hqm0⟩

/-- Jacobi step, case `m ≡ 2 (mod 4)`: then `q ≡ 1 (mod 4)` and `-m` is a
nonzero square in `ZMod q`. Here `m = 2 * m'` with `m'` odd. -/
private theorem isSquare_neg_of_two_mod_four_case {q m : ℕ} [Fact q.Prime]
    (hm : m % 4 = 2) (hdvd : m ∣ q + 1) (hq8 : q % 8 = (m - 1) % 8) :
    q % 4 = 1 ∧ IsSquare (-((m : ℕ) : ZMod q))
      ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hq4 : q % 4 = 1 := by omega
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmeven : Even m := Nat.even_iff.mpr (by omega)
  obtain ⟨m', hm'⟩ := hmeven
  have hm2 : m = 2 * m' := by omega
  have hm'odd : Odd m' := by
    rw [Nat.odd_iff]
    omega
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 1, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  have hmZ : ((m : ℕ) : ℤ) = 2 * ((m' : ℕ) : ℤ) := by exact_mod_cast hm2
  -- `q ≡ -1 (mod m')` as integers.
  have hmod' : (q : ℤ) % ((m' : ℕ) : ℤ) = (-1 : ℤ) % ((m' : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd' : m' ∣ q + 1 :=
      dvd_trans ⟨2, by rw [hm2]; ring⟩ hdvd
    have hcast : ((m' : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hdvd'
    have h0 : ((q : ℤ) + 1) % ((m' : ℕ) : ℤ) = 0 := Int.emod_eq_zero_of_dvd hcast
    have heq : (q : ℤ) - (-1) = (q : ℤ) + 1 := by ring
    rw [heq]
    exact h0
  have e1 : (-((m : ℕ) : ℤ)) = -(2 * ((m' : ℕ) : ℤ)) := by rw [hmZ]
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq4
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, e1, jacobiSym.neg _ hqodd,
      jacobiSym.mul_left, jacobiSym.at_two hqodd,
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hm'odd).symm,
      jacobiSym.mod_left' hmod', jacobiSym.at_neg_one hm'odd]
    have h2 : m' % 2 = 1 := Nat.odd_iff.mp hm'odd
    have hm'4 : m' % 4 = 1 ∨ m' % 4 = 3 := by omega
    rcases hm'4 with h1 | h3
    · have e41 : ZMod.χ₄ (↑q : ZMod 4) = 1 := hchiq
      have e81 : ZMod.χ₈ (↑q : ZMod 8) = 1 := by
        have hq81 : q % 8 = 1 := by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega : ¬ q % 2 = 0),
          if_pos (by omega : q % 8 = 1 ∨ q % 8 = 7)]
      have e4m : ZMod.χ₄ (↑m' : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four h1
      rw [e41, e81, e4m]
      norm_num
    · have e41 : ZMod.χ₄ (↑q : ZMod 4) = 1 := hchiq
      have e85 : ZMod.χ₈ (↑q : ZMod 8) = -1 := by
        have hq85 : q % 8 = 5 := by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega : ¬ q % 2 = 0),
          if_neg (by omega : ¬ (q % 8 = 1 ∨ q % 8 = 7))]
      have e4m : ZMod.χ₄ (↑m' : ZMod 4) = -1 := by
        rw [ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega : ¬ m' % 2 = 0),
          if_neg (by omega : ¬ m' % 4 = 1)]
      rw [e41, e85, e4m]
      norm_num
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hq4, hsq, by simpa using hqm0⟩

/-- An odd `a` coprime to `n` is coprime to `4 * n`. -/
private theorem ankeny_coprime_aux {a n : ℕ} (hodd : Odd a)
    (hcop : Nat.Coprime a n) : Nat.Coprime a (4 * n) := by
  have h2 : Nat.Coprime a 2 := by
    obtain ⟨t, ht⟩ := hodd
    have hbez : IsCoprime (((a : ℕ)) : ℤ) (((2 : ℕ)) : ℤ) := by
      refine ⟨1, -(t : ℤ), ?_⟩
      have htZ : ((a : ℕ) : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
      omega
    have h := Int.isCoprime_iff_nat_coprime.mp hbez
    simpa using h
  have h4 : Nat.Coprime a 4 := by
    have h := Nat.coprime_mul_iff_right.mpr ⟨h2, h2⟩
    rwa [show (2 : ℕ) * 2 = 4 from rfl] at h
  exact Nat.coprime_mul_iff_right.mpr ⟨h4, hcop⟩

/-- Dirichlet helper: a residue `a` coprime to `4 * m` yields a prime
`q ≡ a (mod 4 * m)` exceeding `4 * m`. -/
private theorem ankeny_dirichlet_prime {m a : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime a (4 * m)) :
    ∃ q : ℕ, q.Prime ∧ (4 * m) < q ∧ q % (4 * m) = a % (4 * m) := by
  have hne : NeZero (4 * m) := ⟨by omega⟩
  have hunit : IsUnit ((a : ℕ) : ZMod (4 * m)) :=
    (ZMod.isUnit_iff_coprime a (4 * m)).mpr hcop
  obtain ⟨q, hqgt, hqprime, hqeq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) hunit (4 * m)
  exact ⟨q, hqprime, hqgt,
    (ZMod.natCast_eq_natCast_iff' q a (4 * m)).mp hqeq⟩

/-- From `-m` a square mod `q`, get an integer root `b₀` with `q ∣ b₀ ^ 2 + m`. -/
private theorem ankeny_sq_root_mod {q m : ℕ} [NeZero q]
    (hsq : IsSquare (-((m : ℕ) : ZMod q))) :
    ∃ b₀ : ℤ, (q : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
  obtain ⟨s, hs⟩ := hsq
  refine ⟨((s.val : ℕ) : ℤ), ?_⟩
  have hsq0 : (((s.val : ℕ)) : ZMod q) = s := ZMod.natCast_zmod_val s
  have hcast : (s ^ 2 + ((m : ℕ) : ZMod q)) = 0 := by
    rw [pow_two, ← hs, neg_add_cancel]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, hsq0]
  exact hcast

/-- The sum-of-squares ball in `Fin 3 → ℝ`: volume, convexity, symmetry,
openness. It is the preimage of the Euclidean ball under `WithLp.toLp`. -/
private theorem volume_setOf_sum_sq_lt_fin_three {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
        = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)
    ∧ Convex ℝ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
    ∧ (∀ x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2},
      -x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2})
    ∧ IsOpen {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
  have hmem : ∀ x : Fin 3 → ℝ,
      (∑ i, (x i) ^ 2 < r ^ 2)
        ↔ WithLp.toLp 2 x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    intro x
    rw [Metric.mem_ball, _root_.dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    rw [Real.sqrt_lt' hr]
  have hset : {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
      = WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    ext x
    simp only [Set.mem_preimage]
    exact hmem x
  have hvol : MeasureTheory.volume {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
      = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    rw [hset, (PiLp.volume_preserving_toLp (ι := Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet]
    exact EuclideanSpace.volume_ball_fin_three _ _
  have hconv : Convex ℝ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    rw [hset]
    exact Convex.linear_preimage (convex_ball _ _)
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  have hsymm : ∀ x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2},
      -x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    intro x hx
    change ∑ i, ((-x) i) ^ 2 < r ^ 2
    simp only [Pi.neg_apply, neg_sq]
    exact hx
  have hopen : IsOpen {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    rw [hset]
    exact Continuous.isOpen_preimage (PiLp.continuous_toLp 2 _) _ Metric.isOpen_ball
  exact ⟨hvol, hconv, hsymm, hopen⟩

/-- Minkowski for an ellipsoid in `ℝ³`: a real `3 × 3` matrix with nonzero
determinant sends some nonzero integer vector into the ball of radius `r`,
provided `8 * |det M| < (π * 4 / 3) * r ^ 3`. -/
private theorem exists_int_ne_zero_sum_sq_mulVec_lt
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hdet : M.det ≠ 0)
    (r : ℝ) (hr : 0 < r)
    (hvol : 8 * |M.det| < (Real.pi * 4 / 3) * r ^ 3) :
    ∃ u : Fin 3 → ℤ, u ≠ 0 ∧
      ∑ i, ((M.mulVec (fun i => ((u i : ℤ) : ℝ))) i) ^ 2 < r ^ 2 := by
  obtain ⟨hBvol, hBconv, hBsymm, -⟩ := volume_setOf_sum_sq_lt_fin_three hr
  set f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M with hf
  set S : Set (Fin 3 → ℝ) := f ⁻¹' {x | ∑ i, (x i) ^ 2 < r ^ 2} with hS
  have hSconv : Convex ℝ S := hBconv.linear_preimage f
  have hSsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    have hx' : f x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := hx
    have hneg : f (-x) ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
      rw [map_neg]
      exact hBsymm _ hx'
    exact hneg
  have hdetf : LinearMap.det f ≠ 0 := by
    rw [hf, LinearMap.det_toLin']
    exact hdet
  have hSvol : MeasureTheory.volume S = ENNReal.ofReal (|M.det|⁻¹) *
      (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    rw [hS,
      MeasureTheory.Measure.addHaar_preimage_linearMap MeasureTheory.volume hdetf,
      hBvol]
    congr 1
    rw [hf, LinearMap.det_toLin', abs_inv]
  have hFvol : MeasureTheory.volume
      (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico]
    simp
  have hfin : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have hDpos : 0 < |M.det| := abs_pos.mpr hdet
  have hlat : MeasureTheory.volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < MeasureTheory.volume S := by
    rw [hFvol, hfin, one_mul]
    have h2 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num,
        ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
    rw [h2, hSvol, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ 3),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ |M.det|⁻¹),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hvol (inv_pos.mpr hDpos)
    have hinv : (8 : ℝ) = 8 * |M.det| * |M.det|⁻¹ := by field_simp
    rw [hinv]
    linear_combination hmul
  have : Countable
      ↥((Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup) :=
    inferInstanceAs
      (Countable ↥(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) MeasureTheory.volume)
      hSsymm hSconv hlat
  have hymem : (↑x : Fin 3 → ℝ) ∈
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) :=
    x.2
  rw [Module.Basis.mem_span_iff_repr_mem] at hymem
  choose u hu using hymem
  have hAlg : ∀ n : ℤ, (algebraMap ℤ ℝ) n = (((n : ℤ)) : ℝ) := fun n => by simp
  have hu' : ∀ i, (((u i : ℤ)) : ℝ) = (↑x : Fin 3 → ℝ) i := by
    intro i
    have h1 := hu i
    rw [Pi.basisFun_repr, hAlg] at h1
    exact h1
  refine ⟨u, ?_, ?_⟩
  · intro hu0
    apply hx0
    have hy0 : (↑x : Fin 3 → ℝ) = 0 := by
      funext i
      have h1 : u i = 0 := by simp [hu0]
      simp only [← hu' i, h1, Int.cast_zero, Pi.zero_apply]
    exact Subtype.ext (by simpa using hy0)
  · have hM : M.mulVec (fun i => ((u i : ℤ) : ℝ)) = f (↑x : Fin 3 → ℝ) := by
      rw [hf, Matrix.toLin'_apply]
      congr 1
      funext i
      exact hu' i
    rw [hM]
    simpa [hS] using hxS

/-- Small lattice point step of Ankeny's proof: for `m > 0`, `k > 0` and `b : ℤ`
there are integers `R, X, T`, not all zero, with `m ∣ R - X`, `k ∣ X - b * T`
and `k * R ^ 2 + X ^ 2 + m * T ^ 2 < 2 * m * k`. -/
private theorem ankeny_exists_small_lattice_point {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (b : ℤ) :
    ∃ R X T : ℤ, ¬ (R = 0 ∧ X = 0 ∧ T = 0) ∧ (m : ℤ) ∣ R - X ∧ (k : ℤ) ∣ X - b * T ∧
      (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 < 2 * (m : ℤ) * (k : ℤ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.sqrt (k : ℝ) * (m : ℝ), Real.sqrt (k : ℝ) * (k : ℝ),
        Real.sqrt (k : ℝ) * ((b : ℤ) : ℝ);
       0, (k : ℝ), ((b : ℤ) : ℝ);
       0, 0, Real.sqrt (m : ℝ)] with hM
  set r : ℝ := Real.sqrt (2 * (m : ℝ) * (k : ℝ)) with hr_def
  have hr_pos : 0 < r := by
    rw [hr_def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hdetM : M.det
      = Real.sqrt (k : ℝ) * (m : ℝ) * ((k : ℝ) * Real.sqrt (m : ℝ)) := by
    rw [Matrix.det_fin_three, hM]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hsk : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  have hsm : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hdetpos : 0 < M.det := by
    rw [hdetM]
    positivity
  have hdet : M.det ≠ 0 := ne_of_gt hdetpos
  have hsq : Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ)
      = Real.sqrt ((m : ℝ) * (k : ℝ)) := by
    rw [mul_comm ((m : ℝ)) ((k : ℝ))]
    exact (Real.sqrt_mul hkR.le _).symm
  have hsq2 : Real.sqrt (2 * (m : ℝ) * (k : ℝ))
      = Real.sqrt 2 * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
    rw [show 2 * (m : ℝ) * (k : ℝ) = 2 * ((m : ℝ) * (k : ℝ)) by ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)]
  have ht1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)]
    norm_num
  have h8 : (8 : ℝ) < Real.pi * 4 / 3 * 2 * Real.sqrt 2 := by
    have hpi := Real.pi_gt_three
    have h3 : (3 : ℝ) < Real.pi * Real.sqrt 2 := by
      nlinarith [hpi, ht1, Real.pi_pos,
        Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
    linarith
  have hr2 : r ^ 2 = 2 * (m : ℝ) * (k : ℝ) := by
    rw [hr_def]
    exact Real.sq_sqrt (by positivity)
  have hvol : 8 * |M.det| < (Real.pi * 4 / 3) * r ^ 3 := by
    have e1 : |M.det|
        = (m : ℝ) * (k : ℝ) * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
      have e1' : Real.sqrt (k : ℝ) * (m : ℝ) * ((k : ℝ) * Real.sqrt (m : ℝ))
          = (m : ℝ) * (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ)) := by ring
      rw [abs_of_pos hdetpos, hdetM, e1', hsq]
    have e2 : r ^ 3
        = 2 * ((m : ℝ) * (k : ℝ))
          * (Real.sqrt 2 * Real.sqrt ((m : ℝ) * (k : ℝ))) := by
      have er3 : r ^ 3 = r ^ 2 * r := by ring
      rw [er3, hr2, hr_def, hsq2]
      ring
    have hP : (0 : ℝ) < (m : ℝ) * (k : ℝ) * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
      positivity
    have hmain := mul_lt_mul_of_pos_left h8 hP
    rw [e1, e2]
    linear_combination hmain
  obtain ⟨u, hu0, hult⟩ := exists_int_ne_zero_sum_sq_mulVec_lt M hdet r hr_pos hvol
  set T : ℤ := u 2 with hT
  set X : ℤ := (k : ℤ) * u 1 + b * u 2 with hX
  set R : ℤ := (m : ℤ) * u 0 + X with hR
  have e0 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 0
      = Real.sqrt (k : ℝ) * ((R : ℤ) : ℝ) := by
    rw [hR, hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have e1 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 1 = ((X : ℤ) : ℝ) := by
    rw [hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have e2 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 2
      = Real.sqrt (m : ℝ) * ((T : ℤ) : ℝ) := by
    rw [hT, hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hksq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hkR.le
  have hmsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hmR.le
  rw [Fin.sum_univ_three, e0, e1, e2, mul_pow, mul_pow, hksq, hmsq, hr2] at hult
  have hint : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2
      < 2 * (m : ℤ) * (k : ℤ) := by
    exact_mod_cast hult
  have hdivR : (m : ℤ) ∣ R - X := ⟨u 0, by rw [hR]; ring⟩
  have hdivX : (k : ℤ) ∣ X - b * T := ⟨u 1, by rw [hX, hT]; ring⟩
  have hne : ¬ (R = 0 ∧ X = 0 ∧ T = 0) := by
    rintro ⟨hR0, hX0, hT0⟩
    apply hu0
    have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have hu2 : u 2 = 0 := by
      rw [hT] at hT0
      exact hT0
    have hu1 : u 1 = 0 := by
      have hX' : (k : ℤ) * u 1 + b * u 2 = 0 := by
        rw [← hX]
        exact hX0
      rw [hu2, mul_zero, add_zero] at hX'
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero hk0 hX'
    have hu0' : u 0 = 0 := by
      have hR' : (m : ℤ) * u 0 + X = 0 := by
        rw [← hR]
        exact hR0
      rw [hX0, add_zero] at hR'
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero hm0 hR'
    funext i
    fin_cases i
    · simpa using hu0'
    · simpa using hu1
    · simpa using hu2
  exact ⟨R, X, T, hne, hdivR, hdivX, hint⟩

/-- Three-square assembly: from the auxiliary modulus (`m ∣ k + 1`,
`k ∣ b ^ 2 + m`, no prime factor of `k` is `3 mod 4`), the small lattice value
`m * k` yields `m` as a sum of three natural squares. -/
private theorem ankeny_exists_three_sq_of_aux {m k : ℕ} (hm : Squarefree m)
    (hk : 0 < k) (hmk : m ∣ k + 1) {b : ℤ} (hb : (k : ℤ) ∣ b ^ 2 + (m : ℤ))
    (hk4 : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  obtain ⟨R, X, T, hne, hRX, hXT, hlt⟩ :=
    ankeny_exists_small_lattice_point hmpos hk b
  have hval := ankeny_lattice_value_eq hmpos hk hmk hb hne hRX hXT hlt
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hmpos
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hRle : R ^ 2 ≤ (m : ℤ) := by
    have h1 : (k : ℤ) * R ^ 2 ≤ (k : ℤ) * (m : ℤ) := by
      have hnn : (0 : ℤ) ≤ X ^ 2 + (m : ℤ) * T ^ 2 := by positivity
      linarith
    exact le_of_mul_le_mul_left h1 hkZ
  have hsq : ((((R.natAbs ^ 2 : ℕ))) : ℤ) = R ^ 2 := by
    exact_mod_cast Int.natAbs_sq R
  have hRnat : R.natAbs ^ 2 ≤ m := by
    have h2 : (((R.natAbs ^ 2 : ℕ)) : ℤ) ≤ ((m : ℕ) : ℤ) := by
      rw [hsq]
      exact hRle
    exact_mod_cast h2
  set N : ℕ := m - R.natAbs ^ 2 with hN
  have hNadd : R.natAbs ^ 2 + N = m := Nat.add_sub_cancel' hRnat
  have hRm : (m : ℤ) = R ^ 2 + (N : ℤ) := by
    have h2 : (N : ℤ) = (m : ℤ) - R ^ 2 := by
      rw [hN, Nat.cast_sub hRnat, hsq]
    linarith
  have hrep : (k : ℤ) * (N : ℤ) = X ^ 2 + (m : ℤ) * T ^ 2 := by
    linear_combination -hval - (k : ℤ) * hRm
  obtain ⟨a, c, hac⟩ := ankeny_exists_two_sq_of_rep hm hk hmk hk4 hRm hrep
  exact ⟨R.natAbs, a, c, by omega⟩

/-- Auxiliary modulus (Dirichlet plus reciprocity): for `m` with
`m % 8 ∈ {1, 2, 3, 5, 6}` there are `k > 0` and `b` with `m ∣ k + 1`,
`k ∣ b ^ 2 + m`, and no prime factor of `k` is `3 mod 4`. -/
private theorem ankeny_exists_aux_modulus {m : ℕ} (hm : 0 < m)
    (hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ k : ℕ, 0 < k ∧ ∃ b : ℤ, m ∣ k + 1 ∧ (k : ℤ) ∣ b ^ 2 + (m : ℤ)
      ∧ ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3 := by
  have hcase : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcase with h4 | h4 | h8
  · -- Case `m % 4 = 1`: `a = 2 * m - 1`, `k = q`.
    have hm1 : 1 ≤ m := by omega
    have hodd : Odd (2 * m - 1) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime (2 * m - 1) m := by
      have haZ : (((2 * m - 1 : ℕ)) : ℤ) = 2 * (m : ℤ) - 1 := by omega
      have hbez : IsCoprime (((2 * m - 1 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-1, 2, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : (2 * m - 1) % 4 = 1 := by omega
    have ha_lt : 2 * m - 1 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = (2 * m - 1) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      refine ⟨4 * (q / (4 * m)) + 2, ?_⟩
      calc q + 1 = (4 * m * (q / (4 * m)) + (2 * m - 1)) + 1 := by omega
        _ = 4 * m * (q / (4 * m)) + 2 * m := by
          rw [add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
        _ = m * (4 * (q / (4 * m)) + 2) := by ring
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hsq, hne⟩ := isSquare_neg_of_one_mod_four_case hq4 h4 hdivm
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    refine ⟨q, hqprime.pos, b₀, hdivm, hb0, ?_⟩
    intro p hpprime hpk
    have h2 := hpprime.two_le
    rcases (Nat.dvd_prime hqprime).mp hpk with h | h
    · omega
    · rw [h]
      omega
  · -- Case `m % 4 = 2`: `a = m - 1`, `k = q`.
    have hm2 : 2 ≤ m := by omega
    have hodd : Odd (m - 1) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime (m - 1) m := by
      have haZ : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by omega
      have hbez : IsCoprime (((m - 1 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-1, 1, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : (m - 1) % 4 = 1 := by omega
    have ha_lt : m - 1 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = (m - 1) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      refine ⟨4 * (q / (4 * m)) + 1, ?_⟩
      calc q + 1 = (4 * m * (q / (4 * m)) + (m - 1)) + 1 := by omega
        _ = 4 * m * (q / (4 * m)) + m := by
          rw [add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ m)]
        _ = m * (4 * (q / (4 * m)) + 1) := by ring
    have hq8 : q % 8 = (m - 1) % 8 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have e8 : 8 * ((m / 2) * (q / (4 * m))) = 4 * (m * (q / (4 * m))) := by
        have hm2eq : m = 2 * (m / 2) := by omega
        calc 8 * ((m / 2) * (q / (4 * m)))
            = 4 * ((2 * (m / 2)) * (q / (4 * m))) := by ring
          _ = 4 * (m * (q / (4 * m))) := by rw [← hm2eq]
      have hq : q = (m - 1) + 8 * ((m / 2) * (q / (4 * m))) := by
        linear_combination -hdiv - e8
      rw [hq, Nat.add_mul_mod_self_left]
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hq4', hsq, hne⟩ := isSquare_neg_of_two_mod_four_case h4 hdivm hq8
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    refine ⟨q, hqprime.pos, b₀, hdivm, hb0, ?_⟩
    intro p hpprime hpk
    have h2 := hpprime.two_le
    rcases (Nat.dvd_prime hqprime).mp hpk with h | h
    · omega
    · rw [h]
      omega
  · -- Case `m % 8 = 3`: `a = (m - 1) / 2`, `k = 2 * q`.
    have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
    have hodd : Odd ((m - 1) / 2) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime ((m - 1) / 2) m := by
      have haZ : 2 * ((((m - 1) / 2 : ℕ)) : ℤ) = (m : ℤ) - 1 := by omega
      have hbez : IsCoprime ((((m - 1) / 2 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-2, 1, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa only [Int.natAbs_natCast] using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : ((m - 1) / 2) % 4 = 1 := by omega
    have ha_lt : (m - 1) / 2 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = ((m - 1) / 2) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ 2 * q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have e : 2 * ((m - 1) / 2) + 1 = m := by omega
      refine ⟨8 * (q / (4 * m)) + 1, ?_⟩
      calc 2 * q + 1 = 2 * (4 * m * (q / (4 * m)) + (m - 1) / 2) + 1 := by
            omega
        _ = 8 * m * (q / (4 * m)) + (2 * ((m - 1) / 2) + 1) := by ring
        _ = 8 * m * (q / (4 * m)) + m := by rw [e]
        _ = m * (8 * (q / (4 * m)) + 1) := by ring
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hsq, hne⟩ := isSquare_neg_of_three_mod_eight_case hq4 h8 hdivm
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
    obtain ⟨tq, htq⟩ := hqodd
    have hqoddZ : Odd (((q : ℕ)) : ℤ) := ⟨(tq : ℤ), by exact_mod_cast htq⟩
    obtain ⟨tm, htm⟩ := hmodd
    have hmoddZ : Odd (((m : ℕ)) : ℤ) := ⟨(tm : ℤ), by exact_mod_cast htm⟩
    have hqpos : 0 < q := hqprime.pos
    have hcop2q : IsCoprime (((2 : ℕ)) : ℤ) (((q : ℕ)) : ℤ) := ⟨-tq, 1, by omega⟩
    have hdivs : ∀ p : ℕ, p.Prime → p ∣ 2 * q → p % 4 ≠ 3 := by
      intro p hpprime hpk
      have h2 := hpprime.two_le
      rcases (Nat.Prime.dvd_mul hpprime).mp hpk with h | h
      · rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2'
        · omega
        · rw [h2']
          decide
      · rcases (Nat.dvd_prime hqprime).mp h with h1 | h2'
        · omega
        · rw [h2']
          omega
    by_cases hbodd : Odd b₀
    · have h2dvd : (2 : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
        have hsq_odd : Odd (b₀ ^ 2) := by
          rw [pow_two]
          exact hbodd.mul hbodd
        have heven2 : Even (b₀ ^ 2 + (m : ℤ)) := hsq_odd.add_odd hmoddZ
        obtain ⟨r, hr⟩ := heven2
        exact ⟨r, by omega⟩
      have h2q : (((2 * q : ℕ)) : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
        have h := hcop2q.mul_dvd h2dvd hb0
        have e : (((2 * q : ℕ)) : ℤ) = ((2 : ℕ) : ℤ) * (((q : ℕ)) : ℤ) := by simp
        rw [e]
        exact h
      exact ⟨2 * q, mul_pos (by norm_num) hqprime.pos, b₀, hdivm, h2q, hdivs⟩
    · have heven : Even b₀ := Int.not_odd_iff_even.mp hbodd
      have hbodd' : Odd (b₀ + ((q : ℕ) : ℤ)) := heven.add_odd hqoddZ
      have hqb : (q : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have e : (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ)
            = (b₀ ^ 2 + (m : ℤ)) + (q : ℤ) * (2 * b₀ + (q : ℤ)) := by ring
        rw [e]
        exact dvd_add hb0 (dvd_mul_right _ _)
      have h2dvd : (2 : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have hsq_odd : Odd ((b₀ + ((q : ℕ) : ℤ)) ^ 2) := by
          rw [pow_two]
          exact hbodd'.mul hbodd'
        have heven2 : Even ((b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ)) :=
          hsq_odd.add_odd hmoddZ
        obtain ⟨r, hr⟩ := heven2
        exact ⟨r, by omega⟩
      have h2q : (((2 * q : ℕ)) : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have h := hcop2q.mul_dvd h2dvd hqb
        have e : (((2 * q : ℕ)) : ℤ) = ((2 : ℕ) : ℤ) * (((q : ℕ)) : ℤ) := by simp
        rw [e]
        exact h
      exact ⟨2 * q, mul_pos (by norm_num) hqprime.pos, b₀ + ((q : ℕ) : ℤ), hdivm, h2q, hdivs⟩

/-- Squarefree case: every squarefree `m` with `m % 8 ≠ 7` is a sum of three
natural squares. -/
private theorem exists_three_sq_of_squarefree_of_mod_eight_ne_seven {m : ℕ}
    (hm : Squarefree m) (h7 : m % 8 ≠ 7) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have h4 : ¬ 4 ∣ m := by
    intro hdvd
    have h22 : 2 * 2 ∣ m := by
      have h44 : (4 : ℕ) = 2 * 2 := rfl
      rwa [h44] at hdvd
    exact (Nat.squarefree_iff_prime_squarefree.mp hm) 2 Nat.prime_two h22
  have hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 := by
    have h8 : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have h0 : m % 8 ≠ 0 := by
      intro h0
      apply h4
      have hdvd8 : 8 ∣ m := Nat.dvd_of_mod_eq_zero h0
      omega
    have h44 : m % 8 ≠ 4 := by
      intro h44
      apply h4
      have hdiv := Nat.div_add_mod m 8
      omega
    omega
  obtain ⟨k, hk, b, hmk, hb, hk4⟩ := ankeny_exists_aux_modulus hmpos hmod
  exact ankeny_exists_three_sq_of_aux hm hk hmk hb hk4

/-- An odd natural is `1`, `3`, `5`, or `7` mod `8`. -/
private theorem odd_mod_eight {c : ℕ} (h : Odd c) :
    c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by
  obtain ⟨t, ht⟩ := h
  omega

end Nat

/-
Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

namespace OMA.FiniteObstruction
open OMA.RationalDistance

private theorem odd_first {k : ℕ} (hs : Squarefree (2*k)) (hk : k % 4 = 3) :
    ∃ x y z : ℕ, x^2 + y^2 + z^2 = 2*k ∧ Odd x ∧ Even (x+y+z) := by
  obtain ⟨x, y, z, he⟩ :=
    Nat.exists_three_sq_of_squarefree_of_mod_eight_ne_seven hs (by omega)
  have par (a : ℕ) : a^2 % 2 = a % 2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h]
  have px := par x
  have py := par y
  have pz := par z
  by_cases hx : Odd x
  · exact ⟨x, y, z, he, hx, Nat.even_iff.mpr (by omega)⟩
  by_cases hy : Odd y
  · exact ⟨y, z, x, by omega, hy, Nat.even_iff.mpr (by omega)⟩
  have hx' := Nat.not_odd_iff_even.mp hx
  have hy' := Nat.not_odd_iff_even.mp hy
  have h4 (a : ℕ) (h : Even a) : 4 ∣ a^2 := by
    obtain ⟨b,rfl⟩ := h
    exact ⟨b^2, by ring⟩
  have hz : Odd z := by
    by_contra ho
    have := h4 x hx'
    have := h4 y hy'
    have := h4 z (Nat.not_odd_iff_even.mp ho)
    omega
  exact ⟨z, x, y, by omega, hz, Nat.even_iff.mpr (by omega)⟩

/-- Cyclically permuting a step yields a three-step walk along the diagonal.
Two sign variants give a six-step return with diagonal displacement -2x. -/
private theorem odd_walk {k : ℕ} (hs : Squarefree (2*k)) (hk : k % 4 = 3) :
    ∃ l : List Point, (∀ v ∈ l, v ∈ Shell (Real.sqrt ((2*k : ℕ) : ℝ))) ∧
      l.sum = 0 ∧ Odd l.length := by
  obtain ⟨x, y, z, he, hx, t, ht⟩ := odd_first hs hk
  let d := Real.sqrt ((2*k : ℕ) : ℝ)
  let u : Point := (x,y,z)
  let v : Point := (-(x : ℚ),y,z)
  let tri (w : Point) := [w,cycle w,cycle (cycle w)]
  let A := tri u
  let B := tri v ++ tri (-u)
  have hu : u ∈ Shell d := by
    change (lengthSq u : ℝ) = d^2
    rw [Real.sq_sqrt (by positivity)]
    simp only [u,lengthSq]
    exact_mod_cast he
  have hv : v ∈ Shell d := by simpa [Shell,lengthSq,v,u] using hu
  have htri (w : Point) (hw : w ∈ Shell d) : ∀ p ∈ tri w, p ∈ Shell d := by
    intro p hp
    simp only [tri, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hw
    · exact shell_cycle _ hw
    · exact shell_cycle _ (shell_cycle _ hw)
  have hB : ∀ p ∈ B, p ∈ Shell d := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact htri v hv _ h
    · exact htri (-u) (shell_neg _ hu) _ h
  refine ⟨(List.replicate x A).flatten ++ (List.replicate t B).flatten, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨l, hl, h⟩ := List.mem_flatten.mp hp
      obtain rfl := (List.mem_replicate.mp hl).2
      exact htri u hu p h
    · obtain ⟨l, hl, h⟩ := List.mem_flatten.mp hp
      obtain rfl := (List.mem_replicate.mp hl).2
      exact hB p h
  · rw [List.sum_append, List.sum_flatten, List.sum_flatten, List.map_replicate,
        List.map_replicate, List.sum_replicate, List.sum_replicate]
    have ht' : (x : ℚ) + y + z = t + (t : ℚ) := by exact_mod_cast ht
    ext <;> simp [A,B,tri,u,v,cycle,nsmul_eq_mul] <;> linear_combination (x : ℚ) * ht'
  · rw [List.length_append, List.length_flatten, List.length_flatten, List.map_replicate,
        List.map_replicate, List.sum_replicate, List.sum_replicate]
    change Odd (x • (3 : ℕ) + t • (6 : ℕ))
    simp only [smul_eq_mul, Nat.odd_iff] at hx ⊢
    omega

end OMA.FiniteObstruction

namespace OMA.FiniteObstruction

open private sqdist edgesOK extendsColoring Row from OMAReductions.R_arxiv_2303_09513_R1_H2_R1

abbrev V := Fin 3 → ℚ

/-- Encode just the edges to earlier vertices, in reverse order of insertion. -/
private def links (n : ℕ) (p : V) (past : List V) : List ℕ :=
  (List.range past.length).filter fun j => match past[j]? with
    | none => false
    | some q => decide (sqdist p q = n)

private def encode (n : ℕ) (past : List V) : List V → List Row
  | [] => []
  | p :: ps => (p, links n p past) :: encode n (p :: past) ps

private theorem valid (n : ℕ) (past ps : List V) :
    edgesOK n past (encode n past ps) = true := by
  induction ps generalizing past with
  | nil => rfl
  | cons p ps ih =>
    rw [encode, edgesOK, Bool.and_eq_true]
    exact ⟨List.all_eq_true.mpr fun _ h => (List.mem_filter.mp h).2, ih _⟩

private def ProperOn (n : ℕ) (f : V → Fin 3) (ps : List V) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ ps, sqdist p q = n → f p ≠ f q

private theorem decode {n : ℕ} (hn : 0 < n) (past ps : List V)
    (fresh : (past ++ ps).Nodup) (f : V → Fin 3) (good : ProperOn n f past)
    (ok : extendsColoring (past.map f) ((encode n past ps).map Prod.snd) = true) :
    ∃ g, ProperOn n g (past ++ ps) := by
  induction ps generalizing past f with
  | nil => exact ⟨f, by simpa using good⟩
  | cons p ps ih =>
    rw [encode, List.map_cons, extendsColoring, List.any_eq_true] at ok
    obtain ⟨a, _, ha⟩ := ok
    rw [Bool.and_eq_true] at ha
    obtain ⟨legal, next⟩ := ha
    have hnop : p ∉ past := by
      intro hp
      exact (List.nodup_append.mp fresh).2.2 p hp p (by simp) rfl
    let g := Function.update f p a
    have gp : g p = a := Function.update_self ..
    have ge (q : V) (hq : q ∈ past) : g q = f q :=
      Function.update_of_ne (show q ≠ p from fun e => hnop (e ▸ hq)) ..
    have bound (q : V) (hq : q ∈ past) (he : sqdist p q = n) : g p ≠ g q := by
      obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem hq
      have hget : past[i]? = some q := List.getElem?_eq_some_iff.mpr ⟨hi, hiq⟩
      have hi' : i ∈ links n p past := List.mem_filter.mpr
        ⟨List.mem_range.mpr hi, by simp [hget, he]⟩
      have h := List.all_eq_true.mp legal i hi'
      rw [gp, ge q hq]
      simpa [List.getElem?_map, hget, ne_comm] using h
    have good' : ProperOn n g (p :: past) := by
      intro x hx y hy hxy
      simp only [List.mem_cons] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · simp [sqdist] at hxy
        exact absurd hxy (ne_of_lt (by positivity))
      · exact bound _ hy hxy
      · exact (bound _ hx (by rw [← hxy]; unfold sqdist; ring)).symm
      · rw [ge _ hx, ge _ hy]
        exact good _ hx _ hy hxy
    have fresh' : ((p :: past) ++ ps).Nodup := by
      rw [List.cons_append, List.nodup_cons]
      have h := List.nodup_append.mp fresh
      exact ⟨by simp [hnop, (List.nodup_cons.mp h.2.1).1],
        List.nodup_append.mpr ⟨h.1, (List.nodup_cons.mp h.2.1).2,
          fun x hx y hy => h.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩⟩
    have he : (p :: past).map g = a :: past.map f := by
      rw [List.map_cons, gp, List.map_congr_left ge]
    rw [← he] at next
    obtain ⟨h, hh⟩ := ih (p :: past) fresh' g good' next
    have sub (x : V) (hx : x ∈ past ++ p :: ps) : x ∈ (p :: past) ++ ps := by
      simp only [List.mem_append, List.mem_cons] at *
      tauto
    exact ⟨h, fun x hx y hy => hh x (sub x hx) y (sub y hy)⟩

/-- The monochromatic edge sets cover the compact space of all assignments. -/
private theorem certificate {n : ℕ} (hn : 0 < n)
    (bad : ∀ f : V → Fin 3, ∃ p q : V, sqdist p q = n ∧ f p = f q) :
    ∃ rows : List Row, edgesOK n [] rows = true ∧
      extendsColoring [] (rows.map Prod.snd) = false := by
  classical
  let U (e : V × V) : Set (V → Fin 3) := {f | sqdist e.1 e.2 = n ∧ f e.1 = f e.2}
  have op (e : V × V) : IsOpen (U e) := by
    have cont : Continuous (fun f : V → Fin 3 => (f e.1, f e.2)) := by fun_prop
    exact (isOpen_discrete {z : Fin 3 × Fin 3 | sqdist e.1 e.2 = n ∧ z.1 = z.2}).preimage cont
  have cover : Set.univ ⊆ ⋃ e, U e := by
    intro f _
    obtain ⟨p, q, h⟩ := bad f
    exact Set.mem_iUnion.mpr ⟨(p,q), h⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U op cover
  let s := t.image Prod.fst ∪ t.image Prod.snd
  refine ⟨encode n [] s.toList, valid .., ?_⟩
  by_contra! h
  have yes : extendsColoring [] ((encode n [] s.toList).map Prod.snd) = true := by simpa using h
  obtain ⟨g, hg⟩ := decode hn [] s.toList (by simpa using s.nodup_toList) (fun _ => 0) (by simp [ProperOn]) yes
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ g))
  obtain ⟨het, hbad⟩ := Set.mem_iUnion.mp he
  exact hg e.1 (by simp only [List.nil_append, Finset.mem_toList]
                   exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ het))
    e.2 (by simp only [List.nil_append, Finset.mem_toList]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ het)) hbad.1 hbad.2

end OMA.FiniteObstruction
open OMA.FiniteObstruction
open OMA.RationalDistance
open private sqdist from OMAReductions.R_arxiv_2303_09513_R1_H2_R1

theorem OMA.solution : OMA.R_arxiv_2303_09513_R1_H2_R1.H2 := by
  intro k hk _ hs hmod _
  apply certificate (show 0 < 2*k by omega)
  intro f
  by_contra! proper
  let d := Real.sqrt ((2*k : ℕ) : ℝ)
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  let c (p : Point) : ZMod 3 := (f (vectorOf p)).val
  have hc (x : Point) (v : Point) (hv : v ∈ Shell d) : c (x+v) ≠ c x := by
    intro he
    have hn : lengthSq v = ((2*k : ℕ) : ℚ) := by
      change (lengthSq v : ℝ) = d^2 at hv
      rw [Real.sq_sqrt (by positivity)] at hv
      exact_mod_cast hv
    have heq : sqdist (vectorOf (x+v)) (vectorOf x) = ((2*k : ℕ) : ℚ) := by
      rw [← hn]
      simp [sqdist, vectorOf, lengthSq]
    apply proper _ _ heq
    apply Fin.ext
    have hvv := congrArg ZMod.val he
    simpa [c, ZMod.val_natCast, Nat.mod_eq_of_lt (f (vectorOf x)).isLt,
      Nat.mod_eq_of_lt (f (vectorOf (x + v))).isLt] using hvv
  obtain ⟨l, hl, hz, ho⟩ := odd_walk hs hmod
  exact (Nat.not_even_iff_odd.mpr ho) (closed_shell_walk_even d hd c hc l hl hz)
