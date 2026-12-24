import OMAStatements.S_mo_136570
import Mathlib
-- Credit: @pankajarm

namespace OMA.X167C

open OMA.S_mo_136570

theorem term_eq (t : ℝ) (ht : 0 < t) (k : ℕ) :
    -(1 / t) * ((2 * t) ^ 2) ^ (k + 1) / ((k : ℝ) + 1) +
      2 * (2 * (1 / (2 * (k : ℝ) + 1)) * (2 * t) ^ (2 * k + 1)) -
      2 * (2 * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1)) =
    t ^ (2 * k + 1) * (((2 : ℝ) ^ (2 * k + 2) / ((k : ℝ) + 1) - 4) / (2 * (k : ℝ) + 1)) := by
  rw [mul_pow, mul_pow, ← pow_mul, mul_pow]
  field_simp
  ring

theorem term_nonneg (t : ℝ) (ht : 0 < t) (k : ℕ) :
    0 ≤ t ^ (2 * k + 1) * (((2 : ℝ) ^ (2 * k + 2) / ((k : ℝ) + 1) - 4) / (2 * (k : ℝ) + 1)) := by
  apply mul_nonneg (by positivity)
  apply div_nonneg _ (by positivity)
  rw [sub_nonneg, le_div_iff₀ (by positivity)]
  have h1 : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℝ) ^ k ≤ 2 ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (2 : ℝ) ^ (2 * k + 2) = 4 * 2 ^ (2 * k) := by ring
  rw [h3]
  linarith

theorem L_pos (x : ℝ) (hx : 3 ≤ x) :
    0 < x * Real.log (1 - (2 * (1 / x)) ^ 2) +
      2 * (Real.log (1 + 2 * (1 / x)) - Real.log (1 - 2 * (1 / x))) -
      2 * (Real.log (1 + 1 / x) - Real.log (1 - 1 / x)) := by
  set t := 1 / x with ht
  have tpos : 0 < t := by positivity
  have tle : t ≤ 1 / 3 := by rw [ht]; exact one_div_le_one_div_of_le (by norm_num) hx
  have xt : x = 1 / t := by rw [ht]; field_simp
  have a1 : |(2 * t) ^ 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have a2 : |2 * t| < 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have a3 : |t| < 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one a1).mul_left (-(1 / t))
  have h2 := (Real.hasSum_log_sub_log_of_abs_lt_one a2).mul_left 2
  have h3 := (Real.hasSum_log_sub_log_of_abs_lt_one a3).mul_left 2
  have hs := (h1.add h2).sub h3
  have hs' : HasSum (fun k : ℕ => t ^ (2 * k + 1) *
      (((2 : ℝ) ^ (2 * k + 2) / ((k : ℝ) + 1) - 4) / (2 * (k : ℝ) + 1)))
      (-(1 / t) * -Real.log (1 - (2 * t) ^ 2) +
        2 * (Real.log (1 + 2 * t) - Real.log (1 - 2 * t)) -
        2 * (Real.log (1 + t) - Real.log (1 - t))) := by
    have hf : (fun k : ℕ => t ^ (2 * k + 1) *
        (((2 : ℝ) ^ (2 * k + 2) / ((k : ℝ) + 1) - 4) / (2 * (k : ℝ) + 1))) =
        (fun b : ℕ => -(1 / t) * (((2 * t) ^ 2) ^ (b + 1) / (↑b + 1)) +
          2 * (2 * (1 / (2 * (b : ℝ) + 1)) * (2 * t) ^ (2 * b + 1)) -
          2 * (2 * (1 / (2 * (b : ℝ) + 1)) * t ^ (2 * b + 1))) := by
      funext k
      rw [← term_eq t tpos k]
      ring
    rw [hf]
    exact hs
  have hle := le_hasSum hs' 1 (fun j _ => term_nonneg t tpos j)
  have hpos : 0 < t ^ (2 * 1 + 1) *
      (((2 : ℝ) ^ (2 * 1 + 2) / (((1 : ℕ) : ℝ) + 1) - 4) / (2 * ((1 : ℕ) : ℝ) + 1)) := by
    norm_num
    positivity
  rw [xt]
  linarith

end OMA.X167C
namespace OMA.X167C

open OMA.S_mo_136570

theorem K_real (p : ℕ) :
    ((2 * p + 3 : ℝ)) ^ (2 * p + 3) * (((2 * p + 3 : ℝ) + 1) ^ 2 * (2 * p + 3 : ℝ) ^ (2 * p + 3)) <
      ((2 * p + 3 : ℝ) + 2) ^ (2 * p + 5) *
        (((2 * p + 3 : ℝ) - 1) ^ 2 * ((2 * p + 3 : ℝ) - 2) ^ (2 * p + 1)) := by
  set x : ℝ := 2 * p + 3 with hxdef
  have hx : 3 ≤ x := by rw [hxdef]; have : (0 : ℝ) ≤ p := Nat.cast_nonneg p; linarith
  have x0 : 0 < x := by linarith
  have xm2 : 0 < x - 2 := by linarith
  have xm1 : 0 < x - 1 := by linarith
  have hL := L_pos x hx
  have hA : Real.log (1 - (2 * (1 / x)) ^ 2) =
      Real.log (x + 2) + Real.log (x - 2) - 2 * Real.log x := by
    rw [show 1 - (2 * (1 / x)) ^ 2 = (x + 2) * (x - 2) / x ^ 2 by field_simp; ring,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    push_cast
    ring
  have hB : Real.log (1 + 2 * (1 / x)) = Real.log (x + 2) - Real.log x := by
    rw [show 1 + 2 * (1 / x) = (x + 2) / x by field_simp,
      Real.log_div (by positivity) (by positivity)]
  have hC : Real.log (1 - 2 * (1 / x)) = Real.log (x - 2) - Real.log x := by
    rw [show 1 - 2 * (1 / x) = (x - 2) / x by field_simp,
      Real.log_div (by positivity) (by positivity)]
  have hD : Real.log (1 + 1 / x) = Real.log (x + 1) - Real.log x := by
    rw [show 1 + 1 / x = (x + 1) / x by field_simp,
      Real.log_div (by positivity) (by positivity)]
  have hE : Real.log (1 - 1 / x) = Real.log (x - 1) - Real.log x := by
    rw [show 1 - 1 / x = (x - 1) / x by field_simp,
      Real.log_div (by positivity) (by positivity)]
  rw [hA, hB, hC, hD, hE] at hL
  rw [← Real.log_lt_log_iff (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  have e : x * (Real.log (x + 2) + Real.log (x - 2) - 2 * Real.log x) +
      2 * (Real.log (x + 2) - Real.log x - (Real.log (x - 2) - Real.log x)) -
      2 * (Real.log (x + 1) - Real.log x - (Real.log (x - 1) - Real.log x)) =
      ((2 * p + 5 : ℕ) : ℝ) * Real.log (x + 2) +
        ((2 : ℕ) : ℝ) * Real.log (x - 1) + ((2 * p + 1 : ℕ) : ℝ) * Real.log (x - 2) -
        (((2 * p + 3 : ℕ) : ℝ) * Real.log x +
          (((2 : ℕ) : ℝ) * Real.log (x + 1) + ((2 * p + 3 : ℕ) : ℝ) * Real.log x)) := by
    rw [hxdef]
    push_cast
    ring
  linarith

end OMA.X167C
namespace OMA.X167C

open OMA.S_mo_136570

theorem fact_pos (p : ℕ) : 0 < fact p := by
  induction p with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem f_pos (p : ℕ) : 0 < tubeSingleFactor p := by
  unfold tubeSingleFactor
  have := fact_pos p
  positivity

theorem eR (p : ℕ) : tubeSingleFactor (p + 1) / tubeSingleFactor p =
    ((2 * p + 3 : ℚ)) ^ (2 * p + 3) / (((p : ℚ) + 1) ^ 2 * (2 * p + 1 : ℚ) ^ (2 * p + 1)) := by
  unfold tubeSingleFactor
  have hf : (0 : ℚ) < fact p := by exact_mod_cast fact_pos p
  rw [show fact (p + 1) = (p + 1) * fact p from rfl]
  push_cast
  rw [show 2 * (p + 1) + 1 = 2 * p + 3 by ring, show (2 * ((p : ℚ) + 1) + 1) = 2 * p + 3 by ring]
  field_simp

theorem R_lt (p : ℕ) : tubeSingleFactor (p + 1) / tubeSingleFactor p <
    tubeSingleFactor (p + 1 + 1) / tubeSingleFactor (p + 1) := by
  rw [eR, eR, div_lt_div_iff₀ (by positivity) (by positivity)]
  have K := K_real p
  have Kn : (2 * p + 3) ^ (2 * p + 3) * ((2 * p + 4) ^ 2 * (2 * p + 3) ^ (2 * p + 3)) <
      (2 * p + 5) ^ (2 * p + 5) * ((2 * p + 2) ^ 2 * (2 * p + 1) ^ (2 * p + 1)) := by
    have e1 : ((2 * p + 3 : ℝ) + 1) = ((2 * p + 4 : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * p + 3 : ℝ) + 2) = ((2 * p + 5 : ℕ) : ℝ) := by push_cast; ring
    have e3 : ((2 * p + 3 : ℝ) - 1) = ((2 * p + 2 : ℕ) : ℝ) := by push_cast; ring
    have e4 : ((2 * p + 3 : ℝ) - 2) = ((2 * p + 1 : ℕ) : ℝ) := by push_cast; ring
    have e5 : ((2 * p + 3 : ℝ)) = ((2 * p + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [e1, e2, e3, e4, e5] at K
    exact_mod_cast K
  have Kq : ((2 * p + 3 : ℚ)) ^ (2 * p + 3) * ((2 * p + 4) ^ 2 * (2 * p + 3) ^ (2 * p + 3)) <
      (2 * p + 5) ^ (2 * p + 5) * ((2 * p + 2) ^ 2 * (2 * p + 1) ^ (2 * p + 1)) := by
    exact_mod_cast Kn
  push_cast
  rw [show 2 * (p + 1) + 3 = 2 * p + 5 by ring, show 2 * (p + 1) + 1 = 2 * p + 3 by ring,
    show (2 * ((p : ℚ) + 1) + 3) = 2 * p + 5 by ring, show (2 * ((p : ℚ) + 1) + 1) = 2 * p + 3 by ring]
  nlinarith [Kq]

theorem R_strictMono : StrictMono (fun p => tubeSingleFactor (p + 1) / tubeSingleFactor p) :=
  strictMono_nat_of_lt_succ fun p => R_lt p

theorem exch (p q : ℕ) (h : p + 1 < q) :
    tubeMinAreaSqNorm (p + 1) (q - 1) < tubeMinAreaSqNorm p q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hlt := R_strictMono (show p < r by omega)
  simp only at hlt
  rw [div_lt_div_iff₀ (f_pos _) (f_pos _)] at hlt
  unfold tubeMinAreaSqNorm
  linarith

theorem symm' (p q : ℕ) : tubeMinAreaSqNorm p q = tubeMinAreaSqNorm q p := by
  unfold tubeMinAreaSqNorm
  ring

theorem chain_lt (n a d : ℕ) (h : 2 * (a + d + 1) ≤ n) :
    tubeMinAreaSqNorm (a + d + 1) (n - (a + d + 1)) < tubeMinAreaSqNorm a (n - a) := by
  induction d with
  | zero =>
    have := exch a (n - a) (by omega)
    rwa [show n - a - 1 = n - (a + 1) by omega] at this
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := exch (a + d + 1) (n - (a + d + 1)) (by omega)
    rw [show n - (a + d + 1) - 1 = n - (a + d + 1 + 1) by omega] at h2
    exact h2.trans h1

theorem bal_lt (n p : ℕ) (hp : p ≤ n) (h1 : p ≠ n / 2) (h2 : p ≠ n - n / 2) :
    tubeMinAreaSqNorm (n / 2) (n - n / 2) < tubeMinAreaSqNorm p (n - p) := by
  rcases Nat.lt_or_gt_of_ne h1 with hlt | hgt
  · have := chain_lt n p (n / 2 - p - 1) (by omega)
    rwa [show p + (n / 2 - p - 1) + 1 = n / 2 by omega] at this
  · have hp' : n - p < n / 2 := by omega
    have := chain_lt n (n - p) (n / 2 - (n - p) - 1) (by omega)
    rw [show n - p + (n / 2 - (n - p) - 1) + 1 = n / 2 by omega,
      show n - (n - p) = p by omega] at this
    rw [symm' p]
    exact this

theorem bal_le (n p : ℕ) (hp : p ≤ n) :
    tubeMinAreaSqNorm (n / 2) (n - n / 2) ≤ tubeMinAreaSqNorm p (n - p) := by
  by_cases h1 : p = n / 2
  · rw [h1]
  by_cases h2 : p = n - n / 2
  · rw [h2, show n - (n - n / 2) = n / 2 by omega, symm']
  exact (bal_lt n p hp h1 h2).le

theorem endp (n p : ℕ) (hn : 2 ≤ n) (h1 : 1 ≤ p) (h2 : p < n) :
    tubeMinAreaSqNorm p (n - p) < tubeMinAreaSqNorm 0 n := by
  rcases le_or_gt (2 * p) n with hle | hgt
  · have := chain_lt n 0 (p - 1) (by omega)
    rwa [show 0 + (p - 1) + 1 = p by omega, Nat.sub_zero] at this
  · have := chain_lt n 0 (n - p - 1) (by omega)
    rw [show 0 + (n - p - 1) + 1 = n - p by omega, Nat.sub_zero,
      show n - (n - p) = p by omega] at this
    rw [symm' p]
    exact this

theorem part4 : ((∀ p q : ℕ, tubeMinAreaSqNorm p q = tubeMinAreaSqNorm q p) ∧
      (∀ p q : ℕ, p + 1 < q →
        tubeMinAreaSqNorm (p + 1) (q - 1) < tubeMinAreaSqNorm p q) ∧
      (∀ n p : ℕ, p ≤ n →
        tubeMinAreaSqNorm (n / 2) (n - n / 2) ≤ tubeMinAreaSqNorm p (n - p)) ∧
      (∀ n p : ℕ, p ≤ n → p ≠ n / 2 → p ≠ n - n / 2 →
        tubeMinAreaSqNorm (n / 2) (n - n / 2) < tubeMinAreaSqNorm p (n - p)) ∧
      (∀ n p : ℕ, 2 ≤ n → 1 ≤ p → p < n →
        tubeMinAreaSqNorm p (n - p) < tubeMinAreaSqNorm 0 n) ∧
      (tubeMinAreaSqNorm 1 1 = 729 ∧ tubeMinAreaSqNorm 0 2 = 3125 / 4 ∧
        tubeMinAreaSqNorm 1 1 < tubeMinAreaSqNorm 0 2)) := by
  refine ⟨symm', exch, bal_le, bal_lt, endp, ?_, ?_, ?_⟩
  · norm_num [tubeMinAreaSqNorm, tubeSingleFactor, fact]
  · norm_num [tubeMinAreaSqNorm, tubeSingleFactor, fact]
  · norm_num [tubeMinAreaSqNorm, tubeSingleFactor, fact]

theorem part3 : (∀ p : ℕ,
      0 < tubeSingleFactor p ∧
      tubeSingleFactor (p + 1) / tubeSingleFactor p <
        tubeSingleFactor (p + 2) / tubeSingleFactor (p + 1)) :=
  fun p => ⟨f_pos p, R_lt p⟩

end OMA.X167C
namespace OMA.X167C

open OMA.S_mo_136570

theorem amgm (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (na nb : ℕ) (hna : (na : ℝ) = a)
    (hnb : (nb : ℝ) = b) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (hne : c ≠ a / (a + b)) :
    c ^ na * (1 - c) ^ nb < (a / (a + b)) ^ na * (1 - a / (a + b)) ^ nb := by
  set c0 := a / (a + b) with hc0def
  have c0p : 0 < c0 := by positivity
  have c0l : c0 < 1 := by rw [hc0def, div_lt_one (by linarith)]; linarith
  have h1 : Real.log (c / c0) < c / c0 - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) (fun h => hne (by
      field_simp at h
      linarith))
  have h2 : Real.log ((1 - c) / (1 - c0)) ≤ (1 - c) / (1 - c0) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have hsum : a * (c / c0 - 1) + b * ((1 - c) / (1 - c0) - 1) = 0 := by
    have : 1 - c0 = b / (a + b) := by rw [hc0def]; field_simp; ring
    rw [this, hc0def]
    field_simp
    ring
  rw [Real.log_div (by positivity) (by positivity)] at h1
  rw [Real.log_div (by linarith) (by linarith)] at h2
  have h1' := mul_lt_mul_of_pos_left h1 ha
  have h2' := mul_le_mul_of_nonneg_left h2 hb.le
  have hc' : 0 < 1 - c := by linarith
  have hc0' : 0 < 1 - c0 := by linarith
  rw [← Real.log_lt_log_iff (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, hna, hnb]
  nlinarith

theorem c0_cast (p q : ℕ) : ((minTubeCosSq p q : ℚ) : ℝ) =
    (2 * (p : ℝ) + 1) / ((2 * (p : ℝ) + 1) + (2 * (q : ℝ) + 1)) := by
  unfold minTubeCosSq
  push_cast
  congr 1
  ring

theorem part1 : (∀ p q : ℕ,
      0 < minTubeCosSq p q ∧ minTubeCosSq p q < 1 ∧
      (∀ c : ℚ, tubeMeanCurvNum p q c = 0 ↔ c = minTubeCosSq p q) ∧
      (1 - minTubeCosSq 0 q) / minTubeCosSq 0 q = 2 * (q : ℚ) + 1 ∧
      (∀ c : ℚ, 0 < c → c < 1 → c ≠ minTubeCosSq p q →
        tubeAreaSqFactor p q c < tubeAreaSqFactor p q (minTubeCosSq p q))) := by
  intro p q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold minTubeCosSq
    positivity
  · unfold minTubeCosSq
    rw [div_lt_one (by positivity)]
    push_cast
    have : (0 : ℚ) ≤ q := Nat.cast_nonneg q
    linarith
  · intro c
    unfold tubeMeanCurvNum minTubeCosSq
    push_cast
    rw [eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  · unfold minTubeCosSq
    push_cast
    field_simp
    ring
  · intro c hc0 hc1 hne
    rw [← Rat.cast_lt (K := ℝ)]
    unfold tubeAreaSqFactor
    push_cast
    rw [c0_cast]
    apply amgm (2 * (p : ℝ) + 1) (2 * (q : ℝ) + 1) (by positivity) (by positivity)
      (2 * p + 1) (2 * q + 1) (by push_cast; ring) (by push_cast; ring)
    · exact_mod_cast hc0
    · exact_mod_cast hc1
    · intro h
      apply hne
      have : ((c : ℚ) : ℝ) = ((minTubeCosSq p q : ℚ) : ℝ) := h.trans (c0_cast p q).symm
      exact_mod_cast this

theorem part2 : (∀ p q : ℕ,
      tubeShapeNormSq p q (minTubeCosSq p q) = 2 * ((p + q : ℕ) : ℚ) ∧
      cpRicciNormal (p + q) + tubeShapeNormSq p q (minTubeCosSq p q) =
        4 * ((p + q : ℕ) : ℚ) + 4 ∧
      minSphereLambda1 (p + q) -
        (cpRicciNormal (p + q) + tubeShapeNormSq p q (minTubeCosSq p q)) = -2) := by
  intro p q
  have key : tubeShapeNormSq p q (minTubeCosSq p q) = 2 * ((p + q : ℕ) : ℚ) := by
    have h1c : 1 - minTubeCosSq p q = (2 * (q : ℚ) + 1) / (2 * ((p : ℚ) + q) + 2) := by
      unfold minTubeCosSq
      push_cast
      field_simp
      ring
    unfold tubeShapeNormSq
    rw [h1c]
    unfold minTubeCosSq
    push_cast
    field_simp
    ring
  refine ⟨key, ?_, ?_⟩
  · rw [key]
    unfold cpRicciNormal
    push_cast
    ring
  · rw [key]
    unfold cpRicciNormal minSphereLambda1
    push_cast
    ring

end OMA.X167C

theorem OMA.solution : type_of% @OMA.S_mo_136570.main :=
  ⟨OMA.X167C.part1, OMA.X167C.part2, OMA.X167C.part3, OMA.X167C.part4⟩
