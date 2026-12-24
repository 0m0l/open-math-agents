import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of the gcd-shaped twisted fourth moment bound to the coprime case.

Reduces `OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1.H1`
to:
1. `H1`: the classical fourth moment bound (Ingham): the integral of
   `|ζ(1/2+it)|^4` over `[0, 3T]` is at most `C T^(1+η)`.
2. `H2`: the coprime twisted fourth moment bound (main-term size in the Hughes-Young
   asymptotic): for coprime `a, b` with `2 ≤ a b` and `a, b ≤ X^2`
   (`X = ⌊2 T^(1/100)⌋`), the integral of `|ζ(1/2+it)|^4 (a/b)^(it)` over `[0, 3T]`
   has norm at most `C T^(1+η) / sqrt(a b)`.

With `P = d₁ d₂`, `Q = d₃ d₄`, `g = gcd(P, Q)`, `a = Q/g`, `b = P/g`, the weight
`d₁^(-s) d₂^(-s) conj(d₃^(-s)) conj(d₄^(-s))` at `s = 1/2 + it` equals
`(P Q)^(-1/2) (a/b)^(it)`, and `(P Q)^(-1/2) / sqrt(a b) = g / (P Q)`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1

open Complex

private theorem ncpow {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    (n : ℂ) ^ z = Complex.exp ((Real.log n : ℂ) * z) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hn), natCast_log]

private theorem weight_eq (d₁ d₂ d₃ d₄ a b g : ℕ) (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0)
    (h₃ : d₃ ≠ 0) (h₄ : d₄ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0)
    (hP : d₁ * d₂ = g * b) (hQ : d₃ * d₄ = g * a) (t : ℝ) :
    (d₁ : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
        (d₂ : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
        (starRingEnd ℂ) ((d₃ : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))) *
        (starRingEnd ℂ) ((d₄ : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))) =
      (((Real.sqrt ((d₁ * d₂ * d₃ * d₄ : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        ((a : ℂ) ^ (Complex.I * (t : ℂ)) * (b : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
  have hpos : (0 : ℝ) < ((d₁ * d₂ * d₃ * d₄ : ℕ) : ℝ) := by
    have : d₁ * d₂ * d₃ * d₄ ≠ 0 := by positivity
    exact_mod_cast Nat.pos_of_ne_zero this
  have hsq : (Real.sqrt ((d₁ * d₂ * d₃ * d₄ : ℕ) : ℝ))⁻¹ =
      Real.exp (-(Real.log ((d₁ * d₂ * d₃ * d₄ : ℕ) : ℝ) * (1 / 2))) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, Real.exp_neg]
  have hL : Real.log ((d₁ * d₂ * d₃ * d₄ : ℕ) : ℝ) =
      Real.log d₁ + Real.log d₂ + Real.log d₃ + Real.log d₄ := by
    have e1 : (d₁ : ℝ) ≠ 0 := by exact_mod_cast h₁
    have e2 : (d₂ : ℝ) ≠ 0 := by exact_mod_cast h₂
    have e3 : (d₃ : ℝ) ≠ 0 := by exact_mod_cast h₃
    have e4 : (d₄ : ℝ) ≠ 0 := by exact_mod_cast h₄
    push_cast
    rw [Real.log_mul (by positivity) e4, Real.log_mul (by positivity) e3,
      Real.log_mul e1 e2]
  have hLP : Real.log d₁ + Real.log d₂ = Real.log g + Real.log b := by
    have e1 : (d₁ : ℝ) ≠ 0 := by exact_mod_cast h₁
    have e2 : (d₂ : ℝ) ≠ 0 := by exact_mod_cast h₂
    have eg : (g : ℝ) ≠ 0 := by exact_mod_cast hg
    have eb : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    rw [← Real.log_mul e1 e2, ← Real.log_mul eg eb]
    congr 1
    exact_mod_cast hP
  have hLQ : Real.log d₃ + Real.log d₄ = Real.log g + Real.log a := by
    have e3 : (d₃ : ℝ) ≠ 0 := by exact_mod_cast h₃
    have e4 : (d₄ : ℝ) ≠ 0 := by exact_mod_cast h₄
    have eg : (g : ℝ) ≠ 0 := by exact_mod_cast hg
    have ea : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    rw [← Real.log_mul e3 e4, ← Real.log_mul eg ea]
    congr 1
    exact_mod_cast hQ
  rw [ncpow h₁, ncpow h₂, ncpow h₃, ncpow h₄, ncpow ha, ncpow hb, hsq, hL,
    ← Complex.exp_conj, ← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  generalize Real.log (d₁ : ℝ) = l₁ at *
  generalize Real.log (d₂ : ℝ) = l₂ at *
  generalize Real.log (d₃ : ℝ) = l₃ at *
  generalize Real.log (d₄ : ℝ) = l₄ at *
  generalize Real.log (a : ℝ) = la at *
  generalize Real.log (b : ℝ) = lb at *
  generalize Real.log (g : ℝ) = lg at *
  have hLP' : (l₁ : ℂ) + (l₂ : ℂ) = (lg : ℂ) + (lb : ℂ) := by exact_mod_cast hLP
  have hLQ' : (l₃ : ℂ) + (l₄ : ℂ) = (lg : ℂ) + (la : ℂ) := by exact_mod_cast hLQ
  simp only [map_mul, map_neg, map_add, Complex.conj_ofReal, map_div₀, map_one,
    map_ofNat, Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination (-(Complex.I * (t : ℂ))) * hLP' + (Complex.I * (t : ℂ)) * hLQ'

/-- Classical fourth moment bound of zeta on the critical line. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∫ t in (0 : ℝ)..(3 * T), ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 ≤
      C * T ^ (1 + η)

/-- Coprime twisted fourth moment bound with a nontrivial twist `a / b`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ a b : ℕ,
    1 ≤ a → 1 ≤ b → a ≤ ⌊2 * T ^ (1 / 100 : ℝ)⌋₊ ^ 2 → b ≤ ⌊2 * T ^ (1 / 100 : ℝ)⌋₊ ^ 2 →
    Nat.Coprime a b → 2 ≤ a * b →
    ‖∫ t in (0 : ℝ)..(3 * T),
      ((‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) *
        ((a : ℂ) ^ (Complex.I * (t : ℂ)) * (b : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ≤
      C * T ^ (1 + η) / Real.sqrt ((a * b : ℕ) : ℝ)

theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 η hη
  obtain ⟨C₁, hC₁, hb₁⟩ := h1 η hη
  obtain ⟨C₂, hC₂, hb₂⟩ := h2 η hη
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro T hT d₁ d₂ d₃ d₄ hd₁ hd₂ hd₃ hd₄
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌊2 * T ^ (1 / 100 : ℝ)⌋₊ := ⟨_, rfl⟩
  rw [← hX] at hd₁ hd₂ hd₃ hd₄
  obtain ⟨hd₁l, hd₁u⟩ := Finset.mem_Icc.mp hd₁
  obtain ⟨hd₂l, hd₂u⟩ := Finset.mem_Icc.mp hd₂
  obtain ⟨hd₃l, hd₃u⟩ := Finset.mem_Icc.mp hd₃
  obtain ⟨hd₄l, hd₄u⟩ := Finset.mem_Icc.mp hd₄
  have hP0 : 0 < d₁ * d₂ := Nat.mul_pos (by omega) (by omega)
  have hQ0 : 0 < d₃ * d₄ := Nat.mul_pos (by omega) (by omega)
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ, g = Nat.gcd (d₁ * d₂) (d₃ * d₄) := ⟨_, rfl⟩
  have hg0 : 0 < g := hgdef ▸ Nat.gcd_pos_of_pos_left _ hP0
  have hcop : Nat.Coprime ((d₃ * d₄) / g) ((d₁ * d₂) / g) := by
    rw [hgdef]; exact (Nat.coprime_div_gcd_div_gcd (hgdef ▸ hg0)).symm
  have hPg : d₁ * d₂ = g * ((d₁ * d₂) / g) :=
    (Nat.mul_div_cancel' (hgdef ▸ Nat.gcd_dvd_left _ _)).symm
  have hQg : d₃ * d₄ = g * ((d₃ * d₄) / g) :=
    (Nat.mul_div_cancel' (hgdef ▸ Nat.gcd_dvd_right _ _)).symm
  obtain ⟨a, hadef⟩ : ∃ a : ℕ, a = (d₃ * d₄) / g := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ, b = (d₁ * d₂) / g := ⟨_, rfl⟩
  rw [← hadef, ← hbdef] at hcop
  rw [← hbdef] at hPg
  rw [← hadef] at hQg
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, mul_zero] at hQg; omega
    · exact h
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, mul_zero] at hPg; omega
    · exact h
  have haQ : a ≤ d₃ * d₄ := by rw [hQg]; exact Nat.le_mul_of_pos_left a hg0
  have hbP : b ≤ d₁ * d₂ := by rw [hPg]; exact Nat.le_mul_of_pos_left b hg0
  have haX : a ≤ X ^ 2 := by
    have : d₃ * d₄ ≤ X * X := Nat.mul_le_mul hd₃u hd₄u
    rw [sq]; omega
  have hbX : b ≤ X ^ 2 := by
    have : d₁ * d₂ ≤ X * X := Nat.mul_le_mul hd₁u hd₂u
    rw [sq]; omega
  rw [hX] at haX hbX
  have hTpos : 0 < T := by linarith
  have hTη : 0 ≤ T ^ (1 + η) := by positivity
  have hcore : ‖∫ t in (0 : ℝ)..(3 * T),
      ((‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) *
        ((a : ℂ) ^ (Complex.I * (t : ℂ)) * (b : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ≤
      (C₁ + C₂) * T ^ (1 + η) / Real.sqrt ((a * b : ℕ) : ℝ) := by
    by_cases h2ab : 2 ≤ a * b
    · refine (hb₂ T hT a b ha0 hb0 haX hbX hcop h2ab).trans ?_
      have hsq0 : 0 ≤ Real.sqrt ((a * b : ℕ) : ℝ) := Real.sqrt_nonneg _
      apply div_le_div_of_nonneg_right _ hsq0
      nlinarith
    · have hab : a * b ≤ 1 := by omega
      have ha1 : a = 1 := by
        have : a ≤ a * b := Nat.le_mul_of_pos_right a hb0
        omega
      have hb1 : b = 1 := by
        have : b ≤ a * b := Nat.le_mul_of_pos_left b ha0
        omega
      subst ha1 hb1
      simp only [Nat.cast_one, Complex.one_cpow, mul_one, Real.sqrt_one, div_one]
      rw [intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs]
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..(3 * T),
          ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 :=
        intervalIntegral.integral_nonneg (by linarith) (fun t _ => by positivity)
      rw [abs_of_nonneg hnn]
      have := hb₁ T hT
      nlinarith
  have hfun : (fun t : ℝ =>
      ((‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) *
        ((d₁ : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
          (d₂ : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
          (starRingEnd ℂ) ((d₃ : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))) *
          (starRingEnd ℂ) ((d₄ : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))))) =
      fun t : ℝ => (((Real.sqrt ((d₁ * d₂ * d₃ * d₄ : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        (((‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) *
        ((a : ℂ) ^ (Complex.I * (t : ℂ)) * (b : ℂ) ^ (-(Complex.I * (t : ℂ))))) := by
    funext t
    rw [weight_eq d₁ d₂ d₃ d₄ a b g (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hPg hQg t]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, ← hgdef]
  have hc0 : 0 ≤ (Real.sqrt ((d₁ * d₂ * d₃ * d₄ : ℕ) : ℝ))⁻¹ := by positivity
  rw [abs_of_nonneg hc0]
  have hPQ : ((d₁ * d₂ * d₃ * d₄ : ℕ) : ℝ) = ((g : ℝ) * g) * ((a * b : ℕ) : ℝ) := by
    have e : d₁ * d₂ * d₃ * d₄ = (d₁ * d₂) * (d₃ * d₄) := by ring
    rw [e, hPg, hQg]; push_cast; ring
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg0
  have habpos : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by
    have : 0 < a * b := Nat.mul_pos ha0 hb0
    exact_mod_cast this
  have hsqrt : Real.sqrt ((d₁ * d₂ * d₃ * d₄ : ℕ) : ℝ) =
      (g : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ) := by
    rw [hPQ, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hgpos.le]
  have hs0 : 0 < Real.sqrt ((a * b : ℕ) : ℝ) := Real.sqrt_pos.mpr habpos
  have hss : Real.sqrt ((a * b : ℕ) : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ) =
      ((a * b : ℕ) : ℝ) := Real.mul_self_sqrt habpos.le
  refine (mul_le_mul_of_nonneg_left hcore hc0).trans (le_of_eq ?_)
  rw [hsqrt, hPQ]
  generalize Real.sqrt ((a * b : ℕ) : ℝ) = s at hs0 hss ⊢
  generalize ((a * b : ℕ) : ℝ) = m at hss ⊢
  subst hss
  field_simp

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1
