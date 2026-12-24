import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the truncated explicit formula with zeros in the strip of width η:
- H1: Davenport's truncated explicit formula (Multiplicative Number Theory, ch. 19)
  for a real primitive character, with the low-lying zero terms kept explicitly:
  the twisted von Mangoldt sum plus the sum of y^rho / rho over the zeros up to
  height T is at most A (y (log dy)^2 / T + y^(1/2) (log dy)^2) plus the sum of
  1 / |rho| over zeros with |Im rho| < 1.
- H2: zero symmetry rho to 1 - conj rho for real primitive characters (functional
  equation plus reality of the character).
- H3: the classical zero-counting estimate (harmonic sum over zeros up to height T).
The main proof gets Re rho at least η from H2 and the zero-free box, and bounds the
low-lying zero terms by H3 at height 2.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Filter Real Finset Function
open scoped Topology BigOperators ArithmeticFunction.vonMangoldt Classical

-- Truncated explicit formula, low-lying zeros kept as an explicit error term.
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ¬ χ ^ 2 = 1 →
      ∀ y : ℝ, 2 ≤ y → ∀ T : ℝ, 2 ≤ T → T ≤ y →
        ∃ Z : Multiset ℂ,
          (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) ∧
          (∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ) ∧
          ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod d) * (Λ n : ℂ) +
              (Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum‖ ≤
            A * (y * (log ((d : ℝ) * y)) ^ 2 / T +
              y ^ (1 / 2 : ℝ) * (log ((d : ℝ) * y)) ^ 2) +
            ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => 1 / ‖ρ‖).sum

-- Zero symmetry for real primitive characters.
def H2 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ¬ χ ^ 2 = 1 →
      ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
        χ.LFunction (1 - (starRingEnd ℂ) ρ) = 0

-- Zero counting: the harmonic sum over zeros up to height T.
def H3 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ¬ χ ^ 2 = 1 →
      ∀ T : ℝ, 2 ≤ T → ∀ Z : Multiset ℂ,
        (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ) →
        (Z.map fun ρ => 1 / (1 + |ρ.im|)).sum ≤ A * (log ((d : ℝ) * (T + 2))) ^ 2

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A₁, hA₁, hEF⟩ hsym ⟨A₃, hA₃, hZD⟩
  refine ⟨A₁ + 8 * A₃, by positivity, ?_⟩
  intro d hNZ hd χ hprim hreal y hy η hη0 hη1 T hT2 hTy hbox
  obtain ⟨Z, hZ, hcnt, hEFb⟩ := hEF d hd χ hprim hreal y hy T hT2 hTy
  have hre : ∀ ρ ∈ Z, η ≤ ρ.re := by
    intro ρ hρ
    obtain ⟨hz, h0, h1, him⟩ := hZ ρ hρ
    by_contra hlt
    push_neg at hlt
    have hz' := hsym d hd χ hprim hreal ρ h0 h1 hz
    refine hbox (1 - (starRingEnd ℂ) ρ) ?_ ?_ hz'
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
      linarith
    · simpa only [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg] using him
  refine ⟨Z, hZ, hcnt, hre, ?_⟩
  set S := ∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod d) * (Λ n : ℂ) with hS
  set Sz := (Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum with hSz
  set L := log ((d : ℝ) * y) with hL
  set Zf := Z.filter fun ρ => |ρ.im| < 1 with hZfdef
  have hZf : ∀ ρ ∈ Zf, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 2 := by
    intro ρ hρ
    rw [hZfdef, Multiset.mem_filter] at hρ
    obtain ⟨hz, h0, h1, _⟩ := hZ ρ hρ.1
    exact ⟨hz, h0, h1, by linarith [hρ.2]⟩
  have hcntf : ∀ ρ : ℂ, (Zf.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ := by
    intro ρ
    refine le_trans ?_ (hcnt ρ)
    exact_mod_cast Multiset.count_le_of_le ρ (Multiset.filter_le _ Z)
  have hharm := hZD d hd χ hprim hreal 2 le_rfl Zf hZf hcntf
  have hterm : ∀ ρ ∈ Zf, 1 / ‖ρ‖ ≤ (2 / η) * (1 / (1 + |ρ.im|)) := by
    intro ρ hρ
    have hρZ := Multiset.mem_filter.mp hρ
    have hreη := hre ρ hρZ.1
    have hn : η ≤ ‖ρ‖ :=
      le_trans hreη (le_trans (le_abs_self _) (Complex.abs_re_le_norm ρ))
    have hi : |ρ.im| < 1 := hρZ.2
    have hi0 : 0 ≤ |ρ.im| := abs_nonneg _
    have k1 : 1 / ‖ρ‖ ≤ 1 / η := one_div_le_one_div_of_le hη0 hn
    have k2 : 1 / η ≤ (2 / η) * (1 / (1 + |ρ.im|)) := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ hη0 (by positivity)]
      nlinarith
    exact k1.trans k2
  have hc0 : 0 ≤ 2 / η := by positivity
  have hsumf : ((Zf.map fun ρ => 1 / ‖ρ‖).sum) ≤ (2 / η) * (A₃ * (log ((d : ℝ) * (2 + 2))) ^ 2) := by
    calc ((Zf.map fun ρ => 1 / ‖ρ‖).sum)
        ≤ (Zf.map fun ρ => (2 / η) * (1 / (1 + |ρ.im|))).sum :=
          Multiset.sum_map_le_sum_map _ _ hterm
      _ = (2 / η) * (Zf.map fun ρ => 1 / (1 + |ρ.im|)).sum := Multiset.sum_map_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left hharm hc0
  have hy0 : 0 < y := by linarith
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hdy : (6 : ℝ) ≤ d * y := by nlinarith
  have hL1 : 1 ≤ L := by
    have he : Real.exp 1 ≤ (d : ℝ) * y := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hlog4 : log ((d : ℝ) * (2 + 2)) ≤ 2 * L := by
    have h1 : (d : ℝ) * (2 + 2) ≤ ((d : ℝ) * y) ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hlog40 : 0 ≤ log ((d : ℝ) * (2 + 2)) := Real.log_nonneg (by nlinarith)
  have hsq : (log ((d : ℝ) * (2 + 2))) ^ 2 ≤ 4 * L ^ 2 := by
    have := pow_le_pow_left₀ hlog40 hlog4 2
    nlinarith
  have hys : (1 : ℝ) ≤ y ^ (1 / 2 : ℝ) := Real.one_le_rpow hy1 (by norm_num)
  set R : ℝ := y ^ (1 / 2 : ℝ) * L ^ 2 with hRdef
  set P : ℝ := R / η with hPdef
  set Q : ℝ := y * L ^ 2 / T with hQdef
  have hT0 : 0 < T := by linarith
  have hQ0 : 0 ≤ Q := by positivity
  have hR0 : 0 ≤ R := by positivity
  have hRP : R ≤ P := by
    rw [hPdef, le_div_iff₀ hη0]
    nlinarith
  have hL2R : L ^ 2 ≤ R := by
    rw [hRdef]
    nlinarith [sq_nonneg L]
  have hfP : ((Zf.map fun ρ => 1 / ‖ρ‖).sum) ≤ 8 * A₃ * P := by
    refine hsumf.trans ?_
    have k : (2 / η) * (A₃ * (log ((d : ℝ) * (2 + 2))) ^ 2) ≤ (2 / η) * (A₃ * (4 * R)) := by
      apply mul_le_mul_of_nonneg_left _ hc0
      apply mul_le_mul_of_nonneg_left _ hA₃.le
      linarith
    refine k.trans (le_of_eq ?_)
    rw [hPdef]
    field_simp
    ring
  have hE : ‖S + Sz‖ ≤ A₁ * (Q + R) + ((Zf.map fun ρ => 1 / ‖ρ‖).sum) := hEFb
  have hgoal : A₁ * (Q + R) + 8 * A₃ * P ≤ (A₁ + 8 * A₃) * (Q + P) := by
    nlinarith [mul_nonneg hA₃.le hQ0, mul_le_mul_of_nonneg_left hRP hA₁.le]
  show ‖S + Sz‖ ≤ (A₁ + 8 * A₃) * (Q + P)
  linarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
