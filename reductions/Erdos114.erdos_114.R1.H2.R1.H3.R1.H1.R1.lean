import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H3_R1
import Mathlib

/-!
# Reduction of Erdős Problem 114, step R1.H2.R1.H3.R1.H1

Following Teng Zhang (arXiv:2611.12830, Section 9, inequality `eq:finite-root-radius`,
Lemma `lem:sampled-derivative` and Lemma `lem:ordered-radii`), the sampled iterated-derivative
root bounds for `28 ≤ n ≤ 255` split into three decoupled leaves. The planar root energy

  `U(ξ) = π⁻¹ ∫ (∑ᵢ 1 / ‖z - ξᵢ‖ - ‖∑ᵢ 1 / (z - ξᵢ)‖) dA(z)`

(`eq:angular-root-energy`) is the only interface between them.

- `H1`: root bookkeeping. The normalized `k`-th derivative `P` of a centered monic `G` has
  its `n - k` roots listed by some `ξ`, and these roots are centered (Vieta).
- `H2`: Crofton sampled-derivative upper bound. Under slice deficit `≤ 4/5`,
  `U(ξ) ≤ 4/5 + R * E_{n,k}` for every bound `R` on the root moduli
  (`lem:new-crofton` and `lem:sampled-derivative`, using `α_k, β_k ≥ 0`).
- `H3`: planar root-energy lower bounds for centered configurations of `m ≥ 5` points.
  First `913/500 * ‖ξᵢ‖ ≤ U(ξ)` for every `i` (pair-mass bound, `913/1000 < c_*`). Second,
  if `U(ξ) ≤ 913/500 * A` then `∑ ‖ξᵢ‖ ≤ 1000/433 * A` (`lem:central-absolute`) and the
  excess bound `∑ (‖ξᵢ‖ - D₀)₊ ≤ A - D₀` with `D₀ = (1000/433 * A + A) / (m - 1)`
  (`eq:ordered-excess`).

The main theorem proves the rest outright: the radius bound `R ≤ A` from the two energy
inequalities, the monotonicity in `S` and `D`, and the convexity (chord) argument that turns
the excess bound into `∑ ‖ξᵢ‖ ^ q ≤ A ^ q + (S - A) * D ^ (q - 1)` for every `q ≥ 2`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1

open Polynomial MeasureTheory Filter Metric Finset Real
open scoped Topology ENNReal

/-- Chord bound for `y ↦ y ^ (p + 1)`: it lies below its linear interpolation on `[0, D]`
and on `[D, A]`. -/
private lemma pow_chord_bound (y A D : ℝ) (p : ℕ) (hy0 : 0 ≤ y) (hyA : y ≤ A) (hD0 : 0 < D)
    (hDA : D < A) :
    y ^ (p + 1) ≤ D ^ p * y + (A ^ (p + 1) - A * D ^ p) / (A - D) * max (y - D) 0 := by
  have hAD : 0 < A - D := sub_pos.mpr hDA
  rcases le_or_gt y D with h | h
  · have hm : max (y - D) 0 = 0 := max_eq_right (by linarith)
    rw [hm, mul_zero, add_zero, pow_succ]
    have hle : y ^ p ≤ D ^ p := pow_le_pow_left₀ hy0 h p
    exact mul_le_mul_of_nonneg_right hle hy0
  · have hm : max (y - D) 0 = y - D := max_eq_left (by linarith)
    rw [hm]
    have ha : 0 ≤ (A - y) / (A - D) := div_nonneg (by linarith) hAD.le
    have hb : 0 ≤ (y - D) / (A - D) := div_nonneg (by linarith) hAD.le
    have hab : (A - y) / (A - D) + (y - D) / (A - D) = 1 := by
      field_simp
      ring
    have hconv := (convexOn_pow (p + 1)).2 (Set.mem_Ici.mpr hD0.le)
      (Set.mem_Ici.mpr (hD0.le.trans hDA.le)) ha hb hab
    simp only [smul_eq_mul] at hconv
    have hpt : (A - y) / (A - D) * D + (y - D) / (A - D) * A = y := by
      field_simp
      ring
    rw [hpt] at hconv
    calc y ^ (p + 1)
        ≤ (A - y) / (A - D) * D ^ (p + 1) + (y - D) / (A - D) * A ^ (p + 1) := hconv
      _ = D ^ p * y + (A ^ (p + 1) - A * D ^ p) / (A - D) * (y - D) := by
        field_simp
        ring

/-- Moment bound from the total-mass bound and the excess bound above the level `D`. -/
private lemma moment_sum {m : ℕ} (b : Fin m → ℝ) (A D S : ℝ) (p : ℕ) (hD0 : 0 < D)
    (hDA : D < A) (hb0 : ∀ i, 0 ≤ b i) (hbA : ∀ i, b i ≤ A) (hS : ∑ i, b i ≤ S)
    (hex : ∑ i, max (b i - D) 0 ≤ A - D) :
    ∑ i, b i ^ (p + 1) ≤ A ^ (p + 1) + (S - A) * D ^ p := by
  have hAD : 0 < A - D := sub_pos.mpr hDA
  have hA : 0 ≤ A := hD0.le.trans hDA.le
  have hc : 0 ≤ (A ^ (p + 1) - A * D ^ p) / (A - D) := by
    apply div_nonneg _ hAD.le
    have hle : D ^ p ≤ A ^ p := pow_le_pow_left₀ hD0.le hDA.le p
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hle hA]
  have h1 : ∑ i, b i ^ (p + 1) ≤
      ∑ i, (D ^ p * b i + (A ^ (p + 1) - A * D ^ p) / (A - D) * max (b i - D) 0) :=
    Finset.sum_le_sum fun i _ => pow_chord_bound _ _ _ _ (hb0 i) (hbA i) hD0 hDA
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have hDp : 0 ≤ D ^ p := pow_nonneg hD0.le p
  have hcA : (A ^ (p + 1) - A * D ^ p) / (A - D) * (A - D) = A ^ (p + 1) - A * D ^ p := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hS hDp, mul_le_mul_of_nonneg_left hex hc]

/-- Root bookkeeping: the normalized `k`-th derivative of a centered monic polynomial of
degree `n` has its roots listed by some `ξ : Fin (n - k) → ℂ`, and these roots are centered. -/
def H1 : Prop :=
  ∀ n k : ℕ, 28 ≤ n → n ≤ 255 → 7 ≤ k → k + 21 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∃ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots ∧
        ∑ i, ξ i = 0

/-- Crofton sampled-derivative upper bound (`lem:new-crofton`, `lem:sampled-derivative`):
the planar root energy of the derivative roots is at most `4/5 + R * E_{n,k}`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 28 ≤ n → n ≤ 255 → 7 ≤ k → k + 21 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) π, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤ (4 : ℝ) / 5 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ R : ℝ, (∀ i, ‖ξ i‖ ≤ R) →
        ENNReal.ofReal (1 / π) *
            ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) ≤
          ENNReal.ofReal (4 / 5 + R * (2 * π * ((n - k : ℕ) : ℝ) *
            (1 / ((k : ℝ) * sin (π / (2 * (k : ℝ)))) - 2 / π +
              4 * (2 / π - 1 / ((k : ℝ) * tan (π / (2 * (k : ℝ))))) /
                (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)))

/-- Planar root-energy lower bounds for a centered configuration of `m ≥ 5` points
(pair-mass bound, `lem:central-absolute`, and `eq:ordered-excess` of `lem:ordered-radii`). -/
def H3 : Prop :=
  ∀ m : ℕ, 5 ≤ m → ∀ ξ : Fin m → ℂ, ∑ i, ξ i = 0 →
    (∀ i, ENNReal.ofReal (913 / 500 * ‖ξ i‖) ≤
        ENNReal.ofReal (1 / π) *
          ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖)) ∧
    ∀ A : ℝ, 0 < A →
      ENNReal.ofReal (1 / π) *
          ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) ≤
        ENNReal.ofReal (913 / 500 * A) →
      (∑ i, ‖ξ i‖) ≤ 1000 / 433 * A ∧
      (∑ i, max (‖ξ i‖ - (1000 / 433 * A + A) / ((m : ℝ) - 1)) 0) ≤
        A - (1000 / 433 * A + A) / ((m : ℝ) - 1)

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 n k hn28 hn255 hk7 hkn G hmon hdeg hcoef hdef A S D hA hEA hS hD
  obtain ⟨ξ, hξ, hsum⟩ := h1 n k hn28 hn255 hk7 hkn G hmon hdeg hcoef
  obtain ⟨hlow, hup⟩ := h3 (n - k) (by omega) ξ hsum
  have hne : (Finset.univ : Finset (Fin (n - k))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => ‖ξ i‖) hne
  have hmax : ∀ i, ‖ξ i‖ ≤ ‖ξ i₀‖ := fun i => hi₀ i (Finset.mem_univ _)
  have hc0 := h2 n k hn28 hn255 hk7 hkn G hmon hdeg hcoef hdef ξ hξ ‖ξ i₀‖ hmax
  set En : ℝ := 2 * π * ((n - k : ℕ) : ℝ) *
    (1 / ((k : ℝ) * sin (π / (2 * (k : ℝ)))) - 2 / π +
      4 * (2 / π - 1 / ((k : ℝ) * tan (π / (2 * (k : ℝ))))) /
        (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n) with hEn
  have hR := (hlow i₀).trans hc0
  rw [ENNReal.ofReal_le_ofReal_iff'] at hR
  have hpos : 0 < 913 / 500 - En := by
    by_contra hneg0
    have hneg := not_lt.mp hneg0
    nlinarith [mul_le_mul_of_nonneg_right hneg hA.le]
  have hRA : ‖ξ i₀‖ ≤ A := by
    rcases hR with hR | hR
    · by_contra hlt0
      have hlt := not_le.mp hlt0
      nlinarith [mul_lt_mul_of_pos_left hlt hpos]
    · linarith
  have hall : ∀ i, ‖ξ i‖ ≤ A := fun i => (hmax i).trans hRA
  have hcA := h2 n k hn28 hn255 hk7 hkn G hmon hdeg hcoef hdef ξ hξ A hall
  have hE913 := hcA.trans (ENNReal.ofReal_le_ofReal hEA)
  obtain ⟨hsumS0, hex⟩ := hup A hA hE913
  refine ⟨ξ, hξ, hall, hsumS0.trans hS, ?_⟩
  intro q hq
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hm1 : (20 : ℝ) ≤ ((n - k : ℕ) : ℝ) - 1 := by
    have h21 : (21 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 21 ≤ n - k)
    linarith
  have hD0pos : 0 < (1000 / 433 * A + A) / (((n - k : ℕ) : ℝ) - 1) :=
    div_pos (by positivity) (by linarith)
  have hD0A : (1000 / 433 * A + A) / (((n - k : ℕ) : ℝ) - 1) < A := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have key : ∑ i, ‖ξ i‖ ^ (p + 1) ≤
      A ^ (p + 1) + (1000 / 433 * A - A) *
        ((1000 / 433 * A + A) / (((n - k : ℕ) : ℝ) - 1)) ^ p :=
    moment_sum (fun i => ‖ξ i‖) A _ (1000 / 433 * A) p hD0pos hD0A (fun i => norm_nonneg _)
      hall hsumS0 hex
  have hD0D : (1000 / 433 * A + A) / (((n - k : ℕ) : ℝ) - 1) ≤ D :=
    (div_le_div_of_nonneg_right (by linarith) (by linarith)).trans hD
  have hpow := pow_le_pow_left₀ hD0pos.le hD0D p
  have hmul : (1000 / 433 * A - A) *
      ((1000 / 433 * A + A) / (((n - k : ℕ) : ℝ) - 1)) ^ p ≤ (S - A) * D ^ p :=
    mul_le_mul (by linarith) hpow (pow_nonneg hD0pos.le p) (by linarith)
  linarith

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1
