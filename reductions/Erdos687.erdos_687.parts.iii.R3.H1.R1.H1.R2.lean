/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1
import Mathlib

-- Credit: @tharunekam
/-!
The classical explicit formula splits the change in Chebyshev's theta function
over a short interval into its main term, the variation of a sum over zeta zeros,
and a truncation remainder. The first bound comes from Perron truncation and the prime powers. For the second,
van der Corput reflection yields the complementary exponential pairs and the
critical-line bound. Ingham density then controls the sum over zeros.

The height exponent is 799/2128. With zero-density exponent 133/50, their product
is 799/800. Also 1 - 799/2128 is strictly smaller than the interval exponent 5/8.
These strict margins are what permit logarithmic losses in the two estimates.
The underlying method is Ingham's prime-gap argument and the classical exponent-pair
estimate of Montgomery and Vaughan, Multiplicative Number Theory II, Section 16.3
(Corollary 16.27 in the authors' volume and 17.21 in the earlier Michigan notes).
The elementary theta-to-prime lemma is from @The-Little-Bee's adjacent reduction.
-/

namespace OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2

open Filter Chebyshev Topology
open scoped ContDiff FourierTransform NNReal

/-- The combined truncation and prime-power errors at the two endpoints. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let x : ℝ := n
    let h := x^((5:ℝ)/8)
    let T := x^((799:ℝ)/2128)
    let Z : ℝ → ℂ := fun y => ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T},
      (analyticOrderNatAt riemannZeta ρ : ℂ) * (y:ℂ)^ρ / ρ
    ‖((theta (x+h) - theta x - h : ℝ) : ℂ) + (Z (x+h) - Z x)‖ ≤ h/4

/-- The van der Corput B-process, transferring a smooth sum to the dual scale. -/
def H2 : Prop :=
  let interval : Set ℝ := Set.Icc 1 2
  let bound : ℝ≥0 → ℝ → Prop := fun α β =>
    ∀ (N T : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (a b : ℕ → ℕ),
      (∀ i, 1 ≤ N i) → (∀ i, 1 ≤ T i) →
      Tendsto (fun i => ‖T i‖) atTop atTop →
      (∃ e : ℕ → ℝ, Tendsto (fun i => ‖e i - (α:ℝ)‖) atTop (𝓝 0) ∧
        ∀ᶠ i in atTop, N i = T i ^ e i) →
      ((∀ i, ContDiffOn ℝ ∞ (F i) interval) ∧
        ∃ σ : ℝ, 0 < σ ∧ ∀ p : ℕ, ∀ u : ℕ → interval,
          Tendsto (fun i =>
            ‖iteratedDerivWithin (p+1) (F i) interval (u i) -
              iteratedDerivWithin p (fun x : ℝ => x ^ (-σ)) interval (u i)‖)
            atTop (𝓝 0)) →
      (∀ i, N i ≤ (a i : ℝ) ∧ (b i : ℝ) ≤ 2 * N i) →
      ∃ e : ℕ → ℝ, Tendsto (fun i => ‖e i - β‖) atTop (𝓝 0) ∧
        Asymptotics.IsBigO atTop
          (fun i => ∑ n ∈ Finset.Icc (a i) (b i),
            (𝐞 (T i * F i ((n : ℝ) / N i)) : ℂ))
          (fun i => T i ^ e i)
  ∀ {α : ℝ≥0}, 0 < α → α < 1 → ∀ {B : ℝ},
    bound (1-α) B → bound α ((α:ℝ)-1/2+B)

/-- The B-process and Weyl differencing give the fixed critical-line exponent. -/
def H3 : Prop :=
  (
    let interval : Set ℝ := Set.Icc 1 2
    let bound : ℝ≥0 → ℝ → Prop := fun α β =>
      ∀ (N T : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (a b : ℕ → ℕ),
        (∀ i, 1 ≤ N i) → (∀ i, 1 ≤ T i) →
        Tendsto (fun i => ‖T i‖) atTop atTop →
        (∃ e : ℕ → ℝ, Tendsto (fun i => ‖e i - (α:ℝ)‖) atTop (𝓝 0) ∧
          ∀ᶠ i in atTop, N i = T i ^ e i) →
        ((∀ i, ContDiffOn ℝ ∞ (F i) interval) ∧
          ∃ σ : ℝ, 0 < σ ∧ ∀ p : ℕ, ∀ u : ℕ → interval,
            Tendsto (fun i =>
              ‖iteratedDerivWithin (p+1) (F i) interval (u i) -
                iteratedDerivWithin p (fun x : ℝ => x ^ (-σ)) interval (u i)‖)
              atTop (𝓝 0)) →
        (∀ i, N i ≤ (a i : ℝ) ∧ (b i : ℝ) ≤ 2 * N i) →
        ∃ e : ℕ → ℝ, Tendsto (fun i => ‖e i - β‖) atTop (𝓝 0) ∧
          Asymptotics.IsBigO atTop
            (fun i => ∑ n ∈ Finset.Icc (a i) (b i),
              (𝐞 (T i * F i ((n : ℝ) / N i)) : ℂ))
            (fun i => T i ^ e i)
    ∀ {α : ℝ≥0}, 0 < α → α < 1 → ∀ {B : ℝ},
      bound (1-α) B → bound α ((α:ℝ)-1/2+B)) →
  ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ,
    ‖riemannZeta ((1/2:ℂ)+(t:ℂ)*Complex.I)‖ ≤ K*(|t|+3)^((33:ℝ)/200)

/-- Ingham's density argument and the zero-free strip bound the zero variation. -/
def H4 : Prop :=
  (∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ,
    ‖riemannZeta ((1/2:ℂ)+(t:ℂ)*Complex.I)‖ ≤ K*(|t|+3)^((33:ℝ)/200)) →
  ∀ᶠ n : ℕ in atTop,
    let x : ℝ := n
    let h := x^((5:ℝ)/8)
    let T := x^((799:ℝ)/2128)
    let Z : ℝ → ℂ := fun y => ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T},
      (analyticOrderNatAt riemannZeta ρ : ℂ) * (y:ℂ)^ρ / ρ
    ‖Z (x+h) - Z x‖ ≤ h/4

lemma exists_prime_of_theta_lt {n m : ℕ} (hnm : n ≤ m) (hg : theta n < theta m) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ m := by
  by_contra absent
  have same : Nat.primesLE m = Nat.primesLE n := by
    ext p
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨hpm, hp⟩
      exact ⟨le_of_not_gt (fun hnp => absent ⟨p, hp, hnp, hpm⟩), hp⟩
    · rintro ⟨hpn, hp⟩
      exact ⟨hpn.trans hnm, hp⟩
  rw [theta_eq_sum_primesLE_log n, theta_eq_sum_primesLE_log m, same] at hg
  exact (lt_irrefl _) hg

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1.H1 := by
  intro remainder reflect criticalOfReflection zerosOfCritical
  have zeros := zerosOfCritical (criticalOfReflection reflect)
  refine ⟨1, ?_⟩
  filter_upwards [remainder, zeros, eventually_ge_atTop (2 : ℕ)] with n hr hz large
  let x : ℝ := n
  let h := x^((5:ℝ)/8)
  let T := x^((799:ℝ)/2128)
  let Z : ℝ → ℂ := fun y => ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T},
      (analyticOrderNatAt riemannZeta ρ : ℂ) * (y:ℂ)^ρ / ρ
  let d : ℝ := theta (x+h) - theta x - h
  let z : ℂ := Z (x+h) - Z x
  change ‖(d:ℂ)+z‖ ≤ h/4 at hr
  change ‖z‖ ≤ h/4 at hz
  have x₀ : 0 < x := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast (show 0 < n by omega)
  have h₀ : 0 < h := Real.rpow_pos_of_pos x₀ _
  have err : |d| ≤ h/2 := by
    calc
      _ = ‖(d:ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖((d:ℂ)+z)-z‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖(d:ℂ)+z‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ h/2 := by linarith
  have growth : theta x < theta (x+h) := by
    have lower := (abs_le.mp err).1
    dsimp only [d] at lower
    linarith
  have integral_growth : theta n < theta ⌊x+h⌋₊ := by
    rw [← theta_eq_theta_coe_floor (x+h)]
    exact growth
  have order : n ≤ ⌊x+h⌋₊ := (Nat.le_floor_iff (by positivity : 0 ≤ x+h)).2
    (by change x ≤ x+h; linarith)
  obtain ⟨p, prime, above, within⟩ := exists_prime_of_theta_lt order integral_growth
  have pbound : (p : ℝ) ≤ x+h :=
    (show (p:ℝ) ≤ (⌊x+h⌋₊ : ℕ) by exact_mod_cast within).trans (Nat.floor_le (by positivity))
  have gap : ((p-n : ℕ):ℝ) ≤ h := by
    rw [Nat.cast_sub above.le]
    change (p:ℝ)-x ≤ h
    linarith
  have height : h^8 = (n:ℝ)^5 := by
    calc
      _ = h^(8:ℝ) := (Real.rpow_natCast _ 8).symm
      _ = x^(((5:ℝ)/8)*8) := (Real.rpow_mul x₀.le _ _).symm
      _ = (n:ℝ)^5 := by norm_num [x]
  have raised := pow_le_pow_left₀ (Nat.cast_nonneg (p-n)) gap 8
  rw [height] at raised
  refine ⟨p, prime, above, ?_⟩
  simp only [one_pow, one_mul]
  exact_mod_cast raised

end OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2
