import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R1
import Mathlib

/- Gallagher's circle-method proof of the second-moment estimate (Invent. Math. 29 (1975) 125-142),
cut into the four links of one chain.
H1: a local explicit formula: the short-interval error of a primitive character is bounded by its zeros
  near the line 1 (Perron's formula and a truncated sum over zeros).
H2: H1 implies the short-interval prime number theorem for characters, summed over the primitive characters
  of conductor up to x^θ with a bounded number of real exceptional characters removed (log-free zero
  density and the zero-free region; Gallagher's Eq. 14).
H3: that estimate implies the major-arc mean square of the prime exponential sum times the k-th power of
  the powers-of-two sum (Gallagher, Section 1).
H4: the major-arc mean square implies the second-moment estimate (minor arcs by Vaughan's identity and a
  Romanov-type mean square, then Parseval and the choice of weights). -/
namespace OMA.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R2

open Finset Filter
open scoped Classical

/-- Local explicit formula for the short sums of `Λ χ`, zeros counted with multiplicity. -/
def H1 : Prop :=
  ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ᶠ x : ℕ in atTop,
    ∀ (r : ℕ) (χ : DirichletCharacter ℂ r) (T H : ℕ), χ.IsPrimitive → 1 ≤ r → r ≤ x →
      2 ≤ T → T ≤ x → (x : ℝ) ^ (1 / 2 : ℝ) ≤ H → H ≤ x →
      let L : ℂ → ℂ := fun s => if h : r = 0 then 0 else @DirichletCharacter.LFunction r ⟨h⟩ χ s
      ∃ Z : Finset ℂ, (∀ ρ ∈ Z, L ρ = 0 ∧ ρ ≠ 1 ∧ 97 / 100 ≤ ρ.re ∧ |ρ.im| ≤ T + 1) ∧
        1 / (H : ℝ) * (range (x + H + 1)).sup' nonempty_range_add_one (fun m =>
          ‖∑ n ∈ Ico 1 x, if m < n + H ∧ n ≤ m then (ArithmeticFunction.vonMangoldt n : ℂ) *
            χ n - (if r = 1 then 1 else 0) else 0‖) ≤
          2 * ∑ ρ ∈ Z, ((max 1 (analyticOrderAt L ρ).toNat : ℕ) : ℝ) * (x : ℝ) ^ (-(1 - ρ.re) / 2) +
          C * (Real.log x ^ 2 * x / ((T : ℝ) * H) + (x : ℝ) ^ (99 / 100 : ℝ) * (T : ℝ) ^ A / H)

/-- The explicit formula implies the short-interval estimate summed over primitive characters. -/
def H2 : Prop :=
  let err := fun (x H r : ℕ) (χ : DirichletCharacter ℂ r) => 1 / (H : ℝ) *
    (range (x + H + 1)).sup' nonempty_range_add_one (fun m => ‖∑ n ∈ Ico 1 x,
      if m < n + H ∧ n ≤ m then (ArithmeticFunction.vonMangoldt n : ℂ) * χ n - (if r = 1 then 1 else 0)
      else 0‖)
  (∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ᶠ x : ℕ in atTop,
    ∀ (r : ℕ) (χ : DirichletCharacter ℂ r) (T H : ℕ), χ.IsPrimitive → 1 ≤ r → r ≤ x →
      2 ≤ T → T ≤ x → (x : ℝ) ^ (1 / 2 : ℝ) ≤ H → H ≤ x →
      let L : ℂ → ℂ := fun s => if h : r = 0 then 0 else @DirichletCharacter.LFunction r ⟨h⟩ χ s
      ∃ Z : Finset ℂ, (∀ ρ ∈ Z, L ρ = 0 ∧ ρ ≠ 1 ∧ 97 / 100 ≤ ρ.re ∧ |ρ.im| ≤ T + 1) ∧
        err x H r χ ≤ 2 * ∑ ρ ∈ Z, ((max 1 (analyticOrderAt L ρ).toNat : ℕ) : ℝ) *
          (x : ℝ) ^ (-(1 - ρ.re) / 2) +
          C * (Real.log x ^ 2 * x / ((T : ℝ) * H) + (x : ℝ) ^ (99 / 100 : ℝ) * (T : ℝ) ^ A / H)) →
  ∃ (C c θ₀ : ℝ) (K : ℕ), 0 < C ∧ 0 < c ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
    ∀ᶠ x : ℕ in atTop, let P : ℕ := ⌊(x : ℝ) ^ θ⌋₊
      ∃ E : Finset (Σ r : ℕ, DirichletCharacter ℂ r), E.card ≤ K ∧
        (∀ e ∈ E, 1 < e.1 ∧ e.1 ≤ P ∧ e.2.IsPrimitive ∧ e.2 ^ 2 = 1 ∧ (1 / θ) ^ 8 ≤ Real.log e.1) ∧
        ∑ r ∈ Icc 1 P, ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ r =>
          χ.IsPrimitive ∧ (⟨r, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∉ E),
          err x ⌊(r : ℝ) * x / (2 * P)⌋₊ r χ ≤ C * Real.exp (-c / θ)

/-- The short-interval estimate implies the major-arc mean square. -/
def H3 : Prop :=
  let err := fun (x H r : ℕ) (χ : DirichletCharacter ℂ r) => 1 / (H : ℝ) *
    (range (x + H + 1)).sup' nonempty_range_add_one (fun m => ‖∑ n ∈ Ico 1 x,
      if m < n + H ∧ n ≤ m then (ArithmeticFunction.vonMangoldt n : ℂ) * χ n - (if r = 1 then 1 else 0)
      else 0‖)
  let ex := fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t)
  (∃ (C c θ₀ : ℝ) (K : ℕ), 0 < C ∧ 0 < c ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
    ∀ᶠ x : ℕ in atTop, let P : ℕ := ⌊(x : ℝ) ^ θ⌋₊
      ∃ E : Finset (Σ r : ℕ, DirichletCharacter ℂ r), E.card ≤ K ∧
        (∀ e ∈ E, 1 < e.1 ∧ e.1 ≤ P ∧ e.2.IsPrimitive ∧ e.2 ^ 2 = 1 ∧ (1 / θ) ^ 8 ≤ Real.log e.1) ∧
        ∑ r ∈ Icc 1 P, ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ r =>
          χ.IsPrimitive ∧ (⟨r, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∉ E),
          err x ⌊(r : ℝ) * x / (2 * P)⌋₊ r χ ≤ C * Real.exp (-c / θ)) →
  ∃ (C c θ₀ : ℝ), 0 < C ∧ 0 < c ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧ ∀ (k : ℕ) (θ : ℝ), 4 ≤ k → 0 < θ → θ ≤ θ₀ →
    ∀ᶠ x : ℕ in atTop, ∀ L : ℕ, Nat.sqrt k ≤ L → k ≤ 2 ^ L → k * 2 ^ L ≤ x / (Nat.log 2 x + 2) ^ 10 →
      Real.log x / (2 * Real.log 2) ≤ L → let P : ℕ := ⌊(x : ℝ) ^ θ⌋₊
      ∫ α in Set.Icc (0 : ℝ) 1 ∩ ⋃ q ∈ Icc 1 P, ⋃ a ∈ (range q).filter (·.Coprime q),
          {α : ℝ | |α - a / q - round (α - a / q)| ≤ 1 / (q * (x / P))},
        ‖(∑ n ∈ Ico 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * ex (n * α)) *
          (∑ i ∈ Icc 1 L, ex ((2 ^ i : ℕ) * α)) ^ k‖ ^ 2 ≤
        (2 + C * (Real.exp (-c / θ) + (Real.log (Nat.sqrt k + 2) + 2) ^ 8 / Nat.sqrt k +
          Real.exp (-k / (8 * Nat.sqrt k)) * (Real.log (Nat.sqrt k ^ 2 + 2) + 2) ^ 8 + θ)) * x * L ^ (2 * k)

/-- The major-arc mean square implies the second-moment estimate. -/
def H4 : Prop :=
  let ex := fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t)
  (∃ (C c θ₀ : ℝ), 0 < C ∧ 0 < c ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧ ∀ (k : ℕ) (θ : ℝ), 4 ≤ k → 0 < θ → θ ≤ θ₀ →
    ∀ᶠ x : ℕ in atTop, ∀ L : ℕ, Nat.sqrt k ≤ L → k ≤ 2 ^ L → k * 2 ^ L ≤ x / (Nat.log 2 x + 2) ^ 10 →
      Real.log x / (2 * Real.log 2) ≤ L → let P : ℕ := ⌊(x : ℝ) ^ θ⌋₊
      ∫ α in Set.Icc (0 : ℝ) 1 ∩ ⋃ q ∈ Icc 1 P, ⋃ a ∈ (range q).filter (·.Coprime q),
          {α : ℝ | |α - a / q - round (α - a / q)| ≤ 1 / (q * (x / P))},
        ‖(∑ n ∈ Ico 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * ex (n * α)) *
          (∑ i ∈ Icc 1 L, ex ((2 ^ i : ℕ) * α)) ^ k‖ ^ 2 ≤
        (2 + C * (Real.exp (-c / θ) + (Real.log (Nat.sqrt k + 2) + 2) ^ 8 / Nat.sqrt k +
          Real.exp (-k / (8 * Nat.sqrt k)) * (Real.log (Nat.sqrt k ^ 2 + 2) + 2) ^ 8 + θ)) * x * L ^ (2 * k)) →
  let v := fun j : ℕ => if (2*j+1).Prime then Real.log (2*j+1 : ℕ)/2 else 0
  let s : Multiset ℕ → ℕ := fun t : Multiset ℕ => (t.map (fun i : ℕ => 2^i)).sum
  ∀ δ : ℝ, 0<δ → ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
    ∃ Q : Finset (Multiset ℕ), ∃ a : Multiset ℕ → ℝ,
      (∀ t ∈ Q, 0 ≤ a t ∧ t.card ≤ k ∧ (s t : ℝ) ≤ δ*N) ∧
      (∑ t ∈ Q, a t)=1 ∧
      (∑ j ∈ range N, (∑ t ∈ Q, a t * (if s t ≤ j then v (j-s t) else 0))^2) ≤ (1+δ)*N

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos10_erdos_10_variants_gallagher_R1.H2 :=
  fun h1 h2 h3 h4 => h4 (h3 (h2 h1))

end OMA.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R2
