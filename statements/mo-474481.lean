import Mathlib

/-!
# Factorization of the ideal (2) in biquadratic number fields

Source: https://mathoverflow.net/questions/474481

Let $m, n \in \mathbb{Z}$ be distinct square-free integers with $m, n \neq 1$, and let
$K = \mathbb{Q}(\sqrt{m}, \sqrt{n})$ be the corresponding biquadratic number field.
Let $g = \gcd(m, n)$ and $k = mn / g^2$ be the square-free part of $mn$, so that
$\mathbb{Q}(\sqrt{m})$, $\mathbb{Q}(\sqrt{n})$, and $\mathbb{Q}(\sqrt{k})$ are the three
quadratic subfields of $K$.

The prime ideal factorization of $(2)$ in $\mathcal{O}_K$ splits into five exhaustive types
according to the residues of $m, n, k \pmod 8$:
1. $(m, n, k) \equiv (1, 1, 1) \pmod 8$: $(2) = \mathfrak{p}_1 \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_4$
   splits completely into four distinct maximal ideals of norm $2$, given explicitly by
   $(2, \frac{1 \pm \sqrt{m}}{2}, \frac{1 \pm \sqrt{n}}{2})$.
2. One of $\{m, n, k\}$ is $\equiv 1 \pmod 8$ and the other two are $\equiv 5 \pmod 8$:
   $(2) = \mathfrak{p}_1 \mathfrak{p}_2$ splits into two distinct maximal ideals of norm $4$,
   given by $(2, \frac{1 \pm s_1}{2})$ where $s_1^2 = d_1 \equiv 1 \pmod 8$.
3. One of $\{m, n, k\}$ is $\equiv 1 \pmod 8$ and the other two are $\not\equiv 1 \pmod 4$:
   $(2) = \mathfrak{p}_1^2 \mathfrak{p}_2^2$ with $\mathfrak{p}_\pm = (2, \frac{1 \pm s_1}{2}, \pi)$
   distinct maximal ideals of norm $2$, where $\pi = s_2$ if $2 \mid d_2$ and $\pi = 1 + s_2$ if $2 \nmid d_2$.
4. One of $\{m, n, k\}$ is $\equiv 5 \pmod 8$ and the other two are $\not\equiv 1 \pmod 4$:
   $(2) = \mathfrak{p}^2$ where $\mathfrak{p} = (2, \pi)$ is a maximal ideal of norm $4$.
5. None of $\{m, n, k\}$ is $\equiv 1 \pmod 4$ (so two of $\{m, n, k\}$ are even and one is $\equiv 3 \pmod 4$):
   $(2) = \mathfrak{p}^4$ where $\mathfrak{p} = (2, \frac{s_1 + s_3}{2} - 1)$ is a maximal ideal of norm $2$,
   with $s_1, s_3$ the square roots of the two even parameters.
-/

namespace OMA.S_mo_474481

open NumberField

/-- Embed an element `x : K` into `𝓞 K` when it is integral over `ℤ`, and `0` otherwise. -/
noncomputable def mkInt {K : Type} [Field K] [NumberField K] (x : K) : 𝓞 K :=
  open Classical in
  if hx : IsIntegral ℤ x then ⟨x, hx⟩ else 0

/-- Complete splitting `(2) = P₁ * P₂ * P₃ * P₄` into 4 distinct maximal ideals of norm `2`. -/
def SplitFour {K : Type} [Field K] [NumberField K] (s₁ s₂ : K) : Prop :=
  let P₁ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt ((1 + s₂) / 2)}
  let P₂ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt ((1 - s₂) / 2)}
  let P₃ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 - s₁) / 2), mkInt ((1 + s₂) / 2)}
  let P₄ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 - s₁) / 2), mkInt ((1 - s₂) / 2)}
  P₁.IsMaximal ∧ P₂.IsMaximal ∧ P₃.IsMaximal ∧ P₄.IsMaximal ∧
  P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₁ ≠ P₄ ∧ P₂ ≠ P₃ ∧ P₂ ≠ P₄ ∧ P₃ ≠ P₄ ∧
  Ideal.absNorm P₁ = 2 ∧ Ideal.absNorm P₂ = 2 ∧ Ideal.absNorm P₃ = 2 ∧ Ideal.absNorm P₄ = 2 ∧
  Ideal.span {(2 : 𝓞 K)} = P₁ * P₂ * P₃ * P₄

/-- Splitting `(2) = P₁ * P₂` into 2 distinct maximal ideals of norm `4` (inertia degree `2`). -/
def SplitTwo {K : Type} [Field K] [NumberField K] (s₁ : K) : Prop :=
  let P₁ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2)}
  let P₂ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 - s₁) / 2)}
  P₁.IsMaximal ∧ P₂.IsMaximal ∧ P₁ ≠ P₂ ∧
  Ideal.absNorm P₁ = 4 ∧ Ideal.absNorm P₂ = 4 ∧
  Ideal.span {(2 : 𝓞 K)} = P₁ * P₂

/-- Ramified splitting `(2) = P₁^2 * P₂^2` into 2 distinct maximal ideals of norm `2`. -/
def RamifyTwoSplit {K : Type} [Field K] [NumberField K] (s₁ : K) (d₂ : ℤ) (s₂ : K) : Prop :=
  let π : K := if (2 : ℤ) ∣ d₂ then s₂ else 1 + s₂
  let P₁ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt π}
  let P₂ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 - s₁) / 2), mkInt π}
  P₁.IsMaximal ∧ P₂.IsMaximal ∧ P₁ ≠ P₂ ∧
  Ideal.absNorm P₁ = 2 ∧ Ideal.absNorm P₂ = 2 ∧
  Ideal.span {(2 : 𝓞 K)} = P₁ ^ 2 * P₂ ^ 2

/-- Ramified inert factorization `(2) = P^2` with `P` a maximal ideal of norm `4`. -/
def RamifyTwoInert {K : Type} [Field K] [NumberField K] (d₂ : ℤ) (s₂ : K) : Prop :=
  let π : K := if (2 : ℤ) ∣ d₂ then s₂ else 1 + s₂
  let P : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt π}
  P.IsMaximal ∧ Ideal.absNorm P = 4 ∧ Ideal.span {(2 : 𝓞 K)} = P ^ 2

/-- Total ramification `(2) = P^4` with `P` a maximal ideal of norm `2`. -/
def TotallyRamify {K : Type} [Field K] [NumberField K] (s₁ s₃ : K) : Prop :=
  let P : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((s₁ + s₃) / 2 - 1)}
  P.IsMaximal ∧ Ideal.absNorm P = 2 ∧ Ideal.span {(2 : 𝓞 K)} = P ^ 4

/-- Complete explicit prime ideal factorization of `(2)` in the ring of integers `𝓞 K` of any
biquadratic number field `K = ℚ(√m, √n)` with `m, n` distinct squarefree integers `≠ 1`. -/
theorem main :
    ∀ (m n : ℤ), Squarefree m → Squarefree n → m ≠ 1 → n ≠ 1 → m ≠ n →
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 4 →
    ∀ (α β : K), α ^ 2 = (m : K) → β ^ 2 = (n : K) →
      let g : ℤ := (Int.gcd m n : ℤ)
      let k : ℤ := (m * n) / (g ^ 2)
      let γ : K := α * β / (g : K)
      if m % 8 = 1 ∧ n % 8 = 1 then SplitFour α β
      else if m % 8 = 1 ∧ n % 8 = 5 then SplitTwo α
      else if n % 8 = 1 ∧ m % 8 = 5 then SplitTwo β
      else if m % 8 = 5 ∧ n % 8 = 5 then SplitTwo γ
      else if m % 8 = 1 then RamifyTwoSplit α n β
      else if n % 8 = 1 then RamifyTwoSplit β m α
      else if k % 8 = 1 then RamifyTwoSplit γ m α
      else if m % 8 = 5 then RamifyTwoInert n β
      else if n % 8 = 5 then RamifyTwoInert m α
      else if k % 8 = 5 then RamifyTwoInert m α
      else if (2 : ℤ) ∣ m ∧ (2 : ℤ) ∣ n then TotallyRamify α β
      else if (2 : ℤ) ∣ m then TotallyRamify α γ
      else TotallyRamify β γ := by sorry

end OMA.S_mo_474481
