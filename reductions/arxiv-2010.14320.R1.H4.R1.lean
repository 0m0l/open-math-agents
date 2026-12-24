import OMAReductions.R_arxiv_2010_14320_R1
import Mathlib

/-!
For a polynomial P and order k take the nonnegative powers B of
P divided by X^k. Its values at the input roots give the coefficients
of the simple poles in the differential equation for the ratio B X^k / P.
The remaining analytic problem involves deterministic arrays only.
-/
namespace OMA.R_arxiv_2010_14320_R1_H4_R1
open OMA.S_arxiv_2010_14320
open Filter MeasureTheory Polynomial Finset
open scoped Topology Classical BoundedContinuousFunction

/-- Identify the residue value by varying one root. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (u : ℂ) (z : ℕ → ℂ),
    let p := fun v : ℕ → ℂ => ∏ i ∈ range n, (X + C (u-v i))
    let B := divX^[k] (p z)
    B.coeff 0 = (p z).coeff k ∧
    ∀ i ∈ range n, B.eval (z i-u) =
      B.coeff 0 + (z i-u) * ((p (Function.update z i 0)).coeff k - (p (Function.update z i 1)).coeff k)

/-- Differential equation for the polynomial part, off the poles. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (u : ℂ) (z : ℕ → ℂ),
    let p := ∏ i ∈ range n, (X + C (u-z i))
    let B := divX^[k] p
    ∀ w : ℂ, w ≠ 0 → (∀ i ∈ range n, w ≠ z i-u) →
      (derivative B).eval w + k * ((B.eval w - B.coeff 0) / w) =
        ∑ i ∈ range n, (B.eval w - B.eval (z i-u)) / (w - (z i-u))

/-- Deterministic limit from the differential equation and a bound on
the number of distinct poles with large residue values. -/
def H3 : Prop :=
  ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ] (t : ℝ), 0 ≤ t → t < 1 →
    ∃ ν : Measure ℂ, ν Set.univ = ENNReal.ofReal (1-t) ∧
      ∀ (f : ℂ →ᵇ ℝ) (ε : ℝ), 0 < ε →
      ∃ (M N : ℕ) (δ : ℝ) (g : Fin M → ℂ →ᵇ ℝ) (a : Fin M → ℂ),
      0 < δ ∧ ∀ n : ℕ, N ≤ n → ∀ z : ℕ → ℂ,
        (∀ j, |(∑ i ∈ range n, g j (z i)) / (n:ℝ) - ∫ w, g j w ∂μ| < δ) →
        (∀ j, let u := a j
              let k := ⌊t * (n:ℝ)⌋₊
              let B := divX^[k] (∏ i ∈ range n, (X + C (u-z i)))
              (∀ w : ℂ, w ≠ 0 → (∀ i ∈ range n, w ≠ z i-u) →
                (derivative B).eval w + k * ((B.eval w - B.coeff 0) / w) =
                  ∑ i ∈ range n, (B.eval w - B.eval (z i-u)) / (w - (z i-u))) ∧
              ((((range n).filter (fun i => (1+(n+1:ℝ)*‖z i-u‖)*‖B.coeff 0‖ <
                ‖B.eval (z i-u)‖)).image z).card:ℝ) < δ*n) →
        |rootStatistic n t z f - ∫ w, f w ∂ν| < ε

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2010_14320_R1.H4 := by
  intro poles ode arrays μ hμ t ht ht1
  obtain ⟨ν,hν,test⟩ := arrays μ t ht ht1
  refine ⟨ν,hν,?_⟩
  intro f ε hε
  obtain ⟨M,N,δ,g,a,hδ,good⟩ := test f ε hε
  refine ⟨M,N,δ,g,a,hδ,?_⟩
  intro n hn z hg hz
  apply good n hn z hg
  intro j u k B
  refine ⟨ode n k u z,?_⟩
  obtain ⟨h0,hi⟩ := poles n k u z
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (image_subset_image ?_))) (hz j)
  intro i h
  obtain ⟨hin,hb⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hin,?_⟩
  let Q := fun v : ℕ → ℂ => (∏ l ∈ range n, (X + C (u-v l))).coeff k
  let d := Q (Function.update z i 0) - Q (Function.update z i 1)
  change ‖Q z‖ < (n+1:ℝ)⁻¹ * ‖d‖
  have eq : B.eval (z i-u) = B.coeff 0 + (z i-u)*d := hi i hin
  have hh : B.coeff 0 = Q z := h0
  change (1+(n+1:ℝ)*‖z i-u‖)*‖B.coeff 0‖ < ‖B.eval (z i-u)‖ at hb
  rw [eq,hh] at hb
  have hs := hb.trans_le (norm_add_le _ _)
  rw [norm_mul] at hs
  rw [lt_inv_mul_iff₀ (by positivity : 0 < (n+1:ℝ))]
  by_contra! hle
  linarith only [hs,mul_le_mul_of_nonneg_left hle (norm_nonneg (z i-u))]

end OMA.R_arxiv_2010_14320_R1_H4_R1
