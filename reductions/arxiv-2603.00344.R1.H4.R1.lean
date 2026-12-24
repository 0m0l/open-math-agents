import OMAReductions.R_arxiv_2603_00344_R1
import Mathlib

/-!
A local exponential inequality for each decorated step implies the
cost bound by backward induction, with no limit of Riemann sums.
The remaining input constructs the alphabet and killed tree events.
-/

namespace OMA.R_arxiv_2603_00344_R1_H4_R1
open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

/-- A monotone tilt lower bounds the mass of all paths that cross zero. -/
def H1 : Prop := ∀ (b r x₀ : ℝ) (N : ℕ) (D : Finset ℕ)
    (θ : ℝ → ℝ) (p : ℕ → ℝ) (Y : ℕ → ℝ → ℝ) (P : ℕ → ℝ → ℝ),
    ((x₀ ≤ b) ∧ (0 < r) ∧ (0 ≤ x₀ + N*r) ∧
    Monotone θ ∧ (∀ x, 0 ≤ θ x) ∧
    (∀ m x, 0 ≤ x → x ≤ b → 1 ≤ P m x) ∧
    ∀ x, x₀ ≤ x → x < 0 →
      (∀ i ∈ D, 0 ≤ p i ∧ x+r ≤ Y i x ∧ Y i x ≤ b) ∧
      1 ≤ ∑ i ∈ D, p i * Real.exp (θ x * (Y i x - x)) ∧
      ∀ m : ℕ, (∑ i ∈ D, p i * P m (Y i x)) ≤ P (m+1) x) →
    Real.exp (-(∫ x in x₀..b, θ x)) ≤ P N x₀

/-- Absorb the polynomial energy and the exact power of the test value. -/
def H2 : Prop := ∀ u ε C : ℝ, 0 < u → 0 < ε → 0 < C →
    ∀ᶠ n : ℕ in atTop,
    let t := (2 * (n:ℝ))^((1:ℝ)/3)
    let L := 1 - u^2 / (2*t^2)
    0 < t ∧ 0 < L ∧ C*t ≤ Real.exp (ε*t) ∧ Real.exp (-(u^2/2+ε)*t) ≤ L^(2*n)

/-- Decorated steps with uniform advance r, overshoot at most b and total
weight P m x for reaching zero from x in at most m steps. The extra cost
covers the fixed end letters and the number of possible lengths. -/
def H3 : Prop := ∀ μ : PMF ℕ,
    (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤ → 1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k) →
    (μ 0 ≠ 0 ∨ μ 1 ≠ 0) →
    let f (z : ℝ) := ∑' k : ℕ, (μ k).toReal * z^k
    let g (z : ℝ) := ∑' k : ℕ, (μ k).toReal * k * z^(k-1)
    let A := ∫ x in Set.Ici (0:ℝ), sSup {t : ℝ | 0 ≤ t ∧ ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧
      Real.exp t * f z ≤ z ∧ Real.exp ((1+x^2)*t) * g z ≤ 1}
    ∀ u : ℝ, 0 < u → u^3 = A → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    let t := (2 * (n:ℝ))^((1:ℝ)/3)
    let L := 1 - u^2 / (2*t^2)
    ∃ (E : Set Offspring) (b r x₀ : ℝ) (N : ℕ) (D : Finset ℕ)
    (θ : ℝ → ℝ) (p : ℕ → ℝ) (Y : ℕ → ℝ → ℝ) (P : ℕ → ℝ → ℝ),
    ((x₀ ≤ b) ∧ (0 < r) ∧ (0 ≤ x₀ + N*r) ∧
    Monotone θ ∧ (∀ x, 0 ≤ θ x) ∧
    (∀ m x, 0 ≤ x → x ≤ b → 1 ≤ P m x) ∧
    ∀ x, x₀ ≤ x → x < 0 →
      (∀ i ∈ D, 0 ≤ p i ∧ x+r ≤ Y i x ∧ Y i x ≤ b) ∧
      1 ≤ ∑ i ∈ D, p i * Real.exp (θ x * (Y i x - x)) ∧
      ∀ m : ℕ, (∑ i ∈ D, p i * P m (Y i x)) ≤ P (m+1) x) ∧
    (∫ x in x₀..b, θ x) ≤ (u^2+ε)*t ∧
    MeasurableSet E ∧ E ⊆ {o | survives o} ∧
    Real.exp (-ε*t) * P N x₀ ≤
      (treeLaw μ E).toReal / (treeLaw μ {o | survives o}).toReal ∧
    ∀ o ∈ E, ∃ (S : Finset Vertex) (w : Vertex → ℝ),
      [] ∈ S ∧ w [] = 1 ∧ (∀ v ∈ S, present o v ∧ 0 ≤ w v) ∧
      (∀ v ∈ S, L * (neighbors o v).card * w v ≤ ∑ j ∈ neighbors o v ∩ S, w j) ∧
      (∑ v ∈ S, (neighbors o v).card * (w v)^2) ≤ C*t

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2603_00344_R1.H4 := by
  intro path scales trees μ hm hs h01 f g A u hu hA ε he
  obtain ⟨C,hC,htr⟩ := trees μ hm hs h01 u hu hA (ε/2) (half_pos he)
  filter_upwards [htr,scales u ε C hu he hC] with n hn scale
  obtain ⟨E,b,r,x₀,N,D,θ,p,Y,P,hpath,hcost,hme,hsub,hp,hw⟩ := hn
  obtain ⟨ht,hl,hb,hspec⟩ := scale
  let t := (2 * (n:ℝ))^((1:ℝ)/3)
  refine ⟨E,1-u^2/(2*t^2),C*t,hme,hsub,hl,mul_pos hC ht,?_,hb,hspec,hw⟩
  apply le_trans _ hp
  apply le_trans _ (mul_le_mul_of_nonneg_left (path b r x₀ N D θ p Y P hpath)
    (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

end OMA.R_arxiv_2603_00344_R1_H4_R1
