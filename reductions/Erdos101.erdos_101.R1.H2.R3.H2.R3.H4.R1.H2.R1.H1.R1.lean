import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R1

/-! Eliminating the shared third coordinate turns the ordered quartic count
into an incidence problem for an explicit family of plane quartics. -/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R1_H1_R1

open Finset
open scoped Classical

/-- Second moment estimate after eliminating the shared third coordinate.
Only diagonal ordered pairs contribute the quadratic error. -/
def H1 : Prop :=
  let pairSum := fun p : ℝ × ℝ => p.1 + p.2
  let constantTerm := fun p : ℝ × ℝ => p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 - 1
  let incidences := fun X : Finset ℝ => ((X ×ˢ X) ×ˢ (X ×ˢ X)).filter fun e =>
    let s := pairSum e.1 - pairSum e.2
    let k := constantTerm e.2 - constantTerm e.1
    e.1.1 < e.1.2 ∧ e.2.1 < e.2.2 ∧ pairSum e.1 ≠ pairSum e.2 ∧
      k ^ 2 + pairSum e.1 * s * k + constantTerm e.1 * s ^ 2 = 0
  let triples := fun X : Finset ℝ => ((X ×ˢ X) ×ˢ X).filter fun z =>
    let a := z.1.1
    let b := z.1.2
    let c := z.2
    a < b ∧ b < c ∧ c < -(a + b + c) ∧ -(a + b + c) ∈ X ∧
      a ^ 2 + b ^ 2 + c ^ 2 + (a + b + c) ^ 2 = 2
  ∀ X : Finset ℝ, (triples X).card ^ 2 ≤ X.card * (X.card ^ 2 + (incidences X).card)

/-- A subcubic point-curve incidence bound in the Cartesian square, without
requiring the eliminated root or the fourth quartic root to belong to X. -/
def H2 : Prop :=
  let pairSum := fun p : ℝ × ℝ => p.1 + p.2
  let constantTerm := fun p : ℝ × ℝ => p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 - 1
  let incidences := fun X : Finset ℝ => ((X ×ˢ X) ×ˢ (X ×ˢ X)).filter fun e =>
    let s := pairSum e.1 - pairSum e.2
    let k := constantTerm e.2 - constantTerm e.1
    e.1.1 < e.1.2 ∧ e.2.1 < e.2.2 ∧ pairSum e.1 ≠ pairSum e.2 ∧
      k ^ 2 + pairSum e.1 * s * k + constantTerm e.1 * s ^ 2 = 0
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ X : Finset ℝ, X.card ≤ n → ((incidences X).card : ℝ) ≤ δ * (n : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R1.H1 := by
  intro energy bound ε hε
  let pairSum := fun p : ℝ × ℝ => p.1 + p.2
  let constantTerm := fun p : ℝ × ℝ => p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 - 1
  let incidences := fun X : Finset ℝ => ((X ×ˢ X) ×ˢ (X ×ˢ X)).filter fun e =>
    let s := pairSum e.1 - pairSum e.2
    let k := constantTerm e.2 - constantTerm e.1
    e.1.1 < e.1.2 ∧ e.2.1 < e.2.2 ∧ pairSum e.1 ≠ pairSum e.2 ∧
      k ^ 2 + pairSum e.1 * s * k + constantTerm e.1 * s ^ 2 = 0
  let triples := fun X : Finset ℝ => ((X ×ˢ X) ×ˢ X).filter fun z =>
    let a := z.1.1
    let b := z.1.2
    let c := z.2
    a < b ∧ b < c ∧ c < -(a + b + c) ∧ -(a + b + c) ∈ X ∧
      a ^ 2 + b ^ 2 + c ^ 2 + (a + b + c) ^ 2 = 2
  let δ := ε ^ 2 / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := bound δ hδ
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  refine ⟨max N M, ?_⟩
  intro n hn X hX
  have hnn : 0 ≤ (n : ℝ) := by positivity
  have hXr : (X.card : ℝ) ≤ n := by exact_mod_cast hX
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast (le_max_right N M).trans hn
  have hone : 1 ≤ δ * n := by
    have := (div_lt_iff₀ hδ).mp (hM.trans_le hMn)
    linarith
  have hsmall : (n : ℝ) ^ 2 ≤ δ * n ^ 3 := by
    have := mul_le_mul_of_nonneg_right hone (sq_nonneg (n : ℝ))
    nlinarith
  have hinc := hN n ((le_max_left N M).trans hn) X hX
  have hen : ((triples X).card : ℝ) ^ 2 ≤
      (X.card : ℝ) * ((X.card : ℝ) ^ 2 + ((incidences X).card : ℝ)) := by
    exact_mod_cast energy X
  have hfin : ((triples X).card : ℝ) ^ 2 ≤ (ε * (n : ℝ) ^ 2) ^ 2 := by
    calc
      _ ≤ (n : ℝ) * (n ^ 2 + ((incidences X).card : ℝ)) := by
        refine hen.trans ?_; gcongr
      _ ≤ n * (δ * n ^ 3 + δ * n ^ 3) := by gcongr
      _ = _ := by dsimp [δ]; ring
  change ((triples X).card : ℝ) ≤ ε * (n : ℝ) ^ 2
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hfin

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R1_H1_R1
