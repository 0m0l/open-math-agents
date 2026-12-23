import OMAStatements.S_oeis_a306526

/-!
For A306526 one must account for multiple consecutive ties caused by primes.
Inside a block in which every integer has a zero digit, the relevant statistic
is the rank among nonprimes. This reduction isolates a sparse set of ranks.
The phase window is from the OEIS entry and PR 259261 by @para1lel.
-/

namespace OMA.R_oeis_a306526_R2

open OMA.S_oeis_a306526 Filter Finset
open scoped Topology

/-- On an interval of consecutive zero-containing values the obstruction
to a unique crossing is exactly a prime on a specified level. -/
def H1 : Prop :=
  ∀ b L U M : ℕ, 2 < L → L < U →
    (∀ k : ℕ, 2 < k → k ≤ L → zeroDigitCount b k < Nat.primeCounting k) →
    (∀ k : ℕ, U ≤ k → Nat.primeCounting k < zeroDigitCount b k) →
    (∀ k : ℕ, L ≤ k → k ≤ U → zeroDigitCount b k + M = k+1) →
    (crossingsCoincide b ↔ ¬ ∃ p : ℕ, Nat.Prime p ∧ p+1 = M + Nat.primeCounting p)

/-- Smooth phase distribution and strict sign estimates. No control of
primes at individual tie locations is required in these estimates. -/
def H2 : Prop :=
  let f := fun b : ℕ => Real.sqrt ((b:ℝ) / Real.log b)
  let M := fun b : ℕ => ∑ j ∈ range ⌈f b⌉₊, (b-1)^(j+1)
  (∀ l u : ℝ, 0 ≤ l → l < u → u ≤ 1 →
    Tendsto (fun n : ℕ => (((Icc 2 n).filter
      (fun b => l ≤ Int.fract (f b) ∧ Int.fract (f b) < u)).card : ℝ) / n)
      atTop (𝓝 (u-l))) ∧
  ∀ δ : ℝ, 0 < δ → δ < 1/8 → ∀ᶠ b : ℕ in atTop,
    ((1/2 + δ ≤ Int.fract (f b) ∧ Int.fract (f b) < 3/4 - δ) →
      ∃ L U : ℕ, 2 < L ∧ L < U ∧
        (∀ k : ℕ, 2 < k → k ≤ L → zeroDigitCount b k < Nat.primeCounting k) ∧
        (∀ k : ℕ, U ≤ k → Nat.primeCounting k < zeroDigitCount b k) ∧
        (∀ k : ℕ, L ≤ k → k ≤ U → zeroDigitCount b k + M b = k+1)) ∧
    ((Int.fract (f b) < 1/2 - δ ∨ 3/4 + δ ≤ Int.fract (f b)) →
      ∃ i j : ℕ, 2 < i ∧ i < j ∧ Nat.primeCounting i < zeroDigitCount b i ∧
        zeroDigitCount b j < Nat.primeCounting j)

open Classical in
/-- Density squeeze allowing a sparse exceptional set in the inner window. -/
def H3 : Prop :=
  ∀ (f : ℕ → ℝ) (P E : ℕ → Prop),
  (∀ l u : ℝ, 0 ≤ l → l < u → u ≤ 1 →
    Tendsto (fun n : ℕ => (((Icc 2 n).filter (fun b => l ≤ f b ∧ f b < u)).card : ℝ) / n)
      atTop (𝓝 (u-l))) →
  (∀ δ : ℝ, 0 < δ → δ < 1/8 → ∀ᶠ b : ℕ in atTop,
    ((1/2 + δ ≤ f b ∧ f b < 3/4 - δ) → P b ∨ E b) ∧
    (P b → 1/2 - δ ≤ f b ∧ f b < 3/4 + δ)) →
  Tendsto (fun n : ℕ => ((@Finset.filter ℕ E (Classical.decPred E) (Icc 2 n)).card : ℝ) / n) atTop (𝓝 0) →
  Tendsto (fun n : ℕ => (((Icc 2 n).filter P).card : ℝ) / n) atTop (𝓝 (1/4))

open Classical in
/-- A prime occurs at a specified nonprime rank for a zero-density set of bases. -/
def H4 : Prop :=
  let f := fun b : ℕ => Real.sqrt ((b:ℝ) / Real.log b)
  let M := fun b : ℕ => ∑ j ∈ range ⌈f b⌉₊, (b-1)^(j+1)
  let E := fun b => 1/2 ≤ Int.fract (f b) ∧ Int.fract (f b) < 3/4 ∧
        ∃ p : ℕ, Nat.Prime p ∧ p+1 = M b + Nat.primeCounting p
  Tendsto (fun n : ℕ => ((@Finset.filter ℕ E (Classical.decPred E) (Icc 2 n)).card : ℝ) / n)
    atTop (𝓝 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a306526.main := by
  classical
  intro tie stats squeeze rare
  let f := fun b : ℕ => Real.sqrt ((b:ℝ) / Real.log b)
  let M := fun b : ℕ => ∑ j ∈ range ⌈f b⌉₊, (b-1)^(j+1)
  let E := fun b => 1/2 ≤ Int.fract (f b) ∧ Int.fract (f b) < 3/4 ∧
        ∃ p : ℕ, Nat.Prime p ∧ p+1 = M b + Nat.primeCounting p
  obtain ⟨dist,signs⟩ := stats
  have result := squeeze (fun b => Int.fract (f b)) crossingsCoincide E dist (by
    intro δ hδ hsmall
    filter_upwards [signs δ hδ hsmall] with b hb
    constructor
    · intro w
      obtain ⟨L,U,l,u,low,high,mid⟩ := hb.1 w
      rw [tie b L U (M b) l u low high mid]
      exact or_iff_not_imp_left.mpr fun h =>
        ⟨by linarith [w.1],by linarith [w.2],not_not.mp h⟩
    · intro h
      by_contra bad
      obtain ⟨i,j,ii,ij,li,uj⟩ := hb.2 (by
        change Int.fract (f b) < 1/2 - δ ∨ 3/4 + δ ≤ Int.fract (f b)
        exact not_and_or.mp bad |>.imp lt_of_not_ge le_of_not_gt)
      obtain ⟨k,first,last⟩ := h
      have ki := first.2 (show i ∈ {r | 2 < r ∧ Nat.primeCounting r ≤ zeroDigitCount b r}
        from ⟨ii,li.le⟩)
      have jk := last.2 (show j ∈ {r | zeroDigitCount b r ≤ Nat.primeCounting r} from uj.le)
      omega) rare
  exact result

end OMA.R_oeis_a306526_R2
