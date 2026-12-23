import OMAReductions.R_oeis_a262669_R2_H1_R1_H2_R1

-- A262669, thin strip estimate for oeis-a262669.R2.H1.R1.H2.R1.H1.
-- The arithmetic witnesses in this file are checked by the Lean kernel.

/-! Separate the finite estimates from the geometry of the hyperbolic strip. The weight bound uses first and second differences of nonnegative sequences. Its wheel has period 210. The last hypothesis applies the bounds to Farey charts. -/

namespace OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H1_R1
open Finset

def H1 : Prop :=
  let v (g : ℕ) : ℕ := match g with | 1=>210 | 2=>105 | 3=>140 | 5=>168 | 6=>70 | 7=>180 | 10=>84 | 14=>90 | 15=>112 | 21=>120 | 30=>56 | 35=>144 | 42=>60 | 70=>72 | 105=>96 | 210=>48 | _=>0
    let P := ((List.range 504).filter (fun p => 7 < p && p.gcd (min (p-1) 31).factorial == 1)).toFinset
    let w (j : ℕ) : ℝ := (v (j.gcd 210) : ℝ)/210 -
      (∑ p ∈ P, if j%(2*p)=0 then 1/(2*(p:ℝ)) else if j%(2*p)=p then 1/(p:ℝ) else 0) - 3/503
    ∀ (N : ℕ) (f : ℕ → ℝ), N ≤ 605404800 → f 0=0 → f 1=0 → f N=0 → f (N+1)=0 →
    (∀ i < N, 0 ≤ f (i+1)) →
    let d (i : ℕ) := f (i+1) - f i
    let x := ∑ i ∈ range N, |d i|
    let y := ∑ i ∈ range N, |d (i+1) - d i|
    let m := (3010/5040 - 3/503) * ∑ i ∈ range N, f (i+1)
    let s := ∑ i ∈ range N, w (i+1) * f (i+1)
    let A : Fin 4 → ℕ := ![806,1210,2016,2620]
    let B : Fin 4 → ℕ := ![12250,8050,3050,1150]
    m - 3720/10080*x ≤ s ∧ ∀ k : Fin 4,
      m - ((A k:ℝ)/10080*x + (B k:ℝ)/20160*y) ≤ s

def H2 : Prop :=
  (let v (g : ℕ) : ℕ := match g with | 1=>210 | 2=>105 | 3=>140 | 5=>168 | 6=>70 | 7=>180 | 10=>84 | 14=>90 | 15=>112 | 21=>120 | 30=>56 | 35=>144 | 42=>60 | 70=>72 | 105=>96 | 210=>48 | _=>0
    let P := ((List.range 504).filter (fun p => 7 < p && p.gcd (min (p-1) 31).factorial == 1)).toFinset
    let w (j : ℕ) : ℝ := (v (j.gcd 210) : ℝ)/210 -
      (∑ p ∈ P, if j%(2*p)=0 then 1/(2*(p:ℝ)) else if j%(2*p)=p then 1/(p:ℝ) else 0) - 3/503
    ∀ (N : ℕ) (f : ℕ → ℝ), N ≤ 605404800 → f 0=0 → f 1=0 → f N=0 → f (N+1)=0 →
    (∀ i < N, 0 ≤ f (i+1)) →
    let d (i : ℕ) := f (i+1) - f i
    let x := ∑ i ∈ range N, |d i|
    let y := ∑ i ∈ range N, |d (i+1) - d i|
    let m := (3010/5040 - 3/503) * ∑ i ∈ range N, f (i+1)
    let s := ∑ i ∈ range N, w (i+1) * f (i+1)
    let A : Fin 4 → ℕ := ![806,1210,2016,2620]
    let B : Fin 4 → ℕ := ![12250,8050,3050,1150]
    m - 3720/10080*x ≤ s ∧ ∀ k : Fin 4,
      m - ((A k:ℝ)/10080*x + (B k:ℝ)/20160*y) ≤ s) →
  ∀ n s : ℕ, 8000000 < n → n < 20000000 →
    3037*n^2 ≤ 10000*s → 10000*s ≤ 3041*n^2 →
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

theorem main : H1 → H2 → OMA.R_oeis_a262669_R2_H1_R1_H2_R1.H1 := by
  intro weights charts
  exact charts weights

end OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H1_R1
