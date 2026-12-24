import OMAReductions.R_oeis_a262669_R2_H1_R1_H2_R1

-- A262669, thin strip estimate for oeis-a262669.R2.H1.R1.H2.R1.H2.
-- The arithmetic witnesses in this file are checked by the Lean kernel.

/-! Separate the finite estimates from the geometry of the hyperbolic strip. The weight bound uses first and second differences of nonnegative sequences. Its wheel has period 210. The last hypothesis applies the bounds to Farey charts. -/

namespace OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  let v (g : ℕ) : ℕ := match g with | 1=>210 | 2=>105 | 3=>140 | 5=>168 | 6=>70 | 7=>180 | 10=>84 | 14=>90 | 15=>112 | 21=>120 | 30=>56 | 35=>144 | 42=>60 | 70=>72 | 105=>96 | 210=>48 | _=>0
    let P := ((List.range 1010).filter (fun p => 7 < p && p.gcd (min (p-1) 31).factorial == 1)).toFinset
    let w (j : ℕ) : ℝ := (v (j.gcd 210) : ℝ)/210 -
      (∑ p ∈ P, if j%(2*p)=0 then 1/(2*(p:ℝ)) else if j%(2*p)=p then 1/(p:ℝ) else 0) - 2/1009
    ∀ (N : ℕ) (f : ℕ → ℝ), N ≤ 288288000 → f 0=0 → f 1=0 → f N=0 → f (N+1)=0 →
    (∀ i < N, 0 ≤ f (i+1)) →
    let d (i : ℕ) := f (i+1) - f i
    let x := ∑ i ∈ range N, |d i|
    let y := ∑ i ∈ range N, |d (i+1) - d i|
    let m := (3025/5040 - 2/1009) * ∑ i ∈ range N, f (i+1)
    let s := ∑ i ∈ range N, w (i+1) * f (i+1)
    let A : Fin 4 → ℕ := ![806,1210,2016,2620]
    let B : Fin 4 → ℕ := ![15400,8850,3550,1250]
    m - 3825/10080*x ≤ s ∧ ∀ k : Fin 4,
      m - ((A k:ℝ)/10080*x + (B k:ℝ)/20160*y) ≤ s

def H2 : Prop :=
  let e (g : ℕ) : ℕ := match g with | 1=>105 | 2=>105 | 3=>140 | 5=>168 | 6=>140 | 7=>180 | 10=>168 | 14=>180 | 15=>196 | 21=>240 | 30=>196 | 35=>264 | 42=>240 | 70=>264 | 105=>318 | 210=>318 | _=>0
    let E (j : ℕ) := (e (j.gcd 210) : ℝ)/105 +
      ((j.primeFactors.filter (fun p => 7 < p ∧ p ≤ 16384)).card : ℝ)
    ∀ (X : ℕ) (u v : ℝ) (k : Fin 6), X ≤ 230630400 → u ≤ v →
    let A : Fin 6 → ℕ := ![336,357,378,399,420,473]
    let B : Fin 6 → ℕ := ![1900,1500,1150,860,700,500]
    (∑ i ∈ range X, if u ≤ (i+1:ℕ) ∧ ((i+1:ℕ):ℝ) ≤ v then E (i+1) else 0) ≤
      (A k:ℝ)/105*(v-u) + ((B k:ℝ) + (A k:ℝ))/105

def H3 : Prop :=
  (let v (g : ℕ) : ℕ := match g with | 1=>210 | 2=>105 | 3=>140 | 5=>168 | 6=>70 | 7=>180 | 10=>84 | 14=>90 | 15=>112 | 21=>120 | 30=>56 | 35=>144 | 42=>60 | 70=>72 | 105=>96 | 210=>48 | _=>0
    let P := ((List.range 1010).filter (fun p => 7 < p && p.gcd (min (p-1) 31).factorial == 1)).toFinset
    let w (j : ℕ) : ℝ := (v (j.gcd 210) : ℝ)/210 -
      (∑ p ∈ P, if j%(2*p)=0 then 1/(2*(p:ℝ)) else if j%(2*p)=p then 1/(p:ℝ) else 0) - 2/1009
    ∀ (N : ℕ) (f : ℕ → ℝ), N ≤ 288288000 → f 0=0 → f 1=0 → f N=0 → f (N+1)=0 →
    (∀ i < N, 0 ≤ f (i+1)) →
    let d (i : ℕ) := f (i+1) - f i
    let x := ∑ i ∈ range N, |d i|
    let y := ∑ i ∈ range N, |d (i+1) - d i|
    let m := (3025/5040 - 2/1009) * ∑ i ∈ range N, f (i+1)
    let s := ∑ i ∈ range N, w (i+1) * f (i+1)
    let A : Fin 4 → ℕ := ![806,1210,2016,2620]
    let B : Fin 4 → ℕ := ![15400,8850,3550,1250]
    m - 3825/10080*x ≤ s ∧ ∀ k : Fin 4,
      m - ((A k:ℝ)/10080*x + (B k:ℝ)/20160*y) ≤ s) →
  (let e (g : ℕ) : ℕ := match g with | 1=>105 | 2=>105 | 3=>140 | 5=>168 | 6=>140 | 7=>180 | 10=>168 | 14=>180 | 15=>196 | 21=>240 | 30=>196 | 35=>264 | 42=>240 | 70=>264 | 105=>318 | 210=>318 | _=>0
    let E (j : ℕ) := (e (j.gcd 210) : ℝ)/105 +
      ((j.primeFactors.filter (fun p => 7 < p ∧ p ≤ 16384)).card : ℝ)
    ∀ (X : ℕ) (u v : ℝ) (k : Fin 6), X ≤ 230630400 → u ≤ v →
    let A : Fin 6 → ℕ := ![336,357,378,399,420,473]
    let B : Fin 6 → ℕ := ![1900,1500,1150,860,700,500]
    (∑ i ∈ range X, if u ≤ (i+1:ℕ) ∧ ((i+1:ℕ):ℝ) ≤ v then E (i+1) else 0) ≤
      (A k:ℝ)/105*(v-u) + ((B k:ℝ) + (A k:ℝ))/105) →
  ∀ n s : ℕ, 160000 < n → n ≤ 8000000 →
    3037*n^2 ≤ 10000*s → 10000*s ≤ 3041*n^2 →
    (if n ≤ 750000 then 24500 else if n ≤ 1500000 then 25500 else if n ≤ 2800000 then 27500 else if n ≤ 4100000 then 30000 else if n ≤ 5200000 then 32000 else 0) * n^2 ≤ n.totient^3 →
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

theorem main : H1 → H2 → H3 → OMA.R_oeis_a262669_R2_H1_R1_H2_R1.H2 := by
  intro weights endpoints charts
  exact charts weights endpoints

end OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1
