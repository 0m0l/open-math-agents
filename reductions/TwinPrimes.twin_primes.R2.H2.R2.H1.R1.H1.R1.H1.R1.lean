import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @ZJU-LAPUTA
/-! Combine the nonzero Fourier estimate and its residual with the Cauchy
bound to obtain the signed discrepancy for the rotated boxes. -/
open Finset Filter Real
open scoped BigOperators Classical Topology FourierTransform

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  let P (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
  let R (Y u : ℝ) := Icc 1 ⌊Y^(u-1/1000)⌋₊
  let S (Y u : ℝ) := Icc 1 ⌊Y^(542/1000-u)⌋₊
  let D (Y : ℝ) := (Icc 1 ⌊Y^(541/1000:ℝ)⌋₊).filter (fun d : ℕ => d.Coprime 2)
  let B : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let U (q r p n : ℕ) (b : ℤ) := Int.ModEq q (b*p) 2 ∧ Int.ModEq r (b*n) 2
  let T (M : ℝ) (q r p n : ℕ) :=
    if p.Coprime q ∧ n.Coprime r ∧ Nat.ModEq (q.gcd r) p n then
      if h : ∃ b, U q r p n b ∧ ∀ m, U q r p n m ↔ Int.ModEq (q.lcm r) m b then
        let d : ℝ := q.lcm r
        let x : ℝ := (Classical.choose h : ℤ)
        (∑' k : ℤ, if k=0 then 0 else (M/d) • (𝓕 (fun t : ℝ => (B t:ℂ))) (M/d*k) *
          fourier k ((x/d : ℝ) : UnitAddCircle)).re
      else 0
    else 0
  let A (Y u M : ℝ) (g : ArithmeticFunction ℂ)
      (keep : ℕ → ℕ → ℕ → Prop) :=
    (∑ q ∈ R Y u, ∑ r ∈ S Y u, ∑ s ∈ S Y u,
      if q*r∈D Y ∧ q*s∈D Y ∧ keep q r s then (q:ℂ)*(g r*star (g s))*
        ((∑ p ∈ P (Y^u), ∑ n ∈ P (Y^u), T M (q*r) (q*s) p n):ℂ)
      else 0).re
  let bound (k : ℕ) (F : ℝ → ℝ → ((ℕ → ℕ → ℕ → Prop) → ℝ) → Prop) :=
    ∃ C ≥ (0:ℝ), ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 39/100≤u → u≤455/1000 →
      let M := Y^(1-u)
      ∀ g : ArithmeticFunction ℂ, (∀ r : ℕ, Y^(542/1000-u)<r → g r=0) → (∀ r : ℕ, ‖g r‖≤1) →
        F Y u (fun K => A Y u M g K + A Y u (2*M) g K - C*Y^(1+u)/(log Y)^k)
  (
    bound 70 fun Y u E =>
      ∀ i ∈ range (Nat.log2 ⌊Y^(u-1/1000)⌋₊+1), ∀ j ∈ range (Nat.log2 ⌊Y^(542/1000-u)⌋₊+1),
        E (fun q r s => q∈(R Y u).filter (fun x => Nat.log2 x=i) ∧ Nat.log2 r=j ∧ Nat.log2 s=j) ≤ 0
  ) →
  (
    ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ x^(1/3:ℝ) → ∀ a : (ZMod q)ˣ,
        |({p : ℕ | p.Prime ∧ (p : ZMod q) = (a : ZMod q) ∧ p ≤ x}.ncard : ℝ) -
          (Nat.primeCounting ⌊x⌋₊ : ℝ)/q.totient| ≤ C*x/(log x)^A
  ) →
  bound 62 fun _ _ E => E (fun _ _ _ => True) ≤ 0

def H2 : Prop :=
  (
    ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ x^(1/3:ℝ) → ∀ a : (ZMod q)ˣ,
        |({p : ℕ | p.Prime ∧ (p : ZMod q) = (a : ZMod q) ∧ p ≤ x}.ncard : ℝ) -
          (Nat.primeCounting ⌊x⌋₊ : ℝ)/q.totient| ≤ C*x/(log x)^A
  ) → (
    let P (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
    let R (Y u : ℝ) := Icc 1 ⌊Y^(u-1/1000)⌋₊
    let S (Y u : ℝ) := Icc 1 ⌊Y^(542/1000-u)⌋₊
    let D (Y : ℝ) := (Icc 1 ⌊Y^(541/1000:ℝ)⌋₊).filter (fun d : ℕ => d.Coprime 2)
    let B : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
    let U (q r p n : ℕ) (b : ℤ) := Int.ModEq q (b*p) 2 ∧ Int.ModEq r (b*n) 2
    let T (M : ℝ) (q r p n : ℕ) :=
      if p.Coprime q ∧ n.Coprime r ∧ Nat.ModEq (q.gcd r) p n then
        if h : ∃ b, U q r p n b ∧ ∀ m, U q r p n m ↔ Int.ModEq (q.lcm r) m b then
          let d : ℝ := q.lcm r
          let x : ℝ := (Classical.choose h : ℤ)
          (∑' k : ℤ, if k=0 then 0 else (M/d) • (𝓕 (fun t : ℝ => (B t:ℂ))) (M/d*k) *
            fourier k ((x/d : ℝ) : UnitAddCircle)).re
        else 0
      else 0
    let A (Y u M : ℝ) (g : ArithmeticFunction ℂ) :=
      (∑ q ∈ R Y u, ∑ r ∈ S Y u, ∑ s ∈ S Y u,
        if q*r∈D Y ∧ q*s∈D Y then (q:ℂ)*(g r*star (g s))*
          ((∑ p ∈ P (Y^u), ∑ n ∈ P (Y^u), T M (q*r) (q*s) p n):ℂ)
        else 0).re
    let δ (d t : ℕ) : ℝ := (if t%d=2%d then 1 else 0) - (if t.Coprime d then 1 else 0)/(d.totient:ℝ)
    let E (Y u M : ℝ) (g : ArithmeticFunction ℂ) :=
      ∑ q ∈ R Y u, (q:ℝ)*∑ m ∈ Icc 0 ⌈3*M⌉₊, B ((m:ℝ)/M)*
        ‖∑ p ∈ P (Y^u), ∑ r ∈ S Y u, if q*r∈D Y then g r*(δ (q*r) (m*p):ℂ) else 0‖^2
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 39/100≤u → u≤455/1000 →
      let M := Y^(1-u)
      ∀ g : ArithmeticFunction ℂ, (∀ r : ℕ, Y^(542/1000-u)<r → g r=0) → (∀ r : ℕ, ‖g r‖≤1) →
        E Y u M g + E Y u (2*M) g ≤ A Y u M g + A Y u (2*M) g + C*Y^(1+u)/(log Y)^62
  )

def H3 : Prop :=
  (
   let P (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
   let D (Y : ℝ) := (Icc 1 ⌊Y^(541/1000:ℝ)⌋₊).filter (fun d : ℕ => d.Coprime 2)
   let one (Q : ℝ) (g : ArithmeticFunction ℂ) :=
     (∀ n : ℕ, Q<n → g n=0) ∧ (∀ n : ℕ, ‖g n‖≤1)
   let δ (d t : ℕ) : ℝ := (if t%d=2%d then 1 else 0) - (if t.Coprime d then 1 else 0)/(d.totient:ℝ)
   let B : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
   let E (Y u R S M : ℝ) (g : ArithmeticFunction ℂ) : ℝ :=
     ∑ q ∈ Icc 1 ⌊R⌋₊, (q:ℝ) * ∑ m ∈ Icc 0 ⌈3*M⌉₊, B ((m:ℝ)/M) *
       ‖∑ n ∈ P (Y^u), ∑ r ∈ Icc 1 ⌊S⌋₊,
         if q*r∈D Y then g r*(δ (q*r) (m*n):ℂ) else 0‖^2
   let box (Y u a v : ℝ) := (P (Y^u)).product ((P (Y^a)).product (P (Y^v)))
   let tprod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
   let err (Y u a v : ℝ) (d : ℕ) : ℂ :=
     (((box Y u a v).filter (fun t => tprod t%d=2%d)).card:ℂ) -
     (((box Y u a v).filter (fun t => (tprod t).Coprime d)).card:ℂ)/(d.totient:ℂ)
   ∀ Y u a v R S : ℝ, 0<Y → u+a+v=1 → 1≤R →
     let M := Y^(a+v)
     ∀ f g : ArithmeticFunction ℂ, one R f → one S g →
       ‖∑ d ∈ D Y, (f*g) d*err Y u a v d‖^2 ≤
         16*(1+log R)*Y^(1-u)*(E Y u R S M g + E Y u R S (2*M) g)
  ) ∧ (
   ∀ e > (0:ℝ), ∃ c > 0,
     ∀ q [NeZero q] (χ : DirichletCharacter ℂ q), χ^2=1 → χ≠1 →
       ∀ t : ℝ, 1-c*(q:ℝ)^(-e)<t → χ.LFunction t≠0
  ) ∧ (
   let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
   let V (z : ℝ) := ∏ p ∈ ps z, (1-1/((p:ℝ)-1))
   ∃ τ : ℝ, 0<τ ∧ ∀ᶠ Y : ℝ in atTop,
     V (sqrt (Y^(541/1000:ℝ)))*(exp eulerMascheroniConstant+τ) ≤
       (4*(6603/10000:ℝ)/(541/1000)+1/10000)/log Y
  ) ∧ (
   let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
   let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
   ∀ η ε : ℝ, 0<η → 0<ε → ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ,
     η≤a → η≤b → η≤c → a+b+c=1 →
     ((box Y a b c).card : ℝ) ≤ (1+ε)*Y/((a*log Y)*(b*log Y)*(c*log Y))
  )

def H4 : Prop :=
  let P (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
  let R (Y u : ℝ) := Icc 1 ⌊Y^(u-1/1000)⌋₊
  let S (Y u : ℝ) := Icc 1 ⌊Y^(542/1000-u)⌋₊
  let D (Y : ℝ) := (Icc 1 ⌊Y^(541/1000:ℝ)⌋₊).filter (fun d : ℕ => d.Coprime 2)
  let B : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let U (q r p n : ℕ) (b : ℤ) := Int.ModEq q (b*p) 2 ∧ Int.ModEq r (b*n) 2
  let T (M : ℝ) (q r p n : ℕ) :=
    if p.Coprime q ∧ n.Coprime r ∧ Nat.ModEq (q.gcd r) p n then
      if h : ∃ b, U q r p n b ∧ ∀ m, U q r p n m ↔ Int.ModEq (q.lcm r) m b then
        let d : ℝ := q.lcm r
        let x : ℝ := (Classical.choose h : ℤ)
        (∑' k : ℤ, if k=0 then 0 else (M/d) • (𝓕 (fun t : ℝ => (B t:ℂ))) (M/d*k) *
          fourier k ((x/d : ℝ) : UnitAddCircle)).re
      else 0
    else 0
  let A (Y u M : ℝ) (g : ArithmeticFunction ℂ)
      (keep : ℕ → ℕ → ℕ → Prop) :=
    (∑ q ∈ R Y u, ∑ r ∈ S Y u, ∑ s ∈ S Y u,
      if q*r∈D Y ∧ q*s∈D Y ∧ keep q r s then (q:ℂ)*(g r*star (g s))*
        ((∑ p ∈ P (Y^u), ∑ n ∈ P (Y^u), T M (q*r) (q*s) p n):ℂ)
      else 0).re
  let bound (k : ℕ) (F : ℝ → ℝ → ((ℕ → ℕ → ℕ → Prop) → ℝ) → Prop) :=
    ∃ C ≥ (0:ℝ), ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 39/100≤u → u≤455/1000 →
      let M := Y^(1-u)
      ∀ g : ArithmeticFunction ℂ, (∀ r : ℕ, Y^(542/1000-u)<r → g r=0) → (∀ r : ℕ, ‖g r‖≤1) →
        F Y u (fun K => A Y u M g K + A Y u (2*M) g K - C*Y^(1+u)/(log Y)^k)
  bound 70 fun Y u E =>
    ∀ i ∈ range (Nat.log2 ⌊Y^(u-1/1000)⌋₊+1), ∀ j ∈ range (Nat.log2 ⌊Y^(542/1000-u)⌋₊+1),
      E (fun q r s => q∈(R Y u).filter (fun x => Nat.log2 x=i) ∧ Nat.log2 r=j ∧ Nat.log2 s=j) ≤ 0

section

private theorem totalEnergy
    (nonzero :
      let P (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
      let R (Y u : ℝ) := Icc 1 ⌊Y^(u-1/1000)⌋₊
      let S (Y u : ℝ) := Icc 1 ⌊Y^(542/1000-u)⌋₊
      let D (Y : ℝ) := (Icc 1 ⌊Y^(541/1000:ℝ)⌋₊).filter (fun d : ℕ => d.Coprime 2)
      let B : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
      let U (q r p n : ℕ) (b : ℤ) := Int.ModEq q (b*p) 2 ∧ Int.ModEq r (b*n) 2
      let T (M : ℝ) (q r p n : ℕ) :=
        if p.Coprime q ∧ n.Coprime r ∧ Nat.ModEq (q.gcd r) p n then
          if h : ∃ b, U q r p n b ∧ ∀ m, U q r p n m ↔ Int.ModEq (q.lcm r) m b then
            let d : ℝ := q.lcm r
            let x : ℝ := (Classical.choose h : ℤ)
            (∑' k : ℤ, if k=0 then 0 else (M/d) • (𝓕 (fun t : ℝ => (B t:ℂ))) (M/d*k) *
              fourier k ((x/d : ℝ) : UnitAddCircle)).re
          else 0
        else 0
      let A (Y u M : ℝ) (g : ArithmeticFunction ℂ) :=
        (∑ q ∈ R Y u, ∑ r ∈ S Y u, ∑ s ∈ S Y u,
          if q*r∈D Y ∧ q*s∈D Y then (q:ℂ)*(g r*star (g s))*
            ((∑ p ∈ P (Y^u), ∑ n ∈ P (Y^u), T M (q*r) (q*s) p n):ℂ)
          else 0).re
      ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 39/100≤u → u≤455/1000 →
        let M := Y^(1-u)
        ∀ g : ArithmeticFunction ℂ, (∀ r : ℕ, Y^(542/1000-u)<r → g r=0) → (∀ r : ℕ, ‖g r‖≤1) →
          A Y u M g + A Y u (2*M) g ≤ C*Y^(1+u)/(log Y)^62)
    (residual :
      let P (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
      let R (Y u : ℝ) := Icc 1 ⌊Y^(u-1/1000)⌋₊
      let S (Y u : ℝ) := Icc 1 ⌊Y^(542/1000-u)⌋₊
      let D (Y : ℝ) := (Icc 1 ⌊Y^(541/1000:ℝ)⌋₊).filter (fun d : ℕ => d.Coprime 2)
      let B : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
      let U (q r p n : ℕ) (b : ℤ) := Int.ModEq q (b*p) 2 ∧ Int.ModEq r (b*n) 2
      let T (M : ℝ) (q r p n : ℕ) :=
        if p.Coprime q ∧ n.Coprime r ∧ Nat.ModEq (q.gcd r) p n then
          if h : ∃ b, U q r p n b ∧ ∀ m, U q r p n m ↔ Int.ModEq (q.lcm r) m b then
            let d : ℝ := q.lcm r
            let x : ℝ := (Classical.choose h : ℤ)
            (∑' k : ℤ, if k=0 then 0 else (M/d) • (𝓕 (fun t : ℝ => (B t:ℂ))) (M/d*k) *
              fourier k ((x/d : ℝ) : UnitAddCircle)).re
          else 0
        else 0
      let A (Y u M : ℝ) (g : ArithmeticFunction ℂ) :=
        (∑ q ∈ R Y u, ∑ r ∈ S Y u, ∑ s ∈ S Y u,
          if q*r∈D Y ∧ q*s∈D Y then (q:ℂ)*(g r*star (g s))*
            ((∑ p ∈ P (Y^u), ∑ n ∈ P (Y^u), T M (q*r) (q*s) p n):ℂ)
          else 0).re
      let δ (d t : ℕ) : ℝ := (if t%d=2%d then 1 else 0) - (if t.Coprime d then 1 else 0)/(d.totient:ℝ)
      let E (Y u M : ℝ) (g : ArithmeticFunction ℂ) :=
        ∑ q ∈ R Y u, (q:ℝ)*∑ m ∈ Icc 0 ⌈3*M⌉₊, B ((m:ℝ)/M)*
          ‖∑ p ∈ P (Y^u), ∑ r ∈ S Y u, if q*r∈D Y then g r*(δ (q*r) (m*p):ℂ) else 0‖^2
      ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 39/100≤u → u≤455/1000 →
        let M := Y^(1-u)
        ∀ g : ArithmeticFunction ℂ, (∀ r : ℕ, Y^(542/1000-u)<r → g r=0) → (∀ r : ℕ, ‖g r‖≤1) →
          E Y u M g + E Y u (2*M) g ≤ A Y u M g + A Y u (2*M) g + C*Y^(1+u)/(log Y)^62)
    :
      let P (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
      let D (Y : ℝ) := (Icc 1 ⌊Y^(541/1000:ℝ)⌋₊).filter (fun d : ℕ => d.Coprime 2)
      let one (Q : ℝ) (g : ArithmeticFunction ℂ) :=
        (∀ n : ℕ, Q<n → g n=0) ∧ (∀ n : ℕ, ‖g n‖≤1)
      let δ (d t : ℕ) : ℝ := (if t%d=2%d then 1 else 0) - (if t.Coprime d then 1 else 0)/(d.totient:ℝ)
      let B : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
      let E (Y u R S M : ℝ) (g : ArithmeticFunction ℂ) : ℝ :=
        ∑ q ∈ Icc 1 ⌊R⌋₊, (q:ℝ) * ∑ m ∈ Icc 0 ⌈3*M⌉₊, B ((m:ℝ)/M) *
          ‖∑ n ∈ P (Y^u), ∑ r ∈ Icc 1 ⌊S⌋₊,
            if q*r∈D Y then g r*(δ (q*r) (m*n):ℂ) else 0‖^2
      ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a u v : ℝ,
        9/100≤a → a≤21/100 → 39/100≤u → u≤v → u+a+v=1 →
        let R := Y^(u-1/1000)
        let S := Y^(542/1000-u)
        let M := Y^(a+v)
        ∀ g : ArithmeticFunction ℂ, one S g →
          E Y u R S M g + E Y u R S (2*M) g ≤ C*Y^(1+u)/(log Y)^62 := by
  obtain ⟨C,hC,hN⟩ := nonzero
  obtain ⟨K,hK,hE⟩ := residual
  refine ⟨C+K,by positivity,?_⟩
  filter_upwards [hN,hE] with Y hn he
  intro a u v ha hA hu huv hsum
  dsimp only
  intro g hg
  have hU : u≤455/1000 := by linarith
  have hn' := hn u hu hU g hg.1 hg.2
  have he' := he u hu hU g hg.1 hg.2
  have huv' : a+v=1-u := by linarith
  rw [huv']
  have hsum' := add_le_add hn' (le_refl (K*Y^(1+u)/(log Y)^62))
  exact (he'.trans hsum').trans_eq (by ring)

private theorem signedDiscrepancy
    (energy :
      let P (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
      let D (Y : ℝ) := (Icc 1 ⌊Y^(541/1000:ℝ)⌋₊).filter (fun d : ℕ => d.Coprime 2)
      let one (Q : ℝ) (g : ArithmeticFunction ℂ) :=
        (∀ n : ℕ, Q<n → g n=0) ∧ (∀ n : ℕ, ‖g n‖≤1)
      let δ (d t : ℕ) : ℝ := (if t%d=2%d then 1 else 0) - (if t.Coprime d then 1 else 0)/(d.totient:ℝ)
      let B : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
      let E (Y u R S M : ℝ) (g : ArithmeticFunction ℂ) : ℝ :=
        ∑ q ∈ Icc 1 ⌊R⌋₊, (q:ℝ) * ∑ m ∈ Icc 0 ⌈3*M⌉₊, B ((m:ℝ)/M) *
          ‖∑ n ∈ P (Y^u), ∑ r ∈ Icc 1 ⌊S⌋₊,
            if q*r∈D Y then g r*(δ (q*r) (m*n):ℂ) else 0‖^2
      ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a u v : ℝ,
        9/100≤a → a≤21/100 → 39/100≤u → u≤v → u+a+v=1 →
        let R := Y^(u-1/1000)
        let S := Y^(542/1000-u)
        let M := Y^(a+v)
        ∀ g : ArithmeticFunction ℂ, one S g →
          E Y u R S M g + E Y u R S (2*M) g ≤ C*Y^(1+u)/(log Y)^62)
    (cauchy :
      let P (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
      let D (Y : ℝ) := (Icc 1 ⌊Y^(541/1000:ℝ)⌋₊).filter (fun d : ℕ => d.Coprime 2)
      let one (Q : ℝ) (g : ArithmeticFunction ℂ) :=
        (∀ n : ℕ, Q<n → g n=0) ∧ (∀ n : ℕ, ‖g n‖≤1)
      let δ (d t : ℕ) : ℝ := (if t%d=2%d then 1 else 0) - (if t.Coprime d then 1 else 0)/(d.totient:ℝ)
      let B : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
      let E (Y u R S M : ℝ) (g : ArithmeticFunction ℂ) : ℝ :=
        ∑ q ∈ Icc 1 ⌊R⌋₊, (q:ℝ) * ∑ m ∈ Icc 0 ⌈3*M⌉₊, B ((m:ℝ)/M) *
          ‖∑ n ∈ P (Y^u), ∑ r ∈ Icc 1 ⌊S⌋₊,
            if q*r∈D Y then g r*(δ (q*r) (m*n):ℂ) else 0‖^2
      let box (Y u a v : ℝ) := (P (Y^u)).product ((P (Y^a)).product (P (Y^v)))
      let tprod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
      let err (Y u a v : ℝ) (d : ℕ) : ℂ :=
        (((box Y u a v).filter (fun t => tprod t%d=2%d)).card:ℂ) -
        (((box Y u a v).filter (fun t => (tprod t).Coprime d)).card:ℂ)/(d.totient:ℂ)
      ∀ Y u a v R S : ℝ, 0<Y → u+a+v=1 → 1≤R →
        let M := Y^(a+v)
        ∀ f g : ArithmeticFunction ℂ, one R f → one S g →
          ‖∑ d ∈ D Y, (f*g) d*err Y u a v d‖^2 ≤
            16*(1+log R)*Y^(1-u)*(E Y u R S M g + E Y u R S (2*M) g))
    :
      let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
      let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
      let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
      let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
      let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
        (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
        (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
      let one (Q : ℝ) (w : ArithmeticFunction ℂ) :=
        (∀ n : ℕ, Q<n → w n=0) ∧ (∀ n : ℕ, ‖w n‖≤1)
      ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a u v : ℝ,
        9/100≤a → a≤21/100 → 39/100≤u → u≤v → u+a+v=1 →
        ∀ f g : ArithmeticFunction ℂ, one (Y^(u-1/1000)) f → one (Y^(542/1000-u)) g →
          ‖∑ d ∈ mods (Y^(541/1000:ℝ)), (f*g) d * err Y u a v d‖ ≤ C*Y/(log Y)^30 := by
  obtain ⟨C,hC,henergy⟩ := energy
  refine ⟨8*sqrt C,by positivity,?_⟩
  filter_upwards [henergy,eventually_ge_atTop (exp 1)] with Y he hY
  intro a u v ha hA hu huv hsum f g hf hg
  let R := Y^(u-1/1000)
  let S := Y^(542/1000-u)
  have hY1 : 1<Y := (one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hY0 := zero_lt_one.trans hY1
  have hlog : 0<log Y := log_pos hY1
  have hlog1 : 1≤log Y := by simpa only [log_exp] using log_le_log (exp_pos 1) hY
  have hu' : u≤455/1000 := by linarith
  have hR : 1≤R := one_le_rpow hY1.le (by linarith)
  have hlogR : log R ≤ log Y := by
    dsimp only [R]
    rw [log_rpow hY0]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show u-1/1000≤1 by linarith) hlog.le
  have hharm : 1+log R ≤ 4*(log Y)^2 := by
    nlinarith [sq_nonneg (log Y-1)]
  have hpower : Y^(1-u)*Y^(1+u)=Y^2 := by
    rw [← rpow_add hY0,show (1-u)+(1+u)=(2:ℝ) by ring,rpow_two]
  have hpay : (1+log R)/(log Y)^62 ≤ 4/(log Y)^60 := by
    apply (div_le_div_iff₀ (pow_pos hlog 62) (pow_pos hlog 60)).mpr
    rw [show (62:ℕ)=60+2 by norm_num,pow_add]
    nlinarith [mul_le_mul_of_nonneg_right hharm (pow_nonneg hlog.le 60)]
  have h₁ := he a u v ha hA hu huv hsum g hg
  have h₂ := cauchy Y u a v R S hY0 hsum hR f g hf hg
  have hcoef : 0≤16*(1+log R)*Y^(1-u) := by
    have := log_nonneg hR
    positivity
  apply le_of_sq_le_sq _ (by positivity : 0≤8*sqrt C*Y/(log Y)^30)
  calc
    _ ≤ 16*(1+log R)*Y^(1-u)*(C*Y^(1+u)/(log Y)^62) :=
      h₂.trans (mul_le_mul_of_nonneg_left h₁ hcoef)
    _ = 16*C*(Y^(1-u)*Y^(1+u))*((1+log R)/(log Y)^62) := by ring
    _ = 16*C*Y^2*((1+log R)/(log Y)^62) := by rw [hpower]
    _ ≤ 16*C*Y^2*(4/(log Y)^60) := mul_le_mul_of_nonneg_left hpay (by positivity)
    _ = (8*sqrt C*Y/(log Y)^30)^2 := by
      simp only [div_pow,mul_pow,Real.sq_sqrt hC]
      ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro hNonzero hResidual support hCells
  obtain ⟨hCauchy,hSiegel,hEuler,hDensity⟩ := support
  refine ⟨?_,hSiegel,hEuler,hDensity⟩
  intro hEndpoint
  have hSigned :
    let P (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
    let R (Y u : ℝ) := Icc 1 ⌊Y^(u-1/1000)⌋₊
    let S (Y u : ℝ) := Icc 1 ⌊Y^(542/1000-u)⌋₊
    let D (Y : ℝ) := (Icc 1 ⌊Y^(541/1000:ℝ)⌋₊).filter (fun d : ℕ => d.Coprime 2)
    let B : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
    let U (q r p n : ℕ) (b : ℤ) := Int.ModEq q (b*p) 2 ∧ Int.ModEq r (b*n) 2
    let T (M : ℝ) (q r p n : ℕ) :=
      if p.Coprime q ∧ n.Coprime r ∧ Nat.ModEq (q.gcd r) p n then
        if h : ∃ b, U q r p n b ∧ ∀ m, U q r p n m ↔ Int.ModEq (q.lcm r) m b then
          let d : ℝ := q.lcm r
          let x : ℝ := (Classical.choose h : ℤ)
          (∑' k : ℤ, if k=0 then 0 else (M/d) • (𝓕 (fun t : ℝ => (B t:ℂ))) (M/d*k) *
            fourier k ((x/d : ℝ) : UnitAddCircle)).re
        else 0
      else 0
    let A (Y u M : ℝ) (g : ArithmeticFunction ℂ) :=
      (∑ q ∈ R Y u, ∑ r ∈ S Y u, ∑ s ∈ S Y u,
        if q*r∈D Y ∧ q*s∈D Y then (q:ℂ)*(g r*star (g s))*
          ((∑ p ∈ P (Y^u), ∑ n ∈ P (Y^u), T M (q*r) (q*s) p n):ℂ)
        else 0).re
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 39/100≤u → u≤455/1000 →
      let M := Y^(1-u)
      ∀ g : ArithmeticFunction ℂ, (∀ r : ℕ, Y^(542/1000-u)<r → g r=0) → (∀ r : ℕ, ‖g r‖≤1) →
        A Y u M g + A Y u (2*M) g ≤ C*Y^(1+u)/(log Y)^62 := by
    simpa only [and_true, sub_nonpos] using hNonzero hCells hEndpoint
  exact signedDiscrepancy (totalEnergy hSigned (hResidual hEndpoint)) hCauchy

end

end OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H1_R1
