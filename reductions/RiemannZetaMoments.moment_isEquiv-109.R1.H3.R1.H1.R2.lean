import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1
import Mathlib.Tactic.Ring

/-! The stationary arithmetic splits into the two positive hyperbola axes,
their common zero-frequency overlap, and the centered signed kernel. -/
-- Credit: @zainhash

open Complex Filter Real MeasureTheory Set RiemannZetaMoments
open scoped Classical Topology ComplexConjugate Nat
open Finset

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1_H1_R2

noncomputable section

private theorem hyperbola_partition (n : ℕ) :
    (∑ p ∈ n.divisorsAntidiagonal,
      (2:ℝ)*(if p.1 < p.2 then 1 else if p.1=p.2 then 1/2 else 0)) = n.divisors.card := by
  let f (d u : ℕ) : ℝ := if d < u then 1 else if d=u then 1/2 else 0
  have hSym (d u : ℕ) : f d u+f u d=1 := by
    rcases lt_trichotomy d u with h|rfl|h
    · simp [f,h,h.le,ne_of_gt h]
    · norm_num [f]
    · simp [f,h,h.le,ne_of_gt h]
  have hswap : (∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2) =
      ∑ p ∈ n.divisorsAntidiagonal, f p.2 p.1 := by
    calc
      _ = ∑ p ∈ (n.divisorsAntidiagonal.map (Equiv.prodComm _ _).toEmbedding), f p.1 p.2 := by
        rw [Nat.map_swap_divisorsAntidiagonal]
      _ = _ := by rw [Finset.sum_map]; rfl
  change (∑ p ∈ n.divisorsAntidiagonal, 2*f p.1 p.2) = _
  rw [← Finset.mul_sum,two_mul]
  conv_lhs => lhs; rw [hswap]
  rw [← Finset.sum_add_distrib]
  simp_rw [hSym]
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,← Nat.map_div_right_divisors,Finset.card_map]

private theorem exact_term (θ D : ℕ → ℕ → ℝ)
    (hθ : ∀ n : ℕ, (∑ p ∈ n.divisorsAntidiagonal, θ p.1 p.2) = n.divisors.card)
    (c a b : ℕ) :
    let E (K : ℕ → ℕ → ℕ → ℕ → ℝ) :=
      ∑ p ∈ a.divisorsAntidiagonal, ∑ q ∈ b.divisorsAntidiagonal, θ p.1 p.2*θ q.1 q.2*K p.1 q.1 p.2 q.2
    let phase (d e u v : ℕ) := Real.cos ((2*π)*((d*u:ℕ):ℝ)*((e*v:ℕ):ℝ)/c)
    let A (a b : ℕ) := (b.divisors.card:ℝ)*∑ p ∈ a.divisorsAntidiagonal, θ p.1 p.2*D c (p.1*b)
    let Z (d e : ℕ) := (Nat.gcd c (d*e):ℝ)/c
    (a.divisors.card:ℝ)*(b.divisors.card:ℝ)*Real.cos ((2*π)*a*b/c) =
      (A a b+A b a) -
      E (fun d e _ _ => Z d e) +
      E (fun d e u v => phase d e u v - D c (d*e*u) - D c (d*e*v) + Z d e) := by
  intro E phase A Z
  have hp : E phase = (a.divisors.card:ℝ)*(b.divisors.card:ℝ)*Real.cos ((2*π)*a*b/c) := by
    unfold E phase
    calc
      _ = ∑ p ∈ a.divisorsAntidiagonal, ∑ q ∈ b.divisorsAntidiagonal,
          θ p.1 p.2*θ q.1 q.2*Real.cos ((2*π)*a*b/c) := by
        apply Finset.sum_congr rfl
        intro p hP
        apply Finset.sum_congr rfl
        intro q hQ
        rw [(Nat.mem_divisorsAntidiagonal.mp hP).1,(Nat.mem_divisorsAntidiagonal.mp hQ).1]
      _ = _ := by
        have hrow (p : ℕ × ℕ) :
            (∑ q ∈ b.divisorsAntidiagonal, θ p.1 p.2*θ q.1 q.2*Real.cos ((2*π)*a*b/c)) =
            θ p.1 p.2*(b.divisors.card:ℝ)*Real.cos ((2*π)*a*b/c) := by
          rw [← Finset.sum_mul,← Finset.mul_sum,hθ]
        simp_rw [hrow]
        rw [← Finset.sum_mul,← Finset.sum_mul,hθ]
  have hright : E (fun d e _ v => D c (d*e*v)) = A a b := by
    unfold E A
    rw [← hθ b,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    dsimp only
    rw [mul_assoc p.1 q.1 q.2,(Nat.mem_divisorsAntidiagonal.mp hq).1]
    ring
  have hleft : E (fun d e u _ => D c (d*e*u)) = A b a := by
    unfold E A
    rw [Finset.sum_comm,← hθ a,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp'
    dsimp only
    rw [mul_comm p.1 q.1,mul_assoc q.1 p.1 p.2,(Nat.mem_divisorsAntidiagonal.mp hp').1]
    ring
  rw [← hp,← hleft,← hright]
  simp only [E,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

private theorem cancel_stationary (S : Finset (ℕ × ℕ × ℕ)) (wt : ℕ → ℝ)
    (θ D : ℕ → ℕ → ℝ)
    (hθ : ∀ n : ℕ, (∑ p ∈ n.divisorsAntidiagonal, θ p.1 p.2) = n.divisors.card)
    (I₀ : ℝ) :
    let P (c a b : ℕ) := (a.divisors.card:ℝ)*(b.divisors.card:ℝ)*Real.cos ((2*π)*a*b/c)
    let A (c a b : ℕ) := (b.divisors.card:ℝ)*∑ p ∈ a.divisorsAntidiagonal, θ p.1 p.2*D c (p.1*b)
    let Z (c a b : ℕ) := ∑ p ∈ a.divisorsAntidiagonal, ∑ q ∈ b.divisorsAntidiagonal,
      θ p.1 p.2*θ q.1 q.2*((Nat.gcd c (p.1*q.1):ℝ)/c)
    let R (c a b : ℕ) := ∑ p ∈ a.divisorsAntidiagonal, ∑ q ∈ b.divisorsAntidiagonal,
      θ p.1 p.2*θ q.1 q.2*
      (Real.cos ((2*π)*((p.1*p.2:ℕ):ℝ)*((q.1*q.2:ℕ):ℝ)/c) -
        D c (p.1*q.1*p.2) - D c (p.1*q.1*q.2) + (Nat.gcd c (p.1*q.1):ℝ)/c)
    I₀ - (∑ x ∈ S, wt x.1*P x.1 x.2.1 x.2.2) +
      (∑ x ∈ S, wt x.1*R x.1 x.2.1 x.2.2) +
      (∑ x ∈ S, wt x.1*(A x.1 x.2.1 x.2.2+A x.1 x.2.2 x.2.1)) -
      (∑ x ∈ S, wt x.1*Z x.1 x.2.1 x.2.2) = I₀ := by
  intro P A Z R
  have h (x : ℕ × ℕ × ℕ) :
      P x.1 x.2.1 x.2.2 =
        (A x.1 x.2.1 x.2.2+A x.1 x.2.2 x.2.1)-Z x.1 x.2.1 x.2.2+R x.1 x.2.1 x.2.2 :=
    exact_term θ D hθ x.1 x.2.1 x.2.2
  simp_rw [h,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  let X (x : ℕ × ℕ × ℕ) := wt x.1*A x.1 x.2.1 x.2.2
  let Y (x : ℕ × ℕ × ℕ) := wt x.1*A x.1 x.2.2 x.2.1
  have hS : (∑ x ∈ S, wt x.1*(A x.1 x.2.1 x.2.2+A x.1 x.2.2 x.2.1)) =
      (∑ x ∈ S, X x)+(∑ x ∈ S, Y x) := by
    calc
      _ = ∑ x ∈ S, (X x+Y x) := by
        apply Finset.sum_congr rfl
        intro x _
        exact mul_add _ _ _
      _ = _ := Finset.sum_add_distrib
  rw [hS]
  ring

/- Transfer from the exact rotating integral to the signed stationary sum. -/
def H1 : Prop :=
  let line (t : ℝ) : ℂ := (1/2 : ℂ) + I*t
  let rot (t : ℝ) : ℂ := Gammaℝ (line t) / conj (Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cut (t : ℝ) : ℕ := ⌊t/(2*π)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))
  let top (x : (ℕ × ℕ × ℕ)) : ℕ := max x.1 (max x.2.1 x.2.2)
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ := ((top x + 1 : ℕ) : ℝ) * (2*π)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rot t * coef x.1 t * coef x.2.1 t * conj (coef x.2.2 t)).re
  let contribution (T : ℝ) (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ∫ t in (Ici (entry x) ∩ Ioc 0 T), term x t
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*π) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let scale (T : ℝ) : ℝ := (T * Real.log T ^ 9) * (arithmeticFactor 3 / 9!)
  let saddleBox (T : ℝ) : Finset (ℕ × ℕ × ℕ) :=
    let S := Finset.Icc 1 ⌊T/(2*π)⌋₊
    (S ×ˢ (S ×ˢ S)).filter (fun x => x.1 ≤ x.2.1 ∧ x.1 ≤ x.2.2 ∧
      (2*π)*((x.2.1*x.2.2:ℕ):ℝ) ≤ T*x.1)
  let wt (c : ℕ) : ℝ := (2*π)*(c.divisors.card:ℝ)/c
  let sta (T : ℝ) : ℝ := ∑ x ∈ saddleBox T,
    wt x.1 * ((x.2.1.divisors.card:ℝ)*(x.2.2.divisors.card:ℝ)*
      Real.cos ((2*π)*x.2.1*x.2.2/x.1))
  Tendsto (fun T => ((∑ x ∈ (box (cut T)).filter (inside T), contribution T x)-sta T)/scale T)
    atTop (𝓝 0)

/- Cancellation for the centered kernel, whose complete means in either coordinate vanish. -/
def H2 : Prop :=
  let θ (d u : ℕ) : ℝ := 2*(if d < u then 1 else if d = u then 1/2 else 0)
  let D (c n : ℕ) : ℝ := if c ∣ n then 1 else 0
  let box (T : ℝ) : Finset (ℕ × ℕ × ℕ) :=
    let S := Finset.Icc 1 ⌊T/(2*π)⌋₊
    (S ×ˢ (S ×ˢ S)).filter (fun x => x.1 ≤ x.2.1 ∧ x.1 ≤ x.2.2 ∧
      (2*π)*((x.2.1*x.2.2:ℕ):ℝ) ≤ T*x.1)
  let wt (c : ℕ) : ℝ := (2*π)*(c.divisors.card:ℝ)/c
  let scale (T : ℝ) := (T * Real.log T ^ 9) * (arithmeticFactor 3 / 9!)
  let rem (c a b : ℕ) : ℝ :=
    ∑ p ∈ a.divisorsAntidiagonal, ∑ q ∈ b.divisorsAntidiagonal,
      (θ p.1 p.2)*(θ q.1 q.2)*
      (Real.cos ((2*π)*((p.1*p.2:ℕ):ℝ)*((q.1*q.2:ℕ):ℝ)/c) -
        D c (p.1*q.1*p.2) - D c (p.1*q.1*q.2) + (Nat.gcd c (p.1*q.1):ℝ)/c)
  Tendsto (fun T => (∑ x ∈ box T, wt x.1 * rem x.1 x.2.1 x.2.2)/scale T) atTop (𝓝 0)

/- The two positive one-sided hyperbola axes. -/
def H3 : Prop :=
  let θ (d u : ℕ) : ℝ := 2*(if d < u then 1 else if d = u then 1/2 else 0)
  let D (c n : ℕ) : ℝ := if c ∣ n then 1 else 0
  let box (T : ℝ) : Finset (ℕ × ℕ × ℕ) :=
    let S := Finset.Icc 1 ⌊T/(2*π)⌋₊
    (S ×ˢ (S ×ˢ S)).filter (fun x => x.1 ≤ x.2.1 ∧ x.1 ≤ x.2.2 ∧
      (2*π)*((x.2.1*x.2.2:ℕ):ℝ) ≤ T*x.1)
  let wt (c : ℕ) : ℝ := (2*π)*(c.divisors.card:ℝ)/c
  let scale (T : ℝ) := (T * Real.log T ^ 9) * (arithmeticFactor 3 / 9!)
  let axis (c a b : ℕ) : ℝ :=
    (b.divisors.card:ℝ) * ∑ p ∈ a.divisorsAntidiagonal, (θ p.1 p.2)*D c (p.1*b)
  Tendsto (fun T => (∑ x ∈ box T, wt x.1 * (axis x.1 x.2.1 x.2.2+axis x.1 x.2.2 x.2.1))/
    scale T) atTop (𝓝 (63/4:ℝ))

/- The intersection of the two complete-mean contributions. -/
def H4 : Prop :=
  let θ (d u : ℕ) : ℝ := 2*(if d < u then 1 else if d = u then 1/2 else 0)
  let box (T : ℝ) : Finset (ℕ × ℕ × ℕ) :=
    let S := Finset.Icc 1 ⌊T/(2*π)⌋₊
    (S ×ˢ (S ×ˢ S)).filter (fun x => x.1 ≤ x.2.1 ∧ x.1 ≤ x.2.2 ∧
      (2*π)*((x.2.1*x.2.2:ℕ):ℝ) ≤ T*x.1)
  let wt (c : ℕ) : ℝ := (2*π)*(c.divisors.card:ℝ)/c
  let scale (T : ℝ) := (T * Real.log T ^ 9) * (arithmeticFactor 3 / 9!)
  let common (c a b : ℕ) : ℝ :=
    ∑ p ∈ a.divisorsAntidiagonal, ∑ q ∈ b.divisorsAntidiagonal,
      (θ p.1 p.2)*(θ q.1 q.2)*((Nat.gcd c (p.1*q.1):ℝ)/c)
  Tendsto (fun T => (∑ x ∈ box T, wt x.1 * common x.1 x.2.1 x.2.2)/scale T) atTop (𝓝 (35/4:ℝ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1.H1 := by
  intro h₁ h₂ h₃ h₄
  unfold H1 at h₁
  unfold H2 at h₂
  unfold H3 at h₃
  unfold H4 at h₄
  dsimp only at h₁ h₂ h₃ h₄
  have h := ((h₁.add h₂).add h₃).sub h₄
  rw [show (0:ℝ)+0+63/4-35/4=7 by norm_num] at h
  unfold OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1.H1
  dsimp only
  apply h.congr
  intro T
  rw [← add_div,← add_div,← sub_div]
  congr 1
  exact cancel_stationary _
    (fun c => (2*π)*(c.divisors.card:ℝ)/c)
    (fun d u => 2*(if d<u then 1 else if d=u then 1/2 else 0))
    (fun c n => if c ∣ n then 1 else 0) hyperbola_partition _

end

end OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1_H1_R2

