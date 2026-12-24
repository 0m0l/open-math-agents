import OMAReductions.R_oeis_a343491_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A343491
Eliminate the two remaining indices after choosing one tetrahedral
summand. For each divisor there is just one square-root test.
The strict cutoff keeps both reconstructed centers positive.
-/
namespace OMA.R_oeis_a343491_R1_H2_R1
open OMA.S_oeis_a343491

def H1 : Prop := ∀ n : ℕ, 17 ≤ n → ∃ c : ℕ, tetra c ≤ n.factorial ∧
  let N := n.factorial - tetra c
  ∃ d ∈ (6*N).divisors, 6*N+d < d^3 ∧
    let D := 4*(6*N/d+1)
    d^2 + 3*(Nat.sqrt ((D-d^2)/3))^2 = D

def H2 : Prop := ∀ N d v : ℕ, d ∣ 6*N → 6*N+d < d^3 →
    d^2 + 3*v^2 = 4*(6*N/d+1) → ∃ a b, N = tetra a + tetra b

lemma scale (t : ℕ) : 6 * tetra t + (t+1) = (t+1)^3 := by
  have h : 6 ∣ t*(t+1)*(t+2) := by
    have hd := Nat.factorial_dvd_ascFactorial t 3
    have he : t.ascFactorial 3 = t*(t+1)*(t+2) := by
      simp [Nat.ascFactorial]
      ring
    rw [he] at hd
    exact hd
  unfold tetra
  rw [Nat.mul_div_cancel' h]
  ring

lemma square_pair : H2 := by
  intro N d v hd cut test
  have prod : d * (6*N/d) = 6*N := Nat.mul_div_cancel' hd
  have fund := congrArg (fun x : ℕ => d*x) test
  have lt : v < d := by
    by_contra! h
    have k := Nat.mul_le_mul_left d (Nat.pow_le_pow_left h 2)
    nlinarith only [k,prod,cut,fund]
  have par : d % 2 = v % 2 := by
    have sq (x : ℕ) : x^2 % 4 = x % 2 := by
      rw [Nat.pow_mod]
      have hx := Nat.mod_lt x (by decide : 0 < 4)
      have t : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      rcases t with t | t | t | t <;> rw [t] <;> norm_num <;> omega
    have pd := sq d
    have pv := sq v
    omega
  let a := (d+v)/2-1
  let b := (d-v)/2-1
  have A : d+v = 2*(a+1) := by unfold a; omega
  have B : d = v+2*(b+1) := by unfold b; omega
  refine ⟨a,b,?_⟩
  have D : d = a+b+2 := by omega
  have V : v+b = a := by omega
  rw [D,← V] at fund prod
  have h := scale a
  rw [← V] at h ⊢
  nlinarith only [prod,fund,h,scale b]

theorem main : H1 → H2 → OMA.R_oeis_a343491_R1.H2 := by
  intro count lift n hn
  obtain ⟨c,hc,d,hd,hlt,h⟩ := count n hn
  obtain ⟨a,b,he⟩ := lift _ d _ (Nat.mem_divisors.mp hd).1 hlt h
  exact ⟨a,b,c,by omega⟩

end OMA.R_oeis_a343491_R1_H2_R1
