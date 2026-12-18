import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1
import Mathlib.Algebra.Polynomial.Roots

/-! Finite roots of Taylor sections and uniform numerical margins on compact subdisks. -/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R2
open Complex NumberField

/-- Root exclusion for arbitrarily late sections on every compact subdisk yields a
positive diskwise margin that eventually dominates the error on the prescribed mesh. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => (2+w)/(1-w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1-w)^d * ((T w-1)*dedekindZeta K (T w))
    let a := fun i : ℕ => iteratedDeriv i F 0 / i.factorial
    let P := fun n : ℕ => ∑ i ∈ Finset.range ((n+1)^2+2), Polynomial.C (a i)*Polynomial.X^i
    (∀ m L : ℕ, ∃ n ≥ L, P n ≠ 0 ∧ ∀ z ∈ (P n).roots, (m:ℝ)/(m+1) < ‖z‖) →
      ∀ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N,
        let l := (n+1)^2+2
        let D := l*(n+1)
        let B := ∑ i ∈ Finset.range l, ‖a i‖*(i:ℝ)
        1/((n:ℝ)+1) + 2*B/(D:ℝ) < ε ∧
          ∀ w : ℂ, ‖w‖ ≤ (m:ℝ)/(m+1) → ε ≤ ‖(P n).eval w‖

/-- Each fixed subdisk excludes the entire root multiset of arbitrarily late
nonzero Taylor sections. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => (2+w)/(1-w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1-w)^d * ((T w-1)*dedekindZeta K (T w))
    let a := fun i : ℕ => iteratedDeriv i F 0 / i.factorial
    let P := fun n : ℕ => ∑ i ∈ Finset.range ((n+1)^2+2), Polynomial.C (a i)*Polynomial.X^i
    ∀ m L : ℕ, ∃ n ≥ L, P n ≠ 0 ∧ ∀ z ∈ (P n).roots, (m:ℝ)/(m+1) < ‖z‖

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1.H2 := by
  intro hstable hroots K _ _ T d F a m q hq L
  obtain ⟨ε, _, N, hN⟩ := hstable K (hroots K) m
  let n := max L N
  refine ⟨n, le_max_left L N, ?_⟩
  dsimp only
  intro j _ k _ _ hr
  let l := (n+1)^2+2
  let D := l*(n+1)
  let v : ℂ := ⟨(j:ℝ)/D,(k:ℝ)/D⟩
  obtain ⟨hcost, hpoly⟩ := hN n (le_max_right L N)
  have h := (hcost.trans_le (hpoly v hr))
  simpa only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] using h

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R2
