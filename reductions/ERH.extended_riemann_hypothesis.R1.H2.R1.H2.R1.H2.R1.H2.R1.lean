import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1

-- Reduction ERH.extended_riemann_hypothesis.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step ERH.extended_riemann_hypothesis.R1.H2.R1.H2.R1.H2.R1.H2

/-!
# Hyperbola rearrangement of the bilinear Dirichlet remainder

Rewrites the truncated bilinear Dirichlet convolution sum `∑_{k ≤ m²} (b_m * b_m * z)(k)` as an
explicit double sum over `1 ≤ x, y ≤ m` weighted by the truncated ideal-norm counting sum up to
`⌊m² / (x y)⌋`. This eliminates the `ArithmeticFunction` convolution algebra from the remaining
analytic estimate `H2`, leaving a direct hyperbola-type sum over pairs of small norms.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset Filter Asymptotics NumberField
open scoped NumberField

/-- Any arithmetic function supported on `[1, m]` satisfies the exact hyperbola rearrangement
for the triple convolution `b * b * z` up to `m²`. -/
def H1 : Prop :=
  ∀ (b z : ArithmeticFunction ℂ) (m : ℕ), (∀ n, m < n → b n = 0) →
    (∑ k ∈ Icc 1 (m ^ 2), (b * b * z) k) =
      ∑ x ∈ Icc 1 m, ∑ y ∈ Icc 1 m, b x * b y * ∑ d ∈ Icc 1 (m ^ 2 / (x * y)), z d

/-- Explicit bilinear hyperbola remainder estimate for the ideal Möbius coefficients `a` and
ideal-norm counts `c` of a number field `K`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let P := {I : Ideal (𝓞 K) // I.IsPrime ∧ I ≠ ⊥}
    let N (S : Finset P) : ℕ := ∏ p ∈ S, Ideal.absNorm p.1
    let a (n : ℕ) : ℂ := ∑' S : N ⁻¹' {n}, (-1 : ℂ) ^ S.1.card
    let c (n : ℕ) : ℂ := (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)
    ∀ r : ℝ, 1 / 2 < r → r < 1 →
      (fun m : ℕ => ∑ x ∈ Icc 1 m, ∑ y ∈ Icc 1 m,
        a x * a y * ∑ d ∈ Icc 1 (m ^ 2 / (x * y)), c d) =O[atTop]
        fun m : ℕ => ((m ^ 2 : ℕ) : ℝ) ^ r

theorem main : H1 → H2 →
    OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hbil hbound K _ _ P N a f z b r hr1 hr2
  have hEq : (fun m : ℕ => ∑ k ∈ Icc 1 (m ^ 2), (b m * b m * z) k) =
      fun m : ℕ => ∑ x ∈ Icc 1 m, ∑ y ∈ Icc 1 m,
        a x * a y * ∑ d ∈ Icc 1 (m ^ 2 / (x * y)),
          (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d} : ℂ) := by
    funext m
    have hsupp : ∀ n, m < n → b m n = 0 := fun n hn => by
      change (if n ≤ m then f n else 0) = 0
      exact if_neg (by omega)
    rw [hbil (b m) z m hsupp]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    have hx1 : 1 ≤ x := (mem_Icc.mp hx).1
    have hxm : x ≤ m := (mem_Icc.mp hx).2
    have hy1 : 1 ≤ y := (mem_Icc.mp hy).1
    have hym : y ≤ m := (mem_Icc.mp hy).2
    have hbx : b m x = a x := by
      change (if x ≤ m then (if x = 0 then 0 else a x) else 0) = a x
      rw [if_pos hxm, if_neg (by omega)]
    have hby : b m y = a y := by
      change (if y ≤ m then (if y = 0 then 0 else a y) else 0) = a y
      rw [if_pos hym, if_neg (by omega)]
    rw [hbx, hby]
    congr 1
    refine sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    change (if d = 0 then 0 else (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d} : ℂ)) = _
    exact if_neg (by omega)
  rw [hEq]
  exact hbound K r hr1 hr2

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1
