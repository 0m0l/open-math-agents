import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# One-variable descent: normalization and desingularization of the scalar equation

Sub-reduction of `Bugeaud32.adamczewski_faverjon.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1`, the
one-variable descent step in the common-order purity theorem of B. Adamczewski and
C. Faverjon, Mahler's method in several variables and finite automata, arXiv:2012.08283,
Sections 2 and 10.

The target asks that the value `F α` is a rational linear combination of finitely many
values `F (α ^ (q ^ (N + j)))` on any far tail of the orbit.
1. `H1` (normalization): a scalar Mahler equation can be shifted so that its constant
   coefficient `P 0` is a nonzero polynomial (split each coefficient by residues of the
   exponents modulo `q`, and use uniqueness of power series coefficients).
2. `H2` (desingularization along the orbit): from an equation with `P 0 ≠ 0`, one gets an
   equation whose constant coefficient vanishes at no point `α ^ (q ^ k)` of the orbit.
   This is the treatment of singular points in Sections 2 and 10 of the paper.

`main` proves in this file that an equation that is regular on the whole orbit gives the
descent: the equation at `α ^ (q ^ N)` puts `F (α ^ (q ^ N))` in the rational span of the
values at the points `α ^ (q ^ (N + 1 + i))`. So the rational spans of the tails form an
increasing chain that starts with `F α`, and a finitely supported representation in the
tail span gives the consecutive form of the target.
-/

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

open Polynomial Filter
open scoped BigOperators Topology

/-- Normalization: a scalar Mahler equation can be chosen with a nonzero constant
coefficient `P 0`. -/
def H1 : Prop :=
  ∀ (q : ℕ) (α : ℚ) (a : ℕ → ℕ),
    let F := fun (z : ℝ) => ∑' n : ℕ, (a n : ℝ) * z ^ n
    2 ≤ q → 0 < α → α < 1 →
    (∃ B : ℕ, ∀ n, a n ≤ B) →
    (∃ (m : ℕ) (P : Fin (m + 1) → Polynomial ℚ), (∃ j, P j ≠ 0) ∧
      ∀ z : ℝ, |z| < 1 → ∑ j, aeval z (P j) * F (z ^ (q ^ j.val)) = 0) →
    ∃ (m : ℕ) (P : Fin (m + 1) → Polynomial ℚ), P 0 ≠ 0 ∧
      ∀ z : ℝ, |z| < 1 → ∑ j, aeval z (P j) * F (z ^ (q ^ j.val)) = 0

/-- Desingularization along the orbit: a scalar Mahler equation with a nonzero constant
coefficient can be replaced by one whose constant coefficient vanishes at no orbit point
`α ^ (q ^ k)`. -/
def H2 : Prop :=
  ∀ (q : ℕ) (α : ℚ) (a : ℕ → ℕ),
    let F := fun (z : ℝ) => ∑' n : ℕ, (a n : ℝ) * z ^ n
    2 ≤ q → 0 < α → α < 1 →
    (∃ B : ℕ, ∀ n, a n ≤ B) →
    (∃ (m : ℕ) (P : Fin (m + 1) → Polynomial ℚ), P 0 ≠ 0 ∧
      ∀ z : ℝ, |z| < 1 → ∑ j, aeval z (P j) * F (z ^ (q ^ j.val)) = 0) →
    ∃ (m : ℕ) (P : Fin (m + 1) → Polynomial ℚ),
      (∀ k : ℕ, (P 0).eval (α ^ (q ^ k)) ≠ 0) ∧
      ∀ z : ℝ, |z| < 1 → ∑ j, aeval z (P j) * F (z ^ (q ^ j.val)) = 0

theorem main : H1 → H2 →
    OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 q α a F hq hα0 hα1 hbdd heq
  obtain ⟨m, P, hP0, hPeq⟩ :=
    h2 q α a hq hα0 hα1 hbdd (h1 q α a hq hα0 hα1 hbdd heq)
  let x : ℕ → ℝ := fun n => F ((α : ℝ) ^ (q ^ n))
  let V : ℕ → Submodule ℚ ℝ := fun N => Submodule.span ℚ (Set.range fun j : ℕ => x (N + j))
  have hpow : ∀ N j : ℕ, ((α : ℝ) ^ (q ^ N)) ^ (q ^ j) = (α : ℝ) ^ (q ^ (N + j)) := by
    intro N j
    rw [← pow_mul, ← pow_add]
  -- The equation at `α ^ (q ^ N)` puts `x N` in the span of the later tail.
  have hstep : ∀ N, x N ∈ V (N + 1) := by
    intro N
    have hz : |((α : ℝ) ^ (q ^ N))| < 1 := by
      rw [abs_pow, abs_of_pos (by exact_mod_cast hα0)]
      exact pow_lt_one₀ (by positivity) (by exact_mod_cast hα1) (by positivity)
    have e := hPeq _ hz
    rw [Fin.sum_univ_succ] at e
    let r : Fin (m + 1) → ℚ := fun j => (P j).eval (α ^ (q ^ N))
    have hcoef : ∀ j, aeval ((α : ℝ) ^ (q ^ N)) (P j) = (r j : ℝ) := by
      intro j
      have hcast : ((α : ℝ) ^ (q ^ N)) = algebraMap ℚ ℝ (α ^ (q ^ N)) := by simp
      rw [hcast, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
      simp [r]
    have h0 : x N = F (((α : ℝ) ^ (q ^ N)) ^ (q ^ ((0 : Fin (m + 1)).val))) := by
      simp [x]
    have hs : ∀ i : Fin m,
        x (N + 1 + i) = F (((α : ℝ) ^ (q ^ N)) ^ (q ^ (i.succ.val))) := by
      intro i
      simp only [x]
      rw [hpow, Fin.val_succ, show N + 1 + (i : ℕ) = N + ((i : ℕ) + 1) by omega]
    have e' : (r 0 : ℝ) * x N + ∑ i : Fin m, (r i.succ : ℝ) * x (N + 1 + i) = 0 := by
      rw [h0, ← hcoef 0]
      simp_rw [hs, ← hcoef]
      exact e
    have hr0 : (r 0 : ℝ) ≠ 0 := by
      have := hP0 N
      exact_mod_cast this
    have hrep : x N = ∑ i : Fin m, (-(r i.succ / r 0) : ℚ) • x (N + 1 + i) := by
      have hsum : ∑ i : Fin m, (-(r i.succ / r 0) : ℚ) • x (N + 1 + i) =
          -(∑ i : Fin m, (r i.succ : ℝ) * x (N + 1 + i)) / (r 0 : ℝ) := by
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Rat.smul_def]
        push_cast
        ring
      rw [hsum, eq_div_iff hr0]
      linear_combination e'
    rw [hrep]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i : ℕ), rfl⟩)
  -- The tail spans increase.
  have hmono : ∀ N, V N ≤ V (N + 1) := by
    intro N
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rcases j with _ | j
    · show x (N + 0) ∈ V (N + 1)
      rw [Nat.add_zero]
      exact hstep N
    · apply Submodule.subset_span
      exact ⟨j, by
        show x (N + 1 + j) = x (N + (j + 1))
        rw [show N + 1 + j = N + (j + 1) by omega]⟩
  have hmem : ∀ N, F (α : ℝ) ∈ V N := by
    intro N
    induction N with
    | zero =>
      apply Submodule.subset_span
      exact ⟨0, by simp [x]⟩
    | succ N ih => exact hmono N ih
  refine Filter.Eventually.of_forall fun N => ?_
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp (hmem N)
  obtain ⟨M, hM⟩ := c.support.exists_nat_subset_range
  have key : ∑ j ∈ Finset.range M, ((c j : ℚ) : ℝ) * x (N + j) = F (α : ℝ) := by
    calc ∑ j ∈ Finset.range M, ((c j : ℚ) : ℝ) * x (N + j)
        = ∑ j ∈ Finset.range M, c j • x (N + j) :=
          Finset.sum_congr rfl fun j _ => (Rat.smul_def _ _).symm
      _ = ∑ j ∈ c.support, c j • x (N + j) :=
          (Finset.sum_subset hM fun j _ hj => by
            rw [Finsupp.notMem_support_iff.mp hj, zero_smul]).symm
      _ = F (α : ℝ) := hc
  refine ⟨M, fun j => c j, ?_⟩
  rw [← key]
  exact (Fin.sum_univ_eq_sum_range (fun j => ((c j : ℚ) : ℝ) * x (N + j)) M).symm

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
