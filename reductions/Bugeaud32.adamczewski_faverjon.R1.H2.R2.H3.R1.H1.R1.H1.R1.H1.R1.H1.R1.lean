import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @meishijin10086

/-
# Mahler functional-relation rank bound and local desingularization at a regular point (AF Theorem 1.3)

Splits `Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H1.R1.H1.R1.H1.R1.H1` (lifting of rational
linear relations at a regular rational point `β ∈ (0, 1)` for a possibly dependent polynomial
`q`-Mahler system, Adamczewski–Faverjon 2017, Theorem 1.3; Philippon 2015) into:
1. `H1` (Mahler analytic rank bound): for a polynomial `q`-Mahler system regular along the orbit
   `β^{q^l}`, whenever there exist `r` `ℚ`-linearly independent rational linear relations among
   the values at `β`, there exist `r` `ℚ[X]`-linearly independent polynomial functional relations
   among the power series on `(-1, 1)`.
2. `H2` (local `(X - C β)`-desingularization of polynomial functional relations): for any family of
   power series on `(-1, 1)` with natural coefficients of polynomial growth, any `ℚ[X]`-linearly
   independent `r`-tuple of polynomial functional relations can be desingularized at `β ∈ (0, 1)`
   into an `r`-tuple of polynomial functional relations whose evaluations at `β` are `ℚ`-linearly
   independent.

`main` constructs the `ℚ`-subspace `Kβ` of numerical value relations at `β` and the `ℚ`-subspace
`Eβ` of `β`-evaluations of polynomial functional relations, proves `Eβ ≤ Kβ`, applies `H1` and `H2`
to a `ℚ`-basis of `Kβ` of dimension `r = finrank ℚ Kβ` to establish `r ≤ finrank ℚ Eβ`, deduces
`Eβ = Kβ`, and extracts the lifting polynomial tuple `L` for any `lam ∈ Kβ`.
-/

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Polynomial Filter
open scoped BigOperators Topology

private lemma aeval_rat_eq_cast_eval (β : ℚ) (P : Polynomial ℚ) :
    Polynomial.aeval (β : ℝ) P = ((Polynomial.eval β P : ℚ) : ℝ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

/-- Mahler analytic rank bound (Philippon 2015; Adamczewski–Faverjon 2017, Theorem 1.3): for a
regular polynomial `q`-Mahler system at `β ∈ ℚ ∩ (0, 1)`, any `ℚ`-linearly independent `r`-tuple
of value relations at `β` is matched by a `ℚ[X]`-linearly independent `r`-tuple of polynomial
functional relations on `(-1, 1)`. -/
def H1 : Prop :=
  ∀ (q : ℕ), 2 ≤ q →
    ∀ (N B d : ℕ) (β : ℚ) (a : Fin N → ℕ → ℕ) (D : Polynomial ℚ)
      (M : Matrix (Fin N) (Fin N) (Polynomial ℚ)),
      0 < β → β < 1 →
      (∀ j l, a j l ≤ B * (l + 1) ^ d) →
      (∀ (j : Fin N) (z : ℝ), |z| < 1 →
        (Polynomial.aeval z D) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) =
          ∑ k : Fin N, (Polynomial.aeval z (M j k)) * (∑' l : ℕ, (a k l : ℝ) * (z ^ q) ^ l)) →
      (∀ l : ℕ,
        Polynomial.eval (β ^ (q ^ l)) D ≠ 0 ∧
        Polynomial.eval (β ^ (q ^ l)) M.det ≠ 0) →
      ∀ (r : ℕ) (v : Fin r → Fin N → ℚ),
        (∀ i : Fin r,
          ∑ j : Fin N, (v i j : ℝ) * (∑' l : ℕ, (a j l : ℝ) * (β : ℝ) ^ l) = 0) →
        LinearIndependent ℚ v →
        ∃ R : Fin r → Fin N → Polynomial ℚ,
          (∀ (i : Fin r) (z : ℝ), |z| < 1 →
            ∑ j : Fin N, (Polynomial.aeval z (R i j)) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) = 0) ∧
          LinearIndependent (Polynomial ℚ) R

/-- Local `(X - C β)`-desingularization of polynomial functional relations: for any power series on
`(-1, 1)` with natural coefficients of polynomial growth, any `ℚ[X]`-linearly independent `r`-tuple
of polynomial functional relations yields an `r`-tuple of polynomial functional relations whose
evaluations at `β ∈ ℚ ∩ (0, 1)` are `ℚ`-linearly independent. -/
def H2 : Prop :=
  ∀ (N B d : ℕ) (β : ℚ) (a : Fin N → ℕ → ℕ),
    0 < β → β < 1 →
    (∀ j l, a j l ≤ B * (l + 1) ^ d) →
    ∀ (r : ℕ) (R : Fin r → Fin N → Polynomial ℚ),
      (∀ (i : Fin r) (z : ℝ), |z| < 1 →
        ∑ j : Fin N, (Polynomial.aeval z (R i j)) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) = 0) →
      LinearIndependent (Polynomial ℚ) R →
      ∃ L : Fin r → Fin N → Polynomial ℚ,
        (∀ (i : Fin r) (z : ℝ), |z| < 1 →
          ∑ j : Fin N, (Polynomial.aeval z (L i j)) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) = 0) ∧
        LinearIndependent ℚ (fun (i : Fin r) (j : Fin N) => Polynomial.eval β (L i j))

theorem main : H1 → H2 →
    OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2 q hq N B d β a D M hβ0 hβ1 hbd hmah hreg lam hlam
  have hβ_abs : |(β : ℝ)| < 1 := by
    have h0 : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ0
    have h1' : (β : ℝ) < 1 := by exact_mod_cast hβ1
    rw [abs_lt]
    constructor <;> linarith
  let Kβ : Submodule ℚ (Fin N → ℚ) :=
    { carrier := { v : Fin N → ℚ |
        ∑ j : Fin N, (v j : ℝ) * (∑' l : ℕ, (a j l : ℝ) * (β : ℝ) ^ l) = 0 }
      add_mem' := fun {u v} hu hv => by
        change ∑ j : Fin N, ((u + v) j : ℝ) * (∑' l : ℕ, (a j l : ℝ) * (β : ℝ) ^ l) = 0
        change ∑ j : Fin N, (u j : ℝ) * (∑' l : ℕ, (a j l : ℝ) * (β : ℝ) ^ l) = 0 at hu
        change ∑ j : Fin N, (v j : ℝ) * (∑' l : ℕ, (a j l : ℝ) * (β : ℝ) ^ l) = 0 at hv
        simp_rw [Pi.add_apply, Rat.cast_add, add_mul]
        rw [Finset.sum_add_distrib, hu, hv, add_zero]
      zero_mem' := by
        change ∑ j : Fin N, ((0 : ℚ) : ℝ) * (∑' l : ℕ, (a j l : ℝ) * (β : ℝ) ^ l) = 0
        simp
      smul_mem' := fun c {v} hv => by
        change ∑ j : Fin N, ((c • v) j : ℝ) * (∑' l : ℕ, (a j l : ℝ) * (β : ℝ) ^ l) = 0
        change ∑ j : Fin N, (v j : ℝ) * (∑' l : ℕ, (a j l : ℝ) * (β : ℝ) ^ l) = 0 at hv
        simp_rw [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc]
        rw [← Finset.mul_sum, hv, mul_zero] }
  let Eβ : Submodule ℚ (Fin N → ℚ) :=
    { carrier := { v : Fin N → ℚ | ∃ L : Fin N → Polynomial ℚ,
        (∀ z : ℝ, |z| < 1 →
          ∑ j : Fin N, (Polynomial.aeval z (L j)) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) = 0) ∧
        ∀ j, Polynomial.eval β (L j) = v j }
      add_mem' := fun {u v} ⟨Lu, hLu_rel, hLu_ev⟩ ⟨Lv, hLv_rel, hLv_ev⟩ =>
        ⟨Lu + Lv,
          fun z hz => by
            simp_rw [Pi.add_apply, map_add, add_mul]
            rw [Finset.sum_add_distrib, hLu_rel z hz, hLv_rel z hz, add_zero],
          fun j => by simp [hLu_ev j, hLv_ev j]⟩
      zero_mem' := ⟨fun _ => 0, fun z _ => by simp, fun j => by simp⟩
      smul_mem' := fun c {v} ⟨Lv, hLv_rel, hLv_ev⟩ =>
        ⟨fun j => Polynomial.C c * Lv j,
          fun z hz => by
            have hterm : ∀ j : Fin N,
                Polynomial.aeval z (Polynomial.C c * Lv j) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) =
                  (c : ℝ) * (Polynomial.aeval z (Lv j) * (∑' l : ℕ, (a j l : ℝ) * z ^ l)) := by
              intro j
              rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
                Rat.smul_one_eq_cast, mul_assoc]
            simp_rw [hterm, ← Finset.mul_sum, hLv_rel z hz, mul_zero],
          fun j => by simp [hLv_ev j]⟩ }
  have hE_le_K : Eβ ≤ Kβ := by
    rintro v ⟨L, hL_rel, hL_ev⟩
    change ∑ j : Fin N, (v j : ℝ) * (∑' l : ℕ, (a j l : ℝ) * (β : ℝ) ^ l) = 0
    have hsp := hL_rel (β : ℝ) hβ_abs
    rw [← hsp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_rat_eq_cast_eval, hL_ev j]
  let r : ℕ := Module.finrank ℚ Kβ
  let b : Module.Basis (Fin r) ℚ Kβ := Module.finBasis ℚ Kβ
  have hb_li : LinearIndependent ℚ (fun i : Fin r => (b i : Fin N → ℚ)) :=
    b.linearIndependent.map' Kβ.subtype Kβ.ker_subtype
  obtain ⟨R, hR_rel, hR_li⟩ := h1 q hq N B d β a D M hβ0 hβ1 hbd hmah hreg r
    (fun i => (b i : Fin N → ℚ)) (fun i => (b i).2) hb_li
  obtain ⟨L_fam, hL_rel, hL_li⟩ := h2 N B d β a hβ0 hβ1 hbd r R hR_rel hR_li
  let w : Fin r → Eβ := fun i =>
    ⟨fun j => Polynomial.eval β (L_fam i j), L_fam i, hL_rel i, fun _ => rfl⟩
  have hw_li : LinearIndependent ℚ w :=
    LinearIndependent.of_comp Eβ.subtype hL_li
  have hr_le : Module.finrank ℚ Kβ ≤ Module.finrank ℚ Eβ := by
    simpa [r, Fintype.card_fin] using hw_li.fintype_card_le_finrank
  have hEK : Eβ = Kβ := Submodule.eq_of_le_of_finrank_le hE_le_K hr_le
  have hlam_K : lam ∈ Kβ := hlam
  rw [← hEK] at hlam_K
  exact hlam_K

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
