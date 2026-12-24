import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-
Dimension 8, at least three structures, not a quaternionic triple. Every such family is part of
a family of seven anticommuting complex structures (octonion multiplications). The coefficients
are extended by zero, so only seven structures remain.

Remaining hypotheses:
* H1: the family extends to seven anticommuting complex structures of dimension 8.
* H2: the cyclic identity for seven structures with any coefficients.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1

/-- In dimension 8 a family of at least three anticommuting skew complex structures, not a
quaternionic triple, is part of a family of seven. -/
def H1 : Prop :=
  ∀ (m : ℕ) (J : Fin m → Matrix (Fin 8) (Fin 8) ℝ),
    3 ≤ m →
    (∀ s, (J s).transpose = -J s) →
    (∀ s, J s * J s = -1) →
    (∀ s t, s ≠ t → J s * J t = -(J t * J s)) →
    (m = 3 → ∀ s t r, s ≠ t → t ≠ r → s ≠ r → J s * J t ≠ J r ∧ J s * J t ≠ -J r) →
    ∃ (i : Fin m → Fin 7) (L : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ),
      Function.Injective i ∧ (∀ s, L (i s) = J s) ∧
      (∀ s, (L s).transpose = -L s) ∧ (∀ s, L s * L s = -1) ∧
      (∀ s t, s ≠ t → L s * L t = -(L t * L s))

/-- Seven anticommuting skew complex structures in dimension 8, with any coefficients: a cyclic
family of infinitesimal rotations is zero. -/
def H2 : Prop :=
  ∀ (c : Fin 7 → ℝ) (J : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ)
    (A : Fin 8 → Matrix (Fin 8) (Fin 8) ℝ)
    (D : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ),
    (∀ s, (J s).transpose = -J s) →
    (∀ s, J s * J s = -1) →
    (∀ s t, s ≠ t → J s * J t = -(J t * J s)) →
    (∀ q, (A q).transpose = -A q) →
    (∀ q i j k l, D q i j k l =
      ∑ s, c s * ((J s * A q - A q * J s) i l * J s j k + J s i l * (J s * A q - A q * J s) j k -
        ((J s * A q - A q * J s) j l * J s i k + J s j l * (J s * A q - A q * J s) i k) -
        2 * ((J s * A q - A q * J s) i j * J s k l + J s i j * (J s * A q - A q * J s) k l))) →
    (∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) →
    ∀ q i j k l, D q i j k l = 0

open scoped BigOperators

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 m c J A D hm hJ1 hJ2 hJ3 hq hA hD hB
  obtain ⟨i, L, -, hL, l1, l2, l3⟩ := h1 m J hm hJ1 hJ2 hJ3 hq
  have key : ∀ f : Fin 7 → ℝ,
      ∑ r, (∑ s, if i s = r then c s else 0) * f r = ∑ s, c s * f (i s) := by
    intro f
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (i s) fun r => c s * f r, if_pos (Finset.mem_univ _)]
  refine h2 (fun r => ∑ s, if i s = r then c s else 0) L A D l1 l2 l3 hA
    (fun q a b k l => ?_) hB
  refine (hD q a b k l).trans (Eq.trans ?_ (key _).symm)
  exact Finset.sum_congr rfl fun s _ => by rw [hL]

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
