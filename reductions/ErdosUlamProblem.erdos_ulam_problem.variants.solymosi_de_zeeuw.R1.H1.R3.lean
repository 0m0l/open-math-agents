import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1
import Mathlib

/-!
Finite square-class descent for the sextic in the Solymosi–de Zeeuw line
theorem. The first input, proved in the companion file, supplies finitely many
squarefree twists and a simultaneous local sieve on the denominator. The second
input asks for finiteness on each fixed system of three quadratic equations.
Credit: @er3s56.
-/

namespace OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3

/-- Finite descent and the denominator restrictions on a quadratic factor. -/
def H1 : Prop :=
  ∀ a b c : ℚ × ℚ, 0 < a.2 → 0 < b.2 → 0 < c.2 → a ≠ b → a ≠ c → b ≠ c →
    let q (h : ℚ × ℚ) (t : ℚ) := (t - h.1) ^ 2 + h.2
    ∃ S : Finset ℕ, (∀ d ∈ S, Squarefree d) ∧ ∀ t : ℚ,
      (∃ y : ℚ, y ^ 2 = q a t * q b t * q c t) →
      ∃ d ∈ S, ∃ r : ℚ, q a t = (d : ℚ) * r ^ 2 ∧
        ∀ k : ℕ, k ∣ t.den → (a.1.den * a.2.den).Coprime k → IsSquare (d : ZMod (k ^ 2))

/-- Finiteness of each fixed simultaneous quadratic system with its good
denominator conditions. Only two squarefree parameters are independent. -/
def H2 : Prop :=
  ∀ a b c : ℚ × ℚ, 0 < a.2 → 0 < b.2 → 0 < c.2 → a ≠ b → a ≠ c → b ≠ c →
    let q (h : ℚ × ℚ) (t : ℚ) := (t - h.1) ^ 2 + h.2
    let good (h : ℚ × ℚ) (t : ℚ) (d : ℕ) :=
      ∀ k : ℕ, k ∣ t.den → (h.1.den * h.2.den).Coprime k → IsSquare (d : ZMod (k ^ 2))
    ∀ d e : ℕ, Squarefree d → Squarefree e →
      {t : ℚ | good a t d ∧ good b t e ∧ ∃ r s w : ℚ,
        q a t = (d : ℚ) * r ^ 2 ∧ q b t = (e : ℚ) * s ^ 2 ∧
        q c t = (d : ℚ) * (e : ℚ) * w ^ 2}.Finite

theorem main : H1 → H2 → OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1.H1 := by
  intro descent fixed a b c ha hb hc hab hac hbc
  let q (h : ℚ × ℚ) (t : ℚ) := (t - h.1) ^ 2 + h.2
  let good (h : ℚ × ℚ) (t : ℚ) (d : ℕ) :=
    ∀ k : ℕ, k ∣ t.den → (h.1.den * h.2.den).Coprime k → IsSquare (d : ZMod (k ^ 2))
  let T (d e : ℕ) : Set ℚ :=
    {t | good a t d ∧ good b t e ∧ ∃ r s w : ℚ,
      q a t = (d : ℚ) * r ^ 2 ∧ q b t = (e : ℚ) * s ^ 2 ∧
      q c t = (d : ℚ) * (e : ℚ) * w ^ 2}
  obtain ⟨A, sqA, repA⟩ := descent a b c ha hb hc hab hac hbc
  obtain ⟨B, sqB, repB⟩ := descent b a c hb ha hc hab.symm hbc hac
  have fin : (⋃ d ∈ (A : Set ℕ), ⋃ e ∈ (B : Set ℕ), T d e).Finite :=
    A.finite_toSet.biUnion fun d hd => B.finite_toSet.biUnion fun e he =>
      fixed a b c ha hb hc hab hac hbc d e (sqA d hd) (sqB e he)
  apply fin.subset
  rintro t ⟨y, hy⟩
  change y ^ 2 = q a t * q b t * q c t at hy
  obtain ⟨d, hd, r, hr, hlocA⟩ := repA t ⟨y, hy⟩
  obtain ⟨e, he, s, hs, hlocB⟩ := repB t ⟨y, (by
    change y ^ 2 = q b t * q a t * q c t
    simpa only [mul_comm (q a t) (q b t)] using hy)⟩
  change q a t = (d : ℚ) * r ^ 2 at hr
  change q b t = (e : ℚ) * s ^ 2 at hs
  have ap : 0 < q a t := add_pos_of_nonneg_of_pos (sq_nonneg _) ha
  have bp : 0 < q b t := add_pos_of_nonneg_of_pos (sq_nonneg _) hb
  have hdq : (d : ℚ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hr
    linarith
  have heq : (e : ℚ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hs
    linarith
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
    linarith
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have hthird : q c t = (d : ℚ) * (e : ℚ) * (y / ((d : ℚ) * e * r * s)) ^ 2 := by
    field_simp [hdq, heq, hr0, hs0]
    rw [hy, hr, hs]
    ring
  have ht : t ∈ T d e :=
    ⟨hlocA, hlocB, r, s, y / ((d : ℚ) * e * r * s), hr, hs, hthird⟩
  exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hd,
    Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨he, ht⟩⟩⟩⟩

end OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3
