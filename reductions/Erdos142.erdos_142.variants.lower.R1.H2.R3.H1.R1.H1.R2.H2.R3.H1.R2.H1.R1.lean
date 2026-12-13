import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2
import Mathlib

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R1

open Finset Real
open scoped BigOperators

def H1 : Prop :=
  ∀ (p : ℕ) [NeZero p] (G : ZMod p → (Fin 3 → ZMod p) → ℝ) (B : ℝ),
    B * (p : ℝ) ^ 4 ≤ ∑ x : ZMod p, ∑ h : Fin 3 → ZMod p, G x h →
    ∃ h : Fin 3 → ZMod p, B * (p : ℝ) ≤ ∑ x : ZMod p, G x h

def H2 : Prop :=
  ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N p : ℕ) [NeZero p] (A : Finset ℕ),
      A ⊆ Finset.range N → 0 < A.card → 8 * A.card ≤ 7 * N →
      Nat.Prime p → 4 * N < p → p ≤ 8 * N →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (((A.card : ℝ) / (N : ℝ)) ^ 4 / (128 * (4 : ℝ) ^ 4)) ^ 8 * (p : ℝ) ^ 4 ≤
        ∑ x : ZMod p, ∑ h : Fin 3 → ZMod p, ∏ ω : Fin 3 → Bool,
          ((if (x + ∑ j : Fin 3, if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
            ((A.card : ℝ) / (N : ℝ)) *
              (if (x + ∑ j : Fin 3, if ω j then h j else 0).val < N then (1 : ℝ) else 0)) →
      (∃ h : Fin 3 → ZMod p,
        (((A.card : ℝ) / (N : ℝ)) ^ 4 / (128 * (4 : ℝ) ^ 4)) ^ 8 * (p : ℝ) ≤
          ∑ x : ZMod p, ∏ ω : Fin 3 → Bool,
            ((if (x + ∑ j : Fin 3, if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
              ((A.card : ℝ) / (N : ℝ)) *
                (if (x + ∑ j : Fin 3, if ω j then h j else 0).val < N then (1 : ℝ) else 0))) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

theorem prove_H1 : H1 := by
  intro p _hp G B hG
  by_contra! hlt
  have hne : (Finset.univ : Finset (Fin 3 → ZMod p)).Nonempty :=
    ⟨fun _ => 0, Finset.mem_univ _⟩
  have hstrict : ∑ h : Fin 3 → ZMod p, ∑ x : ZMod p, G x h <
      ∑ _h : Fin 3 → ZMod p, B * (p : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne (fun h _ => hlt h)
  rw [Finset.sum_comm] at hstrict
  have hconst : ∑ _h : Fin 3 → ZMod p, B * (p : ℝ) = B * (p : ℝ) ^ 4 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    ring
  linarith

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2.H1 := by
  intro hH1 hH2
  rcases hH2 with ⟨C, c, B, q, hC, hc0, hc1, hB, hstep⟩
  refine ⟨C, c, B, q, hC, hc0, hc1, hB, fun N p _hp A hsub hpos hdens hpprime h4N hp8N hlog hsum => ?_⟩
  have hex := hH1 p
    (fun x h => ∏ ω : Fin 3 → Bool,
      ((if (x + ∑ j : Fin 3, if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
        ((A.card : ℝ) / (N : ℝ)) *
          (if (x + ∑ j : Fin 3, if ω j then h j else 0).val < N then (1 : ℝ) else 0)))
    ((((A.card : ℝ) / (N : ℝ)) ^ 4 / (128 * (4 : ℝ) ^ 4)) ^ 8) hsum
  exact hstep N p A hsub hpos hdens hpprime h4N hp8N hlog hsum hex

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R1
