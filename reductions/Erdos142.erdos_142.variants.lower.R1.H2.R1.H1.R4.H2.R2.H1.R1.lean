import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2
import Mathlib

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2_H1_R1

open Finset Real Filter BigOperators

private lemma pow_exp_lower (n : ℕ) :
    (2 : ℝ) ^ n ≤ exp (n : ℝ) := by
  have h : 2 ≤ exp (1 : ℝ) := by linarith [add_one_le_exp (1 : ℝ)]
  simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h n

def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), 3 ≤ N → A ⊆ Finset.range N →
    (¬ ∃ a e : ℕ, 0 < e ∧ ∀ i : Fin 5, a + i.val * e ∈ A) →
    (2 : ℝ) ≤ ((A.card : ℝ) / (4 * (N : ℝ))) ^ 4 * (2 * (N : ℝ)) →
    ∃ (P₀ : ℕ) (_ : Fact P₀.Prime), 5 ≤ P₀ ∧ 2 * N < P₀ ∧ P₀ ≤ 4 * N ∧
      let E : Finset (ZMod P₀) := A.image (fun x : ℕ => (x : ZMod P₀))
      let α : ℝ := (E.card : ℝ) / (P₀ : ℝ)
      let f : ZMod P₀ → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      E.card = A.card ∧
      (¬ ∃ a d : ZMod P₀, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod P₀) * d ∈ E) ∧
      (P₀ : ℝ) ^ 5 * (α ^ 5 / 8) ^ 16 ≤
        ∑ x : ZMod P₀, ∑ h : Fin 4 → ZMod P₀,
          ∏ ω : Finset (Fin 4), f (x + ∑ j ∈ ω, h j)

def H2 : Prop :=
  ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N : ℕ) (A : Finset ℕ),
      A ⊆ Finset.range N → 0 < A.card →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 5, a + i.val * d ∈ A) →
      (∃ (P₀ : ℕ) (_ : Fact P₀.Prime), 5 ≤ P₀ ∧ 2 * N < P₀ ∧ P₀ ≤ 4 * N ∧
      let E : Finset (ZMod P₀) := A.image (fun x : ℕ => (x : ZMod P₀))
      let α : ℝ := (E.card : ℝ) / (P₀ : ℝ)
      let f : ZMod P₀ → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      E.card = A.card ∧
      (¬ ∃ a d : ZMod P₀, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod P₀) * d ∈ E) ∧
      (P₀ : ℝ) ^ 5 * (α ^ 5 / 8) ^ 16 ≤
        ∑ x : ZMod P₀, ∑ h : Fin 4 → ZMod P₀,
          ∏ ω : Finset (Fin 4), f (x + ∑ j ∈ ω, h j)) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
        a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2.H1 := by
  intro embed inc
  obtain ⟨C, c, B, q, hC, hc, hc1, hB, step⟩ := inc
  refine ⟨max C 8, c, max B 2, q, hC.trans (le_max_left _ _), hc, hc1,
    lt_of_lt_of_le hB (le_max_left _ _), ?_⟩
  intro N A hA hpos hb hfree
  have hAN : A.card ≤ N := by simpa using Finset.card_le_card hA
  have hn : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le hpos hAN)
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast hpos
  let r := log ((N : ℝ) / A.card)
  have hr : 0 ≤ r := log_nonneg ((one_le_div ha).mpr (by exact_mod_cast hAN))
  have hbase : 1 ≤ 2 + r := by linarith
  change max C 8 * (2 + r) ^ max B 2 ≤ log (N : ℝ) at hb
  have hcost : C * (2 + r)^B ≤ max C 8 * (2 + r)^max B 2 :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hbase (le_max_left _ _))
      (by positivity) (by linarith [le_max_left C 8])
  have hsmall : 8 * (2+r)^2 ≤ max C 8 * (2+r)^max B 2 :=
    mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hbase (le_max_right _ _))
      (sq_nonneg _) (by linarith [le_max_right C 8])
  have hlarge : 8 + 4*r ≤ log (N : ℝ) := by nlinarith [hsmall.trans hb, sq_nonneg r]
  have hn3 : 3 ≤ N := by exact_mod_cast (show (3 : ℝ) ≤ N by linarith [log_le_sub_one_of_pos hn])
  have hscale : 2 ≤ ((A.card : ℝ) / (4 * N)) ^ 4 * (2 * N) := by
    have hd : (A.card : ℝ) / (4 * N) = exp (-r) / 4 := by
      rw [exp_neg, exp_log (by positivity : 0 < (N : ℝ) / A.card)]
      field_simp
    have he : 256 ≤ exp (log (N : ℝ) - 4 * r) :=
      (show (256 : ℝ) ≤ exp 8 by convert pow_exp_lower 8 using 1 <;> norm_num).trans
        (exp_le_exp.mpr (by linarith))
    rw [sub_eq_add_neg, exp_add, exp_log hn, show -(4*r) = (4 : ℕ) * (-r) by push_cast; ring,
      Real.exp_nat_mul] at he
    rw [hd]
    linarith
  obtain ⟨a, d, M, hd, hM, hlen, hlog, hgain⟩ :=
    step N A hA hpos (hcost.trans hb) hfree (embed N A hn3 hA hfree hscale)
  exact ⟨a, d, M, hd, hM, hlen, by linarith, hgain⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2_H1_R1
