import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R1.H2
-- Credit: @NotoriousPyro

/-!
An inverter would distinguish the output of a length-doubling pseudorandom
generator from a uniform string. The test reruns the generator on the proposed
preimage. On uniform inputs it can accept at most 2^n of the 2^(2*n) strings.
The exact length law holds at every input length, so even an inverter returning
arbitrary lengths can only succeed with an n-bit preimage.

See Goldreich, Foundations of Cryptography, draft Chapter 3, Proposition 3.13
https://www.wisdom.weizmann.ac.il/~oded/PSBookFrag/part3.pdf
Here the generator itself serves as the function, and the same advice is fixed
in both experiments.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2

open Turing

/-- One-sided pseudorandomness against deterministic tests with polynomial advice. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id f) ∧ (∀ x, (f x).length = 2 * x.length) ∧
    ∀ (test : ℕ × List Bool × List Bool → Bool) (advice : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) test) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ r : Fin (advice.eval n) → Bool,
        ((Finset.univ.filter fun x : Fin n → Bool =>
          test (n, f (List.ofFn x), List.ofFn r) = true).card : ℚ) / 2 ^ n <
        ((Finset.univ.filter fun y : Fin (2 * n) → Bool =>
          test (n, List.ofFn y, List.ofFn r) = true).card : ℚ) / 2 ^ (2 * n) +
          (1 / (n : ℚ) ^ k) / 2

/-- Re-evaluating a proposed preimage and checking the middle input field is efficient. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (f : List Bool → List Bool) (invert : ℕ × List Bool × List Bool → List Bool),
    Nonempty (TM2ComputableInPolyTime id id f) →
    Nonempty (TM2ComputableInPolyTime enc id invert) →
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b])
      (fun p => decide (f (invert p) = p.2.1)))

/-- On a uniform string even unrestricted inversion has negligible success. -/
def H3 : Prop :=
  ∀ (f : List Bool → List Bool), (∀ x, (f x).length = 2 * x.length) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ guess : List Bool → List Bool,
      ((Finset.univ.filter fun y : Fin (2 * n) → Bool =>
        f (guess (List.ofFn y)) = List.ofFn y).card : ℚ) / 2 ^ (2 * n) ≤
        (1 / (n : ℚ) ^ k) / 2

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1.H2 := by
  rintro ⟨f, hf, stretch, secure⟩ compile sparse
  refine ⟨f, hf, fun invert advice hi k => ?_⟩
  obtain ⟨N, hN, test⟩ := secure _ advice (compile f invert hf hi) k
  obtain ⟨M, image⟩ := sparse f stretch k
  refine ⟨max N M, hN.trans_le (le_max_left _ _), fun n hn r => ?_⟩
  obtain ⟨hnN, hnM⟩ := max_le_iff.mp hn
  have h := test n hnN r
  simp only [decide_eq_true_eq] at h
  have bound := image n hnM (fun y => invert (n, y, List.ofFn r))
  exact h.trans_le ((add_le_add_left bound _).trans (le_of_eq (add_halves _)))

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2
