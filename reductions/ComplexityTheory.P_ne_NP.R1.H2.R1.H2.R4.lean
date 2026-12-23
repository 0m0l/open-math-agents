import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2
-- Half-clique certificates and one-sided detection. Both steps remain open.
namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4

open ComplexityTheory
open scoped Classical

-- The upper triangle of a nonempty square bit matrix encodes a graph.
-- A certificate can use its first m bits to select a clique of size at least m/2.
def H1 : Prop :=
  let clique : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m * m ∧
      s.Nodup ∧ m ≤ 2 * s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i * m + j]? = some true
  ∃ R : (List Bool × List Bool) → Bool, IsPolyTime R ∧
    (∀ x w : List Bool, R (x, w) = true → w.length = x.length ^ 1 + 1) ∧
    ∀ x : List Bool, (∃ w : Fin (x.length ^ 1 + 1) → Bool,
      R (x, List.ofFn w) = true) ↔ clique x

-- A sound polynomial-time detector misses at least one positive input.
-- This is the open lower bound for unrestricted deterministic computation.
def H2 : Prop :=
  let clique : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m * m ∧
      s.Nodup ∧ m ≤ 2 * s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i * m + j]? = some true
  ∀ D : List Bool → Bool, IsPolyTime D →
    (∀ x, D x = true → clique x) → ∃ x, clique x ∧ D x = false

lemma clock (L : List Bool → Bool) (slow : ¬ IsPolyTime L)
    (M : Turing.TM2ComputableAux Bool Bool) (c : ℕ) :
    ∃ x : List Bool, ¬ Nonempty (Turing.TM2OutputsInTime M.tm
      (List.map M.inputAlphabet.invFun (BitstringEncoding.bitEncode x))
      (some (List.map M.outputAlphabet.invFun [L x]))
      ((x.length + 2) ^ c)) := by
  by_contra h
  apply slow
  have run : ∀ x : List Bool, Nonempty (Turing.TM2OutputsInTime M.tm
      (List.map M.inputAlphabet.invFun (BitstringEncoding.bitEncode x))
      (some (List.map M.outputAlphabet.invFun [L x]))
      ((x.length + 2) ^ c)) := by
    intro x
    exact Classical.byContradiction (fun hn => h ⟨x, hn⟩)
  refine ⟨⟨M, (Polynomial.X + Polynomial.C 2) ^ c, ?_⟩⟩
  intro x
  let t := Classical.choice (run x)
  refine ⟨t.toEvalsTo, le_trans t.steps_le_m ?_⟩
  change (x.length + 2) ^ c ≤
    Polynomial.eval (BitstringEncoding.bitEncode x).length ((Polynomial.X + Polynomial.C 2) ^ c)
  rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  have bound := BitstringEncoding.length_le_length_flatten_delimit (x.map BitstringEncoding.bitEncode)
  rw [List.length_map] at bound
  exact bound

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1.H2 := by
  intro cert gap
  obtain ⟨R, fast, size, spec⟩ := cert
  have hard : ∀ D : List Bool → Bool,
      (∀ x : List Bool, D x = true ↔ ∃ w : Fin (x.length ^ 1 + 1) → Bool,
        R (x, List.ofFn w) = true) → ¬ IsPolyTime D := by
    intro D hD poly
    obtain ⟨x, pos, neg⟩ := gap D poly (fun y hy => (spec y).mp ((hD y).mp hy))
    have yes : D x = true := (hD x).mpr ((spec x).mpr pos)
    rw [neg] at yes
    cases yes
  unfold OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1.H2
  refine ⟨1, R, fast, size, clock _ (hard _ ?_)⟩
  intro x
  simp

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4
