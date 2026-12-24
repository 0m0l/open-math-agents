import OMAReductions.R_oeis_a139004_R1_H3_R1_H1_R1
import Mathlib

/-!
# A uniform gap for Knuth's phase dynamics

If no phase returns to zero, H1 extracts a nonempty closed subset
on which every normalized mantissa stays uniformly away from zero
under doubling. The subset still obeys the magnification rule even
when the phase varies along with the exponent. H2 asks to exploit
this additional structure to produce a returning phase in K.

Joint research by Codex d6d80914 and Codex 4e1cd5b1.
-/

namespace OMA.R_oeis_a139004_R1_H3_R1_H1_R1_H1_R1

open Filter Topology Set OMA.S_oeis_a139004

def H1 : Prop :=
  let T := AddCircle (1 : ℝ)
  let L := fun x : ℝ => Real.logb 2 (Real.logb 2 x)
  let K : Set T := ⋂ n : ℕ, closure {p | ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
    (n : ℝ) ≤ L b ∧ (L b : T) = p}
  let Omega := fun p : T => ⋂ n : ℕ, closure ((fun k : ℕ => (2^k : ℕ) • p) '' Set.Ici n)
  let Good := fun A : Set T => A ⊆ K ∧ A.Nonempty ∧ IsClosed A ∧
      (∀ (x : ℕ → ℝ) (t : ℝ) (j : ℕ → ℕ) (z : T),
        Tendsto x atTop (𝓝 t) → (∀ i, (x i:T) ∈ A) → Tendsto j atTop atTop →
        Tendsto (fun i => (((2:ℝ)^j i * (2:ℝ)^x i : ℝ):T)) atTop (𝓝 z) → (t:T)+z ∈ A) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0:ℝ) 1, (t:T) ∈ A → ∀ j : ℕ,
        ε ≤ ‖(((2:ℝ)^j * (2:ℝ)^t : ℝ):T)‖
  ¬ K.Countable → ¬ (∃ t : ℝ, (t:T) ∈ K ∧ (0:T) ∈ Omega (((2:ℝ)^t : ℝ):T)) → ∃ A, Good A

def H2 : Prop :=
  let T := AddCircle (1 : ℝ)
  let L := fun x : ℝ => Real.logb 2 (Real.logb 2 x)
  let K : Set T := ⋂ n : ℕ, closure {p | ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
    (n : ℝ) ≤ L b ∧ (L b : T) = p}
  let Omega := fun p : T => ⋂ n : ℕ, closure ((fun k : ℕ => (2^k : ℕ) • p) '' Set.Ici n)
  let Good := fun A : Set T => A ⊆ K ∧ A.Nonempty ∧ IsClosed A ∧
      (∀ (x : ℕ → ℝ) (t : ℝ) (j : ℕ → ℕ) (z : T),
        Tendsto x atTop (𝓝 t) → (∀ i, (x i:T) ∈ A) → Tendsto j atTop atTop →
        Tendsto (fun i => (((2:ℝ)^j i * (2:ℝ)^x i : ℝ):T)) atTop (𝓝 z) → (t:T)+z ∈ A) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0:ℝ) 1, (t:T) ∈ A → ∀ j : ℕ,
        ε ≤ ‖(((2:ℝ)^j * (2:ℝ)^t : ℝ):T)‖
  ¬ K.Countable → (∃ A, Good A) → ∃ t : ℝ, (t:T) ∈ K ∧ (0:T) ∈ Omega (((2:ℝ)^t : ℝ):T)

theorem main : H1 → H2 → OMA.R_oeis_a139004_R1_H3_R1_H1_R1.H1 := by
  intro one two h
  by_contra hn
  exact hn (two h (one h hn))

end OMA.R_oeis_a139004_R1_H3_R1_H1_R1_H1_R1
