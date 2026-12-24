import OMAReductions.R_oeis_a139004_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# Periodic points in the phase dynamics

A minimal compact set stable under joint magnifications enjoys a uniform
exclusion around each periodic point of doubling, with exact hits allowed.
The separation may depend on the periodic point. H1 proves this for arbitrary
proper closed starting sets with the joint stability property. H2 retains
the original question on this more restrictive class.
-/

namespace OMA.R_oeis_a139004_R1_H3_R1_H1_R1_H1_R1_H2_R1

open Filter Topology Set OMA.S_oeis_a139004

def H1 : Prop :=
  let T := AddCircle (1 : ℝ)
  let Reg := fun A : Set T => A.Nonempty ∧ IsClosed A ∧
      (∀ (x : ℕ → ℝ) (t : ℝ) (j : ℕ → ℕ) (z : T),
        Tendsto x atTop (𝓝 t) → (∀ i, (x i:T) ∈ A) → Tendsto j atTop atTop →
        Tendsto (fun i => (((2:ℝ)^j i * (2:ℝ)^x i : ℝ):T)) atTop (𝓝 z) → (t:T)+z ∈ A)
  let Sep := fun A : Set T =>
    ∀ (h : ℕ), 0 < h → ∀ z : T, (2^h : ℕ) • z = z →
      ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ t ∈ Icc (0:ℝ) 1, (t:T) ∈ A → ∀ k : ℕ, N ≤ k →
        (((2:ℝ)^k * (2:ℝ)^t : ℝ):T) = z ∨ ε ≤ ‖(((2:ℝ)^k * (2:ℝ)^t : ℝ):T) - z‖
  ∀ C : Set T, Reg C → C ≠ univ → ∃ A, A ⊆ C ∧ Reg A ∧
    (∀ B, B ⊆ A → Reg B → A ⊆ B) ∧ Sep A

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
  let Reg := fun A : Set T => A.Nonempty ∧ IsClosed A ∧
      (∀ (x : ℕ → ℝ) (t : ℝ) (j : ℕ → ℕ) (z : T),
        Tendsto x atTop (𝓝 t) → (∀ i, (x i:T) ∈ A) → Tendsto j atTop atTop →
        Tendsto (fun i => (((2:ℝ)^j i * (2:ℝ)^x i : ℝ):T)) atTop (𝓝 z) → (t:T)+z ∈ A)
  let Sep := fun A : Set T =>
    ∀ (h : ℕ), 0 < h → ∀ z : T, (2^h : ℕ) • z = z →
      ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ t ∈ Icc (0:ℝ) 1, (t:T) ∈ A → ∀ k : ℕ, N ≤ k →
        (((2:ℝ)^k * (2:ℝ)^t : ℝ):T) = z ∨ ε ≤ ‖(((2:ℝ)^k * (2:ℝ)^t : ℝ):T) - z‖
  ¬ K.Countable → (∃ A, Good A ∧ (∀ B, B ⊆ A → Reg B → A ⊆ B) ∧ Sep A) →
    ∃ t : ℝ, (t:T) ∈ K ∧ (0:T) ∈ Omega (((2:ℝ)^t : ℝ):T)

theorem main : H1 → H2 → OMA.R_oeis_a139004_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro one two
  dsimp only [OMA.R_oeis_a139004_R1_H3_R1_H1_R1_H1_R1.H2]
  rintro h ⟨C,hCK,hcn,hcc,hcs,ε,hε,hgap⟩
  have hp : C ≠ univ := by
    intro he
    have hg := hgap 0 (by simp) (by rw [he]; trivial) 0
    simp only [pow_zero,Real.rpow_zero,one_mul,AddCircle.coe_period,norm_zero] at hg
    exact hε.not_ge hg
  obtain ⟨A,hac,⟨han,haclo,has⟩,hmin,hsep⟩ := one C ⟨hcn,hcc,hcs⟩ hp
  exact two h ⟨A,⟨hac.trans hCK,han,haclo,has,ε,hε,
    fun t ht ha => hgap t ht (hac ha)⟩,hmin,hsep⟩

end OMA.R_oeis_a139004_R1_H3_R1_H1_R1_H1_R1_H2_R1
