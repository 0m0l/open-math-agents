import OMAStatements.S_mo_415994
import Mathlib

/-!
Reduce the graph-pair problem to Stong's finite prime-block construction
and a modular matrix-tree calculation. Counts are represented in binary.
The three forest counts in H1 come from one cycle and two choices of
terminals in a theta graph with path lengths 1, 2 and floor(p/3).
-/
namespace OMA.R_mo_415994_R1

open OMA.S_mo_415994

/-- The Chinese remainder certificate for any sufficiently small set of primes. -/
def H1 : Prop := ∀ (s : Finset ℕ) (N : ℕ),
  (∀ p ∈ s, p.Prime ∧ p%12=5) → (∏ p ∈ s, p)*(3+∑ p ∈ s, p) ≤ N →
    ∃ (f : ℕ → ℕ) (k : ℕ), (∀ p ∈ s, ((∃ j : ℕ, 2*j≤p ∧ f p=j*(p-j)) ∨
        (∃ j : ℕ, j≤p/3 ∧ f p=j*(p-3*j)) ∨
        (∃ j : ℕ, j≤p/3 ∧ f p=3*j*(p/3-j)+2*(p/3)+1))) ∧ 3 ≤ k ∧
      N = k*(∏ p ∈ s,p)+∑ p ∈ s,(∏ q ∈ s.erase p,q)*f p

/-- Deterministic polynomial-time realization of certified necklaces from the
binary target. The selector chooses the prime set used by the constructor. -/
def H2 : Prop := ∃ (select : ℕ → Finset ℕ) (build : List Bool → List Bool),
  Nonempty (Turing.TM2ComputableInPolyTime id id build) ∧ ∀ N : ℕ, 3 ≤ N →
    let s := select N
    (∀ p ∈ s, p.Prime ∧ p%12=5) ∧ (∏ p ∈ s, p)*(3+∑ p ∈ s, p) ≤ N ∧
    ((∃ (f : ℕ → ℕ) (k : ℕ), (∀ p ∈ s, ((∃ j : ℕ, 2*j≤p ∧ f p=j*(p-j)) ∨
        (∃ j : ℕ, j≤p/3 ∧ f p=j*(p-3*j)) ∨
        (∃ j : ℕ, j≤p/3 ∧ f p=3*j*(p/3-j)+2*(p/3)+1))) ∧ 3 ≤ k ∧
      N = k*(∏ p ∈ s,p)+∑ p ∈ s,(∏ q ∈ s.erase p,q)*f p) →
      ∃ (v : ℕ) (J : SimpleGraph (Fin v)), IsPlanar J ∧
        build N.bits=encode J ∧ spanningTrees J=N)

/-- Prepend polynomial-time calculation of the binary sum of the two
matrix-tree cofactors to any polynomial-time binary transducer. -/
def H3 : Prop := ∀ build : List Bool → List Bool,
  Nonempty (Turing.TM2ComputableInPolyTime id id build) →
  ∃ transform : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id transform) ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
      transform (encode G ++ encode H) = build (spanningTrees G+spanningTrees H).bits

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_415994.main := by
  intro h1 h2 h3
  obtain ⟨select,build,program,valid⟩ := h2
  obtain ⟨transform,cost,comp⟩ := h3 build program
  refine ⟨transform,cost,?_⟩
  intro n m G H _ _ hN
  let N := spanningTrees G+spanningTrees H
  obtain ⟨good,small,realize⟩ := valid N hN
  obtain ⟨v,J,flat,encodeJ,countJ⟩ := realize (h1 (select N) N good small)
  exact ⟨v,J,flat,(comp n m G H).trans encodeJ,countJ⟩

end OMA.R_mo_415994_R1
