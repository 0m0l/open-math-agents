import Mathlib

/-!
https://mathoverflow.net/questions/275978

Can the regular simultaneous conjugacy classes of traceless complex matrix
triples be represented by a global holomorphic family indexed by their
unordered joint eigenvalues? We pull the family back to the ordered
configuration space, so it must be permutation invariant. Distinct joint
eigenvalues give regularity and zero sum gives tracelessness. A single
conjugating matrix for all three diagonal matrices expresses the orbit
condition. An invertible conjugator can be made special linear by rescaling
one eigenvector. Such a section is automatically transverse since its
composition with the orbit parameter map is the identity. The question is
posed for arbitrary matrix size; n+2 runs through all nontrivial sizes.
There is no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_275978
noncomputable section

abbrev Config (n : ℕ) := Fin n → Fin 3 → ℂ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def regular (n : ℕ) : Set (Config n) :=
  {p | Function.Injective p ∧ ∑ i, p i = 0}

def HasFamily (n : ℕ) : Prop :=
  ∃ F : Config n → Fin 3 → Mat n,
    (∀ d i j, DifferentiableOn ℂ (fun p => F p d i j) (regular n)) ∧
    (∀ p ∈ regular n, ∀ σ : Equiv.Perm (Fin n), F (p ∘ σ) = F p) ∧
    ∀ p ∈ regular n, ∃ U : (Mat n)ˣ, ∀ d,
      F p d = (U : Mat n) * Matrix.diagonal (fun i => p i d) * (↑U⁻¹ : Mat n)

theorem main : ∀ n : ℕ, HasFamily (n+2) := by sorry

end
end OMA.S_mo_275978
