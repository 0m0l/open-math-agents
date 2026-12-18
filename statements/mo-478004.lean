import Mathlib

namespace OMA.S_mo_478004

abbrev Qbar := AlgebraicClosure ℚ

def unramifiedOutside (E : IntermediateField ℚ Qbar) (T : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∉ T →
    Algebra.IsUnramifiedIn (integralClosure ℤ E) (Ideal.span {(p : ℤ)})

noncomputable def maximalUnramifiedExtension (T : Finset ℕ) : IntermediateField ℚ Qbar :=
  ⨆ E : {E : IntermediateField ℚ Qbar //
      FiniteDimensional ℚ E ∧ IsGalois ℚ E ∧ unramifiedOutside E T},
    E.val

abbrev galoisGroup (T : Finset ℕ) :=
  maximalUnramifiedExtension T ≃ₐ[ℚ] maximalUnramifiedExtension T

noncomputable def restrictionKernel (S : Finset ℕ) (q : ℕ) :
    Subgroup (galoisGroup (insert q S)) :=
  (IntermediateField.restrict (show
      maximalUnramifiedExtension S ≤ maximalUnramifiedExtension (insert q S) from by
    apply iSup_le
    intro E
    exact le_iSup_of_le ⟨E.val, E.property.1, E.property.2.1, fun p hp hout =>
      E.property.2.2 p hp (fun h => hout (Finset.mem_insert_of_mem h))⟩ le_rfl)).fixingSubgroup

noncomputable def absoluteInertia (P : Ideal (integralClosure ℤ Qbar)) :
    Subgroup (Qbar ≃ₐ[ℚ] Qbar) :=
  P.inertia (Qbar ≃ₐ[ℚ] Qbar)

/--
Question 1 of https://mathoverflow.net/questions/478004, asked by kindasorta.
For a finite set of primes S and a prime q outside S, is the kernel of restriction from
G_{S ∪ {q}} to G_S isomorphic to absolute inertia at q?

The opening sentence specifies a finite set of rational primes T. We take K_T to be the
compositum in an algebraic closure of the finite Galois extensions of ℚ unramified at each
finite prime outside T. Lukas Heger's interpretation via the étale fundamental group of
Spec ℤ[1/q] uses this finite-place convention. The short exact sequence in the question
gives the kernel as the subgroup fixing K_S pointwise. For the absolute inertia in
Question 1, we use a prime ideal of the algebraic integers over (q). Such primes are
conjugate, so the statement allows any choice. Isomorphism is in the Krull topology,
as in the comment's comparison of profinite groups. The finite-set quantifier includes
the empty set used in https://mathoverflow.net/questions/478004#comment-1262450.

Not stated here: Question 2 writes the inflation arrow in the opposite direction from
standard inflation, and the intended weight hypotheses are unspecified.

Numerical controls with PARI/GP. The polynomial x^5 - 3x^4 - 9x^3 - 2x^2 + 3x + 1 has
prime discriminant 202817, five real roots and splitting group S5. For S empty and
q = 202817 this gives the nonsolvable finite quotient in the comment, compared with
the prosolvable absolute inertia group. The polynomial x^3 - 4x + 1 has prime discriminant
229, three real roots and splitting group S3. For S empty and q = 229 this gives a
noncyclic quotient of order 6, whereas a continuous quotient of I_229 of order 6 would
factor through procyclic tame inertia.
-/
theorem main :
    ∀ (S : Finset ℕ) (_ : ∀ p ∈ S, Nat.Prime p) (q : ℕ) (_ : Nat.Prime q) (_ : q ∉ S)
      (P : Ideal (integralClosure ℤ Qbar)) (_ : P.IsPrime)
      (_ : P.LiesOver (Ideal.span {(q : ℤ)})),
      Nonempty (restrictionKernel S q ≃ₜ* absoluteInertia P) := by
  sorry

end OMA.S_mo_478004
