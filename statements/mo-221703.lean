import Mathlib

/-!
Source: https://mathoverflow.net/questions/221703

Does there exist a countable discrete group whose full group C*-algebra is
not MF? Here MF means that the algebra embeds as a complex star algebra into
a bounded product of complex matrix algebras modulo the sequences that tend
to zero in operator norm.

We express the embedding on the dense complex group algebra. For every
finite complex linear combination of group elements, its universal norm
must equal the limsup of the corresponding operator norms in the matrix
sequence. This is the quotient norm. The group generators must map to
unitary matrices with multiplicative defects tending to zero. A unital
embedding gives such representatives by polar decomposition (a nonunital
embedding can first be restricted to the matrix corners given by its unit
projection). Conversely, the matrix sequences define a norm-preserving
star homomorphism on the group algebra, which extends to its completion.

The universal norm is computed from unit vectors of representations on
complex Hilbert spaces. Spaces in Type suffice: for computing the norm on
any vector it suffices to use the closed span of its countable group orbit.
-/

namespace OMA.S_mo_221703

open Filter
open scoped Topology

noncomputable def opDist {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
    ((u : Matrix (Fin n) (Fin n) ℂ) - (v : Matrix (Fin n) (Fin n) ℂ))‖

noncomputable def fullNorm {G : Type} [Group G] (s : Finset G) (a : G → ℂ) : ℝ :=
  sSup { r : ℝ |
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (ρ : G →* E ≃ₗᵢ[ℂ] E) (v : E),
      ‖v‖ ≤ 1 ∧ r = ‖∑ g ∈ s, a g • ρ g v‖ }

def IsFullMF (G : Type) [Group G] : Prop :=
  ∃ (d : ℕ → ℕ) (U : ∀ n, G → Matrix.unitaryGroup (Fin (d n)) ℂ),
    (∀ n, U n 1 = 1) ∧
    (∀ g h, Tendsto (fun n => opDist (U n (g * h)) (U n g * U n h)) atTop (𝓝 0)) ∧
    ∀ (s : Finset G) (a : G → ℂ),
      limsup (fun n => ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (∑ g ∈ s, a g • (U n g : Matrix (Fin (d n)) (Fin (d n)) ℂ))‖) atTop =
          fullNorm s a

theorem main : ∃ (G : Type) (_ : Group G), Countable G ∧ ¬ IsFullMF G := by
  sorry

end OMA.S_mo_221703
