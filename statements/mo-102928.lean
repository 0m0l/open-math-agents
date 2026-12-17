import Mathlib

/-!
# Conjugacy classes and irreducible characters of a finite monoid

Source https://mathoverflow.net/questions/102928

The two algebras are the center of the semisimple quotient of the complex
monoid algebra and the algebra of class functions. The character of a
Wedderburn block is the trace of the action on its column module. These
modules represent the simple modules, since the Jacobson radical annihilates
every simple module. The theorem takes the McAlister and Rhodes–Zalcstein
character basis theorem stated in the question as input, in these coordinates.
-/

namespace OMA.S_mo_102928

/-- The semisimple quotient of the complex monoid algebra. -/
abbrev SemisimpleQuotient (M : Type) [Monoid M] :=
  MonoidAlgebra ℂ M ⧸ Ring.jacobson (MonoidAlgebra ℂ M)

noncomputable abbrev Center (M : Type) [Monoid M] := Subalgebra.center ℂ (SemisimpleQuotient M)

abbrev Blocks {I : Type} (d : I → ℕ) := ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ

/-- The image of a monoid element in the semisimple quotient. -/
noncomputable def image {M : Type} [Monoid M] (m : M) : SemisimpleQuotient M :=
  Ideal.Quotient.mk _ (MonoidAlgebra.single m 1)

/-- A positive idempotent power of a monoid element. -/
def IsIdempotentPower {M : Type} [Monoid M] (m e : M) : Prop :=
  ∃ k : ℕ, 0 < k ∧ e = m ^ k ∧ e * e = e

/-- The relation in the question, using the unique positive idempotent powers. -/
def CharacterConjugate {M : Type} [Monoid M] (m n : M) : Prop :=
  ∃ a b e f : M, IsIdempotentPower m e ∧ IsIdempotentPower n f ∧
    a * b = m * e ∧ b * a = n * f

/-- The ordinary irreducible character obtained from a matrix block. -/
noncomputable def blockCharacter {M I : Type} [Monoid M] {d : I → ℕ}
    (e : SemisimpleQuotient M ≃ₐ[ℂ] Blocks d) (i : I) (m : M) : ℂ :=
  Matrix.trace (e (image m) i)

/-- A perfect pairing of the two algebras realizes both sets as their algebra
points. A conjugacy class corresponds to the central element whose trace
on each simple module is the value of its character on that class. In the
other direction, a central algebra point corresponds to the character
normalized by its degree. The coefficient pairing on any lift to the
monoid algebra characterizes the pairing without a choice of blocks. -/
theorem main :
    ∀ (M : Type) [Monoid M] [Finite M] (r : Setoid M)
      (hr : ∀ m n, r.r m n ↔ CharacterConjugate m n),
    (∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, d i ≠ 0) ∧
      Nonempty (SemisimpleQuotient M ≃ₐ[ℂ] Blocks d)) ∧
    ∀ (I : Type) [Finite I] (d : I → ℕ) (_ : ∀ i, d i ≠ 0)
      (e : SemisimpleQuotient M ≃ₐ[ℂ] Blocks d)
      (b : Module.Basis I ℂ (Quotient r → ℂ))
      (_ : ∀ i m, b i (Quotient.mk r m) = blockCharacter e i m),
    ∃ (c : Center M ≃ₐ[ℂ] (I → ℂ))
      (p : Center M ≃ₗ[ℂ] Module.Dual ℂ (Quotient r → ℂ)),
      (∀ (z : Center M) i, e (z : SemisimpleQuotient M) i = Matrix.scalar _ (c z i)) ∧
      (∀ z i, p z (b i) = Matrix.trace (e (z : SemisimpleQuotient M) i)) ∧
      (∀ z i, p z ((d i : ℂ)⁻¹ • b i) = c z i) ∧
      (∀ (z : Center M) (a : MonoidAlgebra ℂ M),
        Ideal.Quotient.mk (Ring.jacobson (MonoidAlgebra ℂ M)) a =
          (z : SemisimpleQuotient M) →
        p z = a.coeff.sum fun m t =>
          t • (Pi.evalAlgHom ℂ (fun _ : Quotient r => ℂ) (Quotient.mk r m)).toLinearMap) ∧
      Function.Bijective
        (fun i : I => (Pi.evalAlgHom ℂ (fun _ : I => ℂ) i).comp c.toAlgHom) ∧
      Function.Bijective (Pi.evalAlgHom ℂ (fun _ : Quotient r => ℂ)) ∧
      (∀ m (z : Center M),
        z = p.symm ((Pi.evalAlgHom ℂ (fun _ : Quotient r => ℂ)
          (Quotient.mk r m)).toLinearMap) ↔
        ∀ i, Matrix.trace (e (z : SemisimpleQuotient M) i) = blockCharacter e i m) ∧
      (∀ m n,
        p.symm ((Pi.evalAlgHom ℂ (fun _ : Quotient r => ℂ)
          (Quotient.mk r m)).toLinearMap) =
        p.symm ((Pi.evalAlgHom ℂ (fun _ : Quotient r => ℂ)
          (Quotient.mk r n)).toLinearMap) ↔ CharacterConjugate m n) := by sorry

end OMA.S_mo_102928
