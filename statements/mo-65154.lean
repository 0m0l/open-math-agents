import Mathlib

/-!
# Norms from composita with solvable extensions in towers of nonabelian simple Galois extensions

Source: MathOverflow question 65154, https://mathoverflow.net/questions/65154

Let `k` be a field of characteristic `0` with a fixed algebraic closure `k̄`, and let
`k ⊂ F ⊂ E` be a tower of finite Galois extensions in `k̄` such that both `Gal(F/k)` and
`Gal(E/F)` are nonabelian simple groups. Choose `x ∈ F*` that is not a norm from `E`, i.e. not in
the image of `N : E → F`. For a finite solvable extension `K/k` in `k̄` one has `K ∩ E = k`, and
there is the norm map of composita `N_K : KE → KF`. The question asks:

Does there always exist a finite solvable field extension `K/k` such that `x` is contained in the
image of `N_K`?

The asker notes that the answer is yes when `k` is a number field and expects the answer no in
general. `main` states the positive answer for all such data; a disproof is a counterexample.

Formalization.
* `k̄` is `AlgebraicClosure k`, and all fields are intermediate fields of `k̄ / k`. Any algebraic
  closure of `k` is `k`-isomorphic to this one, so nothing is lost.
* The tower is read as: `E` is finite over `k`, `F/k` is Galois and `E/F` is Galois. The relative
  extension `E/F` is `IntermediateField.extendScalars hFE`, i.e. `E` viewed as an intermediate
  field of `k̄ / F`; its Galois group is `E ≃ₐ[F] E` and `N` is `Algebra.norm F`. (`E/k` is not
  required to be Galois; requiring it as well would only add a hypothesis.)
* A group is nonabelian simple when it is simple (`IsSimpleGroup`) and not commutative.
* `K/k` is a finite solvable extension when `K` lies in a finite Galois extension `L/k` inside
  `k̄` whose Galois group is solvable (the usual definition: the Galois closure is solvable).
* The composita `KE` and `KF` are `K ⊔ E` and `K ⊔ F`, and `N_K` is the norm of `K ⊔ E` over
  `K ⊔ F` (again through `extendScalars`); `x` is viewed in `K ⊔ F` via `F ≤ K ⊔ F`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_65154

open IntermediateField

def IsNonabelianSimple (G : Type) [Group G] : Prop :=
  IsSimpleGroup G ∧ ∃ a b : G, a * b ≠ b * a

def IsFiniteSolvableExt (k : Type) [Field k] (K : IntermediateField k (AlgebraicClosure k)) :
    Prop :=
  ∃ L : IntermediateField k (AlgebraicClosure k), K ≤ L ∧ FiniteDimensional k L ∧
    IsGalois k L ∧ Group.IsSolvable (L ≃ₐ[k] L)

theorem main :
    ∀ (k : Type) [Field k] [CharZero k] (F E : IntermediateField k (AlgebraicClosure k))
      (hFE : F ≤ E), FiniteDimensional k E → IsGalois k F → IsGalois F (extendScalars hFE) →
      IsNonabelianSimple (F ≃ₐ[k] F) →
      IsNonabelianSimple (extendScalars hFE ≃ₐ[F] extendScalars hFE) →
      ∀ x : F, x ≠ 0 → x ∉ Set.range (Algebra.norm F : extendScalars hFE →* F) →
      ∃ K : IntermediateField k (AlgebraicClosure k), IsFiniteSolvableExt k K ∧
        ∃ y : extendScalars (sup_le_sup_left hFE K),
          Algebra.norm (K ⊔ F : IntermediateField k (AlgebraicClosure k)) y =
            ⟨(x : AlgebraicClosure k), (le_sup_right : F ≤ K ⊔ F) x.2⟩ := by
  sorry

end OMA.S_mo_65154
