import FormalConjectures.Wikipedia.JacobianConjecture
import Mathlib

/-
# The plane Jacobian conjecture over finitely generated coefficient fields

Use the finitely generated base fields of OpenAI's Vojta and strong
Bombieri–Lang development (lean/OAI/NumberTheory/Vojta/Main.lean at
0a7d702ba75db81ba09de7600adeefcd637588c1) as a restriction on the
coefficient field. This does not use its arithmetic conclusions.

Descend the plane map together with its determinant constant. Over the
smaller field we need only generate the two coordinate functions. Extending
scalars carries those representations back. Surjectivity of substitution
forces injectivity by the strict drop in Krull dimension for a nonzero kernel.
-/

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R2

open MvPolynomial RegularFunction

/-- Simultaneous descent for a finite polynomial family and a marked scalar. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n m : ℕ)
    (F : Fin m → MvPolynomial (Fin n) K) (c : K),
    ∃ L : IntermediateField ℚ K, L.FG ∧ c ∈ L ∧
      ∃ G : Fin m → MvPolynomial (Fin n) L,
        ∀ i, MvPolynomial.map L.val.toRingHom (G i) = F i

/-- Coordinate generation over finitely generated extensions of the rationals. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG →
    ∀ (F : RegularFunction K (Fin 2) (Fin 2)) (c : K),
      c ≠ 0 → F.Jacobian.det = C c →
      ∀ i : Fin 2, ∃ p : MvPolynomial (Fin 2) K, bind₁ F p = X i

lemma twoSided {K : Type} [Field K] (F : RegularFunction K (Fin 2) (Fin 2))
    (h : ∀ i, ∃ p, bind₁ F p = X i) :
    ∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id K (Fin 2) ∧ F.comp G = RegularFunction.id K (Fin 2) := by
  choose G hG using h
  have right (p : MvPolynomial (Fin 2) K) : bind₁ F (bind₁ G p) = p := by
    rw [bind₁_bind₁, show (fun i => bind₁ F (G i)) = X from funext hG, bind₁_X_left]
    rfl
  have surj : Function.Surjective (bind₁ F).toRingHom := fun p => ⟨_, right p⟩
  have inj : Function.Injective (bind₁ F) := by
    intro a b hab
    by_contra hne
    have hz : (bind₁ F).toRingHom (a-b) = 0 := by
      change bind₁ F (a-b) = 0
      rw [map_sub, hab, sub_self]
    have drop := ringKrullDim_succ_le_of_surjective (bind₁ F).toRingHom surj
      (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hne)) hz
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin] at drop
    norm_num at drop
  refine ⟨G, ?_, funext hG⟩
  funext i
  apply inj
  change bind₁ F (bind₁ G (F i)) = bind₁ F (X i)
  rw [right, bind₁_X_right]

theorem main : H1 → H2 → type_of% @JacobianConjecture.jacobian_conjecture_two_variables := by
  intro h1 h2 K _ _ F hu
  obtain ⟨c, hc, he⟩ := (JacobianConjecture.sanity_check_condition_1 F).mp hu
  obtain ⟨L,hfg,hl,G,hG⟩ := h1 K 2 2 F c
  let e := L.val.toRingHom
  let b : L := ⟨c,hl⟩
  have hb : b ≠ 0 := fun h => hc (congrArg Subtype.val h)
  have heq : (RegularFunction.Jacobian G).det = C b := by
    apply MvPolynomial.map_injective e e.injective
    rw [map_C, show e b = c from rfl, ← he]
    simp only [RegularFunction.Jacobian, Matrix.det_fin_two, Matrix.of_apply,
      map_sub, map_mul, ← pderiv_map, e, hG]
  have hfg' : (⊤ : IntermediateField ℚ L).FG :=
    IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hfg)
  apply twoSided
  intro i
  obtain ⟨p, hp⟩ := h2 L hfg' G b hb heq i
  refine ⟨MvPolynomial.map e p, ?_⟩
  have hp' := congrArg (MvPolynomial.map e) hp
  simpa only [map_bind₁, map_X, e, hG] using hp'

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R2
