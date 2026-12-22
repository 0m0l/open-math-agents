import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Centralizers of automorphisms of simple groups

Source: https://mathoverflow.net/questions/154174 (maryam)
Credit: @samuelkahessay

The question asks for the structure of the centralizer in Aut(S).
Give a uniform extension description for every finite nonabelian simple
group. This includes every finite simple group of Lie type, with no
restriction on σ, in particular diagonal and graph automorphisms.

The kernel is the fixed subgroup of S, embedded by inner automorphisms.
The quotient is the stabilizer in Out(S) of the inner conjugacy class
of σ. The membership test below works with any lift of an outer class.
For an inner σ it reduces to stabilization of an ordinary conjugacy
class in S. For any choice of centralizing lifts t, the last clauses
give unique coordinates and the multiplication rule, including the
factor z that measures the failure of t to be a homomorphism.
-/

namespace OMA.S_mo_154174

variable {S : Type} [Group S]

abbrev fixed (σ : MulAut S) : Subgroup S :=
  σ.toMonoidHom.eqLocus (MonoidHom.id S)

abbrev innerAut (S : Type) [Group S] : Subgroup (MulAut S) := (MulAut.conj (G := S)).range

instance innerNormal : (innerAut S).Normal where
  conj_mem := by
    rintro _ ⟨s, rfl⟩ τ
    exact ⟨τ s, by ext x; simp [MulAut.mul_apply, MulAut.conj_apply]⟩

abbrev outerMap (S : Type) [Group S] := QuotientGroup.mk' (innerAut S)

theorem main :
    ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    ∀ σ : MulAut S, ∃ H : Subgroup (MulAut S ⧸ innerAut S),
      (∀ τ : MulAut S, outerMap S τ ∈ H ↔
        ∃ s : S, τ * σ * τ⁻¹ = MulAut.conj s * σ * (MulAut.conj s)⁻¹) ∧
      (∀ a : S, σ = MulAut.conj a → ∀ τ : MulAut S,
        outerMap S τ ∈ H ↔ IsConj a (τ a)) ∧
      ∃ E : GroupExtension (fixed σ) (Subgroup.centralizer {σ}) H,
        (∀ x : fixed σ, (E.inl x : MulAut S) = MulAut.conj (x : S)) ∧
        (∀ τ : Subgroup.centralizer {σ}, (E.rightHom τ : MulAut S ⧸ innerAut S) = outerMap S τ) ∧
        ∀ t : E.Section,
          Function.Bijective (fun p : fixed σ × H => E.inl p.1 * t p.2) ∧
          (∀ h : H, ∀ y : fixed σ, (E.conjAct (t h) y : S) = (t h : MulAut S) y) ∧
          ∀ h k : H, ∃ z : fixed σ, E.inl z = t h * t k * (t (h * k))⁻¹ ∧
            ∀ x y : fixed σ, (E.inl x * t h) * (E.inl y * t k) =
              E.inl (x * E.conjAct (t h) y * z) * t (h * k) := by
  sorry

end OMA.S_mo_154174
