import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Counting conjugacy classes of cyclic subgroups in two matrix groups

N. Snanou, MathOverflow 245325. https://mathoverflow.net/questions/245325 (CC BY-SA).

In the product, take the sum over a *single* coprime generator power. The two field
matrix factors can then be counted separately, with the least common multiple of
the two element orders required to equal pq. In the second group the modulus is
p^m with m the multiplicative order of p modulo k. Its formula uses only matrices
over the prime field. The final assertion allows every positive exponent m in this
reduction. All counts refer to conjugacy of actual subgroups of the stated groups.
-/

namespace OMA.S_mo_245325
open Subgroup MulAction
noncomputable section

/-- A subgroup of the ambient group with a generator of the specified order. -/
def CyclicSub (G : Type*) [Group G] (k : ℕ) :=
  {H : Subgroup G // ∃ x : G, orderOf x = k ∧ Subgroup.zpowers x = H}

instance {G : Type*} [Group G] [Finite G] (k : ℕ) : Finite (CyclicSub G k) :=
  Finite.of_injective (fun H => (H.val : Set G)) (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

def conjugate {G : Type*} [Group G] (k : ℕ) (g : G) (H : CyclicSub G k) : CyclicSub G k :=
  ⟨H.val.map (MulAut.conj g).toMonoidHom, by
    obtain ⟨x,hx,hH⟩ := H.property
    refine ⟨MulAut.conj g x, ((MulAut.conj g).orderOf_eq x).trans hx, ?_⟩
    rw [← hH, MonoidHom.map_zpowers]
    rfl⟩

instance {G : Type*} [Group G] (k : ℕ) : MulAction G (CyclicSub G k) where
  smul := conjugate k
  one_smul H := by
    apply Subtype.ext
    change H.val.map (MulAut.conj 1).toMonoidHom = H.val
    rw [show (MulAut.conj (1:G)).toMonoidHom = MonoidHom.id G by ext; simp]
    exact Subgroup.map_id _
  mul_smul g h H := by
    apply Subtype.ext
    change H.val.map (MulAut.conj (g*h)).toMonoidHom =
      (H.val.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom
    rw [Subgroup.map_map, map_mul]
    rfl

def classCount (G : Type*) [Group G] (k : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient G (CyclicSub G k))

def fixedGen {G : Type*} [Group G] (k : ℕ) (g : G) (a : Fin k) : ℕ :=
  Nat.card {x : G // orderOf x = k ∧ g*x*g⁻¹ = x^a.val}

end
end OMA.S_mo_245325

namespace OMA.S_mo_245325
open Finset
noncomputable section

def twistedOrder (G : Type*) [Group G] [Fintype G] (d a : ℕ) : ℕ :=
  ∑ g : G, Nat.card {x : G // orderOf x = d ∧ g*x*g⁻¹ = x^a}

abbrev OrderPairs (k : ℕ) := {d : Fin (k+1) × Fin (k+1) // d.1.val.lcm d.2.val = k}

def productAnswer (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H] (k : ℕ) : ℕ :=
  (∑ a : Fin k, if a.val.Coprime k then ∑ d : OrderPairs k,
     twistedOrder G d.1.1.val a.val * twistedOrder H d.1.2.val a.val else 0) /
    ((Fintype.card G * Fintype.card H) * k.totient)

end
end OMA.S_mo_245325

namespace OMA.S_mo_245325
noncomputable section

abbrev matrixGroup (n q : ℕ) := Matrix.GeneralLinearGroup (Fin n) (ZMod q)

def localAnswer (p n k : ℕ) [NeZero p] : ℕ :=
  (∑ g : matrixGroup n p, ∑ a : Fin k, if a.val.Coprime k then fixedGen k g a else 0) /
   (Fintype.card (matrixGroup n p) * k.totient)

end
end OMA.S_mo_245325

namespace OMA.S_mo_245325
noncomputable section

theorem main :
    (∀ (p q n m : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ q → 0 < n → 0 < m →
      classCount (matrixGroup n p × matrixGroup m q) (p*q) =
        productAnswer (matrixGroup n p) (matrixGroup m q) (p*q)) ∧
    (∀ (p n k : ℕ) [Fact p.Prime], 0 < n → 0 < k → ∀ hc : k.Coprime p,
      classCount (matrixGroup n (p ^ orderOf (ZMod.unitOfCoprime p hc.symm))) k =
        localAnswer p n k) ∧
    (∀ (p n k m : ℕ) [Fact p.Prime], 0 < k → k.Coprime p → 0 < m →
      classCount (matrixGroup n (p^m)) k = localAnswer p n k) := by
  sorry

end
end OMA.S_mo_245325
