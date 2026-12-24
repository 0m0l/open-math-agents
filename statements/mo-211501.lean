import Mathlib

/-!
# A compact-by-cyclic counterexample to the just-not-nilpotent-by-compact question
Source: https://mathoverflow.net/questions/211501

The asker asks whether every compactly generated locally compact group that is not
nilpotent-by-compact has a quotient that is just not nilpotent-by-compact.
The answer is no. The witness is the semidirect product of the product of copies
of the order-two group indexed by the integers with the discrete shift group.

A group is nilpotent-by-compact when it has a closed normal nilpotent subgroup
with compact quotient. The statement verifies the topological group and compact
generation conditions and gives, for every closed normal subgroup defining a
non-nilpotent-by-compact quotient, a strictly larger closed normal subgroup still
defining such a quotient. The statement uses closed normals so that quotients
are Hausdorff. The answer on the question page treats polynomial growth and
compact-by-nilpotent.
-/

namespace OMA.S_mo_211501

abbrev ShiftBase := ℤ → Multiplicative (ZMod 2)

abbrev ShiftIndex := Multiplicative ℤ

def shiftAction : ShiftIndex →* MulAut ShiftBase where
  toFun m :=
    { toFun := fun a i => a (i + m.toAdd)
      invFun := fun a i => a (i - m.toAdd)
      left_inv := by intro a; funext i; simp
      right_inv := by intro a; funext i; simp
      map_mul' := by intros; rfl }
  map_one' := by ext a i; simp
  map_mul' := by intro m n; ext a i; simp [add_assoc, add_comm, add_left_comm]

abbrev ShiftGroup := ShiftBase ⋊[shiftAction] ShiftIndex

instance : TopologicalSpace ShiftGroup :=
  TopologicalSpace.induced
    (fun g : ShiftGroup => (g.left, g.right)) inferInstance

def NilpotentByCompact (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (N : Subgroup G) (_ : N.Normal),
    IsClosed (N : Set G) ∧ Group.IsNilpotent N ∧ CompactSpace (G ⧸ N)

theorem main :
    T2Space ShiftGroup ∧ LocallyCompactSpace ShiftGroup ∧ IsTopologicalGroup ShiftGroup ∧
    (∃ S : Set ShiftGroup, IsCompact S ∧ Subgroup.closure S = ⊤) ∧
    ¬ NilpotentByCompact ShiftGroup ∧
    ∀ (N : Subgroup ShiftGroup) [N.Normal], IsClosed (N : Set ShiftGroup) →
      ¬ NilpotentByCompact (ShiftGroup ⧸ N) →
      ∃ (M : Subgroup ShiftGroup) (_ : M.Normal), IsClosed (M : Set ShiftGroup) ∧
        N < M ∧ ¬ NilpotentByCompact (ShiftGroup ⧸ M) := by
  sorry

end OMA.S_mo_211501
