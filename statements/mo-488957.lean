import Mathlib

/-!
# Thick cells in finite partitions of a subset of a group action
Source: https://mathoverflow.net/questions/488957
Credit: @dzako

A set is thick when every finite family of its group translates has nonempty
intersection. The question asks what property of a subset guarantees a thick
cell in every finite partition. Equivalently, that subset belongs to an
invariant ultrafilter for the action on the underlying discrete set. There
is also an intrinsic description by common fixed points for finite families
of group elements. Both characterizations apply to arbitrary actions and
therefore to the transitive actions in the question.

For a finitely generated group or a finite subset, a global fixed point in
the subset characterizes the property. In the transitive action of all
finitely supported permutations on the natural numbers, the qualifying
subsets are precisely the infinite ones. The fixed-ultrafilter criterion
for whole actions also appears at https://mathoverflow.net/a/472951.
-/
noncomputable section
namespace OMA.S_mo_488957
open Set Filter
open scoped Pointwise

def Thick (G : Type*) {X : Type*} [Group G] [MulAction G X] (B : Set X) : Prop :=
  ∀ F : Finset G, ∃ x : X, ∀ g ∈ F, g • x ∈ B

def PartitionThick (G : Type*) {X : Type*} [Group G] [MulAction G X] (A : Set X) : Prop :=
  ∀ r : ℕ, ∀ c : ↥A → Fin (r+1), ∃ i, Thick G {x | ∃ h : x ∈ A, c ⟨x,h⟩=i}

def LocalFixed (G : Type*) {X : Type*} [Group G] [MulAction G X] (A : Set X) : Prop :=
  ∀ F : Finset G, ∃ x ∈ A, ∀ g ∈ F, g • x = x

def InvariantAt (G : Type*) {X : Type*} [Group G] [MulAction G X] (A : Set X) : Prop :=
  ∃ u : Ultrafilter X, A ∈ u ∧ ∀ g : G, Filter.map (g • ·) (u : Filter X) = u

def finiteMoves : Subgroup (Equiv.Perm ℕ) where
  carrier := {g | ∃ N : ℕ, ∀ n ≥ N, g n = n}
  one_mem' := ⟨0,fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨N,hn⟩ ⟨M,hm⟩
    exact ⟨max N M,fun n h => by change a (b n) = n; rw [hm n ((le_max_right _ _).trans h),hn n ((le_max_left _ _).trans h)]⟩
  inv_mem' := by
    rintro a ⟨N,h⟩
    exact ⟨N,fun n hn => by apply a.injective; simpa using (h n hn).symm⟩

def Characterization : Prop :=
  ∀ (G X : Type) [Group G] [MulAction G X] (A : Set X),
    (Thick G A ↔ ∀ F : Finset G, (⋂ g ∈ F, g • A).Nonempty) ∧
    (PartitionThick G A ↔ LocalFixed G A) ∧
    (PartitionThick G A ↔ InvariantAt G A) ∧
    (A.Finite → (PartitionThick G A ↔ ∃ x ∈ A, ∀ g : G, g • x=x)) ∧
    (Group.FG G → (PartitionThick G A ↔ ∃ x ∈ A, ∀ g : G, g • x=x))

theorem main : Characterization ∧
    (∀ x y : ℕ, ∃ g : finiteMoves, g • x = y) ∧
    (∀ A : Set ℕ, PartitionThick finiteMoves A ↔ A.Infinite) := by
  sorry

end OMA.S_mo_488957
end
