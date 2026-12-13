import Mathlib

/-!
# What are these sets in Freyd's model?

Source: https://mathoverflow.net/questions/83389
Credit: @bufoproover

In the site for Freyd's model of ZF without choice, the objects are the
nonempty finite initial segments {1, …, n}, indexed by n ≥ 1. Lean's
`Fin n` encodes this segment by sending i to i + 1. An arrow m → n exists
only when n ≤ m and is a retraction of the initial-segment inclusion:
it fixes each point of {1, …, n}.

Use the double-negation topology: a sieve covers if every arrow into
its object has a further restriction in the sieve. Let F_n be the
sheafification of A(-, n). These are the objects that the source views
as sets of subsets of the natural numbers object in its counterexample
to choice. What do their elements look like? The question is interpreted
using generalized elements F_m → F_n, equivalently sections at stage m,
for every pair of positive indices, not just global elements.

The description to establish is that such a section is a family of
double-negation-closed sieves on m, one for each retraction a : m → n.
The sieves are pairwise disjoint and their union covers m; individual
sieves may be empty. There is no section when m < n, since the empty
family does not cover. Restriction along f : k → m pulls back each
sieve along f and changes its label from a to a ∘ f.
-/

namespace OMA.S_mo_83389

open CategoryTheory

def Stage : Type := {n : ℕ // 0 < n}

abbrev Retraction (m n : Stage) : Type :=
  {f : Fin m.1 → Fin n.1 //
    n.1 ≤ m.1 ∧ ∀ i : Fin m.1, i.val < n.1 → (f i).val = i.val}

abbrev freydCategory : Category.{0} Stage where
  Hom := Retraction
  id m := ⟨id, le_rfl, fun _ _ => rfl⟩
  comp f g :=
    ⟨fun i => g.1 (f.1 i), le_trans g.2.1 f.2.1, by
      intro i hi
      have h := f.2.2 i (lt_of_lt_of_le hi g.2.1)
      exact (g.2.2 (f.1 i) (by simpa only [h] using hi)).trans h⟩
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

noncomputable def doubleNegation : @GrothendieckTopology Stage freydCategory :=
  @GrothendieckTopology.dense Stage freydCategory

abbrev SievePartition (m n : Stage) : Type :=
  letI := freydCategory
  {S : (m ⟶ n) → Sieve m //
    (∀ a, doubleNegation.IsClosed (S a)) ∧
    (∀ (k : Stage) (g : k ⟶ m) (a b : m ⟶ n),
      (S a).arrows g → (S b).arrows g → a = b) ∧
    (⨆ a, S a) ∈ doubleNegation.sieves m}

theorem main :
    letI := freydCategory
    let L := presheafToSheaf doubleNegation (Type 0)
    let F := fun n : Stage => L.obj (yoneda.obj n)
    ∀ n : Stage,
      ∃ e : ∀ m : Stage, (F m ⟶ F n) ≃ SievePartition m n,
        ∀ (k m : Stage) (f : k ⟶ m) (x : F m ⟶ F n)
          (b : k ⟶ n) (l : Stage) (g : l ⟶ k),
          ((e k (L.map (yoneda.map f) ≫ x)).1 b).arrows g ↔
            ∃ a : m ⟶ n, f ≫ a = b ∧ ((e m x).1 a).arrows (g ≫ f) := by
  sorry

end OMA.S_mo_83389
