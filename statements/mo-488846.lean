import Mathlib

namespace OMA.MO488846Exit

noncomputable section

open CategoryTheory
open scoped unitInterval

universe u v

variable {X : Type u} {P : Type v} [TopologicalSpace X] [PartialOrder P]

/-- A point of a space labelled by a poset of strata. The separate type makes
the quiver of exit paths independent of other structures on the points. -/
structure Vertex (label : X → P) where
  point : X

instance (label : X → P) : Quiver (Vertex label) where
  Hom a b := {p : Path a.point b.point // Monotone (label ∘ p)}

variable {label : X → P}

def constantPath (a : Vertex label) : a ⟶ a :=
  ⟨Path.refl a.point, fun _ _ _ => le_rfl⟩

def joinPath {a b c : Vertex label} (p : a ⟶ b) (q : b ⟶ c) : a ⟶ c := by
  refine ⟨p.val.trans q.val, ?_⟩
  intro s t hst
  have hreal : (s : ℝ) ≤ (t : ℝ) := hst
  simp only [Function.comp_apply, Path.trans_apply]
  split_ifs with hs ht ht
  · apply p.property
    change 2 * (s : ℝ) ≤ 2 * (t : ℝ)
    linarith
  · calc
      _ ≤ label (p.val 1) := p.property unitInterval.le_one'
      _ = label (q.val 0) := by rw [Path.target, Path.source]
      _ ≤ _ := q.property unitInterval.nonneg'
  · exact (hs (hreal.trans ht)).elim
  · apply q.property
    change 2 * (s : ℝ) - 1 ≤ 2 * (t : ℝ) - 1
    linarith

abbrev Word (label : X → P) := Paths (Vertex label)

abbrev pointAsWord (a : Vertex label) : Word label :=
  (Paths.of (Vertex label)).obj a

def edge {a b : Vertex label} (p : a ⟶ b) : pointAsWord a ⟶ pointAsWord b :=
  (Paths.of (Vertex label)).map p

/-- Generators and relations for the ordinary exit path category. In particular
the homotopies are endpoint fixed and every time slice is an exit path. -/
inductive ExitRel (label : X → P) : HomRel (Word label)
  | constant (a : Vertex label) : ExitRel label (edge (constantPath a)) (𝟙 (pointAsWord a))
  | join {a b c : Vertex label} (p : a ⟶ b) (q : b ⟶ c) :
      ExitRel label (edge p ≫ edge q) (edge (joinPath p q))
  | homotopy {a b : Vertex label} (p q : a ⟶ b) (H : p.val.Homotopy q.val)
      (h : ∀ t, Monotone (label ∘ H.eval t)) : ExitRel label (edge p) (edge q)

abbrev Exit (label : X → P) := CategoryTheory.Quotient (ExitRel label)

end
end OMA.MO488846Exit

open CategoryTheory

namespace OMA.Orbit488846

/-- The usual category of homogeneous left G-sets. Its morphisms are the
equivariant maps in Mathlib's category of actions on types. -/
def cosetAction {G : Type} [Group G] (H : Subgroup G) : Action Type G :=
  Action.ofMulAction G (G ⧸ H)

abbrev OrbitCategory (G : Type) [Group G] :=
  InducedCategory (Action Type G) (@cosetAction G _)

end OMA.Orbit488846

namespace OMA.S_mo_488846

open CategoryTheory
open OMA.MO488846Exit OMA.Orbit488846

universe u v

/-- The orbit category of the discrete permutation group of the integers
is not the exit path category of any poset-stratified space.
Source https://mathoverflow.net/questions/488846. -/
theorem main :
    ∀ (X : Type u) (P : Type v) [TopologicalSpace X] [PartialOrder P] (label : X → P),
    @Continuous X P inferInstance (Topology.upperSet P) label →
    IsEmpty (OrbitCategory (Equiv.Perm ℤ) ≌ Exit label) := by
  sorry

end OMA.S_mo_488846
