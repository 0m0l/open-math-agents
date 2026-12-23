import OMAStatements.S_mo_451766
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/- Credit: @bigdegenenergy. -/
namespace OMA.R_mo_451766_R1

open OMA.S_mo_451766 (Space Based Homology ImageSplits)

/-- Prime annihilation of the codomain guarantees an additive retraction
onto the image, even without a cofiber hypothesis. -/
def H1 : Prop :=
  ∀ (h : Homology) {X B : Space} (g : Based X B) (p : ℕ),
    Nat.Prime p → (∀ x : h.obj B, p • x = 0) → ImageSplits h g

/-- The remaining topological construction: a nonzero homology functor
with values of exponent dividing two. -/
def H2 : Prop :=
  ∃ h : Homology, (∃ Z : Space, Nontrivial (h.obj Z)) ∧
    ∀ (Z : Space) (x : h.obj Z), (2 : ℕ) • x = 0

theorem prime_annihilated_images_split : H1 := by
  intro h X B g p hp hann
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let : Module (ZMod p) (h.obj B) := AddCommGroup.zmodModule hann
  let S : Submodule (ZMod p) (h.obj B) := AddSubgroup.toZModSubmodule p (h.map g).range
  obtain ⟨T, hST⟩ := S.exists_isCompl
  let r : h.obj B →+ h.obj B := (S.projection T hST).toAddMonoidHom
  have hr (x : h.obj B) : r x ∈ (h.map g).range :=
    (AddSubgroup.mem_toZModSubmodule p).mp (S.projection_apply_mem hST x)
  refine ⟨r.codRestrict (h.map g).range hr, ?_⟩
  intro y
  exact Subtype.ext (S.projection_apply_of_mem_left hST
    ((AddSubgroup.mem_toZModSubmodule p).mpr y.property))

theorem main : H1 → H2 → type_of% @OMA.S_mo_451766.main := by
  intro split hex
  obtain ⟨h, hnontrivial, hann⟩ := hex
  refine ⟨h, hnontrivial, ?_⟩
  intro A X B f g _
  exact split h g 2 Nat.prime_two (hann B)

end OMA.R_mo_451766_R1
