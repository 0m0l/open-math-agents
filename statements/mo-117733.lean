import Mathlib

/-!
# Kuranishi map, group cohomology and the bar complex

Source: https://mathoverflow.net/questions/117733/kuranishi-map-group-cohomology-and-the-bar-complex

The conjugacy quotient has the quotient of the pointwise topology on representations
of the discrete group. The first conclusion identifies the multiplicative Bianchi
identity. The second conclusion rules out the proposed local model for the full
generality of the source, even with a circle as the compact Lie group.
-/

open scoped Manifold

noncomputable section

namespace OMA.S_mo_117733

/-- The multiplicative defect, with the order of multiplication fixed by the bar faces. -/
def curvature {P G : Type} [Group P] [Group G] (b : P → G) (x y : P) : G :=
  b x * b y * (b (x * y))⁻¹

abbrev Source := Multiplicative (ℕ →₀ ZMod 2)
abbrev Representations := Source →* Circle

instance representationTopology : TopologicalSpace Representations :=
  .induced (fun b => (b : Source → Circle)) inferInstance

def conjugate (g : Circle) (b : Representations) : Representations :=
  (MulAut.conj g).toMonoidHom.comp b

def conjugacy : Setoid Representations where
  r b c := ∃ g : Circle, conjugate g b = c
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro b
      exact ⟨1, by ext x; simp [conjugate]⟩
    · rintro b c ⟨g, rfl⟩
      exact ⟨g⁻¹, by ext x; simp [conjugate, MulAut.conj_apply, mul_assoc]⟩
    · rintro b c d ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, by ext x; simp [conjugate, MulAut.conj_apply, mul_assoc]⟩

abbrev Characters := Quotient conjugacy

def character (b : Representations) : Characters :=
  Quotient.mk conjugacy b

noncomputable abbrev tangentRepresentation : Rep ℝ Source :=
  Rep.trivial ℝ Source (GroupLieAlgebra (𝓡 1) Circle)

noncomputable abbrev Cohomology (n : ℕ) :=
  groupCohomology tangentRepresentation n

/-- An arbitrary local map on the true first group cohomology has at most one zero
after any orbit quotient. The conjugacy class on the other side is nonisolated. -/
theorem main :
    (∀ (P G : Type) [Group P] [Group G] (a : P →* G) (u : P → G) (x y z : P),
      let b : P → G := fun g => u g * a g
      curvature b x y * curvature b (x * y) z =
        (b x * curvature b y z * (b x)⁻¹) * curvature b x (y * z)) ∧
    (∀ (W : Set Characters), IsOpen W → character 1 ∈ W →
      ∀ (U : Set (Cohomology 1)) (K : U → Cohomology 2)
        (s : Setoid {u : U // K u = 0}), ¬ Nonempty (W ≃ Quotient s)) := by
  sorry

end OMA.S_mo_117733
