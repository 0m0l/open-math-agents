import Mathlib

/-!
# A compact convergence module that is not strongly projective

Source: https://mathoverflow.net/questions/231277

The group is the countable direct sum of groups of order two, viewed as a
discrete Lie group, and the coefficient space is the product of countably
many real lines with trivial action. Every finite subset of this group is
contained in a finite subgroup. Smooth functions on this discrete group
are arbitrary functions, and their compact-open smooth topology is the
product topology. Compact support for the operators in the question
means vanishing on input functions that vanish on some fixed finite set.

For a discrete Lie group an action by continuous linear operators gives
a differentiable module: every orbit map is smooth, and continuity of the
orbit map with values in the product follows coordinate by coordinate.
The claim exhibits an equivariant surjection of such modules, split by
a continuous linear map, with no continuous linear equivariant section.
-/

open scoped CompactConvergenceCLM BigOperators

namespace OMA.S_mo_231277

abbrev G := ℕ →₀ ZMod 2
abbrev V := ℕ → ℝ
abbrev Tests := G → V
abbrev Operators := Tests →L_c[ℝ] V

instance : LocallyConvexSpace ℝ Operators :=
  UniformConvergenceCLM.locallyConvexSpace ℝ {K : Set Tests | IsCompact K}
    ⟨∅, isCompact_empty⟩ (directedOn_of_sup_mem fun _ _ => IsCompact.union)

def distributions : Submodule ℝ Operators where
  carrier := {T | ∃ K : Finset G, ∀ f : Tests, (∀ x ∈ K, f x = 0) → T f = 0}
  zero_mem' := ⟨∅, fun _ _ => rfl⟩
  add_mem' := by
    classical
    rintro T U ⟨K, hK⟩ ⟨L, hL⟩
    refine ⟨K ∪ L, fun f hf => ?_⟩
    change T f + U f = 0
    rw [hK f (fun x hx => hf x (Finset.mem_union_left _ hx)),
      hL f (fun x hx => hf x (Finset.mem_union_right _ hx)), add_zero]
  smul_mem' := by
    rintro a T ⟨K, hK⟩
    refine ⟨K, fun f hf => ?_⟩
    change a • T f = 0
    rw [hK f hf, smul_zero]

abbrev D := ↥distributions

noncomputable def translateTests (g : G) : Tests →L[ℝ] Tests :=
  ContinuousLinearMap.pi (fun x => ContinuousLinearMap.proj (g + x))

noncomputable def translate (g : G) : D →L[ℝ] D :=
  (((translateTests g).precompCompactConvergenceCLM V).comp distributions.subtypeL).codRestrict
    distributions (by
      classical
      intro T
      rcases T.property with ⟨K, hK⟩
      refine ⟨K.image (g + ·), fun f hf => ?_⟩
      change T.val (translateTests g f) = 0
      exact hK _ (fun x hx => hf _ (Finset.mem_image_of_mem _ hx)))

structure Action (M : Type) [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    (a : G → M →L[ℝ] M) : Prop where
  locallyConvex : LocallyConvexSpace ℝ M
  zero_act : ∀ x, a 0 x = x
  add_act : ∀ g h x, a (g + h) x = a g (a h x)
  continuous_orbit : Continuous (fun x g => a g x)

theorem main :
    Action D translate ∧
    ∃ a : G → (D × ℝ) →L[ℝ] (D × ℝ),
      Action (D × ℝ) a ∧
      (∀ g x, (a g x).1 = translate g x.1) ∧
      (∃ s : D →L[ℝ] (D × ℝ), ∀ x, (s x).1 = x) ∧
      ¬ ∃ s : D →L[ℝ] (D × ℝ),
        (∀ x, (s x).1 = x) ∧ ∀ g x, s (translate g x) = a g (s x) := by sorry

end OMA.S_mo_231277
