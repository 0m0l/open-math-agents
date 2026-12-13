import OMAStatements.S_mo_124610
import Mathlib

/-!
(→) g is an isometry from the complete space H, so its range is closed in (F, d), hence closed
for the subspace topology; such a closed set contains the preimage of a closed set of X containing
range f, hence all of closure (range f): g is onto, so range f is closed. An isometry is an
embedding, so f = val ∘ g is an embedding.
(←) g is a bijection; pull back the metric of H along its inverse e. Its topology is
induced e (top H) = induced e (induced f (top X)) = induced (f ∘ e) (top X) = induced val (top X),
and g is an isometry by construction.
-/

open Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_124610.main := by
  intro 𝕜 _ H X _ _ _ _ _ _ _ _ f hinj F g
  constructor
  · rintro ⟨d, hd, hiso⟩
    have key : ∀ t : TopologicalSpace F,
        t = TopologicalSpace.induced Subtype.val (inferInstance : TopologicalSpace X) →
        @IsClosed F t (range g) → ∀ y, y ∈ range g := by
      rintro t rfl hct y
      obtain ⟨T, hT, hTg⟩ := isClosed_induced_iff.1 hct
      have hfT : range f ⊆ T := by
        rintro _ ⟨x, rfl⟩
        have h1 : g x ∈ range g := mem_range_self x
        rw [← hTg] at h1
        exact h1
      have hyT : (y : X) ∈ T := closure_minimal hfT hT y.2
      have h2 : y ∈ Subtype.val ⁻¹' T := hyT
      rwa [hTg] at h2
    have key2 : ∀ t : TopologicalSpace F,
        t = TopologicalSpace.induced Subtype.val (inferInstance : TopologicalSpace X) →
        @IsEmbedding H F _ t g → IsEmbedding f := by
      rintro t rfl h
      exact IsEmbedding.subtypeVal.comp h
    have hsurj := key _ hd hiso.isUniformInducing.isComplete_range.isClosed
    refine ⟨key2 _ hd hiso.isUniformEmbedding.isEmbedding, isClosed_of_closure_subset fun y hy => ?_⟩
    obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨hemb, hcl⟩
    have hsurj : Function.Surjective g := by
      rintro ⟨y, hy⟩
      rw [hcl.closure_eq] at hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨x, rfl⟩
    have hginj : Function.Injective g := fun a b h => hinj (congrArg Subtype.val h)
    have he1 : ∀ x, Function.surjInv hsurj (g x) = x :=
      Function.leftInverse_surjInv ⟨hginj, hsurj⟩
    have he2 : ∀ y, g (Function.surjInv hsurj y) = y := Function.surjInv_eq hsurj
    have einj : Function.Injective (Function.surjInv hsurj) := Function.LeftInverse.injective he2
    have hval : (Subtype.val : F → X) = f ∘ Function.surjInv hsurj :=
      funext fun y => (congrArg Subtype.val (he2 y)).symm
    refine ⟨MetricSpace.induced (Function.surjInv hsurj) einj inferInstance, ?_, ?_⟩
    · rw [hval, ← induced_compose, ← hemb.eq_induced]
      rfl
    · intro x y
      show edist (Function.surjInv hsurj (g x)) (Function.surjInv hsurj (g y)) = edist x y
      rw [he1, he1]
