import OMAStatements.S_mo_391468

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_391468_R1

open OMA.S_mo_391468 (Indivisible)

/-- In the clique-component case, a bound on vertex cliques alone suffices for
    a coloring that is injective on every hyperedge. -/
def H1 : Prop :=
  ∀ (X K : Type) (𝒜 : Set (Set X)),
    ⋃₀ 𝒜 = Set.univ →
    Transitive (fun x y : X => ∃ A ∈ 𝒜, x ∈ A ∧ y ∈ A) →
    (∀ C : Set X,
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ A ∈ 𝒜, x ∈ A ∧ y ∈ A) →
      Cardinal.mk C < Cardinal.mk K) →
    ∃ d : X → K, ∀ A ∈ 𝒜, Set.InjOn d A

/-- The remaining coloring problem: the covered 2-section has a non-clique component,
    or equivalently its reflexive co-membership relation is not transitive. -/
def H2 : Prop :=
  ∀ (X K : Type), Nonempty X → Nonempty K → ∀ (𝒜 : Set (Set X)),
    ⋃₀ 𝒜 = Set.univ → (∀ A ∈ 𝒜, A.Nontrivial) →
    ¬ Transitive (fun x y : X => ∃ A ∈ 𝒜, x ∈ A ∧ y ∈ A) →
    (∀ 𝒮 : Set (Set X), (∀ S ∈ 𝒮, S.Nonempty ∧ Indivisible 𝒜 S) → 𝒮.PairwiseDisjoint id →
      (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T → ∃ A ∈ 𝒜, (A ∩ S).Nonempty ∧ (A ∩ T).Nonempty) →
      Cardinal.mk 𝒮 < Cardinal.mk K) →
    ∃ d : X → K, ∀ A ∈ 𝒜, ∃ x ∈ A, ∃ y ∈ A, d x ≠ d y

theorem clique_components : H1 := by
  classical
  intro X K 𝒜 hcover htrans hbound
  let R : X → X → Prop := fun x y => ∃ A ∈ 𝒜, x ∈ A ∧ y ∈ A
  have hrefl (x : X) : R x x := by
    have hx : x ∈ ⋃₀ 𝒜 := hcover.symm ▸ Set.mem_univ x
    obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.mp hx
    exact ⟨A, hA, hxA, hxA⟩
  have hsymm {x y : X} (h : R x y) : R y x := by
    obtain ⟨A, hA, hx, hy⟩ := h
    exact ⟨A, hA, hy, hx⟩
  let C (x : X) : Set X := {y | R x y}
  have hclass {x y : X} (h : R x y) : C x = C y := by
    ext z
    exact ⟨fun hz => htrans (hsymm h) hz, fun hz => htrans h hz⟩
  have hsize (B : Set.range C) : Cardinal.mk B.val < Cardinal.mk K := by
    obtain ⟨B, x, rfl⟩ := B
    apply hbound
    intro y hy z hz _
    exact htrans (hsymm hy) hz
  let e (B : Set.range C) : B.val ↪ K :=
    Classical.choice ((Cardinal.le_def B.val K).mp (hsize B).le)
  have hinj (B D : Set.range C) (x y : X) (hx : x ∈ B.val) (hy : y ∈ D.val)
      (hBD : B = D) (he : e B ⟨x, hx⟩ = e D ⟨y, hy⟩) : x = y := by
    subst D
    exact congrArg Subtype.val ((e B).injective he)
  refine ⟨fun x => e ⟨C x, ⟨x, rfl⟩⟩ ⟨x, hrefl x⟩, ?_⟩
  intro A hA x hx y hy he
  exact hinj ⟨C x, ⟨x, rfl⟩⟩ ⟨C y, ⟨y, rfl⟩⟩ x y (hrefl x) (hrefl y)
    (Subtype.ext (hclass ⟨A, hA, hx, hy⟩)) he

theorem main : H1 → H2 → type_of% @OMA.S_mo_391468.main := by
  classical
  rintro h₁ h₂ ⟨X, K, hX, hK, 𝒜, hcover, hnontriv, hmono, hbound⟩
  by_cases htrans : Transitive (fun x y : X => ∃ A ∈ 𝒜, x ∈ A ∧ y ∈ A)
  · have hclique (C : Set X)
        (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ A ∈ 𝒜, x ∈ A ∧ y ∈ A) :
        Cardinal.mk C < Cardinal.mk K := by
      let 𝒮 : Set (Set X) := (fun x : X => ({x} : Set X)) '' C
      have hS : ∀ S ∈ 𝒮, S.Nonempty ∧ Indivisible 𝒜 S := by
        rintro S ⟨x, hx, rfl⟩
        refine ⟨⟨x, by simp⟩, ?_⟩
        rintro T hT ⟨y, hy⟩ hne
        have hyx : y = x := Set.mem_singleton_iff.mp (hT hy)
        subst y
        exact (hne (Set.Subset.antisymm hT (Set.singleton_subset_iff.mpr hy))).elim
      have hdisj : 𝒮.PairwiseDisjoint id := by
        rintro S ⟨x, hx, rfl⟩ T ⟨y, hy, rfl⟩ hne
        have hxy : x ≠ y := fun h => hne (congrArg (fun z : X => ({z} : Set X)) h)
        change Disjoint ({x} : Set X) {y}
        exact Set.disjoint_singleton.mpr hxy
      have hmeet : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T →
          ∃ A ∈ 𝒜, (A ∩ S).Nonempty ∧ (A ∩ T).Nonempty := by
        rintro S ⟨x, hx, rfl⟩ T ⟨y, hy, rfl⟩ hne
        have hxy : x ≠ y := fun h => hne (congrArg (fun z : X => ({z} : Set X)) h)
        obtain ⟨A, hA, hxA, hyA⟩ := hC x hx y hy hxy
        exact ⟨A, hA, ⟨x, hxA, by simp⟩, ⟨y, hyA, by simp⟩⟩
      let f : C → 𝒮 := fun x => ⟨{x.val}, ⟨x.val, x.property, rfl⟩⟩
      have hf : Function.Injective f := by
        intro x y h
        have h' : ({x.val} : Set X) = {y.val} := congrArg Subtype.val h
        apply Subtype.ext
        have hx : x.val ∈ ({y.val} : Set X) := h' ▸ Set.mem_singleton x.val
        exact Set.mem_singleton_iff.mp hx
      exact (Cardinal.mk_le_of_injective hf).trans_lt (hbound 𝒮 hS hdisj hmeet)
    obtain ⟨d, hd⟩ := h₁ X K 𝒜 hcover htrans hclique
    obtain ⟨A, hA, hm⟩ := hmono d
    obtain ⟨x, hx, y, hy, hxy⟩ := hnontriv A hA
    exact hxy (hd A hA hx hy (hm x hx y hy))
  · obtain ⟨d, hd⟩ := h₂ X K hX hK 𝒜 hcover hnontriv htrans hbound
    obtain ⟨A, hA, hm⟩ := hmono d
    obtain ⟨x, hx, y, hy, hxy⟩ := hd A hA
    exact hxy (hm x hx y hy)

end OMA.R_mo_391468_R1
