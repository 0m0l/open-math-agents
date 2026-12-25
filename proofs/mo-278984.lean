import OMAStatements.S_mo_278984
import Mathlib

open OMA.S_mo_278984

private lemma isConstructible_of_locallyClosed {X : Type} [TopologicalSpace X] {A : Set X}
    (hA : IsLocallyClosed A) : isConstructible A := by
  classical
  exact ⟨{A}, fun B hB => by simpa [Finset.mem_singleton.mp hB] using hA, by simp⟩

private lemma isConstructible_empty {X : Type} [TopologicalSpace X] : isConstructible (∅ : Set X) :=
  ⟨∅, fun _ h => by simp at h, by simp⟩

private lemma isConstructible_union {X : Type} [TopologicalSpace X] {Z1 Z2 : Set X}
    (h1 : isConstructible Z1) (h2 : isConstructible Z2) : isConstructible (Z1 ∪ Z2) := by
  classical
  obtain ⟨S1, hS1, rfl⟩ := h1
  obtain ⟨S2, hS2, rfl⟩ := h2
  refine ⟨S1 ∪ S2, fun A hA => ?_, ?_⟩
  · rcases Finset.mem_union.mp hA with h | h
    · exact hS1 A h
    · exact hS2 A h
  · ext x; simp [or_and_right, exists_or]

private lemma isConstructible_inter {X : Type} [TopologicalSpace X] {Z1 Z2 : Set X}
    (h1 : isConstructible Z1) (h2 : isConstructible Z2) : isConstructible (Z1 ∩ Z2) := by
  classical
  obtain ⟨S1, hS1, rfl⟩ := h1
  obtain ⟨S2, hS2, rfl⟩ := h2
  refine ⟨(S1 ×ˢ S2).image (fun p => p.1 ∩ p.2), ?_, ?_⟩
  · intro A hA
    obtain ⟨⟨B, C⟩, hBC, rfl⟩ := Finset.mem_image.mp hA
    exact (hS1 B (Finset.mem_product.mp hBC).1).inter (hS2 C (Finset.mem_product.mp hBC).2)
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨B, hB, hxB⟩, ⟨C, hC, hxC⟩⟩
      exact ⟨B ∩ C, ⟨(B, C), ⟨hB, hC⟩, rfl⟩, ⟨hxB, hxC⟩⟩
    · rintro ⟨_, ⟨⟨B, C⟩, ⟨hB, hC⟩, rfl⟩, ⟨hxB, hxC⟩⟩
      exact ⟨⟨B, hB, hxB⟩, ⟨C, hC, hxC⟩⟩

private lemma isConstructible_biInter_compl {X : Type} [TopologicalSpace X]
    (S : Finset (Set X)) (hS : ∀ A ∈ S, IsLocallyClosed A) :
    isConstructible (⋂ A ∈ S, Aᶜ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using isConstructible_of_locallyClosed (isOpen_univ.isLocallyClosed (X := X))
  | @insert A T hAT ih =>
    have hA : IsLocallyClosed A := hS A (Finset.mem_insert_self A T)
    have hT : ∀ B ∈ T, IsLocallyClosed B := fun B hB => hS B (Finset.mem_insert_of_mem hB)
    have hAc : isConstructible Aᶜ := by
      obtain ⟨U, F, hU, hF, rfl⟩ := hA
      rw [Set.compl_inter]
      exact isConstructible_union
        (isConstructible_of_locallyClosed hU.isClosed_compl.isLocallyClosed)
        (isConstructible_of_locallyClosed hF.isOpen_compl.isLocallyClosed)
    have heq : (⋂ B ∈ insert A T, Bᶜ) = Aᶜ ∩ (⋂ B ∈ T, Bᶜ) := by
      ext x; simp
    rw [heq]
    exact isConstructible_inter hAc (ih hT)

theorem OMA.solution : type_of% @OMA.S_mo_278984.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X _ Z hZ
    obtain ⟨U, F, hU, hF, hEq⟩ := hZ
    refine ⟨isConstructible_of_locallyClosed ⟨U, F, hU, hF, hEq⟩, U, F, hU, hF, hEq, ?_⟩
    have hpre : {x : U | x.1 ∈ Z} = Subtype.val ⁻¹' F := by
      ext ⟨x, hxU⟩
      change x ∈ Z ↔ x ∈ F
      rw [hEq]
      exact ⟨fun h => h.2, fun h => ⟨hxU, h⟩⟩
    rw [hpre]
    exact hF.preimage continuous_subtype_val
  · intro X _ Z1 Z2 h1 h2
    exact ⟨isConstructible_union h1 h2, isConstructible_inter h1 h2⟩
  · intro X _ Z ⟨S, hS, hEq⟩
    rw [hEq]
    have hc : (⋃ A ∈ S, A)ᶜ = ⋂ A ∈ S, Aᶜ := by
      ext x; simp
    rw [hc]
    exact isConstructible_biInter_compl S hS
  · intro X M _ supp h0 hneg hadd Z1 Z2
    refine ⟨fun hsub m hm => hm.trans hsub, ?_, fun m1 m2 h1 h2 => ?_⟩
    · ext m
      change supp m ⊆ Z1 ∩ Z2 ↔ supp m ⊆ Z1 ∧ supp m ⊆ Z2
      exact Set.subset_inter_iff
    · refine ⟨(hadd m1 m2).trans (Set.union_subset_union h1 h2), ?_⟩
      constructor
      · intro hsum
        have hm2 : m2 = -m1 := eq_neg_of_add_eq_zero_right hsum
        refine ⟨hm2, ?_⟩
        change supp m1 ⊆ Z1 ∩ Z2
        refine Set.subset_inter h1 ?_
        rw [← hneg m1, ← hm2]; exact h2
      · rintro ⟨rfl, _⟩; exact add_neg_cancel m1
  · let _ : TopologicalSpace (Fin 3) := chainTop3
    constructor
    · have hopen0 : IsOpen ({0} : Set (Fin 3)) := Or.inr (Or.inl rfl)
      have hclosed2 : IsClosed ({2} : Set (Fin 3)) := by
        rw [← isOpen_compl_iff]
        refine Or.inr (Or.inr (Or.inl ?_))
        ext x; fin_cases x <;> simp
      have heq : ({0, 2} : Set (Fin 3)) = {0} ∪ {2} := by ext x; fin_cases x <;> simp
      rw [heq]
      exact isConstructible_union
        (isConstructible_of_locallyClosed hopen0.isLocallyClosed)
        (isConstructible_of_locallyClosed hclosed2.isLocallyClosed)
    · rintro ⟨U, F, hU, hF, hEq⟩
      have h2U : (2 : Fin 3) ∈ U := (Set.ext_iff.mp hEq 2 |>.mp (by simp)).1
      have h0F : (0 : Fin 3) ∈ F := (Set.ext_iff.mp hEq 0 |>.mp (by simp)).2
      have hU_univ : U = Set.univ := by
        rcases hU with rfl | rfl | rfl | rfl
        · simp at h2U
        · simp at h2U
        · simp at h2U
        · rfl
      have hF_univ : F = Set.univ := by
        have hFc : IsOpen Fᶜ := hF.isOpen_compl
        rcases hFc with h | h | h | h
        · ext x; simp only [Set.mem_univ, iff_true]
          by_contra hx; exact Set.eq_empty_iff_forall_notMem.mp h x hx
        · have : (0 : Fin 3) ∈ Fᶜ := by rw [h]; simp
          exact absurd h0F this
        · have : (0 : Fin 3) ∈ Fᶜ := by rw [h]; simp
          exact absurd h0F this
        · have : (0 : Fin 3) ∈ Fᶜ := by rw [h]; simp
          exact absurd h0F this
      have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := by
        rw [hEq, hU_univ, hF_univ]; simp
      simp at h1
