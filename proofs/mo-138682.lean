import OMAStatements.S_mo_138682
import Mathlib

namespace OMAH138682
open Set OMA.S_mo_138682

variable {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
  (f : ∀ i j, i ≤ j → sSupHom (X i) (X j))

theorem hull_sub (A : Set (Sigma X)) : A ⊆ hull f A :=
  fun _ hp => Set.mem_sInter.2 fun _ hS => hS.1 hp

theorem hull_min {A S : Set (Sigma X)} (hS : Compatible f S) (h : A ⊆ S) : hull f A ⊆ S :=
  Set.sInter_subset_of_mem ⟨h, hS⟩

theorem hull_compat (A : Set (Sigma X)) : Compatible f (hull f A) := by
  refine ⟨fun i u => ⟨fun h x hx => Set.mem_sInter.2 fun S hS => ?_,
    fun h => Set.mem_sInter.2 fun S hS => ?_⟩, fun i j hij x => ⟨fun h => Set.mem_sInter.2 fun S hS => ?_,
    fun h => Set.mem_sInter.2 fun S hS => ?_⟩⟩
  · exact (hS.2.1 i u).1 (Set.mem_sInter.1 h S hS) x hx
  · exact (hS.2.1 i u).2 (fun x hx => Set.mem_sInter.1 (h x hx) S hS)
  · exact (hS.2.2 i j hij x).1 (Set.mem_sInter.1 h S hS)
  · exact (hS.2.2 i j hij x).2 (Set.mem_sInter.1 h S hS)

theorem gset_compat {Y : Type} [CompleteLattice Y] (g : ∀ i, sSupHom (X i) Y)
    (hg : ∀ i j (h : i ≤ j) x, g j (f i j h x) = g i x) (c : Y) :
    Compatible f {p : Sigma X | g p.1 p.2 ≤ c} := by
  refine ⟨fun i u => ?_, fun i j h x => ?_⟩
  · simp only [Set.mem_ofPred_eq, map_sSup, sSup_le_iff, Set.forall_mem_image]
  · simp only [Set.mem_ofPred_eq, hg]

end OMAH138682

open Set OMA.S_mo_138682 OMAH138682 in
theorem OMA.solution : type_of% @OMA.S_mo_138682.main := by
  intro I _ X _ f
  let J : Set (ClosedSets f) → ClosedSets f := fun S => ⟨hull f (⋃₀ (Subtype.val '' S)), hull_compat f _⟩
  let e : ∀ i, X i → ClosedSets f := fun i x => ⟨hull f {⟨i, x⟩}, hull_compat f _⟩
  refine ⟨J, e, fun S => rfl, ?_, fun i x => rfl, ?_, ?_, ?_⟩
  · intro A S
    constructor
    · intro h T hT
      exact (Set.subset_sUnion_of_mem (Set.mem_image_of_mem Subtype.val hT)).trans ((hull_sub f _).trans h)
    · intro h
      exact hull_min f S.2 (Set.sUnion_subset (by rintro _ ⟨T, hT, rfl⟩; exact h T hT))
  · intro i u
    apply Subtype.ext
    apply Set.Subset.antisymm
    · apply hull_min f (hull_compat f _)
      rw [Set.singleton_subset_iff]
      refine ((hull_compat f _).1 i u).2 fun x hx => hull_sub f _ ?_
      exact Set.mem_sUnion.2 ⟨hull f {⟨i, x⟩}, ⟨e i x, ⟨x, hx, rfl⟩, rfl⟩, hull_sub f _ (Set.mem_singleton _)⟩
    · apply hull_min f (hull_compat f _)
      apply Set.sUnion_subset
      rintro _ ⟨T, ⟨x, hx, rfl⟩, rfl⟩
      apply hull_min f (hull_compat f _)
      rw [Set.singleton_subset_iff]
      exact ((hull_compat f _).1 i u).1 (hull_sub f _ (Set.mem_singleton _)) x hx
  · intro i j h x
    apply Subtype.ext
    apply Set.Subset.antisymm
    · apply hull_min f (hull_compat f _)
      rw [Set.singleton_subset_iff]
      exact ((hull_compat f _).2 i j h x).2 (hull_sub f _ (Set.mem_singleton _))
    · apply hull_min f (hull_compat f _)
      rw [Set.singleton_subset_iff]
      exact ((hull_compat f _).2 i j h x).1 (hull_sub f _ (Set.mem_singleton _))
  · intro Y _ g hg
    let gi : Sigma X → Y := fun p => g p.1 p.2
    have key : ∀ A : Set (Sigma X), sSup (gi '' hull f A) = sSup (gi '' A) := by
      intro A
      apply le_antisymm
      · apply sSup_le
        rintro _ ⟨p, hp, rfl⟩
        exact hull_min f (gset_compat f g hg (sSup (gi '' A))) (fun q hq => le_sSup ⟨q, hq, rfl⟩) hp
      · exact sSup_le_sSup (Set.image_mono (hull_sub f _))
    let G : ClosedSets f → Y := fun S => sSup (gi '' S.val)
    have hGe : ∀ i x, G (e i x) = g i x := by
      intro i x
      show sSup (gi '' hull f {⟨i, x⟩}) = _
      rw [key, Set.image_singleton, sSup_singleton]
    have hGJ : ∀ S, G (J S) = sSup (G '' S) := by
      intro S
      show sSup (gi '' hull f _) = _
      rw [key]
      apply le_antisymm
      · apply sSup_le
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨_, ⟨T, hT, rfl⟩, hpT⟩ := Set.mem_sUnion.1 hp
        exact (le_sSup ⟨p, hpT, rfl⟩ : gi p ≤ G T).trans (le_sSup ⟨T, hT, rfl⟩)
      · apply sSup_le
        rintro _ ⟨T, hT, rfl⟩
        apply sSup_le
        rintro _ ⟨p, hp, rfl⟩
        exact le_sSup ⟨p, Set.mem_sUnion.2 ⟨T.val, ⟨T, hT, rfl⟩, hp⟩, rfl⟩
    refine ⟨G, ⟨hGJ, hGe⟩, ?_⟩
    rintro G' ⟨h1, h2⟩
    funext T
    have hT : T = J ((fun p : Sigma X => e p.1 p.2) '' T.val) := by
      apply Subtype.ext
      apply Set.Subset.antisymm
      · intro p hp
        exact hull_sub f _ (Set.mem_sUnion.2 ⟨_, ⟨e p.1 p.2, ⟨p, hp, rfl⟩, rfl⟩, hull_sub f _ (Set.mem_singleton _)⟩)
      · apply hull_min f T.2
        apply Set.sUnion_subset
        rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact hull_min f T.2 (Set.singleton_subset_iff.2 hp)
    rw [hT, h1, hGJ, Set.image_image, Set.image_image]
    simp only [h2, hGe]
