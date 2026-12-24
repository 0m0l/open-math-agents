import OMAReductions.R_arxiv_1909_08373_R1

/-!
# Finite witness choices for finitary dijoins
Credit: @qixingyiguan

Index a choice problem by all nonempty finite dicuts. To hit C, mark one edge in C
and give it a certifying finite dicut B. Two marks may share a certificate only
when they are identical. Otherwise their certificates must be disjoint.

H1 asks only for finite tests in the finite-incidence case. H2 asks for a finite
list of possible certificates at each edge, fixed before the finite tests, in the
remaining case. No consistency between solutions of different tests is required.
Rado selection supplies consistency, and both projections then give the optimal pair.
-/

namespace OMA.R_arxiv_1909_08373_R1_H2_R1

open OMA.S_arxiv_1909_08373

variable {V E : Type}

def H1 : Prop :=
  ∀ (V E : Type), ¬ Finite E → ∀ (a b : E → V), (∀ e, a e ≠ b e) →
    (underlying a b).Connected → (∀ e, ({B : Set E | (IsDicut a b B ∧ B.Finite ∧ B.Nonempty) ∧ e ∈ B}).Finite) →
    (∀ s : Finset ({B : Set E // IsDicut a b B ∧ B.Finite ∧ B.Nonempty}),
      ∃ g : (C : s) → {p : E × Set E // p.1 ∈ C.val.val ∧
        p.2 ∈ {B : Set E | (IsDicut a b B ∧ B.Finite ∧ B.Nonempty) ∧ p.1 ∈ B}},
        ∀ C D : s, (g C).val = (g D).val ∨ Disjoint (g C).val.2 (g D).val.2)

def H2 : Prop :=
  ∀ (V E : Type), ¬ Finite E → ∀ (a b : E → V), (∀ e, a e ≠ b e) →
    (underlying a b).Connected → (∃ e, ¬ ({B : Set E | (IsDicut a b B ∧ B.Finite ∧ B.Nonempty) ∧ e ∈ B}).Finite) →
    ∃ L : E → Set (Set E), (∀ e, (L e).Finite) ∧
      (∀ e, L e ⊆ {B : Set E | (IsDicut a b B ∧ B.Finite ∧ B.Nonempty) ∧ e ∈ B}) ∧ (∀ s : Finset ({B : Set E // IsDicut a b B ∧ B.Finite ∧ B.Nonempty}),
      ∃ g : (C : s) → ↥({p : E × Set E | p.1 ∈ C.val.val ∧ p.2 ∈ L p.1} : Set (E × Set E)),
        ∀ C D : s, (g C).val = (g D).val ∨ Disjoint (g C).val.2 (g D).val.2)

theorem finite_marks {L : E → Set (Set E)} (hL : ∀ e, (L e).Finite)
    {C : Set E} (hC : C.Finite) : ({p : E × Set E | p.1 ∈ C ∧ p.2 ∈ L p.1} : Set (E × Set E)).Finite := by
  have h : (⋃ e ∈ C, (fun B : Set E => (e, B)) '' L e).Finite :=
    hC.biUnion fun e _ => (hL e).image _
  apply h.subset
  rintro ⟨e, B⟩ ⟨he, hB⟩
  exact Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨he, B, hB, rfl⟩⟩

theorem assemble (a b : E → V) (L : E → Set (Set E)) (hL : ∀ e, (L e).Finite)
    (hs : ∀ e, L e ⊆ {B : Set E | (IsDicut a b B ∧ B.Finite ∧ B.Nonempty) ∧ e ∈ B}) (ht : (∀ s : Finset ({B : Set E // IsDicut a b B ∧ B.Finite ∧ B.Nonempty}),
      ∃ g : (C : s) → ↥({p : E × Set E | p.1 ∈ C.val.val ∧ p.2 ∈ L p.1} : Set (E × Set E)),
        ∀ C D : s, (g C).val = (g D).val ∨ Disjoint (g C).val.2 (g D).val.2)) :
    ∃ F 𝓑, IsOptimalPair a b F 𝓑 := by
  classical
  let M : {B : Set E // IsDicut a b B ∧ B.Finite ∧ B.Nonempty} → Type := fun C => ↥({p : E × Set E | p.1 ∈ C.val ∧ p.2 ∈ L p.1} : Set (E × Set E))
  let : ∀ C, Finite (M C) := fun C => (finite_marks hL C.property.2.1).to_subtype
  choose g hg using ht
  obtain ⟨f, hf⟩ := Finset.rado_selection_subtype (β := M) g
  let p := fun C => (f C).val
  have pair (C D : {B : Set E // IsDicut a b B ∧ B.Finite ∧ B.Nonempty}) : p C = p D ∨ Disjoint (p C).2 (p D).2 := by
    obtain ⟨t, hst, heq⟩ := hf {C, D}
    let x : ↥({C, D} : Finset ({B : Set E // IsDicut a b B ∧ B.Finite ∧ B.Nonempty})) := ⟨C, by simp⟩
    let y : ↥({C, D} : Finset ({B : Set E // IsDicut a b B ∧ B.Finite ∧ B.Nonempty})) := ⟨D, by simp⟩
    have hx : p C = (g t (Set.inclusion hst x)).val := congrArg Subtype.val (heq x)
    have hy : p D = (g t (Set.inclusion hst y)).val := congrArg Subtype.val (heq y)
    rw [hx, hy]
    exact hg t _ _
  have cert (C : {B : Set E // IsDicut a b B ∧ B.Finite ∧ B.Nonempty}) : (p C).2 ∈ {B : Set E | (IsDicut a b B ∧ B.Finite ∧ B.Nonempty) ∧ (p C).1 ∈ B} :=
    hs _ (f C).property.2
  let F := Set.range fun C => (p C).1
  let 𝓑 := Set.range fun C => (p C).2
  refine ⟨F, 𝓑, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨C, rfl⟩
    exact ⟨(cert C).1.1, (cert C).1.2.1⟩
  · rintro _ ⟨C, rfl⟩ _ ⟨D, rfl⟩ hne
    exact (pair C D).resolve_left fun h => hne (congrArg Prod.snd h)
  · intro B hd hb hn
    let C : {B : Set E // IsDicut a b B ∧ B.Finite ∧ B.Nonempty} := ⟨B, hd, hb, hn⟩
    exact ⟨(p C).1, ⟨C, rfl⟩, (f C).property.1⟩
  · rintro _ ⟨C, rfl⟩
    exact ⟨(p C).2, ⟨C, rfl⟩, (cert C).2⟩
  · rintro _ ⟨C, rfl⟩
    have one : F ∩ (p C).2 = {(p C).1} := by
      ext e
      constructor
      · rintro ⟨⟨D, rfl⟩, he⟩
        have h := (pair D C).resolve_right fun hd => Set.disjoint_left.mp hd (cert D).2 he
        exact congrArg Prod.fst h
      · rintro rfl
        exact ⟨⟨C, rfl⟩, (cert C).2⟩
    rw [one, Set.ncard_singleton]

theorem main : H1 → H2 → OMA.R_arxiv_1909_08373_R1.H2 := by
  intro h₁ h₂ V E hi a b hl hc
  by_cases h : ∀ e, ({B : Set E | (IsDicut a b B ∧ B.Finite ∧ B.Nonempty) ∧ e ∈ B}).Finite
  · exact assemble a b _ h (fun _ => Set.Subset.rfl) (h₁ V E hi a b hl hc h)
  · obtain ⟨L, hf, hs, ht⟩ := h₂ V E hi a b hl hc (not_forall.mp h)
    exact assemble a b L hf hs ht

end OMA.R_arxiv_1909_08373_R1_H2_R1
