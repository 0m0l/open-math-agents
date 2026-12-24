import OMAReductions.R_arxiv_2403_14378_R1

-- Reduction arxiv-2403.14378.R1.H1.R1 of step arxiv-2403.14378.R1.H1
-- Credit: @qixingyiguan

/-!
# A decomposition of compact sets by connected covers

Collect the relatively open patches covered by countably many connected
subsets of the original compact set. Their union admits one such cover.
In the compact remainder even a local countable connected cover would
enlarge that union. The covering sets may extend outside their patches.
We keep their full closures in the final cover, so no inheritance of
σ-homogeneity by open subsets is required.
-/

namespace OMA.R_arxiv_2403_14378_R1_H1_R1

open Set OMA.S_arxiv_2403_14378

/-- The continuum case. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (C : Set X),
    IsCompact C → IsConnected C → IsSigmaHomogeneous C

/-- Every nonempty relatively open patch meets uncountably many components.
The covering sets are allowed to extend anywhere inside K. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (K : Set X),
    IsCompact K → K.Nonempty →
    (∀ V : Set X, IsOpen V → (K ∩ V).Nonempty →
      ∀ S : Set (Set X), S.Countable → (∀ D ∈ S, IsConnected D ∧ D ⊆ K) →
        ¬ K ∩ V ⊆ ⋃₀ S) →
    IsSigmaHomogeneous K

variable {X : Type} [TopologicalSpace X]

private theorem assemble (F : Set (Set X)) (hc : F.Countable) (hne : F.Nonempty)
    (h : ∀ D ∈ F, IsSigmaHomogeneous D) : IsSigmaHomogeneous (⋃₀ F) := by
  classical
  have : Countable F := hc.to_subtype
  have : Nonempty F := hne.to_subtype
  have hh (d : F) : IsSigmaHomogeneous (d : Set X) := h _ d.property
  unfold IsSigmaHomogeneous at hh
  choose A ha hom using hh
  obtain ⟨e, he⟩ := exists_surjective_nat (F × ℕ)
  refine ⟨fun n => A (e n).1 (e n).2, ?_, fun _ => hom _ _⟩
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    refine mem_sUnion_of_mem ?_ (e n).1.property
    rw [← ha (e n).1]
    exact mem_iUnion_of_mem (e n).2 hn
  · rintro ⟨D, hd, hx⟩
    let d : F := ⟨D, hd⟩
    have hx' : x ∈ ⋃ i, A d i := by rw [ha d]; exact hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    obtain ⟨n, hn⟩ := he (d, i)
    exact mem_iUnion.mpr ⟨n, by simpa only [hn] using hi⟩

theorem main : H1 → H2 → OMA.R_arxiv_2403_14378_R1.H1 := by
  classical
  intro h1 h2 X _ _ C hc
  let G : Set (Set X) := {V | IsOpen V ∧ ∃ S : Set (Set X), S.Countable ∧
    (∀ D ∈ S, IsConnected D ∧ D ⊆ C) ∧ C ∩ V ⊆ ⋃₀ S}
  let U := ⋃₀ G
  have hu : IsOpen U := isOpen_sUnion fun _ h => h.1
  obtain ⟨T, ht, sub, cov⟩ := TopologicalSpace.isOpen_sUnion_countable G fun _ h => h.1
  have : Countable T := ht.to_subtype
  have ht' (t : T) : ∃ S : Set (Set X), S.Countable ∧
      (∀ D ∈ S, IsConnected D ∧ D ⊆ C) ∧ C ∩ t.val ⊆ ⋃₀ S := (sub t.property).2
  choose S hs hd hv using ht'
  let B := ⋃ t, S t
  have hb : B.Countable := countable_iUnion hs
  have good : ∀ D ∈ B, IsConnected D ∧ D ⊆ C := by
    intro D h
    obtain ⟨t, hdt⟩ := mem_iUnion.mp h
    exact hd t D hdt
  have cover : C ∩ U ⊆ ⋃₀ B := by
    rintro x ⟨hx, hu'⟩
    change x ∈ ⋃₀ G at hu'
    rw [← cov] at hu'
    obtain ⟨V, htV, hxV⟩ := hu'
    exact sUnion_subset_sUnion (subset_iUnion S (⟨V, htV⟩ : T))
      (hv ⟨V, htV⟩ ⟨hx, hxV⟩)
  let K := C \ U
  have hk : IsSigmaHomogeneous K := by
    by_cases hne : K.Nonempty
    · refine h2 X K (hc.diff hu) hne ?_
      intro V ho hn A ha hA hcov
      have vg : V ∈ G := by
        refine ⟨ho, B ∪ A, hb.union ha, ?_, ?_⟩
        · rintro D (h | h)
          · exact good D h
          · exact ⟨(hA D h).1, fun _ hx => ((hA D h).2 hx).1⟩
        · rintro x ⟨hx, hxv⟩
          by_cases hxu : x ∈ U
          · exact sUnion_subset_sUnion subset_union_left (cover ⟨hx, hxu⟩)
          · exact sUnion_subset_sUnion subset_union_right (hcov ⟨⟨hx, hxu⟩, hxv⟩)
      obtain ⟨x, hx, hxv⟩ := hn
      exact hx.2 (mem_sUnion_of_mem hxv vg)
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact ⟨fun _ => ∅, by simp, fun _ x => x.property.elim⟩
  let F := insert K (closure '' B)
  have inc (D : Set X) (h : D ∈ B) : closure D ⊆ C :=
    closure_minimal (good D h).2 hc.isClosed
  have eq : ⋃₀ F = C := by
    apply Subset.antisymm
    · apply sUnion_subset
      rintro D (rfl | ⟨E, he, rfl⟩)
      · exact fun _ hx => hx.1
      · exact inc E he
    · intro x hx
      by_cases hxu : x ∈ U
      · obtain ⟨D, hd', hxd⟩ := cover ⟨hx, hxu⟩
        exact mem_sUnion_of_mem (subset_closure hxd) (Or.inr ⟨D, hd', rfl⟩ : closure D ∈ F)
      · exact mem_sUnion_of_mem (show x ∈ K from ⟨hx, hxu⟩) (mem_insert _ _)
  rw [← eq]
  refine assemble F ((hb.image closure).insert K) ⟨K, mem_insert _ _⟩ ?_
  rintro D (rfl | ⟨E, he, rfl⟩)
  · exact hk
  · exact h1 X _ (hc.of_isClosed_subset isClosed_closure (inc E he)) (good E he).1.closure

end OMA.R_arxiv_2403_14378_R1_H1_R1
