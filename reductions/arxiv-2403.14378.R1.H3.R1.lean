import OMAReductions.R_arxiv_2403_14378_R1

-- Reduction arxiv-2403.14378.R1.H3.R1 of step arxiv-2403.14378.R1.H3
-- Credit: @qixingyiguan

/-!
Localize the residual analytic case by category in the subspace topology.
Failure of the Baire property of the space supplies a nonempty open patch
covered by relatively closed nowhere dense analytic pieces. The closed
sets witnessing this can all be taken in the original Polish ambient space.
The other task concerns Baire subspaces with uncountable open traces.
-/

namespace OMA.R_arxiv_2403_14378_R1_H3_R1

open Set MeasureTheory OMA.S_arxiv_2403_14378

/-- The first category case with a specified closed cover. Every nonempty
open trace contains a point outside each prescribed piece. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (B : Set X),
    AnalyticSet B → B.Nonempty →
    (∀ W : Set X, IsOpen W → (B ∩ W).Nonempty →
      ¬ PolishSpace (B ∩ W : Set X) ∧ ¬ IsSigmaCompact (B ∩ W)) →
    ∀ F : ℕ → Set X, B ⊆ ⋃ n, F n →
      (∀ n, IsClosed (F n) ∧ AnalyticSet (B ∩ F n) ∧
        ∀ W : Set X, IsOpen W → (B ∩ W).Nonempty → ∃ x ∈ B ∩ W, x ∉ F n) →
      ∃ W : Set X, IsOpen W ∧ (B ∩ W).Nonempty ∧ IsSigmaHomogeneous (B ∩ W)

/-- The Baire case with no countable nonempty relatively open set. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (A : Set X),
    AnalyticSet A → A.Nonempty → BaireSpace A →
    (∀ V : Set X, IsOpen V → (A ∩ V).Nonempty →
      ¬ PolishSpace (A ∩ V : Set X) ∧ ¬ IsSigmaCompact (A ∩ V) ∧
      ¬ (A ∩ V).Countable) →
    ∃ V : Set X, IsOpen V ∧ (A ∩ V).Nonempty ∧ IsSigmaHomogeneous (A ∩ V)

variable {X : Type} [TopologicalSpace X] [PolishSpace X]

private theorem analytic_inter {A V : Set X} (ha : AnalyticSet A) (hv : AnalyticSet V) :
    AnalyticSet (A ∩ V) := by
  rw [inter_eq_iInter]
  exact AnalyticSet.iInter (Bool.forall_bool.2 ⟨hv, ha⟩)

private theorem large_trace {S : Set X} (hs : ¬ IsSigmaCompact S) : ¬ S.Countable := by
  intro hc
  have : Countable S := hc.to_subtype
  apply hs
  have h := isSigmaCompact_iUnion_of_isCompact (fun x : S => ({x.val} : Set X))
    (fun _ => isCompact_singleton)
  rwa [iUnion_of_singleton_coe] at h

/-- Work with ambient closed sets, so that the traces in the new analytic
space have explicit analytic presentations as well. -/
private theorem local_cover {A : Set X} (h : ¬ BaireSpace A) :
    ∃ V : Set X, IsOpen V ∧ (A ∩ V).Nonempty ∧
      ∃ F : ℕ → Set X, A ∩ V ⊆ ⋃ n, F n ∧
        ∀ n, IsClosed (F n) ∧ ∀ W : Set X, IsOpen W →
          ((A ∩ V) ∩ W).Nonempty → ∃ x ∈ (A ∩ V) ∩ W, x ∉ F n := by
  classical
  by_contra failure
  apply h
  constructor
  intro f hf hd
  rw [dense_iff_inter_open]
  intro U hu hne
  by_contra miss
  obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨x, hx⟩ := hne
  choose F hF he using fun n => isClosed_induced_iff.mp (hf n).isClosed_compl
  apply failure
  refine ⟨V, hv, ⟨x.val, x.property, hx⟩, F, ?_, ?_⟩
  · rintro y ⟨hy, hyv⟩
    by_contra hout
    apply miss
    refine ⟨⟨y, hy⟩, hyv, mem_iInter.mpr fun n => ?_⟩
    by_contra hnf
    have hyf : (⟨y, hy⟩ : A) ∈ ((↑) : A → X) ⁻¹' F n := by
      rw [he n]
      exact hnf
    exact hout (mem_iUnion.mpr ⟨n, hyf⟩)
  · intro n
    refine ⟨hF n, ?_⟩
    rintro W hw ⟨y, ⟨hy, hyv⟩, hyw⟩
    obtain ⟨z, hz, hzf⟩ := dense_iff_inter_open.mp (hd n)
      (((↑) : A → X) ⁻¹' (V ∩ W)) ((hv.inter hw).preimage continuous_subtype_val)
      ⟨⟨y, hy⟩, hyv, hyw⟩
    refine ⟨z.val, ⟨⟨z.property, hz.1⟩, hz.2⟩, ?_⟩
    intro hbad
    have hmem : z ∈ ((↑) : A → X) ⁻¹' F n := hbad
    rw [he n] at hmem
    exact hmem hzf

theorem main : H1 → H2 → OMA.R_arxiv_2403_14378_R1.H3 := by
  classical
  intro h1 h2 X _ _ A ha hn htrace
  by_cases hb : BaireSpace A
  · apply h2 X A ha hn hb
    intro V hv hne
    obtain ⟨hp, hs⟩ := htrace V hv hne
    exact ⟨hp, hs, large_trace hs⟩
  obtain ⟨V, hv, hne, F, hcover, hpiece⟩ := local_cover hb
  have hav : AnalyticSet (A ∩ V) := by
    borelize X
    exact analytic_inter ha hv.measurableSet.analyticSet
  have localTrace (W : Set X) (hw : IsOpen W) (hwne : ((A ∩ V) ∩ W).Nonempty) :
      ¬ PolishSpace ((A ∩ V) ∩ W : Set X) ∧ ¬ IsSigmaCompact ((A ∩ V) ∩ W) := by
    rw [inter_assoc] at hwne ⊢
    exact htrace _ (hv.inter hw) hwne
  obtain ⟨W, hw, hwne, good⟩ := h1 X (A ∩ V) hav hne localTrace F hcover
    (fun n => ⟨(hpiece n).1, analytic_inter hav (hpiece n).1.analyticSet, (hpiece n).2⟩)
  rw [inter_assoc] at hwne good
  exact ⟨V ∩ W, hv.inter hw, hwne, good⟩

end OMA.R_arxiv_2403_14378_R1_H3_R1
