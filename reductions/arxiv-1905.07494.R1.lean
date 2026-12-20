-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_1905_07494

/-!
Reduction R1 for arxiv-1905.07494 (Profinite groups in which Engel sinks are
procyclic, Acciarri and Shumyatsky, Section 1 Conjecture).

We unconditionally prove:
- `case_nilpotent`: every nilpotent profinite group is procyclic-by-(locally
  nilpotent), taking `K = ⊥`. Since `G` is Hausdorff, `{1}` is closed, so
  `⊥ = (Subgroup.zpowers 1).topologicalClosure` is procyclic, and `G ⧸ ⊥` is
  nilpotent, hence locally nilpotent.

The remaining non-nilpotent profinite groups split cleanly into:
- `H1`: all finite metabelian profinite groups;
- `H2`: all non-nilpotent profinite groups that are not finite metabelian.
-/

namespace OMA.R_arxiv_1905_07494_R1

private lemma case_nilpotent
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (hnil : Group.IsNilpotent G) :
    ∃ (K : Subgroup G) (_ : K.Normal),
      OMA.S_arxiv_1905_07494.IsProcyclic K ∧
      OMA.S_arxiv_1905_07494.IsLocallyNilpotent (G ⧸ K) := by
  refine ⟨⊥, inferInstance, ?_, ?_⟩
  · refine ⟨1, ?_⟩
    apply SetLike.coe_injective
    change ((⊥ : Subgroup G) : Set G) = closure ((Subgroup.zpowers (1 : G) : Subgroup G) : Set G)
    have hz : (Subgroup.zpowers (1 : G) : Subgroup G) = ⊥ := by
      ext x
      simp
    rw [hz]
    have hbot : ((⊥ : Subgroup G) : Set G) = {1} := by
      ext x
      simp
    rw [hbot, isClosed_singleton.closure_eq]
  · intro H _
    have : Group.IsNilpotent (G ⧸ (⊥ : Subgroup G)) := inferInstance
    exact inferInstance

def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G],
    Finite G →
    (∀ x y : G, x ∈ commutator G → y ∈ commutator G → x * y = y * x) →
    (∀ g : G, ∃ E : Set G, OMA.S_arxiv_1905_07494.IsEngelSink g E ∧
      OMA.S_arxiv_1905_07494.IsProcyclic (Subgroup.closure E).topologicalClosure) →
    ∃ (K : Subgroup G) (_ : K.Normal),
      OMA.S_arxiv_1905_07494.IsProcyclic K ∧ OMA.S_arxiv_1905_07494.IsLocallyNilpotent (G ⧸ K)

def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G],
    ¬ Group.IsNilpotent G →
    ¬ (Finite G ∧ ∀ x y : G, x ∈ commutator G → y ∈ commutator G → x * y = y * x) →
    (∀ g : G, ∃ E : Set G, OMA.S_arxiv_1905_07494.IsEngelSink g E ∧
      OMA.S_arxiv_1905_07494.IsProcyclic (Subgroup.closure E).topologicalClosure) →
    ∃ (K : Subgroup G) (_ : K.Normal),
      OMA.S_arxiv_1905_07494.IsProcyclic K ∧ OMA.S_arxiv_1905_07494.IsLocallyNilpotent (G ⧸ K)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1905_07494.main := by
  intro h1 h2 G _ _ _ _ _ _ hsink
  by_cases hnil : Group.IsNilpotent G
  · exact case_nilpotent G hnil
  · by_cases hfm : Finite G ∧ ∀ x y : G, x ∈ commutator G → y ∈ commutator G → x * y = y * x
    · exact h1 G hfm.1 hfm.2 hsink
    · exact h2 G hnil hfm hsink

end OMA.R_arxiv_1905_07494_R1
