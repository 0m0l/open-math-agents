import OMAReductions.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1

/-! A minimum Ramsey host admits a colouring after deletion of any edge.
Restoring that edge in each colour produces two copies sharing exactly that edge. -/
namespace OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1

open SimpleGraph

/-- Finite Ramsey existence, with no quantitative requirement. -/
def H1 : Prop := ∀ n : ℕ, ∃ m : ℕ, ∃ F : SimpleGraph (Fin m),
  ∀ R : SimpleGraph (Fin m), R ≤ F →
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained R ∨ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (F \ R)

/-- Colouring problem restricted to hosts with the two-sided witness at every edge. -/
def H2 : Prop :=
  ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n → ∀ m : ℕ, ∀ F : SimpleGraph (Fin m),
    (∀ e ∈ F.edgeSet, ∃ A B : SimpleGraph (Fin m),
    A.edgeSet ∪ B.edgeSet = F.edgeSet ∧ A.edgeSet ∩ B.edgeSet = {e} ∧
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained A ∧ (completeBipartiteGraph (Fin n) (Fin n)).IsContained B ∧
    ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (A \ B) ∧ ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (B \ A)) → C * F.edgeSet.ncard < n ^ 3 * 2 ^ n →
    ∃ R : SimpleGraph (Fin m), R ≤ F ∧
      ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained R ∧ ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (F \ R)

theorem main : H1 → H2 → OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1.H2 := by
  classical
  rintro hex ⟨C, N, hc, hcol⟩
  refine ⟨C, N, hc, ?_⟩
  intro n hn
  let Forces (n m : ℕ) (F : SimpleGraph (Fin m)) : Prop :=
    ∀ R : SimpleGraph (Fin m), R ≤ F →
      (completeBipartiteGraph (Fin n) (Fin n)).IsContained R ∨ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (F \ R)

  let S : Set ℕ := {k | ∃ m : ℕ, ∃ F : SimpleGraph (Fin m),
    F.edgeSet.ncard = k ∧ Forces n m F}
  obtain ⟨t, G, hg⟩ := hex n
  have hs : S.Nonempty := ⟨_, t, G, rfl, hg⟩
  change n ^ 3 * 2 ^ n ≤ C * sInf S
  obtain ⟨m, F, hmin, hf⟩ := Nat.sInf_mem hs
  rw [← hmin]
  by_contra! hsmall
  suffices hp : (∀ e ∈ F.edgeSet, ∃ A B : SimpleGraph (Fin m),
    A.edgeSet ∪ B.edgeSet = F.edgeSet ∧ A.edgeSet ∩ B.edgeSet = {e} ∧
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained A ∧ (completeBipartiteGraph (Fin n) (Fin n)).IsContained B ∧
    ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (A \ B) ∧ ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (B \ A)) by
    obtain ⟨R, hr, ha, hb⟩ := hcol n hn m F hp hsmall
    exact (hf R hr).elim ha hb
  intro e he
  let E : SimpleGraph (Fin m) := fromEdgeSet {e}
  have ee : E.edgeSet = {e} := by
    rw [show E = fromEdgeSet {e} from rfl, edgeSet_fromEdgeSet]
    have hnd : e ∉ Sym2.diagSet := F.not_isDiag_of_mem_edgeSet he
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    grind
  have el : E ≤ F := edgeSet_subset_edgeSet.mp (by rw [ee]; exact Set.singleton_subset_iff.mpr he)
  have hd : ¬ Forces n m (F \ E) := by
    intro h
    have hl : sInf S ≤ (F \ E).edgeSet.ncard := Nat.sInf_le (s := S) ⟨m, _, rfl, h⟩
    rw [← hmin] at hl
    apply (Set.ncard_lt_ncard _).not_ge hl
    rw [edgeSet_sdiff, ee]
    exact ⟨Set.sdiff_subset, fun hsub => (hsub he).2 rfl⟩
  unfold Forces at hd
  simp only [not_forall, not_or] at hd
  obtain ⟨R, hr, ha, hb⟩ := hd
  have rl : R ≤ F := hr.trans sdiff_le
  have ra := (hf R rl).resolve_left ha
  have rb := (hf (R ⊔ E) (sup_le rl el)).resolve_right (by
    intro h
    apply hb
    apply h.mono_right
    rw [← edgeSet_subset_edgeSet, edgeSet_sdiff, edgeSet_sup, edgeSet_sdiff, edgeSet_sdiff]
    tauto_set)
  have hr' := edgeSet_mono hr
  have hel := edgeSet_mono el
  rw [edgeSet_sdiff] at hr'
  refine ⟨R ⊔ E, F \ R, ?_, ?_, rb, ra, ?_, ?_⟩
  · rw [edgeSet_sup, edgeSet_sdiff]
    tauto_set
  · rw [edgeSet_sup, edgeSet_sdiff, ← ee]
    tauto_set
  · intro h
    apply ha
    apply h.mono_right
    rw [← edgeSet_subset_edgeSet, edgeSet_sdiff, edgeSet_sup, edgeSet_sdiff]
    tauto_set
  · intro h
    apply hb
    apply h.mono_right
    simp only [← edgeSet_subset_edgeSet, edgeSet_sdiff, edgeSet_sup]
    tauto_set

end OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1
