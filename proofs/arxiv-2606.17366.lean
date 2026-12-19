import OMAStatements.S_arxiv_2606_17366
import Mathlib

def OMA.unk_2606 : Equiv.Perm (Fin 7) :=
  ⟨![0, 1, 4, 3, 6, 2, 5], ![0, 1, 5, 3, 2, 6, 4], by decide, by decide⟩

def OMA.tre_2606 : Equiv.Perm (Fin 7) :=
  ⟨![0, 1, 4, 2, 5, 3, 6], ![0, 1, 3, 5, 2, 4, 6], by decide, by decide⟩

open OMA.S_arxiv_2606_17366 in
theorem OMA.inj_2606 : Function.Injective cloud := by decide +kernel

open OMA.S_arxiv_2606_17366 in
theorem OMA.gp_2606 : projectedGeneralPosition := by
  unfold projectedGeneralPosition; decide +kernel

open OMA.S_arxiv_2606_17366 in
theorem OMA.unkd_2606 : diagram OMA.unk_2606 = [] := by decide +kernel

open OMA.S_arxiv_2606_17366 in
theorem OMA.trediag_2606 : diagram OMA.tre_2606 = [⟨0, 4, 132, 31, 58, 192⟩,
    ⟨2, 4, 290, 109, 215, -1098⟩, ⟨2, 6, 95, 65, 45, 525⟩] := by decide +kernel

open OMA.S_arxiv_2606_17366 in
theorem OMA.trevis_2606 : visits OMA.tre_2606 = [⟨0, 31, 132, 0, true⟩, ⟨2, 109, 290, 1, false⟩,
    ⟨2, 65, 95, 2, true⟩, ⟨4, 58, 132, 0, false⟩, ⟨4, 215, 290, 1, true⟩,
    ⟨6, 45, 95, 2, false⟩] := by
  unfold visits; rw [OMA.trediag_2606]
  simp [List.mergeSort, List.MergeSort.Internal.splitInTwo]

open OMA.S_arxiv_2606_17366 in
theorem OMA.treg_2606 : regularDiagram OMA.tre_2606 := by
  unfold regularDiagram; rw [OMA.trediag_2606, OMA.trevis_2606]; decide +kernel

open OMA.S_arxiv_2606_17366 in
theorem OMA.trew_2606 : gaussWord OMA.tre_2606 = [(0, true), (1, false), (2, true),
        (0, false), (1, true), (2, false)] := by
  unfold gaussWord; rw [OMA.trevis_2606]; rfl

open OMA.S_arxiv_2606_17366 in
theorem OMA.key_2606 : ∀ u v : Fin 7, u ≠ 0 → v ≠ 0 → u ≠ v →
    squaredDistance 0 u ≤ squaredDistance u v ∧ squaredDistance 0 v ≤ squaredDistance u v := by
  decide +kernel

open OMA.S_arxiv_2606_17366 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_17366.main := by
  refine ⟨OMA.inj_2606, OMA.gp_2606, ⟨OMA.unk_2606, OMA.tre_2606, ?_, OMA.unkd_2606,
    OMA.treg_2606, OMA.trew_2606⟩, ?_⟩
  · rw [Set.range_comp, Set.range_comp, Equiv.range_eq_univ, Equiv.range_eq_univ]
  · intro s c
    have two : (2 : ZMod 2) = 0 := rfl
    refine ⟨⟨fun u v => if u = 0 ∨ v = 0 then 0 else c.coeff u v, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro u v
      rw [c.symm u v]
      by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu, hv]
    · intro u; simp [c.diagonal]
    · intro u; simp
    · intro u v h
      by_cases hu : u = 0
      · simp [hu] at h
      by_cases hv : v = 0
      · simp [hv] at h
      have hc : c.coeff u v ≠ 0 := by simpa [hu, hv] using h
      have huv : u ≠ v := by rintro rfl; exact hc (c.diagonal u)
      have h1 : (squaredDistance u v : ℝ) ≤ s := by
        by_contra hlt; push Not at hlt; exact hc (c.supported u v hlt)
      obtain ⟨k1, k2⟩ := OMA.key_2606 u v hu hv huv
      exact ⟨h1, le_trans (by exact_mod_cast k1) h1, le_trans (by exact_mod_cast k2) h1⟩
    · intro u v
      have hcl := c.closed
      simp only [ConeChain.boundary]
      by_cases huv : u = v
      · subst huv; simp [c.diagonal]
      by_cases hu : u = 0
      · subst hu
        have hv : v ≠ 0 := fun h => huv h.symm
        rw [if_neg huv, if_pos rfl, Fin.sum_univ_succ]
        have h0 := hcl v
        rw [Fin.sum_univ_succ] at h0
        simp [hv, Fin.succ_ne_zero]
        have h' := c.symm 0 v
        linear_combination h0 - h' - c.coeff v 0 * two
      by_cases hv : v = 0
      · subst hv
        rw [if_neg huv, if_neg hu, if_pos rfl, Fin.sum_univ_succ]
        have h0 := hcl u
        rw [Fin.sum_univ_succ] at h0
        simp [hu, Fin.succ_ne_zero]
        linear_combination h0 - c.coeff u 0 * two
      · rw [if_neg huv, if_neg hu, if_neg hv]; simp [hu, hv]
