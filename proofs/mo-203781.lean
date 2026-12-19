import OMAStatements.S_mo_203781
import Mathlib

theorem YframeRule {G H : Type*} [Group G] [Group H] (p : G →* H) : OMA.S_mo_203781.FrameRule p := by
    intro ι F a g hg t
    have hp : ∀ i j, p (F j) = p (F i) * p (g i j) := by
      intro i j; rw [← map_mul, hg]
    refine ⟨fun i j b => ?_, fun i j k => ?_⟩
    · rw [hp i j]
      constructor
      · intro h
        have : a i * b = p (g i j) * a j := by
          have h' := congrArg (fun z => (p (F i))⁻¹ * z) h
          simpa [mul_assoc] using h'
        simp only [t]
        rw [mul_assoc, ← this]; group
      · rintro rfl; simp only [t]; group
    · have hgg : g i j * g j k = g i k := by
        have e1 := hg i j; have e2 := hg j k; have e3 := hg i k
        have : F i * (g i j * g j k) = F i * g i k := by rw [← mul_assoc, e1, e2, e3]
        exact mul_left_cancel this
      simp only [t]
      rw [← hgg, map_mul]; group

theorem OMA.solution : type_of% @OMA.S_mo_203781.main := by
  refine ⟨fun p => YframeRule p, ?_, ?_⟩
  · intro R S _ _ n _ _ s
    refine ⟨Matrix.GeneralLinearGroup.map s, YframeRule _, fun g i j => rfl, fun a => ⟨MulAut.conj a⁻¹, fun g => ?_⟩⟩
    simp [MulAut.conj_apply]
  · intro X ι _ σ hσ hinv U hU hcov
    refine ⟨fun q => U q.1 ∩ σ ⁻¹' U q.2, fun q => ⟨(hU q.1).inter ((hU q.2).preimage hσ),
      Set.inter_subset_left⟩, fun x => ?_, fun q => ?_⟩
    · obtain ⟨i, hi⟩ := hcov x
      obtain ⟨j, hj⟩ := hcov (σ x)
      exact ⟨(i, j), hi, hj⟩
    · ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, Prod.fst_swap, Prod.snd_swap, hinv x]
      tauto
