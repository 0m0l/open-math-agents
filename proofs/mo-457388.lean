import OMAStatements.S_mo_457388
-- Credit: @NotAnonymous33

namespace GraphTests

open OMA.S_mo_457388 MeasureTheory TemperedDistribution
open scoped SchwartzMap ContDiff
noncomputable section

variable {d : ℕ}

lemma inSob (s : ℝ) (u : Coord d) : MemSobolev s 2 (readH s u) := by
  refine ⟨u,?_⟩
  unfold readH
  rw [besselPotential_besselPotential_apply, neg_add_cancel, besselPotential_zero]
  rfl

lemma pairing (s : ℝ) (φ : Test d) :
    Continuous (fun a : Coord d => readH s a φ.val) := by
  have h : Continuous (readH s : Coord d → 𝓢'(Space d, ℂ)) :=
    (besselPotential (Space d) ℂ (-s)).continuous.comp
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Space d)) 2).continuous
  exact (continuous_eval_const φ.val).comp h

lemma smoothSum {F G : Test d → ℂ} (hF : smoothRep F) (hG : smoothRep G) :
    smoothRep (fun φ => F φ + G φ) := by
  obtain ⟨f,hf,h⟩ := hF
  obtain ⟨g,hg,k⟩ := hG
  refine ⟨f+g,hf.add hg,?_⟩
  intro φ
  have hφ : Continuous (fun x => φ.val x) := φ.val.continuous
  have hf' : Integrable (fun x => φ.val x * f x) :=
    (hφ.mul hf.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f' := f) φ.property)
  have hg' : Integrable (fun x => φ.val x * g x) :=
    (hφ.mul hg.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f' := g) φ.property)
  simp only [Pi.add_apply,mul_add,h,k,integral_add hf' hg']

end
end GraphTests

open GraphTests OMA.S_mo_457388 in
theorem OMA.solution : type_of% @OMA.S_mo_457388.main := by
  intro d s D Dt htranspose p hp
  have hw : ∀ φ : Test d, readH s p.1 (Dt φ).val = readH s p.2 φ.val := by
    intro φ
    have hc := isClosed_eq ((pairing s (Dt φ)).comp
      (continuous_fst : Continuous (Prod.fst : Coord d × Coord d → Coord d)))
      ((pairing s φ).comp continuous_snd)
    refine closure_minimal ?_ hc hp
    rintro q ⟨u,hu,hDu⟩
    change readH s q.1 (Dt φ).val = readH s q.2 φ.val
    rw [hu,hDu]
    exact htranspose u φ
  refine ⟨inSob _ _,inSob _ _,hw,?_⟩
  rintro ⟨Q,R,hid,hQ,hR⟩ hg
  have h := smoothSum (hQ _ hg) (hR (readH s p.1))
  have he : (fun φ : Test d => readH s p.1 φ.val) =
      (fun φ => readH s p.2 (Q φ).val + readH s p.1 (R φ).val) := by
    funext φ
    rw [← hw (Q φ), ← map_add, hid]
  rw [he]
  exact h
