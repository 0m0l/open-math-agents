import OMAStatements.S_mo_184400

open Set MeasureTheory MeasureTheory.Measure ContinuousMap OMA.S_mo_184400

namespace OrbitWork
variable {G X : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  (μ : Measure G) [IsProbabilityMeasure μ] [IsMulRightInvariant μ]

def shift {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) (g : G) : C(X, Y) :=
  f.comp ⟨(g • ·), continuous_const_smul g⟩

lemma orbit_integrable (f : C(X, ℂ)) (x : X) : Integrable (fun g : G => f (g • x)) μ := by
  have hc : Continuous (fun g : G => g • x) := continuous_smul.comp (continuous_id.prodMk continuous_const)
  exact (f.continuous.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma averaging (b : C(X, ℂ)) : ∃ a : C(X, ℂ), b - a ∈ OrbitOdd μ ∧
    ∀ f : C(X, ℂ), f ∈ OrbitOdd μ → a * f ∈ OrbitOdd μ := by
  let a : C(X, ℂ) := ∫ g, shift b g ∂μ
  have hc : Continuous (shift (G := G) b) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact b.continuous.comp continuous_smul
  have hi : Integrable (shift b) μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha (x : X) : a x = ∫ g, b (g • x) ∂μ :=
    ((ContinuousMap.evalCLM ℝ x : C(X, ℂ) →L[ℝ] ℂ).integral_comp_comm hi).symm
  have hinv (k : G) (x : X) : a (k • x) = a x := by
    rw [ha, ha]
    simp only [← mul_smul]
    exact integral_mul_right_eq_self (fun g : G => b (g • x)) k
  refine ⟨a, ?_, ?_⟩
  · intro x
    change (∫ g, b (g • x) - a (g • x) ∂μ) = 0
    simp only [hinv]
    rw [integral_sub (orbit_integrable μ b x) (integrable_const _), integral_const,
      probReal_univ, one_smul, ha, sub_self]
  · intro f hf x
    change (∫ g, a (g • x) * f (g • x) ∂μ) = 0
    simp only [hinv, integral_const_mul]
    rw [hf x, mul_zero]

lemma diff_mem (b : C(X, ℂ)) (k : G) : shift b k - b ∈ OrbitOdd μ := by
  intro x
  change (∫ g, shift b k (g • x) - b (g • x) ∂μ) = 0
  rw [integral_sub (orbit_integrable μ (shift b k) x) (orbit_integrable μ b x)]
  have h (g : G) : shift b k (g • x) = b ((g * k) • x) := by
    change b (k • (g • x)) = _
    rw [← mul_smul, mul_comm]
  simp only [h]
  rw [integral_mul_right_eq_self (fun g : G => b (g • x)) k, sub_self]

lemma vanish (f : C(X, ℂ)) (hf : f ∈ OrbitOdd μ) (x : X) (hx : ∀ g : G, g • x = x) : f x = 0 := by
  have h := hf x
  simpa only [hx, integral_const, probReal_univ, one_smul] using h

lemma subset_closed_ideal (I : Ideal C(X, ℂ)) (hI : IsClosed (I : Set C(X, ℂ)))
    (h : OrbitOdd (X := X) μ ⊆ (I : Set C(X, ℂ))) :
    closure (NonUnitalAlgebra.adjoin ℂ (OrbitOdd (X := X) μ) : Set C(X, ℂ)) ⊆ (I : Set C(X, ℂ)) := by
  let S : NonUnitalSubalgebra ℂ C(X, ℂ) := {
    carrier := I
    zero_mem' := I.zero_mem
    add_mem' := I.add_mem
    mul_mem' := fun {a b} _ hb => I.mul_mem_left a hb
    smul_mem' := fun r f hf => by
      change r • f ∈ I
      rw [Algebra.smul_def]
      exact I.mul_mem_left _ hf }
  have hle : NonUnitalAlgebra.adjoin ℂ (OrbitOdd (X := X) μ) ≤ S := NonUnitalAlgebra.adjoin_le h
  exact closure_minimal hle hI

lemma separates {x y : X} (h : y ≠ x) : ∃ f : C(X, ℂ), f x = 0 ∧ f y = 1 := by
  obtain ⟨f, h₀, h₁, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) (isClosed_singleton (x := y)) (by simpa using h.symm)
  exact ⟨⟨fun z => f z, Complex.continuous_ofReal.comp f.continuous⟩,
    by simpa using congrArg Complex.ofReal (h₀ (mem_singleton x)),
    by simpa using congrArg Complex.ofReal (h₁ (mem_singleton y))⟩

lemma result : closure (NonUnitalAlgebra.adjoin ℂ (OrbitOdd (X := X) μ) : Set C(X, ℂ)) =
    {f : C(X, ℂ) | ∀ x, (∀ g : G, g • x = x) → f x = 0} := by
  classical
  let A := (NonUnitalAlgebra.adjoin ℂ (OrbitOdd (X := X) μ)).topologicalClosure
  have hA : IsClosed (A : Set C(X, ℂ)) := isClosed_closure
  have hgen : OrbitOdd μ ⊆ (A : Set C(X, ℂ)) := fun _ hf =>
    subset_closure (NonUnitalAlgebra.subset_adjoin ℂ hf)
  let I : Ideal C(X, ℂ) := {
    carrier := {f | ∀ b : C(X, ℂ), b * f ∈ A}
    zero_mem' := by
      intro b
      rw [mul_zero]
      exact A.zero_mem
    add_mem' := by
      intro f h hf hh b
      change b * (f + h) ∈ A
      rw [mul_add]
      exact A.add_mem (hf b) (hh b)
    smul_mem' := by
      intro c f hf b
      change b * (c * f) ∈ A
      rw [← mul_assoc]
      exact hf (b * c) }
  have hI : IsClosed (I : Set C(X, ℂ)) := by
    change IsClosed {f : C(X, ℂ) | ∀ b : C(X, ℂ), b * f ∈ A}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun b => hA.preimage (continuous_const.mul continuous_id)
  have hodd : OrbitOdd μ ⊆ (I : Set C(X, ℂ)) := by
    intro f hf b
    obtain ⟨a, ha, haf⟩ := averaging μ b
    have h := A.add_mem (A.mul_mem (hgen ha) (hgen hf)) (hgen (haf f hf))
    rwa [← add_mul, sub_add_cancel] at h
  have hAI : (A : Set C(X, ℂ)) = (I : Set C(X, ℂ)) := by
    apply Subset.antisymm (subset_closed_ideal μ I hI hodd)
    intro f hf
    change (∀ b : C(X, ℂ), b * f ∈ A) at hf
    change f ∈ A
    simpa only [one_mul] using hf 1
  let U : Set X := {x : X | ∀ g : G, g • x = x}ᶜ
  have hU (x : X) : x ∈ Uᶜ ↔ ∀ g : G, g • x = x := by simp [U]
  have hAD : (A : Set C(X, ℂ)) ⊆ (ContinuousMap.idealOfSet ℂ U : Set C(X, ℂ)) :=
    subset_closed_ideal μ _ (ContinuousMap.idealOfSet_closed ℂ U) fun f hf =>
      ContinuousMap.mem_idealOfSet.mpr fun x hx => vanish μ f hf x ((hU x).1 hx)
  rw [hAI] at hAD
  have hIU : ContinuousMap.setOfIdeal I = U := by
    ext x
    rw [ContinuousMap.mem_setOfIdeal]
    constructor
    · rintro ⟨f, hf, hn⟩
      by_contra hx
      exact hn (ContinuousMap.mem_idealOfSet.mp (hAD hf) hx)
    · intro hx
      obtain ⟨g, hg⟩ : ∃ g : G, g • x ≠ x := by
        simpa [U] using hx
      obtain ⟨b, hb, hgb⟩ := separates hg
      refine ⟨shift b g - b, hodd (diff_mem μ b g), ?_⟩
      change b (g • x) - b x ≠ 0
      simp [hb, hgb]
  have h := ContinuousMap.idealOfSet_ofIdeal_isClosed (I := I) hI
  rw [hIU] at h
  change (A : Set C(X, ℂ)) = _
  rw [hAI, ← h]
  ext f
  change f ∈ ContinuousMap.idealOfSet ℂ U ↔ ∀ x, (∀ g : G, g • x = x) → f x = 0
  simp only [ContinuousMap.mem_idealOfSet, hU]

end OrbitWork

theorem OMA.solution : type_of% @OMA.S_mo_184400.main := by
  intro G X _ _ _ _ _ _ _ _ _ _ _ μ _ _
  exact OrbitWork.result μ