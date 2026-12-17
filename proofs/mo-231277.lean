import OMAStatements.S_mo_231277

open scoped CompactConvergenceCLM BigOperators
open Filter Topology OMA.S_mo_231277

namespace OMA.S_mo_231277

private theorem translate_apply (g : G) (T : D) (f : Tests) :
    (translate g T).val f = T.val (fun x => f (g + x)) := rfl

private theorem translate_isAction : Action D translate := by
  refine ⟨inferInstance, ?_, ?_, continuous_pi (fun g => (translate g).continuous)⟩
  · intro T
    apply Subtype.ext
    ext f j
    simp [translate_apply]
  · intro g h T
    apply Subtype.ext
    ext f j
    simp [translate_apply, add_left_comm, add_comm]

private noncomputable def sign (a : ZMod 2) : ℝ :=
  if a = 0 then 1 else -1

private theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  exact h x

private theorem one_add_one_bit : (1 : ZMod 2) + 1 = 0 := by decide

private theorem sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [sign, one_add_one_bit]

private noncomputable def character (j : ℕ) : Tests :=
  fun x _ => sign (x j)

private theorem translated_character (g : G) (j : ℕ) :
    (fun x => character j (g + x)) = sign (g j) • character j := by
  funext x i
  exact sign_add (g j) (x j)

private noncomputable def evaluate (f : Tests) (j : ℕ) : D →L[ℝ] ℝ where
  toFun T := T.val f j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp ((continuous_eval_const f).comp continuous_subtype_val)

-- Each group element uses only finitely many character coordinates.
private noncomputable def cocycle (g : G) : D →L[ℝ] ℝ :=
  ∑ j ∈ g.support, evaluate (character j) j

private theorem evaluate_translate (g : G) (j : ℕ) (T : D) :
    evaluate (character j) j (translate g T) =
      sign (g j) * evaluate (character j) j T := by
  change (translate g T).val (character j) j = sign (g j) * T.val (character j) j
  rw [translate_apply, translated_character, map_smul]
  rfl

private theorem cocycle_add (g h : G) (T : D) :
    cocycle (g + h) T = cocycle h T + cocycle g (translate h T) := by
  classical
  let a := fun (j : ℕ) (b : ZMod 2) => if b = 0 then 0 else evaluate (character j) j T
  have sum_eq (g' : G) :
      g'.sum a = cocycle g' T := by
    simp only [Finsupp.sum, cocycle, sum_apply]
    exact Finset.sum_congr rfl fun j hj => if_neg (Finsupp.mem_support_iff.mp hj)
  have translated_sum :
      g.sum (fun j b => if b = 0 then 0 else
        sign (h j) * evaluate (character j) j T) = cocycle g (translate h T) := by
    simp only [Finsupp.sum, cocycle, sum_apply]
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_neg (Finsupp.mem_support_iff.mp hj), evaluate_translate]
  calc
    cocycle (g + h) T = (g + h).sum a := (sum_eq _).symm
    _ = ∑ j ∈ g.support ∪ h.support, a j (g j + h j) :=
      Finsupp.sum_of_support_subset _ Finsupp.support_add _ (by simp [a])
    _ = ∑ j ∈ g.support ∪ h.support,
          (a j (h j) + (if g j = 0 then 0 else
            sign (h j) * evaluate (character j) j T)) := by
      apply Finset.sum_congr rfl
      intro j _
      generalize hg : g j = u
      generalize hh : h j = v
      rcases bit_cases u with rfl | rfl <;> rcases bit_cases v with rfl | rfl <;>
        simp [a, sign, one_add_one_bit]
    _ = cocycle h T + cocycle g (translate h T) := by
      rw [Finset.sum_add_distrib, ← sum_eq h, ← translated_sum,
        Finsupp.sum_of_support_subset h Finset.subset_union_right _ (by simp [a]),
        Finsupp.sum_of_support_subset g Finset.subset_union_left _ (by simp)]

private noncomputable def extension (g : G) : (D × ℝ) →L[ℝ] (D × ℝ) :=
  ((translate g).comp (ContinuousLinearMap.fst ℝ D ℝ)).prod
    (ContinuousLinearMap.snd ℝ D ℝ + (cocycle g).comp (ContinuousLinearMap.fst ℝ D ℝ))

private theorem extension_isAction : Action (D × ℝ) extension := by
  refine ⟨inferInstance, ?_, ?_, continuous_pi (fun g => (extension g).continuous)⟩
  · intro x
    apply Prod.ext
    · exact translate_isAction.zero_act x.1
    · change x.2 + cocycle 0 x.1 = x.2
      simp [cocycle]
  · intro g h x
    apply Prod.ext
    · exact translate_isAction.add_act g h x.1
    · change x.2 + cocycle (g + h) x.1 =
        x.2 + cocycle h x.1 + cocycle g (translate h x.1)
      rw [cocycle_add, add_assoc]

private noncomputable def evaluationAt (x : G) (j : ℕ) : D := by
  classical
  let atX := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G => V) x
  let atZero := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ => ℝ) 0
  let T : Tests →L[ℝ] V := ContinuousLinearMap.pi fun i =>
    if i = j then atZero.comp atX else 0
  refine ⟨T, {x}, fun f hf => ?_⟩
  have hz := hf x (Finset.mem_singleton_self x)
  funext i
  change (if i = j then atZero.comp atX else 0) f = 0
  split
  · change f x 0 = 0
    rw [hz]
    rfl
  · rfl

private theorem evaluationAt_apply (x : G) (j : ℕ) (f : Tests) (i : ℕ) :
    (evaluationAt x j).val f i = if i = j then f x 0 else 0 := by
  classical
  let atX := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G => V) x
  let atZero := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ => ℝ) 0
  change (if i = j then atZero.comp atX else 0) f = if i = j then f x 0 else 0
  by_cases h : i = j
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h]
    rfl

private theorem translate_evaluationAt (g x : G) (j : ℕ) :
    translate g (evaluationAt x j) = evaluationAt (g + x) j := by
  apply Subtype.ext
  ext f i
  simp [translate_apply, evaluationAt_apply]

private theorem evaluationAt_tendsto (x : ℕ → G) :
    Tendsto (fun j => evaluationAt (x j) j) atTop (𝓝 (0 : D)) := by
  rw [tendsto_subtype_rng]
  change Tendsto (fun j => (evaluationAt (x j) j).val) atTop (𝓝 (0 : Operators))
  let e := CompactConvergenceCLM.piEquivL ℝ Tests (fun _ : ℕ => ℝ)
  -- Each fixed output coordinate is eventually identically zero on the test space.
  have h : Tendsto (fun j => e.symm (evaluationAt (x j) j).val) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.2
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with j hj
    ext f
    simp [e, evaluationAt_apply, Nat.ne_of_lt hj]
  simpa [Function.comp_def] using (e.continuous.tendsto 0).comp h

private noncomputable def generator (j : ℕ) : G := Finsupp.single j 1

private theorem cocycle_generator (j : ℕ) :
    cocycle (generator j) (evaluationAt 0 j) = 1 := by
  classical
  simp [cocycle, generator, Finsupp.support_single]
  change (evaluationAt 0 j).val (character j) j = 1
  simp [evaluationAt_apply, character, sign]

private theorem no_section :
    ¬ ∃ s : D →L[ℝ] (D × ℝ),
      (∀ x, (s x).1 = x) ∧ ∀ g x, s (translate g x) = extension g (s x) := by
  rintro ⟨s, hs, heq⟩
  have h₀ := ((ContinuousLinearMap.snd ℝ D ℝ).comp s).continuous.tendsto (0 : D)
  have h₁ := h₀.comp (evaluationAt_tendsto (fun _ => 0))
  have h₂ := h₀.comp (evaluationAt_tendsto generator)
  have hdiff : Tendsto (fun j =>
      (s (evaluationAt (generator j) j)).2 - (s (evaluationAt 0 j)).2) atTop (𝓝 (0 : ℝ)) := by
    simpa [Function.comp_def] using h₂.sub h₁
  have hpoint (j : ℕ) :
      (s (evaluationAt (generator j) j)).2 - (s (evaluationAt 0 j)).2 = 1 := by
    have h := congrArg Prod.snd (heq (generator j) (evaluationAt 0 j))
    rw [translate_evaluationAt, add_zero] at h
    change (s (evaluationAt (generator j) j)).2 =
      (s (evaluationAt 0 j)).2 + cocycle (generator j) (s (evaluationAt 0 j)).1 at h
    rw [hs, cocycle_generator] at h
    linarith
  simp_rw [hpoint] at hdiff
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hdiff)

end OMA.S_mo_231277

theorem OMA.solution : type_of% @OMA.S_mo_231277.main :=
  ⟨translate_isAction, extension, extension_isAction, fun _ _ => rfl,
    ⟨ContinuousLinearMap.inl ℝ D ℝ, fun _ => rfl⟩, no_section⟩
