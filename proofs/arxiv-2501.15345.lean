import OMAStatements.S_arxiv_2501_15345

open OMA.S_arxiv_2501_15345 Set

theorem lower {n : ℕ} (f : Cost n) {S : Set (Vec n)} (hS : IsCompact S)
    {x : Vec n} (hx : x ∈ S) : minimum f S ≤ f x :=
  csInf_le (hS.image f.continuous).bddBelow ⟨x, hx, rfl⟩

theorem hullLower {n : ℕ} (f : Cost n) {S : Set (Vec n)} (hS : IsCompact S)
    {x : Vec n} (hx : x ∈ closedConvexHull ℝ S) : minimum f S ≤ f x := by
  exact closedConvexHull_min (fun y hy => lower f hS hy)
    (convex_halfSpace_ge f.toLinearMap.isLinear _)
    (isClosed_le continuous_const f.continuous) hx

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15345.main := by
  intro n p m F mult hF hfeas
  obtain ⟨z, hz⟩ := hfeas
  let B := fun b => ⋂ j, F b j
  let μ := fun b => ∑ j, mult b j
  have memB (b) : z ∈ B b := mem_iInter.mpr (hz b)
  have comp (b) : IsCompact (B b) :=
    (hF b 0).of_isClosed_subset (isClosed_iInter fun j => (hF b j).isClosed) (iInter_subset _ 0)
  have first : (∑ b, ∑ j, minimum (mult b j) (F b j)) ≤ ∑ b, minimum (μ b) (B b) := by
    apply Finset.sum_le_sum
    intro b _
    unfold minimum
    refine le_csInf ⟨_, z, memB b, rfl⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    simp [μ]
    exact Finset.sum_le_sum fun j _ => lower _ (hF b j) (mem_iInter.mp hx j)
  have second : (∑ b, minimum (μ b) (B b)) ≤
      minimum (∑ b, μ b) (⋂ b, closedConvexHull ℝ (B b)) := by
    unfold minimum
    refine le_csInf ⟨_, z, mem_iInter.mpr (fun b => subset_closedConvexHull (memB b)), rfl⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    simp
    exact Finset.sum_le_sum fun b _ => hullLower (μ b) (comp b) (mem_iInter.mp hx b)
  refine ⟨first, second, fun he => ⟨sub_nonneg.mpr first, ?_⟩⟩
  rw [he]
  exact sub_le_sub_right second _
