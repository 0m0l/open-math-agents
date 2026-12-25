import OMAStatements.S_mo_346777

/-!
Source: https://mathoverflow.net/questions/346777
Credit: @Kay0k1

Cellular approximation for maps of the interval with endpoint vertices: move both vertex images to nearest vertices by a straight homotopy, using affine interpolation at the final time. Not a historical attribution.
-/

theorem OMA.solution : type_of% @OMA.S_mo_346777.main := by
  intro f hf hm
  let v := fun z : ℝ => if z ≤ 1/2 then (0:ℝ) else 1
  let g := fun x : ℝ => (1-x)*v (f 0)+x*v (f 1)
  refine ⟨fun q => (1-q.1)*f q.2+q.1*g q.2, by unfold g; fun_prop, ?_, ?_, ?_⟩
  · simp
  · intro t ht x hx
    have blend (s a b : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
        (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
        (1-s)*a+s*b ∈ Set.Icc (0:ℝ) 1 :=
      convex_Icc (0:ℝ) 1 ha hb (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hv (z : ℝ) : v z ∈ Set.Icc (0:ℝ) 1 := by unfold v; split <;> simp
    exact blend t _ _ ht (hm hx) (blend x _ _ hx (hv _) (hv _))
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> simp [g, v] <;> exact le_or_gt _ _
