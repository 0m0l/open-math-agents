import OMAReductions.R_mo_163210_R1

/- Credit: @bigdegenenergy. -/

open TopologicalSpace

theorem OMA.solution : OMA.R_mo_163210_R1.H1 := by
  classical
  intro 𝕜 _ Γ Z _ _ _ h
  obtain ⟨T, c, hc, hT⟩ := h
  let e : Γ → lp (fun _ : Γ => 𝕜) 2 := fun i => lp.single 2 i 1
  -- Distinct unit vectors remain uniformly separated under the embedding.
  have hsep (i j : Γ) (hij : i ≠ j) : c ≤ dist (T (e i)) (T (e j)) := by
    have hnorm := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (e i - e j) i
    have hcoord : (e i - e j) i = (1 : 𝕜) := by
      change e i i - e j i = _
      simp [e, Pi.single_eq_of_ne hij]
    rw [hcoord, norm_one] at hnorm
    rw [dist_eq_norm, ← map_sub]
    exact (le_mul_of_one_le_right hc.le hnorm).trans (hT _)
  -- A dense sequence supplies an index within distance c/2 of each image.
  obtain ⟨d, hd⟩ := exists_dense_seq (α := Z)
  have hnear (i : Γ) : ∃ n, dist (T (e i)) (d n) < c / 2 :=
    hd.exists_dist_lt _ (by positivity)
  choose f hf using hnear
  refine Function.Injective.countable (f := f) ?_
  intro i j heq
  by_contra hij
  have htri := dist_triangle (T (e i)) (d (f i)) (T (e j))
  rw [dist_comm (d (f i)), heq] at htri
  have hi := hf i
  rw [heq] at hi
  linarith [hsep i j hij, hf j]
