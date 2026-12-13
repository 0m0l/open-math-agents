import OMAStatements.S_mo_299309

open OMA.S_mo_299309
open Set

theorem OMA.solution : type_of% @OMA.S_mo_299309.main := by
  classical
  intro X _ hp S hS
  refine ⟨S + 1, by linarith, ?_⟩
  intro n v hv
  choose γ hγ using fun i : Fin (n + 1) => hp (v 0) (v i) 1 one_pos
  let D := ↥(stdSimplex ℝ (Fin (n + 1)))
  have hc (i : Fin (n + 1)) : Continuous (fun x : D => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hpair (x : D) (i j : Fin (n + 1)) (hij : i ≠ j) :
      x.val i + x.val j ≤ 1 := by
    rw [← x.property.2]
    exact Finset.add_le_sum (fun k _ => x.property.1 k)
      (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hunique (x : D) (i j : Fin (n + 1)) (hi : 1 / 2 < x.val i)
      (hj : 1 / 2 < x.val j) : i = j := by
    by_contra h
    have := hpair x i j h
    linarith
  let p (i : Fin (n + 1)) (x : D) : unitInterval :=
    ⟨max 0 (2 * x.val i - 1), le_max_left _ _, by
      have := stdSimplex.le_one x i
      change x.val i ≤ 1 at this
      exact max_le (by norm_num) (by linarith)⟩
  have hpcont (i : Fin (n + 1)) : Continuous (p i) := by
    apply Continuous.subtype_mk
    exact continuous_const.max ((continuous_const.mul (hc i)).sub continuous_const)
  have hpzero (i : Fin (n + 1)) (x : D) (h : x.val i ≤ 1 / 2) : p i x = 0 := by
    apply Subtype.ext
    change max 0 (2 * x.val i - 1) = 0
    exact max_eq_left (by linarith)
  let C (i : Fin (n + 1)) : Set D := {x | ∀ j, j ≠ i → x.val j ≤ 1 / 2}
  have hclosed (i : Fin (n + 1)) : IsClosed (C i) := by
    have he : C i = ⋂ j : {j : Fin (n + 1) // j ≠ i}, {x : D | x.val j.val ≤ 1 / 2} := by
      ext x
      simp only [C, mem_setOf_eq, mem_iInter, Subtype.forall]
    rw [he]
    exact isClosed_iInter fun j => isClosed_le (hc j.val) continuous_const
  have hcover : ⋃ i, C i = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : ∃ i : Fin (n + 1), 1 / 2 < x.val i
    · obtain ⟨i, hi⟩ := h
      refine mem_iUnion.mpr ⟨i, ?_⟩
      intro j hj
      by_contra! hj'
      exact hj (hunique x j i hj' hi)
    · refine mem_iUnion.mpr ⟨0, ?_⟩
      intro j hj
      exact le_of_not_gt fun hj' => h ⟨j, hj'⟩
  let f (x : D) : X :=
    if h : ∃ i : Fin (n + 1), 1 / 2 < x.val i then
      γ (Classical.choose h) (p (Classical.choose h) x)
    else v 0
  have hf (i : Fin (n + 1)) (x : D) (hx : x ∈ C i) :
      f x = γ i (p i x) := by
    unfold f
    split
    · rename_i h
      have he : Classical.choose h = i := by
        by_contra hne
        exact (not_lt_of_ge (hx _ hne)) (Classical.choose_spec h)
      rw [he]
    · rename_i h
      rw [hpzero i x (le_of_not_gt fun hi => h ⟨i, hi⟩), Path.source]
  have hcont : Continuous f := by
    apply (locallyFinite_of_finite C).continuous hcover hclosed
    intro i
    exact ((γ i).continuous.comp (hpcont i)).continuousOn.congr (fun x hx => hf i x hx)
  refine ⟨⟨f, hcont⟩, ?_, ?_⟩
  · intro i
    let x : D := ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩
    have hx : x ∈ C i := by
      intro j hj
      change (Pi.single i 1 : Fin (n + 1) → ℝ) j ≤ 1 / 2
      simp [Pi.single_eq_of_ne hj]
    change f x = v i
    rw [hf i x hx]
    have he : p i x = 1 := by
      apply Subtype.ext
      change max 0 (2 * (Pi.single i 1 : Fin (n + 1) → ℝ) i - 1) = 1
      norm_num
    rw [he, Path.target]
  · intro x
    have hx : x ∈ ⋃ i, C i := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    change dist (f x) (v 0) ≤ S + 1
    rw [hf i x hi]
    have hdist : edist (γ i (p i x)) (γ i 0) ≤ ENNReal.ofReal (S + 1) :=
      (eVariationOn.edist_le (fun t : unitInterval => γ i t) (mem_univ _) (mem_univ _)).trans
        ((hγ i).trans (ENNReal.ofReal_le_ofReal (by linarith [hv 0 i])))
    rw [Path.source] at hdist
    exact (edist_le_ofReal (by linarith)).mp hdist
