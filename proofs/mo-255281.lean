import OMAStatements.S_mo_255281
import Mathlib

/-!
Send `a` to `b i j := a s(i, j)` and back through `Sym2.lift`. For `a` vanishing off the edges,
`(incMatrix *ᵥ a) v = ∑ j, a s(v, j)`, since the map `j ↦ s(v, j)` is a bijection onto the
unordered pairs containing `v`. Column sums equal row sums by symmetry.
-/

theorem OMA.solution : type_of% @OMA.S_mo_255281.main := by
  intro V _ _ G _
  have key : ∀ a : Sym2 V → ℝ, (∀ e ∉ G.edgeSet, a e = 0) → ∀ v,
      (G.incMatrix ℝ).mulVec a v = ∑ j, a s(v, j) := by
    intro a ha v
    change ∑ e, G.incMatrix ℝ v e * a e = _
    have h1 : ∀ e, G.incMatrix ℝ v e * a e = if v ∈ e then a e else 0 := by
      intro e
      by_cases he : e ∈ G.edgeSet
      · by_cases hv : v ∈ e
        · rw [if_pos hv, G.incMatrix_of_mem_incidenceSet (R := ℝ) ⟨he, hv⟩, one_mul]
        · rw [if_neg hv, G.incMatrix_of_notMem_incidenceSet (R := ℝ)
            (fun h : e ∈ G.incidenceSet v => hv h.2), zero_mul]
      · rw [ha e he, mul_zero, ite_self]
    have himg : Finset.univ.image (fun j => s(v, j))
        = Finset.univ.filter (fun e : Sym2 V => v ∈ e) := by
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
        Sym2.mem_iff_exists]
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨j, hj.symm⟩
      · rintro ⟨j, hj⟩
        exact ⟨j, hj.symm⟩
    rw [Finset.sum_congr rfl (fun e _ => h1 e), ← Finset.sum_filter, ← himg,
      Finset.sum_image (fun x _ y _ h => Sym2.congr_right.1 h)]
  refine ⟨
    { toFun := fun a => ⟨fun i j => a.1 s(i, j), ?_, ?_, ?_, ?_⟩
      invFun := fun b => ⟨Sym2.lift ⟨fun i j => b.1 i j, b.2.1⟩, ?_, ?_⟩
      left_inv := fun a => Subtype.ext (funext fun e => Sym2.ind (fun x y => rfl) e)
      right_inv := fun b => Subtype.ext (funext fun i => funext fun j => rfl) },
    fun _ _ _ => rfl⟩
  · intro i j
    show a.1 s(i, j) = a.1 s(j, i)
    rw [Sym2.eq_swap]
  · intro i j hij
    exact a.2.1 _ (fun h => hij (G.mem_edgeSet.1 h))
  · intro i
    show ∑ j, a.1 s(i, j) = 0
    rw [← key a.1 a.2.1 i, a.2.2, Pi.zero_apply]
  · intro j
    show ∑ i, a.1 s(i, j) = 0
    have hs : ∀ i, a.1 s(i, j) = a.1 s(j, i) := fun i => by rw [Sym2.eq_swap]
    simp only [hs]
    rw [← key a.1 a.2.1 j, a.2.2, Pi.zero_apply]
  · intro e
    induction e using Sym2.ind with
    | h x y =>
      intro h
      rw [Sym2.lift_mk]
      exact b.2.2.1 x y (fun hadj => h (G.mem_edgeSet.2 hadj))
  · have hz : ∀ e ∉ G.edgeSet, Sym2.lift ⟨fun i j => b.1 i j, b.2.1⟩ e = 0 := by
      intro e
      induction e using Sym2.ind with
      | h x y =>
        intro h
        rw [Sym2.lift_mk]
        exact b.2.2.1 x y (fun hadj => h (G.mem_edgeSet.2 hadj))
    funext v
    rw [key _ hz v]
    simp only [Sym2.lift_mk, Pi.zero_apply]
    exact b.2.2.2.1 v
