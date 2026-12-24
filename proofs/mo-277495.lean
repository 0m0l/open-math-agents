import OMAStatements.S_mo_277495

open OMA.S_mo_277495
open scoped Topology

namespace OMA.Mo277495Counterexample

private def p : Quad := ⟨0, 0, 0, -1, 0⟩
private def q : Quad := ⟨0, 0, 1, 0, 0⟩

private lemma no_center : ¬ ∃ z, center p q z := by
  rintro ⟨⟨x, y⟩, hzero, U, hU, hz, horbit⟩
  have hx2 := congrArg Prod.snd hzero
  change q.val x y = 0 at hx2
  have hx : x = 0 := by
    simp [q, Quad.val] at hx2
    exact hx2
  subst x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (0, y) hz
  have hw : (0, y + ε / 2) ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_prod_same_left, Real.dist_eq]
    rw [show y + ε / 2 - y = ε / 2 by ring, abs_of_pos (by linarith)]
    linarith
  have hne : ((0, y + ε / 2) : Pt) ≠ (0, y) := by
    intro heq
    have := congrArg Prod.snd heq
    change y + ε / 2 = y at this
    linarith
  obtain ⟨γ, hγ, _, _, hnonzero⟩ := horbit _ hw hne
  apply hnonzero 0
  rw [hγ]
  simp [field, p, q, Quad.val]

private lemma coeff_zero (z : Pt) : coeff p q z = 0 := by
  unfold coeff detF field Quad.dx Quad.dy Quad.val p q
  dsimp
  apply div_eq_zero_iff.mpr
  left
  ring

private lemma curv_zero (z : Pt) : curv p q z = 0 := by
  simp [curv, coeff_zero]

end OMA.Mo277495Counterexample

open OMA.Mo277495Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277495.main) := by
  intro h
  have hp : p.full := Or.inr (Or.inl (by norm_num [p]))
  have hq : q.full := Or.inl (by norm_num [q])
  have hd : detF p q (1, 0) ≠ 0 := by
    norm_num [detF, field, p, q, Quad.val]
  obtain ⟨f, _, hf, hdf⟩ := h p q hp hq no_center (1, 0) hd (curv_zero _)
  have heq : f =ᶠ[𝓝 ((1, 0) : Pt)] (fun _ => (0 : ℝ)) :=
    hf.mono fun w hw => hw.mpr (curv_zero w)
  apply hdf
  rw [heq.fderiv_eq (𝕜 := ℝ)]
  simp
