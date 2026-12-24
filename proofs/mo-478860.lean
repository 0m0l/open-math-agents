import OMAStatements.S_mo_478860
theorem OMA.solution : type_of% @OMA.S_mo_478860.main := by
  intro E X Y S ι _ _ _ _ _ _ _ n l m N dN mag e j U V dim scalar kato start sup dense iso
    compat sep
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn : (n : ℝ) < 2 * m := by exact_mod_cast dim
  let r (a : ℕ) := (1/2:ℝ) - a / (2*m : ℝ)
  have pos (a : ℕ) (ha : a ≤ m) : 0 ≤ r a := by
    have le : (a : ℝ) ≤ m := by exact_mod_cast ha
    unfold r
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have steps (a : ℕ) (ha : a ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ i, i + a ≤ l+m → ∀ u, N (r a) (mag i u) ≤ C * ‖u‖ := by
    induction a with
    | zero =>
      refine ⟨1, zero_le_one, ?_⟩
      intro i hi u
      simpa [r] using start i hi u
    | succ a ih =>
      have ha' := Nat.le_of_succ_le ha
      obtain ⟨C, hC, bound⟩ := ih ha'
      have gap : r a - r (a+1) = 1 / (2*m:ℝ) := by
        unfold r
        rw [Nat.cast_add, Nat.cast_one]
        ring
      have drop : r (a+1) < r a := sub_pos.mp (by rw [gap]; positivity)
      have half : r a ≤ 1/2 := sub_le_self _ (by positivity)
      have subcrit : (r a - r (a+1)) * n < 1 := by
        rw [gap, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith
      obtain ⟨B, hB, hs⟩ := scalar _ _ (pos _ ha) drop half subcrit
      refine ⟨B*(C+C), by positivity, ?_⟩
      intro i hi u
      apply (hs (mag i u)).trans
      rw [mul_assoc, add_mul]
      apply mul_le_mul_of_nonneg_left _ hB
      exact add_le_add (bound i (by omega) u)
        ((kato _ (pos _ ha') half i u).trans (bound (i+1) (by omega) u))
  obtain ⟨C, _, bound⟩ := steps m le_rfl
  have last : r m = 0 := by unfold r; field_simp; ring
  have hj (u : E) : ‖j u‖ ≤ C * ‖u‖ := by
    apply sup
    intro i hi
    simpa only [last] using bound i (by omega) u
  let J := (j.mkContinuous C hj).extend e
  have he (u : E) : J (e u) = j u :=
    (j.mkContinuous C hj).extend_eq dense iso.isUniformInducing u
  have pair (i : ι) : ⇑(U i) = (fun x => V i (J x)) := by
    apply Continuous.ext_on dense (U i).continuous ((V i).continuous.comp J.continuous)
    rintro _ ⟨u, rfl⟩
    exact (compat i u).trans (congrArg (V i) (he u).symm)
  refine ⟨J, ?_, he⟩
  intro x y h
  apply sub_eq_zero.mp
  apply sep
  intro i
  rw [map_sub, congrFun (pair i) x, congrFun (pair i) y, h, sub_self]
