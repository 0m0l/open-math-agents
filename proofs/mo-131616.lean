import OMAStatements.S_mo_131616

open Filter Topology OMA.S_mo_131616

theorem OMA.solution : type_of% @OMA.S_mo_131616.main := by
  intro n A b hA hS hb
  have hg : ∀ (a c t : ℝ), 0 < a → 0 < c →
      c * |t| - c ^ 2 / a ≤ a / 2 * Real.exp (2 * t) - c * t := by
    intro a c t ha hc
    rcases le_total t 0 with ht | ht
    · rw [abs_of_nonpos ht]
      have : 0 < a / 2 * Real.exp (2 * t) := by positivity
      have : 0 ≤ c ^ 2 / a := by positivity
      linarith
    · rw [abs_of_nonneg ht]
      have he := Real.quadratic_le_exp_of_nonneg (by linarith : (0:ℝ) ≤ 2 * t)
      have key : a * t ^ 2 - 2 * c * t + c ^ 2 / a = (a * t - c) ^ 2 / a := by
        field_simp; ring
      have h0 : 0 ≤ a * t ^ 2 - 2 * c * t + c ^ 2 / a := by rw [key]; positivity
      have h1 : a / 2 * (1 + 2 * t + (2 * t) ^ 2 / 2) ≤ a / 2 * Real.exp (2 * t) := by
        apply mul_le_mul_of_nonneg_left he; positivity
      have hat : 0 ≤ a * t := by positivity
      nlinarith
  have hlow : ∀ (y : Fin n → ℝ) (k : Fin n),
      b k * ‖y k‖ - ∑ j, b j ^ 2 / A j j ≤ energy A b y := by
    intro y k
    have h1 : ∑ j, A j j * Real.exp (y j + y j) ≤ ∑ j, ∑ k, A j k * Real.exp (y j + y k) :=
      Finset.sum_le_sum fun j _ => Finset.single_le_sum
        (f := fun k => A j k * Real.exp (y j + y k))
        (fun k _ => by have := hA j k; positivity) (Finset.mem_univ j)
    have h2 : ∀ j, b j * |y j| - b j ^ 2 / A j j ≤ A j j / 2 * Real.exp (2 * y j) - b j * y j :=
      fun j => hg _ _ _ (hA j j) (hb j)
    have h3 : b k * |y k| ≤ ∑ j, b j * |y j| :=
      Finset.single_le_sum (f := fun j => b j * |y j|)
        (fun j _ => by have := hb j; positivity) (Finset.mem_univ k)
    have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j
    simp only [Finset.sum_sub_distrib] at h4
    have h5 : ∑ j, A j j / 2 * Real.exp (2 * y j) = (∑ j, A j j * Real.exp (y j + y j)) / 2 := by
      rw [Finset.sum_div]; congr 1; ext j; rw [two_mul]; ring
    unfold energy; rw [Real.norm_eq_abs]; linarith
  have hcont : Continuous (energy A b) := by unfold energy; fun_prop
  have hcoer : Tendsto (energy A b) (cocompact _) atTop := by
    rw [← Filter.coprodᵢ_cocompact, Filter.coprodᵢ, tendsto_iSup]
    intro k
    have hT : Tendsto (fun y : Fin n → ℝ => b k * ‖y k‖ + -∑ j, b j ^ 2 / A j j)
        (comap (fun y : Fin n → ℝ => y k) (cocompact ℝ)) atTop := by
      apply tendsto_atTop_add_const_right
      apply Tendsto.const_mul_atTop (hb k)
      exact tendsto_norm_cocompact_atTop.comp tendsto_comap
    exact tendsto_atTop_mono (fun y => by have := hlow y k; linarith) hT
  obtain ⟨y, hy⟩ := hcont.exists_forall_le hcoer
  refine ⟨y, hy, fun i => ?_⟩
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, e = fun j => if j = i then 1 else 0 := ⟨_, rfl⟩
  have hmin : IsLocalMin (fun t : ℝ => energy A b (fun j => y j + t * e j)) 0 := by
    have h0 : (fun j => y j + (0:ℝ) * e j) = y := by funext j; simp
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [h0]
    exact hy _
  have hlin : ∀ j, HasDerivAt (fun t : ℝ => y j + t * e j) (e j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (e j)).const_add (y j)
  have hin : ∀ j k, HasDerivAt (fun t : ℝ => A j k * Real.exp (y j + t * e j + (y k + t * e k)))
      (A j k * (Real.exp (y j + y k) * (e j + e k))) 0 := fun j k => by
    have := (((hlin j).add (hlin k)).exp).const_mul (A j k)
    simpa using this
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j t => ∑ k, A j k * Real.exp (y j + t * e j + (y k + t * e k)))
    (A' := fun j => ∑ k, A j k * (Real.exp (y j + y k) * (e j + e k)))
    (fun j _ => HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun k t => A j k * Real.exp (y j + t * e j + (y k + t * e k)))
      (A' := fun k => A j k * (Real.exp (y j + y k) * (e j + e k)))
      (fun k _ => hin j k))
  have hbl := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j t => b j * (y j + t * e j)) (A' := fun j => b j * e j)
    (fun j _ => (hlin j).const_mul (b j))
  have hd : HasDerivAt (fun t : ℝ => energy A b (fun j => y j + t * e j))
      ((∑ j, ∑ k, A j k * (Real.exp (y j + y k) * (e j + e k))) / 2 - ∑ j, b j * e j) 0 :=
    (hs.div_const 2).sub hbl
  have hD := hmin.hasDerivAt_eq_zero hd
  have hsum : ∑ j, ∑ k, A j k * (Real.exp (y j + y k) * (e j + e k)) =
      2 * ∑ k, A i k * Real.exp (y i) * Real.exp (y k) := by
    have h1 : ∀ j k, A j k * (Real.exp (y j + y k) * (e j + e k)) =
        e j * (A j k * Real.exp (y j + y k)) + e k * (A k j * Real.exp (y k + y j)) := by
      intro j k; rw [hS j k, add_comm (y k)]; ring
    simp only [h1, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun j k => e k * (A k j * Real.exp (y k + y j)))]
    rw [← two_mul]
    congr 1
    simp [← Finset.mul_sum, he, Real.exp_add, mul_assoc]
  have hbe : ∑ j, b j * e j = b i := by simp [he]
  rw [hsum, hbe] at hD
  linarith
