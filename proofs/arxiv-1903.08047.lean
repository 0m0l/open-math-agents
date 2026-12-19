import OMAStatements.S_arxiv_1903_08047

namespace OMA.CE

open Set MeasureTheory OMA.S_arxiv_1903_08047

lemma sq_lt3 {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : (3 - x^2) ≠ 0 := by
  obtain ⟨h1, h2⟩ := hx; nlinarith

lemma cval_deriv (x : ℝ) (hx : 3 - x^2 ≠ 0) :
    HasDerivAt (fun u : ℝ => 4*u/(3-u^2)^2) (12*(1+x^2)/(3-x^2)^3) x := by
  have h1 : HasDerivAt (fun u : ℝ => 4*u) 4 x := by
    simpa using (hasDerivAt_id x).const_mul (4:ℝ)
  have h2 : HasDerivAt (fun u : ℝ => (3-u^2)^2) (2*(3-x^2)*(-(2*x))) x := by
    exact (((hasDerivAt_pow 2 x).const_sub 3).pow 2).congr_deriv (by simp)
  refine (h1.div h2 (pow_ne_zero 2 hx)).congr_deriv ?_
  field_simp
  ring

lemma ftc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (-1:ℝ) 1)
    (hd : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (Icc (-1:ℝ) 1)) :
    ∫ x in a..b, f' x = f b - f a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx; rw [uIcc_of_le hab] at hx; exact hd x (hsub hx)
  · apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]; exact hc.mono hsub

lemma cont_C : ContinuousOn (fun u : ℝ => 4*u/(3-u^2)^2) (Icc (-1:ℝ) 1) := by
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x hx; exact pow_ne_zero 2 (sq_lt3 hx)

noncomputable def Cc : Coordinate where
  value := fun u => 4*u/(3-u^2)^2
  continuous := cont_C
  monotone := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cont_C
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Icc (-1:ℝ) 1 := Ioo_subset_Icc_self hx
    rw [(cval_deriv x (sq_lt3 hx')).deriv]
    obtain ⟨a, b⟩ := hx
    have : 0 < 3 - x^2 := by nlinarith
    positivity
  left := by norm_num
  right := by norm_num
  derivative_pos := by
    intro x hx
    have hx' : x ∈ Icc (-1:ℝ) 1 := Ioo_subset_Icc_self hx
    rw [(cval_deriv x (sq_lt3 hx')).deriv]
    obtain ⟨a, b⟩ := hx
    have : 0 < 3 - x^2 := by nlinarith
    positivity

noncomputable def Pp : ParentDensity where
  weight := fun _ => 1
  continuous := continuousOn_const
  positive := by intros; norm_num
  mass := by simp; norm_num

lemma wQ_deriv (x : ℝ) :
    HasDerivAt (fun u : ℝ => (u+1)^2/(u^2+1)) (2*(1-x^2)/(1+x^2)^2) x := by
  have h1 : HasDerivAt (fun u : ℝ => (u+1)^2) (2*(x+1)) x := by
    exact (((hasDerivAt_id x).add_const (1:ℝ)).pow 2).congr_deriv (by simp)
  have h2 : HasDerivAt (fun u : ℝ => u^2+1) (2*x) x := by
    exact ((hasDerivAt_pow 2 x).add_const (1:ℝ)).congr_deriv (by simp)
  have hx : x^2+1 ≠ 0 := by positivity
  refine (h1.div h2 hx).congr_deriv ?_
  field_simp
  ring

lemma cont_wQ : ContinuousOn (fun u : ℝ => 2*(1-u^2)/(1+u^2)^2) (Icc (-1:ℝ) 1) := by
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x _; positivity

noncomputable def Qq : ParentDensity where
  weight := fun u => 2*(1-u^2)/(1+u^2)^2
  continuous := cont_wQ
  positive := by
    intro x hx
    obtain ⟨a, b⟩ := hx
    have : 0 < 1 - x^2 := by nlinarith
    positivity
  mass := by
    rw [ftc (f := fun u : ℝ => (u+1)^2/(u^2+1)) (by norm_num) subset_rfl
      (fun x _ => wQ_deriv x) cont_wQ]
    norm_num

lemma cwQ_deriv (x : ℝ) (hx : 3 - x^2 ≠ 0) :
    HasDerivAt (fun u : ℝ => 2/((u^2-3)*(u^2+1)))
      (4*x/(3-x^2)^2 * (2*(1-x^2)/(1+x^2)^2)) x := by
  have h2 : HasDerivAt (fun u : ℝ => (u^2-3)*(u^2+1)) (2*x*(x^2+1) + (x^2-3)*(2*x)) x := by
    exact (((hasDerivAt_pow 2 x).sub_const (3:ℝ)).mul ((hasDerivAt_pow 2 x).add_const (1:ℝ))).congr_deriv (by simp)
  have hx2 : (x^2-3)*(x^2+1) ≠ 0 := by
    apply mul_ne_zero
    · intro h; apply hx; linarith
    · positivity
  refine ((hasDerivAt_const x (2:ℝ)).div h2 hx2).congr_deriv ?_
  have : x^2 - 3 ≠ 0 := by intro h; apply hx; linarith
  field_simp
  ring

lemma cont_CwQ : ContinuousOn (fun u : ℝ => 4*u/(3-u^2)^2 * (2*(1-u^2)/(1+u^2)^2))
    (Icc (-1:ℝ) 1) := cont_C.mul cont_wQ

lemma C_deriv' (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (fun u : ℝ => 2/(3-u^2)) (4*x/(3-x^2)^2 * 1) x := by
  have h2 : HasDerivAt (fun u : ℝ => 3-u^2) (-(2*x)) x := by
    exact ((hasDerivAt_pow 2 x).const_sub (3:ℝ)).congr_deriv (by simp)
  have h3 := sq_lt3 hx
  refine ((hasDerivAt_const x (2:ℝ)).div h2 h3).congr_deriv ?_
  field_simp
  ring

end OMA.CE

open OMA.CE OMA.S_arxiv_1903_08047 Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1903_08047.main) := by
  intro h
  have hreg : ∀ u ∈ parameterInterior, medianRegression Cc Pp u = medianRegression Cc Qq u := by
    intro u hu
    have hu' : u ∈ Icc (-1:ℝ) 1 := Ioo_subset_Icc_self hu
    obtain ⟨a, b⟩ := hu
    have s1 : Icc (-1:ℝ) u ⊆ Icc (-1) 1 := Icc_subset_Icc le_rfl b.le
    have s2 : Icc u (1:ℝ) ⊆ Icc (-1) 1 := Icc_subset_Icc a.le le_rfl
    have e1 : ∫ v in (-1:ℝ)..u, Cc.value v * Pp.weight v = 2/(3-u^2) - 2/(3-(-1)^2) :=
      ftc (f := fun u : ℝ => 2/(3-u^2)) a.le s1 C_deriv' (cont_C.mul continuousOn_const)
    have e2 : ∫ v in u..(1:ℝ), Cc.value v * Pp.weight v = 2/(3-1^2) - 2/(3-u^2) :=
      ftc (f := fun u : ℝ => 2/(3-u^2)) b.le s2 C_deriv' (cont_C.mul continuousOn_const)
    have e3 : ∫ v in (-1:ℝ)..u, Pp.weight v = u - (-1) := by
      show ∫ v in (-1:ℝ)..u, (1:ℝ) = _
      simp
    have e4 : ∫ v in u..(1:ℝ), Pp.weight v = 1 - u := by
      show ∫ v in u..(1:ℝ), (1:ℝ) = _
      simp
    have e5 : ∫ v in (-1:ℝ)..u, Cc.value v * Qq.weight v
        = 2/((u^2-3)*(u^2+1)) - 2/(((-1)^2-3)*((-1)^2+1)) :=
      ftc (f := fun u : ℝ => 2/((u^2-3)*(u^2+1))) a.le s1
        (fun x hx => cwQ_deriv x (sq_lt3 hx)) cont_CwQ
    have e6 : ∫ v in u..(1:ℝ), Cc.value v * Qq.weight v
        = 2/((1^2-3)*(1^2+1)) - 2/((u^2-3)*(u^2+1)) :=
      ftc (f := fun u : ℝ => 2/((u^2-3)*(u^2+1))) b.le s2
        (fun x hx => cwQ_deriv x (sq_lt3 hx)) cont_CwQ
    have e7 : ∫ v in (-1:ℝ)..u, Qq.weight v = (u+1)^2/(u^2+1) - ((-1)+1)^2/((-1)^2+1) :=
      ftc (f := fun u : ℝ => (u+1)^2/(u^2+1)) a.le s1 (fun x _ => wQ_deriv x) cont_wQ
    have e8 : ∫ v in u..(1:ℝ), Qq.weight v = (1+1)^2/(1^2+1) - (u+1)^2/(u^2+1) :=
      ftc (f := fun u : ℝ => (u+1)^2/(u^2+1)) b.le s2 (fun x _ => wQ_deriv x) cont_wQ
    unfold medianRegression
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    have h3 : 3 - u^2 ≠ 0 := sq_lt3 hu'
    have h3' : u^2 - 3 ≠ 0 := by intro h; apply h3; linarith
    have hp : u + 1 ≠ 0 := by intro h; linarith
    have hm : 1 - u ≠ 0 := by intro h; linarith
    have hq : u^2 + 1 ≠ 0 := by positivity
    have hA : (u+1)^2/(u^2+1) - ((-1)+1)^2/((-1)^2+1) ≠ 0 := by
      rw [show ((-1:ℝ)+1)^2/((-1)^2+1) = 0 by norm_num, sub_zero]
      exact div_ne_zero (pow_ne_zero 2 hp) hq
    have hB : (1+1)^2/(1^2+1) - (u+1)^2/(u^2+1) ≠ 0 := by
      rw [show ((1:ℝ)+1)^2/(1^2+1) - (u+1)^2/(u^2+1) = (1-u)^2/(u^2+1) by field_simp; ring]
      exact div_ne_zero (pow_ne_zero 2 hm) hq
    rw [div_left_inj' (by norm_num : (3:ℝ) ≠ 0)]
    rw [show ((-1:ℝ)+1)^2/((-1)^2+1) = 0 by norm_num, sub_zero] at hA ⊢
    rw [show ((1:ℝ)+1)^2/(1^2+1) - (u+1)^2/(u^2+1) = (1-u)^2/(u^2+1) by field_simp; ring] at hB ⊢
    rw [show u - (-1:ℝ) = u + 1 by ring]
    field_simp
    ring
  have key := h Cc Pp Qq hreg (-1/2) ⟨by norm_num, by norm_num⟩
  unfold cumulativeAt at key
  have e3 : ∫ v in (-1:ℝ)..(-1/2), Pp.weight v = (-1/2) - (-1) := by
    show ∫ v in (-1:ℝ)..(-1/2), (1:ℝ) = _
    simp
  have e7 : ∫ v in (-1:ℝ)..(-1/2), Qq.weight v
      = ((-1/2)+1)^2/((-1/2)^2+1) - ((-1)+1)^2/((-1)^2+1) :=
    ftc (f := fun u : ℝ => (u+1)^2/(u^2+1)) (by norm_num)
      (Icc_subset_Icc le_rfl (by norm_num)) (fun x _ => wQ_deriv x) cont_wQ
  rw [e3, e7] at key
  norm_num at key
