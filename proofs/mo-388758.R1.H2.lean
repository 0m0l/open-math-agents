import OMAReductions.R_mo_388758_R1

/-
H. A. Helfgott's expansion question (MathOverflow 388758).
Reduction by @bigdegenenergy. Proof by Astra 6.3 Medium.
-/
open OMA.S_mo_388758 Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private noncomputable def centered (s : Finset V) (v : V) : ℂ :=
  (if v ∈ s then 1 else 0) - ((s.card : ℝ) / Fintype.card V : ℝ)

private lemma centered_sum (hn : 0 < Fintype.card V) (s : Finset V) :
    ∑ v, centered s v = 0 := by
  have hn' : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [centered,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,card_univ,nsmul_eq_mul,Complex.ofReal_div,Complex.ofReal_natCast,mul_one]
  field_simp
  ring

omit [DecidableEq V] in
private lemma density_le (hn : 0 < Fintype.card V) (s : Finset V) :
    (s.card : ℝ) / Fintype.card V ≤ 1 := by
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast card_le_univ s

private lemma centered_norm (hn : 0 < Fintype.card V) (s : Finset V) (v : V) :
    ‖centered s v‖ =
      if v ∈ s then 1 - (s.card : ℝ) / Fintype.card V else (s.card : ℝ) / Fintype.card V := by
  by_cases h : v ∈ s
  · simp only [centered,if_pos h,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (density_le hn s))]
  · simp only [centered,if_neg h,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ (s.card : ℝ) / Fintype.card V by positivity)]

private lemma centered_variance (hn : 0 < Fintype.card V) (s : Finset V) :
    probL2Norm (centered s) ^ 2 =
      s.card * (1 - (s.card : ℝ) / Fintype.card V) / Fintype.card V := by
  unfold probL2Norm
  rw [Real.sq_sqrt (by positivity)]
  congr 1
  let q := (s.card : ℝ) / Fintype.card V
  have eq (v : V) : ‖centered s v‖^2 = (if v ∈ s then 1-2*q else 0) + q^2 := by
    rw [centered_norm hn]
    unfold q
    split <;> ring
  simp only [eq,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    card_univ,nsmul_eq_mul]
  dsimp [q]
  field_simp
  ring

private lemma incidence_bound {k d : ℕ} {E : Finset (Finset V)}
    (hE : IsUniformRegular E k d) (f : V → ℂ) :
    (∑ e ∈ E, ∑ v ∈ e, ‖f v‖) = d * ∑ v, ‖f v‖ := by
  calc
    _ = ∑ e ∈ E, ∑ v : V, (if v ∈ e then ‖f v‖ else 0) := by
      simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
    _ = _ := by
      rw [sum_comm,mul_sum]
      exact sum_congr rfl (fun v _ => by rw [← sum_filter,sum_const,hE.2 v,nsmul_eq_mul])

private lemma centered_mass (hn : 0 < Fintype.card V) (s : Finset V) :
    (∑ v, ‖centered s v‖) ≤ 2 * s.card := by
  let q := (s.card : ℝ) / Fintype.card V
  calc
    _ ≤ ∑ v : V, ((if v ∈ s then (1:ℝ) else 0) + q) := by
      apply sum_le_sum
      intro v _
      rw [centered_norm hn]
      unfold q
      split <;> linarith [show 0 ≤ (s.card : ℝ) / Fintype.card V by positivity]
    _ = _ := by
      simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
        card_univ,nsmul_eq_mul,q]
      field_simp
      ring

-- Save an outside factor q and a distinct vertex factor on every other edge.
-- Summing the second factor over all incidences costs only d times the L1 mass.
private lemma other_product (hn : 0 < Fintype.card V) (s e : Finset V)
    (hne : e ≠ s) (hsize : e.card = s.card) (hk : 3 ≤ s.card) :
    ‖∏ v ∈ e, centered s v‖ ≤
      ((s.card : ℝ) / Fintype.card V) * ∑ v ∈ e, ‖centered s v‖ := by
  have ns : ¬ e ⊆ s := fun h => hne (eq_of_subset_of_card_le h hsize.ge)
  obtain ⟨a,ha,hout⟩ := not_subset.mp ns
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (e.erase a).card by rw [card_erase_of_mem ha];omega)
  have bound (v : V) : ‖centered s v‖ ≤ 1 := by
    rw [centered_norm hn]
    split
    · exact sub_le_self _ (by positivity)
    · exact density_le hn s
  rw [norm_prod,← mul_prod_erase _ _ ha,centered_norm hn,if_neg hout]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_prod_erase _ _ hb]
  have hrem : (∏ v ∈ (e.erase a).erase b, ‖centered s v‖) ≤ 1 :=
    prod_le_one (by intros;positivity) (fun v _ => bound v)
  exact (mul_le_of_le_one_right (norm_nonneg _) hrem).trans
    (single_le_sum (f := fun v => ‖centered s v‖) (fun _ _ => norm_nonneg _) (mem_of_mem_erase hb))

private lemma main_product (hn : 0 < Fintype.card V) (s : Finset V) :
    1 - s.card * ((s.card : ℝ) / Fintype.card V) ≤ ‖∏ v ∈ s, centered s v‖ := by
  rw [norm_prod,prod_congr rfl (g := fun _ => 1 - (s.card : ℝ) / Fintype.card V)
    (fun v hv => by rw [centered_norm hn,if_pos hv]),prod_const]
  simpa [sub_eq_add_neg] using one_add_mul_le_pow
    (show -2 ≤ -((s.card : ℝ) / Fintype.card V) by linarith [density_le hn s]) s.card

theorem OMA.solution : OMA.R_mo_388758_R1.H2 := by
  intro V _ _ k d hk hd hsize E hE s hs
  have hcard := hE.1 s hs
  have hn : 0 < Fintype.card V := by omega
  have hn' : 0 < (Fintype.card V : ℝ) := by positivity
  have hfun : (fun v => (if v ∈ s then (1:ℂ) else 0) - (k : ℂ) / Fintype.card V) =
      centered s := by funext v; simp [centered,hcard]
  dsimp only
  rw [hfun]
  refine ⟨centered_sum hn s,?_,?_⟩
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [centered_variance hn,Real.sq_sqrt (by positivity),hcard]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (by positivity))) hn'.le
  let q := (s.card : ℝ) / Fintype.card V
  let F := fun e : Finset V => ∏ v ∈ e, centered s v
  have tailE : ‖∑ e ∈ E.erase s, F e‖ ≤ q * (d * (2 * s.card)) := by
    calc
      _ ≤ ∑ e ∈ E.erase s, ‖F e‖ := norm_sum_le _ _
      _ ≤ ∑ e ∈ E.erase s, q * ∑ v ∈ e, ‖centered s v‖ := by
        apply sum_le_sum
        intro e he
        exact other_product hn s e (mem_erase.mp he).1
          ((hE.1 e (mem_erase.mp he).2).trans hcard.symm) (by omega)
      _ ≤ ∑ e ∈ E, q * ∑ v ∈ e, ‖centered s v‖ :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros;dsimp [q];positivity)
      _ ≤ _ := by
        rw [← mul_sum,incidence_bound hE]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (centered_mass hn s)
          (by positivity)) (by dsimp [q]; positivity)
  change 1 / 2 < ‖∑ e ∈ E, F e‖
  rw [← add_sum_erase _ _ hs]
  have lower := norm_sub_norm_le (F s) (-(∑ e ∈ E.erase s, F e))
  rw [norm_neg, sub_neg_eq_add] at lower
  apply lt_of_lt_of_le _ lower
  have hm : 1 - s.card * q ≤ ‖F s‖ := main_product hn s
  have small : 6 * s.card * q * d < 1 := by
    have hh : 6 * (s.card : ℝ)^2 * d < Fintype.card V := by rw [hcard];exact_mod_cast hsize
    dsimp [q]
    field_simp
    nlinarith
  have big : (1:ℝ) ≤ d := by exact_mod_cast hd
  have qpos : 0 ≤ (s.card:ℝ)*q := by dsimp [q]; positivity
  linarith [mul_le_mul_of_nonneg_left big qpos]
