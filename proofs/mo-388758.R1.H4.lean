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

-- Change the order of summation through the incidence relation.
omit [Fintype V] in
private lemma regroup (E : Finset (Finset V)) (s : Finset V)
    (w : Finset V → V → ℂ) :
    (∑ v ∈ s, ∑ e ∈ E.filter (fun e => v ∈ e), w e v) =
      ∑ e ∈ E, ∑ v ∈ e ∩ s, w e v := by
  simp_rw [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun e _ => by rw [← sum_filter,filter_mem_eq_inter,inter_comm])

private lemma neighbor_mass {k d : ℕ} {E : Finset (Finset V)}
    (h : IsUniformRegular E k d) (g : V → ℂ) (hz : ∑ v, g v = 0) :
    ∑ v, adjOp E g v = 0 := by
  have hs : (∑ e ∈ E, ∑ v ∈ e, g v) = 0 := by
    have he := regroup E univ (fun _ v => g v)
    simp only [inter_univ,sum_const,h.2,nsmul_eq_mul,← mul_sum,hz,mul_zero] at he
    exact he.symm
  unfold adjOp
  rw [regroup E univ (fun e v => ∑ u ∈ e.erase v, g u)]
  simp only [inter_univ]
  calc
    _ = ∑ e ∈ E, ((k:ℂ)-1) * ∑ v ∈ e, g v := by
      refine sum_congr rfl ?_
      intro e he
      have eq (v : V) (hv : v ∈ e) : (∑ u ∈ e.erase v, g u) = (∑ u ∈ e, g u) - g v :=
        eq_sub_iff_add_eq.mpr (sum_erase_add _ _ hv)
      rw [sum_congr rfl eq,sum_sub_distrib,sum_const,h.1 e he,nsmul_eq_mul,sub_mul,one_mul]
    _ = 0 := by rw [← mul_sum,hs,mul_zero]

private lemma partial_count {k d : ℕ} {E : Finset (Finset V)}
    (h : IsUniformRegular E k d) (S T : Finset V) :
    (∑ v ∈ S, adjOp E (centered T) v) =
      ((∑ e ∈ E, ∑ u ∈ e ∩ S, ((e.erase u) ∩ T).card : ℕ) : ℂ) -
        S.card * (d * (((k-1 : ℕ) : ℂ) * ((T.card : ℝ) / Fintype.card V : ℝ))) := by
  let q := ((T.card : ℝ) / Fintype.card V : ℝ)
  let cnt (e : Finset V) (u : V) : ℂ := ((e.erase u) ∩ T).card
  have eq (v : V) : adjOp E (centered T) v =
      (∑ e ∈ E.filter (fun e => v ∈ e), cnt e v) - d * (((k-1 : ℕ) : ℂ) * q) := by
    unfold adjOp
    have he (e : Finset V) (he : e ∈ E.filter (fun e => v ∈ e)) :
        (∑ a ∈ e.erase v, centered T a) = cnt e v - ((k-1 : ℕ) : ℂ) * q := by
      obtain ⟨he,hv⟩ := mem_filter.mp he
      simp only [centered,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,
        mul_one,card_erase_of_mem hv,h.1 e he,cnt,q]
    rw [sum_congr rfl he,sum_sub_distrib,sum_const,h.2 v,nsmul_eq_mul]
  simp only [eq,sum_sub_distrib,sum_const,nsmul_eq_mul,regroup E S cnt,cnt,q,Nat.cast_sum]

theorem OMA.solution : OMA.R_mo_388758_R1.H4 := by
  intro V _ _ hn k d E h S T
  have hz := centered_sum hn T
  refine ⟨hz,?_,?_⟩
  · change (Fintype.card V : ℝ) * probL2Norm (centered S) * probL2Norm (centered T) =
      Real.sqrt _
    have hn' : (0:ℝ) < Fintype.card V := by positivity
    have hs := density_le hn S
    have ht := density_le hn T
    have hnonneg : 0 ≤ (S.card:ℝ) * T.card *
        (1 - (S.card:ℝ) / Fintype.card V) * (1 - (T.card:ℝ) / Fintype.card V) :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hs)) (sub_nonneg.mpr ht)
    apply (sq_eq_sq₀ (by unfold probL2Norm; positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hnonneg,mul_pow,mul_pow,centered_variance hn,centered_variance hn]
    field_simp
  · change (∑ v, centered S v * adjOp E (centered T) v) = _
    have he := neighbor_mass h (centered T) hz
    simp only [show ∀ v, centered S v = (if v ∈ S then (1:ℂ) else 0) -
        ((S.card : ℝ) / Fintype.card V : ℝ) from fun _ => rfl, sub_mul, sum_sub_distrib,
        ← mul_sum, he, mul_zero, sub_zero, ite_mul, one_mul,zero_mul, ← sum_filter,
        filter_mem_eq_inter,univ_inter,partial_count h S T]
    push_cast
    ring
