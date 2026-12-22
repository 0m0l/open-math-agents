import OMAStatements.S_mo_300559

open OMA.S_mo_300559
open Real

theorem OMA.solution : type_of% @OMA.S_mo_300559.main := by
  classical
  intro n hn A hA α ha hb
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let B : (Fin n → ℝ) → Fin n → ℝ := fun x i =>
    ∑ j, A i j * exp (α * x j)
  have hB (x : Fin n → ℝ) (i : Fin n) : 0 < B x i := by
    apply Finset.sum_pos
    · intro j _
      exact mul_pos (hA i j) (exp_pos _)
    · exact Finset.univ_nonempty
  let F : (Fin n → ℝ) → Fin n → ℝ := fun x i => log (B x i)
  have hmono (x y : Fin n → ℝ) (h : ∀ j, x j ≤ y j) (i : Fin n) :
      F x i ≤ F y i := by
    apply (log_le_log_iff (hB x i) (hB y i)).2
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h j) ha.le)) (hA i j).le
  have hshift (x : Fin n → ℝ) (c : ℝ) (i : Fin n) :
      F (fun j => x j + c) i = F x i + α * c := by
    change log (B (fun j => x j + c) i) = log (B x i) + α * c
    have he : B (fun j => x j + c) i = B x i * exp (α * c) := by
      simp only [B, mul_add, exp_add, Finset.sum_mul, mul_assoc]
    rw [he, log_mul (hB x i).ne' (exp_pos _).ne', log_exp]
  let K : NNReal := ⟨α, ha.le⟩
  have hc : ContractingWith K F := by
    refine ⟨hb, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (F x) (F y) ≤ α * dist x y
    apply (dist_pi_le_iff (mul_nonneg ha.le dist_nonneg)).2
    intro i
    rw [Real.dist_eq, abs_le]
    have hxy (j : Fin n) : |x j - y j| ≤ dist x y := by
      simpa only [Real.dist_eq] using dist_le_pi_dist x y j
    have h1 : F x i ≤ F y i + α * dist x y := by
      rw [← hshift]
      apply hmono
      intro j
      have h := (abs_le.mp (hxy j)).2
      linarith
    have h2 : F y i ≤ F x i + α * dist x y := by
      rw [← hshift]
      apply hmono
      intro j
      have h := (abs_le.mp (hxy j)).1
      linarith
    constructor <;> linarith
  let x := hc.fixedPoint F
  have hx (i : Fin n) : F x i = x i := congrFun hc.fixedPoint_isFixedPt.eq i
  let S : ℝ := ∑ i, exp (x i)
  have hS : 0 < S := Finset.sum_pos (fun i _ => exp_pos (x i)) Finset.univ_nonempty
  let v : Fin n → ℝ := fun i => exp (x i - log S)
  let l : ℝ := exp ((1 - α) * log S)
  have hv (i : Fin n) : 0 < v i := exp_pos _
  have hvs : ∑ i, v i = 1 := by
    simp only [v, exp_sub, exp_log hS, ← Finset.sum_div]
    exact div_self hS.ne'
  have hvl (i : Fin n) : l * v i = ∑ j, A i j * (v j) ^ α := by
    have he : F (fun j => x j + -log S) i = x i + α * -log S := by rw [hshift, hx]
    have he' := congrArg exp he
    change exp (log (B (fun j => x j + -log S) i)) = _ at he'
    rw [exp_log (hB _ _)] at he'
    calc
      l * v i = exp (x i + α * -log S) := by
        simp only [l, v, ← exp_add]
        congr 1
        ring
      _ = B (fun j => x j + -log S) i := he'.symm
      _ = ∑ j, A i j * (v j) ^ α := by
        simp only [B, v, rpow_def_of_pos (exp_pos _), log_exp]
        apply Finset.sum_congr rfl
        intro j _
        congr 2
        ring
  refine ⟨(l,v), ⟨fun i => (hv i).le, hvs, hvl⟩, ?_⟩
  rintro ⟨m,w⟩ ⟨hw, hws, he⟩
  change ∀ i, 0 ≤ w i at hw
  change ∑ i, w i = 1 at hws
  change ∀ i, m * w i = ∑ j, A i j * (w j) ^ α at he
  have hex : ∃ j, 0 < w j := by
    by_contra! h
    have hz : ∑ j, w j = 0 := Finset.sum_eq_zero (fun j _ => le_antisymm (h j) (hw j))
    linarith
  obtain ⟨j, hj⟩ := hex
  have hp (i : Fin n) : 0 < m * w i := by
    rw [he]
    apply Finset.sum_pos'
    · intro k _
      exact mul_nonneg (hA i k).le (rpow_nonneg (hw k) α)
    · exact ⟨j, Finset.mem_univ _, mul_pos (hA i j) (rpow_pos_of_pos hj α)⟩
  have hm : 0 < m := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hj.le)) (hp j)
  have hwp (i : Fin n) : 0 < w i := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hm.le h)) (hp i)
  let y : Fin n → ℝ := fun i => log (w i)
  let c : ℝ := log m / (1 - α)
  have hc' : (1 - α) * c = log m := by
    dsimp [c]
    field_simp [show 1 - α ≠ 0 from ne_of_gt (sub_pos.mpr hb)]
  have hy (i : Fin n) : F y i = log m + y i := by
    change log (B y i) = _
    have hby : B y i = m * w i := by
      rw [he]
      apply Finset.sum_congr rfl
      intro j _
      rw [rpow_def_of_pos (hwp j)]
      dsimp [y]
      rw [mul_comm α]
    rw [hby, log_mul hm.ne' (hwp i).ne']
  have hz : Function.IsFixedPt F (fun i => y i + c) := by
    funext i
    rw [hshift, hy]
    nlinarith [hc']
  have hzx : (fun i => y i + c) = x := hc.fixedPoint_unique hz
  have hxi (i : Fin n) : x i = log (w i) + c := (congrFun hzx i).symm
  have hSc : S = exp c := by
    simp only [S, hxi, exp_add, exp_log (hwp _), ← Finset.sum_mul, hws, one_mul]
  have hlogS : log S = c := by rw [hSc, log_exp]
  apply Prod.ext
  · change m = l
    change m = exp ((1 - α) * log S)
    rw [hlogS, hc', exp_log hm]
  · funext i
    change w i = v i
    change w i = exp (x i - log S)
    rw [hxi, hlogS, add_sub_cancel_right, exp_log (hwp i)]
