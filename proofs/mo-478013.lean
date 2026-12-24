import OMAStatements.S_mo_478013

open OMA.S_mo_478013 MeasureTheory
open scoped Matrix BigOperators

lemma oma_det_poly (a b c : E 3) :
    det3 a b c = a 0 * b 1 * c 2 + b 0 * c 1 * a 2 + c 0 * a 1 * b 2 -
      a 0 * c 1 * b 2 - b 0 * a 1 * c 2 - c 0 * b 1 * a 2 := by
  rw [det3, Matrix.det_fin_three]
  simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ring

@[local simp] lemma oma_gauss_zero_left (v b : E 3) : gaussFactor v 0 b = 0 := by
  simp [gaussFactor, oma_det_poly]

@[local simp] lemma oma_gauss_zero_right (v a : E 3) : gaussFactor v a 0 = 0 := by
  simp [gaussFactor, oma_det_poly]

lemma oma_pull {v : E 4 → E 3} {q : E 4} {D : E 4 →L[ℝ] E 3}
    (hv : HasFDerivAt v D q) (a b : E 4) :
    spherePullback v q a b = gaussFactor (v q) (D a) (D b) := by
  by_cases hz : v q = 0
  · simp [spherePullback, gaussFactor, hz, oma_det_poly]
  have hn : DifferentiableAt ℝ (fun p => ‖v p‖⁻¹) q :=
    (hv.differentiableAt.norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)
  have hd := hn.hasFDerivAt.fun_smul hv
  unfold spherePullback NormedSpace.normalize gaussFactor
  dsimp only
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    oma_det_poly, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, div_eq_mul_inv]
  ring

lemma oma_gauss_alt (v a b : E 3) : gaussFactor v a b = -gaussFactor v b a := by
  simp only [gaussFactor, oma_det_poly, div_eq_mul_inv]
  ring

lemma oma_gauss_neg (v a b : E 3) : gaussFactor (-v) (-a) (-b) = -gaussFactor v a b := by
  simp only [gaussFactor, oma_det_poly, PiLp.neg_apply, norm_neg, div_eq_mul_inv]
  ring

lemma oma_pull_pos {v : E 4 → E 3} {r : E 4 → ℝ} {q : E 4}
    (hr : ContinuousAt r q) (hp : 0 < r q) (a b : E 4) :
    spherePullback (fun p => r p • v p) q a b = spherePullback v q a b := by
  have he : (fun p => NormedSpace.normalize (r p • v p)) =ᶠ[nhds q]
      (fun p => NormedSpace.normalize (v p)) := by
    filter_upwards [hr.eventually (eventually_gt_nhds hp)] with p h using
      NormedSpace.normalize_smul_of_pos h (v p)
  unfold spherePullback
  dsimp only
  rw [he.eq_of_nhds, he.fderiv_eq]

lemma oma_pull_negVec {v : E 4 → E 3} {q : E 4}
    {D : E 4 →L[ℝ] E 3} (hv : HasFDerivAt v D q) (a b : E 4) :
    spherePullback (fun p => -v p) q a b = -spherePullback v q a b := by
  change spherePullback (-v) q a b = _
  rw [oma_pull hv.neg, oma_pull hv, neg_apply, neg_apply]
  exact oma_gauss_neg _ _ _

lemma oma_pull_neg {v : E 4 → E 3} {r : E 4 → ℝ} {q : E 4}
    {D : E 4 →L[ℝ] E 3} (hv : HasFDerivAt v D q)
    (hr : ContinuousAt r q) (hp : r q < 0) (a b : E 4) :
    spherePullback (fun p => r p • v p) q a b = -spherePullback v q a b := by
  have he : (fun p => NormedSpace.normalize (r p • v p)) =ᶠ[nhds q]
      (fun p => NormedSpace.normalize (-v p)) := by
    filter_upwards [hr.eventually (eventually_lt_nhds hp)] with p h
    rw [NormedSpace.normalize_smul_of_neg h, NormedSpace.normalize_neg]
  have hh : spherePullback (fun p => r p • v p) q a b =
      spherePullback (fun p => -v p) q a b := by
    unfold spherePullback
    dsimp only
    rw [he.eq_of_nhds, he.fderiv_eq]
  rw [hh, oma_pull_negVec hv]

noncomputable abbrev oma_e (i : Fin 4) : E 4 := EuclideanSpace.single i (1 : ℝ)
noncomputable abbrev oma_P (i : Fin 4) : E 4 →L[ℝ] ℝ := EuclideanSpace.proj i

lemma oma_wedge_neg_right {v w : E 4 → E 3} {q : E 4} {D : E 4 →L[ℝ] E 3}
    (hw : HasFDerivAt w D q) : wedgeDensity v (fun p => -w p) q = -wedgeDensity v w q := by
  simp only [wedgeDensity, oma_pull_negVec hw, mul_neg, Finset.sum_neg_distrib, neg_div]

lemma oma_slice {v w z : E 4 → E 3} {r : E 4 → ℝ} {q : E 4} {c : ℝ}
    {D : E 4 →L[ℝ] E 3} (hv : HasFDerivAt v D q) (hn : v q ≠ 0)
    (hr : ContinuousAt r q) (hr0 : r q ≠ 0) (hc0 : c ≠ 0)
    (hz : fderiv ℝ z q (oma_e 3) = c • v q) :
    sliceDensity z (fun p => r p • v p) w q =
      if 0 < c then wedgeDensity v w q else -wedgeDensity v w q := by
  have hi : 0 < inner ℝ (v q) (v q) := real_inner_self_pos.mpr hn
  unfold sliceDensity
  dsimp only
  change (if 0 < inner ℝ (r q • v q) (fderiv ℝ z q (oma_e 3)) then _ else _) = _
  simp only [hz, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    mul_pos_iff_of_pos_right hi, mul_comm c (r q)]
  rcases lt_or_gt_of_ne hr0 with h | h
  · have hw : wedgeDensity (fun p => r p • v p) w q = -wedgeDensity v w q := by
      simp only [wedgeDensity, oma_pull_neg hv hr h, mul_neg, neg_mul,
        Finset.sum_neg_distrib, neg_div]
    rw [hw]
    rcases lt_or_gt_of_ne hc0 with hc | hc
    · rw [if_pos (mul_pos_of_neg_of_neg h hc), if_neg hc.not_gt]
    · rw [if_neg (mul_neg_of_neg_of_pos h hc).not_gt, if_pos hc, neg_neg]
  · have hw : wedgeDensity (fun p => r p • v p) w q = wedgeDensity v w q := by
      simp only [wedgeDensity, oma_pull_pos hr h]
    simp only [hw, mul_pos_iff_of_pos_left h]

lemma oma_sum_perm {n : ℕ} (f : Equiv.Perm (Fin (n+1)) → ℝ) :
    (∑ σ, f σ) = ∑ i : Fin (n+1), ∑ τ : Equiv.Perm (Fin n),
      f (Equiv.Perm.decomposeFin.symm (i,τ)) := by
  rw [Finset.univ_perm_fin_succ, Finset.sum_map]
  exact Fintype.sum_prod_type (fun x => f (Equiv.Perm.decomposeFin.symm x))

lemma oma_perm_base (f : Equiv.Perm (Fin 1) → ℝ) : (∑ σ, f σ) = f 1 := by
  have he (σ : Equiv.Perm (Fin 1)) : σ = 1 := Subsingleton.elim _ _
  simp [he]

lemma oma_perm_two_apply {n : ℕ} (i : Fin (n+3)) (e : Equiv.Perm (Fin (n+2))) :
    (Equiv.Perm.decomposeFin.symm (i,e)) 2 = Equiv.swap 0 i ((e 1).succ) :=
  Equiv.Perm.decomposeFin_symm_apply_succ e i 1

lemma oma_perm_three_apply {n : ℕ} (i : Fin (n+4)) (e : Equiv.Perm (Fin (n+3))) :
    (Equiv.Perm.decomposeFin.symm (i,e)) 3 = Equiv.swap 0 i ((e 2).succ) :=
  Equiv.Perm.decomposeFin_symm_apply_succ e i 2

lemma oma_wedge_alg (A B : Fin 4 → Fin 4 → ℝ)
    (ha : ∀ i j, A j i = - A i j) (hb : ∀ i j, B j i = - B i j) :
    (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      A (σ 0) (σ 1) * B (σ 2) (σ 3)) / 4 =
      A 0 1 * B 2 3 - A 0 2 * B 1 3 + A 0 3 * B 1 2 +
      A 1 2 * B 0 3 - A 1 3 * B 0 2 + A 2 3 * B 0 1 := by
  simp only [oma_sum_perm (n := 3), oma_sum_perm (n := 2), oma_sum_perm (n := 1), oma_perm_base]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Equiv.Perm.decomposeFin.symm_sign, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_one, oma_perm_two_apply, oma_perm_three_apply]
  norm_num [Equiv.swap_apply_def, Fin.succ]
  simp only [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, show (⟨3, by omega⟩ : Fin 4) = 3 from rfl,
    ha 0 1, ha 0 2, ha 0 3, ha 1 2, ha 1 3, ha 2 3,
    hb 0 1, hb 0 2, hb 0 3, hb 1 2, hb 1 3, hb 2 3]
  ring

set_option maxHeartbeats 1000000 in
lemma oma_wedge {v w : E 4 → E 3} {q : E 4} {D F : E 4 →L[ℝ] E 3}
    (hv : HasFDerivAt v D q) (hw : HasFDerivAt w F q) :
    let A (i j : Fin 4) := gaussFactor (v q) (D (oma_e i)) (D (oma_e j))
    let B (i j : Fin 4) := gaussFactor (w q) (F (oma_e i)) (F (oma_e j))
    wedgeDensity v w q = A 0 1 * B 2 3 - A 0 2 * B 1 3 + A 0 3 * B 1 2 +
      A 1 2 * B 0 3 - A 1 3 * B 0 2 + A 2 3 * B 0 1 := by
  simp only [wedgeDensity, oma_pull hv, oma_pull hw]
  exact oma_wedge_alg
    (fun i j => gaussFactor (v q) (D (oma_e i)) (D (oma_e j)))
    (fun i j => gaussFactor (w q) (F (oma_e i)) (F (oma_e j)))
    (fun _ _ => oma_gauss_alt _ _ _) (fun _ _ => oma_gauss_alt _ _ _)

lemma oma_coord_single (i j : Fin 4) : oma_P j (oma_e i) = if i = j then 1 else 0 := by
  simp [oma_e, oma_P, EuclideanSpace.single, eq_comm]

lemma oma_fd_coord (q : E 4) (i : Fin 4) :
    HasFDerivAt (fun p : E 4 => p i) (oma_P i) q :=
  (oma_P i).hasFDerivAt

noncomputable abbrev oma_D (γ : ℝ → E 3) (q : E 4) (i : Fin 4) :=
  (oma_P i).smulRight (deriv γ (q i))

lemma oma_fd_knot (γ : ℝ → E 3) (hγ : Differentiable ℝ γ) (q : E 4) (i : Fin 4) :
    HasFDerivAt (fun p : E 4 => γ (p i)) (oma_D γ q i) q := by
  have h := (hγ (q i)).hasDerivAt.hasFDerivAt.comp q (oma_fd_coord q i)
  have he : ContinuousLinearMap.toSpanSingleton ℝ (deriv γ (q i)) ∘SL oma_P i = oma_D γ q i := by
    apply ContinuousLinearMap.ext
    intro p
    simp [oma_D, ContinuousLinearMap.toSpanSingleton]
  rw [he] at h
  exact h

abbrev oma_v (γ : ℝ → E 3) (i j : Fin 4) (p : E 4) : E 3 := γ (p i) - γ (p j)
noncomputable abbrev oma_L (γ : ℝ → E 3) (q : E 4) (i j : Fin 4) :=
  oma_D γ q i - oma_D γ q j

lemma oma_fd_v {γ : ℝ → E 3} (hγ : Differentiable ℝ γ) (q : E 4) (i j : Fin 4) :
    HasFDerivAt (oma_v γ i j) (oma_L γ q i j) q :=
  (oma_fd_knot γ hγ q i).sub (oma_fd_knot γ hγ q j)

lemma oma_L_eval (γ : ℝ → E 3) (q : E 4) (i j k : Fin 4) :
    oma_L γ q i j (oma_e k) =
      (if k = i then deriv γ (q i) else 0) - (if k = j then deriv γ (q j) else 0) := by
  simp only [oma_L, oma_D, sub_apply, ContinuousLinearMap.smulRight_apply, oma_coord_single]
  split <;> split <;> simp

abbrev oma_w (γ : ℝ → E 3) (a b i j : Fin 4) (p : E 4) : E 3 :=
  oma_v γ a b p + p 3 • oma_v γ i j p
noncomputable abbrev oma_M (γ : ℝ → E 3) (q : E 4) (a b i j : Fin 4) :=
  oma_L γ q a b + (q 3 • oma_L γ q i j + (oma_P 3).smulRight (oma_v γ i j q))

lemma oma_fd_w {γ : ℝ → E 3} (hγ : Differentiable ℝ γ) (q : E 4) (a b i j : Fin 4) :
    HasFDerivAt (oma_w γ a b i j) (oma_M γ q a b i j) q :=
  (oma_fd_v hγ q a b).add ((oma_fd_coord q 3).fun_smul (oma_fd_v hγ q i j))

lemma oma_M_eval (γ : ℝ → E 3) (q : E 4) (a b i j k : Fin 4) :
    oma_M γ q a b i j (oma_e k) = oma_L γ q a b (oma_e k) +
      (q 3 • oma_L γ q i j (oma_e k) + (if k = 3 then 1 else 0 : ℝ) • oma_v γ i j q) := by
  simp only [oma_M, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, oma_coord_single]

lemma oma_neq {γ : ℝ → E 3}
    (hinj : ∀ s u : ℝ, γ s = γ u ↔ ∃ k : ℤ, s - u = (k : ℝ))
    {s u : ℝ} (hs : 0 < s) (hsu : s < u) (hu : u < 1) : γ s ≠ γ u := by
  intro he
  obtain ⟨k, hk⟩ := (hinj s u).mp he
  have hneg : (k : ℝ) < 0 := by linarith
  have hlo : (-1 : ℝ) < k := by linarith
  have hneg' : k < 0 := by exact_mod_cast hneg
  have hlo' : -1 < k := by exact_mod_cast hlo
  omega

lemma oma_config {f₄ f₁ f₂ f₃ k₄ k₁ k₂ k₃ : E 4 → ℝ}
    (h₄ : Set.EqOn f₄ k₄ quadruples)
    (h₁ : Set.EqOn f₁ k₁ (triplesWith (Set.Ioo 0 1)))
    (h₂ : Set.EqOn f₂ k₂ (triplesWith (Set.Ioo 0 1)))
    (h₃ : Set.EqOn f₃ k₃ (triplesWith (Set.Iio 0 ∪ Set.Ioi 1))) :
    Set.EqOn f₄ k₄ quadruples ∧ Set.EqOn f₁ k₁ (triplesWith (Set.Ioo 0 1)) ∧
      Set.EqOn f₂ k₂ (triplesWith (Set.Ioo 0 1)) ∧
      Set.EqOn f₃ k₃ (triplesWith (Set.Iio 0 ∪ Set.Ioi 1)) ∧
      configurationIntegral f₄ f₁ f₂ f₃ = configurationIntegral k₄ k₁ k₂ k₃ := by
  refine ⟨h₄, h₁, h₂, h₃, ?_⟩
  have qm : MeasurableSet quadruples := by
    unfold quadruples
    measurability
  have tm (J : Set ℝ) (hJ : MeasurableSet J) : MeasurableSet (triplesWith J) := by
    unfold triplesWith
    measurability
  unfold configurationIntegral
  rw [setIntegral_congr_fun qm h₄, setIntegral_congr_fun (tm _ measurableSet_Ioo) h₁,
    setIntegral_congr_fun (tm _ measurableSet_Ioo) h₂,
    setIntegral_congr_fun (tm _ (measurableSet_Iio.union measurableSet_Ioi)) h₃]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_478013.main := by
  intro γ hγ hreg hinj x d v₄ w₄ v₁ w₁ v₂ w₂ v₃ w₃ z₁ z₂ z₃ f₄ f₁ f₂ f₃ k₄ k₁ k₂ k₃
  have hg : Differentiable ℝ γ := hγ.differentiable (by simp)
  apply oma_config
  · intro q hq
    change wedgeDensity (oma_v γ 0 2) (oma_v γ 3 1) q = k₄ q
    rw [oma_wedge (oma_fd_v hg q 0 2) (oma_fd_v hg q 3 1)]
    norm_num [oma_L_eval, oma_v, k₄, v₄, w₄, d, x, Fin.ext_iff]
  · intro q hq
    obtain ⟨h0, h01, h12, h2, ht0, ht1⟩ := hq
    have hne : oma_v γ 0 1 q ≠ 0 := sub_ne_zero.mpr (oma_neq hinj h0 h01 (h12.trans h2))
    have hpos : 0 < 1 - q 3 := sub_pos.mpr ht1
    have hc : (fun p => x p 0 - z₁ p) = (fun p : E 4 => (1 - p 3) • oma_v γ 0 1 p) := by
      funext p
      dsimp only [z₁, x, v₁, oma_v]
      rw [sub_smul, one_smul]
      abel
    have hw : (fun p => x p 2 - z₁ p) = (fun p => -oma_w γ 1 2 0 1 p) := by
      funext p
      dsimp only [z₁, x, v₁, oma_w, oma_v]
      abel
    have hz : fderiv ℝ z₁ q (oma_e 3) = (1 : ℝ) • oma_v γ 0 1 q := by
      have hd := (oma_fd_knot γ hg q 1).add ((oma_fd_coord q 3).fun_smul (oma_fd_v hg q 0 1))
      rw [show fderiv ℝ z₁ q = _ from hd.fderiv]
      simp only [add_apply, smul_apply, oma_D, ContinuousLinearMap.smulRight_apply,
        oma_L_eval, oma_coord_single]
      norm_num [Fin.ext_iff]
    change sliceDensity z₁ (fun p => x p 0 - z₁ p) (fun p => x p 2 - z₁ p) q = k₁ q
    rw [hc, hw, oma_slice (r := fun p : E 4 => 1 - p 3) (oma_fd_v hg q 0 1) hne
      (continuousAt_const.sub (oma_fd_coord q 3).continuousAt)
      hpos.ne' one_ne_zero hz, if_pos zero_lt_one, oma_wedge_neg_right (oma_fd_w hg q 1 2 0 1),
      oma_wedge (oma_fd_v hg q 0 1) (oma_fd_w hg q 1 2 0 1)]
    norm_num [oma_L_eval, oma_M_eval, oma_v, oma_w, k₁, v₁, w₁, d, x, Fin.ext_iff]
  · intro q hq
    obtain ⟨h0, h01, h12, h2, ht0, ht1⟩ := hq
    have hne : oma_v γ 1 2 q ≠ 0 := sub_ne_zero.mpr (oma_neq hinj (h0.trans h01) h12 h2)
    have hneg : -q 3 < 0 := neg_neg_of_pos ht0
    have hc : (fun p => z₂ p - x p 1) = (fun p : E 4 => (-p 3) • oma_v γ 1 2 p) := by
      funext p
      dsimp only [z₂, x, v₂, oma_v]
      rw [neg_smul]
      abel
    have hw : (fun p => x p 0 - z₂ p) = oma_w γ 0 1 1 2 := by
      funext p
      dsimp only [z₂, x, v₂, oma_w, oma_v]
      abel
    have hz : fderiv ℝ z₂ q (oma_e 3) = (-1 : ℝ) • oma_v γ 1 2 q := by
      have hd := (oma_fd_knot γ hg q 1).sub ((oma_fd_coord q 3).fun_smul (oma_fd_v hg q 1 2))
      rw [show fderiv ℝ z₂ q = _ from hd.fderiv]
      simp only [sub_apply, add_apply, smul_apply, oma_D, ContinuousLinearMap.smulRight_apply,
        oma_coord_single]
      norm_num [Fin.ext_iff]
    change sliceDensity z₂ (fun p => z₂ p - x p 1) (fun p => x p 0 - z₂ p) q = k₂ q
    rw [hc, hw, oma_slice (r := fun p : E 4 => -p 3) (oma_fd_v hg q 1 2) hne
      (oma_fd_coord q 3).continuousAt.neg hneg.ne (neg_ne_zero.mpr one_ne_zero) hz,
      oma_wedge (oma_fd_v hg q 1 2) (oma_fd_w hg q 0 1 1 2)]
    norm_num [oma_L_eval, oma_M_eval, oma_v, oma_w, k₂, v₂, w₂, d, x, Fin.ext_iff]
  · intro q hq
    obtain ⟨h0, h01, h12, h2, ht⟩ := hq
    have hne : oma_v γ 2 0 q ≠ 0 := sub_ne_zero.mpr (oma_neq hinj h0 (h01.trans h12) h2).symm
    have ht0 : -q 3 ≠ 0 := by
      rcases ht with ht | ht
      · exact (neg_pos.mpr ht).ne'
      · exact (neg_neg_of_pos (zero_lt_one.trans ht)).ne
    have hc : (fun p => x p 0 - z₃ p) = (fun p : E 4 => (-p 3) • oma_v γ 2 0 p) := by
      funext p
      dsimp only [z₃, x, v₃, oma_v]
      rw [neg_smul]
      abel
    have hw : (fun p => z₃ p - x p 1) = oma_w γ 0 1 2 0 := by
      funext p
      dsimp only [z₃, x, v₃, oma_w, oma_v]
      abel
    have hz : fderiv ℝ z₃ q (oma_e 3) = (1 : ℝ) • oma_v γ 2 0 q := by
      have hd := (oma_fd_knot γ hg q 0).add ((oma_fd_coord q 3).fun_smul (oma_fd_v hg q 2 0))
      rw [show fderiv ℝ z₃ q = _ from hd.fderiv]
      simp only [add_apply, smul_apply, oma_D, ContinuousLinearMap.smulRight_apply,
        oma_L_eval, oma_coord_single]
      norm_num [Fin.ext_iff]
    change sliceDensity z₃ (fun p => x p 0 - z₃ p) (fun p => z₃ p - x p 1) q = k₃ q
    rw [hc, hw, oma_slice (r := fun p : E 4 => -p 3) (oma_fd_v hg q 2 0) hne
      (oma_fd_coord q 3).continuousAt.neg ht0 one_ne_zero hz, if_pos zero_lt_one,
      oma_wedge (oma_fd_v hg q 2 0) (oma_fd_w hg q 0 1 2 0)]
    norm_num [oma_L_eval, oma_M_eval, oma_v, oma_w, k₃, v₃, w₃, d, x, Fin.ext_iff]