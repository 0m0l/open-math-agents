import OMAStatements.S_mo_486996

open OMA.S_mo_486996
open scoped Matrix.Norms.Elementwise ContDiff Topology
open Matrix Filter Set

namespace OMA.P_mo_486996

abbrev M := Matrix (Fin 2) (Fin 2) ℝ

lemma disc_eq (X : M) : disc X = X.trace ^ 2 - 4 * X.det := by
  simp [disc, Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

lemma conj_mul (g : GL (Fin 2) ℝ) (X : M) :
    (g.val * X * (g⁻¹).val) * g.val = g.val * X := by
  rw [Matrix.mul_assoc, Units.inv_mul, mul_one]

def invs (X : M) : ℝ × ℝ := (X.trace, X.det)

lemma invs_conj (g : GL (Fin 2) ℝ) (X : M) :
    invs (g.val * X * (g⁻¹).val) = invs X := by
  have hd : g.val.det * (g⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  apply Prod.ext
  · change (g.val * X * (g⁻¹).val).trace = X.trace
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, one_mul]
  · change (g.val * X * (g⁻¹).val).det = X.det
    simp only [Matrix.det_mul]
    rw [mul_comm g.val.det X.det, mul_assoc, hd, mul_one]

lemma lower_ne (X : M) (h : disc X < 0) : X 1 0 ≠ 0 := by
  intro hz
  simp [disc, hz] at h
  nlinarith

lemma flip (X : M) (h : disc X < 0) (g : GL (Fin 2) ℝ) :
    (if 0 < (g.val * X * (g⁻¹).val) 1 0 then (1 : ℂ) else -1) =
      eta g * (if 0 < X 1 0 then 1 else -1) := by
  let Y := g.val * X * (g⁻¹).val
  have he := conj_mul g X
  change Y * g.val = g.val * X at he
  have he0 := congrArg (fun A : M => A 1 0) he
  have he1 := congrArg (fun A : M => A 1 1) he
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at he0 he1
  have hid : g.val.det * Y 1 0 =
      X 1 0 * (g.val 1 1)^2 + (X 0 0 - X 1 1)*g.val 1 0*g.val 1 1 -
      X 0 1*(g.val 1 0)^2 := by
    rw [Matrix.det_fin_two]
    linear_combination g.val 1 1 * he0 - g.val 1 0 * he1
  have hs : 4 * X 1 0 * (g.val.det * Y 1 0) =
      (2*X 1 0*g.val 1 1 + (X 0 0 - X 1 1)*g.val 1 0)^2 -
      disc X * (g.val 1 0)^2 := by
    rw [hid, disc]
    ring
  have hc := lower_ne X h
  have hd := g.det_ne_zero
  have hpos : 0 < 4 * X 1 0 * (g.val.det * Y 1 0) := by
    rw [hs]
    by_cases hr : g.val 1 0 = 0
    · have ht : g.val 1 1 ≠ 0 := by
        intro ht
        apply hd
        simp [Matrix.det_fin_two, hr, ht]
      simp [hr, hc, ht, sq_pos_of_ne_zero]
    · exact sub_pos.mpr (lt_of_lt_of_le (mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero hr)) (sq_nonneg _))
  have hp : 0 < X 1 0 * (g.val.det * Y 1 0) := by nlinarith only [hpos]
  change (if 0 < Y 1 0 then (1 : ℂ) else -1) = _
  unfold eta
  rcases mul_pos_iff.mp hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rcases mul_pos_iff.mp hb with ⟨hd', hy⟩ | ⟨hd', hy⟩ <;>
      simp [ha, hd', hy, not_lt.mpr (le_of_lt hd'), not_lt.mpr (le_of_lt hy)]
  · rcases mul_neg_iff.mp hb with ⟨hd', hy⟩ | ⟨hd', hy⟩ <;>
      simp [not_lt.mpr (le_of_lt ha), hd', hy, not_lt.mpr (le_of_lt hd'), not_lt.mpr (le_of_lt hy)]

def compMat (p : ℝ × ℝ) : M := !![0, -p.2; 1, p.1]

lemma comp_conj (X : M) (h : disc X < 0) :
    ∃ g : GL (Fin 2) ℝ, g.val * compMat (invs X) * (g⁻¹).val = X := by
  let P : M := !![1, X 0 0; 0, X 1 0]
  have hd : P.det ≠ 0 := by
    simpa [P, Matrix.det_fin_two] using lower_ne X h
  let g : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero P hd
  have hg : g.val = P := rfl
  have hm : P * compMat (invs X) = X * P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, compMat, invs, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring
  refine ⟨g, ?_⟩
  rw [hg, hm, ← hg, Matrix.mul_assoc, Units.mul_inv, mul_one]

lemma smooth_invs : ContDiff ℝ ∞ invs := by
  unfold invs
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two]
  apply ContDiff.prodMk <;> fun_prop

lemma continuous_comp : Continuous compMat := by
  unfold compMat
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma obstruction (X : M) (h : 0 < disc X ∨ ∃ r : ℝ, X = r • (1 : M)) :
    ∃ g : GL (Fin 2) ℝ, g.val.det < 0 ∧ g.val * X * (g⁻¹).val = X := by
  have aux : ∀ P : M, P.det < 0 → P * X = X * P →
      ∃ g : GL (Fin 2) ℝ, g.val.det < 0 ∧ g.val * X * (g⁻¹).val = X := by
    intro P hd hc
    let g : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero P hd.ne
    have hg : g.val = P := rfl
    refine ⟨g, hd, ?_⟩
    rw [hg, hc, ← hg, Matrix.mul_assoc, Units.mul_inv, mul_one]
  rcases h with h | ⟨r, hr⟩
  · let t := X.trace / 2
    apply aux (X - t • (1 : M))
    · simp [Matrix.det_fin_two, Matrix.trace_fin_two, t, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, disc] at *
      nlinarith [h]
    · simp [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul]
  · apply aux !![1, 0; 0, -1]
    · norm_num [Matrix.det_fin_two]
    · rw [hr]
      simp [Matrix.mul_smul, Matrix.smul_mul]

end OMA.P_mo_486996

open OMA.P_mo_486996

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_486996.main := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro g h
    unfold eta
    rw [Units.val_mul, Matrix.det_mul]
    rcases lt_or_gt_of_ne g.det_ne_zero with hg | hg <;>
      rcases lt_or_gt_of_ne h.det_ne_zero with hh | hh
    · simp [mul_pos_of_neg_of_neg hg hh, not_lt.mpr hg.le, not_lt.mpr hh.le]
    · simp [not_lt.mpr (mul_neg_of_neg_of_pos hg hh).le, not_lt.mpr hg.le, hh]
    · simp [not_lt.mpr (mul_neg_of_pos_of_neg hg hh).le, hg, not_lt.mpr hh.le]
    · simp [mul_pos hg hh, hg, hh]
  · intro g
    unfold eta
    split_ifs <;> simp
  · intro X hx ⟨f, hf, hn⟩
    have h1 : f X = 1 := mem_of_mem_nhds (s := {Y | f Y = 1}) hn
    obtain ⟨g, hd, hg⟩ := obstruction X hx
    have he := hf g X
    rw [hg, h1] at he
    norm_num [eta, not_lt.mpr hd.le] at he
  · intro X hx Ω ho hX hi
    let V : Set (ℝ × ℝ) := compMat ⁻¹' Ω ∩ {p | p.1^2 - 4*p.2 < 0}
    have hV : IsOpen V := (ho.preimage continuous_comp).inter (isOpen_lt (by fun_prop) continuous_const)
    obtain ⟨gx, hgx⟩ := comp_conj X hx
    have hcx : compMat (invs X) ∈ Ω := by
      have h := hi gx⁻¹ X hX
      rw [← hgx] at h
      simpa [← Matrix.mul_assoc, Matrix.mul_assoc] using h
    have hp : invs X ∈ V := ⟨hcx, by simpa only [invs, mem_setOf_eq, ← disc_eq] using hx⟩
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hp)
    let B : ContDiffBump (invs X) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
    let s : M → ℂ := fun Y => if 0 < Y 1 0 then 1 else -1
    let b : M → ℂ := fun Y => (B (invs Y) : ℂ)
    let f : M → ℂ := fun Y => s X * s Y * b Y
    have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp (B.contDiff.comp smooth_invs)
    have hclosed : IsClosed (invs ⁻¹' Metric.closedBall (invs X) r) :=
      Metric.isClosed_closedBall.preimage smooth_invs.continuous
    have hzero : ∀ Y : M, invs Y ∉ Metric.closedBall (invs X) r → b Y = 0 := by
      intro Y hy
      have hn : invs Y ∉ Function.support B := by
        rw [B.support_eq]
        exact fun hm => hy (Metric.ball_subset_closedBall hm)
      simpa [b, Function.notMem_support] using hn
    have hell : ∀ Y : M, invs Y ∈ Metric.closedBall (invs X) r → disc Y < 0 := by
      intro Y hy
      have hm := (hsub hy).2
      simpa only [invs, mem_setOf_eq, ← disc_eq] using hm
    have hsl : ∀ Y : M, disc Y < 0 → s =ᶠ[𝓝 Y] fun _ => s Y := by
      intro Y hy
      have hc : Continuous (fun Z : M => Z 1 0) := by fun_prop
      rcases lt_or_gt_of_ne (lower_ne Y hy) with h | h
      · filter_upwards [isOpen_lt hc continuous_const |>.mem_nhds h] with Z hz
        simp [s, not_lt.mpr hz.le, not_lt.mpr h.le]
      · filter_upwards [isOpen_lt continuous_const hc |>.mem_nhds h] with Z hz
        simp [s, hz, h]
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · intro g Y
      have hi' := invs_conj g Y
      by_cases hy : invs Y ∈ Metric.closedBall (invs X) r
      · have hs := flip Y (hell Y hy) g
        change s (g.val * Y * (g⁻¹).val) = eta g * s Y at hs
        simp only [f, b, hi', hs]
        ring
      · have hz := hzero Y hy
        have hz' := hzero (g.val * Y * (g⁻¹).val) (by rwa [hi'])
        simp only [f, hz, hz', mul_zero]
    · apply contDiff_iff_contDiffAt.mpr
      intro Y
      by_cases hy : invs Y ∈ Metric.closedBall (invs X) r
      · apply ((contDiff_const (c := s X * s Y) |>.mul hb).contDiffAt (x := Y)).congr_of_eventuallyEq
        filter_upwards [hsl Y (hell Y hy)] with Z hz
        simp [f, hz]
      · apply (contDiff_const (c := (0 : ℂ))).contDiffAt.congr_of_eventuallyEq
        filter_upwards [hclosed.isOpen_compl.mem_nhds hy] with Z hz
        simp [f, hzero Z hz]
    · have hh : ∀ᶠ Y in 𝓝 X, B (invs Y) = 1 :=
        smooth_invs.continuous.continuousAt B.eventuallyEq_one
      filter_upwards [hsl X hx, hh] with Y hs hy
      simp only [f, b, hs, hy, Complex.ofReal_one, mul_one]
      unfold s
      split_ifs <;> norm_num
    · intro Y
      have hn : ‖s Y‖ = 1 := by unfold s; split_ifs <;> simp
      have hn' : ‖s X‖ = 1 := by unfold s; split_ifs <;> simp
      simp [f, b, norm_mul, hn, hn', Complex.norm_real, abs_of_nonneg B.nonneg, B.le_one]
    · have hsup : Function.support f ⊆ invs ⁻¹' Metric.closedBall (invs X) r := by
        intro Y hy
        by_contra hn
        exact hy (by simp [f, hzero Y hn])
      intro Y hy
      have hm := (hclosed.closure_subset_iff.mpr hsup) hy
      obtain ⟨g, hg⟩ := comp_conj Y (hell Y hm)
      rw [← hg]
      exact hi g _ (hsub hm).1
