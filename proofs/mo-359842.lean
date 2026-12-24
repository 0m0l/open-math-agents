import OMAStatements.S_mo_359842

namespace OMA.S_mo_359842
open Set Function Complex Topology

abbrev LogDisk := {z : ℂ // z.re < 0}
abbrev Disk := {z : ℂ // ‖z‖ < 1}
abbrev PunctDisk := {z : ℂ // ‖z‖ < 1 ∧ z ≠ 0}
abbrev PunctH := {z : UpperHalfPlane // z ≠ UpperHalfPlane.I}

instance : ContractibleSpace LogDisk := by
  apply Convex.contractibleSpace (s := {z : ℂ | z.re < 0})
  · exact (convex_Iio (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  · exact ⟨-1, by norm_num⟩
instance : LocallyPathConnectedSpace LogDisk := by
  apply IsOpen.locallyPathConnectedSpace
  exact isOpen_lt Complex.continuous_re continuous_const

noncomputable def eDisk (z : LogDisk) : PunctDisk :=
  ⟨Complex.exp z, by simpa [Complex.norm_exp] using z.property, Complex.exp_ne_zero _⟩

lemma lift_exp (f : PunctDisk → PunctDisk) (hf : Continuous f) :
    ∃ F : LogDisk → LogDisk, Continuous F ∧ ∀ x, eDisk (F x) = f (eDisk x) := by
  let u : C(LogDisk, ({0}ᶜ : Set ℂ)) := ⟨fun x => ⟨f (eDisk x), (f (eDisk x)).property.2⟩, by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (hf.comp (continuous_subtype_val.cexp.subtype_mk _))⟩
  let x : LogDisk := ⟨-1, by norm_num⟩
  obtain ⟨F, ⟨_, hF⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts u x
    (Complex.log (u x : ℂ)) (Subtype.ext (Complex.exp_log (u x).property))
  have h : ∀ z, Complex.exp (F z) = (f (eDisk z) : ℂ) := fun z => congrArg Subtype.val (congr_fun hF z)
  have hr (z) : (F z).re < 0 := by
    rw [← Real.exp_lt_one_iff, ← Complex.norm_exp, h]
    exact (f (eDisk z)).property.1
  exact ⟨fun z => ⟨F z, hr z⟩, F.continuous.subtype_mk _, fun z => Subtype.ext (h z)⟩

noncomputable def transLog (t : ℝ) (x : LogDisk) : LogDisk :=
  ⟨(x : ℂ) + (t : ℂ) * I, by simpa using x.property⟩
lemma transLog_cont (t : ℝ) : Continuous (transLog t) :=
  (continuous_subtype_val.add continuous_const).subtype_mk _
lemma transLog_add (t s : ℝ) (x : LogDisk) : transLog t (transLog s x) = transLog (s + t) x := by
  apply Subtype.ext
  push_cast [transLog]
  ring
lemma transLog_zero (x : LogDisk) : transLog 0 x = x := Subtype.ext (by simp [transLog])
lemma transLog_inj (x : LogDisk) : Injective (fun t => transLog t x) := by
  intro s t h
  have h' := congrArg (fun z : LogDisk => (z : ℂ).im) h
  simpa [transLog] using h'

lemma exp_shift (t : ℝ) (x : LogDisk) : (eDisk (transLog t x) : ℂ) = Complex.exp (t * I) * (eDisk x : ℂ) := by
  exact (Complex.exp_add _ _).trans (mul_comm _ _)

lemma exp_pair (F G : LogDisk → LogDisk) (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x, eDisk (F x) = eDisk (G x)) :
    ∃ k : ℤ, ∀ x, F x = transLog (k * (2 * Real.pi)) (G x) := by
  let x₀ : LogDisk := ⟨-1, by norm_num⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg Subtype.val (h x₀))
  have hk' : (F x₀ : ℂ) = (transLog (k * (2 * Real.pi)) (G x₀) : ℂ) := by
    rw [hk]
    push_cast [transLog]
    ring
  refine ⟨k, fun x => Subtype.ext (congr_fun (Complex.isCoveringMap_exp.eq_of_comp_eq
    (continuous_subtype_val.comp hF) (continuous_subtype_val.comp ((transLog_cont _).comp hG)) ?_ x₀ hk') x)⟩
  funext x
  apply Subtype.ext
  change (eDisk (F x) : ℂ) = (eDisk (transLog _ (G x)) : ℂ)
  rw [h, exp_shift]
  rw [Complex.exp_eq_one_iff.mpr ⟨k, by push_cast; ring⟩, one_mul]

lemma trans_iter (F : LogDisk → LogDisk) {s t : ℝ} (h : ∀ x, F (transLog s x) = transLog t (F x))
    (m : ℤ) (x : LogDisk) : F (transLog (m*s) x) = transLog (m*t) (F x) := by
  have hn (y : LogDisk) : F (transLog (-s) y) = transLog (-t) (F y) := by
    have hh := congrArg (transLog (-t)) (h (transLog (-s) y))
    simpa [transLog_add, transLog_zero] using hh.symm
  induction m using Int.induction_on with
  | zero => simp [transLog_zero]
  | succ m ih =>
    push_cast at ih ⊢
    rw [add_mul, add_mul, one_mul, one_mul, ← transLog_add, ← transLog_add, h, ih]
  | pred m ih =>
    push_cast at ih ⊢
    rw [sub_mul, sub_mul, one_mul, one_mul, sub_eq_add_neg, sub_eq_add_neg, ← transLog_add, ← transLog_add, hn, ih]

noncomputable def angle : ℝ := 2 * Real.pi / 5

lemma period_exp : Complex.exp ((↑(2 * Real.pi) : ℂ)*I) = 1 := by
  apply Complex.exp_eq_one_iff.mpr
  exact ⟨1, by push_cast; ring⟩

lemma no_twist (f : PunctDisk ≃ₜ PunctDisk)
    (hf : ∀ x : LogDisk, (f (eDisk (transLog angle x)) : ℂ) =
      Complex.exp ((↑(2*angle) : ℂ)*I) * (f (eDisk x) : ℂ)) : False := by
  obtain ⟨F, hF, hFe⟩ := lift_exp f f.continuous
  obtain ⟨G, hG, hGe⟩ := lift_exp f.symm f.symm.continuous
  obtain ⟨k, hk⟩ := exp_pair (F ∘ transLog angle) (transLog (2*angle) ∘ F)
    (hF.comp (transLog_cont _)) ((transLog_cont _).comp hF) (fun x => by
      apply Subtype.ext
      change (eDisk (F (transLog angle x)) : ℂ) = (eDisk (transLog (2*angle) (F x)) : ℂ)
      rw [exp_shift, hFe, hFe, hf])
  obtain ⟨j, hj⟩ := exp_pair (G ∘ transLog (2*Real.pi)) G (hG.comp (transLog_cont _)) hG (fun x => by
    change eDisk (G (transLog _ x)) = eDisk (G x)
    rw [hGe, hGe]
    congr 1
    apply Subtype.ext
    rw [exp_shift, period_exp, one_mul])
  obtain ⟨c, hc⟩ := exp_pair (G ∘ F) id (hG.comp hF) continuous_id (fun x => by
    change eDisk (G (F x)) = eDisk x
    rw [hGe, hFe, Homeomorph.symm_apply_apply])
  have hStep : ∀ x, F (transLog angle x) = transLog ((2 + 5*(k : ℝ))*angle) (F x) := by
    intro x
    simpa only [Function.comp_apply, transLog_add, show 2*angle + (k : ℝ)*(2*Real.pi) = (2+5*(k : ℝ))*angle by unfold angle; ring] using hk x
  have hPeriod (x : LogDisk) : F (transLog (2*Real.pi) x) = transLog ((↑(2 + 5*k : ℤ) : ℝ)*(2*Real.pi)) (F x) := by
    have he := trans_iter F hStep 5 x
    norm_num only [Int.cast_ofNat] at he
    rw [show 5*angle = 2*Real.pi by unfold angle; ring,
      show 5*((2+5*(k : ℝ))*angle) = (↑(2+5*k : ℤ) : ℝ)*(2*Real.pi) by push_cast; unfold angle; ring] at he
    exact he
  let x : LogDisk := ⟨-1, by norm_num⟩
  have hEq : transLog (2*Real.pi + (c : ℝ)*(2*Real.pi)) x =
      transLog ((c : ℝ)*(2*Real.pi) + (↑(2 + 5*k : ℤ) : ℝ)*((j : ℝ)*(2*Real.pi))) x := by
    calc
      _ = G (F (transLog (2*Real.pi) x)) := by simpa only [Function.comp_apply, id_eq, transLog_add] using (hc (transLog (2*Real.pi) x)).symm
      _ = _ := by
        rw [hPeriod, trans_iter G (fun x => hj x), show G (F x) = transLog (c*(2*Real.pi)) x from hc x, transLog_add]
  have hnum := transLog_inj x hEq
  have hh : (1 : ℝ) = (↑(2 + 5*k : ℤ) : ℝ) * (j : ℝ) := by
    apply (mul_left_inj' (show (2*Real.pi : ℝ) ≠ 0 by positivity)).mp
    linarith only [hnum]
  have hi : (1 : ℤ) = (2 + 5*k)*j := by exact_mod_cast hh
  have hdiv : (2 + 5*k) ∣ (1 : ℤ) := ⟨j, hi⟩
  rcases Int.isUnit_eq_one_or (isUnit_iff_dvd_one.mpr hdiv) with hh | hh <;> omega

lemma plusI_ne (z : UpperHalfPlane) : (z : ℂ) + I ≠ 0 := by
  intro h
  have hp : 0 < z.im := z.coe_im_pos
  have he := congrArg Complex.im h
  simp at he
  linarith

lemma disk_minus_ne (w : Disk) : (1 : ℂ) - (w : ℂ) ≠ 0 := by
  intro h
  have hp := w.property
  rw [← sub_eq_zero.mp h, norm_one] at hp
  exact (lt_irrefl _ hp)

noncomputable def cayFun (z : UpperHalfPlane) : Disk :=
  ⟨((z : ℂ) - I) / ((z : ℂ) + I), by
    have h : ‖(z : ℂ) - I‖ ^ 2 < ‖(z : ℂ) + I‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      have hp : 0 < z.im := z.coe_im_pos
      nlinarith
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (plusI_ne z))]
    nlinarith [norm_nonneg ((z : ℂ) - I), norm_nonneg ((z : ℂ) + I)]⟩

noncomputable def uncayFun (w : Disk) : UpperHalfPlane :=
  ⟨I * (1 + (w : ℂ)) / (1 - (w : ℂ)), by
    rw [Complex.div_im, ← sub_div]
    apply div_pos _ (Complex.normSq_pos.mpr (disk_minus_ne w))
    have h : Complex.normSq (w : ℂ) < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [w.property, norm_nonneg (w : ℂ)]
    simp [Complex.normSq_apply] at h
    simp [Complex.mul_im, Complex.mul_re]
    nlinarith⟩

noncomputable def cay : UpperHalfPlane ≃ₜ Disk where
  toFun := cayFun
  invFun := uncayFun
  left_inv z := by
    apply UpperHalfPlane.ext
    change I * (1 + ((z : ℂ) - I) / ((z : ℂ) + I)) / (1 - ((z : ℂ) - I) / ((z : ℂ) + I)) = _
    have h := disk_minus_ne (cayFun z)
    change 1 - ((z : ℂ) - I) / ((z : ℂ) + I) ≠ 0 at h
    apply (div_eq_iff h).2
    field_simp [plusI_ne z]
    ring
  right_inv w := by
    apply Subtype.ext
    change (I * (1 + (w : ℂ)) / (1 - (w : ℂ)) - I) / (I * (1 + (w : ℂ)) / (1 - (w : ℂ)) + I) = _
    have h := plusI_ne (uncayFun w)
    change I * (1 + (w : ℂ)) / (1 - (w : ℂ)) + I ≠ 0 at h
    apply (div_eq_iff h).2
    field_simp [disk_minus_ne w]
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (UpperHalfPlane.continuous_coe.sub continuous_const).div
      (UpperHalfPlane.continuous_coe.add continuous_const) plusI_ne
  continuous_invFun := by
    refine UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr ?_
    change Continuous (fun w : Disk => I * (1 + (w : ℂ)) / (1 - (w : ℂ)))
    exact (continuous_const.mul (continuous_const.add continuous_subtype_val)).div
      (continuous_const.sub continuous_subtype_val) disk_minus_ne

lemma cay_I : (cay UpperHalfPlane.I : ℂ) = 0 := by
  change (I - I) / (I + I) = 0
  simp

lemma cay_zero (x : UpperHalfPlane) : (cay x : ℂ) = 0 ↔ x = UpperHalfPlane.I := by
  rw [← cay_I]
  exact ⟨fun h => cay.injective (Subtype.ext h), fun h => congrArg (fun x => (cay x : ℂ)) h⟩

noncomputable def punctCay : PunctH ≃ₜ PunctDisk where
  toFun x := ⟨cay x.val, (cay x.val).property, fun h => x.property ((cay_zero _).mp h)⟩
  invFun w := ⟨cay.symm ⟨w, w.property.1⟩, fun h => w.property.2 (by
    have e := congrArg (fun x => (cay x : ℂ)) h
    simpa only [Homeomorph.apply_symm_apply, cay_I] using e)⟩
  left_inv x := Subtype.ext (cay.symm_apply_apply x.val)
  right_inv w := Subtype.ext (congrArg (fun v : Disk => (v : ℂ)) (cay.apply_symm_apply ⟨w, w.property.1⟩))
  continuous_toFun := (continuous_subtype_val.comp (cay.continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (cay.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

noncomputable def rot (t : ℝ) : SL2R :=
  ⟨!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t], by
    simp [Matrix.det_fin_two, ← pow_two, Real.cos_sq_add_sin_sq]⟩

lemma rot_add (s t : ℝ) : rot (s + t) = rot s * rot t := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

lemma rot_zero : rot 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

lemma rot_pi : rot Real.pi = -(1 : SL2R) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

lemma rot_neg (t : ℝ) : rot (-t) = (rot t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rot_add, neg_add_cancel, rot_zero]

lemma rot_nsmul (n : ℕ) (t : ℝ) : rot (n * t) = rot t ^ n := by
  induction n with
  | zero => simp [rot_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, rot_add, ih, pow_succ]

lemma rot_zsmul (n : ℤ) (t : ℝ) : rot (n * t) = rot t ^ n := by
  cases n with
  | ofNat n =>
    change rot (((n : ℤ) : ℝ) * t) = rot t ^ (n : ℤ)
    rw [Int.cast_natCast, zpow_natCast, rot_nsmul]
  | negSucc n =>
    rw [show (↑(Int.negSucc n) : ℝ) = - ((n+1 : ℕ) : ℝ) by simp [Int.cast_negSucc], neg_mul, rot_neg, rot_nsmul, zpow_negSucc]

lemma rot_smul (t : ℝ) (z : UpperHalfPlane) :
    ((rot t • z : UpperHalfPlane) : ℂ) =
      ((Real.cos t : ℂ) * (z : ℂ) + (Real.sin t : ℂ)) /
      (-(Real.sin t : ℂ) * (z : ℂ) + (Real.cos t : ℂ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [rot]

lemma cay_rot (t : ℝ) (z : UpperHalfPlane) :
    (cay (rot t • z) : ℂ) = Complex.exp ((↑(2*t) : ℂ) * I) * (cay z : ℂ) := by
  let a : ℂ := Real.cos t
  let b : ℂ := Real.sin t
  let u : ℂ := z
  let d := -b*u+a
  have hd : d ≠ 0 := by
    have h := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.toGL (rot t)) z
    change (↑((rot t).val 1 0) : ℂ) * ↑z + (↑((rot t).val 1 1) : ℂ) ≠ 0 at h
    simpa [d,a,b,u,rot] using h
  change (((rot t • z : UpperHalfPlane) : ℂ) - I) / (((rot t • z : UpperHalfPlane) : ℂ) + I) = _
  rw [rot_smul]
  change ((a*u+b)/d-I) / ((a*u+b)/d+I) = Complex.exp ((↑(2*t) : ℂ)*I) * ((u-I)/(u+I))
  have h₁ : (a*u+b)/d-I = (a+b*I)*(u-I)/d := by
    apply (eq_div_iff hd).2
    rw [sub_mul, div_mul_cancel₀ _ hd]
    dsimp [d]
    linear_combination b * Complex.I_sq
  have h₂ : (a*u+b)/d+I = (a-b*I)*(u+I)/d := by
    apply (eq_div_iff hd).2
    rw [add_mul, div_mul_cancel₀ _ hd]
    dsimp [d]
    linear_combination b * Complex.I_sq
  rw [h₁, h₂, div_div_div_cancel_right₀ hd]
  have hplus : a + b*I = Complex.exp ((t : ℂ)*I) := by
    rw [Complex.exp_mul_I]
    simp [a,b]
  have hminus : a - b*I = Complex.exp (-(t : ℂ)*I) := by
    rw [Complex.exp_mul_I]
    simp [a,b, Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg]
  rw [hplus, hminus, mul_div_mul_comm, ← Complex.exp_sub]
  congr 2
  push_cast
  ring

lemma rot_fixes (t : ℝ) : rot t • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply (cay_zero _).mp
  rw [cay_rot, cay_I, mul_zero]

lemma rot_multiplier_one (t : ℝ) (x : UpperHalfPlane) (hx : x ≠ UpperHalfPlane.I)
    (he : rot t • x = x) : Complex.exp ((↑(2*t) : ℂ)*I) = 1 := by
  have hn : (cay x : ℂ) ≠ 0 := fun H => hx ((cay_zero _).mp H)
  apply (mul_left_inj' hn).mp
  simpa only [he, one_mul] using (cay_rot t x).symm

lemma center_act (g : SL2R) (hg : g ∈ Subgroup.center SL2R) (x : UpperHalfPlane) : g • x = x := by
  obtain ⟨r, hr, hm⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
  have hn : r ≠ 0 := by
    intro h
    simp [h] at hr
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, ← hm]
  simp [Matrix.scalar_apply, div_eq_iff (Complex.ofReal_ne_zero.mpr hn), mul_comm]

lemma project_same_act (g h : SL2R) (he : project g = project h) (x : UpperHalfPlane) : g • x = h • x := by
  have hh : g * h⁻¹ ∈ Subgroup.center SL2R := by
    apply (QuotientGroup.eq_one_iff _).mp
    change project (g * h⁻¹) = 1
    simp [he]
  have he' : (g * h⁻¹) • (h • x) = h • x := center_act _ hh _
  rwa [← mul_smul, inv_mul_cancel_right] at he'

lemma neg_one_proj : project (-(1 : SL2R)) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
  refine ⟨-1, by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

lemma rot_project_one (t : ℝ) (h : Complex.exp ((↑(2*t) : ℂ)*I) = 1) : project (rot t) = 1 := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hh := congrArg Complex.im hk
  push_cast at hh
  simp [Complex.mul_im, Complex.mul_re] at hh
  have ht : t = k * Real.pi := by linarith only [hh]
  rw [ht, rot_zsmul, map_zpow, rot_pi, neg_one_proj, one_zpow]

lemma finite_cyc (g : PSL2R) (hg : g^5 = 1) : Finite (Subgroup.zpowers g) :=
  (isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by norm_num, hg⟩).finite_zpowers

lemma cyc_discrete (g : PSL2R) (hg : g^5 = 1) : DiscreteTopology (Subgroup.zpowers g) := by
  have := finite_cyc g hg
  have : T1Space PSL2R := QuotientGroup.t1Space_iff.mpr (by
    rw [show (↑(Subgroup.center SL2R) : Set SL2R) = ⋂ y : SL2R, {x | y * x = x * y} by
      ext x; simp [Subgroup.mem_center_iff]]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
  infer_instance

lemma cyc_pfive (g : PSL2R) (hg : g^5 = 1) (x : Subgroup.zpowers g) : x^5 = 1 := by
  apply Subtype.ext
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
  change (x : PSL2R)^5 = 1
  rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg, one_zpow]

noncomputable def twiceCyc (g : PSL2R) (hg : g^5 = 1) : Subgroup.zpowers g ≃* Subgroup.zpowers g where
  toFun x := x^2
  invFun x := x^3
  left_inv x := by change (x^2)^3 = x; rw [← pow_mul]; norm_num; rw [pow_succ, cyc_pfive _ hg, one_mul]
  right_inv x := by change (x^3)^2 = x; rw [← pow_mul]; norm_num; rw [pow_succ, cyc_pfive _ hg, one_mul]
  map_mul' x y := by
    apply Commute.mul_pow
    apply Subtype.ext
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.mp y.property
    change (x : PSL2R) * y = (y : PSL2R) * x
    rw [← hk, ← hl, ← zpow_add, ← zpow_add, add_comm k l]

lemma project_surj : Surjective project := QuotientGroup.mk'_surjective _

noncomputable def rep {Γ : Subgroup PSL2R} (s : Γ) : SL2R := Classical.choose (project_surj s)
lemma rep_spec {Γ : Subgroup PSL2R} (s : Γ) : project (rep s) = s := Classical.choose_spec (project_surj s)

lemma orbit_iff {Γ : Subgroup PSL2R} {x y : UpperHalfPlane} :
    orbitProjection Γ x = orbitProjection Γ y ↔ ∃ s : Γ, rep s • x = y := by
  constructor
  · intro h
    have hr := Quotient.exact h.symm
    change ∃ a : Γ.comap project, a • x = y at hr
    obtain ⟨a, ha⟩ := hr
    let s : Γ := ⟨project a, a.property⟩
    exact ⟨s, (project_same_act _ _ (rep_spec s) x).trans ha⟩
  · rintro ⟨s, rfl⟩
    symm
    apply Quotient.sound
    exact ⟨⟨rep s, by change project (rep s) ∈ Γ; rw [rep_spec]; exact s.property⟩, rfl⟩

lemma sl_cont (g : SL2R) : Continuous (fun x : UpperHalfPlane => g • x) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  simp only [Function.comp_def, UpperHalfPlane.coe_specialLinearGroup_apply]
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.toGL g) x

lemma orbit_proper (Γ : Subgroup PSL2R) [Finite Γ] : IsProperMap (orbitProjection Γ) := by
  have hq : IsQuotientMap (orbitProjection Γ) := isQuotientMap_quotient_mk'
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨hq.continuous, ?_, ?_⟩
  · intro A hA
    apply hq.isClosed_preimage.mp
    have he : orbitProjection Γ ⁻¹' (orbitProjection Γ '' A) = ⋃ s : Γ, (fun x => rep s • x) ⁻¹' A := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨y, hy, he⟩
        obtain ⟨s, rfl⟩ := orbit_iff.mp he.symm
        exact ⟨s, hy⟩
      · rintro ⟨s, hs⟩
        exact ⟨_, hs, (orbit_iff.mpr ⟨s, rfl⟩).symm⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun s => hA.preimage (sl_cont (rep s))
  · intro p
    obtain ⟨x, rfl⟩ := hq.surjective p
    have he : orbitProjection Γ ⁻¹' {orbitProjection Γ x} = Set.range fun s : Γ => rep s • x := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
      exact ⟨fun h => orbit_iff.mp h.symm, fun h => (orbit_iff.mpr h).symm⟩
    rw [he]
    exact (Set.finite_range _).isCompact

noncomputable def homeoOfClosed {X : Type*} [TopologicalSpace X] (f : X → X)
    (hb : Bijective f) (hc : Continuous f) (hd : IsClosedMap f) : X ≃ₜ X where
  toEquiv := Equiv.ofBijective f hb
  continuous_toFun := hc
  continuous_invFun := by
    apply continuous_iff_isClosed.mpr
    intro A hA
    let e := Equiv.ofBijective f hb
    change IsClosed (e.symm ⁻¹' A)
    have he : e.symm ⁻¹' A = f '' A := by
      ext x
      change e.symm x ∈ A ↔ ∃ y ∈ A, f y = x
      exact ⟨fun h => ⟨_, h, e.apply_symm_apply x⟩, by rintro ⟨y, hy, rfl⟩; change e.symm (e y) ∈ A; rwa [e.symm_apply_apply]⟩
    rw [he]
    exact hd A hA

noncomputable def punctRestrict (f : UpperHalfPlane ≃ₜ UpperHalfPlane)
    (h : f UpperHalfPlane.I = UpperHalfPlane.I) : PunctH ≃ₜ PunctH where
  toFun x := ⟨f x, fun hx => x.property (f.injective (hx.trans h.symm))⟩
  invFun y := ⟨f.symm y, fun hy => y.property ((f.apply_symm_apply y).symm.trans ((congrArg f hy).trans h))⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x)
  right_inv y := Subtype.ext (f.apply_symm_apply y)
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk _

lemma angle_ne_one (n : ℤ) (hn : ¬ 5 ∣ n) : Complex.exp ((↑((n : ℝ)*angle) : ℂ)*I) ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have hh := congrArg Complex.im hm
  push_cast at hh
  simp [Complex.mul_im, Complex.mul_re] at hh
  have he : (n : ℝ) = 5 * (m : ℝ) := by
    apply (mul_left_inj' (show (Real.pi : ℝ) ≠ 0 by positivity)).mp
    unfold angle at hh
    linarith only [hh]
  exact hn ⟨m, by exact_mod_cast he⟩

lemma eventually_piecewise {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
    (e : Γ ≃* Γ) (s : Γ) : Filter.Tendsto
    (fun n : ℕ => (((if n = 0 then e else MulEquiv.refl Γ) s : Γ) : G)) Filter.atTop (nhds (s : G)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have he : n ≠ 0 := by omega
  simp [he]

noncomputable def gRot : PSL2R := project (rot (Real.pi/5))
noncomputable abbrev GR := Subgroup.zpowers gRot

lemma gRot_pow : gRot^5 = 1 := by
  rw [gRot, ← map_pow, ← rot_nsmul]
  norm_num only [Nat.cast_ofNat]
  rw [show 5*(Real.pi/5) = Real.pi by ring, rot_pi, neg_one_proj]

lemma rep_rot (s : GR) : ∃ t : ℝ, project (rot t) = s := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp s.property
  exact ⟨k*(Real.pi/5), by rw [rot_zsmul, map_zpow]; exact hk⟩

lemma rep_fixes (s : GR) : rep s • UpperHalfPlane.I = UpperHalfPlane.I := by
  obtain ⟨t, ht⟩ := rep_rot s
  rw [project_same_act _ _ ((rep_spec s).trans ht.symm), rot_fixes]

lemma rep_free (s : GR) (x : UpperHalfPlane) (hx : x ≠ UpperHalfPlane.I) (h : rep s • x = x) : s = 1 := by
  obtain ⟨t, ht⟩ := rep_rot s
  have hh : rot t • x = x := (project_same_act _ _ (ht.trans (rep_spec s).symm) x).trans h
  exact Subtype.ext (ht.symm.trans (rot_project_one _ (rot_multiplier_one _ _ hx hh)))

lemma twist_impossible (φ : OrbitSpace GR ≃ₜ OrbitSpace GR)
    (f : C(UpperHalfPlane, UpperHalfPlane))
    (hc : ∀ x, orbitProjection GR (f x) = φ (orbitProjection GR x))
    (he : ∀ (s : GR) (g h : SL2R), project g = (s : PSL2R) →
      project h = (s : PSL2R)^2 → ∀ x : UpperHalfPlane, f (g • x) = h • f x) : False := by
  let r := rot (Real.pi/5)
  let s : GR := ⟨gRot, Subgroup.mem_zpowers gRot⟩
  let e := twiceCyc gRot gRot_pow
  have heq (s : GR) (x : UpperHalfPlane) : f (rep s • x) = rep (e s) • f x :=
    he s (rep s) (rep (e s)) (rep_spec s) (rep_spec (e s)) x
  have hr (x : UpperHalfPlane) : f (r • x) = rot angle • f x := by
    have h2 : rot angle = r^2 := by
      rw [show angle = 2*(Real.pi/5) by unfold angle; ring]
      exact rot_nsmul 2 (Real.pi/5)
    rw [h2]
    exact he s r (r^2) rfl (map_pow project r 2) x
  have hI : f UpperHalfPlane.I = UpperHalfPlane.I := by
    by_contra H
    have H' := hr UpperHalfPlane.I
    rw [show r • UpperHalfPlane.I = UpperHalfPlane.I from rot_fixes _] at H'
    have hn := angle_ne_one 2 (by decide)
    exact hn (by simpa using rot_multiplier_one _ _ H H'.symm)
  have hpre (x : UpperHalfPlane) (hx : f x = UpperHalfPlane.I) : x = UpperHalfPlane.I := by
    have h := (hc x).symm.trans ((congrArg (orbitProjection GR) (hx.trans hI.symm)).trans (hc _))
    obtain ⟨u, hu⟩ := orbit_iff.mp (φ.injective h).symm
    exact hu.symm.trans (rep_fixes u)
  have hinj : Injective f := by
    intro x y hxy
    obtain ⟨u, hu⟩ := orbit_iff.mp (φ.injective ((hc x).symm.trans ((congrArg (orbitProjection GR) hxy).trans (hc y))))
    by_cases H : f x = UpperHalfPlane.I
    · exact (hpre x H).trans (hpre y (hxy.symm.trans H)).symm
    · have hu' := heq u x
      rw [hu, ← hxy] at hu'
      have h1 : u = 1 := e.injective ((rep_free _ _ H hu'.symm).trans e.map_one.symm)
      rw [h1, project_same_act (rep (1 : GR)) 1 (by simpa using rep_spec (1 : GR)), one_smul] at hu
      exact hu
  have hsur : Surjective f := by
    intro y
    have hs : Surjective (orbitProjection GR) := isQuotientMap_quotient_mk'.surjective
    obtain ⟨x, hx⟩ := hs (φ.symm (orbitProjection GR y))
    have hxy : orbitProjection GR (f x) = orbitProjection GR y :=
      (hc x).trans ((congrArg φ hx).trans (φ.apply_symm_apply _))
    obtain ⟨u, hu⟩ := orbit_iff.mp hxy
    obtain ⟨v, rfl⟩ := e.surjective u
    exact ⟨rep v • x, (heq v x).trans hu⟩
  have := finite_cyc gRot gRot_pow
  have hp := orbit_proper GR
  have hp' : IsProperMap (orbitProjection GR ∘ f) := by
    have hcomp : orbitProjection GR ∘ f = φ ∘ orbitProjection GR := funext hc
    rw [hcomp]
    exact φ.isProperMap.comp hp
  let F := homeoOfClosed f ⟨hinj, hsur⟩ f.continuous (isProperMap_of_comp_of_t2 f.continuous hp.continuous hp').isClosedMap
  let p := punctRestrict F hI
  apply no_twist (punctCay.symm.trans (p.trans punctCay))
  intro x
  let z := punctCay.symm (eDisk x)
  have hz : (punctCay.symm (eDisk (transLog angle x))).val = r • z.val := by
    apply cay.injective
    apply Subtype.ext
    change (punctCay (punctCay.symm (eDisk (transLog angle x))) : ℂ) = (cay (rot (Real.pi/5) • z.val) : ℂ)
    rw [punctCay.apply_symm_apply, cay_rot, exp_shift]
    change Complex.exp (↑angle * I) * (eDisk x : ℂ) = Complex.exp (↑(2*(Real.pi/5)) * I) * (punctCay z : ℂ)
    rw [show punctCay z = eDisk x from punctCay.apply_symm_apply _, show 2*(Real.pi/5) = angle by unfold angle; ring]
  change (cay (f (punctCay.symm (eDisk (transLog angle x))).val) : ℂ) = _ * (cay (f z.val) : ℂ)
  rw [hz, hr, cay_rot]

end OMA.S_mo_359842

open OMA.S_mo_359842

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359842.main) := by
  intro h
  let τ (n : ℕ) : GR ≃* GR := if n = 0 then twiceCyc gRot gRot_pow else MulEquiv.refl GR
  obtain ⟨φ, f, hc, he, _, _⟩ := h GR (fun _ => GR) (fun _ => cyc_discrete gRot gRot_pow) τ
    (eventually_piecewise GR (twiceCyc gRot gRot_pow))
  refine twist_impossible (φ 0) (f 0) (hc 0) (fun s g a hg ha x => he 0 s g a hg ?_ x)
  rw [show τ 0 = twiceCyc gRot gRot_pow by simp [τ]]
  exact ha
