import OMAStatements.S_mo_42815
open scoped MatrixGroups ModularForm Topology Pointwise
open UpperHalfPlane Filter Asymptotics Function.Periodic Matrix
namespace HeckeGap

lemma qgap {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : ModularForm Γ k) {w : ℝ}
    (hw : 0 < w) (hp : w ∈ Γ.strictPeriods) (n : ℕ)
    (hf : ∀ i, 1 ≤ i → i ≤ n → (PowerSeries.coeff i) (qExpansion w ⇑f) = 0) :
    (fun τ => f τ - UpperHalfPlane.cuspFunction w ⇑f 0) =O[atImInfty]
      (fun τ => ‖qParam w (τ : ℂ)‖ ^ (n+1)) := by
  have ha := ModularFormClass.analyticAt_cuspFunction_zero f hw hp
  have h := ha.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (n+1)
  let c := fun i => iteratedDeriv i (UpperHalfPlane.cuspFunction w ⇑f) 0 / (i.factorial : ℂ)
  have hs (z : ℂ) : (FormalMultilinearSeries.ofScalars ℂ c).partialSum (n+1) z = UpperHalfPlane.cuspFunction w ⇑f 0 := by
    unfold FormalMultilinearSeries.partialSum
    rw [Finset.sum_eq_single 0]
    · simp [FormalMultilinearSeries.ofScalars, c]
    · intro i hi hne
      have he := hf i (Nat.one_le_iff_ne_zero.mpr hne) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      rw [qExpansion_coeff] at he
      simp [FormalMultilinearSeries.ofScalars, c, div_eq_inv_mul, he]
    · simp
  change (fun z => UpperHalfPlane.cuspFunction w ⇑f (0+z) - (FormalMultilinearSeries.ofScalars ℂ c).partialSum (n+1) z) =O[𝓝 0] _ at h
  simp_rw [zero_add, hs] at h
  simpa [Function.comp_def, SlashInvariantFormClass.eq_cuspFunction f _ hp hw.ne'] using h.comp_tendsto (qParam_tendsto_atImInfty hw)

lemma sturm {k : ℤ} (f : ModularForm 𝒮ℒ k) (n : ℕ) (hn : k.toNat / 12 < n)
    (hf : ⇑f =O[atImInfty] fun τ : ℍ => ‖qParam 1 (τ : ℂ)‖ ^ n) : f = 0 := by
  have hp : (1 : ℝ) ∈ (𝒮ℒ).strictPeriods := by simpa [Subgroup.strictWidthInfty_SL2Z] using (𝒮ℒ).strictWidthInfty_mem_strictPeriods
  have ha := ModularFormClass.analyticAt_cuspFunction_zero f (by positivity : (0:ℝ)<1) hp
  apply ModularForm.sturm_bound_levelOne
  suffices (n : ℕ∞) ≤ (qExpansion 1 ⇑f).order by exact lt_of_lt_of_le (by exact_mod_cast hn) this
  apply PowerSeries.le_order
  intro i hi
  have hi' : i < n := by exact_mod_cast hi
  by_contra hne
  have hlt : analyticOrderAt (UpperHalfPlane.cuspFunction 1 ⇑f) 0 < (n : ℕ∞) := by
    by_contra! h
    have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp h i hi'
    exact hne (by simp [qExpansion_coeff, hz])
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  have hm' : m < n := by exact_mod_cast (hm ▸ hlt)
  obtain ⟨g, hg, hg0, heg⟩ := ha.analyticOrderAt_eq_natCast.mp hm.symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hm'
  let Q := fun z : ℍ => qParam 1 (z : ℂ)
  have hQ : Tendsto Q atImInfty (𝓝 0) := qParam_tendsto_atImInfty (by norm_num)
  obtain ⟨C, hC⟩ := hf.bound
  have hbound : ∀ᶠ z in atImInfty, ‖g (Q z)‖ ≤ C * ‖Q z‖ ^ (d+1) := by
    filter_upwards [hQ.eventually heg, hC] with z hz hb
    change UpperHalfPlane.cuspFunction 1 ⇑f (Q z) = _ at hz
    rw [show UpperHalfPlane.cuspFunction 1 ⇑f (Q z) = f z from SlashInvariantFormClass.eq_cuspFunction f z hp one_ne_zero, sub_zero, smul_eq_mul] at hz
    change ‖f z‖ ≤ C * ‖‖Q z‖ ^ _‖ at hb
    rw [hz, norm_mul, norm_pow, Real.norm_of_nonneg (by positivity)] at hb
    have hne : Q z ≠ 0 := Complex.exp_ne_zero _
    apply le_of_mul_le_mul_left (a := ‖Q z‖ ^ m) _ (pow_pos (norm_pos_iff.mpr hne) _)
    simpa [pow_add, mul_left_comm, mul_assoc, mul_comm] using hb
  have hc0 : Tendsto (fun z => C * ‖Q z‖ ^ (d+1)) atImInfty (𝓝 0) := by simpa using (hQ.norm.pow (d+1)).const_mul C
  have := le_of_tendsto_of_tendsto (hg.continuousAt.tendsto.comp hQ).norm hc0 hbound
  exact hg0 (norm_eq_zero.mp (le_antisymm this (norm_nonneg _)))

lemma normO {G : Subgroup (GL (Fin 2) ℝ)} [G.IsArithmetic] {k : ℤ} (f : ModularForm G k) :
    ⇑(ModularForm.norm 𝒮ℒ f) =O[atImInfty] ⇑f := by
  classical
  let Q := (𝒮ℒ) ⧸ G.subgroupOf (𝒮ℒ)
  letI : Fintype Q := Fintype.ofFinite _
  let q : Q := QuotientGroup.mk 1
  let F := fun i : Q => SlashInvariantForm.quotientFunc f i
  have hF : F q = ⇑f := by simp [F, q]
  have hb (i : Q) : IsBoundedAtImInfty (F i) := by
    induction i using Quotient.inductionOn with
    | h g =>
      obtain ⟨j, hj⟩ := g⁻¹.property
      change (SpecialLinearGroup.mapGL ℝ) j = g.val⁻¹ at hj
      change IsBoundedAtImInfty (⇑f ∣[k] g.val⁻¹)
      rw [← hj]
      exact ModularFormClass.bdd_at_infty_slash f j
  rw [ModularForm.coe_norm]
  change (∏ i : Q, F i) =O[atImInfty] ⇑f
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), hF]
  have hprod := Asymptotics.IsBigO.finsetProd (s := Finset.univ.erase q) (fun i _ => hb i)
  have h := (isBigO_refl (⇑f) atImInfty).norm_right.mul hprod
  simpa [← Finset.prod_apply, ← Pi.mul_def] using h

lemma matrix_exists : ∃ D : GL (Fin 2) ℚ, (GeneralLinearGroup.map (Rat.castHom ℝ) D).val = !![2,0;0,1] := by
  let D : GL (Fin 2) ℚ := ⟨!![2,0;0,1], !![1/2,0;0,1], by norm_num [Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> rfl, by norm_num [Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  exact ⟨D, by ext i j; fin_cases i <;> fin_cases j <;> norm_num [D, GeneralLinearGroup.map]⟩

lemma im_scale {A : GL (Fin 2) ℝ} (hA : A.val = !![2,0;0,1]) (τ : ℍ) : (A • τ).im = 2*τ.im := by
  have hd : A.val.det = 2 := by rw [hA, Matrix.det_fin_two]; norm_num
  have he : ↑(A • τ) = (2:ℂ) * τ := by
    rw [coe_smul_of_det_pos (by change 0 < A.val.det; rw [hd]; norm_num)]
    simp [num, denom, hA]
  simpa using congrArg Complex.im he
lemma slash_scale {A : GL (Fin 2) ℝ} (hA : A.val = !![2,0;0,1]) {k : ℤ} (f : ℍ → ℂ) (z : ℍ) : (f ∣[k] A) z = ((2:ℂ) ^ (k-1)) * f (A • z) := by
  rw [ModularForm.slash_def]
  simp [σ, denom, hA, Matrix.det_fin_two, mul_comm]

lemma width_le (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] : (Γ.map (SpecialLinearGroup.mapGL ℝ)).strictWidthInfty ≤ Γ.index := by
  let G := Γ.map (SpecialLinearGroup.mapGL ℝ)
  obtain ⟨n, hn, hn', hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := Γ) Subgroup.FiniteIndex.index_ne_zero ModularGroup.T
  have hp : (n : ℝ) ∈ G.strictPeriods := by
    rw [Subgroup.mem_strictPeriods_iff]
    refine ⟨ModularGroup.T ^ (n:ℤ), by simpa using hmem, ?_⟩
    have aux (a : ℤ) : (SpecialLinearGroup.mapGL ℝ) (ModularGroup.T ^ a) = GeneralLinearGroup.upperRightHom (a:ℝ) := by
      simp [Units.ext_iff, SpecialLinearGroup.mapGL_coe_matrix, -map_zpow, ModularGroup.coe_T_zpow, ← Matrix.ext_iff, Fin.forall_fin_two]
    simpa using aux n
  rw [Subgroup.strictPeriods_eq_zmultiples_strictWidthInfty] at hp
  obtain ⟨m,hm⟩ := hp
  change m • G.strictWidthInfty = _ at hm
  rw [zsmul_eq_mul] at hm
  have hw := G.strictWidthInfty_pos
  have hm' : 0 < m := by exact_mod_cast (pos_of_mul_pos_left (hm.symm ▸ (Nat.cast_pos.mpr hn)) hw.le)
  change G.strictWidthInfty ≤ _
  calc
    _ ≤ (m : ℝ) * G.strictWidthInfty := le_mul_of_one_le_left hw.le (by exact_mod_cast (show 1 ≤ m by omega))
    _ = _ := hm
    _ ≤ _ := by exact_mod_cast hn'

lemma level_index (Γ : Subgroup SL(2,ℤ)) [Γ.FiniteIndex] (a : ConjAct (GL (Fin 2) ℝ)) :
    let G := Γ.map (SpecialLinearGroup.mapGL ℝ)
    (G ⊓ a • G).relIndex 𝒮ℒ ≤ Γ.index * (Γ.index * (a • (𝒮ℒ)).relIndex 𝒮ℒ) := by
  intro G
  have he : G.relIndex 𝒮ℒ = Γ.index := by
    rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ SpecialLinearGroup.mapGL_injective, Subgroup.relIndex_top_right]
  have he' : (a • G).relIndex (a • (𝒮ℒ)) = Γ.index := by
    exact (Subgroup.relIndex_map_map_of_injective (f := MulDistribMulAction.toMonoidEnd _ _ a) G (𝒮ℒ) (MulAction.injective a)).trans he
  have hn : (a • G).relIndex (a • (𝒮ℒ)) ≠ 0 := he' ▸ Subgroup.FiniteIndex.index_ne_zero
  have hle : a • G ≤ a • (𝒮ℒ) := Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr (Subgroup.map_le_range ..)
  refine (Subgroup.relIndex_inf_le ..).trans ?_
  rw [he]
  apply Nat.mul_le_mul_left
  have h := Subgroup.relIndex_inf_mul_relIndex (a • G) (a • (𝒮ℒ)) (𝒮ℒ)
  rw [inf_of_le_left hle] at h
  rw [← h, ← he']
  exact Nat.mul_le_mul_right _ (Subgroup.relIndex_le_of_le_right inf_le_left hn)

lemma const_zero {N : ℕ} (hN : 0 < N) {Γ : Subgroup SL(2, ℤ)} (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) {k : ℤ} (hk : 1 ≤ k) (f : ModularForm (Γ.map (SpecialLinearGroup.mapGL ℝ)) k) (c : ℂ) (hc : ∀ z, f z = c) : f = 0 := by
  let j : SL(2,ℤ) := ⟨!![1,0; (N : ℤ),1], by simp [Matrix.det_fin_two]⟩
  have hj : j ∈ Γ := hΓ (by rw [CongruenceSubgroup.Gamma_mem]; simp [j])
  have hjv : ((SpecialLinearGroup.mapGL ℝ) j).val = !![1,0;(N:ℝ),1] := by ext i l; fin_cases i <;> fin_cases l <;> change ((_:ℤ):ℝ) = _ <;> norm_num [j]
  have he := congrFun (f.slash_action_eq' _ (Subgroup.mem_map_of_mem _ hj)) UpperHalfPlane.I
  rw [ModularForm.slash_def] at he
  simp [hc, σ, denom, hjv, Matrix.det_fin_two] at he
  by_cases h : c = 0
  · ext z; simp [hc, h]
  have H : ((N:ℂ)*Complex.I+1)^k = 1 := by simpa [h] using he
  have H' := congrArg norm H
  rw [norm_zpow, norm_one] at H'
  have hh : 1 < ‖(N:ℂ)*Complex.I+1‖ := by
    have hs := Complex.sq_norm ((N:ℂ)*Complex.I+1)
    simp [Complex.normSq_apply] at hs
    have : 0 < (N:ℝ) := by exact_mod_cast hN
    nlinarith [norm_nonneg ((N:ℂ)*Complex.I+1)]
  exact False.elim ((one_lt_zpow₀ hh (by omega : 0 < k)).ne' H')

lemma const_of_scale {A : GL (Fin 2) ℝ} (hA : ∀ z : ℍ, (A • z).im = 2*z.im) (f : ℍ → ℂ) {c : ℂ} (hc : Tendsto f atImInfty (𝓝 c)) (he : ∀ z, f (A • z) = f z) (z : ℍ) : f z = c := by
  have hf (n : ℕ) : f (A^n • z) = f z := by induction n with | zero => simp | succ n ih => simpa [pow_succ', mul_smul, he] using ih
  have hi (n : ℕ) : (A^n • z).im = 2^n*z.im := by induction n with | zero => simp | succ n ih => simp [pow_succ', mul_smul, hA, ih, mul_assoc]
  have ht : Tendsto (fun n : ℕ => A^n • z) atTop atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    simp only [Function.comp_def, hi]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const z.im_pos
  simpa only [Function.comp_def, hf, tendsto_const_nhds_iff] using hc.comp ht

lemma decay {w : ℝ} (hw : 0 < w) {n m : ℕ} (hm : (m:ℝ)*w ≤ n) : (fun τ : ℍ => ‖qParam w (τ:ℂ)‖^n) =O[atImInfty] fun τ : ℍ => ‖qParam 1 (τ:ℂ)‖^m := by
  apply IsBigO.of_bound 1 (.of_forall fun τ => ?_)
  simp only [one_mul, norm_qParam, ← Real.exp_nat_mul, div_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, mul_div_assoc', div_le_iff₀ hw]
  change (n:ℝ)*(-2*Real.pi*τ.im) ≤ (m:ℝ)*(-2*Real.pi*τ.im)*w
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg Real.pi_pos.le τ.im_pos.le)]

lemma scale_diff {A : GL (Fin 2) ℝ} (hA : ∀ z : ℍ, (A • z).im = 2*z.im) (f : ℍ → ℂ) {c : ℂ} {n : ℕ}
    (hf : (fun z => f z - c) =O[atImInfty] fun τ : ℍ => ‖qParam 1 (τ:ℂ)‖^n) :
    (fun z => f z - f (A • z)) =O[atImInfty] fun τ : ℍ => ‖qParam 1 (τ:ℂ)‖^n := by
  have ht : Tendsto (fun z : ℍ => A • z) atImInfty atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    simp only [Function.comp_def, hA]
    exact (tendsto_comap : Tendsto im (comap im atTop) atTop).const_mul_atTop (by norm_num)
  have hq : (fun τ : ℍ => ‖qParam 1 (↑(A • τ : ℍ):ℂ)‖^n) =O[atImInfty] fun τ : ℍ => ‖qParam 1 (τ:ℂ)‖^n := by
    apply IsBigO.of_bound 1 (.of_forall fun τ => ?_)
    simp only [one_mul, norm_qParam, div_one, ← Real.exp_nat_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    change (n:ℝ)*(-2*Real.pi*(A • τ).im) ≤ (n:ℝ)*(-2*Real.pi*τ.im)
    rw [hA]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_nonneg Real.pi_pos.le τ.im_pos.le)]
  simpa [Function.comp_def] using hf.sub ((hf.comp_tendsto ht).trans hq)

def res {G H : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (hle : H ≤ G) (f : ModularForm G k) : ModularForm H k where
  toFun := f
  slash_action_eq' g hg := f.slash_action_eq' g (hle hg)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono hle)

lemma computable_bound (C : ℕ) : Computable₂ (fun k d : ℕ => (k*(d*(d*C))+1)*d) := by
  apply Primrec₂.to_comp
  repeat first | apply Primrec.nat_mul.comp₂ | apply Primrec.nat_add.comp₂ | exact Primrec.fst | exact Primrec.snd | apply Primrec.const

end HeckeGap
open HeckeGap

theorem OMA.solution : type_of% @OMA.S_mo_42815.main := by
  obtain ⟨D,hD⟩ := matrix_exists
  let A := GeneralLinearGroup.map (Rat.castHom ℝ) D
  let a := ConjAct.toConjAct A⁻¹
  let C := (a • (𝒮ℒ)).relIndex 𝒮ℒ
  refine ⟨_, computable_bound C, ?_⟩
  intro Γ ⟨N,hN,hNΓ⟩ k hk G f hf
  have : NeZero N := ⟨hN.ne'⟩
  have : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hNΓ
  have : G.IsArithmetic := inferInstanceAs ((Γ.map _).IsArithmetic)
  let H := G ⊓ a • G
  have : (a • G).IsArithmetic := by simpa only [a,A,map_inv] using Subgroup.IsArithmetic.conj G D⁻¹
  have : H.IsArithmetic := inferInstanceAs ((G ⊓ a • G).IsArithmetic)
  let F : ModularForm H k := ((2:ℝ)^(k-1)) • res (show H ≤ G from inf_le_left) f - res inf_le_right (ModularForm.translate f A)
  have he (z : ℍ) : F z = ((2:ℂ)^(k-1))*(f z - f (A • z)) := by
    change ((2:ℝ)^(k-1)) • f z - (⇑f ∣[k] A) z = _
    rw [slash_scale (A := A) hD]
    simp [Complex.real_smul, mul_sub]
  let m := k.toNat * (Γ.index*(Γ.index*C)) + 1
  have hw := G.strictWidthInfty_pos
  have hp := G.strictWidthInfty_mem_strictPeriods
  let c := UpperHalfPlane.cuspFunction G.strictWidthInfty ⇑f 0
  have hgap := qgap f hw hp (m*Γ.index) hf
  have heff : (m:ℝ) * G.strictWidthInfty ≤ ((m*Γ.index+1:ℕ):ℝ) := by
    push_cast
    exact le_trans (mul_le_mul_of_nonneg_left (width_le Γ) (Nat.cast_nonneg m)) (by linarith)
  have hdiff := scale_diff (im_scale hD) (⇑f) (hgap.trans (decay hw heff))
  have hF : ⇑F =O[atImInfty] fun τ : ℍ => ‖qParam 1 (τ:ℂ)‖^m := by
    simpa only [show ⇑F = _ from funext he] using hdiff.const_mul_left ((2:ℂ)^(k-1))
  have hzero : ModularForm.norm 𝒮ℒ F = 0 := by
    apply sturm _ m _ ((normO F).trans hF)
    change (k * (H.relIndex 𝒮ℒ : ℤ)).toNat / 12 < m
    rw [Int.toNat_mul (by omega) (by positivity), Int.toNat_natCast]
    exact Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left k.toNat (level_index Γ a)))
  have hfz := (ModularForm.norm_eq_zero_iff 𝒮ℒ F).mp hzero
  apply const_zero hN hNΓ hk f c
  apply const_of_scale (im_scale hD)
  · have hh := (ModularFormClass.analyticAt_cuspFunction_zero f hw hp).continuousAt.tendsto.comp (qParam_tendsto_atImInfty hw)
    simpa [Function.comp_def, SlashInvariantFormClass.eq_cuspFunction f _ hp hw.ne', c] using hh
  · intro z
    have hz := congrFun hfz z
    change F z = 0 at hz
    rw [he] at hz
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (zpow_ne_zero _ (by norm_num)))).symm