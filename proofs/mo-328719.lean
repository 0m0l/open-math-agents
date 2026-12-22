import OMAStatements.S_mo_328719

open MeasureTheory OMA.S_mo_328719

open Measure LinearMap Real Filter

namespace OMA.P_mo_328719

private abbrev L1 := lp (fun _ : ℕ => ℝ) 1

private lemma L1_summable_norm (x : L1) : Summable (fun n : ℕ => ‖x n‖) := by
  have h := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)
  simpa using h

private lemma L1_summable (x : L1) : Summable (fun n : ℕ => x n) :=
  (L1_summable_norm x).of_norm

private lemma L1_norm_eq (x : L1) : ‖x‖ = ∑' n : ℕ, |x n| := by
  have h := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal) x
  simpa [norm_eq_abs] using h

private lemma memℓp_of_le_add {f : ℕ → ℝ} (x y : L1)
    (h : ∀ n, ‖f n‖ ≤ ‖x n‖ + ‖y n‖) : Memℓp f 1 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  have hs :=
    (L1_summable_norm x).add (L1_summable_norm y)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  simpa using h n

private instance instLatticeL1 : Lattice L1 where
  le x y := ∀ n : ℕ, x n ≤ y n
  le_refl x n := le_refl (x n)
  le_trans _ _ _ hxy hyz n := le_trans (hxy n) (hyz n)
  le_antisymm _ _ hxy hyx := Subtype.ext (funext fun n => le_antisymm (hxy n) (hyx n))
  sup x y := ⟨fun n => max (x n) (y n), memℓp_of_le_add x y fun n => by
    simp only [norm_eq_abs]
    rcases max_choice (x n) (y n) with h | h <;> rw [h] <;> linarith [abs_nonneg (x n), abs_nonneg (y n)]⟩
  le_sup_left x y n := le_max_left (x n) (y n)
  le_sup_right x y n := le_max_right (x n) (y n)
  sup_le _ _ _ hxz hyz n := max_le (hxz n) (hyz n)
  inf x y := ⟨fun n => min (x n) (y n), memℓp_of_le_add x y fun n => by
    simp only [norm_eq_abs]
    rcases min_choice (x n) (y n) with h | h <;> rw [h] <;> linarith [abs_nonneg (x n), abs_nonneg (y n)]⟩
  inf_le_left x y n := min_le_left (x n) (y n)
  inf_le_right x y n := min_le_right (x n) (y n)
  le_inf _ _ _ hzx hzy n := le_min (hzx n) (hzy n)

private lemma L1_abs_apply (x : L1) (n : ℕ) : (|x| : L1) n = |x n| := by
  change max (x n) (-x n) = |x n|
  rfl

private instance instIsOrderedAddMonoidL1 : IsOrderedAddMonoid L1 where
  add_le_add_left x y hxy z n := by
    change x n + z n ≤ y n + z n
    linarith [hxy n]

private instance instIsOrderedModuleL1 : IsOrderedModule ℝ L1 where
  smul_le_smul_of_nonneg_left c hc x y hxy n := by
    change c * x n ≤ c * y n
    exact mul_le_mul_of_nonneg_left (hxy n) hc
  smul_le_smul_of_nonneg_right x hx c d hcd n := by
    change c * x n ≤ d * x n
    exact mul_le_mul_of_nonneg_right hcd (hx n)

private instance instHasSolidNormL1 : HasSolidNorm L1 where
  solid x y hxy := by
    rw [L1_norm_eq x, L1_norm_eq y]
    refine Summable.tsum_le_tsum (fun n => ?_) ?_ ?_
    · have := hxy n
      rwa [L1_abs_apply, L1_abs_apply] at this
    · simpa [norm_eq_abs] using L1_summable_norm x
    · simpa [norm_eq_abs] using L1_summable_norm y

private noncomputable def sumFunctional : StrongDual ℝ L1 :=
  mkContinuous
    { toFun := fun x => ∑' n : ℕ, x n
      map_add' := fun x y => (L1_summable x).tsum_add (L1_summable y)
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        exact tsum_mul_left }
    1
    (fun x => by
      simp only [coe_mk, one_mul, norm_eq_abs, L1_norm_eq x]
      calc |∑' n : ℕ, x n| = ‖∑' n : ℕ, x n‖ := (norm_eq_abs _).symm
        _ ≤ ∑' n : ℕ, ‖x n‖ := norm_tsum_le_tsum_norm (L1_summable_norm x)
        _ = ∑' n : ℕ, |x n| := by simp [norm_eq_abs])

private noncomputable def sumWeak : posBall L1 :=
  ⟨WeakDual.toStrongDual.symm sumFunctional, by
    refine ⟨?_, ?_⟩
    · simp only [LinearEquiv.apply_symm_apply]
      exact mkContinuous_norm_le _ zero_le_one _
    · intro x hx
      change 0 ≤ ∑' n : ℕ, x n
      exact tsum_nonneg (fun n => hx n)⟩

private lemma dirac_regular : (dirac sumWeak).Regular := by
  have : IsFiniteMeasureOnCompacts (dirac sumWeak) :=
    ⟨fun K _ => measure_lt_top (dirac sumWeak) K⟩
  have : (dirac sumWeak).OuterRegular := by
    refine ⟨fun A hA r hr => ?_⟩
    by_cases hmem : sumWeak ∈ A
    · refine ⟨Set.univ, Set.subset_univ A, isOpen_univ, ?_⟩
      have h1 : dirac sumWeak A = 1 := by
        rw [dirac_apply' _ hA]; simp [hmem]
      have h2 : dirac sumWeak Set.univ = 1 := by simp
      rw [h2]; rwa [h1] at hr
    · refine ⟨{sumWeak}ᶜ, Set.subset_compl_singleton_iff.mpr hmem, isOpen_compl_singleton, ?_⟩
      have h0 : dirac sumWeak ({sumWeak}ᶜ) = 0 := by
        rw [dirac_apply' _ (MeasurableSet.compl (measurableSet_singleton _))]
        simp
      rw [h0]
      exact pos_of_gt hr
  refine ⟨fun U hU r hr => ?_⟩
  by_cases hmem : sumWeak ∈ U
  · refine ⟨{sumWeak}, Set.singleton_subset_iff.mpr hmem, isCompact_singleton, ?_⟩
    have h1 : dirac sumWeak U = 1 := by
      rw [dirac_apply' _ hU.measurableSet]; simp [hmem]
    have h2 : dirac sumWeak {sumWeak} = 1 := by simp
    rw [h2]; rwa [h1] at hr
  · exfalso
    have h0 : dirac sumWeak U = 0 := by
      rw [dirac_apply' _ hU.measurableSet]
      simp [hmem]
    rw [h0] at hr
    exact not_lt_zero hr

private lemma norm_eq_tripleNorm (x : L1) :
    ‖(LinearMap.id : L1 →ₗ[ℝ] L1) x‖ = tripleNorm L1 (dirac sumWeak) 2 x := by
  simp only [id_coe, id_eq, tripleNorm]
  rw [integral_dirac]
  have hval : sumWeak.1 |x| = ‖x‖ := by
    change ∑' n : ℕ, (|x| : L1) n = ‖x‖
    simp only [L1_abs_apply, L1_norm_eq]
  rw [hval, ← rpow_mul (norm_nonneg x)]
  norm_num

private noncomputable def eVec (n : ℕ) : L1 := lp.single 1 n (1 : ℝ)

private lemma eVec_norm (n : ℕ) : ‖eVec n‖ = 1 := by
  simp [eVec, lp.norm_single]

private noncomputable def coordFunctional (k : ℕ) : StrongDual ℝ L1 :=
  mkContinuous
    { toFun := fun x => x k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (1 : ENNReal) ≠ 0) x k)

private lemma not_reflexive_L1 : ¬ Reflexive L1 := by
  intro hrefl
  let S : Subspace ℝ (StrongDual ℝ L1) :=
    { carrier := {f | ∃ L : ℝ, Tendsto (fun n => f (eVec n)) atTop (nhds L)}
      add_mem' := fun {f g} ⟨Lf, hf⟩ ⟨Lg, hg⟩ => ⟨Lf + Lg, hf.add hg⟩
      zero_mem' := ⟨0, tendsto_const_nhds⟩
      smul_mem' := fun c {f} ⟨Lf, hf⟩ => ⟨c * Lf, hf.const_mul c⟩ }
  let φ_lin : S →ₗ[ℝ] ℝ :=
    { toFun := fun f => limUnder atTop (fun n => f.1 (eVec n))
      map_add' := fun f g => by
        obtain ⟨Lf, hf⟩ := f.2
        obtain ⟨Lg, hg⟩ := g.2
        have hfg : Tendsto (fun n => (f + g).1 (eVec n)) atTop (nhds (Lf + Lg)) := hf.add hg
        rw [hfg.limUnder_eq, hf.limUnder_eq, hg.limUnder_eq]
      map_smul' := fun c f => by
        obtain ⟨Lf, hf⟩ := f.2
        have hcf : Tendsto (fun n => (c • f).1 (eVec n)) atTop (nhds (c * Lf)) := hf.const_mul c
        simp only [RingHom.id_apply]
        rw [hcf.limUnder_eq, hf.limUnder_eq, smul_eq_mul] }
  let φ : StrongDual ℝ S :=
    mkContinuous φ_lin 1 (fun (f : S) => by
      obtain ⟨L, hL⟩ := f.2
      change ‖limUnder atTop (fun n => f.1 (eVec n))‖ ≤ 1 * ‖f‖
      rw [one_mul, hL.limUnder_eq]
      have hbd : ∀ n, ‖f.1 (eVec n)‖ ≤ ‖f‖ := fun n => by
        calc ‖f.1 (eVec n)‖ ≤ ‖f.1‖ * ‖eVec n‖ := f.1.le_opNorm (eVec n)
          _ = ‖f‖ := by rw [eVec_norm, mul_one]; rfl
      exact le_of_tendsto hL.norm (Eventually.of_forall hbd))
  obtain ⟨Ψ, hΨ_ext, -⟩ := exists_extension_norm_eq S φ
  obtain ⟨x, hx⟩ := hrefl Ψ
  have hx_zero : ∀ k : ℕ, x k = 0 := by
    intro k
    have ht : Tendsto (fun n => coordFunctional k (eVec n)) atTop (nhds 0) :=
      tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn => by
        change (eVec n) k = 0
        simp [eVec, lp.single_apply, show k ≠ n by omega]
    have hck_mem : coordFunctional k ∈ S := ⟨0, ht⟩
    have h1 := congrArg (fun g : StrongDual ℝ (StrongDual ℝ L1) => g (coordFunctional k)) hx
    have hΨk : Ψ (coordFunctional k) = 0 :=
      (hΨ_ext ⟨coordFunctional k, hck_mem⟩).trans ht.limUnder_eq
    rw [hΨk] at h1
    exact h1
  have hx0 : x = 0 := Subtype.ext (funext hx_zero)
  have ht_sum : Tendsto (fun n => sumFunctional (eVec n)) atTop (nhds 1) := by
    have hconst : (fun n => sumFunctional (eVec n)) = fun _ => (1 : ℝ) := by
      ext n
      change ∑' m : ℕ, (eVec n) m = 1
      have hfn : (fun m : ℕ => (eVec n) m) = fun m => if m = n then (1 : ℝ) else 0 := by
        ext m; simp [eVec, lp.single_apply, Pi.single_apply]
      rw [hfn, tsum_ite_eq]
    rw [hconst]
    exact tendsto_const_nhds
  have hsum_mem : sumFunctional ∈ S := ⟨1, ht_sum⟩
  have h2 := congrArg (fun g : StrongDual ℝ (StrongDual ℝ L1) => g sumFunctional) hx
  rw [hx0, map_zero] at h2
  change (0 : ℝ) = Ψ sumFunctional at h2
  have hΨs : Ψ sumFunctional = 1 := (hΨ_ext ⟨sumFunctional, hsum_mem⟩).trans ht_sum.limUnder_eq
  rw [hΨs] at h2
  norm_num at h2

end OMA.P_mo_328719

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328719.main) := by
  intro hmain
  have : (dirac OMA.P_mo_328719.sumWeak).Regular := OMA.P_mo_328719.dirac_regular
  exact OMA.P_mo_328719.not_reflexive_L1
    (hmain OMA.P_mo_328719.L1 (dirac OMA.P_mo_328719.sumWeak) 2 (by norm_num)
      OMA.P_mo_328719.L1 LinearMap.id OMA.P_mo_328719.norm_eq_tripleNorm denseRange_id)
