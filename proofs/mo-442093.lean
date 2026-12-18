import OMAStatements.S_mo_442093

namespace OMA.Count442093
open OMA.S_mo_442093 Filter
open scoped TensorProduct Topology

noncomputable instance myFactorsGroup (i : Bool) : NormedAddCommGroup (Factors i) := by
  cases i
  · exact (inferInstance : NormedAddCommGroup C0)
  · exact (inferInstance : NormedAddCommGroup L1)

noncomputable instance myFactorsSpace (i : Bool) : NormedSpace ℝ (Factors i) := by
  cases i
  · exact (inferInstance : NormedSpace ℝ C0)
  · exact (inferInstance : NormedSpace ℝ L1)

abbrev TT := PiTensorProduct ℝ Factors
noncomputable abbrev XX := UniformSpace.Completion TT
noncomputable abbrev YY := lp (fun _ : ℕ => C0) 1

lemma count_def : tensorClassCount = Cardinal.mk (Quotient (quotientIsometrySetoid XX)) := by rfl

lemma sumNorm {E : Type} [NormedAddCommGroup E] (x : lp (fun _ : ℕ => E) 1) :
    HasSum (fun n => ‖x n‖) ‖x‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) x

noncomputable def outer (x : C0) (y : L1) : YY :=
  ⟨fun n => y n • x, by
    apply memℓp_gen
    simpa [norm_smul] using ((sumNorm y).mul_right ‖x‖).summable⟩

lemma norm_outer (x : C0) (y : L1) : ‖outer x y‖ = ‖x‖ * ‖y‖ := by
  rw [mul_comm]
  apply (sumNorm (outer x y)).unique
  simpa [outer, norm_smul] using (sumNorm y).mul_right ‖x‖

noncomputable def outerM : MultilinearMap ℝ Factors YY where
  toFun m := outer (m false) (m true)
  map_update_add' m i x y := by
    cases i <;> apply lp.ext <;> funext n <;>
      simp only [Function.update_self, Function.update_of_ne (by simp : false ≠ true), Function.update_of_ne (by simp : true ≠ false), lp.coeFn_add]
    · exact smul_add ((m true : L1) n) (x : C0) (y : C0)
    · exact add_smul ((x : L1) n) ((y : L1) n) (m false : C0)
  map_update_smul' m i c x := by
    cases i <;> apply lp.ext <;> funext n <;>
      simp [outer, lp.coeFn_smul, smul_smul, mul_comm, Function.update_of_ne]

lemma outerM_bound (m : (i : Bool) → Factors i) : ‖outerM m‖ ≤ 1 * ∏ i, ‖m i‖ := by
  change ‖outer (m false) (m true)‖ ≤ _
  rw [norm_outer]
  simp [mul_comm]

noncomputable def outerC : ContinuousMultilinearMap ℝ Factors YY := outerM.mkContinuous 1 outerM_bound
noncomputable def forwardT : TT →L[ℝ] YY := PiTensorProduct.liftEquiv ℝ Factors YY outerC

lemma forwardT_apply (m : (i : Bool) → Factors i) :
    forwardT (PiTensorProduct.tprod ℝ m) = outer (m false) (m true) := by
  simp [forwardT, outerC, outerM]

lemma forwardT_bound (w : TT) : ‖forwardT w‖ ≤ ‖w‖ := by
  calc
    _ ≤ ‖outerC‖ * ‖w‖ := PiTensorProduct.norm_eval_le_projectiveSeminorm _ _
    _ ≤ _ := by
      have h : ‖outerC‖ ≤ 1 := ContinuousMultilinearMap.opNorm_le_bound zero_le_one outerM_bound
      simpa using mul_le_mul_of_nonneg_right h (norm_nonneg w)

noncomputable def forwardX : XX →L[ℝ] YY := forwardT.fromCompletion

lemma forwardX_apply (w : TT) : forwardX (w : XX) = forwardT w := by simp [forwardX]

lemma forwardX_bound (w : XX) : ‖forwardX w‖ ≤ ‖w‖ := by
  induction w using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (continuous_norm.comp forwardX.continuous) continuous_norm
  | ih x => simpa [forwardX_apply] using forwardT_bound x

noncomputable def pairF (x : C0) (y : L1) (i : Bool) : Factors i :=
  match i with
  | false => x
  | true => y

noncomputable def pureT (x : C0) (y : L1) : TT := PiTensorProduct.tprod ℝ (pairF x y)

lemma pureT_bound (x : C0) (y : L1) : ‖pureT x y‖ ≤ ‖y‖ * ‖x‖ := by
  have h := PiTensorProduct.projectiveSeminorm_tprod_le (𝕜 := ℝ) (pairF x y)
  convert h using 1
  · rfl
  · rw [Fintype.prod_bool]
    rfl

noncomputable def pureX (x : C0) (y : L1) : XX := (pureT x y : XX)

lemma pureX_bound (x : C0) (y : L1) : ‖pureX x y‖ ≤ ‖y‖ * ‖x‖ := by
  simpa [pureX] using pureT_bound x y

lemma pureT_y_add (x : C0) (y z : L1) : pureT x (y + z) = pureT x y + pureT x z := by
  have h (w : L1) : Function.update (pairF x y) true w = pairF x w := by funext i; cases i <;> simp [pairF, Function.update_of_ne]
  simpa only [h, pureT] using (PiTensorProduct.tprod ℝ : MultilinearMap ℝ Factors TT).map_update_add (pairF x y) true y z

lemma pureT_y_smul (x : C0) (r : ℝ) (y : L1) : pureT x (r • y) = r • pureT x y := by
  have h (w : L1) : Function.update (pairF x y) true w = pairF x w := by funext i; cases i <;> simp [pairF, Function.update_of_ne]
  simpa only [h, pureT] using (PiTensorProduct.tprod ℝ : MultilinearMap ℝ Factors TT).map_update_smul (pairF x y) true r y

lemma pureT_x_add (x z : C0) (y : L1) : pureT (x + z) y = pureT x y + pureT z y := by
  have h (w : C0) : Function.update (pairF x y) false w = pairF w y := by funext i; cases i <;> simp [pairF, Function.update_of_ne]
  simpa only [h, pureT] using (PiTensorProduct.tprod ℝ : MultilinearMap ℝ Factors TT).map_update_add (pairF x y) false x z

lemma pureT_x_smul (x : C0) (r : ℝ) (y : L1) : pureT (r • x) y = r • pureT x y := by
  have h (w : C0) : Function.update (pairF x y) false w = pairF w y := by funext i; cases i <;> simp [pairF, Function.update_of_ne]
  simpa only [h, pureT] using (PiTensorProduct.tprod ℝ : MultilinearMap ℝ Factors TT).map_update_smul (pairF x y) false r x

noncomputable def pureR (x : C0) : L1 →L[ℝ] XX :=
  LinearMap.mkContinuous
    { toFun := pureX x
      map_add' := fun _ _ => by simp only [pureX, pureT_y_add, UniformSpace.Completion.coe_add]
      map_smul' := fun _ _ => by simp only [pureX, pureT_y_smul, UniformSpace.Completion.coe_smul, RingHom.id_apply] }
    ‖x‖ (fun y => by change ‖pureX x y‖ ≤ ‖x‖ * ‖y‖; simpa [mul_comm] using pureX_bound x y)

noncomputable def backX (w : YY) : XX := ∑' n, pureX (w n) (lp.single 1 n (1 : ℝ))

lemma backX_norm (w : YY) : ‖backX w‖ ≤ ‖w‖ := by
  apply tsum_of_norm_bounded (sumNorm w)
  intro n
  simpa [lp.norm_single] using pureX_bound (w n) (lp.single 1 n (1 : ℝ))

lemma backX_sum (w : YY) : Summable (fun n => pureX (w n) (lp.single 1 n (1 : ℝ))) := by
  apply (sumNorm w).summable.of_norm_bounded
  intro n
  simpa [lp.norm_single] using pureX_bound (w n) (lp.single 1 n (1 : ℝ))

noncomputable def backL : YY →L[ℝ] XX :=
  LinearMap.mkContinuous
    { toFun := backX
      map_add' := fun u v => by
        change (∑' n, pureX (u n + v n) (lp.single 1 n (1 : ℝ))) = backX u + backX v
        simpa only [backX, pureX, pureT_x_add, UniformSpace.Completion.coe_add] using
          (backX_sum u).tsum_add (backX_sum v)
      map_smul' := fun r u => by
        change (∑' n, pureX (r • u n) (lp.single 1 n (1 : ℝ))) = r • backX u
        simpa only [backX, pureX, pureT_x_smul, UniformSpace.Completion.coe_smul] using
          ((backX_sum u).hasSum.const_smul r).tsum_eq }
    1 (fun w => by change ‖backX w‖ ≤ 1 * ‖w‖; simpa using backX_norm w)

lemma forward_pure (x : C0) (y : L1) : forwardX (pureX x y) = outer x y := by
  rw [pureX, forwardX_apply, pureT, forwardT_apply]
  rfl

lemma forward_back (w : YY) : forwardX (backX w) = w := by
  have h := (backX_sum w).hasSum.map forwardX forwardX.continuous
  have h' := lp.hasSum_single (by simp : (1 : ENNReal) ≠ ⊤) w
  refine h.unique ?_
  convert h' using 1
  funext n
  change forwardX (pureX (w n) (lp.single 1 n (1 : ℝ))) = lp.single 1 n (w n)
  rw [forward_pure]
  apply lp.ext
  funext k
  by_cases hk : k = n
  · subst k; change (lp.single 1 n (1 : ℝ) : L1) n • w n = _; simp
  · change (lp.single 1 n (1 : ℝ) : L1) k • w n = _; simp [hk]

lemma back_outer (x : C0) (y : L1) : backX (outer x y) = pureX x y := by
  have h := (lp.hasSum_single (by simp : (1 : ENNReal) ≠ ⊤) y).map (pureR x) (pureR x).continuous
  change HasSum (fun n => pureR x (lp.single 1 n (y n))) (pureX x y) at h
  have h' : ∀ n : ℕ, pureR x (lp.single 1 n (y n)) = pureX ((outer x y) n) (lp.single 1 n (1 : ℝ)) := by
    intro n
    change pureX x (lp.single 1 n (y n)) = pureX (y n • x) (lp.single 1 n (1 : ℝ))
    have he : (lp.single 1 n (y n) : L1) = y n • (lp.single 1 n (1 : ℝ) : L1) := by rw [← lp.single_smul]; simp
    simp only [pureX, he, pureT_x_smul, pureT_y_smul]
  rw [funext h'] at h
  exact h.tsum_eq

lemma back_forward (w : XX) : backX (forwardX w) = w := by
  induction w using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (backL.continuous.comp forwardX.continuous) continuous_id
  | ih x =>
      induction x using PiTensorProduct.induction_on with
      | smul_tprod r m =>
          change backL (forwardX ((r • PiTensorProduct.tprod ℝ m : TT) : XX)) = _
          rw [UniformSpace.Completion.coe_smul, map_smul, map_smul]
          have hm : m = pairF (m false) (m true) := by funext i; cases i <;> rfl
          change r • backX (forwardX ((PiTensorProduct.tprod ℝ m : TT) : XX)) = _
          rw [forwardX_apply, forwardT_apply, back_outer, pureX, pureT, ← hm]
      | add u v hu hv =>
          change backL (forwardX ((u + v : TT) : XX)) = _
          rw [UniformSpace.Completion.coe_add, map_add, map_add]
          exact congrArg₂ (· + ·) hu hv

noncomputable def tensorIso : XX ≃ₗᵢ[ℝ] YY :=
  ⟨LinearEquiv.ofBijective forwardX.toLinearMap
      ⟨fun x y h => by
        change forwardX x = forwardX y at h
        simpa only [back_forward] using congrArg backX h,
       fun w => ⟨backX w, forward_back w⟩⟩,
    fun w => le_antisymm (forwardX_bound w) (back_forward w ▸ backX_norm (forwardX w))⟩

abbrev Param := Set.Ioo (0 : ℝ) 1

lemma c0le (f : C0) (i : ℕ) : |f i| ≤ ‖f‖ := f.toBCF.norm_coe_le_norm i
lemma c0norm (f : C0) {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |f i| ≤ a) : ‖f‖ ≤ a :=
  (BoundedContinuousFunction.norm_le ha).mpr h
lemma c0tend (f : C0) : Tendsto f atTop (𝓝 0) := by
  simpa [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using f.zero_at_infty'
noncomputable def c0mk (f : ℕ → ℝ) (h : Tendsto f atTop (𝓝 0)) : C0 where
  toFun := f
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by simpa [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using h
noncomputable def c0single (i : ℕ) (a : ℝ) : C0 :=
  c0mk (fun j => if j = i then a else 0) (by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with j hj
    simp [ne_of_gt hj])
@[simp] lemma c0single_apply (i j : ℕ) (a : ℝ) : c0single i a j = if j = i then a else 0 := rfl
lemma c0small (f : C0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, |f n| < ε := by
  simpa [Metric.mem_ball, Real.dist_eq] using (c0tend f).eventually (Metric.ball_mem_nhds (0:ℝ) hε)

noncomputable def row (x : YY) (i : ℕ) : C0 := x i
noncomputable def srow (i : ℕ) (x : C0) : YY := lp.single 1 i x
@[simp] lemma row_zero (i : ℕ) : row 0 i = 0 := rfl
@[simp] lemma row_add (u v : YY) (i : ℕ) : row (u + v) i = row u i + row v i := rfl
@[simp] lemma row_sub (u v : YY) (i : ℕ) : row (u - v) i = row u i - row v i := rfl
@[simp] lemma row_srow (i : ℕ) (x : C0) : row (srow i x) i = x := lp.single_apply_self ..
lemma row_srow_ne {i j : ℕ} (h : j ≠ i) (x : C0) : row (srow i x) j = 0 := by
  change (lp.single 1 i x : YY) j = 0
  simp [h]
@[simp] lemma srow_add (i : ℕ) (x y : C0) : srow i (x+y) = srow i x + srow i y := lp.single_add ..
@[simp] lemma srow_sub (i : ℕ) (x y : C0) : srow i (x-y) = srow i x - srow i y := lp.single_sub ..
@[simp] lemma norm_srow (i : ℕ) (x : C0) : ‖srow i x‖ = ‖x‖ := lp.norm_single (by simp) ..
lemma row_le (x : YY) (n : ℕ) : ‖row x n‖ ≤ ‖x‖ := by
  simpa [row] using lp.norm_apply_le_norm (p := 1) (by simp) x n
lemma row_split (x : YY) (n : ℕ) : ‖x - srow n (row x n)‖ + ‖row x n‖ = ‖x‖ := by
  have h := lp.norm_compl_sum_single (p := 1) (by simp) x {n}
  simp at h
  change ‖x - srow n (row x n)‖ = ‖x‖ - ‖row x n‖ at h
  linarith
lemma row_modify (x : YY) (n : ℕ) (d : C0) :
    ‖x + srow n d‖ = ‖x - srow n (row x n)‖ + ‖row x n + d‖ := by
  rw [← row_split (x + srow n d) n]
  simp only [row_add, row_srow, srow_add]
  congr 1
  abel
lemma row_modify_sub (x : YY) (n : ℕ) (d : C0) :
    ‖x - srow n d‖ = ‖x - srow n (row x n)‖ + ‖row x n - d‖ := by
  have h : srow n (-d) = - srow n d := lp.single_neg ..
  simpa only [sub_eq_add_neg, h] using row_modify x n (-d)

lemma c0_smul_single (n : ℕ) (r : ℝ) : c0single n r = r • c0single n 1 := by
  apply ZeroAtInftyContinuousMap.ext
  intro i
  by_cases h : i = n <;> simp [h]

lemma c0_trunc_apply (x : C0) (N i : ℕ) :
    (∑ n ∈ Finset.range N, c0single n (x n)) i = if i < N then x i else 0 := by
  let ev : C0 →+ ℝ := ⟨⟨fun y => y i, rfl⟩, fun _ _ => rfl⟩
  change ev _ = _
  rw [map_sum]
  change (∑ n ∈ Finset.range N, c0single n (x n) i) = _
  simp [Finset.sum_ite_eq]

lemma c0_trunc (x : C0) : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, c0single n (x n)) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε/2 := by linarith
  obtain ⟨M,hM⟩ := eventually_atTop.mp (c0small x hε2)
  filter_upwards [eventually_ge_atTop M] with N hN
  rw [dist_eq_norm]
  refine (c0norm _ hε2.le (fun i => ?_)).trans_lt (by linarith)
  rw [ZeroAtInftyContinuousMap.sub_apply, c0_trunc_apply]
  split_ifs with hi
  · simp [hε2.le]
  · rw [zero_sub, abs_neg]
    exact (hM _ (hN.trans (le_of_not_gt hi))).le

lemma clm_ext_basis {f g : YY →L[ℝ] C0} (h : ∀ m n, f (srow m (c0single n 1)) = g (srow m (c0single n 1))) : f = g := by
  apply lp.ext_continuousLinearMap (by simp : (1 : ENNReal) ≠ ⊤)
  intro m
  let f' : C0 →L[ℝ] C0 := f.comp (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => C0) 1 m)
  let g' : C0 →L[ℝ] C0 := g.comp (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => C0) 1 m)
  change f' = g'
  ext x : 1
  have hf := (f'.continuous.tendsto x).comp (c0_trunc x)
  have hg := (g'.continuous.tendsto x).comp (c0_trunc x)
  apply tendsto_nhds_unique hf
  convert hg using 1
  funext N
  change f' (∑ n ∈ Finset.range N, c0single n (x n)) = g' (∑ n ∈ Finset.range N, c0single n (x n))
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [c0_smul_single n (x n), map_smul, map_smul, show f' (c0single n 1) = g' (c0single n 1) from h m n]

noncomputable def encode (f : YY →L[ℝ] C0) (m n i : ℕ) : ℝ := f (srow m (c0single n 1)) i

lemma encode_inj : Function.Injective encode := by
  intro f g he
  apply clm_ext_basis
  intro m n
  apply ZeroAtInftyContinuousMap.ext
  intro i
  exact congrFun (congrFun (congrFun he m) n) i

noncomputable abbrev Allowed (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {V : ClosedSubmodule ℝ E // Nonempty ((E ⧸ V.toSubmodule) ≃ₗᵢ[ℝ] C0)}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def qRep (V : Allowed E) : E →L[ℝ] C0 :=
  let q := Classical.choice V.2
  ((q.toLinearEquiv.toLinearMap).comp V.1.toSubmodule.mkQ).mkContinuous 1 (fun x => by
    change ‖q (Submodule.Quotient.mk x)‖ ≤ 1 * ‖x‖
    rw [q.norm_map, one_mul]
    exact Submodule.Quotient.norm_mk_le _ _)

lemma qRep_zero (V : Allowed E) (x : E) : qRep V x = 0 ↔ x ∈ V.1 := by
  let q := Classical.choice V.2
  change q (Submodule.Quotient.mk x) = 0 ↔ x ∈ V.1.toSubmodule
  rw [← map_zero q, q.injective.eq_iff]
  exact Submodule.Quotient.mk_eq_zero _

set_option maxHeartbeats 1000000 in
lemma upper_count (e : E ≃ₗᵢ[ℝ] YY) : Cardinal.mk (Quotient (quotientIsometrySetoid E)) ≤ Cardinal.continuum := by
  calc
    _ ≤ Cardinal.mk (Allowed E) := Cardinal.mk_le_of_surjective Quotient.mk_surjective
    _ ≤ Cardinal.mk (ℕ → ℕ → ℕ → ℝ) := by
      apply Cardinal.mk_le_of_injective (f := fun V => encode ((qRep V).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap))
      intro V W h
      have h' := encode_inj h
      apply Subtype.ext
      apply SetLike.ext
      intro x
      rw [← qRep_zero, ← qRep_zero]
      have hx := DFunLike.congr_fun h' (e x)
      simpa using congrArg (· = (0 : C0)) hx
    _ = _ := by simp [Cardinal.mk_real]
end

noncomputable def dataQ (t : ℝ) (x : C0) : ℕ → ℝ
  | 0 => (x 0 + t * x 1 - x 2) / (2 + t)
  | n + 1 => x (n + 3)

noncomputable def q0 (t : ℝ) (x : C0) : C0 :=
  c0mk (dataQ t x) (by
    apply ((c0tend x).comp (tendsto_add_atTop_nat 2)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ n => simp [dataQ, Nat.add_assoc])

@[simp] lemma q0_apply (t : ℝ) (x : C0) (i : ℕ) : q0 t x i = dataQ t x i := rfl

noncomputable def s0 (x : C0) : C0 :=
  c0mk (fun n => if n = 0 ∨ n = 1 then x 0 else if n = 2 then -x 0 else x (n-2)) (by
    have h : Tendsto (fun n : ℕ => n - 2) atTop atTop := tendsto_atTop.2 (fun b =>
      (eventually_ge_atTop (b + 2)).mono (fun n hn => by omega))
    apply ((c0tend x).comp h).congr'
    filter_upwards [eventually_ge_atTop 3] with n hn
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega])

@[simp] lemma s0_apply (x : C0) (n : ℕ) : s0 x n =
    if n = 0 ∨ n = 1 then x 0 else if n = 2 then -x 0 else x (n-2) := rfl

lemma s0bound (x : C0) : ‖s0 x‖ ≤ ‖x‖ := by
  apply c0norm _ (norm_nonneg _)
  intro n
  rw [s0_apply]
  split_ifs <;> simpa only [abs_neg] using c0le x _

lemma q0bound {t : ℝ} (ht : 0 ≤ t) (x : C0) : ‖q0 t x‖ ≤ ‖x‖ := by
  apply c0norm _ (norm_nonneg _)
  intro i
  cases i with
  | succ i => exact c0le x _
  | zero =>
      simp only [q0_apply, dataQ, abs_div, abs_of_pos (show 0 < 2 + t by linarith)]
      apply (div_le_iff₀ (show 0 < 2 + t by linarith)).2
      calc
        _ ≤ |x 0| + |t * x 1| + |x 2| := (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
        _ ≤ ‖x‖ + t * ‖x‖ + ‖x‖ := by
          rw [abs_mul, abs_of_nonneg ht]
          gcongr <;> apply c0le
        _ = _ := by ring

lemma q0s0 {t : ℝ} (ht : 0 ≤ t) (x : C0) : q0 t (s0 x) = x := by
  apply ZeroAtInftyContinuousMap.ext
  intro i
  cases i with
  | zero =>
      simp [dataQ]
      field_simp
      ring
  | succ i =>
      simp [dataQ, show i + 3 ≠ 1 by omega, show i + 3 ≠ 2 by omega]

noncomputable def qCLM {t : ℝ} (ht : 0 ≤ t) : C0 →L[ℝ] C0 :=
  LinearMap.mkContinuous
    { toFun := q0 t
      map_add' := fun x y => by
        apply ZeroAtInftyContinuousMap.ext
        intro i
        cases i <;> simp [dataQ, mul_add] <;> ring
      map_smul' := fun r x => by
        apply ZeroAtInftyContinuousMap.ext
        intro i
        cases i <;> simp [dataQ, smul_eq_mul] <;> ring }
    1 (fun x => by change ‖q0 t x‖ ≤ 1 * ‖x‖; simpa using q0bound ht x)

noncomputable def qY (t : Param) : YY →L[ℝ] C0 :=
  (qCLM t.2.1.le).comp (lp.evalCLM ℝ (fun _ : ℕ => C0) 1 0)

lemma qY_norm (t : Param) (x : YY) : ‖qY t x‖ ≤ ‖x‖ :=
  (q0bound t.2.1.le (row x 0)).trans (row_le x 0)

lemma qY_s (t : Param) (x : C0) : qY t (srow 0 (s0 x)) = x := by
  change q0 t (row (srow 0 (s0 x)) 0) = x
  rw [row_srow, q0s0 t.2.1.le]

def plane (t : ℝ) (x : C0) : Prop := x 2 = x 0 + t * x 1 ∧ ∀ i, 3 ≤ i → x i = 0

lemma qY_zero (t : Param) (x : YY) : qY t x = 0 ↔ plane t (row x 0) := by
  change q0 (t : ℝ) (row x 0) = 0 ↔ _
  have ht : (2 : ℝ) + t ≠ 0 := by linarith [t.2.1]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h' := congrArg (fun y : C0 => y 0) h
      simp only [q0_apply, dataQ, ZeroAtInftyContinuousMap.zero_apply, div_eq_zero_iff, ht, or_false] at h'
      linarith
    · intro i hi
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 3 := ⟨i - 3, by omega⟩
      exact congrArg (fun y : C0 => y (n+1)) h
  · intro h
    apply ZeroAtInftyContinuousMap.ext
    intro i
    cases i with
    | zero => simp [dataQ, h.1]
    | succ i => exact h.2 (i+3) (by omega)

noncomputable def kern {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E →L[ℝ] C0) : ClosedSubmodule ℝ E :=
  ⟨f.ker, f.isClosed_ker⟩

set_option maxHeartbeats 1000000 in
noncomputable def quotientIso {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] C0) (hf : ∀ x, ‖f x‖ ≤ ‖x‖)
    (s : C0 → E) (hs : ∀ x, f (s x) = x) (hn : ∀ x, ‖s x‖ ≤ ‖x‖) :
    (E ⧸ (kern f).toSubmodule) ≃ₗᵢ[ℝ] C0 := by
  let l : (E ⧸ (kern f).toSubmodule) →ₗ[ℝ] C0 := f.ker.liftQ f.toLinearMap le_rfl
  have hl (x : E) : l (Submodule.Quotient.mk x) = f x := rfl
  have hls (x : E) : (Submodule.Quotient.mk (s (f x)) : E ⧸ (kern f).toSubmodule) = Submodule.Quotient.mk x := by
    apply (Submodule.Quotient.eq _).mpr
    change f (s (f x) - x) = 0
    rw [map_sub, hs, sub_self]
  refine ⟨LinearEquiv.ofBijective l ⟨?_, ?_⟩, ?_⟩
  · intro x y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    intro h
    rw [hl, hl] at h
    rw [← hls x, ← hls y, h]
  · exact fun x => ⟨Submodule.Quotient.mk (s x), hs x⟩
  · intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change ‖f x‖ = ‖(Submodule.Quotient.mk x : E ⧸ (kern f).toSubmodule)‖
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨y, hy, hn'⟩ := Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk x : E ⧸ (kern f).toSubmodule) hε
      have hy' := congrArg l hy
      rw [hl, hl] at hy'
      rw [← hy']
      exact (hf y).trans hn'.le
    · calc
        _ = ‖(Submodule.Quotient.mk (s (f x)) : E ⧸ (kern f).toSubmodule)‖ := congrArg norm (hls x).symm
        _ ≤ ‖s (f x)‖ := Submodule.Quotient.norm_mk_le _ _
        _ ≤ _ := hn _

noncomputable abbrev K (t : Param) := (kern (qY t)).toSubmodule

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def qE (e : E ≃ₗᵢ[ℝ] YY) (t : Param) : E →L[ℝ] C0 :=
  (qY t).comp e.toContinuousLinearEquiv.toContinuousLinearMap

noncomputable def subE (e : E ≃ₗᵢ[ℝ] YY) (t : Param) : Allowed E := by
  refine ⟨kern (qE e t), ⟨quotientIso (qE e t) ?_ (fun x => e.symm (srow 0 (s0 x))) ?_ ?_⟩⟩
  · intro x
    exact (qY_norm t (e x)).trans_eq (e.norm_map x)
  · intro x
    change qY t (e (e.symm (srow 0 (s0 x)))) = x
    rw [e.apply_symm_apply, qY_s]
  · intro x
    simpa using s0bound x

noncomputable def kerIso (e : E ≃ₗᵢ[ℝ] YY) (t : Param) : ↥(subE e t).1.toSubmodule ≃ₗᵢ[ℝ] ↥(K t) where
  toFun x := ⟨e x, x.2⟩
  invFun y := ⟨e.symm y, by change qY t (e (e.symm y)) = 0; rw [e.apply_symm_apply]; exact y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_add' x y := Subtype.ext (map_add e (x : E) (y : E))
  map_smul' r x := Subtype.ext (map_smul e r (x : E))
  norm_map' x := e.norm_map (x : E)

noncomputable def classAt (e : E ≃ₗᵢ[ℝ] YY) (t : Param) : Quotient (quotientIsometrySetoid E) :=
  Quotient.mk _ (subE e t)

lemma lower_count (e : E ≃ₗᵢ[ℝ] YY)
    (h : ∀ {t u : Param}, (↥(K t) ≃ₗᵢ[ℝ] ↥(K u)) → t = u) :
    Cardinal.continuum ≤ Cardinal.mk (Quotient (quotientIsometrySetoid E)) := by
  rw [← Cardinal.mk_Ioo_real (show (0 : ℝ) < 1 by norm_num)]
  apply Cardinal.mk_le_of_injective (f := classAt e)
  intro t u htu
  obtain ⟨f⟩ := Quotient.exact htu
  exact h (((kerIso e t).symm.trans f).trans (kerIso e u))
end

noncomputable def vec3 (v : ℝ × ℝ × ℝ) : C0 :=
  c0mk (fun n => if n = 0 then v.1 else if n = 1 then v.2.1 else if n = 2 then v.2.2 else 0) (by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 3] with i hi
    simp [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega])
@[simp] lemma vec3_apply (v : ℝ × ℝ × ℝ) (i : ℕ) : vec3 v i =
    if i = 0 then v.1 else if i = 1 then v.2.1 else if i = 2 then v.2.2 else 0 := rfl

def saturation (x : C0) : Prop :=
    (|x 0| = 1 ∧ |x 1| = 1) ∨ (|x 0| = 1 ∧ |x 2| = 1) ∨ (|x 1| = 1 ∧ |x 2| = 1)

def Peak {E : Type} [NormedAddCommGroup E] (x : E) : Prop :=
  ‖x‖ ≤ 1 ∧ ∀ d : E, ‖x + d‖ ≤ 1 → ‖x - d‖ ≤ 1 → d = 0

def RowPeak (t : ℝ) (x : YY) : Prop :=
  ‖x‖ ≤ 1 ∧ ∀ d : YY, plane t (row d 0) → ‖x + d‖ ≤ 1 → ‖x - d‖ ≤ 1 → d = 0

lemma c0pert (x : C0) (i : ℕ) {a : ℝ} (h : |x i| + |a| ≤ ‖x‖) :
    ‖x + c0single i a‖ ≤ ‖x‖ ∧ ‖x - c0single i a‖ ≤ ‖x‖ := by
  constructor <;> apply c0norm _ (norm_nonneg _) <;> intro j
  · by_cases hj : j = i
    · subst j; simpa using (abs_add_le (x i) a).trans h
    · simpa [hj] using c0le x j
  · by_cases hj : j = i
    · subst j; simpa using (abs_sub (x i) a).trans h
    · simpa [hj] using c0le x j

lemma rowPeak_zero {t : ℝ} {x : YY} (hx : RowPeak t x) {i : ℕ} (hi : i ≠ 0) : row x i = 0 := by
  by_contra hne
  have hp : 0 < ‖row x i‖ / 2 := by positivity
  obtain ⟨j, hj⟩ := (c0small (row x i) hp).exists
  let a := ‖row x i‖ / 2
  let d := c0single j a
  have h : |row x i j| + |a| ≤ ‖row x i‖ := by
    rw [abs_of_pos hp]
    change |row x i j| + ‖row x i‖ / 2 ≤ ‖row x i‖
    linarith
  obtain ⟨h₁, h₂⟩ := c0pert (row x i) j h
  have hz : srow i d = 0 := hx.2 _ (by simp [row_srow_ne (Ne.symm hi), plane])
    (by rw [row_modify]; linarith [row_split x i, hx.1])
    (by rw [row_modify_sub]; linarith [row_split x i, hx.1])
  have hz' := congrArg (fun y : YY => row y i j) hz
  apply hp.ne'
  change a = 0
  change row (srow i d) i j = row 0 i j at hz'
  rw [row_srow, row_zero] at hz'
  change c0single j a j = 0 at hz'
  rw [c0single_apply, if_pos rfl] at hz'
  exact hz'

lemma rowPeak_single {t : ℝ} {x : YY} (hx : RowPeak t x) : x = srow 0 (row x 0) := by
  apply lp.ext
  funext i
  change row x i = row (srow 0 (row x 0)) i
  by_cases hi : i = 0
  · simp [hi]
  · rw [row_srow_ne hi, rowPeak_zero hx hi]

lemma force_coord {a b : ℝ} (h : |a| = 1) (hp : |a+b| ≤ 1) (hm : |a-b| ≤ 1) : b = 0 := by
  rw [abs_le] at hp hm
  rw [abs_eq (by norm_num : (0:ℝ) ≤ 1)] at h
  rcases h with h | h <;> linarith

lemma plane_eq_zero {t : ℝ} (ht : 0 < t) {d : C0} (hd : plane t d)
    (h : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 2 = 0) ∨ (d 1 = 0 ∧ d 2 = 0)) : d = 0 := by
  have h' := hd.1
  have hall : d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 := by
    rcases h with ⟨h₀,h₁⟩ | ⟨h₀,h₂⟩ | ⟨h₁,h₂⟩
    · refine ⟨h₀,h₁,?_⟩
      simp_all
    · refine ⟨h₀,?_,h₂⟩
      rw [h₀, h₂, zero_add, eq_comm, mul_eq_zero] at h'
      exact h'.resolve_left ht.ne'
    · refine ⟨?_,h₁,h₂⟩
      simp_all
  apply ZeroAtInftyContinuousMap.ext
  intro i
  rcases i with _ | _ | _ | i
  · exact hall.1
  · exact hall.2.1
  · exact hall.2.2
  · exact hd.2 _ (by omega)

lemma rowPeak_of_sat {t : ℝ} (ht : 0 < t) {x : C0} (hn : ‖x‖ ≤ 1) (hs : saturation x) :
    RowPeak t (srow 0 x) := by
  refine ⟨by simpa using hn, ?_⟩
  intro d hd hp hm
  have hh (i : ℕ) (hi : |x i| = 1) : row d 0 i = 0 := by
    apply force_coord hi
    · have h := (c0le (row (srow 0 x + d) 0) i).trans ((row_le _ _).trans hp)
      simpa using h
    · have h := (c0le (row (srow 0 x - d) 0) i).trans ((row_le _ _).trans hm)
      simpa using h
  have hrow : row d 0 = 0 := plane_eq_zero ht hd (by
    rcases hs with ⟨h₀,h₁⟩ | ⟨h₀,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨hh _ h₀, hh _ h₁⟩
    · exact Or.inr (Or.inl ⟨hh _ h₀, hh _ h₂⟩)
    · exact Or.inr (Or.inr ⟨hh _ h₁, hh _ h₂⟩))
  have hxl : 1 ≤ ‖x‖ := by
    rcases hs with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
    · simpa [h] using c0le x 0
    · simpa [h] using c0le x 0
    · simpa [h] using c0le x 1
  have eqx : row (srow 0 x + d) 0 = x := by simp [hrow]
  have hsplit := row_split (srow 0 x + d) 0
  rw [eqx] at hsplit
  have hdle : ‖d‖ ≤ 0 := by simpa using (show ‖srow 0 x + d - srow 0 x‖ ≤ 0 by linarith)
  exact norm_le_zero_iff.mp hdle

lemma plane_vec (t : ℝ) (v : ℝ × ℝ × ℝ) (h : v.2.2 = v.1 + t * v.2.1) : plane t (vec3 v) := by
  refine ⟨by simpa using h, ?_⟩
  intro i hi
  simp [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]

lemma vec_of_tail (x : C0) (h : ∀ i, 3 ≤ i → x i = 0) : vec3 (x 0,x 1,x 2) = x := by
  apply ZeroAtInftyContinuousMap.ext
  intro i
  rcases i with _ | _ | _ | i
  · simp
  · simp
  · simp
  · have hi : 3 ≤ i.succ.succ.succ := by omega
    simp [h _ hi, show i.succ.succ.succ ≠ 2 by omega]

lemma c0_comb_bounds {x d : C0} (h : ∀ i, |x i| + |d i| ≤ 1) : ‖x+d‖ ≤ 1 ∧ ‖x-d‖ ≤ 1 := by
  constructor <;> apply c0norm _ zero_le_one <;> intro i
  · exact (abs_add_le _ _).trans (h i)
  · exact (abs_sub _ _).trans (h i)

lemma triple_bump {t : ℝ} (ht : 0 < t) (ht' : t < 1) {x : C0}
    (hn : ‖x‖ ≤ 1) (hs : ¬ saturation x) :
    ∃ d : C0, plane t d ∧ d ≠ 0 ∧ ‖x+d‖ ≤ 1 ∧ ‖x-d‖ ≤ 1 := by
  have bnd (i : ℕ) := (c0le x i).trans hn
  have small {a b : ℝ} (ha : a < 1) (hb : b < 1) : ∃ e : ℝ, 0 < e ∧ a + e ≤ 1 ∧ b + e ≤ 1 := by
    refine ⟨min (1-a) (1-b), lt_min (by linarith) (by linarith), ?_, ?_⟩
    · linarith [min_le_left (1-a) (1-b)]
    · linarith [min_le_right (1-a) (1-b)]
  have geom {e : ℝ} (he : 0 < e) : |t*e| ≤ e := by
    rw [abs_of_nonneg (mul_nonneg ht.le he.le)]
    exact mul_le_of_le_one_left he.le ht'.le
  have mk (v : ℝ × ℝ × ℝ) (hv : v.2.2 = v.1 + t*v.2.1) (hz : vec3 v ≠ 0)
      (h0 : |x 0| + |v.1| ≤ 1) (h1 : |x 1| + |v.2.1| ≤ 1) (h2 : |x 2| + |v.2.2| ≤ 1) :
      ∃ d : C0, plane t d ∧ d ≠ 0 ∧ ‖x+d‖ ≤ 1 ∧ ‖x-d‖ ≤ 1 := by
    refine ⟨vec3 v, plane_vec _ _ hv, hz, c0_comb_bounds ?_⟩
    intro i
    simp only [vec3_apply]
    split_ifs with h h' h''
    · simpa [h] using h0
    · simpa [h'] using h1
    · simpa [h''] using h2
    · simpa using bnd i
  by_cases ha : |x 0| = 1
  · have hb := lt_of_le_of_ne (bnd 1) (fun h => hs (Or.inl ⟨ha,h⟩))
    have hc := lt_of_le_of_ne (bnd 2) (fun h => hs (Or.inr (Or.inl ⟨ha,h⟩)))
    obtain ⟨e,he,he1,he2⟩ := small hb hc
    apply mk (0,e,t*e) (by simp)
    · intro h
      exact he.ne' (by simpa using congrArg (fun z : C0 => z 1) h)
    · simp [ha]
    · simpa [abs_of_pos he] using he1
    · exact (add_le_add_right (geom he) _).trans he2
  · by_cases hb : |x 1| = 1
    · have hc := lt_of_le_of_ne (bnd 2) (fun h => hs (Or.inr (Or.inr ⟨hb,h⟩)))
      obtain ⟨e,he,he0,he2⟩ := small (lt_of_le_of_ne (bnd 0) ha) hc
      apply mk (e,0,e) (by simp)
      · intro h
        exact he.ne' (by simpa using congrArg (fun z : C0 => z 0) h)
      · simpa [abs_of_pos he] using he0
      · simp [hb]
      · simpa [abs_of_pos he] using he2
    · obtain ⟨e,he,he0,he1⟩ := small (lt_of_le_of_ne (bnd 0) ha) (lt_of_le_of_ne (bnd 1) hb)
      apply mk (-(t*e),e,0) (by simp)
      · intro h
        exact he.ne' (by simpa using congrArg (fun z : C0 => z 1) h)
      · simpa only [abs_neg] using (add_le_add_right (geom he) _).trans he0
      · simpa [abs_of_pos he] using he1
      · simpa using bnd 2

lemma hex_sat {t a b c : ℝ} (ht : 0 < t) (ht' : t < 1) (hc : c = a + t*b)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc' : |c| ≤ 1)
    (h : (|a| = 1 ∧ |b| = 1) ∨ (|a| = 1 ∧ |c| = 1) ∨ (|b| = 1 ∧ |c| = 1)) :
    (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = -1 ∧ c = 1-t) ∨
      (a = 1-t ∧ b = 1 ∧ c = 1) ∨ (a = -1 ∧ b = 0 ∧ c = -1) ∨
      (a = -1 ∧ b = 1 ∧ c = t-1) ∨ (a = t-1 ∧ b = -1 ∧ c = -1) := by
  rw [abs_le] at ha hb hc'
  simp only [abs_eq (by norm_num : (0:ℝ) ≤ 1)] at h
  rcases h with ⟨h₁ | h₁, h₂ | h₂⟩ | ⟨h₁ | h₁, h₂ | h₂⟩ | ⟨h₁ | h₁, h₂ | h₂⟩ <;>
    subst_vars <;> try (exfalso; nlinarith)
  all_goals
    first
    | exact Or.inl ⟨by linarith, by nlinarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith, by nlinarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by nlinarith, by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by nlinarith, by linarith⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by nlinarith⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by nlinarith, by linarith, by linarith⟩))))

noncomputable def vertex (t : ℝ) (i : Fin 6) : ℝ × ℝ × ℝ :=
  match i.val with
  | 0 => (1,0,1)
  | 1 => (1,-1,1-t)
  | 2 => (1-t,1,1)
  | 3 => (-1,0,-1)
  | 4 => (-1,1,t-1)
  | _ => (t-1,-1,-1)

noncomputable def hd (v w : ℝ × ℝ × ℝ) : ℝ :=
  max |v.1 - w.1| (max |v.2.1 - w.2.1| |v.2.2 - w.2.2|)

lemma vec_dist (v w : ℝ × ℝ × ℝ) : ‖vec3 v - vec3 w‖ = hd v w := by
  apply le_antisymm
  · apply c0norm _ (le_trans (abs_nonneg _) (le_max_left ..))
    intro i
    rw [ZeroAtInftyContinuousMap.sub_apply]
    simp only [vec3_apply]
    split_ifs
    · exact le_max_left ..
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact (le_max_right ..).trans (le_max_right ..)
    · simpa using (show 0 ≤ hd v w from (abs_nonneg _).trans (le_max_left ..))
  · apply max_le
    · simpa using c0le (vec3 v - vec3 w) 0
    · apply max_le
      · simpa using c0le (vec3 v - vec3 w) 1
      · simpa using c0le (vec3 v - vec3 w) 2

lemma vertex_n (t : Param) (i : Fin 6) : ‖vec3 (vertex t i)‖ ≤ 1 := by
  have ht := t.2.1
  have ht' := t.2.2
  apply c0norm _ zero_le_one
  intro n
  simp only [vec3_apply]
  split_ifs
  all_goals fin_cases i <;> norm_num [vertex] <;> rw [abs_le] <;> constructor <;> linarith

lemma vertex_sat (t : ℝ) (i : Fin 6) : saturation (vec3 (vertex t i)) := by
  fin_cases i <;> norm_num [saturation, vertex]

lemma vertex_plane (t : ℝ) (i : Fin 6) : plane t (vec3 (vertex t i)) := by
  apply plane_vec
  fin_cases i <;> norm_num [vertex] <;> ring

set_option maxHeartbeats 4000000 in
lemma hex_distance {t : ℝ} (ht : 0 < t) (ht' : t < 1) (i j : Fin 6)
    (h : 1 < hd (vertex t i) (vertex t j)) (h' : hd (vertex t i) (vertex t j) < 2) :
    hd (vertex t i) (vertex t j) = 2 - t := by
  fin_cases i <;> fin_cases j <;>
    norm_num [hd, vertex] at h <;> norm_num [hd, vertex] at h' <;>
    norm_num [hd, vertex] <;> grind [abs_eq_max_neg]

lemma hex_distance_ex {t : ℝ} (ht' : t < 1) : hd (vertex t 2) (vertex t 4) = 2-t := by
  norm_num [hd, vertex]
  grind [abs_eq_max_neg]

lemma rowPeak_vertex {t : Param} {x : YY} (hx : RowPeak t x) (hp : plane t (row x 0)) :
    ∃ i : Fin 6, x = srow 0 (vec3 (vertex t i)) := by
  let y := row x 0
  have eq : x = srow 0 y := rowPeak_single hx
  have hy : RowPeak t (srow 0 y) := eq ▸ hx
  have hn : ‖y‖ ≤ 1 := (row_le x 0).trans hx.1
  have hs : saturation y := by
    by_contra h
    obtain ⟨d,hd,hne,hp,hm⟩ := triple_bump t.2.1 t.2.2 hn h
    have hd0 := hy.2 (srow 0 d) (by simpa using hd)
      (by rwa [← srow_add, norm_srow]) (by rwa [← srow_sub, norm_srow])
    exact hne (by simpa using congrArg (fun w : YY => row w 0) hd0)
  have bnd (i : ℕ) := (c0le y i).trans hn
  have hh := hex_sat t.2.1 t.2.2 hp.1 (bnd 0) (bnd 1) (bnd 2) hs
  have ex : ∃ i : Fin 6, (y 0,y 1,y 2) = vertex t i := by
    rcases hh with h | h | h | h | h | h
    · exact ⟨0, by norm_num [vertex]; exact h⟩
    · exact ⟨1, by norm_num [vertex]; exact h⟩
    · exact ⟨2, by norm_num [vertex]; exact h⟩
    · exact ⟨3, by norm_num [vertex]; exact h⟩
    · exact ⟨4, by norm_num [vertex]; exact h⟩
    · exact ⟨5, by norm_num [vertex]; exact h⟩
  obtain ⟨i,hi⟩ := ex
  exact ⟨i, eq.trans (congrArg (srow 0) ((vec_of_tail y hp.2).symm.trans (congrArg vec3 hi)))⟩

lemma peak_kernel {t : Param} (x : ↥(K t)) : Peak x ↔ RowPeak t (x : YY) := by
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun d hd hp hm => ?_⟩
    let v : ↥(K t) := ⟨d,(qY_zero t d).mpr hd⟩
    exact congrArg Subtype.val (h v hp hm)
  · rintro ⟨hx,h⟩
    refine ⟨hx, fun d hp hm => Subtype.ext ?_⟩
    exact h d ((qY_zero t d).mp d.2) hp hm

noncomputable def peakV (t : Param) (i : Fin 6) : ↥(K t) :=
  ⟨srow 0 (vec3 (vertex t i)), (qY_zero t _).mpr (by simpa using vertex_plane t i)⟩

lemma peakV_peak (t : Param) (i : Fin 6) : Peak (peakV t i) :=
  (peak_kernel _).2 (rowPeak_of_sat t.2.1 (vertex_n t i) (vertex_sat t i))

lemma peak_map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) {x : E} (hx : Peak x) : Peak (e x) := by
  refine ⟨by simpa using hx.1, ?_⟩
  intro d hp hm
  have hz : e.symm d = 0 := hx.2 (e.symm d)
    (by rw [← e.norm_map (x + e.symm d), map_add, e.apply_symm_apply]; exact hp)
    (by rw [← e.norm_map (x - e.symm d), map_sub, e.apply_symm_apply]; exact hm)
  rw [← e.apply_symm_apply d, hz, map_zero]

lemma vertex_norm_sub {t : Param} (u v : ↥(K t)) {i j : Fin 6}
    (hu : (u : YY) = srow 0 (vec3 (vertex t i))) (hv : (v : YY) = srow 0 (vec3 (vertex t j))) :
    ‖u-v‖ = hd (vertex t i) (vertex t j) := by
  change ‖(u : YY) - (v : YY)‖ = _
  rw [hu, hv, ← srow_sub, norm_srow, vec_dist]

lemma kern_unique {t u : Param} (e : ↥(K t) ≃ₗᵢ[ℝ] ↥(K u)) : t = u := by
  let a := peakV t 2
  let b := peakV t 4
  have hab : ‖a-b‖ = 2-(t : ℝ) := (vertex_norm_sub a b rfl rfl).trans (hex_distance_ex t.2.2)
  have ha := peak_map e (peakV_peak t 2)
  have hb := peak_map e (peakV_peak t 4)
  obtain ⟨i,hi⟩ := rowPeak_vertex ((peak_kernel _).mp ha) ((qY_zero u _).mp (e a).2)
  obtain ⟨j,hj⟩ := rowPeak_vertex ((peak_kernel _).mp hb) ((qY_zero u _).mp (e b).2)
  have hval : hd (vertex u i) (vertex u j) = 2-(t : ℝ) := by
    calc
      _ = ‖e a - e b‖ := (vertex_norm_sub _ _ hi hj).symm
      _ = ‖a - b‖ := by rw [← map_sub, e.norm_map]
      _ = _ := hab
  have h := hex_distance u.2.1 u.2.2 i j (by rw [hval]; linarith [t.2.2]) (by rw [hval]; linarith [t.2.1])
  apply Subtype.ext
  linarith

end OMA.Count442093

open OMA.Count442093

theorem OMA.solution : type_of% @OMA.S_mo_442093.main := by
  rw [count_def]
  exact le_antisymm (upper_count tensorIso) (lower_count tensorIso kern_unique)