import OMAStatements.S_mo_293899

open OMA.S_mo_293899
open MeasureTheory Set Finset Real
open scoped Topology BigOperators

namespace OMA.P_mo_293899

noncomputable def wave (n : ℕ) (x : ℝ) : ℝ := cos ((n + 1 : ℝ) * x)

lemma wave_cont (n : ℕ) : Continuous (wave n) := by unfold wave; fun_prop

lemma cos_int (k : ℤ) : (∫ x in (0 : ℝ)..π, cos ((k : ℝ) * x)) =
    if k = 0 then π else 0 := by
  split_ifs with h
  · simp [h]
  · rw [intervalIntegral.integral_comp_mul_left cos (by exact_mod_cast h),
      integral_cos] <;> simp

lemma wave_orth (n m : ℕ) : (∫ x in (0 : ℝ)..π, wave n x * wave m x) =
    if n = m then π / 2 else 0 := by
  have he : (fun x => wave n x * wave m x) =
      fun x => (1/2 : ℝ) * (cos (((n : ℤ) + 1 + ((m : ℤ) + 1) : ℤ) * x) +
        cos (((n : ℤ) - (m : ℤ) : ℤ) * x)) := by
    funext x
    push_cast
    unfold wave
    rw [show ((n : ℝ) + 1 + ((m : ℝ) + 1)) * x =
      ((n : ℝ) + 1) * x + ((m : ℝ) + 1) * x by ring,
      show ((n : ℝ) - (m : ℝ)) * x =
      ((n : ℝ) + 1) * x - ((m : ℝ) + 1) * x by ring, cos_add, cos_sub]
    ring
  rw [he, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), cos_int, cos_int,
    if_neg (by omega : (n : ℤ) + 1 + ((m : ℤ) + 1) ≠ 0)]
  split_ifs <;> grind

noncomputable def coef (h : ℝ → ℝ) (n : ℕ) : ℝ :=
  (2 / π) * ∫ x in (0 : ℝ)..π, h x * wave n x

lemma coef_bound (h : ℝ → ℝ) (hh : Continuous h) (b : ℝ)
    (hb : ∀ x, |h x| ≤ b) (s : Finset ℕ) :
    ∑ n ∈ s, coef h n ^ 2 ≤ 2 * b ^ 2 := by
  let P : ℝ → ℝ := fun x => ∑ n ∈ s, coef h n * wave n x
  have hp : Continuous P := by unfold P; exact continuous_finsetSum _ fun n _ => continuous_const.mul (wave_cont n)
  have cross (j : ℕ) : (∫ x in (0 : ℝ)..π, P x * wave j x) =
      if j ∈ s then coef h j * (π / 2) else 0 := by
    simp only [P, sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum (f := fun i x => coef h i * (wave i x * wave j x))
      (fun i _ => (continuous_const.mul ((wave_cont i).mul (wave_cont j))).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_const_mul, wave_orth, mul_ite, mul_zero,
      Finset.sum_ite_eq']
  have hcross : (∫ x in (0 : ℝ)..π, h x * P x) =
      (π / 2) * ∑ n ∈ s, coef h n ^ 2 := by
    simp only [P, mul_sum, show ∀ x n, h x * (coef h n * wave n x) =
      coef h n * (h x * wave n x) by intros; ring]
    rw [intervalIntegral.integral_finsetSum (f := fun i x => coef h i * (h x * wave i x))
      (fun i _ => (continuous_const.mul (hh.mul (wave_cont i))).intervalIntegrable _ _)]
    try rw [mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_const_mul]
    unfold coef
    field_simp [Real.pi_ne_zero]
    <;> ring
  have hp2 : (∫ x in (0 : ℝ)..π, P x * P x) =
      (π / 2) * ∑ n ∈ s, coef h n ^ 2 := by
    conv_lhs => arg 1; ext x; rw [show P x * P x =
      ∑ n ∈ s, coef h n * (P x * wave n x) by
        dsimp only [P]; rw [mul_sum]; apply Finset.sum_congr rfl; intros; ring]
    rw [intervalIntegral.integral_finsetSum (f := fun i x => coef h i * (P x * wave i x))
      (fun i _ => (continuous_const.mul (hp.mul (wave_cont i))).intervalIntegrable _ _), mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_const_mul, cross, if_pos hn]
    ring
  have hmono : (∫ x in (0 : ℝ)..π, (2 * (h x * P x) - P x * P x)) ≤
      ∫ x in (0 : ℝ)..π, b ^ 2 := by
    apply intervalIntegral.integral_mono_on pi_pos.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      (continuous_const.intervalIntegrable _ _)
    intro x hx
    have := hb x
    have hb0 : 0 ≤ b := (abs_nonneg _).trans this
    have hsq : h x ^ 2 ≤ b ^ 2 := by nlinarith [abs_le.mp this, sq_nonneg (h x - b), sq_nonneg (h x + b)]
    nlinarith [sq_nonneg (h x - P x)]
  rw [intervalIntegral.integral_sub (f := fun x => 2 * (h x * P x))
    (g := fun x => P x * P x) (by apply Continuous.intervalIntegrable; fun_prop)
    ((hp.mul hp).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    hcross, hp2, intervalIntegral.integral_const] at hmono
  simp at hmono
  apply (mul_le_mul_iff_right₀ pi_pos).mp
  linarith

noncomputable def w (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

lemma ws : Summable (fun n => w n ^ 2) := by
  unfold w
  simp only [div_pow, one_pow]
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

lemma sum_bound (u : ℕ → ℝ) (h : ℝ → ℝ) (hh : Continuous h) (a b : ℝ)
    (ha : ∀ n : ℕ, |u n| ≤ a) (hb : ∀ t, |h t| ≤ b) (s : Finset ℕ) :
    ∑ n ∈ s, |w n * u n * coef h n| ≤
      (Real.sqrt (∑' n, w n ^ 2) * Real.sqrt 2) * a * b := by
  have a0 := (abs_nonneg _).trans (ha 0)
  have b0 := (abs_nonneg _).trans (hb 0)
  have hw : ∑ n ∈ s, w n ^ 2 ≤ ∑' n, w n ^ 2 :=
    ws.sum_le_tsum s (fun _ _ => sq_nonneg _)
  calc
    _ = ∑ n ∈ s, (w n * |u n|) * |coef h n| := by
      have hw0 (n : ℕ) : 0 ≤ w n := by unfold w; positivity
      simp_rw [abs_mul, abs_of_nonneg (hw0 _)]
    _ ≤ Real.sqrt (∑ n ∈ s, (w n * |u n|) ^ 2) *
        Real.sqrt (∑ n ∈ s, |coef h n| ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (a ^ 2 * ∑' n, w n ^ 2) * Real.sqrt (2 * b ^ 2) := by
      apply mul_le_mul (Real.sqrt_le_sqrt _) (Real.sqrt_le_sqrt _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · calc
          _ ≤ ∑ n ∈ s, a ^ 2 * w n ^ 2 := by
            apply Finset.sum_le_sum
            intro n hn
            rw [mul_pow, mul_comm (a ^ 2)]
            exact mul_le_mul_of_nonneg_left (by nlinarith [ha n, abs_nonneg (u n)]) (sq_nonneg _)
          _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      · simpa only [sq_abs] using coef_bound h hh b hb s
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)),
      Real.sqrt_sq a0, Real.sqrt_sq b0]; ring

noncomputable def axis (N : ℕ) (r : ℝ) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm (fun _ => r)

lemma axis_cont (N : ℕ) : Continuous (axis N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun _ => continuous_id)

lemma axis_inj (N : ℕ) (h : 1 ≤ N) : Function.Injective (axis N) := by
  intro x y he
  exact congrFun ((EuclideanSpace.equiv (Fin N) ℝ).symm.injective he) ⟨0, by omega⟩

noncomputable def pick {X : Type*} [TopologicalSpace X] (e : OnePoint ℕ ≃ₜ X) (n : ℕ) :
    C(X, ℝ) := by
  classical
  let S : Set X := {e (OnePoint.some n)}
  have ho : IsOpen S := by
    have h : IsOpen ({OnePoint.some n} : Set (OnePoint ℕ)) := by
      simpa using OnePoint.isOpenMap_coe ({n} : Set ℕ) (isOpen_discrete _)
    simpa [S] using e.isOpenMap _ h
  have hc : IsClosed S := by
    have : T2Space X := e.symm.isEmbedding.t2Space
    exact isClosed_singleton
  exact ⟨S.indicator (fun _ => 1), (show IsClopen S from ⟨hc, ho⟩).continuous_indicator continuous_const⟩

lemma pick_val {X : Type*} [TopologicalSpace X] [DecidableEq X] (e : OnePoint ℕ ≃ₜ X) (n : ℕ) (x : X) :
    pick e n x = if x = e (OnePoint.some n) then 1 else 0 := by
  classical
  by_cases h : x = e (OnePoint.some n)
  · simp [pick, Set.indicator, h]
  · simp [pick, Set.indicator, Pi.single_eq_of_ne h, h]

noncomputable def extendV {Y : Type*} [TopologicalSpace Y]
    (e : Set.Icc (0 : ℝ) π ≃ₜ Y) (v : C(Y, ℝ)) (t : ℝ) : ℝ :=
  v (e (Set.projIcc 0 π pi_pos.le t))

lemma ext_cont {Y : Type*} [TopologicalSpace Y] (e : Set.Icc (0 : ℝ) π ≃ₜ Y)
    (v : C(Y, ℝ)) : Continuous (extendV e v) :=
  v.continuous.comp (e.continuous.comp continuous_projIcc)

noncomputable def testV {Y : Type*} [TopologicalSpace Y] (e : Set.Icc (0 : ℝ) π ≃ₜ Y)
    (n : ℕ) : C(Y, ℝ) :=
  ⟨fun y => wave n (e.symm y), (wave_cont n).comp (continuous_subtype_val.comp e.symm.continuous)⟩

end OMA.P_mo_293899

open OMA.P_mo_293899 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_293899.main := by
  classical
  intro N M hN hM
  let f := axis N ∘ LightProfinite.natUnionInftyEmbedding
  let g : Set.Icc (0 : ℝ) π → EuclideanSpace ℝ (Fin M) := axis M ∘ Subtype.val
  have hf : Continuous f := (axis_cont N).comp LightProfinite.natUnionInftyEmbedding.continuous
  have hg : Continuous g := (axis_cont M).comp continuous_subtype_val
  let X := Set.range f
  let Y := Set.range g
  have hx : IsCompact X := isCompact_range hf
  have hy : IsCompact Y := isCompact_range hg
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hx
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp hy
  let ex : OnePoint ℕ ≃ₜ X := (hf.isClosedEmbedding
    ((axis_inj N hN).comp LightProfinite.isClosedEmbedding_natUnionInftyEmbedding.injective)).isEmbedding.toHomeomorph
  let ey : Set.Icc (0 : ℝ) π ≃ₜ Y := (hg.isClosedEmbedding
    ((axis_inj M hM).comp Subtype.val_injective)).isEmbedding.toHomeomorph
  let A (u : C(X, ℝ)) (v : C(Y, ℝ)) (n : ℕ) :=
    w n * u (ex (OnePoint.some n)) * coef (extendV ey v) n
  have absS (u : C(X, ℝ)) (v : C(Y, ℝ)) : Summable fun n => |A u v n| := by
    apply summable_of_sum_le (c := (Real.sqrt (∑' n, w n ^ 2) * Real.sqrt 2) * ‖u‖ * ‖v‖)
      (fun _ => abs_nonneg _)
    intro s
    apply sum_bound _ _ (ext_cont ey v)
    · intro n; exact u.norm_coe_le_norm _
    · intro t; exact v.norm_coe_le_norm _
  have as (u : C(X, ℝ)) (v : C(Y, ℝ)) : Summable (A u v) :=
    (show Summable (fun n => ‖A u v n‖) from absS u v).of_norm
  have addV (u : C(X, ℝ)) (v z : C(Y, ℝ)) (n : ℕ) :
      A u (v + z) n = A u v n + A u z n := by
    have he : (∫ x in (0 : ℝ)..π, extendV ey (v + z) x * wave n x) =
        (∫ x in (0 : ℝ)..π, extendV ey v x * wave n x) +
        (∫ x in (0 : ℝ)..π, extendV ey z x * wave n x) := by
      have hf := intervalIntegral.integral_add (μ := volume)
        (f := fun x => extendV ey v x * wave n x)
        (g := fun x => extendV ey z x * wave n x)
        (((ext_cont ey v).mul (wave_cont n)).intervalIntegrable 0 π)
        (((ext_cont ey z).mul (wave_cont n)).intervalIntegrable 0 π)
      convert hf using 1
      congr 1
      funext x
      simp only [extendV, ContinuousMap.add_apply, add_mul]
    simp only [A, coef, he]
    ring
  have smulV (u : C(X, ℝ)) (v : C(Y, ℝ)) (r : ℝ) (n : ℕ) :
      A u (r • v) n = r * A u v n := by
    simp only [A, coef, extendV, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
    rw [intervalIntegral.integral_const_mul]
    ring
  let B : C(X, ℝ) →ₗ[ℝ] C(Y, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => ∑' n, A u v n
          map_add' := by intro v z; simp_rw [addV]; exact (as u v).tsum_add (as u z)
          map_smul' := by intro r v; simp_rw [smulV, tsum_mul_left]; rfl }
      map_add' := by
        intro u z; ext v; change (∑' n, A (u + z) v n) = _
        simp only [A, ContinuousMap.add_apply, mul_add, add_mul]
        exact (as u v).tsum_add (as z v)
      map_smul' := by
        intro r u; ext v; change (∑' n, A (r • u) v n) = r * (∑' n, A u v n)
        rw [← tsum_mul_left]
        apply tsum_congr
        intro n; simp only [A, ContinuousMap.smul_apply, smul_eq_mul]; ring }
  refine ⟨X, Y, hx, hy, B, ⟨Real.sqrt (∑' n, w n ^ 2) * Real.sqrt 2, ?_⟩, ?_⟩
  · intro u v a b ha hb
    change |∑' n, A u v n| ≤ _
    have hn := norm_tsum_le_tsum_norm (f := A u v) (by simpa only [Real.norm_eq_abs] using absS u v)
    simp only [Real.norm_eq_abs] at hn
    apply hn.trans
    apply (absS u v).tsum_le_of_sum_le
    intro s
    exact sum_bound _ _ (ext_cont ey v) a b (fun n => ha _) (fun t => hb _) s
  · rintro ⟨μ, ν, hμ, hν, hB⟩
    letI := hμ
    letI := hν
    let u := pick ex
    let v := testV ey
    have hc (n : ℕ) : coef (extendV ey (v n)) n = 1 := by
      unfold coef
      have he : (∫ x in (0 : ℝ)..π, extendV ey (v n) x * wave n x) =
          ∫ x in (0 : ℝ)..π, wave n x * wave n x := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le pi_pos.le] at ht
        simp [extendV, v, testV, Set.projIcc_of_mem _ ht]
      rw [he, wave_orth, if_pos rfl]
      field_simp [Real.pi_ne_zero]
    have hind (n m : ℕ) : u n (ex (OnePoint.some m)) = if m = n then 1 else 0 := by
      simp [u, pick_val]
    have hval (n : ℕ) : B (u n) (v n) = w n := by
      change (∑' m, A (u n) (v n) m) = w n
      rw [tsum_eq_single n]
      · simp [A, hind, hc]
      · intro m hm; simp [A, hind, hm]
    have hbound (s : Finset ℕ) (p : X × Y) :
        |∑ n ∈ s, u n p.1 * v n p.2| ≤ 1 := by
      rcases he : ex.symm p.1 with _ | m
      · have hz (n : ℕ) : p.1 ≠ ex (OnePoint.some n) := by
          intro h; rw [h, ex.symm_apply_apply] at he; cases he
        simp [u, pick_val, hz]
      · have he' : p.1 = ex (OnePoint.some m) := by
          apply ex.symm.injective
          rw [ex.symm_apply_apply]
          exact he
        simp only [he', hind, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
        split_ifs <;> simp [v, testV, wave, Real.abs_cos_le_one]
    have hi (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (n : ℕ) :
        Integrable (fun p : X × Y => u n p.1 * v n p.2) ρ :=
      (by fun_prop : Continuous (fun p : X × Y => u n p.1 * v n p.2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum (s : Finset ℕ) : ∑ n ∈ s, w n ≤ μ.real univ + ν.real univ := by
      simp_rw [← hval, hB, Finset.sum_sub_distrib]
      rw [← integral_finsetSum _ (fun i _ => hi μ i), ← integral_finsetSum _ (fun i _ => hi ν i)]
      have hμ' := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
        (f := fun p => ∑ n ∈ s, u n p.1 * v n p.2)
        (Filter.Eventually.of_forall (by simpa only [Real.norm_eq_abs] using hbound s))
      have hν' := norm_integral_le_of_norm_le_const (μ := ν) (C := 1)
        (f := fun p => ∑ n ∈ s, u n p.1 * v n p.2)
        (Filter.Eventually.of_forall (by simpa only [Real.norm_eq_abs] using hbound s))
      simp only [Real.norm_eq_abs, one_mul] at hμ' hν'
      linarith [le_abs_self (∫ p, ∑ n ∈ s, u n p.1 * v n p.2 ∂μ),
        neg_abs_le (∫ p, ∑ n ∈ s, u n p.1 * v n p.2 ∂ν)]
    have hs : Summable w := summable_of_sum_le (fun n => by unfold w; positivity) hsum
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).1
    change Summable (fun n : ℕ => 1 / (n + 1 : ℝ)) at hs
    simpa only [Nat.cast_add, Nat.cast_one] using hs
