import OMAStatements.S_mo_514319

open Filter Finset
open scoped Topology TensorProduct

namespace OMA.NormExtension

private theorem le_of_power_bound {a b C : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ n : ℕ, a ^ n ≤ C * ((n : ℝ) + 1) * b ^ n) : a ≤ b := by
  by_contra! hab
  have ha' : 0 < a := hb.trans_lt hab
  by_cases hb' : b = 0
  · have hz : a ≤ 0 := by simpa [hb'] using h 1
    exact (not_lt_of_ge hz) ha'
  have hr : 1 < a / b := (one_lt_div (lt_of_le_of_ne hb (Ne.symm hb'))).2 hab
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have ht' : Tendsto (fun n : ℕ => 2 * C * ((n : ℝ) ^ 1 / (a / b) ^ n)) atTop (𝓝 0) := by
    simpa using ht.const_mul (2 * C)
  have he := ht'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  have hC : 0 ≤ C := by simpa using (le_trans zero_le_one (h 0))
  rcases eventually_atTop.1 he with ⟨N, hN⟩
  let n := max N 1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 1)
  have haux : a ^ n ≤ 2 * C * n * b ^ n := by
    refine (h n).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith
  have hbad := hN n (le_max_left N 1)
  simp only [pow_one] at hbad
  have hd : 0 < (a / b) ^ n := by positivity
  have hk := (div_lt_iff₀ hd).mp (show (2 * C * n) / (a / b) ^ n < 1 by
    simpa [mul_div_assoc] using hbad)
  rw [one_mul, div_pow] at hk
  exact (not_lt_of_ge haux) ((lt_div_iff₀ (pow_pos (lt_of_le_of_ne hb (Ne.symm hb')) _)).1 hk)

private noncomputable def renorm {K : Type*} [NormedField K] {c : ℝ} (hc : 0 < c)
    (hn : ∀ n : ℕ, ‖(n : K)‖ ^ c = (n : ℝ)) : AbsoluteValue K ℝ where
  toFun x := ‖x‖ ^ c
  map_mul' x y := by rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  nonneg' x := Real.rpow_nonneg (norm_nonneg _) _
  eq_zero' x := by rw [Real.rpow_eq_zero (norm_nonneg _) hc.ne', norm_eq_zero]
  add_le' x y := by
    let B : ℝ := ‖x‖ ^ c + ‖y‖ ^ c
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hinv : ∀ z : ℝ, 0 ≤ z → (z ^ c⁻¹) ^ c = z := by
      intro z hz
      rw [← Real.rpow_mul hz, inv_mul_cancel₀ hc.ne', Real.rpow_one]
    change ‖x + y‖ ^ c ≤ B
    rw [← hinv B hB]
    apply Real.rpow_le_rpow (norm_nonneg _) _ hc.le
    apply le_of_power_bound (norm_nonneg _) (Real.rpow_nonneg hB _) (C := 1)
    intro n
    rw [← norm_pow, add_pow, one_mul]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ range (n + 1), (B ^ c⁻¹) ^ n := by
        apply sum_le_sum
        intro k hk
        apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hc).1
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.mul_rpow (by positivity) (norm_nonneg _),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (norm_nonneg x),
          ← Real.rpow_natCast_mul (norm_nonneg y), mul_comm (k : ℝ) c,
          mul_comm ((n - k : ℕ) : ℝ) c, Real.rpow_mul_natCast (norm_nonneg x),
          Real.rpow_mul_natCast (norm_nonneg y), hn, ← Real.rpow_natCast_mul (by positivity),
          mul_comm (n : ℝ) c, Real.rpow_mul_natCast (by positivity), hinv B hB]
        dsimp [B]
        rw [add_pow]
        exact single_le_sum (f := fun m => (‖x‖ ^ c) ^ m * (‖y‖ ^ c) ^ (n - m) *
          (n.choose m : ℝ)) (fun i _ => by positivity) hk
      _ = _ := by simp

private theorem norm_algHom {F E : Type*} [NormedField F] [NormedAlgebra ℝ F]
    [FiniteDimensional ℝ F] [NormedField E] [NormedAlgebra ℝ E]
    (e : F →ₐ[ℝ] E) (x : F) : ‖e x‖ = ‖x‖ := by
  let T := LinearMap.toContinuousLinearMap e.toLinearMap
  have hle (z : F) : ‖e z‖ ≤ ‖z‖ := by
    refine le_of_power_bound (norm_nonneg _) (norm_nonneg _) (C := ‖T‖) ?_
    intro n
    calc
      ‖e z‖ ^ n = ‖T (z ^ n)‖ := by change _ = ‖e (z ^ n)‖; rw [map_pow, norm_pow]
      _ ≤ ‖T‖ * ‖z‖ ^ n := by simpa [norm_pow] using T.le_opNorm (z ^ n)
      _ ≤ _ := by
        have hn : (0 : ℝ) ≤ n := by positivity
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (norm_nonneg T) (by linarith)) (by positivity)
  apply le_antisymm (hle x)
  by_cases hx : x = 0
  · simp [hx]
  have h := hle x⁻¹
  rw [map_inv₀, norm_inv, norm_inv] at h
  exact (inv_le_inv₀ (norm_pos_iff.mpr ((map_ne_zero e).2 hx)) (norm_pos_iff.mpr hx)).1 h

private theorem complex_embed {K : Type*} [NormedField K] [CharZero K]
    (hq : ∀ q : ℚ, ‖(q : K)‖ = ‖q‖) :
    ∃ e : K →+* ℂ, ∀ x, ‖e x‖ = ‖x‖ := by
  let D := UniformSpace.Completion K
  let k : K →+* D := UniformSpace.Completion.coeRingHom
  let qD : ℚ →+* D := k.comp (Rat.castHom K)
  let qR := Rat.castHom ℝ
  have hD : Isometry qD := Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact (UniformSpace.Completion.norm_coe _).trans (hq _)
  have hR : Isometry qR := Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact Rat.norm_cast_real _
  let f : ℝ →+* D := IsDenseInducing.extendRingHom hR.isUniformInducing Rat.denseRange_cast
    hD.uniformContinuous
  have hfR : ∀ q : ℚ, f (qR q) = qD q :=
    (hR.isUniformInducing.isDenseInducing Rat.denseRange_cast).extend_eq hD.continuous
  have hfc : Continuous f :=
    (uniformContinuous_uniformly_extend hR.isUniformInducing Rat.denseRange_cast
      hD.uniformContinuous).continuous
  have hf : ∀ r : ℝ, ‖f r‖ = ‖r‖ :=
    isClosed_property (e := qR) Rat.denseRange_cast
      (isClosed_eq hfc.norm continuous_norm) fun q => by
        rw [hfR]
        change ‖qD q‖ = ‖(q : ℝ)‖
        rw [Rat.norm_cast_real]
        exact (UniformSpace.Completion.norm_coe _).trans (hq _)
  let : Algebra ℝ D := f.toAlgebra
  let : NormedAlgebra ℝ D := ⟨fun r x => by
    rw [Algebra.smul_def, norm_mul]
    exact le_of_eq (congrArg (· * ‖x‖) (hf r))⟩
  rcases NormedAlgebra.Real.nonempty_algEquiv_or D with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · refine ⟨Complex.ofRealHom.comp (e.toRingHom.comp k), fun x => ?_⟩
    change ‖((e (k x) : ℝ) : ℂ)‖ = ‖x‖
    rw [Complex.norm_real]
    have he := norm_algHom e.symm.toAlgHom (e (k x))
    rw [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at he
    exact he.symm.trans (UniformSpace.Completion.norm_coe x)
  · refine ⟨e.toRingHom.comp k, fun x => ?_⟩
    change ‖e (k x)‖ = ‖x‖
    have he := norm_algHom e.symm.toAlgHom (e (k x))
    rw [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at he
    exact he.symm.trans (UniformSpace.Completion.norm_coe x)

private theorem norm_natCast_bound (K : Type*) [NormedField K] (n : ℕ) :
    ‖(n : K)‖ ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    calc
      _ ≤ ‖(n : K)‖ + ‖(1 : K)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; exact add_le_add ih le_rfl

private theorem arch_extension (K L : Type*) [NormedField K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (h : ¬ ∀ n : ℕ, ‖(n : K)‖ ≤ 1) :
    ∃ b : AbsoluteValue L ℝ, ∀ x : K, b (algebraMap K L x) = ‖x‖ := by
  have : CharZero K := by
    by_cases hz : ringChar K = 0
    · have : CharP K 0 := hz ▸ ringChar.charP K
      exact CharP.charP_to_charZero K
    · exfalso
      apply h
      intro n
      refine le_of_power_bound (norm_nonneg _) zero_le_one (C := (ringChar K : ℝ)) ?_
      intro m
      have hb (j : ℕ) : ‖(j : K)‖ ≤ (ringChar K : ℝ) := by
        have he : ((j % ringChar K : ℕ) : K) = (j : K) := by
          conv_rhs => rw [← Nat.mod_add_div j (ringChar K)]
          simp only [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero K (ringChar K), zero_mul,
            add_zero]
        rw [← he]
        exact (norm_natCast_bound K _).trans (by exact_mod_cast (Nat.mod_lt j (Nat.pos_of_ne_zero hz)).le)
      rw [← norm_pow, ← Nat.cast_pow, one_pow, mul_one]
      refine (hb (n ^ m)).trans ?_
      calc
        (ringChar K : ℝ) = (ringChar K : ℝ) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  let a := (NormedField.toAbsoluteValue K).comp (Rat.castHom K).injective
  obtain ⟨c, hc, hq⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp
    (Rat.AbsoluteValue.equiv_real_of_unbounded (f := a) (by
      intro hh
      apply h
      intro n
      have hh' : ‖((n : ℚ) : K)‖ ≤ 1 := hh n
      simpa only [Rat.cast_natCast] using hh'))
  have hq' (q : ℚ) : ‖(q : K)‖ ^ c = ‖q‖ := by
    have hh := congrFun hq q
    change ‖(q : K)‖ ^ c = Rat.AbsoluteValue.real q at hh
    simpa [Rat.AbsoluteValue.real_eq_abs, ← Real.norm_eq_abs, Rat.norm_cast_real] using hh
  have hn (n : ℕ) : ‖(n : K)‖ ^ c = n := by
    simpa [← Rat.norm_cast_real] using hq' (n : ℚ)
  have hc1 : 1 ≤ c := by
    apply (Real.rpow_le_rpow_left_iff (show (1 : ℝ) < 2 by norm_num)).1
    rw [Real.rpow_one]
    have he : ‖(2 : K)‖ ^ c = 2 := hn 2
    calc
      (2 : ℝ) = ‖(2 : K)‖ ^ c := he.symm
      _ ≤ _ := Real.rpow_le_rpow (norm_nonneg (2 : K)) (norm_natCast_bound K 2) hc.le
  let a' := renorm hc hn
  obtain ⟨e, he⟩ : ∃ e : K →+* ℂ, ∀ x, ‖e x‖ = a' x := by
    let : NormedField K := a'.toNormedField
    exact complex_embed hq'
  let : Algebra K ℂ := e.toAlgebra
  let j : L →ₐ[K] ℂ := IsAlgClosed.lift
  refine ⟨{
    toFun := fun x => ‖j x‖ ^ c⁻¹
    map_mul' := fun x y => by rw [map_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    nonneg' := fun x => Real.rpow_nonneg (norm_nonneg _) _
    eq_zero' := fun x => by rw [Real.rpow_eq_zero (norm_nonneg _) (inv_ne_zero hc.ne'), norm_eq_zero, map_eq_zero_iff j j.injective]
    add_le' := fun x y => by
      rw [map_add]
      exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) (inv_nonneg.mpr hc.le)).trans
        (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) (inv_nonneg.mpr hc.le)
          (inv_le_one_of_one_le₀ hc1))
  }, fun x => ?_⟩
  change ‖j (algebraMap K L x)‖ ^ c⁻¹ = ‖x‖
  rw [j.commutes]
  change ‖e x‖ ^ c⁻¹ = ‖x‖
  rw [he]
  change (‖x‖ ^ c) ^ c⁻¹ = ‖x‖
  rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hc.ne', Real.rpow_one]

private theorem complete_extension (K L : Type*) [NormedField K] [CompleteSpace K]
    [Field L] [Algebra K L] [FiniteDimensional K L] :
    ∃ b : AbsoluteValue L ℝ, ∀ x : K, b (algebraMap K L x) = ‖x‖ := by
  classical
  by_cases hu : IsUltrametricDist K
  · by_cases ht : ∃ x : K, ‖x‖ ≠ 0 ∧ ‖x‖ ≠ 1
    · obtain ⟨x, hx₀, hx⟩ := ht
      let : NontriviallyNormedField K := NontriviallyNormedField.ofNormNeOne ⟨x, norm_ne_zero_iff.mp hx₀, hx⟩
      let f := spectralMulAlgNorm K L
      let b : AbsoluteValue L ℝ := {
        toFun := f
        map_mul' := map_mul f
        nonneg' := apply_nonneg f
        eq_zero' := fun _ => map_eq_zero_iff_eq_zero f
        add_le' := map_add_le_add f }
      exact ⟨b, f.extends_norm⟩
    · refine ⟨AbsoluteValue.trivial, fun x => ?_⟩
      by_cases hx : x = 0
      · simp [hx]
      rw [AbsoluteValue.trivial_apply ((map_ne_zero (algebraMap K L)).2 hx)]
      by_contra hn
      exact ht ⟨x, norm_ne_zero_iff.mpr hx, Ne.symm hn⟩
  · exact arch_extension K L (fun h => hu (isUltrametricDist_iff_forall_norm_natCast_le_one.2 h))

private theorem extension (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (a : AbsoluteValue K ℝ) :
    ∃ b : AbsoluteValue L ℝ, ∀ x : K, b (algebraMap K L x) = a x := by
  classical
  let : NormedField K := a.toNormedField
  let D := UniformSpace.Completion K
  let A := D ⊗[K] L
  obtain ⟨I, hI⟩ := Ideal.exists_maximal A
  let E := A ⧸ I
  let : Field E := Ideal.Quotient.field I
  let q : A →ₐ[D] E := Ideal.Quotient.mkₐ D I
  have : Module.Finite D E :=
    Module.Finite.of_surjective q.toLinearMap Ideal.Quotient.mk_surjective
  obtain ⟨b, hb⟩ := complete_extension D E
  let j : L →ₐ[K] A := Algebra.TensorProduct.includeRight
  refine ⟨b.comp (q.toRingHom.comp j.toRingHom).injective, fun x => ?_⟩
  change b (q (j (algebraMap K L x))) = a x
  rw [j.commutes, IsScalarTower.algebraMap_apply K D A, q.commutes, hb]
  exact UniformSpace.Completion.norm_coe x

private theorem fieldNorm_bound (K L : Type*) [NontriviallyNormedField K] [CompleteSpace K]
    [NormedField L] [NormedAlgebra K L] [FiniteDimensional K L] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : L, ‖Algebra.norm K x‖ ≤ C * ‖x‖ ^ Module.finrank K L := by
  classical
  let d := Module.finrank K L
  let b := Module.finBasis K L
  let T (i : Fin d) : L →L[K] K := LinearMap.toContinuousLinearMap (b.coord i)
  let B : ℝ := (∑ i : Fin d, ‖T i‖) * (∑ i : Fin d, ‖b i‖)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨(Fintype.card (Equiv.Perm (Fin d)) : ℝ) * B ^ d, by positivity, fun x => ?_⟩
  have hentry (i j : Fin d) : ‖Algebra.leftMulMatrix b x i j‖ ≤ B * ‖x‖ := by
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    change ‖T i (x * b j)‖ ≤ _
    have hi : ‖T i‖ ≤ ∑ k : Fin d, ‖T k‖ :=
      single_le_sum (f := fun k : Fin d => ‖T k‖) (fun _ _ => norm_nonneg _) (mem_univ i)
    have hj : ‖b j‖ ≤ ∑ k : Fin d, ‖b k‖ :=
      single_le_sum (f := fun k : Fin d => ‖b k‖) (fun _ _ => norm_nonneg _) (mem_univ j)
    calc
      _ ≤ ‖T i‖ * ‖x * b j‖ := (T i).le_opNorm _
      _ = (‖T i‖ * ‖b j‖) * ‖x‖ := by rw [norm_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hi hj (norm_nonneg _) (by positivity)) (norm_nonneg _)
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (B * ‖x‖) ^ d := by
      apply sum_le_sum
      intro σ _
      have hp : ‖∏ i : Fin d, Algebra.leftMulMatrix b x (σ i) i‖ ≤ (B * ‖x‖) ^ d := by
        rw [norm_prod]
        calc
          _ ≤ ∏ _i : Fin d, B * ‖x‖ :=
            prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hentry (σ i) i)
          _ = _ := by simp
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · simpa [hs] using hp
      · simpa [hs] using hp
    _ = _ := by simp [mul_pow, mul_assoc, d]

private theorem normalized_eq_norm (K L : Type*) [NontriviallyNormedField K] [CompleteSpace K]
    [NormedField L] [NormedAlgebra K L] [FiniteDimensional K L] (x : L) :
    OMA.S_mo_514319.normalizedFieldNorm K L x = ‖x‖ := by
  obtain ⟨C, hC, hbound⟩ := fieldNorm_bound K L
  let d := Module.finrank K L
  have hle (z : L) : ‖Algebra.norm K z‖ ≤ ‖z‖ ^ d := by
    refine le_of_power_bound (norm_nonneg _) (by positivity) (C := C) fun n => ?_
    have h := hbound (z ^ n)
    rw [map_pow, norm_pow, norm_pow, ← pow_mul, Nat.mul_comm n, pow_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_mul_of_one_le_right hC (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have he : ‖Algebra.norm K x‖ = ‖x‖ ^ d := by
    apply le_antisymm (hle x)
    by_cases hx : x = 0
    · simp [hx, show d ≠ 0 from (Module.finrank_pos (R := K) (M := L)).ne']
    have h := hle x⁻¹
    rw [Algebra.norm_inv, norm_inv, norm_inv, inv_pow] at h
    exact (inv_le_inv₀ (norm_pos_iff.mpr (Algebra.norm_ne_zero_iff.mpr hx))
      (pow_pos (norm_pos_iff.mpr hx) _)).1 h
  unfold OMA.S_mo_514319.normalizedFieldNorm
  rw [he, one_div, Real.pow_rpow_inv_natCast (norm_nonneg _)
    (Module.finrank_pos (R := K) (M := L)).ne']

private theorem normalized_add (K L : Type*) [NormedField K] [CompleteSpace K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (x y : L) :
    OMA.S_mo_514319.normalizedFieldNorm K L (x + y) ≤
      OMA.S_mo_514319.normalizedFieldNorm K L x +
      OMA.S_mo_514319.normalizedFieldNorm K L y := by
  classical
  by_cases ht : ∃ t : K, ‖t‖ ≠ 0 ∧ ‖t‖ ≠ 1
  · obtain ⟨t, ht₀, ht₁⟩ := ht
    let : NontriviallyNormedField K :=
      NontriviallyNormedField.ofNormNeOne ⟨t, norm_ne_zero_iff.mp ht₀, ht₁⟩
    obtain ⟨b, hb⟩ := complete_extension K L
    let : NormedField L := b.toNormedField
    let : NormedAlgebra K L := ⟨fun r z => by
      rw [Algebra.smul_def, norm_mul]
      exact le_of_eq (congrArg (· * ‖z‖) (hb r))⟩
    simpa only [normalized_eq_norm K L] using norm_add_le x y
  · let b : AbsoluteValue L ℝ := AbsoluteValue.trivial
    have he (z : L) : OMA.S_mo_514319.normalizedFieldNorm K L z = b z := by
      unfold OMA.S_mo_514319.normalizedFieldNorm
      by_cases hz : z = 0
      · have hd : (0 : ℝ) < Module.finrank K L :=
          Nat.cast_pos.mpr (Module.finrank_pos (R := K) (M := L))
        simp [hz, Real.zero_rpow (inv_ne_zero hd.ne')]
      · have hn := norm_ne_zero_iff.mpr (Algebra.norm_ne_zero_iff.mpr hz : Algebra.norm K z ≠ 0)
        have h1 : ‖Algebra.norm K z‖ = 1 := by
          by_contra hh
          exact ht ⟨_, hn, hh⟩
        rw [h1, Real.one_rpow]
        exact (AbsoluteValue.trivial_apply hz).symm
    rw [he, he, he]
    exact map_add_le_add b x y

end OMA.NormExtension

theorem OMA.solution : type_of% @OMA.S_mo_514319.main := by
  constructor
  · intro K L _ _ _ _ a
    exact OMA.NormExtension.extension K L a
  · intro K L _ _ _ _ _ x y
    exact OMA.NormExtension.normalized_add K L x y
